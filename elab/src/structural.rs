//! Structural recursion compiled to recursors (no `brecOn`).
//!
//! The body of a recursive definition is first elaborated with the
//! function as a local `f` and its `match`es compiled to `casesOn`-style
//! recursor applications (`matcher.rs`). Then, for the function's
//! arguments `as` (all locals):
//!
//! 1. the *fixed prefix* is the longest prefix of arguments passed
//!    unchanged in every recursive call;
//! 2. for each later argument `x : I ps` (an inductive type without
//!    indices whose parameters only mention fixed arguments) we try
//!
//!    ```text
//!    I.rec ps (motive := fun x => Π others, R)
//!          (fun fields ihs others => body[x := c ps fields]) … x others
//!    ```
//!
//!    where `others` are the remaining non-fixed arguments. After the
//!    substitution, recursor applications on `c ps fields` (the case split
//!    on `x` the match compiler produced) are iota-reduced, which binds the
//!    pattern variables to the fields; then every recursive call
//!    `f fixed … yᵢ …` whose argument in position `x` is a recursive field
//!    `yᵢ` becomes `ihᵢ others…`.
//! 3. any other recursive call makes the attempt fail; if every argument
//!    fails the definition is rejected (well-founded recursion is not
//!    implemented).
//!
//! For `Nat.add n m` written with equations on `m` this produces exactly
//! `fun n m => Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m`, the
//! kernel's reference body, so the definition is GMP-accelerated.

use crate::diag::{EResult, ElabError};
use crate::term::Elab;
use crate::util::{beta, has_any_fvar, head_beta};
use kernel::env::ConstantInfo;
use kernel::{Expr, ExprKind, FVarId, Level, Name};
use syntax::Span;

struct RecCtx {
    f: FVarId,
    args: Vec<Expr>,
    fixed: usize,
    i: usize,
    /// Positions of the matched argument's indices.
    idx_pos: Vec<usize>,
    /// (recursive field, its induction hypothesis, the field's indices)
    ihs: Vec<(FVarId, Expr, Vec<Expr>)>,
}

impl<'a> Elab<'a> {
    /// `body` (over the locals `args`) with the recursive calls to the
    /// local `f` eliminated.
    pub(crate) fn structural(
        &mut self,
        f: &Expr,
        args: &[Expr],
        body: &Expr,
        result_ty: &Expr,
        span: Span,
    ) -> EResult<Expr> {
        let fid = f.as_fvar().expect("recursive function is a local");
        let body = self.instantiate(body);
        let mut calls = Vec::new();
        if let Err(msg) = collect_calls(&body, fid, args.len(), &mut calls) {
            return Err(ElabError::new(span, format!("structural recursion failed: {msg}")));
        }
        let mut fixed = args.len();
        for c in &calls {
            let k = c.iter().zip(args).take_while(|(a, b)| a == b).count();
            fixed = fixed.min(k);
        }
        let mut reasons = Vec::new();
        for i in fixed..args.len() {
            match self.try_structural(fid, args, fixed, i, &body, result_ty, span)? {
                Ok(r) => return Ok(r),
                Err(why) => reasons.push(format!("argument #{} ({}): {why}", i + 1, self.pp(&args[i]))),
            }
        }
        if fixed == args.len() {
            reasons.push("every recursive call passes all arguments unchanged".into());
        }
        Err(ElabError::new(
            span,
            format!(
                "fail to show termination: structural recursion cannot be used (non-structural recursion and well-founded recursion are not supported yet)\n{}",
                reasons.join("\n")
            ),
        ))
    }

    /// `Ok(Ok(term))` on success, `Ok(Err(reason))` if argument `i` does
    /// not work.
    #[allow(clippy::too_many_arguments)]
    fn try_structural(
        &mut self,
        fid: FVarId,
        args: &[Expr],
        fixed: usize,
        i: usize,
        body: &Expr,
        result_ty: &Expr,
        span: Span,
    ) -> EResult<Result<Expr, String>> {
        let x = args[i].clone();
        let xty = self.infer(&x, span)?;
        let xty = self.whnf(&xty);
        let (head, targs) = xty.get_app_fn_args();
        let Some((ind, lvls)) = head.as_const() else {
            return Ok(Err("not an inductive type".into()));
        };
        let (ind, lvls) = (ind.clone(), lvls.to_vec());
        let env = self.env();
        let Some(ConstantInfo::Inductive(iv)) = env.get(&ind) else {
            return Ok(Err("not an inductive type".into()));
        };
        if iv.all.len() > 1 || iv.nnested > 0 {
            return Ok(Err("mutual and nested inductive types are not supported".into()));
        }
        let np = iv.nparams as usize;
        let params = targs[..np].to_vec();
        let nonfixed: Vec<FVarId> = args[fixed..].iter().filter_map(|a| a.as_fvar()).collect();
        if params.iter().any(|p| has_any_fvar(p, &nonfixed)) {
            return Ok(Err("its type's parameters depend on varying arguments".into()));
        }
        // The indices must be distinct varying arguments.
        let mut idx_pos = Vec::new();
        for ix in &targs[np..] {
            match (fixed..i).find(|p| args[*p] == *ix) {
                Some(p) if !idx_pos.contains(&p) => idx_pos.push(p),
                _ => {
                    return Ok(Err("its type's indices are not distinct varying arguments of the function".into()));
                }
            }
        }
        let mut gen_: Vec<Expr> = idx_pos.iter().map(|p| args[*p].clone()).collect();
        gen_.push(x.clone());
        let others: Vec<Expr> =
            (fixed..args.len()).filter(|k| *k != i && !idx_pos.contains(k)).map(|k| args[k].clone()).collect();
        let result_ty = self.instantiate(result_ty);
        let motive_body = self.meta.mk_pi_fvars(&others, &result_ty).map_err(|e| self.merr(span, e))?;
        let motive = self.meta.mk_lambda_fvars(&gen_, &motive_body).map_err(|e| self.merr(span, e))?;
        let rec_name = ind.str("rec");
        let Some(ConstantInfo::Recursor(rv)) = env.get(&rec_name) else {
            return Ok(Err("no recursor".into()));
        };
        let large = rv.cval.lparams.len() > iv.cval.lparams.len();
        let mut rec_lvls: Vec<Level> = Vec::new();
        if large {
            let u = self.get_level(&motive_body, span)?;
            rec_lvls.push(self.meta.instantiate_level_mvars(&u));
        } else if !self.meta.is_prop(&motive_body).unwrap_or(false) {
            return Ok(Err(format!("`{ind}` only eliminates into Prop")));
        }
        rec_lvls.extend(lvls);
        let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &rec_lvls);
        for a in params.iter().chain(std::iter::once(&motive)) {
            let ExprKind::Pi(_, _, _, b) = rty.kind() else {
                return Ok(Err("unexpected recursor type".into()));
            };
            rty = b.instantiate1(a);
        }
        let mut minor_tys = Vec::new();
        for _ in 0..rv.nminors {
            let ExprKind::Pi(_, _, d, b) = rty.kind() else {
                return Ok(Err("unexpected recursor type".into()));
            };
            minor_tys.push(d.clone());
            rty = b.clone();
        }
        let ctors = iv.ctors.clone();
        let mut minors = Vec::new();
        for (j, c) in ctors.iter().enumerate() {
            let Some(ConstantInfo::Constructor(cv)) = env.get(c) else {
                continue;
            };
            let len = self.meta.num_locals();
            let r = self.structural_minor(
                &minor_tys[j],
                cv.nfields as usize,
                &ind,
                np,
                fid,
                args,
                fixed,
                i,
                &idx_pos,
                &others,
                body,
                span,
            );
            self.meta.pop_locals_to(len);
            match r? {
                Ok(m) => minors.push(m),
                Err(why) => return Ok(Err(why)),
            }
        }
        let mut rargs = params;
        rargs.push(motive);
        rargs.extend(minors);
        rargs.extend(gen_);
        rargs.extend(others);
        Ok(Ok(Expr::apps(Expr::cnst(rec_name, rec_lvls), rargs)))
    }

    #[allow(clippy::too_many_arguments)]
    fn structural_minor(
        &mut self,
        minor_ty: &Expr,
        nf: usize,
        ind: &Name,
        np: usize,
        fid: FVarId,
        args: &[Expr],
        fixed: usize,
        i: usize,
        idx_pos: &[usize],
        others: &[Expr],
        body: &Expr,
        span: Span,
    ) -> EResult<Result<Expr, String>> {
        let mut total = 0;
        let mut t = minor_ty;
        while let ExprKind::Pi(_, _, _, b) = t.kind() {
            total += 1;
            t = b;
        }
        let mut ys = Vec::new();
        let mut t = minor_ty.clone();
        for _ in 0..total {
            let ExprKind::Pi(n, bi, d, b) = t.kind() else { unreachable!() };
            let d = head_beta(d);
            let y = self.meta.push_local(n.clone(), *bi, d);
            t = b.instantiate1(&y);
            ys.push(y);
        }
        let concl_args = t.get_app_args();
        let ctor_app = concl_args.last().cloned().unwrap_or_else(Expr::prop);
        let idx_vals: Vec<Expr> =
            concl_args[concl_args.len().saturating_sub(idx_pos.len() + 1)..concl_args.len().saturating_sub(1)].to_vec();
        let mut concl = head_beta(&t);
        let mut others_new = Vec::new();
        for _ in others {
            let ExprKind::Pi(n, bi, d, b) = concl.kind() else {
                return Ok(Err("internal: motive telescope mismatch".into()));
            };
            let y = self.meta.push_local(n.clone(), *bi, d.clone());
            concl = b.instantiate1(&y);
            others_new.push(y);
        }
        // Recursive fields and their induction hypotheses (in order).
        let fields = &ys[..nf.min(ys.len())];
        let ihs_locals = &ys[nf.min(ys.len())..];
        let mut ihs = Vec::new();
        let mut k = 0;
        for fl in fields {
            let fty = self.infer(fl, span)?;
            let mut ft = self.whnf(&fty);
            let direct = ft.get_app_fn().is_const_named(ind);
            while let ExprKind::Pi(_, _, _, b) = ft.kind() {
                ft = b.clone();
            }
            let recursive = ft.get_app_fn().is_const_named(ind);
            if recursive {
                if let (true, Some(ih)) = (direct, ihs_locals.get(k)) {
                    let fidx: Vec<Expr> = ft.get_app_args().iter().skip(np).cloned().collect();
                    ihs.push((fl.as_fvar().expect("local"), ih.clone(), fidx));
                }
                k += 1;
            }
        }
        let mut from: Vec<FVarId> = idx_pos.iter().map(|p| args[*p].as_fvar().expect("local")).collect();
        from.push(args[i].as_fvar().expect("local"));
        from.extend(others.iter().filter_map(|o| o.as_fvar()));
        let mut to = idx_vals.clone();
        to.push(ctor_app.clone());
        to.extend(others_new.iter().cloned());
        let b1 = body.abstract_fvars(&from).instantiate_rev(&to);
        let b2 = self.iota_on(&b1, &ctor_app);
        let mut new_args = args.to_vec();
        for (o, n) in others.iter().zip(&others_new) {
            if let Some(p) = new_args.iter().position(|a| a == o) {
                new_args[p] = n.clone();
            }
        }
        for (p, v) in idx_pos.iter().zip(&idx_vals) {
            new_args[*p] = v.clone();
        }
        new_args[i] = ctor_app.clone();
        let ctx = RecCtx { f: fid, args: new_args, fixed, i, idx_pos: idx_pos.to_vec(), ihs };
        let b3 = match replace_calls(&b2, &ctx) {
            Ok(b) => b,
            Err(why) => {
                let why = match bad_call_arg(&b2, &ctx) {
                    Some(a) => why.replace(ARG_MARK, &self.pp(&a)),
                    None => why.replace(&format!("`{ARG_MARK}` "), ""),
                };
                return Ok(Err(why));
            }
        };
        let mut all = ys.clone();
        all.extend(others_new);
        let m = self.meta.mk_lambda_fvars(&all, &b3).map_err(|e| self.merr(span, e))?;
        Ok(Ok(m))
    }

    /// Iota-reduce recursor applications whose major premise is `major`
    /// (a constructor application).
    fn iota_on(&mut self, e: &Expr, major: &Expr) -> Expr {
        let env = self.env();
        let (mhead, margs) = major.get_app_fn_args();
        let Some((cname, _)) = mhead.as_const() else {
            return e.clone();
        };
        let Some(ConstantInfo::Constructor(cv)) = env.get(cname) else {
            return e.clone();
        };
        let cname = cname.clone();
        let fields: Vec<Expr> = margs[cv.nparams as usize..].to_vec();
        let mut f = |s: &Expr, _: u32| -> Option<Expr> {
            if !s.is_app() {
                return None;
            }
            let (h, args) = s.get_app_fn_args();
            let (rn, ls) = h.as_const()?;
            let Some(ConstantInfo::Recursor(rv)) = env.get(rn) else {
                return None;
            };
            let mi = rv.major_idx() as usize;
            if args.len() <= mi || &args[mi] != major {
                return None;
            }
            let rule = rv.rules.iter().find(|r| r.ctor == cname)?;
            let rhs = rule.rhs.instantiate_lparams(&rv.cval.lparams, ls);
            let pre = (rv.nparams + rv.nmotives + rv.nminors) as usize;
            let mut xs: Vec<Expr> = args[..pre].to_vec();
            xs.extend(fields.iter().cloned());
            xs.extend(args[mi + 1..].iter().cloned());
            let r = beta(&rhs, &xs);
            Some(full_head_beta(&r))
        };
        let r = e.replace(&mut f);
        if r == *e { r } else { self.iota_on(&r, major) }
    }
}

/// Beta-reduce at the head until the head is not a lambda.
fn full_head_beta(e: &Expr) -> Expr {
    let mut e = e.clone();
    loop {
        let r = head_beta(&e);
        if r == e {
            return r;
        }
        e = r;
    }
}

/// Argument lists of the calls to `f`; fails on a call with fewer than
/// `n` arguments or a bare occurrence.
fn collect_calls(e: &Expr, f: FVarId, n: usize, out: &mut Vec<Vec<Expr>>) -> Result<(), String> {
    if !e.has_fvar() {
        return Ok(());
    }
    match e.kind() {
        ExprKind::FVar(x) if *x == f => Err("the recursive function is used without arguments".into()),
        ExprKind::App(..) => {
            let (h, args) = e.get_app_fn_args();
            if h.as_fvar() == Some(f) {
                if args.len() < n {
                    return Err("partial application of the recursive function".into());
                }
                out.push(args[..n].to_vec());
            } else {
                collect_calls(h, f, n, out)?;
            }
            for a in &args {
                collect_calls(a, f, n, out)?;
            }
            Ok(())
        }
        ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => {
            collect_calls(t, f, n, out)?;
            collect_calls(b, f, n, out)
        }
        ExprKind::Let(_, t, v, b) => {
            collect_calls(t, f, n, out)?;
            collect_calls(v, f, n, out)?;
            collect_calls(b, f, n, out)
        }
        ExprKind::Proj(_, _, x) => collect_calls(x, f, n, out),
        _ => Ok(()),
    }
}

const ARG_MARK: &str = "\u{0}arg\u{0}";

/// The structural argument of the first recursive call that has no
/// induction hypothesis (for error messages).
fn bad_call_arg(e: &Expr, cx: &RecCtx) -> Option<Expr> {
    let mut found = None;
    e.for_each(&mut |s, _| {
        if found.is_some() {
            return false;
        }
        if s.is_app() {
            let (h, args) = s.get_app_fn_args();
            if h.as_fvar() == Some(cx.f) && args.len() > cx.i {
                let a = &args[cx.i];
                if !a.as_fvar().is_some_and(|id| cx.ihs.iter().any(|(y, _, _)| *y == id)) && !a.has_loose_bvars() {
                    found = Some(a.clone());
                }
            }
        }
        true
    });
    found
}

fn replace_calls(e: &Expr, cx: &RecCtx) -> Result<Expr, String> {
    if !e.has_fvar() {
        return Ok(e.clone());
    }
    Ok(match e.kind() {
        ExprKind::FVar(x) if *x == cx.f => {
            return Err("the recursive function is used without arguments".into());
        }
        ExprKind::App(..) => {
            let (h, args) = e.get_app_fn_args();
            let mut new_args = Vec::new();
            for a in &args {
                new_args.push(replace_calls(a, cx)?);
            }
            if h.as_fvar() == Some(cx.f) {
                let n = cx.args.len();
                if new_args.len() < n {
                    return Err("partial application of the recursive function".into());
                }
                for j in 0..cx.fixed {
                    if new_args[j] != cx.args[j] {
                        return Err("a fixed argument changes in a recursive call".into());
                    }
                }
                let a = &new_args[cx.i];
                let ih = a.as_fvar().and_then(|id| cx.ihs.iter().find(|(y, _, _)| *y == id));
                let Some((_, ih, fidx)) = ih else {
                    return Err(format!(
                        "the recursive call has argument `{}` here, which is not an immediate constructor field of the matched argument (course-of-values recursion through nested patterns is not supported yet)",
                        ARG_MARK
                    ));
                };
                for (p, v) in cx.idx_pos.iter().zip(fidx) {
                    if new_args[*p] != *v {
                        return Err("a recursive call does not pass the indices of the smaller argument's type".into());
                    }
                }
                let ih = ih.clone();
                let mut rest: Vec<Expr> = (cx.fixed..n)
                    .filter(|j| *j != cx.i && !cx.idx_pos.contains(j))
                    .map(|j| new_args[j].clone())
                    .collect();
                rest.extend(new_args[n..].iter().cloned());
                Expr::apps(ih, rest)
            } else {
                Expr::apps(replace_calls(h, cx)?, new_args)
            }
        }
        ExprKind::Lam(n, bi, t, b) => Expr::lam(n.clone(), *bi, replace_calls(t, cx)?, replace_calls(b, cx)?),
        ExprKind::Pi(n, bi, t, b) => Expr::pi(n.clone(), *bi, replace_calls(t, cx)?, replace_calls(b, cx)?),
        ExprKind::Let(n, t, v, b) => {
            Expr::let_(n.clone(), replace_calls(t, cx)?, replace_calls(v, cx)?, replace_calls(b, cx)?)
        }
        ExprKind::Proj(s, k, x) => Expr::proj(s.clone(), *k, replace_calls(x, cx)?),
        _ => e.clone(),
    })
}
