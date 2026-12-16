//! Structural recursion compiled to recursors, directly or through
//! `brecOn` (course-of-values recursion).
//!
//! The body of a recursive definition is first elaborated with the
//! function as a local `f` and its `match`es compiled to `casesOn`-style
//! recursor applications (`matcher.rs`). Then, for the function's
//! arguments `as` (all locals; for a function-typed result, only as many
//! as the recursive calls are applied to):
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
//! 3. if no argument works that way (a call on a strict subterm that is not
//!    an immediate field, e.g. `fib n` under the pattern `n + 2`), each
//!    argument is tried with `I.brecOn` (`brecon.rs`):
//!
//!    ```text
//!    I.brecOn ps (motive := fun is x => Π others, R) is x
//!      (fun is x (below : I.below ps motive is x) others => body') others
//!    ```
//!
//!    `body'` is the body with every case split whose discriminant occurs
//!    in `below`'s type generalized over `below` (Lean's
//!    `MatcherApp.addArg`: the motive becomes `fun is y => Π below, M is y`
//!    and each minor premise takes its own, refined, `below`), and every
//!    recursive call on a strict subterm `t` replaced by the projection of
//!    the `below` in scope whose type is `motive js t` (found by unfolding
//!    `below`'s type, with the motive abstracted, into its `PProd` tuple).
//!    Such definitions also get an unfolding equation `f.eq_def` (proved
//!    by following the match's case tree, then `rfl`), used by
//!    `rw`/`simp`/`unfold`;
//! 4. any other recursive call makes the attempt fail; if every argument
//!    fails, the definition is compiled by well-founded recursion
//!    (`wf.rs`) when the tactic framework is available (with an info
//!    message saying so, unless `termination_by` asked for it), else
//!    rejected. `termination_by structural x` demands structural recursion
//!    (on `x`) and reports an error instead of falling back.
//!
//! For `Nat.add n m` written with equations on `m` this produces exactly
//! `fun n m => Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m`, the
//! kernel's reference body, so the definition is GMP-accelerated.

use crate::diag::{EResult, ElabError};
use crate::term::Elab;
use crate::util::{beta, has_any_fvar, head_beta};
use kernel::env::ConstantInfo;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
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
        only: Option<usize>,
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
        if let Some(k) = only.filter(|k| *k != usize::MAX)
            && k < fixed
        {
            return Err(ElabError::new(
                span,
                format!(
                    "structural recursion cannot be used: argument #{} ({}) is passed unchanged in every recursive call",
                    k + 1,
                    self.pp(&args[k])
                ),
            ));
        }
        // An argument of a mutual or nested inductive type: through the
        // block's `brecOn` (`mutual_block.rs`).
        let mut block_err: Option<String> = None;
        if only.is_none() {
            let rty = self.instantiate(result_ty);
            let ty = self.meta.mk_pi_fvars(args, &rty).map_err(|e| self.merr(span, e))?;
            let val = self.meta.mk_lambda_fvars(args, &body).map_err(|e| self.merr(span, e))?;
            let len = self.meta.num_locals();
            match self.block_structural(std::slice::from_ref(f), &[ty], &[val], span) {
                Ok(Some((vals, _))) => {
                    self.meta.pop_locals_to(len);
                    self.brecon_used = true;
                    return Ok(head_beta(&beta(&vals[0], args)));
                }
                Ok(None) => {}
                Err(e) => {
                    // Another argument may still work.
                    self.meta.pop_locals_to(len);
                    block_err = Some(e.msg.replace("fail to show termination: ", ""));
                }
            }
        }
        for i in fixed..args.len() {
            if only.is_some_and(|k| k != usize::MAX && k != i) {
                continue;
            }
            match self.try_structural(fid, args, fixed, i, &body, result_ty, span)? {
                Ok(r) => return Ok(r),
                Err(why) => reasons.push((i, why)),
            }
        }
        // Course-of-values recursion through `brecOn`.
        for (i, why) in reasons.iter_mut() {
            match self.try_brecon(fid, args, fixed, *i, &body, result_ty, span)? {
                Ok(r) => return Ok(r),
                Err(why2) => {
                    if !why.contains("not an inductive") && !why.contains("indices") && !why.contains("parameters") {
                        *why = why2;
                    }
                }
            }
        }
        let mut reasons: Vec<String> = reasons
            .into_iter()
            .filter(|(_, why)| block_err.is_none() || !why.contains("mutual or nested inductive"))
            .map(|(i, why)| format!("argument #{} ({}): {why}", i + 1, self.pp(&args[i])))
            .collect();
        reasons.extend(block_err);
        if fixed == args.len() {
            reasons.push("every recursive call passes all arguments unchanged".into());
        }
        Err(ElabError::new(
            span,
            format!(
                "fail to show termination: structural recursion cannot be used\n{}",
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
            return Ok(Err("its type is a mutual or nested inductive type".into()));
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
    pub(crate) fn iota_on(&mut self, e: &Expr, major: &Expr) -> Expr {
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

/// The smallest number of arguments the local `f` is applied to in `e`
/// (`Some(0)` for a bare occurrence, `None` if `f` does not occur).
pub(crate) fn min_call_arity(e: &Expr, f: FVarId) -> Option<usize> {
    let mut best: Option<usize> = None;
    fn go(e: &Expr, f: FVarId, best: &mut Option<usize>) {
        if !e.has_fvar() {
            return;
        }
        match e.kind() {
            ExprKind::FVar(x) if *x == f => *best = Some(0),
            ExprKind::App(..) => {
                let (h, args) = e.get_app_fn_args();
                if h.as_fvar() == Some(f) {
                    *best = Some(best.map_or(args.len(), |b| b.min(args.len())));
                } else {
                    go(h, f, best);
                }
                for a in &args {
                    go(a, f, best);
                }
            }
            ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => {
                go(t, f, best);
                go(b, f, best);
            }
            ExprKind::Let(_, t, v, b) => {
                go(t, f, best);
                go(v, f, best);
                go(b, f, best);
            }
            ExprKind::Proj(_, _, x) => go(x, f, best),
            _ => {}
        }
    }
    go(e, f, &mut best);
    best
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

/// A function compiled through `brecOn` (one of several for a mutual
/// block): which of its arguments is the structural one, and where its
/// result lives in the motives.
pub(crate) struct BrecFn {
    pub f: FVarId,
    /// The number of arguments the recursion is on (more may be passed).
    pub nargs: usize,
    /// The structural argument.
    pub i: usize,
    /// Positions of its type's indices.
    pub idx_pos: Vec<usize>,
    /// The motive of the structural argument's type.
    pub motive: usize,
    /// Position among the functions of that motive and their number; the
    /// motive is then their tuple (`And` if `prop`, else `PProd`).
    pub group: (usize, usize),
    pub prop: bool,
}

/// What the course-of-values compilation (`brecOn`) needs while it walks
/// the body.
pub(crate) struct BrecCtx {
    pub fns: Vec<BrecFn>,
    /// The fixed arguments, passed unchanged in every call.
    pub fixed_args: Vec<Expr>,
    /// The `brecOn` motives `fun is x => Π others, R` (tuples of them for
    /// several functions on one type).
    pub motives: Vec<Expr>,
    pub span: Span,
}

impl BrecCtx {
    fn fids(&self) -> Vec<FVarId> {
        self.fns.iter().map(|f| f.f).collect()
    }
}

/// Component `pos` of an `n`-tuple `e` (`PProd`/`And` nested to the right).
pub(crate) fn tuple_proj(e: Expr, pos: usize, n: usize, prop: bool) -> Expr {
    let s = Name::from(if prop { "And" } else { "PProd" });
    let mut e = e;
    for _ in 0..pos.min(n - 1) {
        e = Expr::proj(s.clone(), 1, e);
    }
    if pos < n - 1 { Expr::proj(s, 0, e) } else { e }
}

impl<'a> Elab<'a> {
    /// Structural recursion on argument `i` through `I.brecOn`: every
    /// recursive call on a strict subterm of `x` (not only an immediate
    /// field) is a projection of the `below` tuple. The case splits of the
    /// body (the `I.rec`/`J.rec` applications produced by the match
    /// compiler) are generalized over `below` (Lean's
    /// `MatcherApp.addArg`), so that in each branch its type is refined to
    /// the constructor and unfolds to the motive at the subterms.
    #[allow(clippy::too_many_arguments)]
    fn try_brecon(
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
        let brec = ind.str("brecOn");
        if iv.all.len() > 1 || iv.nnested > 0 {
            // Handled by `block_structural`.
            return Ok(Err(format!("`{ind}` is a mutual or nested inductive type")));
        }
        if !env.contains(&brec) || !env.contains(&ind.str("below")) {
            return Ok(Err(format!("`{ind}` has no `brecOn`")));
        }
        let np = iv.nparams as usize;
        let params = targs[..np].to_vec();
        let nonfixed: Vec<FVarId> = args[fixed..].iter().filter_map(|a| a.as_fvar()).collect();
        if params.iter().any(|p| has_any_fvar(p, &nonfixed)) {
            return Ok(Err("its type's parameters depend on varying arguments".into()));
        }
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
        let u = self.get_level(&motive_body, span)?;
        let u = self.meta.instantiate_level_mvars(&u);
        let mut blv = vec![u];
        blv.extend(lvls);
        let mut bargs = params.clone();
        bargs.push(motive.clone());
        bargs.extend(gen_.iter().cloned());
        let below_ty = Expr::apps(Expr::cnst(ind.str("below"), blv.clone()), bargs.clone());
        let len = self.meta.num_locals();
        let b = self.meta.push_local(Name::from("below✝"), BinderInfo::Default, below_ty);
        let cx = BrecCtx {
            fns: vec![BrecFn { f: fid, nargs: args.len(), i, idx_pos, motive: 0, group: (0, 1), prop: false }],
            fixed_args: args[..fixed].to_vec(),
            motives: vec![motive.clone()],
            span,
        };
        let r = self.brec_walk(&cx, body, &b);
        let r = match r {
            Ok(body2) => {
                let mut fv = gen_.clone();
                fv.push(b.clone());
                fv.extend(others.iter().cloned());
                let ff = self.meta.mk_lambda_fvars(&fv, &body2).map_err(|e| self.merr(span, e));
                ff.map(|ff| {
                    let mut a = params;
                    a.push(motive);
                    a.extend(gen_);
                    a.push(ff);
                    a.extend(others);
                    self.brecon_used = true;
                    Ok(Expr::apps(Expr::cnst(brec, blv), a))
                })
            }
            Err(why) => Ok(Err(why)),
        };
        self.meta.pop_locals_to(len);
        r
    }

    /// Replace the recursive calls in `e` by projections of `b` (the
    /// `below` local in scope), generalizing case splits over `b`.
    pub(crate) fn brec_walk(&mut self, cx: &BrecCtx, e: &Expr, b: &Expr) -> Result<Expr, String> {
        if !has_any_fvar(e, &cx.fids()) {
            return Ok(e.clone());
        }
        match e.kind() {
            ExprKind::FVar(_) => Err("the recursive function is used without arguments".into()),
            ExprKind::App(..) => {
                let (h, args) = e.get_app_fn_args();
                if let Some(j) = h.as_fvar().and_then(|x| cx.fns.iter().position(|f| f.f == x)) {
                    let mut new_args = Vec::new();
                    for a in &args {
                        new_args.push(self.brec_walk(cx, a, b)?);
                    }
                    return self.brec_call(cx, j, &new_args, b);
                }
                if let Some(r) = self.brec_add_arg(cx, h, &args, b)? {
                    return Ok(r);
                }
                let mut out = self.brec_walk(cx, h, b)?;
                for a in &args {
                    out = Expr::app(out, self.brec_walk(cx, a, b)?);
                }
                Ok(out)
            }
            ExprKind::Lam(..) | ExprKind::Pi(..) => {
                let is_lam = e.is_lambda();
                let len = self.meta.num_locals();
                let mut xs = Vec::new();
                let mut cur = e.clone();
                let r = (|| {
                    loop {
                        let (nm, bi, dom, bd) = match cur.kind() {
                            ExprKind::Lam(nm, bi, dom, bd) if is_lam => (nm.clone(), *bi, dom.clone(), bd.clone()),
                            ExprKind::Pi(nm, bi, dom, bd) if !is_lam => (nm.clone(), *bi, dom.clone(), bd.clone()),
                            _ => break,
                        };
                        let dom = self.brec_walk(cx, &dom, b)?;
                        let x = self.meta.push_local(nm, bi, dom);
                        cur = bd.instantiate1(&x);
                        xs.push(x);
                    }
                    let body = self.brec_walk(cx, &cur, b)?;
                    let r = if is_lam { self.meta.mk_lambda_fvars(&xs, &body) } else { self.meta.mk_pi_fvars(&xs, &body) };
                    r.map_err(|er| er.to_string())
                })();
                self.meta.pop_locals_to(len);
                r
            }
            ExprKind::Let(nm, t, v, bd) => {
                let t2 = self.brec_walk(cx, t, b)?;
                let v2 = self.brec_walk(cx, v, b)?;
                let len = self.meta.num_locals();
                let x = self.meta.push_let(nm.clone(), t2, v2);
                let r = (|| {
                    let body = self.brec_walk(cx, &bd.instantiate1(&x), b)?;
                    self.meta.mk_lambda_fvars(std::slice::from_ref(&x), &body).map_err(|er| er.to_string())
                })();
                self.meta.pop_locals_to(len);
                r
            }
            ExprKind::Proj(s, k, x) => Ok(Expr::proj(s.clone(), *k, self.brec_walk(cx, x, b)?)),
            ExprKind::MVar(_) => {
                let v = self.instantiate(e);
                if v == *e { Ok(v) } else { self.brec_walk(cx, &v, b) }
            }
            _ => Ok(e.clone()),
        }
    }

    /// `J.rec ps motives minors is y rest` whose discriminant `y` (or an
    /// index) occurs in the type of `b`: add `b` as an extra argument right
    /// after the major premise, so each branch gets its own refined `b`.
    /// For a mutual or nested `J` the other motives are the constant
    /// `PUnit` (the match compiler's `casesOn`), rebuilt at the new level.
    /// `None` if the application is not such a case split.
    fn brec_add_arg(&mut self, cx: &BrecCtx, h: &Expr, args: &[Expr], b: &Expr) -> Result<Option<Expr>, String> {
        let Some((rn, rls)) = h.as_const() else { return Ok(None) };
        let env = self.env();
        let Some(ConstantInfo::Recursor(rv)) = env.get(rn) else { return Ok(None) };
        let mi = rv.major_idx() as usize;
        if args.len() <= mi {
            return Ok(None);
        }
        let Some(layout) = crate::util::rec_layout(rv) else { return Ok(None) };
        let Some(ConstantInfo::Inductive(jv)) = env.get(&rv.induct) else { return Ok(None) };
        let (np, nm, ni, nminors) = (rv.nparams as usize, rv.nmotives as usize, rv.nindices as usize, rv.nminors as usize);
        let gens: Vec<Expr> = args[mi - ni..=mi].to_vec();
        let Some(gen_ids) = gens.iter().map(|g| g.as_fvar()).collect::<Option<Vec<FVarId>>>() else {
            return Ok(None);
        };
        let bid = b.as_fvar().expect("local");
        let bty = match self.meta.lctx().get(bid) {
            Some(d) => d.ty.clone(),
            None => return Ok(None),
        };
        let bty = self.instantiate(&bty);
        if !has_any_fvar(&bty, &gen_ids) {
            return Ok(None);
        }
        if rv.cval.lparams.len() <= jv.cval.lparams.len() {
            return Err("a case split on a proof cannot refine the recursion".into());
        }
        let rest_ids: Vec<FVarId> = args[mi + 1..].iter().flat_map(crate::util::collect_fvars).collect();
        if has_any_fvar(&bty, &rest_ids) {
            return Err("unsupported dependent case split".into());
        }
        let own = layout.own;
        let motive = &args[np + own];
        let span = cx.span;
        // New motive: fun is y => Π (b : B[is, y]), M is y.
        let len = self.meta.num_locals();
        let r = (|| -> Result<Option<Expr>, String> {
            let mut gs = Vec::new();
            let mut mb = motive.clone();
            for _ in 0..=ni {
                let ExprKind::Lam(n, bi, d, bd) = mb.kind() else { return Ok(None) };
                let g = self.meta.push_local(n.clone(), *bi, d.clone());
                mb = bd.instantiate1(&g);
                gs.push(g);
            }
            let bt = bty.abstract_fvars(&gen_ids).instantiate_rev(&gs);
            let b2 = self.meta.push_local(Name::from("below✝"), BinderInfo::Default, bt);
            let nmb = self.meta.mk_pi_fvars(std::slice::from_ref(&b2), &mb).map_err(|e| e.to_string())?;
            let lvl = self.get_level(&nmb, span).map_err(|e| e.msg)?;
            let lvl = self.meta.instantiate_level_mvars(&lvl);
            self.meta.pop_locals_to(len + gs.len());
            let new_motive = self.meta.mk_lambda_fvars(&gs, &nmb).map_err(|e| e.to_string())?;
            self.meta.pop_locals_to(len);
            let mut nls = rls.to_vec();
            nls[0] = lvl;
            let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &nls);
            for a in &args[..np] {
                let ExprKind::Pi(_, _, _, bd) = rty.kind() else { return Err("unexpected recursor type".into()) };
                rty = bd.instantiate1(a);
            }
            let mut new_motives = Vec::new();
            for j in 0..nm {
                let ExprKind::Pi(_, _, d, bd) = rty.kind() else { return Err("unexpected recursor type".into()) };
                let m = if j == own {
                    new_motive.clone()
                } else {
                    crate::util::const_motive(d).ok_or("unexpected recursor type")?
                };
                rty = bd.instantiate1(&m);
                new_motives.push(m);
            }
            let mut new_minors = Vec::new();
            for j in 0..nminors {
                let ExprKind::Pi(_, _, d, bd) = rty.kind() else { return Err("unexpected recursor type".into()) };
                let d = d.clone();
                rty = bd.clone();
                let (owner, ctor) = layout.minors[j].clone();
                if owner != own {
                    let mut n = 0;
                    let mut t = &d;
                    while let ExprKind::Pi(_, _, _, b) = t.kind() {
                        n += 1;
                        t = b;
                    }
                    new_minors.push(crate::util::const_minor(&d, n).ok_or("unexpected recursor type")?);
                    continue;
                }
                let ConstantInfo::Constructor(cv) = env.get(&ctor).ok_or("unknown constructor")? else {
                    return Err("unexpected constructor".into());
                };
                let nf = cv.nfields as usize;
                let len2 = self.meta.num_locals();
                let r = (|| -> Result<Expr, String> {
                    let mut ys = Vec::new();
                    let mut t = d.clone();
                    while let ExprKind::Pi(n, bi, dd, bd) = t.kind() {
                        let y = self.meta.push_local(n.clone(), *bi, crate::util::head_beta_pis(dd));
                        t = bd.instantiate1(&y);
                        ys.push(y);
                    }
                    let concl = head_beta(&t);
                    let ExprKind::Pi(n, bi, bd_ty, _) = concl.kind() else {
                        return Err("internal: refined motive is not a Π".into());
                    };
                    let b3 = self.meta.push_local(n.clone(), *bi, bd_ty.clone());
                    let old = beta(&args[np + nm + j], &ys);
                    let ih_ids: Vec<FVarId> = ys[nf.min(ys.len())..].iter().filter_map(|y| y.as_fvar()).collect();
                    if has_any_fvar(&old, &ih_ids) {
                        return Err("a case split uses its induction hypotheses".into());
                    }
                    let inner = self.brec_walk(cx, &old, &b3)?;
                    let mut all = ys.clone();
                    all.push(b3);
                    self.meta.mk_lambda_fvars(&all, &inner).map_err(|e| e.to_string())
                })();
                self.meta.pop_locals_to(len2);
                new_minors.push(r?);
            }
            let mut out: Vec<Expr> = args[..np].to_vec();
            out.extend(new_motives);
            out.extend(new_minors);
            out.extend(args[np + nm + nminors..=mi].iter().cloned());
            out.push(b.clone());
            for a in &args[mi + 1..] {
                out.push(self.brec_walk(cx, a, b)?);
            }
            Ok(Some(Expr::apps(Expr::cnst(rn.clone(), nls), out)))
        })();
        self.meta.pop_locals_to(len);
        r
    }

    /// A recursive call `fⱼ as` (arguments already processed): the
    /// component of `b` for the call's structural argument, applied to the
    /// rest.
    fn brec_call(&mut self, cx: &BrecCtx, j: usize, new_args: &[Expr], b: &Expr) -> Result<Expr, String> {
        let fun = &cx.fns[j];
        let n = fun.nargs;
        if new_args.len() < n {
            return Err("partial application of the recursive function".into());
        }
        for (k, a) in cx.fixed_args.iter().enumerate() {
            if new_args[k] != *a {
                return Err("a fixed argument changes in a recursive call".into());
            }
        }
        let target = new_args[fun.i].clone();
        let tidx: Vec<Expr> = fun.idx_pos.iter().map(|p| new_args[*p].clone()).collect();
        let bid = b.as_fvar().expect("local");
        let bty = self.meta.lctx().get(bid).map(|d| d.ty.clone()).ok_or("internal: below")?;
        let bty = self.instantiate(&bty);
        let len = self.meta.num_locals();
        let mut cs = Vec::new();
        for m in &cx.motives {
            let mty = match self.meta.infer_type(m) {
                Ok(t) => t,
                Err(e) => {
                    self.meta.pop_locals_to(len);
                    return Err(e.to_string());
                }
            };
            cs.push(self.meta.push_local(Name::from("motive✝"), BinderInfo::Default, mty));
        }
        let motives = cx.motives.clone();
        let bty_c = bty.replace(&mut |s, _| motives.iter().position(|m| m == s).map(|k| cs[k].clone()));
        let found = self.brec_find(&cs[fun.motive], b.clone(), &bty_c, &target, &tidx, 0);
        self.meta.pop_locals_to(len);
        let Some(proj) = found else {
            let t = self.pp(&target);
            return Err(format!(
                "the recursive call has argument `{t}` here, which is not a strict subterm of the matched argument"
            ));
        };
        let proj = tuple_proj(proj, fun.group.0, fun.group.1, fun.prop);
        let fixed = cx.fixed_args.len();
        let mut rest: Vec<Expr> =
            (fixed..n).filter(|k| *k != fun.i && !fun.idx_pos.contains(k)).map(|k| new_args[k].clone()).collect();
        rest.extend(new_args[n..].iter().cloned());
        Ok(Expr::apps(proj, rest))
    }

    /// Search the `below` tuple `e : ty` (motives replaced by locals) for
    /// the component `c tidx target`.
    fn brec_find(&mut self, c: &Expr, e: Expr, ty: &Expr, target: &Expr, tidx: &[Expr], depth: usize) -> Option<Expr> {
        if depth > 64 {
            return None;
        }
        let w = self.meta.whnf(ty);
        let (h, a) = w.get_app_fn_args();
        if h == c {
            let (js, t) = a.split_at(a.len().checked_sub(1)?);
            if t[0] == *target && js == tidx {
                return Some(e);
            }
            let ok = self.meta.is_def_eq(&t[0], target).unwrap_or(false)
                && js.iter().zip(tidx).all(|(x, y)| x == y);
            return ok.then_some(e);
        }
        if h.is_const_named(&Name::from("PProd")) && a.len() == 2 {
            let p0 = Expr::proj(Name::from("PProd"), 0, e.clone());
            if let Some(r) = self.brec_find(c, p0, &a[0], target, tidx, depth + 1) {
                return Some(r);
            }
            let p1 = Expr::proj(Name::from("PProd"), 1, e);
            return self.brec_find(c, p1, &a[1], target, tidx, depth + 1);
        }
        None
    }
}

/// Prove the unfolding equation `stmt = ∀ xs, f xs = rhs` of a definition
/// compiled through `brecOn` (`f` is already a constant of `env`): split
/// along the case tree of `rhs` (the `J.rec` applications the match
/// compiler produced, on locals), generalizing the equation, until both
/// sides agree definitionally (`Eq.refl`): on constructors, `f` unfolds by
/// `brecOn`'s iota rule to the same branch as `rhs`.
pub(crate) fn prove_unfold_eq(
    env: &kernel::Environment,
    st: &crate::state::State,
    lparams: &[Name],
    stmt: &Expr,
) -> Option<Expr> {
    let mut el = Elab::new(env, st);
    el.meta.lparams = lparams.to_vec();
    el.level_names = lparams.to_vec();
    let mut xs = Vec::new();
    let mut t = stmt.clone();
    while let ExprKind::Pi(n, bi, d, b) = t.kind() {
        let x = el.meta.push_local(n.clone(), *bi, d.clone());
        t = b.instantiate1(&x);
        xs.push(x);
    }
    let (eqh, eargs) = t.get_app_fn_args();
    let (en, els) = eqh.as_const()?;
    if *en != Name::from("Eq") || eargs.len() != 3 {
        return None;
    }
    let lvl = els.first()?.clone();
    let p = el.prove_eq_cases(&eargs[0], &lvl, &eargs[1], &eargs[2], 0)?;
    let p = el.meta.mk_lambda_fvars(&xs, &p).ok()?;
    el.meta.pop_locals_to(0);
    el.meta.kernel_check(&p, Some(stmt)).ok()?;
    Some(p)
}

impl<'a> Elab<'a> {
    fn prove_eq_cases(&mut self, ty: &Expr, lvl: &Level, l: &Expr, r: &Expr, depth: usize) -> Option<Expr> {
        if depth > 256 {
            return None;
        }
        let env = self.env();
        let (h, args) = r.get_app_fn_args();
        if let Some((rn, rls)) = h.as_const()
            && let Some(ConstantInfo::Recursor(rv)) = env.get(rn)
            && args.len() > rv.major_idx() as usize
            && let Some(ConstantInfo::Inductive(jv)) = env.get(&rv.induct)
            && let Some(layout) = crate::util::rec_layout(rv)
        {
            let mi = rv.major_idx() as usize;
            let (np, nm, ni, nminors) = (rv.nparams as usize, rv.nmotives as usize, rv.nindices as usize, rv.nminors as usize);
            let gens: Vec<Expr> = args[mi - ni..=mi].to_vec();
            let is_local = |me: &Self, e: &Expr| {
                e.as_fvar().and_then(|id| me.meta.lctx().get(id)).is_some_and(|d| !d.is_let())
            };
            if gens.iter().all(|g| is_local(self, g)) {
                let mut dep_ids: Vec<FVarId> = gens.iter().filter_map(|g| g.as_fvar()).collect();
                let mut deps = Vec::new();
                for a in &args[mi + 1..] {
                    let Some(id) = a.as_fvar().filter(|_| is_local(self, a)) else { break };
                    let aty = self.meta.lctx().get(id).map(|d| d.ty.clone())?;
                    let aty = self.instantiate(&aty);
                    if !has_any_fvar(&aty, &dep_ids) {
                        break;
                    }
                    dep_ids.push(id);
                    deps.push(a.clone());
                }
                let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![lvl.clone()]), [ty.clone(), l.clone(), r.clone()]);
                let body = self.meta.mk_pi_fvars(&deps, &eq).ok()?;
                let motive = self.meta.mk_lambda_fvars(&gens, &body).ok()?;
                let mut nls = rls.to_vec();
                if rv.cval.lparams.len() > jv.cval.lparams.len() {
                    nls[0] = Level::zero();
                }
                let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &nls);
                for a in &args[..np] {
                    let ExprKind::Pi(_, _, _, b) = rty.kind() else { return None };
                    rty = b.instantiate1(a);
                }
                // The other motives of a mutual or nested recursor are constant.
                let mut motives = Vec::new();
                for j in 0..nm {
                    let ExprKind::Pi(_, _, d, b) = rty.kind() else { return None };
                    let m = if j == layout.own { motive.clone() } else { crate::util::const_motive(d)? };
                    rty = b.instantiate1(&m);
                    motives.push(m);
                }
                let mut minors = Vec::new();
                for k in 0..nminors {
                    let ExprKind::Pi(_, _, d, b) = rty.kind() else { return None };
                    let d = d.clone();
                    rty = b.clone();
                    if layout.minors[k].0 != layout.own {
                        let mut n = 0;
                        let mut t = &d;
                        while let ExprKind::Pi(_, _, _, b) = t.kind() {
                            n += 1;
                            t = b;
                        }
                        minors.push(crate::util::const_minor(&d, n)?);
                        continue;
                    }
                    let len = self.meta.num_locals();
                    let m = (|| {
                        let mut ys = Vec::new();
                        let mut t = d.clone();
                        while let ExprKind::Pi(n, bi, dd, b) = t.kind() {
                            let y = self.meta.push_local(n.clone(), *bi, crate::util::head_beta_pis(dd));
                            t = b.instantiate1(&y);
                            ys.push(y);
                        }
                        let mut concl = head_beta(&t);
                        for _ in &deps {
                            let ExprKind::Pi(n, bi, dd, b) = concl.kind() else { return None };
                            let y = self.meta.push_local(n.clone(), *bi, dd.clone());
                            concl = b.instantiate1(&y);
                            ys.push(y);
                        }
                        let (_, ea) = concl.get_app_fn_args();
                        if ea.len() != 3 {
                            return None;
                        }
                        let r2 = self.meta.whnf_core(&ea[2]);
                        let sub = self.prove_eq_cases(&ea[0], lvl, &ea[1], &r2, depth + 1)?;
                        self.meta.mk_lambda_fvars(&ys, &sub).ok()
                    })();
                    self.meta.pop_locals_to(len);
                    minors.push(m?);
                }
                let mut out: Vec<Expr> = args[..np].to_vec();
                out.extend(motives);
                out.extend(minors);
                out.extend(gens);
                out.extend(deps);
                return Some(Expr::apps(Expr::cnst(rn.clone(), nls), out));
            }
        }
        if self.meta.is_def_eq(l, r).unwrap_or(false) {
            return Some(Expr::apps(Expr::cnst(Name::from_dotted("Eq.refl"), vec![lvl.clone()]), [ty.clone(), l.clone()]));
        }
        None
    }
}
