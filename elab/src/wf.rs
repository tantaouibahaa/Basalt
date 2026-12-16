//! Well-founded recursion on a `Nat` measure (Lean's `termination_by` /
//! `decreasing_by`), compiled through `WellFounded.fix Nat.lt_wfRel`.
//!
//! For a definition `f A : B` (`A` = the binders and the arguments the
//! equations match on) with measure `μ A : Nat` (from `termination_by`, or
//! else each `Nat` argument in turn):
//!
//! 1. The body is elaborated again with two extra locals after `A`:
//!    `n : Nat` and `h : μ A = n`. The match compiler reverts `h` (it
//!    depends on the discriminants), so in each branch it reads
//!    `μ pattern = n`: the information the decreasing proofs need.
//! 2. With `C m := Π A, μ A = m → B` and a local `rec : Π m, m < n → C m`,
//!    every recursive call `f as` becomes `rec (μ as) p as rfl`, where
//!    `p : μ as < n` is `Eq.subst h' q` for the innermost hypothesis
//!    `h' : L = n` in scope and `q : μ as < L`, proved by the
//!    `decreasing_by` tactic (default: `omega`, then `Nat.mod_lt`,
//!    `assumption`, `simp_all`) through the tactic framework. An `ite`
//!    containing recursive calls is turned into a `dite` first, so the
//!    branch condition is a hypothesis.
//! 3. `F := fun n rec A h => body'` and
//!    `f := fun A => WellFounded.fix Nat.lt_wfRel C F (μ A) A rfl`.
//! 4. `f.eq_def : ∀ A, f A = body[n := μ A, h := rfl]` (with the recursive
//!    calls to `f` itself) is proved by `WellFounded.fix_eq` applied to the
//!    arguments (`congrFun`), the rest being definitional unfolding.
//!
//! The definition does not reduce by evaluation in the kernel: `fix`
//! unfolds to `Acc.rec` on a proof of accessibility, which is stuck.

use crate::diag::{EResult, ElabError};
use crate::mctx::MVarKind;
use crate::term::Elab;
use crate::util::{beta, has_any_fvar, head_beta};
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use syntax::{Decl, DeclValue, Span, TacticSeq, TermKind};

/// The compiled definition (in the context of the declaration's binders)
/// and its unfolding equation (type and proof, mentioning the local `f`).
pub(crate) struct WfOut {
    pub value: Expr,
    pub eq_def: (Expr, Expr),
}

/// A function whose recursive calls are replaced: `f as` becomes
/// `rec (μ as) p as rfl`, or, in a mutual block whose motive is a `PProd`
/// of the functions' motives, `(rec (μ as) p).j as rfl` (`proj` = `(j, k)`
/// for the `j`-th of `k` functions).
pub(crate) struct WfTarget {
    pub f: FVarId,
    pub nargs: usize,
    pub mu_lam: Expr,
    pub proj: Option<(usize, usize)>,
}

pub(crate) struct WfCtx {
    pub targets: Vec<WfTarget>,
    pub rec: Expr,
    pub n: Expr,
    pub tactics: TacticSeq,
    pub user_tactic: bool,
    pub span: Span,
}

impl WfCtx {
    fn fids(&self) -> Vec<FVarId> {
        self.targets.iter().map(|t| t.f).collect()
    }
}

/// The `j`-th component of a right-nested `PProd` of `k` components.
pub(crate) fn pprod_proj(e: Expr, j: usize, k: usize) -> Expr {
    let pp = Name::from("PProd");
    let mut e = e;
    for _ in 0..j {
        e = Expr::proj(pp.clone(), 1, e);
    }
    if j + 1 < k { Expr::proj(pp, 0, e) } else { e }
}

pub(crate) fn c0(n: &str) -> Expr {
    Expr::cnst(Name::from_dotted(n), Vec::new())
}

pub(crate) fn nat() -> Expr {
    c0("Nat")
}

pub(crate) fn eq_nat(a: Expr, b: Expr) -> Expr {
    Expr::apps(Expr::cnst(Name::from("Eq"), vec![Level::one()]), [nat(), a, b])
}

pub(crate) fn refl_nat(a: Expr) -> Expr {
    Expr::apps(Expr::cnst(Name::from_dotted("Eq.refl"), vec![Level::one()]), [nat(), a])
}

fn lt_nat(a: Expr, b: Expr) -> Expr {
    Expr::apps(Expr::cnst(Name::from_dotted("LT.lt"), vec![Level::zero()]), [nat(), c0("instLTNat"), a, b])
}

/// `first | omega | (apply Nat.mod_lt; omega) | assumption | ...`.
pub(crate) fn default_decreasing_tactic() -> Option<TacticSeq> {
    let src = "example : True := by\n  first\n  | omega\n  | (apply Nat.mod_lt; omega)\n  | assumption\n  | (simp_all; omega)\n  | simp_all\n";
    let (m, _) = syntax::parse_file(src);
    let c = m.commands.first()?;
    let syntax::CommandKind::Decl(d) = &c.kind else { return None };
    let DeclValue::Term(t) = &d.value else { return None };
    match &t.kind {
        TermKind::By(seq) => Some(seq.clone()),
        _ => None,
    }
}

impl<'a> Elab<'a> {
    pub(crate) fn wf_recursion(&mut self, d: &Decl, f: &Expr, xs: &[Expr], ty: &Expr, span: Span) -> EResult<WfOut> {
        for c in ["WellFounded.fix", "WellFounded.fix_eq", "Nat.lt_wfRel", "LT.lt", "instLTNat", "congrFun", "Eq.subst"] {
            if !self.env().contains(&Name::from_dotted(c)) {
                return Err(ElabError::new(span, format!("well-founded recursion needs `{c}`, which is not declared")));
            }
        }
        if self.tactics.is_none() {
            return Err(ElabError::new(span, "well-founded recursion needs the tactic framework"));
        }
        let len = self.meta.num_locals();
        let r = self.wf_core(d, f, xs, ty, span);
        self.meta.pop_locals_to(len);
        r
    }

    fn wf_core(&mut self, d: &Decl, f: &Expr, xs: &[Expr], ty: &Expr, span: Span) -> EResult<WfOut> {
        let k = match &d.value {
            DeclValue::Equations(alts) => alts.first().and_then(|a| a.pats.first()).map_or(0, |p| p.len()),
            DeclValue::Term(_) => 0,
            _ => return Err(ElabError::new(span, "well-founded recursion: unsupported definition body")),
        };
        let mut ys = Vec::new();
        let mut t = self.instantiate(ty);
        for _ in 0..k {
            let w = self.whnf(&t);
            let ExprKind::Pi(nm, bi, dom, b) = w.kind() else {
                return Err(ElabError::new(span, "too many patterns"));
            };
            let name = if nm.is_anon() { Name::from("x✝") } else { Name::from(format!("{nm}✝").as_str()) };
            let y = self.meta.push_local(name, *bi, dom.clone());
            t = b.instantiate1(&y);
            ys.push(y);
        }
        let b_ty = t;
        let args: Vec<Expr> = xs.iter().chain(ys.iter()).cloned().collect();
        let measures: Vec<(Expr, String)> = match &d.termination_by {
            Some(tb) => vec![(self.elab_measure(tb, &args)?, "the `termination_by` measure".to_string())],
            None => {
                let mut ms = Vec::new();
                for a in &args {
                    let aty = self.meta.infer_type(a).map_err(|e| self.merr(span, e))?;
                    if self.whnf(&aty).is_const_named(&Name::from("Nat")) {
                        let nm = a.as_fvar().and_then(|x| self.meta.lctx().get(x).map(|d| d.name.clone()));
                        ms.push((a.clone(), format!("argument `{}`", nm.map(|n| n.to_string()).unwrap_or_default())));
                    }
                }
                ms
            }
        };
        if measures.is_empty() {
            return Err(ElabError::new(
                span,
                "well-founded recursion: no `Nat` argument to use as the decreasing measure (use `termination_by`)",
            ));
        }
        let tactics = match &d.decreasing_by {
            Some(t) => t.clone(),
            None => default_decreasing_tactic().ok_or_else(|| ElabError::new(span, "internal: default tactic"))?,
        };
        let mut fails = Vec::new();
        for (mu, desc) in measures {
            let snap = self.snapshot();
            let len = self.meta.num_locals();
            match self.wf_attempt(d, f, &args, &ys, &b_ty, &mu, &tactics, span) {
                Ok(out) => return Ok(out),
                Err(e) => {
                    self.restore_snapshot(&snap);
                    self.meta.pop_locals_to(len);
                    fails.push(format!("with {desc}: {}", e.msg));
                }
            }
        }
        Err(ElabError::new(span, format!("well-founded recursion failed:\n{}", fails.join("\n"))))
    }

    /// The `termination_by` measure: a `Nat` term over the arguments, or a
    /// function of the trailing ones (`termination_by x y => e`).
    pub(crate) fn elab_measure(&mut self, tb: &syntax::Term, args: &[Expr]) -> EResult<Expr> {
        // `termination_by x y => e`: the names refer to the trailing arguments.
        if let TermKind::Fun { binders, body } = &tb.kind {
            let mut names = Vec::new();
            for b in binders {
                match b {
                    syntax::FunBinder::Binder(b) if b.ty.is_none() => names.extend(b.names.iter().map(|n| n.dotted())),
                    _ => return Err(ElabError::new(tb.span, "`termination_by`: expected `x y => measure`")),
                }
            }
            if names.len() > args.len() {
                return Err(ElabError::new(tb.span, "`termination_by`: too many binders"));
            }
            let n0 = self.ctx.aliases.len();
            for (n, a) in names.iter().zip(&args[args.len() - names.len()..]) {
                let base = self.meta.num_locals();
                self.ctx.aliases.push((n.clone(), a.clone(), base));
            }
            let r = self.elab_measure(body, args);
            self.ctx.aliases.truncate(n0);
            return r;
        }
        let e = self.elab_term(tb, None)?;
        self.synthesize(true, tb.span)?;
        let e = self.instantiate(&e);
        let mut ety = self.meta.infer_type(&e).map_err(|er| self.merr(tb.span, er))?;
        let mut nbind = 0;
        loop {
            let w = self.whnf(&ety);
            match w.kind() {
                ExprKind::Pi(_, _, _, b) => {
                    nbind += 1;
                    ety = b.clone();
                }
                _ => break,
            }
        }
        let mu = if nbind == 0 {
            e
        } else if nbind <= args.len() {
            head_beta(&beta(&e, &args[args.len() - nbind..]))
        } else {
            return Err(ElabError::new(tb.span, "`termination_by`: too many binders"));
        };
        let mty = self.meta.infer_type(&mu).map_err(|er| self.merr(tb.span, er))?;
        if !self.whnf(&mty).is_const_named(&Name::from("Nat")) {
            let s = self.pp(&mty);
            return Err(ElabError::new(tb.span, format!("`termination_by`: only measures of type `Nat` are supported, got\n  {s}")));
        }
        Ok(mu)
    }

    #[allow(clippy::too_many_arguments)]
    fn wf_attempt(
        &mut self,
        d: &Decl,
        f: &Expr,
        args: &[Expr],
        ys: &[Expr],
        b_ty: &Expr,
        mu: &Expr,
        tactics: &TacticSeq,
        span: Span,
    ) -> EResult<WfOut> {
        let nerr = self.errors.len();
        let n = self.meta.push_local(Name::from("n✝"), BinderInfo::Default, nat());
        let h = self.meta.push_local(Name::from("h✝"), BinderInfo::Default, eq_nat(mu.clone(), n.clone()));
        let body = match &d.value {
            DeclValue::Equations(alts) => self.match_core(ys.to_vec(), alts, b_ty.clone(), span)?,
            DeclValue::Term(t) => self.elab_term_ensuring(t, Some(b_ty))?,
            _ => unreachable!("checked"),
        };
        self.synthesize(true, span)?;
        if self.errors.len() > nerr {
            let e = self.errors[nerr].clone();
            return Err(e);
        }
        let body = self.instantiate(&body);
        // C m := Π A, μ A = m → B
        let len = self.meta.num_locals();
        let m = self.meta.push_local(Name::from("m"), BinderInfo::Default, nat());
        let arrow = Expr::pi(Name::from("h"), BinderInfo::Default, eq_nat(mu.clone(), m.clone()), b_ty.clone());
        let c_body = self.meta.mk_pi_fvars(args, &arrow).map_err(|e| self.merr(span, e))?;
        let v_level = self.get_level(&c_body, span)?;
        let c_lam = self.meta.mk_lambda_fvars(std::slice::from_ref(&m), &c_body).map_err(|e| self.merr(span, e))?;
        let nat_lt = |a: Expr, b: Expr| Expr::apps(c0("Nat.lt"), [a, b]);
        let rec_ty = Expr::arrow(nat_lt(m.clone(), n.clone()), c_body.clone());
        let rec_ty = self.meta.mk_pi_fvars(std::slice::from_ref(&m), &rec_ty).map_err(|e| self.merr(span, e))?;
        self.meta.pop_locals_to(len);
        let rec = self.meta.push_local(Name::from("rec✝"), BinderInfo::Default, rec_ty);
        let mu_lam = self.meta.mk_lambda_fvars(args, mu).map_err(|e| self.merr(span, e))?;
        let fid = f.as_fvar().expect("local");
        let target = WfTarget { f: fid, nargs: args.len(), mu_lam, proj: None };
        let mut cx = WfCtx {
            targets: vec![target],
            rec: rec.clone(),
            n: n.clone(),
            tactics: tactics.clone(),
            user_tactic: d.decreasing_by.is_some(),
            span,
        };
        let body2 = self.wf_replace(&mut cx, &body)?;
        let body2 = self.instantiate(&body2);
        if has_any_fvar(&body2, &[fid]) {
            return Err(ElabError::new(span, "unsupported recursive occurrence (recursive calls must be applied to all arguments)"));
        }
        let mut fvars = vec![n.clone(), rec];
        fvars.extend(args.iter().cloned());
        fvars.push(h.clone());
        let ff = self.meta.mk_lambda_fvars(&fvars, &body2).map_err(|e| self.merr(span, e))?;
        // f := fun ys => WellFounded.fix Nat.lt_wfRel C F (μ A) A rfl
        let hwf = c0("Nat.lt_wfRel");
        let fix_head = |lvl: &Level| Expr::cnst(Name::from_dotted("WellFounded.fix"), vec![Level::one(), lvl.clone()]);
        let fix_args = |x: Expr| [nat(), c_lam.clone(), c0("Nat.lt"), hwf.clone(), ff.clone(), x];
        let fix_mu = Expr::apps(fix_head(&v_level), fix_args(mu.clone()));
        let mut val_body = Expr::apps(fix_mu.clone(), args.iter().cloned());
        val_body = Expr::app(val_body, refl_nat(mu.clone()));
        let value = self.meta.mk_lambda_fvars(ys, &val_body).map_err(|e| self.merr(span, e))?;
        // f.eq_def
        let nh = self.meta.mk_lambda_fvars(&[n.clone(), h.clone()], &body).map_err(|e| self.merr(span, e))?;
        let rhs = head_beta(&beta(&nh, &[mu.clone(), refl_nat(mu.clone())]));
        let b_level = self.get_level(b_ty, span)?;
        let lhs = Expr::apps(f.clone(), args.iter().cloned());
        let stmt = Expr::apps(Expr::cnst(Name::from("Eq"), vec![b_level]), [b_ty.clone(), lhs, rhs]);
        let stmt = self.meta.mk_pi_fvars(ys, &stmt).map_err(|e| self.merr(span, e))?;
        let fix_eq = Expr::apps(
            Expr::cnst(Name::from_dotted("WellFounded.fix_eq"), vec![Level::one(), v_level.clone()]),
            fix_args(mu.clone()),
        );
        let lam_y = {
            let fix_y = Expr::apps(fix_head(&v_level), fix_args(Expr::bvar(1)));
            Expr::lam(
                Name::from("y"),
                BinderInfo::Default,
                nat(),
                Expr::lam(Name::from("x✝"), BinderInfo::Default, nat_lt(Expr::bvar(0), mu.clone()), fix_y),
            )
        };
        let mut l = fix_mu;
        let mut r = Expr::apps(ff.clone(), [mu.clone(), lam_y]);
        let mut pf = fix_eq;
        let mut fty = head_beta(&Expr::app(c_lam.clone(), mu.clone()));
        let mut all: Vec<Expr> = args.to_vec();
        all.push(refl_nat(mu.clone()));
        for a in all {
            let w = self.whnf(&fty);
            let ExprKind::Pi(nm, bi, dom, b) = w.kind() else {
                return Err(ElabError::new(span, "internal: equation lemma"));
            };
            let u = self.get_level(dom, span)?;
            let bt = b.instantiate1(&a);
            let v = self.get_level(&bt, span)?;
            let beta_fn = Expr::lam(nm.clone(), *bi, dom.clone(), b.clone());
            pf = Expr::apps(
                Expr::cnst(Name::from("congrFun"), vec![u, v]),
                [dom.clone(), beta_fn, l.clone(), r.clone(), pf, a.clone()],
            );
            l = Expr::app(l, a.clone());
            r = Expr::app(r, a);
            fty = bt;
        }
        let proof = self.meta.mk_lambda_fvars(ys, &pf).map_err(|e| self.merr(span, e))?;
        Ok(WfOut { value, eq_def: (stmt, proof) })
    }

    pub(crate) fn wf_replace(&mut self, cx: &mut WfCtx, e: &Expr) -> EResult<Expr> {
        let fids = cx.fids();
        if !has_any_fvar(e, &fids) {
            return Ok(e.clone());
        }
        match e.kind() {
            ExprKind::App(..) => {
                let (head, args) = e.get_app_fn_args();
                if let Some(ti) = cx.targets.iter().position(|t| head.as_fvar() == Some(t.f)) {
                    let nargs = cx.targets[ti].nargs;
                    if args.len() < nargs {
                        return Err(ElabError::new(cx.span, "recursive calls must be applied to all arguments"));
                    }
                    let mut new_args = Vec::new();
                    for a in &args {
                        new_args.push(self.wf_replace(cx, a)?);
                    }
                    let call_args = &new_args[..nargs];
                    let mu_a = head_beta(&beta(&cx.targets[ti].mu_lam, call_args));
                    let pf = self.wf_prove(cx, &mu_a)?;
                    let mut call = Expr::apps(cx.rec.clone(), [mu_a.clone(), pf]);
                    if let Some((j, k)) = cx.targets[ti].proj {
                        call = pprod_proj(call, j, k);
                    }
                    call = Expr::apps(call, call_args.iter().cloned());
                    call = Expr::app(call, refl_nat(mu_a));
                    return Ok(Expr::apps(call, new_args[nargs..].iter().cloned()));
                }
                // `ite c t e` with recursive calls: `dite`, so that the
                // condition is a hypothesis of the branches.
                if head.is_const_named(&Name::from("ite"))
                    && args.len() == 5
                    && self.env().contains(&Name::from("dite"))
                    && (has_any_fvar(&args[3], &fids) || has_any_fvar(&args[4], &fids))
                {
                    let ls = head.as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
                    let c = args[1].clone();
                    let not_c = Expr::app(c0("Not"), c.clone());
                    let t = Expr::lam(Name::from("h✝"), BinderInfo::Default, c.clone(), args[3].clone());
                    let el = Expr::lam(Name::from("h✝"), BinderInfo::Default, not_c, args[4].clone());
                    let d = Expr::apps(Expr::cnst(Name::from("dite"), ls), [args[0].clone(), c, args[2].clone(), t, el]);
                    return self.wf_replace(cx, &d);
                }
                let h2 = self.wf_replace(cx, head)?;
                let mut out = h2;
                for a in &args {
                    let a2 = self.wf_replace(cx, a)?;
                    out = Expr::app(out, a2);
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
                        let (nm, bi, dom, b) = match cur.kind() {
                            ExprKind::Lam(nm, bi, dom, b) if is_lam => (nm.clone(), *bi, dom.clone(), b.clone()),
                            ExprKind::Pi(nm, bi, dom, b) if !is_lam => (nm.clone(), *bi, dom.clone(), b.clone()),
                            _ => break,
                        };
                        let dom = self.wf_replace(cx, &dom)?;
                        let x = self.meta.push_local(nm, bi, dom);
                        cur = b.instantiate1(&x);
                        xs.push(x);
                    }
                    let body = self.wf_replace(cx, &cur)?;
                    let r = if is_lam { self.meta.mk_lambda_fvars(&xs, &body) } else { self.meta.mk_pi_fvars(&xs, &body) };
                    r.map_err(|er| self.merr(cx.span, er))
                })();
                self.meta.pop_locals_to(len);
                r
            }
            ExprKind::Let(nm, t, v, b) => {
                let t2 = self.wf_replace(cx, t)?;
                let v2 = self.wf_replace(cx, v)?;
                let len = self.meta.num_locals();
                let x = self.meta.push_let(nm.clone(), t2, v2);
                let r = (|| {
                    let body = self.wf_replace(cx, &b.instantiate1(&x))?;
                    self.meta.mk_lambda_fvars(std::slice::from_ref(&x), &body).map_err(|er| self.merr(cx.span, er))
                })();
                self.meta.pop_locals_to(len);
                r
            }
            ExprKind::Proj(s, i, x) => Ok(Expr::proj(s.clone(), *i, self.wf_replace(cx, x)?)),
            ExprKind::MVar(_) => {
                let v = self.instantiate(e);
                if v == *e { Ok(v) } else { self.wf_replace(cx, &v) }
            }
            _ => Ok(e.clone()),
        }
    }

    /// A proof of `μ as < n`: `Eq.subst h' q` with `h' : L = n` the
    /// innermost such hypothesis and `q : μ as < L` from the tactic.
    fn wf_prove(&mut self, cx: &WfCtx, mu_a: &Expr) -> EResult<Expr> {
        let nid = cx.n.as_fvar().expect("local");
        let decls = self.meta.lctx().decls().to_vec();
        let mut found = None;
        for d in decls.iter().rev() {
            let t = self.instantiate(&d.ty);
            let (hf, hargs) = t.get_app_fn_args();
            if hf.is_const_named(&Name::from("Eq")) && hargs.len() == 3 && hargs[2].as_fvar() == Some(nid) {
                found = Some((Expr::fvar(d.fvar), hargs[1].clone()));
                break;
            }
        }
        let (target, subst) = match &found {
            Some((_, l)) => (l.clone(), true),
            None => (cx.n.clone(), false),
        };
        let goal_ty = lt_nat(mu_a.clone(), target.clone());
        let g = self.meta.mk_fresh_expr_mvar(goal_ty.clone(), MVarKind::SyntheticOpaque);
        let gid = g.as_mvar().expect("mvar");
        let runner = self.tactics.expect("checked");
        let nerr = self.errors.len();
        let r = runner.run(self, gid, &cx.tactics);
        let failed = r.as_ref().err().map(|e| e.msg.clone());
        if failed.is_some() || !self.meta.mctx.is_assigned(gid) || self.errors.len() > nerr {
            let msg = if cx.user_tactic {
                failed.or_else(|| self.errors.get(nerr).map(|e| e.msg.clone())).unwrap_or_default()
            } else {
                String::new()
            };
            self.errors.truncate(nerr);
            let goal = self.pp(&goal_ty);
            let hyps = self.pp_hyps();
            return Err(ElabError::new(
                cx.span,
                format!("failed to prove termination, could not show\n{hyps}⊢ {goal}{}{msg}", if msg.is_empty() { "" } else { "\n" }),
            ));
        }
        let q = self.instantiate(&g);
        if !subst {
            return Ok(q);
        }
        let (h, l) = found.expect("found");
        let motive = Expr::lam(Name::from("k"), BinderInfo::Default, nat(), lt_nat(mu_a.clone(), Expr::bvar(0)));
        Ok(Expr::apps(
            Expr::cnst(Name::from_dotted("Eq.subst"), vec![Level::one()]),
            [nat(), motive, l, cx.n.clone(), h, q],
        ))
    }

    /// The local hypotheses, one per line (for termination errors).
    fn pp_hyps(&mut self) -> String {
        let decls = self.meta.lctx().decls().to_vec();
        let mut s = String::new();
        for d in decls {
            let n = d.name.to_string();
            if n.starts_with("rec✝") || self.pending_consts.iter().any(|(_, x)| x.as_fvar() == Some(d.fvar)) {
                continue;
            }
            let t = self.pp(&d.ty);
            s.push_str(&format!("{n} : {t}\n"));
        }
        s
    }
}
