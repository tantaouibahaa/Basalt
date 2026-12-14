//! `h ▸ e` (Lean's `elabSubst`): rewrite with an equation `h : a = b` (or
//! an `↔`, through `propext`) to change the type of `e`.
//!
//! With an expected type `E`: if `b` occurs in `E`, the motive is
//! `M := fun x => E[b := x]`, `e` is elaborated against `M a`, and the result
//! is `Eq.mp (congrArg M h) e : M b`; otherwise, if `a` occurs in `E`, the
//! same with `h.symm`. Without an expected type (or if neither side occurs
//! in it), `e` is elaborated first and its type `T` is rewritten: `a` (or
//! else `b`, with `h.symm`) is abstracted in `T`. Occurrences are found up to
//! instances-transparency definitional equality (Lean's `kabstract`).

use crate::diag::{EResult, ElabError};
use crate::meta::Transparency;
use crate::term::Elab;
use kernel::{BinderInfo, Expr, ExprKind, Level, Name};
use syntax::{Span, Term};

impl<'a> Elab<'a> {
    pub(crate) fn elab_subst(&mut self, t: &Term, h: &Term, e: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let span = t.span;
        let hv = self.elab_term(h, None)?;
        self.synthesize(false, span)?;
        let hv = self.instantiate(&hv);
        let hty = self.infer(&hv, h.span)?;
        let hty = self.instantiate(&hty);
        let mut w = self.whnf(&hty);
        let mut hv = hv;
        if w.get_app_fn().is_const_named(&Name::from("Iff")) && w.get_app_num_args() == 2 {
            if !self.env().contains(&Name::from("propext")) {
                return Err(ElabError::new(h.span, "`▸` with an `↔` needs `propext`"));
            }
            let a = w.get_app_args();
            hv = Expr::apps(Expr::cnst(Name::from("propext"), vec![]), [a[0].clone(), a[1].clone(), hv]);
            w = Expr::apps(Expr::cnst(Name::from("Eq"), vec![Level::one()]), [Expr::prop(), a[0].clone(), a[1].clone()]);
        }
        let (eqh, eargs) = w.get_app_fn_args();
        let Some((en, els)) = eqh.as_const() else {
            return Err(self.subst_not_eq(h.span, &hty));
        };
        if *en != Name::from("Eq") || eargs.len() != 3 {
            return Err(self.subst_not_eq(h.span, &hty));
        }
        let (u, alpha, a, b) = (els[0].clone(), eargs[0].clone(), eargs[1].clone(), eargs[2].clone());
        if let Some(exp) = expected {
            let exp = self.instantiate(exp);
            if !self.is_stuck_type(&exp) {
                for (from, symm) in [(&b, false), (&a, true)] {
                    let (m, n) = self.kabstract(&exp, from);
                    if n == 0 {
                        continue;
                    }
                    let other = if symm { &b } else { &a };
                    let inner_ty = m.instantiate1(other);
                    let ev = self.elab_term_ensuring(e, Some(&inner_ty))?;
                    return self.subst_result(&u, &alpha, &a, &b, &hv, &m, &exp, ev, symm, span);
                }
            }
        }
        let ev = self.elab_term(e, None)?;
        self.synthesize(false, span)?;
        let ev = self.instantiate(&ev);
        let ety = self.infer(&ev, e.span)?;
        let ety = self.instantiate(&ety);
        for (from, symm) in [(&a, false), (&b, true)] {
            let (m, n) = self.kabstract(&ety, from);
            if n == 0 {
                continue;
            }
            let to = if symm { &a } else { &b };
            let res_ty = m.instantiate1(to);
            return self.subst_result(&u, &alpha, &a, &b, &hv, &m, &res_ty, ev, symm, span);
        }
        let (sa, sb, st) = (self.pp(&a), self.pp(&b), self.pp(&ety));
        Err(ElabError::new(
            span,
            format!("invalid `▸` notation: neither `{sa}` nor `{sb}` occurs in the type of the term\n  {st}"),
        ))
    }

    fn subst_not_eq(&mut self, span: Span, ty: &Expr) -> ElabError {
        let s = self.pp(ty);
        ElabError::new(span, format!("invalid `▸` notation: the argument has type\n  {s}\nbut an equality is expected"))
    }

    /// `Eq.mp (congrArg M h') ev : M to` with `M := fun x => m` and `h' := h`
    /// or `h.symm`.
    #[allow(clippy::too_many_arguments)]
    fn subst_result(
        &mut self,
        u: &Level,
        alpha: &Expr,
        a: &Expr,
        b: &Expr,
        h: &Expr,
        m: &Expr,
        res_ty: &Expr,
        ev: Expr,
        symm: bool,
        span: Span,
    ) -> EResult<Expr> {
        let motive = Expr::lam(Name::from("x"), BinderInfo::Default, alpha.clone(), m.clone());
        let w = self.get_level(res_ty, span)?;
        let w = self.meta.instantiate_level_mvars(&w);
        let (l, r, hh) = if symm {
            let hs = Expr::apps(
                Expr::cnst(Name::from_dotted("Eq.symm"), vec![u.clone()]),
                [alpha.clone(), a.clone(), b.clone(), h.clone()],
            );
            (b.clone(), a.clone(), hs)
        } else {
            (a.clone(), b.clone(), h.clone())
        };
        let ml = m.instantiate1(&l);
        let mr = m.instantiate1(&r);
        let cong = Expr::apps(
            Expr::cnst(Name::from("congrArg"), vec![u.clone(), w.succ()]),
            [alpha.clone(), Expr::sort(w.clone()), l, r, motive, hh],
        );
        let out = Expr::apps(Expr::cnst(Name::from_dotted("Eq.mp"), vec![w]), [ml, mr, cong, ev]);
        // The motive must be type correct.
        if let Err(err) = self.meta.infer_type(&out) {
            return Err(ElabError::new(span, format!("invalid `▸` notation: motive is not type correct ({err})")));
        }
        Ok(out)
    }

    /// Abstract the occurrences of `p` in `e` (keyed on the head symbol,
    /// up to instances-transparency defeq). The result has a loose bound
    /// variable 0 where `p` was; also returns the number of occurrences.
    pub(crate) fn kabstract(&mut self, e: &Expr, p: &Expr) -> (Expr, usize) {
        let p = self.instantiate(p);
        let e = self.instantiate(e);
        if let Some(x) = p.as_fvar() {
            let n = usize::from(e.has_fvar_id(x));
            return (e.abstract_fvars(&[x]), n);
        }
        let ph = p.get_app_fn().clone();
        let pn = p.get_app_num_args();
        let mut count = 0;
        let r = self.kabs(&e, &p, &ph, pn, 0, &mut count);
        (r, count)
    }

    fn kabs(&mut self, e: &Expr, p: &Expr, ph: &Expr, pn: usize, off: u32, count: &mut usize) -> Expr {
        if !e.has_loose_bvars() && e.get_app_num_args() == pn && same_head(e.get_app_fn(), ph) {
            let ok = self.meta.with_transparency(Transparency::Instances, |m| m.is_def_eq(e, p)).unwrap_or(false);
            if ok {
                *count += 1;
                return Expr::bvar(off);
            }
        }
        match e.kind() {
            ExprKind::App(f, a) => {
                let f2 = self.kabs(f, p, ph, pn, off, count);
                let a2 = self.kabs(a, p, ph, pn, off, count);
                Expr::app(f2, a2)
            }
            ExprKind::Lam(n, bi, t, b) => {
                let t2 = self.kabs(t, p, ph, pn, off, count);
                let b2 = self.kabs(b, p, ph, pn, off + 1, count);
                Expr::lam(n.clone(), *bi, t2, b2)
            }
            ExprKind::Pi(n, bi, t, b) => {
                let t2 = self.kabs(t, p, ph, pn, off, count);
                let b2 = self.kabs(b, p, ph, pn, off + 1, count);
                Expr::pi(n.clone(), *bi, t2, b2)
            }
            ExprKind::Let(n, t, v, b) => {
                let t2 = self.kabs(t, p, ph, pn, off, count);
                let v2 = self.kabs(v, p, ph, pn, off, count);
                let b2 = self.kabs(b, p, ph, pn, off + 1, count);
                Expr::let_(n.clone(), t2, v2, b2)
            }
            ExprKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, self.kabs(x, p, ph, pn, off, count)),
            _ => e.clone(),
        }
    }
}

fn same_head(a: &Expr, b: &Expr) -> bool {
    match (a.kind(), b.kind()) {
        (ExprKind::Const(x, _), ExprKind::Const(y, _)) => x == y,
        (ExprKind::FVar(x), ExprKind::FVar(y)) => x == y,
        (ExprKind::MVar(_), _) | (_, ExprKind::MVar(_)) => false,
        (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
        (ExprKind::Sort(_), ExprKind::Sort(_)) => true,
        _ => false,
    }
}
