//! Type inference without checking (Lean's `inferType`): assumes the term
//! is well-typed. Metavariables have their declared types; a type whose
//! sort is still unknown (`?T`) gets a fresh universe metavariable
//! (`?T =?= Sort ?u`).

use crate::error::{MetaError, MetaResult};
use crate::meta::Meta;
use kernel::env::{ConstantInfo, names};
use kernel::{Expr, ExprKind, Level, Literal, Name};

impl<'a> Meta<'a> {
    pub fn infer_type(&mut self, e: &Expr) -> MetaResult<Expr> {
        if e.has_loose_bvars() {
            return Err(MetaError::LooseBVar(e.clone()));
        }
        let cacheable = !e.has_mvar();
        if cacheable && let Some((t, open)) = self.infer_cache.get(e) {
            if *open {
                crate::depth::count_open_nat_eval();
            }
            return Ok(t.clone());
        }
        let Some(_guard) = crate::depth::enter() else { return Err(MetaError::DeepRecursion) };
        let trips = crate::depth::trips();
        let soft = crate::depth::soft_trips();
        let evals = crate::depth::open_nat_evals();
        let r = match e.kind() {
            ExprKind::BVar(_) => return Err(MetaError::LooseBVar(e.clone())),
            ExprKind::FVar(id) => self.lctx.get(*id).ok_or(MetaError::UnknownFVar(*id))?.ty.clone(),
            ExprKind::MVar(m) => self.mvar_type(*m)?,
            ExprKind::Sort(l) => Expr::sort(l.succ()),
            ExprKind::Const(n, ls) => {
                let c = self.env.get(n).ok_or_else(|| MetaError::UnknownConstant(n.clone()))?;
                if c.lparams().len() != ls.len() {
                    return Err(MetaError::WrongNumLevels { name: n.clone(), expected: c.lparams().len(), got: ls.len() });
                }
                c.ty().instantiate_lparams(c.lparams(), ls)
            }
            ExprKind::App(..) => self.infer_app(e)?,
            ExprKind::Lam(..) => self.infer_lambda(e)?,
            ExprKind::Pi(..) => self.infer_pi(e)?,
            ExprKind::Let(n, ty, val, body) => {
                let len = self.num_locals();
                let x = self.push_let(n.clone(), ty.clone(), val.clone());
                let r = self.infer_type(&body.instantiate1(&x)).and_then(|r| {
                    let lctx = self.lctx_arc();
                    self.mk_binding(&lctx, &[x.as_fvar().expect("fvar")], &r, true)
                });
                self.pop_locals_to(len);
                match r?.kind() {
                    ExprKind::Let(_, _, _, b) => b.instantiate1(val),
                    _ => unreachable!("mk_binding over a let-local yields a let"),
                }
            }
            ExprKind::Lit(Literal::Nat(_)) => {
                if !self.env.extensions().nat {
                    return Err(MetaError::InvalidLiteral(e.clone()));
                }
                Expr::cnst(names::nat(), Vec::<Level>::new())
            }
            ExprKind::Lit(Literal::Str(_)) => return Err(MetaError::InvalidLiteral(e.clone())),
            ExprKind::Proj(s, i, x) => self.infer_proj(e, s, *i, x)?,
        };
        if cacheable && crate::depth::trips() == trips && crate::depth::soft_trips() == soft {
            self.infer_cache.insert(e.clone(), (r.clone(), crate::depth::open_nat_evals() != evals));
        }
        Ok(r)
    }

    fn infer_app(&mut self, e: &Expr) -> MetaResult<Expr> {
        let (f, args) = e.get_app_fn_args();
        let mut ft = self.infer_type(f)?;
        let mut j = 0;
        for i in 0..args.len() {
            match ft.kind() {
                ExprKind::Pi(_, _, _, b) => ft = b.clone(),
                _ => {
                    let t = ft.instantiate_rev(&args[j..i]);
                    let w = self.whnf(&t);
                    let ExprKind::Pi(_, _, _, b) = w.kind() else {
                        return Err(MetaError::FunctionExpected { expr: e.clone(), ty: t });
                    };
                    ft = b.clone();
                    j = i;
                }
            }
        }
        Ok(ft.instantiate_rev(&args[j..]))
    }

    fn infer_lambda(&mut self, e: &Expr) -> MetaResult<Expr> {
        let len = self.num_locals();
        let mut xs: Vec<Expr> = Vec::new();
        let mut cur = e.clone();
        while let ExprKind::Lam(n, bi, d, b) = cur.kind() {
            let d = d.instantiate_rev(&xs);
            xs.push(self.push_local(n.clone(), *bi, d));
            cur = b.clone();
        }
        let body = cur.instantiate_rev(&xs);
        let r = self.infer_type(&body).and_then(|r| self.mk_pi_fvars(&xs, &r));
        self.pop_locals_to(len);
        r
    }

    fn infer_pi(&mut self, e: &Expr) -> MetaResult<Expr> {
        let len = self.num_locals();
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut us: Vec<Level> = Vec::new();
            let mut cur = e.clone();
            while let ExprKind::Pi(n, bi, d, b) = cur.kind() {
                let d = d.instantiate_rev(&xs);
                us.push(self.get_level(&d)?);
                xs.push(self.push_local(n.clone(), *bi, d));
                cur = b.clone();
            }
            let body = cur.instantiate_rev(&xs);
            let mut r = self.get_level(&body)?;
            for u in us.iter().rev() {
                r = Level::imax(u, &r);
            }
            Ok(Expr::sort(r))
        })();
        self.pop_locals_to(len);
        r
    }

    fn infer_proj(&mut self, e: &Expr, s: &Name, idx: u32, x: &Expr) -> MetaResult<Expr> {
        let bad = || MetaError::InvalidProj(e.clone());
        let xt = self.infer_type(x)?;
        let xt = self.whnf(&xt);
        let (head, args) = xt.get_app_fn_args();
        let (hn, ls) = head.as_const().ok_or_else(bad)?;
        let env = self.env;
        let Some(ConstantInfo::Inductive(iv)) = env.get(s) else { return Err(bad()) };
        if hn != s || iv.ctors.len() != 1 || args.len() != iv.nparams as usize {
            return Err(bad());
        }
        let Some(ConstantInfo::Constructor(cv)) = env.get(&iv.ctors[0]) else { return Err(bad()) };
        if idx >= cv.nfields || ls.len() != cv.cval.lparams.len() {
            return Err(bad());
        }
        let mut r = cv.cval.ty.instantiate_lparams(&cv.cval.lparams, ls);
        for a in &args {
            r = self.whnf(&r);
            let ExprKind::Pi(_, _, _, b) = r.kind() else { return Err(bad()) };
            r = b.instantiate1(a);
        }
        for i in 0..idx {
            r = self.whnf(&r);
            let ExprKind::Pi(_, _, _, b) = r.kind() else { return Err(bad()) };
            r = b.instantiate1(&Expr::proj(s.clone(), i, x.clone()));
        }
        r = self.whnf(&r);
        let ExprKind::Pi(_, _, d, _) = r.kind() else { return Err(bad()) };
        Ok(d.clone())
    }

    /// The universe level of a type `ty` (`ty : Sort l`). If the sort is
    /// still a metavariable `?T`, a fresh `?u` is created and `?T =?= Sort ?u`.
    pub fn get_level(&mut self, ty: &Expr) -> MetaResult<Level> {
        let t = self.infer_type(ty)?;
        let t = self.whnf(&t);
        if let Some(l) = t.as_sort() {
            return Ok(l.clone());
        }
        if t.get_app_fn().as_mvar().is_some() {
            let u = self.mk_fresh_level_mvar();
            if self.is_def_eq(&t, &Expr::sort(u.clone()))? {
                return Ok(u);
            }
        }
        Err(MetaError::TypeExpected { expr: ty.clone(), ty: t })
    }

    /// Is `ty` a proposition (`ty : Prop`)?
    pub fn is_prop(&mut self, ty: &Expr) -> MetaResult<bool> {
        let s = self.infer_type(ty)?;
        let s = self.whnf(&s);
        Ok(match s.as_sort() {
            Some(l) => {
                let l = self.instantiate_level_mvars(l);
                l.is_explicit_zero() || (!l.has_mvar() && l.is_zero())
            }
            None => false,
        })
    }

    /// `Some(p)` if `e : p` with `p : Prop`.
    pub fn is_proof(&mut self, e: &Expr) -> MetaResult<Option<Expr>> {
        let t = self.infer_type(e)?;
        Ok(if self.is_prop(&t)? { Some(t) } else { None })
    }

    /// Is `e` a type (its type reduces to a sort)?
    pub fn is_type(&mut self, e: &Expr) -> MetaResult<bool> {
        let t = self.infer_type(e)?;
        let t = self.whnf(&t);
        Ok(t.is_sort())
    }
}
