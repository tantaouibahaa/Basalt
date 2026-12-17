//! Weak-head normalization with metavariables and transparency modes.
//!
//! `whnf_core`: β, ζ (`let`), ζ-δ (let-bound locals), ι (recursors, using
//! the kernel's `RecursorVal.rules`, with Nat literals, K-like recursors and
//! structure eta for the major premise), projections of constructor
//! applications, `Quot.lift` / `Quot.ind`, and instantiation of assigned
//! metavariables at the head. It never unfolds definitions.
//!
//! `whnf`: `whnf_core` plus δ-unfolding of the head constant as allowed by
//! the current `Transparency`, plus big-integer evaluation of the Nat
//! operations the kernel accelerates (`Nat.succ` on numerals and the
//! operations listed in `Extensions::nat_ops`) on arguments whose weak head
//! normal forms are numerals, closed or not (`reduce_nat`).
//!
//! Both give up (return the term as far as it was reduced) once the
//! recursion budget of `depth.rs` is exhausted.
//!
//! Reduction is *stuck* on an unassigned metavariable at the head, or in
//! the major premise / projected structure / quotient argument. Callers can
//! ask `get_stuck_mvar` which metavariable blocks progress, e.g. to postpone.

use crate::depth;
use crate::meta::{Meta, ReducibilityStatus, Transparency};
use crate::util::beta;
use kernel::env::{ConstantInfo, RecursorVal, ReducibilityHint, names};
use kernel::expr::MVarId;
use kernel::nat::NatOp;
use kernel::{Expr, ExprKind, Level, Literal, Name};
use num_bigint::BigUint;
use num_traits::{One, Zero};

impl<'a> Meta<'a> {
    /// Replace an assigned (or ready delayed-assigned) metavariable at the
    /// head of `e` by its value, beta-reducing.
    pub fn instantiate_head(&mut self, e: &Expr) -> Expr {
        let mut e = e.clone();
        loop {
            let Some(m) = e.get_app_fn().as_mvar() else { return e };
            if let Some(v) = self.mctx.assignment(m).cloned() {
                let args = e.get_app_args();
                e = beta(&v, &args);
                continue;
            }
            if self.mctx.is_delayed_assigned(m) {
                let r = self.instantiate_mvars(&e);
                if r != e {
                    e = r;
                    continue;
                }
            }
            return e;
        }
    }

    /// Weak-head normal form without delta (see the module docs). Once the
    /// recursion budget is exhausted (`depth.rs`), returns `e` unreduced.
    pub fn whnf_core(&mut self, e: &Expr) -> Expr {
        match e.kind() {
            ExprKind::BVar(_)
            | ExprKind::Sort(_)
            | ExprKind::Pi(..)
            | ExprKind::Lam(..)
            | ExprKind::Lit(_)
            | ExprKind::Const(..) => return e.clone(),
            _ => {}
        }
        let Some(_guard) = depth::enter() else { return e.clone() };
        self.whnf_core_step(e)
    }

    fn whnf_core_step(&mut self, e: &Expr) -> Expr {
        match e.kind() {
            ExprKind::BVar(_)
            | ExprKind::Sort(_)
            | ExprKind::Pi(..)
            | ExprKind::Lam(..)
            | ExprKind::Lit(_)
            | ExprKind::Const(..) => e.clone(),
            ExprKind::MVar(_) => {
                let r = self.instantiate_head(e);
                if r.ptr_eq(e) { r } else { self.whnf_core(&r) }
            }
            ExprKind::FVar(id) => match self.lctx.get(*id).and_then(|d| d.value.clone()) {
                Some(v) => self.whnf_core(&v),
                None => e.clone(),
            },
            ExprKind::App(..) => {
                let e = if e.get_app_fn().as_mvar().is_some() { self.instantiate_head(e) } else { e.clone() };
                if !e.is_app() {
                    return self.whnf_core(&e);
                }
                let (f, args) = e.get_app_fn_args();
                let f2 = self.whnf_core(f);
                if f2.is_lambda() {
                    let r = beta(&f2, &args);
                    return self.whnf_core(&r);
                }
                if f2.as_mvar().is_some() {
                    return if f2.ptr_eq(f) { e.clone() } else { Expr::apps(f2, args) };
                }
                let e2 = if f2.ptr_eq(f) { e.clone() } else { Expr::apps(f2, args) };
                match self.reduce_quot(&e2).or_else(|| self.reduce_rec(&e2)) {
                    Some(r) => self.whnf_core(&r),
                    None => e2,
                }
            }
            ExprKind::Let(_, _, v, b) => {
                let r = b.instantiate1(v);
                self.whnf_core(&r)
            }
            ExprKind::Proj(_, i, x) => match self.reduce_proj(*i, x) {
                Some(r) => self.whnf_core(&r),
                None => e.clone(),
            },
        }
    }

    /// Weak-head normal form, unfolding definitions allowed by the current
    /// transparency.
    pub fn whnf(&mut self, e: &Expr) -> Expr {
        match e.kind() {
            ExprKind::BVar(_) | ExprKind::Sort(_) | ExprKind::Pi(..) | ExprKind::Lam(..) | ExprKind::Lit(_) => {
                return e.clone();
            }
            _ => {}
        }
        let cacheable = !e.has_mvar();
        let key = (self.config.transparency, e.clone());
        if cacheable && let Some((r, open)) = self.whnf_cache.get(&key) {
            if *open {
                depth::count_open_nat_eval();
            }
            return r.clone();
        }
        let Some(_guard) = depth::enter() else { return e.clone() };
        let trips = depth::trips();
        let soft = depth::soft_trips();
        let evals = depth::open_nat_evals();
        let mut t = e.clone();
        let r = loop {
            let t1 = self.whnf_core(&t);
            if let Some(v) = self.reduce_nat(&t1) {
                break v;
            }
            match self.unfold_definition(&t1) {
                Some(t2) => match self.unfold_offset(&t1) {
                    Some(r) => break r,
                    None => t = t2,
                },
                None => break t1,
            }
        };
        // A result computed after a refusal may be incomplete: don't cache it.
        if cacheable && depth::trips() == trips && depth::soft_trips() == soft {
            self.whnf_cache.insert(key, (r.clone(), depth::open_nat_evals() != evals));
        }
        r
    }

    /// `whnf` with reducible transparency.
    pub fn whnf_r(&mut self, e: &Expr) -> Expr {
        self.with_transparency(Transparency::Reducible, |m| m.whnf(e))
    }

    /// `whnf` with default transparency.
    pub fn whnf_d(&mut self, e: &Expr) -> Expr {
        self.with_transparency(Transparency::Default, |m| m.whnf(e))
    }

    /// May `n` be unfolded under the current transparency?
    pub fn can_unfold(&self, n: &Name, info: &ConstantInfo) -> bool {
        match info {
            ConstantInfo::Definition { .. } => {
                let s = self.reducibility.status(n, info);
                match self.config.transparency {
                    Transparency::All => true,
                    Transparency::Default => s != ReducibilityStatus::Irreducible,
                    Transparency::Instances => s == ReducibilityStatus::Reducible || self.reducibility.is_instance(n),
                    Transparency::Reducible => s == ReducibilityStatus::Reducible,
                }
            }
            ConstantInfo::Theorem { .. } => self.config.transparency == Transparency::All,
            _ => false,
        }
    }

    /// The reducibility hint of `e`'s head constant if it can be unfolded.
    pub(crate) fn delta_hint(&self, e: &Expr) -> Option<ReducibilityHint> {
        let (n, ls) = e.get_app_fn().as_const()?;
        let c = self.env.get(n)?;
        c.unfoldable_value()?;
        if c.lparams().len() != ls.len() || !self.can_unfold(n, c) {
            return None;
        }
        Some(c.hint())
    }

    /// Delta-unfold the head constant (no beta).
    pub fn unfold_definition(&mut self, e: &Expr) -> Option<Expr> {
        let (f, args) = e.get_app_fn_args();
        let (n, ls) = f.as_const()?;
        if let Some((lps, v)) = self.eval_unfold.get(n)
            && lps.len() == ls.len()
        {
            return Some(Expr::apps(v.instantiate_lparams(lps, ls), args));
        }
        let c = self.env.get(n)?;
        let v = c.unfoldable_value()?;
        if c.lparams().len() != ls.len() || !self.can_unfold(n, c) {
            return None;
        }
        Some(Expr::apps(v.instantiate_lparams(c.lparams(), ls), args))
    }

    /// Unfold each definition `f` of `eqns` (`f ↦ f.eq_def`) by its
    /// unfolding equation `∀ xs, f xs = rhs`, i.e. to `fun xs => rhs`,
    /// instead of by its value. For `#eval` only: a definition by
    /// well-founded recursion is `WellFounded.fix` of a proof of
    /// accessibility, and reducing it goes through that proof (time
    /// exponential in the recursion depth), whereas `rhs` calls `f` again
    /// directly. The equation is a theorem, so the result is equal to the
    /// value, but not necessarily by the kernel's definitional unfolding:
    /// no proof term may be built on this reduction.
    pub fn set_eval_unfoldings<'n>(&mut self, eqns: impl IntoIterator<Item = (&'n Name, &'n Name)>) {
        self.whnf_cache.clear();
        self.defeq_cache.clear();
        for (f, eqn) in eqns {
            if let Some(v) = unfolding_of(self.env, f, eqn) {
                self.eval_unfold.insert(f.clone(), v);
            }
        }
    }

    // ------------------------------------------------------------------
    // Nat

    fn nat_enabled(&self) -> bool {
        self.env.extensions().nat
    }

    /// `n` as `Nat.zero` / `Nat.succ (n-1)`.
    pub(crate) fn nat_lit_to_ctor(&self, e: &Expr) -> Option<Expr> {
        let ExprKind::Lit(Literal::Nat(n)) = e.kind() else { return None };
        if !self.nat_enabled() {
            return None;
        }
        Some(if n.is_zero() {
            Expr::cnst(names::nat_zero(), Vec::<Level>::new())
        } else {
            Expr::app(Expr::cnst(names::nat_succ(), Vec::<Level>::new()), Expr::nat_lit((**n).clone() - BigUint::one()))
        })
    }

    /// The numeral `e` reduces to, if any.
    pub(crate) fn whnf_numeral(&mut self, e: &Expr) -> Option<BigUint> {
        let w = self.whnf(e);
        numeral(&w)
    }

    /// Evaluate `Nat.succ n` and accelerated binary operations on numerals.
    ///
    /// The arguments are put in weak head normal form and the operation is
    /// evaluated if they are numerals, as in Lean 4's kernel `whnf`. They
    /// need not be closed: `Nat.ble 0x40080000 (q b).pc`, with
    /// `q b := ⟨0x40080004, b⟩`, evaluates to `true` although `b` is a
    /// local. (Lean's elaborator, `Meta.reduceNat?`, and both of Basalt's
    /// kernels, DESIGN.md §9a, evaluate only closed applications; this
    /// elaborator used to as well, and then unfolded `Nat.ble` in unary.)
    ///
    /// An argument that mentions a local need not reduce to a numeral, and
    /// reducing it can be deep where unfolding the operation was not
    /// (`va - 274877906944`, `y * 1000000`). So applications with locals or
    /// metavariables are evaluated under the budget of
    /// `depth::enter_open_nat` ([`Self::open_nat`]); when it runs out the
    /// application is left to ordinary unfolding.
    pub(crate) fn reduce_nat(&mut self, e: &Expr) -> Option<Expr> {
        if !self.nat_enabled() || !e.is_app() {
            return None;
        }
        let (f, args) = e.get_app_fn_args();
        let (n, ls) = f.as_const()?;
        if !ls.is_empty() {
            return None;
        }
        let is_succ = *n == names::nat_succ() && args.len() == 1;
        let op = if is_succ { None } else { Some(NatOp::from_name(n)?) };
        if let Some(op) = op
            && (!self.env.extensions().nat_op(op) || args.len() != op.arity())
        {
            return None;
        }
        let eval = |m: &mut Self| {
            let Some(op) = op else {
                let a = m.whnf_numeral(&args[0])?;
                return Some(Expr::nat_lit(a + BigUint::one()));
            };
            let a = m.whnf_numeral(&args[0])?;
            let b = if op.arity() == 2 { m.whnf_numeral(&args[1])? } else { BigUint::zero() };
            op.eval_expr(&a, &b)
        };
        if (e.has_fvar() || e.has_mvar()) && !self.nat_closed(e, 0) { self.open_nat(e, eval) } else { eval(self) }
    }

    /// `f`, which puts arguments of the open application `e` in weak head
    /// normal form, under the budget of `depth::enter_open_nat`. `None` if
    /// the budget refuses or runs out; then `e` is not tried again.
    pub(crate) fn open_nat<T>(&mut self, e: &Expr, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let key = (self.config.transparency, e.clone());
        if self.open_nat_failed.contains(&key) {
            return None;
        }
        let guard = depth::enter_open_nat()?;
        let r = f(self);
        let failed = depth::open_nat_aborting();
        drop(guard);
        if failed {
            if !e.has_mvar() {
                self.open_nat_failed.insert(key);
            }
            return None;
        }
        if r.is_some() {
            depth::count_open_nat_eval();
        }
        r
    }

    /// Does `e` mention only let-bound locals and assigned metavariables
    /// (whose values are themselves closed in this sense)? Such terms may
    /// reduce to numerals.
    pub(crate) fn nat_closed(&mut self, e: &Expr, depth: u32) -> bool {
        if !e.has_fvar() && !e.has_mvar() {
            return true;
        }
        if depth > 16 {
            return false;
        }
        let mut subs: Vec<Option<Expr>> = Vec::new();
        e.for_each(&mut |s, _| {
            if !s.has_fvar() && !s.has_mvar() {
                return false;
            }
            match s.kind() {
                ExprKind::FVar(x) => subs.push(self.lctx.get(*x).and_then(|d| d.value.clone())),
                ExprKind::MVar(m) => subs.push(self.mctx.assignment(*m).cloned()),
                _ => {}
            }
            true
        });
        subs.into_iter().all(|v| v.is_some_and(|v| self.nat_closed(&v, depth + 1)))
    }

    // ------------------------------------------------------------------
    // Iota, projections, quotients

    pub(crate) fn is_ctor_app(&self, e: &Expr) -> bool {
        matches!(e.get_app_fn().as_const().and_then(|(n, _)| self.env.get(n)), Some(ConstantInfo::Constructor(_)))
    }

    fn reduce_proj(&mut self, idx: u32, x: &Expr) -> Option<Expr> {
        let x = self.whnf(x);
        let x = self.nat_lit_to_ctor(&x).unwrap_or(x);
        let (h, args) = x.get_app_fn_args();
        let (cn, _) = h.as_const()?;
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(cn) else { return None };
        args.get(cv.nparams as usize + idx as usize).cloned()
    }

    fn reduce_quot(&mut self, e: &Expr) -> Option<Expr> {
        if !self.env.extensions().quot {
            return None;
        }
        let (f, args) = e.get_app_fn_args();
        let (n, _) = f.as_const()?;
        let mk_pos = if *n == names::quot_lift() {
            5
        } else if *n == names::quot_ind() {
            4
        } else {
            return None;
        };
        if args.len() <= mk_pos {
            return None;
        }
        let mk = self.whnf(&args[mk_pos]);
        let (mk_f, mk_args) = mk.get_app_fn_args();
        if !mk_f.is_const_named(&names::quot_mk()) || mk_args.len() != 3 {
            return None;
        }
        let r = Expr::app(args[3].clone(), mk_args[2].clone());
        Some(Expr::apps(r, args[mk_pos + 1..].iter().cloned()))
    }

    fn reduce_rec(&mut self, e: &Expr) -> Option<Expr> {
        let (f, args) = e.get_app_fn_args();
        let (n, ls) = f.as_const()?;
        let env = self.env;
        let Some(ConstantInfo::Recursor(rv)) = env.get(n) else { return None };
        let major_idx = rv.major_idx() as usize;
        if args.len() <= major_idx || ls.len() != rv.cval.lparams.len() {
            return None;
        }
        let mut major = args[major_idx].clone();
        if rv.k {
            major = self.k_major_to_ctor(rv, &major);
        }
        let mut major = self.whnf(&major);
        if let Some(c) = self.nat_lit_to_ctor(&major) {
            major = c;
        } else if !self.is_ctor_app(&major) {
            major = self.struct_major_to_ctor(&rv.induct, &major);
        }
        let (mh, margs) = major.get_app_fn_args();
        let (cn, _) = mh.as_const()?;
        let rule = rv.rules.iter().find(|r| &r.ctor == cn)?;
        let nfields = rule.nfields as usize;
        let Some(ConstantInfo::Constructor(cv)) = env.get(cn) else { return None };
        if cv.nfields != rule.nfields || margs.len() != cv.nparams as usize + nfields {
            return None;
        }
        let pre = (rv.nparams + rv.nmotives + rv.nminors) as usize;
        let rhs = rule.rhs.instantiate_lparams(&rv.cval.lparams, ls);
        let rhs = Expr::apps(rhs, args[..pre].iter().cloned());
        let rhs = Expr::apps(rhs, margs[margs.len() - nfields..].iter().cloned());
        Some(Expr::apps(rhs, args[major_idx + 1..].iter().cloned()))
    }

    /// Structure eta for iota (non-Prop structure-like types only, as in
    /// the kernel).
    fn struct_major_to_ctor(&mut self, induct: &Name, major: &Expr) -> Expr {
        let env = self.env;
        let Some(iv) = env.structure_like(induct) else { return major.clone() };
        let Ok(t) = self.infer_type(major) else { return major.clone() };
        let t = self.whnf(&t);
        let (h, targs) = t.get_app_fn_args();
        if !h.is_const_named(induct) || targs.len() != iv.nparams as usize {
            return major.clone();
        }
        if !matches!(self.is_prop(&t), Ok(false)) {
            return major.clone();
        }
        let Some((_, ls)) = h.as_const() else { return major.clone() };
        let ctor = iv.ctors[0].clone();
        let Some(ConstantInfo::Constructor(cv)) = env.get(&ctor) else { return major.clone() };
        let fields = (0..cv.nfields).map(|i| Expr::proj(induct.clone(), i, major.clone()));
        Expr::apps(Expr::apps(Expr::cnst(ctor, ls.to_vec()), targs), fields)
    }

    /// K-like recursors: replace the major premise by the constructor when
    /// the types agree. The type comparison must not assign metavariables.
    fn k_major_to_ctor(&mut self, rv: &RecursorVal, major: &Expr) -> Expr {
        let Ok(t) = self.infer_type(major) else { return major.clone() };
        let t = self.whnf(&t);
        let (h, targs) = t.get_app_fn_args();
        let Some((hn, ls)) = h.as_const() else { return major.clone() };
        if hn != &rv.induct || targs.len() < rv.nparams as usize {
            return major.clone();
        }
        let Some(ConstantInfo::Inductive(iv)) = self.env.get(hn) else { return major.clone() };
        let Some(ctor) = iv.ctors.first() else { return major.clone() };
        let c = Expr::apps(Expr::cnst(ctor.clone(), ls.to_vec()), targs[..rv.nparams as usize].iter().cloned());
        let Ok(ct) = self.infer_type(&c) else { return major.clone() };
        match self.is_def_eq_no_assign(&t, &ct) {
            Ok(true) => c,
            _ => major.clone(),
        }
    }

    // ------------------------------------------------------------------
    // Stuck terms

    /// The unassigned metavariable that blocks reduction of `e`, if any:
    /// at the head, or (recursively) in the major premise of a recursor, the
    /// structure of a projection or the quotient of `Quot.lift`/`Quot.ind`.
    pub fn get_stuck_mvar(&mut self, e: &Expr) -> Option<MVarId> {
        let e = self.instantiate_head(e);
        match e.kind() {
            ExprKind::MVar(m) => Some(self.delayed_root(*m)),
            ExprKind::Proj(_, _, x) => {
                let x = self.whnf(x);
                self.get_stuck_mvar(&x)
            }
            ExprKind::App(..) => {
                let (f, args) = e.get_app_fn_args();
                match f.kind() {
                    ExprKind::MVar(m) => Some(self.delayed_root(*m)),
                    ExprKind::Proj(..) => {
                        let f = f.clone();
                        self.get_stuck_mvar(&f)
                    }
                    ExprKind::Const(n, _) => {
                        let env = self.env;
                        let pos = match env.get(n) {
                            Some(ConstantInfo::Recursor(rv)) => Some(rv.major_idx() as usize),
                            Some(ConstantInfo::Quot { .. }) if *n == names::quot_lift() => Some(5),
                            Some(ConstantInfo::Quot { .. }) if *n == names::quot_ind() => Some(4),
                            _ => None,
                        }?;
                        let a = args.get(pos)?;
                        let a = self.whnf(a);
                        self.get_stuck_mvar(&a)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `whnf`, and the metavariable blocking further reduction, if any.
    pub fn whnf_stuck(&mut self, e: &Expr) -> (Expr, Option<MVarId>) {
        let w = self.whnf(e);
        let m = self.get_stuck_mvar(&w);
        (w, m)
    }

    fn delayed_root(&self, m: MVarId) -> MVarId {
        match self.mctx.delayed_assignment(m) {
            Some(da) => self.delayed_root(da.pending),
            None => m,
        }
    }
}

/// `Some(n)` for a Nat literal or `Nat.zero`.
/// `fun xs => rhs` for `eqn : ∀ xs, f xs = rhs` (`f` applied to exactly
/// the bound variables, at the theorem's universe parameters), with the
/// theorem's universe parameters.
fn unfolding_of(env: &kernel::Environment, f: &Name, eqn: &Name) -> Option<(Vec<Name>, Expr)> {
    let c = env.get(eqn)?;
    let lps = c.lparams().to_vec();
    if env.get(f)?.lparams().len() != lps.len() {
        return None;
    }
    let mut binders = Vec::new();
    let mut t = c.ty().clone();
    while let ExprKind::Pi(n, bi, d, b) = t.kind() {
        binders.push((n.clone(), *bi, d.clone()));
        t = b.clone();
    }
    let (eq, args) = t.get_app_fn_args();
    if !eq.is_const_named(&Name::from("Eq")) || args.len() != 3 {
        return None;
    }
    let (h, xs) = args[1].get_app_fn_args();
    let (hn, hls) = h.as_const()?;
    let k = binders.len();
    let lhs_ok = hn == f
        && xs.len() == k
        && xs.iter().enumerate().all(|(i, x)| matches!(x.kind(), ExprKind::BVar(j) if *j as usize == k - 1 - i))
        && hls.len() == lps.len()
        && hls.iter().zip(&lps).all(|(l, p)| *l == Level::param(p.clone()));
    if !lhs_ok {
        return None;
    }
    let mut v = args[2].clone();
    for (n, bi, d) in binders.into_iter().rev() {
        v = Expr::lam(n, bi, d, v);
    }
    Some((lps, v))
}

pub(crate) fn numeral(e: &Expr) -> Option<BigUint> {
    match e.kind() {
        ExprKind::Lit(Literal::Nat(n)) => Some((**n).clone()),
        _ if e.is_const_named(&names::nat_zero()) => Some(BigUint::zero()),
        _ => None,
    }
}
