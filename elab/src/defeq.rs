//! Definitional equality with unification (Lean's `isDefEq`).
//!
//! Order of steps for `t =?= s` (each step either decides or falls through):
//! 1. alpha-equality; assigned metavariables at the heads are instantiated;
//! 2. *quick*: `Sort`/`Sort` (level unification), `Pi`/`Pi` and
//!    `fun`/`fun` (domains, then bodies under a fresh local), literals;
//! 3. *flex*: a side whose head is an assignable metavariable
//!    (see `flex` for the flex/flex choices). A Miller pattern
//!    `?m x₁ … xₙ =?= v` (distinct, non-let locals) is solved by
//!    `?m := fun x₁ … xₙ => v` after the occurs check, the scope check
//!    against `?m`'s local context (metavariables of `v` whose context is
//!    too large are restricted to a fresh metavariable with the
//!    intersection of the contexts; let-bound locals out of scope are
//!    unfolded; if the check fails, `v` is put in whnf and checked again)
//!    and a type check `type(?m) =?= type(value)`. Non-patterns are
//!    postponed (or, with `postpone = false`, approximated first-order);
//! 4. proof irrelevance;
//! 5. `whnf_core` both sides, then lazy delta: at each step Nat offsets,
//!    Nat literal evaluation, then unfold the side with the greater height
//!    (both if equal, after trying argument-wise unification when the head
//!    constants agree; if that runs out of depth, unfolding still decides,
//!    as in the kernel), re-running 1–3 on the new pair;
//! 6. stuck: same constant (levels unified), same local, same projection,
//!    application congruence, η (`fun x => f x =?= g`), structure η
//!    (`p =?= S.mk a b` ⇐ `p.1 =?= a`, `p.2 =?= b`), unit-like types;
//! 7. if a side is stuck on an unassigned metavariable (head, recursor
//!    major premise, projection, quotient), postpone; otherwise fail.
//!
//! **Nat offsets.** Supported forms: literals, `Nat.zero`, `Nat.succ e`, and
//! `Nat.add e k` with `k` a literal (only if the environment's `Nat.add`
//! is the kernel's reference definition, which recurses on the second
//! argument, so that `Nat.add e k ≡ succᵏ e`). `succᵃ e =?= succᵇ e'`
//! cancels the common successors; `succᵏ e =?= n` becomes `e =?= n - k`
//! (false if `n < k`). Extension: `Nat.add a b =?= n` with `a` a closed
//! numeral and `b` stuck on a metavariable becomes `b =?= n - a`, so
//! `Nat.add 2 ?n =?= 5` solves `?n := 3`. Everything else goes through
//! ordinary reduction (`Nat.add ?n 2 =?= 5` unfolds to `succ (succ ?n)`);
//! `Nat.add ?n ?n =?= 4` is stuck and postponed.
//!
//! **Backtracking.** `is_def_eq` restores the metavariable context on
//! failure, and every alternative inside it that may partially assign
//! (argument lists, η, structure η, flex choices) runs under its own
//! checkpoint.
//!
//! **Postponement.** Postponed constraints are answered `true` tentatively
//! and stored with their local context. `synthesize_postponed` re-checks
//! them until no progress; its final pass applies first-order
//! approximation (`?m a₁…aₙ =?= f b₁…bₖ` ⇒ `?m b… =?= f b…` and
//! `aᵢ =?= bᵢ` pointwise on the last `min(n, k)` arguments), then constant
//! approximation (`?m a… := fun _ … => v`), and reports what is left.

use crate::error::{MetaError, MetaResult};
use crate::lctx::LocalContext;
use crate::mctx::{MVarKind, PostponedEq};
use crate::meta::{Meta, Transparency};
use crate::whnf::numeral;
use kernel::env::{ConstantInfo, ReducibilityHint, names};
use kernel::expr::MVarId;
use kernel::nat::NatOp;
use kernel::{Expr, ExprKind, FVarId, Level};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::cmp::Ordering;
use std::sync::Arc;

/// Iteration bound for `synthesize_postponed` (each round must assign
/// something, so this is only a guard against pathological loops).
const MAX_SYNTH_ROUNDS: usize = 10_000;

impl<'a> Meta<'a> {
    /// Unify `t` and `s`. On failure every assignment made is rolled back.
    pub fn is_def_eq(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        self.attempt(|m| m.def_eq(t, s))
    }

    /// `is_def_eq` that may not assign metavariables or postpone anything:
    /// succeeds only if `t ≡ s` holds as it stands.
    pub fn is_def_eq_no_assign(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let cp = self.mctx.save();
        let r = self.is_def_eq(t, s)?;
        if r && self.mctx.changed_since(cp) {
            self.mctx.restore(cp);
            return Ok(false);
        }
        Ok(r)
    }

    /// Run `f` under a checkpoint, restoring it unless `f` returns `Ok(true)`.
    pub(crate) fn attempt(&mut self, f: impl FnOnce(&mut Self) -> MetaResult<bool>) -> MetaResult<bool> {
        let cp = self.mctx.save();
        match f(self) {
            Ok(true) => Ok(true),
            r => {
                self.mctx.restore(cp);
                r
            }
        }
    }

    fn def_eq(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        if t == s {
            return Ok(true);
        }
        let Some(_guard) = crate::depth::enter() else { return Err(MetaError::DeepRecursion) };
        let t = self.instantiate_head(t);
        let s = self.instantiate_head(s);
        if t == s {
            return Ok(true);
        }
        // Pairs without metavariables are decided once (both verdicts), as
        // in Lean's `isDefEq` cache: a failing comparison deep inside
        // nested applications is otherwise repeated by every alternative of
        // every enclosing level (same-head arguments, unfolding, then
        // congruence on the stuck terms), exponentially in the nesting.
        // Such a pair assigns and postpones nothing, and its verdict
        // depends only on the transparency (the local context only grows).
        // A verdict reached after a refusal of the recursion budget may be
        // incomplete and is not cached.
        if t.has_mvar() || s.has_mvar() {
            return self.def_eq_core(t, s);
        }
        let key = (self.config.transparency, t, s);
        if let Some((r, open)) = self.defeq_cache.get(&key) {
            if *open {
                crate::depth::count_open_nat_eval();
            }
            return Ok(*r);
        }
        let trips = crate::depth::trips();
        let soft = crate::depth::soft_trips();
        let evals = crate::depth::open_nat_evals();
        let r = self.def_eq_core(key.1.clone(), key.2.clone())?;
        if crate::depth::trips() == trips && crate::depth::soft_trips() == soft && !crate::depth::aborting() {
            self.defeq_cache.insert(key, (r, crate::depth::open_nat_evals() != evals));
        }
        Ok(r)
    }

    fn def_eq_core(&mut self, t: Expr, s: Expr) -> MetaResult<bool> {
        if let Some(r) = self.quick(&t, &s)? {
            return Ok(r);
        }
        if let Some(r) = self.flex(&t, &s)? {
            return Ok(r);
        }
        // Same constant: unify the levels rather than unfolding (which could
        // lose the level constraint). If they do not unify, the constant
        // may still be unfolded below.
        if let (ExprKind::Const(n1, l1), ExprKind::Const(n2, l2)) = (t.kind(), s.kind())
            && n1 == n2
            && self.is_levels_def_eq(l1, l2)?
        {
            return Ok(true);
        }
        if let Some(r) = self.proof_irrel(&t, &s)? {
            return Ok(r);
        }
        let t1 = self.whnf_core(&t);
        let s1 = self.whnf_core(&s);
        self.lazy_delta(t1, s1)
    }

    fn quick(&mut self, t: &Expr, s: &Expr) -> MetaResult<Option<bool>> {
        Ok(match (t.kind(), s.kind()) {
            (ExprKind::Sort(a), ExprKind::Sort(b)) => Some(self.is_level_def_eq(a, b)?),
            (ExprKind::Lam(..), ExprKind::Lam(..)) | (ExprKind::Pi(..), ExprKind::Pi(..)) => {
                Some(self.def_eq_binding(t, s)?)
            }
            (ExprKind::Lit(a), ExprKind::Lit(b)) => Some(a == b),
            _ => None,
        })
    }

    fn def_eq_binding(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let (n, bi, d1, b1) = t.binding().expect("binder");
        let (_, _, d2, b2) = s.binding().expect("binder");
        if !self.def_eq(d1, d2)? {
            return Ok(false);
        }
        if !b1.has_loose_bvar(0) && !b2.has_loose_bvar(0) {
            return self.def_eq(&b1.lower_loose_bvars(1, 1), &b2.lower_loose_bvars(1, 1));
        }
        let (b1, b2) = (b1.clone(), b2.clone());
        self.with_local_decl(n.clone(), bi, d1.clone(), |m, x| m.def_eq(&b1.instantiate1(&x), &b2.instantiate1(&x)))
    }

    // ------------------------------------------------------------------
    // Flex cases

    /// The unassigned metavariable at the head of `e` (after head
    /// instantiation), if any.
    fn flex_head(&self, e: &Expr) -> Option<MVarId> {
        let m = e.get_app_fn().as_mvar()?;
        (!self.mctx.is_assigned(m)).then_some(m)
    }

    fn can_assign(&self, m: MVarId) -> bool {
        if self.mctx.is_assignable(m) {
            return true;
        }
        self.config.assign_synthetic_opaque
            && !self.mctx.is_assigned(m)
            && !self.mctx.is_delayed_assigned(m)
            && self.mctx.decl(m).is_some_and(|d| d.depth == self.mctx.depth())
    }

    fn flex(&mut self, t: &Expr, s: &Expr) -> MetaResult<Option<bool>> {
        let tm = self.flex_head(t).filter(|m| self.can_assign(*m));
        let sm = self.flex_head(s).filter(|m| self.can_assign(*m));
        match (tm, sm) {
            (None, None) => Ok(None),
            (Some(_), None) => Ok(Some(self.assign_flex(t, s)?)),
            (None, Some(_)) => Ok(Some(self.assign_flex(s, t)?)),
            (Some(m), Some(n)) => {
                if m == n {
                    // ?m as =?= ?m bs: try the arguments, otherwise postpone.
                    if t.get_app_num_args() == s.get_app_num_args() && self.attempt(|me| me.def_eq_args(t, s))? {
                        return Ok(Some(true));
                    }
                    return Ok(Some(self.postpone_or_approx(t, s)?));
                }
                // Prefer assigning a natural metavariable, and (for two
                // bare metavariables) the one with the larger context.
                let kind = |me: &Self, x: MVarId| me.mctx.decl(x).map(|d| d.kind);
                let mut first_t = true;
                if kind(self, m) != Some(MVarKind::Natural) && kind(self, n) == Some(MVarKind::Natural) {
                    first_t = false;
                } else if t.get_app_num_args() == 0 && s.get_app_num_args() == 0 {
                    let lm = self.mctx.decl(m).map(|d| d.lctx.clone());
                    let ln = self.mctx.decl(n).map(|d| d.lctx.clone());
                    if let (Some(lm), Some(ln)) = (lm, ln) {
                        first_t = ln.is_subset_of(&lm);
                    }
                }
                let (a, b) = if first_t { (t, s) } else { (s, t) };
                if self.is_pattern(a) && self.attempt(|me| me.process_assignment(a, b))? {
                    return Ok(Some(true));
                }
                if self.is_pattern(b) && self.attempt(|me| me.process_assignment(b, a))? {
                    return Ok(Some(true));
                }
                if self.is_pattern(a) && self.is_pattern(b) {
                    return Ok(Some(false));
                }
                Ok(Some(self.postpone_or_approx(t, s)?))
            }
        }
    }

    /// `t` has an assignable metavariable head.
    fn assign_flex(&mut self, t: &Expr, v: &Expr) -> MetaResult<bool> {
        if self.is_pattern(t) {
            return self.process_assignment(t, v);
        }
        self.postpone_or_approx(t, v)
    }

    fn postpone_or_approx(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        if self.config.postpone {
            self.postpone(t, s);
            Ok(true)
        } else {
            self.approx(t, s)
        }
    }

    fn postpone(&mut self, t: &Expr, s: &Expr) {
        let lctx = self.lctx.clone();
        self.mctx.push_postponed(PostponedEq { lhs: t.clone(), rhs: s.clone(), lctx });
    }

    /// The arguments of `?m a₁ … aₙ` are distinct, non-let locals.
    pub fn is_pattern(&mut self, e: &Expr) -> bool {
        let args = e.get_app_args();
        let mut seen: Vec<FVarId> = Vec::new();
        for a in &args {
            let a = self.instantiate_head(a);
            let Some(x) = a.as_fvar() else { return false };
            if seen.contains(&x) || self.lctx.get(x).is_some_and(|d| d.is_let()) {
                return false;
            }
            seen.push(x);
        }
        true
    }

    /// Solve the pattern `?m xs =?= v`.
    fn process_assignment(&mut self, t: &Expr, v: &Expr) -> MetaResult<bool> {
        let (head, args) = t.get_app_fn_args();
        let Some(m) = head.as_mvar() else { return Ok(false) };
        let xs: Vec<FVarId> = args.iter().filter_map(|a| self.instantiate_head(a).as_fvar()).collect();
        if xs.len() != args.len() {
            return Ok(false);
        }
        let decl = self.mctx.decl(m).ok_or(MetaError::UnknownMVar(m))?.clone();
        let mut v = self.instantiate_mvars(v);
        let body = loop {
            if let Some(b) = self.check_assignment(m, &decl.lctx, &xs, &v)? {
                break b;
            }
            // The offending occurrence may disappear by reduction.
            let w = self.whnf(&v);
            if w == v {
                return Ok(false);
            }
            v = self.instantiate_mvars(&w);
        };
        let mut val = body.abstract_fvars(&xs);
        for i in (0..xs.len()).rev() {
            let Some(d) = self.lctx.get(xs[i]).cloned() else { return Ok(false) };
            let ty = self.instantiate_mvars(&d.ty);
            let Some(ty) = self.check_assignment(m, &decl.lctx, &xs[..i], &ty)? else { return Ok(false) };
            val = Expr::lam(d.name.clone(), d.bi, ty.abstract_fvars(&xs[..i]), val);
        }
        if self.config.check_assignment_types {
            let Ok(vty) = self.infer_type(&val) else { return Ok(false) };
            let mty = self.instantiate_mvars(&decl.ty);
            if !self.with_transparency(Transparency::Default, |me| me.def_eq(&mty, &vty))? {
                return Ok(false);
            }
        }
        if self.mctx.is_assigned(m) {
            // Solved while unifying the types.
            let t2 = self.instantiate_mvars(t);
            return self.def_eq(&t2, &v);
        }
        self.mctx.assign(m, val);
        Ok(true)
    }

    /// Occurs and scope check of a candidate value for `?m` (with context
    /// `mlctx`, abstracting `xs`). `None` if it fails. May restrict the
    /// context of metavariables of `e` (assigning them to fresh ones).
    fn check_assignment(&mut self, m: MVarId, mlctx: &LocalContext, xs: &[FVarId], e: &Expr) -> MetaResult<Option<Expr>> {
        let mut cache = FxHashMap::default();
        self.check_rec(m, mlctx, xs, e, &mut cache)
    }

    fn check_rec(
        &mut self,
        m: MVarId,
        mlctx: &LocalContext,
        xs: &[FVarId],
        e: &Expr,
        cache: &mut FxHashMap<Expr, Option<Expr>>,
    ) -> MetaResult<Option<Expr>> {
        if !e.has_fvar() && !e.has_mvar() {
            return Ok(Some(e.clone()));
        }
        if let Some(r) = cache.get(e) {
            return Ok(r.clone());
        }
        macro_rules! sub {
            ($x:expr) => {
                match self.check_rec(m, mlctx, xs, $x, cache)? {
                    Some(r) => r,
                    None => {
                        cache.insert(e.clone(), None);
                        return Ok(None);
                    }
                }
            };
        }
        let r = match e.kind() {
            ExprKind::FVar(id) => {
                if xs.contains(id) || mlctx.contains(*id) {
                    e.clone()
                } else if let Some(val) = self.lctx.get(*id).and_then(|d| d.value.clone()) {
                    sub!(&val)
                } else {
                    cache.insert(e.clone(), None);
                    return Ok(None);
                }
            }
            ExprKind::MVar(n) => {
                if *n == m {
                    cache.insert(e.clone(), None);
                    return Ok(None);
                }
                if let Some(v) = self.mctx.assignment(*n).cloned() {
                    let v = self.instantiate_mvars(&v);
                    sub!(&v)
                } else {
                    match self.restrict_mvar(*n, mlctx)? {
                        Some(r) => r,
                        None => {
                            cache.insert(e.clone(), None);
                            return Ok(None);
                        }
                    }
                }
            }
            ExprKind::App(f, a) => {
                let f2 = sub!(f);
                let a2 = sub!(a);
                if f2.ptr_eq(f) && a2.ptr_eq(a) { e.clone() } else { Expr::app(f2, a2) }
            }
            ExprKind::Lam(n, bi, t, b) | ExprKind::Pi(n, bi, t, b) => {
                let t2 = sub!(t);
                let b2 = sub!(b);
                if e.is_lambda() { Expr::lam(n.clone(), *bi, t2, b2) } else { Expr::pi(n.clone(), *bi, t2, b2) }
            }
            ExprKind::Let(n, t, v, b) => {
                let t2 = sub!(t);
                let v2 = sub!(v);
                let b2 = sub!(b);
                Expr::let_(n.clone(), t2, v2, b2)
            }
            ExprKind::Proj(s, i, x) => {
                let x2 = sub!(x);
                Expr::proj(s.clone(), *i, x2)
            }
            _ => e.clone(),
        };
        cache.insert(e.clone(), Some(r.clone()));
        Ok(Some(r))
    }

    /// An unassigned `?n` occurring in a value for a metavariable with
    /// context `mlctx`: fine if `?n`'s context is contained in `mlctx`;
    /// otherwise, if `?n` is assignable and its type only mentions locals of
    /// the intersection, `?n := ?n'` with `?n'` in the intersection.
    fn restrict_mvar(&mut self, n: MVarId, mlctx: &LocalContext) -> MetaResult<Option<Expr>> {
        let nd = self.mctx.decl(n).ok_or(MetaError::UnknownMVar(n))?.clone();
        if nd.lctx.is_subset_of(mlctx) {
            return Ok(Some(Expr::mvar(n)));
        }
        if !self.mctx.is_assignable(n) {
            return Ok(None);
        }
        let new_lctx = nd.lctx.intersect(mlctx);
        let ty = self.instantiate_mvars(&nd.ty);
        if !self.well_scoped(&ty, &new_lctx) {
            return Ok(None);
        }
        let n2 = self.mctx.mk_expr_mvar(Arc::new(new_lctx), ty, nd.kind, nd.user_name.clone());
        self.mctx.assign(n, Expr::mvar(n2));
        Ok(Some(Expr::mvar(n2)))
    }

    /// Every local of `e` is in `lctx`, and every metavariable of `e` has a
    /// context contained in `lctx`.
    fn well_scoped(&self, e: &Expr, lctx: &LocalContext) -> bool {
        let mut ok = true;
        e.for_each(&mut |s, _| {
            if !ok || (!s.has_fvar() && !s.has_mvar()) {
                return false;
            }
            match s.kind() {
                ExprKind::FVar(x) => ok = lctx.contains(*x),
                ExprKind::MVar(n) => ok = self.mctx.decl(*n).is_some_and(|d| d.lctx.is_subset_of(lctx)),
                _ => {}
            }
            true
        });
        ok
    }

    // ------------------------------------------------------------------
    // Approximations (used when not postponing, and in the final pass)

    fn approx(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        for (a, b) in [(t, s), (s, t)] {
            if self.flex_head(a).is_some_and(|m| self.can_assign(m)) && self.attempt(|me| me.fo_approx(a, b))? {
                return Ok(true);
            }
        }
        for (a, b) in [(t, s), (s, t)] {
            if self.flex_head(a).is_some_and(|m| self.can_assign(m)) && self.attempt(|me| me.const_approx(a, b))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `?m a₁…aₙ =?= f b₁…bₖ`: unify the last `min(n, k)` arguments
    /// pointwise and the remaining prefixes.
    fn fo_approx(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let (_, ta) = t.get_app_fn_args();
        let (_, sa) = s.get_app_fn_args();
        let j = ta.len().min(sa.len());
        if j == 0 {
            return Ok(false);
        }
        let tp = strip_args(t, j);
        let sp = strip_args(s, j);
        if !self.def_eq(&tp, &sp)? {
            return Ok(false);
        }
        for i in 0..j {
            let (a, b) = (&ta[ta.len() - j + i], &sa[sa.len() - j + i]);
            if !self.def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `?m a₁…aₙ := fun _ … _ => s` (the binder types are read off `?m`'s
    /// type, which must syntactically start with `n` Πs).
    fn const_approx(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let Some(m) = self.flex_head(t) else { return Ok(false) };
        let n = t.get_app_num_args();
        if n == 0 {
            return Ok(false);
        }
        let mut ty = self.instantiate_mvars(&self.mvar_type(m)?);
        let mut doms = Vec::new();
        for _ in 0..n {
            if !ty.is_pi() && !ty.has_loose_bvars() {
                ty = self.whnf(&ty);
            }
            let ExprKind::Pi(nm, bi, d, b) = ty.kind() else { return Ok(false) };
            doms.push((nm.clone(), *bi, d.clone()));
            ty = b.clone();
        }
        let s = self.instantiate_mvars(s);
        if s.has_loose_bvars() {
            return Ok(false);
        }
        let val = doms.into_iter().rev().fold(s.lift_loose_bvars(0, n as u32), |acc, (nm, bi, d)| Expr::lam(nm, bi, d, acc));
        self.def_eq(&Expr::mvar(m), &val)
    }

    // ------------------------------------------------------------------
    // Proof irrelevance

    fn proof_irrel(&mut self, t: &Expr, s: &Expr) -> MetaResult<Option<bool>> {
        if matches!(t.kind(), ExprKind::Sort(_) | ExprKind::Pi(..) | ExprKind::Lit(_))
            || matches!(s.kind(), ExprKind::Sort(_) | ExprKind::Pi(..) | ExprKind::Lit(_))
        {
            return Ok(None);
        }
        let Ok(tt) = self.infer_type(t) else { return Ok(None) };
        if !matches!(self.is_prop(&tt), Ok(true)) {
            return Ok(None);
        }
        let Ok(st) = self.infer_type(s) else { return Ok(None) };
        Ok(Some(self.def_eq(&tt, &st)?))
    }

    // ------------------------------------------------------------------
    // Lazy delta

    fn lazy_delta(&mut self, mut t: Expr, mut s: Expr) -> MetaResult<bool> {
        loop {
            if t == s {
                return Ok(true);
            }
            if let Some(r) = self.quick(&t, &s)? {
                return Ok(r);
            }
            if let Some(r) = self.flex(&t, &s)? {
                return Ok(r);
            }
            if let Some(r) = self.def_eq_offset(&t, &s)? {
                return Ok(r);
            }
            if let Some(v) = self.reduce_nat(&t) {
                t = v;
                continue;
            }
            if let Some(v) = self.reduce_nat(&s) {
                s = v;
                continue;
            }
            let dt = self.delta_hint(&t);
            let ds = self.delta_hint(&s);
            match (dt, ds) {
                (None, None) => break,
                (Some(_), None) => t = self.unfold_step(&t),
                (None, Some(_)) => s = self.unfold_step(&s),
                (Some(ht), Some(hs)) => match compare_hints(ht, hs) {
                    Ordering::Less => t = self.unfold_step(&t),
                    Ordering::Greater => s = self.unfold_step(&s),
                    Ordering::Equal => {
                        if t.is_app() && s.is_app() && t.get_app_num_args() == s.get_app_num_args() {
                            let same = match (t.get_app_fn().as_const(), s.get_app_fn().as_const()) {
                                (Some((n1, _)), Some((n2, _))) => n1 == n2,
                                _ => false,
                            };
                            if same {
                                // A shortcut: when it does not succeed,
                                // unfolding decides. The arguments can be
                                // much deeper to compare than the unfolded
                                // terms (`({ p with a := p.a + 4096 }).b =?=
                                // p.b`), so running out of depth here falls
                                // back to unfolding too, as in the kernel.
                                let was_aborting = crate::depth::aborting();
                                let trips = crate::depth::trips();
                                match self.attempt(|me| me.def_eq_app(&t, &s)) {
                                    Ok(true) => return Ok(true),
                                    Ok(false) => {}
                                    Err(MetaError::DeepRecursion) if !was_aborting => {}
                                    Err(e) => return Err(e),
                                }
                                if !was_aborting {
                                    crate::depth::resume(trips);
                                }
                            }
                        }
                        t = self.unfold_step(&t);
                        s = self.unfold_step(&s);
                    }
                },
            }
        }
        self.rigid(&t, &s)
    }

    fn unfold_step(&mut self, e: &Expr) -> Expr {
        if let Some(r) = self.unfold_offset(e) {
            return r;
        }
        let u = self.unfold_definition(e).expect("delta_hint implies unfoldable");
        self.whnf_core(&u)
    }

    /// Lean's smart unfolding for `Nat.add`: `a + k` (a literal `k > 0`,
    /// `a` not a numeral, through the instances or `Nat.add`) unfolds to
    /// `succ (a + (k - 1))` rather than to the recursor `Nat.add` is
    /// compiled to. The result is again an offset term, so comparing it
    /// with another one cancels the successors arithmetically instead of
    /// peeling them one at a time (which for a big literal recurses once
    /// per unit). Not with metavariables in `a`, whose assignments would
    /// see the unfolding, nor with a closed `a`, which literal arithmetic
    /// evaluates. An `a` with locals that reduces to a numeral `n` (as
    /// `(q b).pc` with `q b := ⟨0x40080004, b⟩`) gives the literal `n + k`
    /// (with the budget of `reduce_nat` for open applications). The caller
    /// checks that the head may be unfolded.
    pub(crate) fn unfold_offset(&mut self, e: &Expr) -> Option<Expr> {
        if !self.env.extensions().nat || e.get_app_fn().is_const_named(&names::nat_succ()) {
            return None;
        }
        let (Some(a), k) = self.nat_offset(e)? else { return None };
        if k == BigUint::from(0u32) || crate::util::has_expr_mvar(&a) || self.nat_closed(&a, 0) {
            return None;
        }
        if let Some(n) = self.open_nat(e, |m| m.whnf_numeral(&a)) {
            return Some(Expr::nat_lit(n + k));
        }
        let rest = self.mk_offset(a, k - 1u32);
        Some(Expr::app(Expr::cnst(names::nat_succ(), Vec::<Level>::new()), rest))
    }

    // ------------------------------------------------------------------
    // Stuck terms

    fn rigid(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        match (t.kind(), s.kind()) {
            (ExprKind::Const(n1, l1), ExprKind::Const(n2, l2)) if n1 == n2 => {
                if self.is_levels_def_eq(l1, l2)? {
                    return Ok(true);
                }
            }
            (ExprKind::FVar(a), ExprKind::FVar(b)) if a == b => return Ok(true),
            (ExprKind::MVar(a), ExprKind::MVar(b)) if a == b => return Ok(true),
            (ExprKind::Proj(s1, i1, x1), ExprKind::Proj(s2, i2, x2)) if s1 == s2 && i1 == i2 => {
                let (x1, x2) = (x1.clone(), x2.clone());
                if self.attempt(|me| me.def_eq(&x1, &x2))? {
                    return Ok(true);
                }
            }
            _ => {}
        }
        if t.is_app()
            && s.is_app()
            && t.get_app_num_args() == s.get_app_num_args()
            && self.attempt(|me| me.def_eq_app(t, s))?
        {
            return Ok(true);
        }
        if self.attempt(|me| me.try_eta(t, s))? {
            return Ok(true);
        }
        if self.attempt(|me| me.try_eta_struct(t, s))? || self.attempt(|me| me.try_eta_struct(s, t))? {
            return Ok(true);
        }
        if self.attempt(|me| me.def_eq_unit_like(t, s))? {
            return Ok(true);
        }
        if self.config.postpone && (self.get_stuck_mvar(t).is_some() || self.get_stuck_mvar(s).is_some()) {
            self.postpone(t, s);
            return Ok(true);
        }
        Ok(false)
    }

    fn def_eq_app(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let (tf, sf) = (t.get_app_fn().clone(), s.get_app_fn().clone());
        Ok(self.def_eq(&tf, &sf)? && self.def_eq_args(t, s)?)
    }

    fn def_eq_args(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let ta = t.get_app_args();
        let sa = s.get_app_args();
        if ta.len() != sa.len() {
            return Ok(false);
        }
        for (a, b) in ta.iter().zip(sa.iter()) {
            if !self.def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `(fun x => b) =?= s` with `s` not a lambda: η-expand `s`.
    fn try_eta(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        for (a, b) in [(t, s), (s, t)] {
            if a.is_lambda() && !b.is_lambda() {
                let Ok(bt) = self.infer_type(b) else { return Ok(false) };
                let bt = self.whnf(&bt);
                let ExprKind::Pi(n, bi, d, _) = bt.kind() else { return Ok(false) };
                let expanded = Expr::lam(n.clone(), *bi, d.clone(), Expr::app(b.lift_loose_bvars(0, 1), Expr::bvar(0)));
                return self.def_eq(a, &expanded);
            }
        }
        Ok(false)
    }

    /// `t =?= S.mk ps fs` for structure-like `S`: types agree and
    /// `t.i =?= fᵢ` for every field.
    fn try_eta_struct(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let (sh, sargs) = s.get_app_fn_args();
        let Some((cn, _)) = sh.as_const() else { return Ok(false) };
        let env = self.env;
        let Some(ConstantInfo::Constructor(cv)) = env.get(cn) else { return Ok(false) };
        let (np, nf) = (cv.nparams as usize, cv.nfields as usize);
        if sargs.len() != np + nf || env.structure_like(&cv.induct).is_none() {
            return Ok(false);
        }
        let (Ok(tt), Ok(st)) = (self.infer_type(t), self.infer_type(s)) else { return Ok(false) };
        if !self.def_eq(&tt, &st)? {
            return Ok(false);
        }
        for i in 0..nf {
            let p = Expr::proj(cv.induct.clone(), i as u32, t.clone());
            if !self.def_eq(&p, &sargs[np + i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Two values of a structure-like type without fields are equal.
    fn def_eq_unit_like(&mut self, t: &Expr, s: &Expr) -> MetaResult<bool> {
        let Ok(tt) = self.infer_type(t) else { return Ok(false) };
        let tt = self.whnf(&tt);
        let Some((n, _)) = tt.get_app_fn().as_const() else { return Ok(false) };
        let env = self.env;
        let Some(iv) = env.structure_like(n) else { return Ok(false) };
        let Some(ConstantInfo::Constructor(cv)) = env.get(&iv.ctors[0]) else { return Ok(false) };
        if cv.nfields != 0 {
            return Ok(false);
        }
        let Ok(st) = self.infer_type(s) else { return Ok(false) };
        self.def_eq(&tt, &st)
    }

    // ------------------------------------------------------------------
    // Nat offsets

    fn add_is_reference(&self) -> bool {
        self.env.extensions().nat_op(NatOp::Add)
    }

    /// `e` as `succᵏ base` (`base = None`: `e` is the numeral `k`).
    fn nat_offset(&mut self, e: &Expr) -> Option<(Option<Expr>, BigUint)> {
        let e = &self.instantiate_head(e);
        if let Some(n) = numeral(e) {
            return Some((None, n));
        }
        if let Some(l) = crate::util::nat_ofnat(e) {
            return numeral(&l).map(|n| (None, n));
        }
        if let Some((a, b)) = crate::util::nat_hadd(e) {
            let k = offset_literal(&self.instantiate_head(&b))?;
            let (b, j) = self.nat_offset(&a).unwrap_or((Some(a.clone()), BigUint::from(0u32)));
            return Some((b, j + k));
        }
        let (f, args) = e.get_app_fn_args();
        let (n, ls) = f.as_const()?;
        if !ls.is_empty() {
            return None;
        }
        if *n == names::nat_succ() && args.len() == 1 {
            let (b, k) = self.nat_offset(&args[0]).unwrap_or((Some(args[0].clone()), BigUint::from(0u32)));
            return Some((b, k + 1u32));
        }
        if *n == NatOp::Add.name() && args.len() == 2 && self.add_is_reference() {
            let k = offset_literal(&self.instantiate_head(&args[1]))?;
            let (b, j) = self.nat_offset(&args[0]).unwrap_or((Some(args[0].clone()), BigUint::from(0u32)));
            return Some((b, j + k));
        }
        None
    }

    fn mk_offset(&self, base: Expr, k: BigUint) -> Expr {
        if k == BigUint::from(0u32) {
            return base;
        }
        if let Some(e) = crate::util::mk_nat_hadd(self.env, base.clone(), Expr::nat_lit(k.clone())) {
            return e;
        }
        if self.add_is_reference() {
            return Expr::apps(Expr::cnst(NatOp::Add.name(), Vec::<Level>::new()), [base, Expr::nat_lit(k)]);
        }
        let mut r = base;
        let mut i = BigUint::from(0u32);
        while i < k {
            r = Expr::app(Expr::cnst(names::nat_succ(), Vec::<Level>::new()), r);
            i += 1u32;
        }
        r
    }

    fn def_eq_offset(&mut self, t: &Expr, s: &Expr) -> MetaResult<Option<bool>> {
        if !self.env.extensions().nat {
            return Ok(None);
        }
        let ot = self.nat_offset(t);
        let os = self.nat_offset(s);
        match (ot, os) {
            (Some((None, a)), Some((None, b))) => Ok(Some(a == b)),
            (Some((Some(a), k1)), Some((Some(b), k2))) => {
                Ok(Some(match k1.cmp(&k2) {
                    Ordering::Equal => self.def_eq(&a, &b)?,
                    Ordering::Greater => {
                        let a2 = self.mk_offset(a, k1 - k2);
                        self.def_eq(&a2, &b)?
                    }
                    Ordering::Less => {
                        let b2 = self.mk_offset(b, k2 - k1);
                        self.def_eq(&a, &b2)?
                    }
                }))
            }
            (Some((Some(a), k)), Some((None, n))) | (Some((None, n)), Some((Some(a), k))) => {
                if n < k {
                    return Ok(Some(false));
                }
                Ok(Some(self.def_eq(&a, &Expr::nat_lit(n - k))?))
            }
            (None, Some((None, n))) => self.def_eq_add_numeral(t, n),
            (Some((None, n)), None) => self.def_eq_add_numeral(s, n),
            _ => Ok(None),
        }
    }

    /// `Nat.add a b =?= n` with `a` a closed numeral and `b` stuck on a
    /// metavariable: `b =?= n - a` (false if `a > n`).
    fn def_eq_add_numeral(&mut self, e: &Expr, n: BigUint) -> MetaResult<Option<bool>> {
        if !self.add_is_reference() {
            return Ok(None);
        }
        let (f, args) = e.get_app_fn_args();
        if !f.is_const_named(&NatOp::Add.name()) || args.len() != 2 || args[0].has_mvar() {
            return Ok(None);
        }
        let b = self.whnf(&args[1]);
        if self.get_stuck_mvar(&b).is_none() {
            return Ok(None);
        }
        let Some(a) = self.whnf_numeral(&args[0]) else { return Ok(None) };
        if a > n {
            return Ok(Some(false));
        }
        Ok(Some(self.def_eq(&args[1], &Expr::nat_lit(n - a))?))
    }

    // ------------------------------------------------------------------
    // Postponed constraints

    /// Solve one postponed constraint `?m a₁…aₙ =?= f b₁…bₖ` by first-order
    /// approximation (the first step of the final pass of
    /// `synthesize_postponed`). Returns whether one was solved. Used before
    /// instance problems with metavariables are forced, so that
    /// `?f ?α =?= Id Nat` determines `?f` before `Pure ?f` is searched.
    pub fn fo_approx_one_postponed(&mut self) -> MetaResult<bool> {
        let cs = self.mctx.take_postponed();
        let mut done = false;
        let mut rest = Vec::new();
        for c in cs {
            if !done {
                let lhs = self.instantiate_mvars(&c.lhs);
                let rhs = self.instantiate_mvars(&c.rhs);
                let ok = self.with_lctx(c.lctx.clone(), |me| -> MetaResult<bool> {
                    for (a, b) in [(&lhs, &rhs), (&rhs, &lhs)] {
                        if me.flex_head(a).is_some_and(|m| me.can_assign(m))
                            && me.flex_head(b).is_none()
                            && me.attempt(|me| me.fo_approx(a, b))?
                        {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                })?;
                if ok {
                    done = true;
                    continue;
                }
            }
            rest.push(c);
        }
        for c in rest {
            self.mctx.push_postponed(c);
        }
        Ok(done)
    }

    /// Re-check postponed constraints (expression and level) until no
    /// more progress is made. With `final_pass`, approximate what remains
    /// (see the module docs) and fail if anything is still unsolved.
    /// A postponed constraint that turns out to be false is an error.
    pub fn synthesize_postponed(&mut self, final_pass: bool) -> MetaResult<()> {
        for _ in 0..MAX_SYNTH_ROUNDS {
            let before = self.mctx.num_assigned();
            let cs = self.mctx.take_postponed();
            for c in &cs {
                let lhs = self.instantiate_mvars(&c.lhs);
                let rhs = self.instantiate_mvars(&c.rhs);
                if !self.with_lctx(c.lctx.clone(), |me| me.is_def_eq(&lhs, &rhs))? {
                    return Err(MetaError::UnificationFailed { lhs, rhs });
                }
            }
            let levels = self.process_postponed_levels(false);
            if let Some(c) = levels.iter().find(|c| !self.mctx.has_assignable_level_mvar(&c.lhs) && !self.mctx.has_assignable_level_mvar(&c.rhs)) {
                return Err(MetaError::StuckLevels(vec![(c.lhs.clone(), c.rhs.clone())]));
            }
            if self.mctx.postponed().is_empty() && self.mctx.postponed_levels().is_empty() {
                return Ok(());
            }
            if self.mctx.num_assigned() != before {
                continue;
            }
            if !final_pass {
                return Ok(());
            }
            // Final pass: approximate one expression constraint.
            let cs = self.mctx.take_postponed();
            let mut done = false;
            let mut rest = Vec::new();
            for c in cs {
                if !done {
                    let lhs = self.instantiate_mvars(&c.lhs);
                    let rhs = self.instantiate_mvars(&c.rhs);
                    if self.with_lctx(c.lctx.clone(), |me| me.approx(&lhs, &rhs))? {
                        done = true;
                        continue;
                    }
                }
                rest.push(c);
            }
            for c in rest {
                self.mctx.push_postponed(c);
            }
            if done {
                continue;
            }
            let before_levels = self.mctx.num_assigned();
            let levels = self.process_postponed_levels(true);
            if self.mctx.num_assigned() != before_levels {
                continue;
            }
            if !self.mctx.postponed().is_empty() {
                let cs: Vec<(Expr, Expr)> = self.mctx.postponed().iter().map(|c| (c.lhs.clone(), c.rhs.clone())).collect();
                let cs = cs.into_iter().map(|(a, b)| (self.instantiate_mvars(&a), self.instantiate_mvars(&b))).collect();
                return Err(MetaError::Stuck(cs));
            }
            if !levels.is_empty() {
                let cs = levels
                    .iter()
                    .map(|c| (self.instantiate_level_mvars(&c.lhs), self.instantiate_level_mvars(&c.rhs)))
                    .collect();
                return Err(MetaError::StuckLevels(cs));
            }
            return Ok(());
        }
        Err(MetaError::Stuck(Vec::new()))
    }
}

/// The value of a literal `k` in an offset `a + k`: a raw literal or
/// `OfNat.ofNat Nat k _` (as elaborated from a numeral).
fn offset_literal(e: &Expr) -> Option<BigUint> {
    if let ExprKind::Lit(kernel::Literal::Nat(k)) = e.kind() {
        return Some((**k).clone());
    }
    let l = crate::util::nat_ofnat(e)?;
    numeral(&l)
}

/// `e` without its last `j` arguments.
fn strip_args(e: &Expr, j: usize) -> Expr {
    let mut e = e.clone();
    for _ in 0..j {
        let ExprKind::App(f, _) = e.kind() else { break };
        e = f.clone();
    }
    e
}

/// `Less` ⇒ unfold the left side first; `Greater` ⇒ the right side.
fn compare_hints(a: ReducibilityHint, b: ReducibilityHint) -> Ordering {
    use Ordering::*;
    use ReducibilityHint::*;
    match (a, b) {
        (Regular(x), Regular(y)) => y.cmp(&x),
        (Opaque, Opaque) | (Abbrev, Abbrev) => Equal,
        (Opaque, _) => Greater,
        (_, Opaque) => Less,
        (Abbrev, _) => Less,
        (_, Abbrev) => Greater,
    }
}
