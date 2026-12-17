//! The `Meta` context (Lean's `MetaM`): an environment, a metavariable
//! context, the current local context, configuration (transparency,
//! postponement) and caches. Type inference (`infer.rs`), weak-head
//! normalization (`whnf.rs`), unification (`defeq.rs`, `level.rs`) are
//! methods on it.
//!
//! **Abstracting locals over metavariables** (`mk_lambda_fvars`,
//! `mk_pi_fvars`). The term is instantiated first, so locals hidden inside
//! assigned metavariables are abstracted too. An unassigned `?m` whose
//! local context contains one of the abstracted locals `xs` cannot stay as
//! it is (its eventual value may mention them). We follow Lean's
//! `elimMVarDeps`: let `ys` be the locals of `?m`'s context that are in `xs`,
//! plus those after them that depend on them. A fresh `?n : Π ys, T` is
//! created in `?m`'s context minus `ys`, and `?m` is replaced by `?n ys`
//! (let-bound `ys` become `let`s in `?n`'s type and are not applied).
//! - natural / synthetic `?m`: we assign `?m := ?n ys` right away;
//! - synthetic-opaque `?m` (a goal, which unification must not assign): we
//!   record the *delayed assignment* `?n ys := ?m`, and `instantiate_mvars`
//!   replaces `?n as` by `?m`'s value with `as` for `ys` once `?m` has been
//!   fully assigned (e.g. by a tactic).

use crate::error::{MetaError, MetaResult};
use crate::lctx::{LocalContext, LocalDecl};
use crate::mctx::{MVarKind, MetaCtx};
use crate::util::has_any_fvar;
use kernel::env::{ConstantInfo, ReducibilityHint};
use kernel::expr::MVarId;
use kernel::{BinderInfo, Environment, Expr, ExprKind, FVarId, Level, Name};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// Which definitions `whnf` and `is_def_eq` may unfold.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Transparency {
    /// Every definition and theorem.
    All,
    /// Every definition not marked irreducible (theorems are not unfolded).
    Default,
    /// Reducible definitions and instances.
    Instances,
    /// Only reducible definitions.
    Reducible,
}

/// Lean's `@[reducible]` / (default) / `@[irreducible]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReducibilityStatus {
    Reducible,
    Semireducible,
    Irreducible,
}

/// Elaborator-side reducibility attributes. The kernel does not know about
/// them; they only steer unfolding in `whnf` / `is_def_eq`. A definition
/// without an explicit status is reducible if its kernel hint is `Abbrev`,
/// and semireducible otherwise.
#[derive(Clone, Debug, Default)]
pub struct Reducibility {
    status: FxHashMap<Name, ReducibilityStatus>,
    instances: FxHashSet<Name>,
}

impl Reducibility {
    pub fn set_status(&mut self, n: Name, s: ReducibilityStatus) {
        self.status.insert(n, s);
    }
    pub fn add_instance(&mut self, n: Name) {
        self.instances.insert(n);
    }
    pub fn is_instance(&self, n: &Name) -> bool {
        self.instances.contains(n)
    }
    pub fn status(&self, n: &Name, info: &ConstantInfo) -> ReducibilityStatus {
        if let Some(s) = self.status.get(n) {
            return *s;
        }
        match info.hint() {
            ReducibilityHint::Abbrev if matches!(info, ConstantInfo::Definition { .. }) => ReducibilityStatus::Reducible,
            _ => ReducibilityStatus::Semireducible,
        }
    }
}

#[derive(Clone, Debug)]
pub struct MetaConfig {
    pub transparency: Transparency,
    /// Postpone non-pattern problems (`?m a =?= t` with `a` not distinct
    /// locals) and problems stuck on an unassigned metavariable, answering
    /// `true` tentatively; `synthesize_postponed` re-checks them. When
    /// `false`, such problems are tried with first-order approximation
    /// right away, and otherwise fail.
    pub postpone: bool,
    /// Allow unification to assign synthetic-opaque metavariables.
    pub assign_synthetic_opaque: bool,
    /// Check `type(?m) =?= type(v)` before assigning `?m := v`.
    pub check_assignment_types: bool,
}

impl Default for MetaConfig {
    fn default() -> MetaConfig {
        MetaConfig {
            transparency: Transparency::Default,
            postpone: true,
            assign_synthetic_opaque: false,
            check_assignment_types: true,
        }
    }
}

pub struct Meta<'a> {
    pub(crate) env: &'a Environment,
    pub mctx: MetaCtx,
    pub(crate) lctx: Arc<LocalContext>,
    pub config: MetaConfig,
    pub reducibility: Reducibility,
    /// Universe parameters in scope (of the declaration being elaborated).
    pub lparams: Vec<Name>,
    /// The caches also record whether the result was computed with the
    /// evaluation of open Nat applications (`depth::open_nat_evals`), so
    /// that a cache hit counts it again.
    pub(crate) infer_cache: FxHashMap<Expr, (Expr, bool)>,
    pub(crate) whnf_cache: FxHashMap<(Transparency, Expr), (Expr, bool)>,
    /// Verdicts of `def_eq` on pairs without metavariables (see
    /// `defeq.rs`).
    pub(crate) defeq_cache: FxHashMap<(Transparency, Expr, Expr), (bool, bool)>,
    /// Open Nat applications whose evaluation ran out of its budget
    /// (`whnf.rs`, `reduce_nat`; `depth::enter_open_nat`): not tried again.
    pub(crate) open_nat_failed: rustc_hash::FxHashSet<(Transparency, Expr)>,
    /// Replacement values used by `unfold_definition` (empty except under
    /// `#eval`, see [`Meta::set_eval_unfoldings`]): `f ↦ (lparams, value)`.
    pub(crate) eval_unfold: FxHashMap<Name, (Vec<Name>, Expr)>,
}

impl<'a> Meta<'a> {
    pub fn new(env: &'a Environment) -> Meta<'a> {
        Meta {
            env,
            mctx: MetaCtx::new(),
            lctx: Arc::new(LocalContext::new()),
            config: MetaConfig::default(),
            reducibility: Reducibility::default(),
            lparams: Vec::new(),
            infer_cache: FxHashMap::default(),
            whnf_cache: FxHashMap::default(),
            defeq_cache: FxHashMap::default(),
            open_nat_failed: Default::default(),
            eval_unfold: FxHashMap::default(),
        }
    }

    pub fn with_lparams(env: &'a Environment, lparams: Vec<Name>) -> Meta<'a> {
        let mut m = Meta::new(env);
        m.lparams = lparams;
        m
    }

    pub fn env(&self) -> &'a Environment {
        self.env
    }

    /// Drop the inference and whnf caches (needed after changing
    /// `reducibility` directly).
    pub fn clear_caches(&mut self) {
        self.infer_cache.clear();
        self.whnf_cache.clear();
        self.defeq_cache.clear();
        self.open_nat_failed.clear();
    }

    /// Set a reducibility attribute (and drop the caches).
    pub fn set_reducibility_status(&mut self, n: Name, s: ReducibilityStatus) {
        self.reducibility.set_status(n, s);
        self.clear_caches();
    }

    /// Mark a definition as an instance (and drop the caches).
    pub fn add_instance(&mut self, n: Name) {
        self.reducibility.add_instance(n);
        self.clear_caches();
    }

    // ------------------------------------------------------------------
    // Local context

    pub fn lctx(&self) -> &LocalContext {
        &self.lctx
    }
    pub fn lctx_arc(&self) -> Arc<LocalContext> {
        self.lctx.clone()
    }

    /// Declaration of a local of the current context.
    pub fn local_decl(&self, x: FVarId) -> MetaResult<&LocalDecl> {
        self.lctx.get(x).ok_or(MetaError::UnknownFVar(x))
    }

    /// Add `name : ty` to the local context. Pair with `pop_locals_to`.
    pub fn push_local(&mut self, name: Name, bi: BinderInfo, ty: Expr) -> Expr {
        let fvar = FVarId::fresh();
        Arc::make_mut(&mut self.lctx).push(LocalDecl { fvar, name, bi, ty, value: None });
        Expr::fvar(fvar)
    }

    /// Add `name : ty` to the local context at position `pos`, before the
    /// locals now at `pos..` (`ty` must not mention them), so that they
    /// shadow it in name resolution.
    pub fn insert_local(&mut self, pos: usize, name: Name, bi: BinderInfo, ty: Expr) -> Expr {
        let fvar = FVarId::fresh();
        Arc::make_mut(&mut self.lctx).insert(pos, LocalDecl { fvar, name, bi, ty, value: None });
        Expr::fvar(fvar)
    }

    /// Remove the local `x` from the local context.
    pub fn remove_local(&mut self, x: FVarId) {
        if self.lctx.contains(x) {
            Arc::make_mut(&mut self.lctx).remove(x);
        }
    }

    /// Add `name : ty := val` to the local context.
    pub fn push_let(&mut self, name: Name, ty: Expr, val: Expr) -> Expr {
        let fvar = FVarId::fresh();
        Arc::make_mut(&mut self.lctx).push(LocalDecl { fvar, name, bi: BinderInfo::Default, ty, value: Some(val) });
        Expr::fvar(fvar)
    }

    pub fn num_locals(&self) -> usize {
        self.lctx.len()
    }

    pub fn pop_locals_to(&mut self, len: usize) {
        if self.lctx.len() > len {
            Arc::make_mut(&mut self.lctx).truncate(len);
        }
    }

    /// Run `f` with a fresh local `name : ty` in scope.
    pub fn with_local_decl<R>(&mut self, name: Name, bi: BinderInfo, ty: Expr, f: impl FnOnce(&mut Self, Expr) -> R) -> R {
        let len = self.lctx.len();
        let x = self.push_local(name, bi, ty);
        let r = f(self, x);
        self.pop_locals_to(len);
        r
    }

    /// Run `f` with a fresh let-bound local `name : ty := val` in scope.
    pub fn with_let_decl<R>(&mut self, name: Name, ty: Expr, val: Expr, f: impl FnOnce(&mut Self, Expr) -> R) -> R {
        let len = self.lctx.len();
        let x = self.push_let(name, ty, val);
        let r = f(self, x);
        self.pop_locals_to(len);
        r
    }

    /// Run `f` in the local context `lctx` (e.g. a metavariable's).
    pub fn with_lctx<R>(&mut self, lctx: Arc<LocalContext>, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = std::mem::replace(&mut self.lctx, lctx);
        let r = f(self);
        self.lctx = saved;
        r
    }

    /// Open the leading `Π`s (and `let`s) of `ty` (without reducing it) as
    /// locals, and run `f` on them and the body.
    pub fn forall_telescope<R>(&mut self, ty: &Expr, f: impl FnOnce(&mut Self, &[Expr], &Expr) -> R) -> R {
        self.telescope(ty, true, f)
    }

    /// Open the leading `fun`s (and `let`s) of `e` as locals.
    pub fn lambda_telescope<R>(&mut self, e: &Expr, f: impl FnOnce(&mut Self, &[Expr], &Expr) -> R) -> R {
        self.telescope(e, false, f)
    }

    fn telescope<R>(&mut self, e: &Expr, pi: bool, f: impl FnOnce(&mut Self, &[Expr], &Expr) -> R) -> R {
        let len = self.lctx.len();
        let mut xs: Vec<Expr> = Vec::new();
        let mut cur = e.clone();
        loop {
            match cur.kind() {
                ExprKind::Pi(n, bi, d, b) if pi => {
                    let x = self.push_local(n.clone(), *bi, d.instantiate_rev(&xs));
                    xs.push(x);
                    cur = b.clone();
                }
                ExprKind::Lam(n, bi, d, b) if !pi => {
                    let x = self.push_local(n.clone(), *bi, d.instantiate_rev(&xs));
                    xs.push(x);
                    cur = b.clone();
                }
                ExprKind::Let(n, t, v, b) => {
                    let x = self.push_let(n.clone(), t.instantiate_rev(&xs), v.instantiate_rev(&xs));
                    xs.push(x);
                    cur = b.clone();
                }
                _ => break,
            }
        }
        let body = cur.instantiate_rev(&xs);
        let r = f(self, &xs, &body);
        self.pop_locals_to(len);
        r
    }

    /// Run `f` with another transparency mode.
    pub fn with_transparency<R>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.config.transparency;
        self.config.transparency = t;
        let r = f(self);
        self.config.transparency = saved;
        r
    }

    /// Run `f` at a new metavariable depth: metavariables created before
    /// are not assignable inside (used for type-class resolution).
    pub fn with_new_mctx_depth<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let d = self.mctx.depth();
        self.mctx.set_depth(d + 1);
        let r = f(self);
        self.mctx.set_depth(d);
        r
    }

    // ------------------------------------------------------------------
    // Metavariables

    /// A fresh `?m : ty` in the current local context.
    pub fn mk_fresh_expr_mvar(&mut self, ty: Expr, kind: MVarKind) -> Expr {
        let lctx = self.lctx.clone();
        Expr::mvar(self.mctx.mk_expr_mvar(lctx, ty, kind, None))
    }

    pub fn mk_fresh_expr_mvar_named(&mut self, ty: Expr, kind: MVarKind, user_name: Name) -> Expr {
        let lctx = self.lctx.clone();
        Expr::mvar(self.mctx.mk_expr_mvar(lctx, ty, kind, Some(user_name)))
    }

    pub fn mk_fresh_level_mvar(&mut self) -> Level {
        Level::mvar(self.mctx.mk_level_mvar())
    }

    /// `?α : Sort ?u`, both fresh.
    pub fn mk_fresh_type_mvar(&mut self) -> Expr {
        let u = self.mk_fresh_level_mvar();
        self.mk_fresh_expr_mvar(Expr::sort(u), MVarKind::Natural)
    }

    pub fn instantiate_mvars(&mut self, e: &Expr) -> Expr {
        self.mctx.instantiate_mvars(e)
    }

    pub fn instantiate_level_mvars(&mut self, l: &Level) -> Level {
        self.mctx.instantiate_level_mvars(l)
    }

    pub fn mvar_type(&self, m: MVarId) -> MetaResult<Expr> {
        self.mctx.decl(m).map(|d| d.ty.clone()).ok_or(MetaError::UnknownMVar(m))
    }

    // ------------------------------------------------------------------
    // Abstraction

    /// `fun xs => e` for locals `xs` of the current context (let-bound ones
    /// become `let`s). See the module docs for how metavariables that
    /// depend on `xs` are handled.
    pub fn mk_lambda_fvars(&mut self, xs: &[Expr], e: &Expr) -> MetaResult<Expr> {
        let ids = fvar_ids(xs)?;
        let lctx = self.lctx.clone();
        self.mk_binding(&lctx, &ids, e, false)
    }

    /// `Π xs, e` for locals `xs` of the current context.
    pub fn mk_pi_fvars(&mut self, xs: &[Expr], e: &Expr) -> MetaResult<Expr> {
        let ids = fvar_ids(xs)?;
        let lctx = self.lctx.clone();
        self.mk_binding(&lctx, &ids, e, true)
    }

    /// Abstract `xs` (declared in `lctx`) out of `e`.
    pub(crate) fn mk_binding(&mut self, lctx: &LocalContext, xs: &[FVarId], e: &Expr, pi: bool) -> MetaResult<Expr> {
        let e = self.instantiate_mvars(e);
        let e = self.elim_mvar_deps(xs, &e)?;
        let mut r = e.abstract_fvars(xs);
        for i in (0..xs.len()).rev() {
            let d = lctx.get(xs[i]).ok_or(MetaError::UnknownFVar(xs[i]))?.clone();
            let ty = self.instantiate_mvars(&d.ty);
            let ty = self.elim_mvar_deps(&xs[..i], &ty)?.abstract_fvars(&xs[..i]);
            r = match &d.value {
                Some(v) => {
                    let v = self.instantiate_mvars(v);
                    let v = self.elim_mvar_deps(&xs[..i], &v)?.abstract_fvars(&xs[..i]);
                    Expr::let_(d.name.clone(), ty, v, r)
                }
                None if pi => Expr::pi(d.name.clone(), d.bi, ty, r),
                None => Expr::lam(d.name.clone(), d.bi, ty, r),
            };
        }
        Ok(r)
    }

    /// Replace every unassigned metavariable of `e` whose context contains
    /// one of `xs` by an application of a fresh metavariable that does not
    /// depend on them (see the module docs). `e` must be instantiated.
    pub(crate) fn elim_mvar_deps(&mut self, xs: &[FVarId], e: &Expr) -> MetaResult<Expr> {
        if xs.is_empty() || !e.has_mvar() {
            return Ok(e.clone());
        }
        let mut cache = FxHashMap::default();
        self.elim_rec(xs, e, &mut cache)
    }

    fn elim_rec(&mut self, xs: &[FVarId], e: &Expr, cache: &mut FxHashMap<Expr, Expr>) -> MetaResult<Expr> {
        if !e.has_mvar() {
            return Ok(e.clone());
        }
        if let Some(r) = cache.get(e) {
            return Ok(r.clone());
        }
        let r = match e.kind() {
            ExprKind::MVar(m) => {
                if let Some(v) = self.mctx.assignment(*m).cloned() {
                    let v = self.instantiate_mvars(&v);
                    self.elim_rec(xs, &v, cache)?
                } else {
                    let decl = self.mctx.decl(*m).ok_or(MetaError::UnknownMVar(*m))?;
                    if xs.iter().any(|x| decl.lctx.contains(*x)) { self.revert_mvar(*m, xs)? } else { e.clone() }
                }
            }
            ExprKind::App(f, a) => {
                let f2 = self.elim_rec(xs, f, cache)?;
                let a2 = self.elim_rec(xs, a, cache)?;
                Expr::app(f2, a2)
            }
            ExprKind::Lam(n, bi, t, b) => {
                let (t, b) = (self.elim_rec(xs, t, cache)?, self.elim_rec(xs, b, cache)?);
                Expr::lam(n.clone(), *bi, t, b)
            }
            ExprKind::Pi(n, bi, t, b) => {
                let (t, b) = (self.elim_rec(xs, t, cache)?, self.elim_rec(xs, b, cache)?);
                Expr::pi(n.clone(), *bi, t, b)
            }
            ExprKind::Let(n, t, v, b) => {
                let t = self.elim_rec(xs, t, cache)?;
                let v = self.elim_rec(xs, v, cache)?;
                let b = self.elim_rec(xs, b, cache)?;
                Expr::let_(n.clone(), t, v, b)
            }
            ExprKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, self.elim_rec(xs, x, cache)?),
            _ => e.clone(),
        };
        cache.insert(e.clone(), r.clone());
        Ok(r)
    }

    /// `?m` (unassigned, with some of `xs` in its context) ↦ `?n ys`.
    fn revert_mvar(&mut self, m: MVarId, xs: &[FVarId]) -> MetaResult<Expr> {
        let decl = self.mctx.decl(m).ok_or(MetaError::UnknownMVar(m))?.clone();
        if decl.depth != self.mctx.depth() {
            return Err(MetaError::RevertFailed(m));
        }
        let lctx = decl.lctx.clone();
        let mut to_revert: Vec<FVarId> = Vec::new();
        for d in lctx.decls() {
            if xs.contains(&d.fvar) {
                to_revert.push(d.fvar);
            } else if !to_revert.is_empty() {
                let ty = self.instantiate_mvars(&d.ty);
                let dep = has_any_fvar(&ty, &to_revert)
                    || d.value.as_ref().is_some_and(|v| {
                        let v = self.mctx.instantiate_mvars(v);
                        has_any_fvar(&v, &to_revert)
                    });
                if dep {
                    to_revert.push(d.fvar);
                }
            }
        }
        let new_lctx = Arc::new(lctx.without(&to_revert));
        let ty = self.instantiate_mvars(&decl.ty);
        let new_ty = self.mk_binding(&lctx, &to_revert, &ty, true)?;
        let n = self.mctx.mk_expr_mvar(new_lctx, new_ty, decl.kind, None);
        let args: Vec<Expr> =
            to_revert.iter().filter(|x| lctx.get(**x).is_some_and(|d| !d.is_let())).map(|x| Expr::fvar(*x)).collect();
        let r = Expr::apps(Expr::mvar(n), args);
        if decl.kind == MVarKind::SyntheticOpaque {
            self.mctx.assign_delayed(n, to_revert, m);
        } else {
            self.mctx.assign(m, r.clone());
        }
        Ok(r)
    }
}

fn fvar_ids(xs: &[Expr]) -> MetaResult<Vec<FVarId>> {
    xs.iter().map(|x| x.as_fvar().ok_or_else(|| MetaError::NotALocal(x.clone()))).collect()
}
