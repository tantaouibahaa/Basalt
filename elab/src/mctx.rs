//! The metavariable context: declarations and assignments of expression and
//! universe metavariables, Lean-style delayed assignments, and the queues of
//! postponed unification constraints.
//!
//! **Checkpoints.** Every mutation is recorded in an undo trail, so
//! `save()` is O(1) (it remembers the trail length) and `restore()` costs
//! O(changes since the checkpoint). `is_def_eq` uses this to roll back the
//! assignments of a failed attempt. Ids are never reused, so a term that
//! mentions a metavariable created after a checkpoint that was later
//! restored refers to an unknown metavariable rather than to a different one.

use crate::lctx::LocalContext;
use crate::util::{beta, has_expr_mvar, level_occurs};
use kernel::expr::MVarId;
use kernel::level::{LMVarId, LevelKind};
use kernel::{Expr, ExprKind, FVarId, Level, Name};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_MVAR: AtomicU64 = AtomicU64::new(1);

/// Lean's metavariable kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MVarKind {
    /// Assignable by unification (implicit arguments, types to infer).
    Natural,
    /// Assignable by unification, but expected to be solved by a dedicated
    /// procedure (instances, tactics blocks); unification prefers assigning
    /// natural metavariables.
    Synthetic,
    /// Never assigned by unification (goals, `?x` holes). Only explicit
    /// `MetaCtx::assign` (tactics) assigns them.
    SyntheticOpaque,
}

#[derive(Clone, Debug)]
pub struct MVarDecl {
    pub user_name: Option<Name>,
    /// The locals in scope where the metavariable was created: its
    /// assignment may only mention these.
    pub lctx: Arc<LocalContext>,
    pub ty: Expr,
    pub kind: MVarKind,
    /// The metavariable-context depth at creation. Only metavariables of
    /// the current depth are assignable (see `Meta::with_new_mctx_depth`).
    pub depth: u32,
}

#[derive(Clone, Debug)]
pub struct LMVarDecl {
    pub depth: u32,
}

/// `?n a₁ … aₖ := ?pending[fvars := a]`, usable once `?pending` is fully
/// assigned. Created when abstracting locals out of a term that contains a
/// synthetic-opaque metavariable whose context contains them (see
/// `Meta::mk_lambda_fvars`). `fvars` are the reverted locals of
/// `?pending`'s context in order, let-bound ones included; the arguments
/// correspond to the non-let ones.
#[derive(Clone, Debug)]
pub struct DelayedAssignment {
    pub fvars: Vec<FVarId>,
    pub pending: MVarId,
}

/// A postponed `lhs =?= rhs`, with the local context it must be solved in.
#[derive(Clone, Debug)]
pub struct PostponedEq {
    pub lhs: Expr,
    pub rhs: Expr,
    pub lctx: Arc<LocalContext>,
}

/// A postponed universe constraint `lhs =?= rhs`.
#[derive(Clone, Debug)]
pub struct PostponedLevelEq {
    pub lhs: Level,
    pub rhs: Level,
}

#[derive(Clone, Debug)]
enum Undo {
    AddDecl(MVarId),
    AddLDecl(LMVarId),
    Assign(MVarId, Option<Expr>),
    LAssign(LMVarId, Option<Level>),
    Delayed(MVarId),
    Kind(MVarId, MVarKind),
    PushPostponed,
    PushPostponedLevel,
    SetPostponed(Vec<PostponedEq>),
    SetPostponedLevels(Vec<PostponedLevelEq>),
}

/// An O(1) snapshot handle; see `MetaCtx::save`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    trail: usize,
}

#[derive(Clone, Debug, Default)]
pub struct MetaCtx {
    depth: u32,
    decls: FxHashMap<MVarId, MVarDecl>,
    ldecls: FxHashMap<LMVarId, LMVarDecl>,
    eassign: FxHashMap<MVarId, Expr>,
    lassign: FxHashMap<LMVarId, Level>,
    delayed: FxHashMap<MVarId, DelayedAssignment>,
    postponed: Vec<PostponedEq>,
    postponed_levels: Vec<PostponedLevelEq>,
    trail: Vec<Undo>,
}

impl MetaCtx {
    pub fn new() -> MetaCtx {
        MetaCtx::default()
    }

    // ------------------------------------------------------------------
    // Checkpoints

    pub fn save(&self) -> Checkpoint {
        Checkpoint { trail: self.trail.len() }
    }

    /// Undo every change made since `cp` (assignments, new metavariables,
    /// delayed assignments, postponed constraints).
    pub fn restore(&mut self, cp: Checkpoint) {
        while self.trail.len() > cp.trail {
            match self.trail.pop().expect("nonempty trail") {
                Undo::AddDecl(m) => {
                    self.decls.remove(&m);
                }
                Undo::AddLDecl(u) => {
                    self.ldecls.remove(&u);
                }
                Undo::Assign(m, old) => match old {
                    Some(v) => {
                        self.eassign.insert(m, v);
                    }
                    None => {
                        self.eassign.remove(&m);
                    }
                },
                Undo::LAssign(u, old) => match old {
                    Some(v) => {
                        self.lassign.insert(u, v);
                    }
                    None => {
                        self.lassign.remove(&u);
                    }
                },
                Undo::Delayed(m) => {
                    self.delayed.remove(&m);
                }
                Undo::Kind(m, k) => {
                    if let Some(d) = self.decls.get_mut(&m) {
                        d.kind = k;
                    }
                }
                Undo::PushPostponed => {
                    self.postponed.pop();
                }
                Undo::PushPostponedLevel => {
                    self.postponed_levels.pop();
                }
                Undo::SetPostponed(v) => self.postponed = v,
                Undo::SetPostponedLevels(v) => self.postponed_levels = v,
            }
        }
    }

    /// Has anything changed since `cp`?
    pub fn changed_since(&self, cp: Checkpoint) -> bool {
        self.trail.len() != cp.trail
    }

    /// Number of assigned expression and level metavariables (used to
    /// detect progress when re-processing postponed constraints).
    pub fn num_assigned(&self) -> usize {
        self.eassign.len() + self.lassign.len()
    }

    // ------------------------------------------------------------------
    // Depth

    pub fn depth(&self) -> u32 {
        self.depth
    }
    /// Set the current depth. Prefer `Meta::with_new_mctx_depth`.
    pub fn set_depth(&mut self, d: u32) {
        self.depth = d;
    }

    // ------------------------------------------------------------------
    // Declarations

    /// The id the next metavariable will get: every metavariable created
    /// later has an id at least this large.
    pub fn peek_next_id() -> u64 {
        NEXT_MVAR.load(Ordering::Relaxed)
    }

    pub fn mk_expr_mvar(&mut self, lctx: Arc<LocalContext>, ty: Expr, kind: MVarKind, user_name: Option<Name>) -> MVarId {
        let m = MVarId(NEXT_MVAR.fetch_add(1, Ordering::Relaxed));
        self.decls.insert(m, MVarDecl { user_name, lctx, ty, kind, depth: self.depth });
        self.trail.push(Undo::AddDecl(m));
        m
    }

    pub fn mk_level_mvar(&mut self) -> LMVarId {
        let u = LMVarId(NEXT_MVAR.fetch_add(1, Ordering::Relaxed));
        self.ldecls.insert(u, LMVarDecl { depth: self.depth });
        self.trail.push(Undo::AddLDecl(u));
        u
    }

    pub fn decl(&self, m: MVarId) -> Option<&MVarDecl> {
        self.decls.get(&m)
    }
    pub fn level_decl(&self, u: LMVarId) -> Option<&LMVarDecl> {
        self.ldecls.get(&u)
    }
    pub fn mvar_ids(&self) -> Vec<MVarId> {
        let mut v: Vec<MVarId> = self.decls.keys().copied().collect();
        v.sort();
        v
    }

    pub fn set_kind(&mut self, m: MVarId, kind: MVarKind) {
        if let Some(d) = self.decls.get_mut(&m) {
            let old = d.kind;
            d.kind = kind;
            self.trail.push(Undo::Kind(m, old));
        }
    }

    // ------------------------------------------------------------------
    // Assignments

    pub fn is_assigned(&self, m: MVarId) -> bool {
        self.eassign.contains_key(&m)
    }
    pub fn assignment(&self, m: MVarId) -> Option<&Expr> {
        self.eassign.get(&m)
    }
    pub fn is_delayed_assigned(&self, m: MVarId) -> bool {
        self.delayed.contains_key(&m)
    }
    pub fn delayed_assignment(&self, m: MVarId) -> Option<&DelayedAssignment> {
        self.delayed.get(&m)
    }
    pub fn is_level_assigned(&self, u: LMVarId) -> bool {
        self.lassign.contains_key(&u)
    }
    pub fn level_assignment(&self, u: LMVarId) -> Option<&Level> {
        self.lassign.get(&u)
    }

    /// Can unification assign `m`? (Declared at the current depth, not
    /// synthetic-opaque, not yet (delayed-)assigned.)
    pub fn is_assignable(&self, m: MVarId) -> bool {
        match self.decls.get(&m) {
            Some(d) => {
                d.depth == self.depth
                    && d.kind != MVarKind::SyntheticOpaque
                    && !self.eassign.contains_key(&m)
                    && !self.delayed.contains_key(&m)
            }
            None => false,
        }
    }

    pub fn is_level_assignable(&self, u: LMVarId) -> bool {
        matches!(self.ldecls.get(&u), Some(d) if d.depth == self.depth) && !self.lassign.contains_key(&u)
    }

    /// Assign `m := v` with no checks at all (no occurs, scope or type
    /// check). This is the primitive used by unification after its checks,
    /// and by tactics to close goals.
    pub fn assign(&mut self, m: MVarId, v: Expr) {
        let old = self.eassign.insert(m, v);
        self.trail.push(Undo::Assign(m, old));
    }

    pub fn assign_level(&mut self, u: LMVarId, v: Level) {
        let old = self.lassign.insert(u, v);
        self.trail.push(Undo::LAssign(u, old));
    }

    pub fn assign_delayed(&mut self, m: MVarId, fvars: Vec<FVarId>, pending: MVarId) {
        self.delayed.insert(m, DelayedAssignment { fvars, pending });
        self.trail.push(Undo::Delayed(m));
    }

    // ------------------------------------------------------------------
    // Postponed constraints

    pub fn postponed(&self) -> &[PostponedEq] {
        &self.postponed
    }
    pub fn postponed_levels(&self) -> &[PostponedLevelEq] {
        &self.postponed_levels
    }
    pub fn push_postponed(&mut self, c: PostponedEq) {
        self.postponed.push(c);
        self.trail.push(Undo::PushPostponed);
    }
    pub fn push_postponed_level(&mut self, c: PostponedLevelEq) {
        self.postponed_levels.push(c);
        self.trail.push(Undo::PushPostponedLevel);
    }
    /// Remove and return all postponed expression constraints.
    pub fn take_postponed(&mut self) -> Vec<PostponedEq> {
        let v = std::mem::take(&mut self.postponed);
        self.trail.push(Undo::SetPostponed(v.clone()));
        v
    }
    /// Remove and return all postponed level constraints.
    pub fn take_postponed_levels(&mut self) -> Vec<PostponedLevelEq> {
        let v = std::mem::take(&mut self.postponed_levels);
        self.trail.push(Undo::SetPostponedLevels(v.clone()));
        v
    }

    // ------------------------------------------------------------------
    // Instantiation

    /// Replace assigned level metavariables, with path compression.
    pub fn instantiate_level_mvars(&mut self, l: &Level) -> Level {
        if !l.has_mvar() {
            return l.clone();
        }
        match l.kind() {
            LevelKind::Zero | LevelKind::Param(_) => l.clone(),
            LevelKind::MVar(u) => match self.lassign.get(u).cloned() {
                Some(v) => {
                    if !v.has_mvar() {
                        return v;
                    }
                    let v2 = self.instantiate_level_mvars(&v);
                    if v2 != v {
                        self.assign_level(*u, v2.clone());
                    }
                    v2
                }
                None => l.clone(),
            },
            LevelKind::Succ(a) => self.instantiate_level_mvars(a).succ(),
            LevelKind::Max(a, b) => {
                let (a, b) = (self.instantiate_level_mvars(a), self.instantiate_level_mvars(b));
                Level::max(&a, &b)
            }
            LevelKind::IMax(a, b) => {
                let (a, b) = (self.instantiate_level_mvars(a), self.instantiate_level_mvars(b));
                Level::imax(&a, &b)
            }
        }
    }

    /// Replace every assigned (expression or level) metavariable by its
    /// value, recursively, beta-reducing `?m a…` when `?m` is assigned a
    /// lambda, and expanding delayed assignments whose pending
    /// metavariable is fully assigned. Assignments are path-compressed.
    /// The cache is per call (keyed on subterms), so shared subterms are
    /// processed once.
    pub fn instantiate_mvars(&mut self, e: &Expr) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        let mut cache = FxHashMap::default();
        self.inst(e, &mut cache)
    }

    fn inst(&mut self, e: &Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        if let Some(r) = cache.get(e) {
            return r.clone();
        }
        let r = match e.kind() {
            ExprKind::BVar(_) | ExprKind::FVar(_) | ExprKind::Lit(_) => e.clone(),
            ExprKind::Sort(l) => Expr::sort(self.instantiate_level_mvars(l)),
            ExprKind::Const(n, ls) => {
                let ls2: Vec<Level> = ls.iter().map(|l| self.instantiate_level_mvars(l)).collect();
                Expr::cnst(n.clone(), ls2)
            }
            ExprKind::MVar(m) => match self.eassign.get(m).cloned() {
                Some(v) => {
                    let v2 = self.inst(&v, cache);
                    if !v2.ptr_eq(&v) {
                        self.assign(*m, v2.clone());
                    }
                    v2
                }
                None if self.delayed.contains_key(m) => self.expand_delayed(*m, &[], cache).unwrap_or_else(|| e.clone()),
                None => e.clone(),
            },
            ExprKind::App(..) => {
                let (f, args) = e.get_app_fn_args();
                let f = f.clone();
                let args: Vec<Expr> = args.iter().map(|a| self.inst(a, cache)).collect();
                match f.as_mvar() {
                    Some(m) if self.eassign.contains_key(&m) => {
                        let fv = self.inst(&f, cache);
                        beta(&fv, &args)
                    }
                    Some(m) if self.delayed.contains_key(&m) => match self.expand_delayed(m, &args, cache) {
                        Some(r) => r,
                        None => Expr::apps(f, args),
                    },
                    _ => {
                        let f2 = self.inst(&f, cache);
                        Expr::apps(f2, args)
                    }
                }
            }
            ExprKind::Lam(n, bi, t, b) => {
                let (t, b) = (self.inst(t, cache), self.inst(b, cache));
                Expr::lam(n.clone(), *bi, t, b)
            }
            ExprKind::Pi(n, bi, t, b) => {
                let (t, b) = (self.inst(t, cache), self.inst(b, cache));
                Expr::pi(n.clone(), *bi, t, b)
            }
            ExprKind::Let(n, t, v, b) => {
                let (t, v, b) = (self.inst(t, cache), self.inst(v, cache), self.inst(b, cache));
                Expr::let_(n.clone(), t, v, b)
            }
            ExprKind::Proj(s, i, x) => {
                let x = self.inst(x, cache);
                Expr::proj(s.clone(), *i, x)
            }
        };
        cache.insert(e.clone(), r.clone());
        r
    }

    /// `?n args` with `?n` delayed-assigned to `?pending[fvars]`: if the
    /// pending metavariable's value is complete (no expression
    /// metavariables), substitute the arguments for the reverted locals.
    fn expand_delayed(&mut self, n: MVarId, args: &[Expr], cache: &mut FxHashMap<Expr, Expr>) -> Option<Expr> {
        let da = self.delayed.get(&n)?.clone();
        let plctx = self.decls.get(&da.pending)?.lctx.clone();
        let nonlet: Vec<FVarId> =
            da.fvars.iter().copied().filter(|x| plctx.get(*x).is_none_or(|d| !d.is_let())).collect();
        // (A pending metavariable that is itself delayed-assigned, from
        // abstracting twice, e.g. a tactic block in a `match` alternative
        // under a generalized discriminant, expands to a function of its
        // own reverted locals: the bare `?n` case below.)
        let pv = self.inst(&Expr::mvar(da.pending), cache);
        if has_expr_mvar(&pv) {
            return None;
        }
        // Zeta-expand reverted let-bound locals (innermost first, so that
        // values mentioning earlier lets get expanded too).
        let mut v = pv;
        for x in da.fvars.iter().rev() {
            if let Some(val) = plctx.get(*x).and_then(|d| d.value.clone()) {
                v = v.abstract_fvars(&[*x]).instantiate1(&val);
            }
        }
        let k = nonlet.len();
        let m = args.len().min(k);
        let mut body = v.abstract_fvars(&nonlet);
        // Locals without an argument become binders.
        for i in (m..k).rev() {
            let d = plctx.get(nonlet[i])?.clone();
            let ty = self.inst(&d.ty, cache);
            if has_expr_mvar(&ty) {
                return None;
            }
            body = Expr::lam(d.name.clone(), d.bi, ty.abstract_fvars(&nonlet[..i]), body);
        }
        let body = body.instantiate_rev(&args[..m]);
        Some(beta(&body, &args[m..]))
    }

    /// Does `m` occur in `e`, following assignments?
    pub fn occurs(&self, m: MVarId, e: &Expr) -> bool {
        let mut visited: FxHashSet<MVarId> = FxHashSet::default();
        self.occurs_rec(m, e, &mut visited)
    }

    fn occurs_rec(&self, m: MVarId, e: &Expr, visited: &mut FxHashSet<MVarId>) -> bool {
        if !e.has_mvar() {
            return false;
        }
        let mut found = false;
        let mut todo: Vec<MVarId> = Vec::new();
        e.for_each(&mut |s, _| {
            if found || !s.has_mvar() {
                return false;
            }
            if let Some(n) = s.as_mvar() {
                if n == m {
                    found = true;
                } else {
                    todo.push(n);
                }
            }
            true
        });
        if found {
            return true;
        }
        for n in todo {
            if !visited.insert(n) {
                continue;
            }
            if let Some(v) = self.eassign.get(&n)
                && self.occurs_rec(m, v, visited)
            {
                return true;
            }
            if let Some(da) = self.delayed.get(&n)
                && (da.pending == m || self.occurs_rec(m, &Expr::mvar(da.pending), visited))
            {
                return true;
            }
        }
        false
    }

    /// Does level metavariable `u` occur in `l` (after instantiation)?
    pub fn level_occurs(&mut self, u: LMVarId, l: &Level) -> bool {
        let l = self.instantiate_level_mvars(l);
        level_occurs(u, &l)
    }

    /// Does `l` contain a level metavariable that is assignable now?
    pub fn has_assignable_level_mvar(&self, l: &Level) -> bool {
        match l.kind() {
            LevelKind::MVar(u) => self.is_level_assignable(*u),
            LevelKind::Succ(a) => self.has_assignable_level_mvar(a),
            LevelKind::Max(a, b) | LevelKind::IMax(a, b) => {
                self.has_assignable_level_mvar(a) || self.has_assignable_level_mvar(b)
            }
            LevelKind::Zero | LevelKind::Param(_) => false,
        }
    }

    /// Unassigned expression metavariables of `e` (after instantiation).
    pub fn unassigned_mvars(&mut self, e: &Expr) -> Vec<MVarId> {
        let e = self.instantiate_mvars(e);
        crate::util::collect_mvars(&e)
    }
}
