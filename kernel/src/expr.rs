//! Kernel terms.
//!
//! Representation: locally nameless. Bound variables are de Bruijn indices
//! (`BVar(0)` is the innermost binder); when the checker goes under a binder
//! it instantiates the bound variable with a fresh free variable (`FVar`)
//! whose type lives in the type checker's local context.
//!
//! Every node caches its structural hash, its loose-bound-variable range,
//! and whether it contains free variables or universe parameters, so that
//! substitution can skip closed subterms and caches can hash in O(1).
//!
//! Equality (`==`) is alpha-equivalence: binder names and binder info are
//! ignored, so they cannot influence type checking.

use crate::level::Level;
use crate::name::Name;
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct FVarId(pub u64);

static NEXT_FVAR: AtomicU64 = AtomicU64::new(1);

impl FVarId {
    /// A globally fresh free-variable id. Ids are never reused, so free
    /// variables created by different checkers (or threads) never collide.
    pub fn fresh() -> FVarId {
        FVarId(NEXT_FVAR.fetch_add(1, Ordering::Relaxed))
    }
}

/// Expression metavariable id. Only the elaborator creates metavariables;
/// the kernel rejects any declaration that contains one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct MVarId(pub u64);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum BinderInfo {
    #[default]
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Literal {
    Nat(Arc<BigUint>),
    Str(Arc<str>),
}

#[derive(Debug)]
pub enum ExprKind {
    BVar(u32),
    FVar(FVarId),
    Sort(Level),
    Const(Name, Arc<[Level]>),
    App(Expr, Expr),
    Lam(Name, BinderInfo, Expr, Expr),
    Pi(Name, BinderInfo, Expr, Expr),
    /// `let x : ty := val; body` (body has `x` as `BVar(0)`).
    Let(Name, Expr, Expr, Expr),
    Lit(Literal),
    /// `Proj(S, i, e)`: the `i`-th field (0-based) of `e : S ...`, where `S`
    /// is a structure (single-constructor, non-indexed inductive).
    Proj(Name, u32, Expr),
    /// Metavariable (elaborator only; never accepted by the kernel).
    MVar(MVarId),
}

#[derive(Debug)]
struct ExprNode {
    kind: ExprKind,
    hash: u64,
    /// All loose bound variables are `< loose_bvar_range`.
    loose_bvar_range: u32,
    has_fvar: bool,
    has_lparam: bool,
    /// Contains an expression or universe metavariable.
    has_mvar: bool,
    /// Nesting depth (1 for a leaf), saturating. Terms shallower than
    /// `SHALLOW` are traversed recursively (fast); deeper ones with explicit
    /// work stacks.
    depth: u32,
}

/// Below this depth, structural operations may recurse natively.
const SHALLOW: u32 = 512;

#[derive(Clone)]
pub struct Expr(Arc<ExprNode>);

fn mix(a: u64, b: u64) -> u64 {
    let mut z = a.rotate_left(23) ^ b.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 31)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z ^ (z >> 29)
}

fn levels_hash(ls: &[Level]) -> u64 {
    ls.iter().fold(41, |h, l| mix(h, l.hash_val()))
}

fn lit_hash(l: &Literal) -> u64 {
    let mut h = rustc_hash::FxHasher::default();
    l.hash(&mut h);
    h.finish()
}

impl Expr {
    fn mk(kind: ExprKind) -> Expr {
        use ExprKind::*;
        let (hash, range, has_fvar, has_lparam) = match &kind {
            BVar(i) => (mix(3, *i as u64), i.saturating_add(1), false, false),
            FVar(id) => (mix(5, id.0), 0, true, false),
            Sort(l) => (mix(7, l.hash_val()), 0, false, l.has_param()),
            Const(n, ls) => (
                mix(mix(11, n.hash_val()), levels_hash(ls)),
                0,
                false,
                ls.iter().any(|l| l.has_param()),
            ),
            App(f, a) => (
                mix(mix(13, f.hash_val()), a.hash_val()),
                f.loose_bvar_range().max(a.loose_bvar_range()),
                f.has_fvar() || a.has_fvar(),
                f.has_lparam() || a.has_lparam(),
            ),
            Lam(_, _, t, b) | Pi(_, _, t, b) => {
                let tag = if matches!(kind, Lam(..)) { 17 } else { 19 };
                (
                    mix(mix(tag, t.hash_val()), b.hash_val()),
                    t.loose_bvar_range().max(b.loose_bvar_range().saturating_sub(1)),
                    t.has_fvar() || b.has_fvar(),
                    t.has_lparam() || b.has_lparam(),
                )
            }
            Let(_, t, v, b) => (
                mix(mix(mix(23, t.hash_val()), v.hash_val()), b.hash_val()),
                t.loose_bvar_range().max(v.loose_bvar_range()).max(b.loose_bvar_range().saturating_sub(1)),
                t.has_fvar() || v.has_fvar() || b.has_fvar(),
                t.has_lparam() || v.has_lparam() || b.has_lparam(),
            ),
            Lit(l) => (mix(29, lit_hash(l)), 0, false, false),
            Proj(s, i, e) => (
                mix(mix(mix(31, s.hash_val()), *i as u64), e.hash_val()),
                e.loose_bvar_range(),
                e.has_fvar(),
                e.has_lparam(),
            ),
            MVar(m) => (mix(37, m.0), 0, false, false),
        };
        let has_mvar = match &kind {
            BVar(_) | FVar(_) | Lit(_) => false,
            MVar(_) => true,
            Sort(l) => l.has_mvar(),
            Const(_, ls) => ls.iter().any(|l| l.has_mvar()),
            App(f, a) => f.has_mvar() || a.has_mvar(),
            Lam(_, _, t, b) | Pi(_, _, t, b) => t.has_mvar() || b.has_mvar(),
            Let(_, t, v, b) => t.has_mvar() || v.has_mvar() || b.has_mvar(),
            Proj(_, _, e) => e.has_mvar(),
        };
        let depth = match &kind {
            App(a, b) | Lam(_, _, a, b) | Pi(_, _, a, b) => a.depth().max(b.depth()),
            Let(_, t, v, b) => t.depth().max(v.depth()).max(b.depth()),
            Proj(_, _, e) => e.depth(),
            _ => 0,
        }
        .saturating_add(1);
        Expr(Arc::new(ExprNode { kind, hash, loose_bvar_range: range, has_fvar, has_lparam, has_mvar, depth }))
    }

    // ----- constructors -----
    pub fn bvar(i: u32) -> Expr {
        Expr::mk(ExprKind::BVar(i))
    }
    pub fn fvar(id: FVarId) -> Expr {
        Expr::mk(ExprKind::FVar(id))
    }
    pub fn sort(l: Level) -> Expr {
        Expr::mk(ExprKind::Sort(l))
    }
    pub fn prop() -> Expr {
        Expr::sort(Level::zero())
    }
    pub fn cnst(n: Name, ls: impl Into<Arc<[Level]>>) -> Expr {
        Expr::mk(ExprKind::Const(n, ls.into()))
    }
    pub fn app(f: Expr, a: Expr) -> Expr {
        Expr::mk(ExprKind::App(f, a))
    }
    pub fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
        args.into_iter().fold(f, Expr::app)
    }
    pub fn lam(n: Name, bi: BinderInfo, ty: Expr, body: Expr) -> Expr {
        Expr::mk(ExprKind::Lam(n, bi, ty, body))
    }
    pub fn pi(n: Name, bi: BinderInfo, ty: Expr, body: Expr) -> Expr {
        Expr::mk(ExprKind::Pi(n, bi, ty, body))
    }
    /// Non-dependent arrow `a → b` (`b` must not refer to the bound variable;
    /// it is lifted accordingly).
    pub fn arrow(a: Expr, b: Expr) -> Expr {
        Expr::pi(Name::anon(), BinderInfo::Default, a, b.lift_loose_bvars(0, 1))
    }
    pub fn let_(n: Name, ty: Expr, val: Expr, body: Expr) -> Expr {
        Expr::mk(ExprKind::Let(n, ty, val, body))
    }
    pub fn lit(l: Literal) -> Expr {
        Expr::mk(ExprKind::Lit(l))
    }
    pub fn nat_lit(n: BigUint) -> Expr {
        Expr::lit(Literal::Nat(Arc::new(n)))
    }
    pub fn str_lit(s: &str) -> Expr {
        Expr::lit(Literal::Str(s.into()))
    }
    pub fn proj(s: Name, i: u32, e: Expr) -> Expr {
        Expr::mk(ExprKind::Proj(s, i, e))
    }
    pub fn mvar(m: MVarId) -> Expr {
        Expr::mk(ExprKind::MVar(m))
    }
    pub fn has_mvar(&self) -> bool {
        self.0.has_mvar
    }
    pub fn as_mvar(&self) -> Option<MVarId> {
        match self.kind() {
            ExprKind::MVar(m) => Some(*m),
            _ => None,
        }
    }

    // ----- accessors -----
    pub fn kind(&self) -> &ExprKind {
        &self.0.kind
    }
    pub fn hash_val(&self) -> u64 {
        self.0.hash
    }
    /// Nesting depth (a leaf has depth 1), saturating at `u32::MAX`.
    pub fn depth(&self) -> u32 {
        self.0.depth
    }
    pub fn loose_bvar_range(&self) -> u32 {
        self.0.loose_bvar_range
    }
    pub fn has_loose_bvars(&self) -> bool {
        self.0.loose_bvar_range > 0
    }
    pub fn has_fvar(&self) -> bool {
        self.0.has_fvar
    }
    pub fn has_lparam(&self) -> bool {
        self.0.has_lparam
    }
    pub fn ptr_eq(&self, other: &Expr) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
    /// Address of the shared node; usable as a cache key while `self` is alive.
    pub fn ptr_id(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    /// Is this node referenced more than once (so a traversal may meet it
    /// again)?
    #[inline]
    pub fn is_shared(&self) -> bool {
        Arc::strong_count(&self.0) > 1
    }

    pub fn is_sort(&self) -> bool {
        matches!(self.kind(), ExprKind::Sort(_))
    }
    pub fn is_pi(&self) -> bool {
        matches!(self.kind(), ExprKind::Pi(..))
    }
    pub fn is_lambda(&self) -> bool {
        matches!(self.kind(), ExprKind::Lam(..))
    }
    pub fn is_app(&self) -> bool {
        matches!(self.kind(), ExprKind::App(..))
    }
    pub fn as_const(&self) -> Option<(&Name, &[Level])> {
        match self.kind() {
            ExprKind::Const(n, ls) => Some((n, ls)),
            _ => None,
        }
    }
    pub fn is_const_named(&self, n: &Name) -> bool {
        matches!(self.kind(), ExprKind::Const(m, _) if m == n)
    }
    pub fn as_fvar(&self) -> Option<FVarId> {
        match self.kind() {
            ExprKind::FVar(id) => Some(*id),
            _ => None,
        }
    }
    pub fn as_sort(&self) -> Option<&Level> {
        match self.kind() {
            ExprKind::Sort(l) => Some(l),
            _ => None,
        }
    }
    /// `(name, info, domain, body)` of a `Pi` or `Lam`.
    pub fn binding(&self) -> Option<(&Name, BinderInfo, &Expr, &Expr)> {
        match self.kind() {
            ExprKind::Pi(n, bi, t, b) | ExprKind::Lam(n, bi, t, b) => Some((n, *bi, t, b)),
            _ => None,
        }
    }

    /// Head of an application spine.
    pub fn get_app_fn(&self) -> &Expr {
        let mut e = self;
        while let ExprKind::App(f, _) = e.kind() {
            e = f;
        }
        e
    }
    pub fn get_app_num_args(&self) -> usize {
        let mut e = self;
        let mut n = 0;
        while let ExprKind::App(f, _) = e.kind() {
            e = f;
            n += 1;
        }
        n
    }
    /// Head and arguments (in application order).
    pub fn get_app_fn_args(&self) -> (&Expr, Vec<Expr>) {
        let mut e = self;
        let mut args = Vec::new();
        while let ExprKind::App(f, a) = e.kind() {
            args.push(a.clone());
            e = f;
        }
        args.reverse();
        (e, args)
    }
    pub fn get_app_args(&self) -> Vec<Expr> {
        self.get_app_fn_args().1
    }

    // ----- substitution -----

    /// Generic bottom-up rewrite with sharing-preserving cache. `f(e, depth)`
    /// may return a replacement; otherwise children are visited. `depth` is
    /// the number of binders crossed so far.
    ///
    /// Iterative (an explicit work stack), so arbitrarily deep terms cannot
    /// exhaust the native stack. `f` is called in the same order as a
    /// recursive pre-order traversal would (each node before its children,
    /// children left to right).
    pub fn replace(&self, f: &mut impl FnMut(&Expr, u32) -> Option<Expr>) -> Expr {
        let mut cache: FxHashMap<(usize, u32), Expr> = FxHashMap::default();
        if self.depth() < SHALLOW { replace_rec(self, 0, f, &mut cache) } else { replace_iter(self, f, &mut cache) }
    }

    /// Replace loose `BVar(i)` (for `i < xs.len()`) by `xs[xs.len() - 1 - i]`
    /// and lower the remaining loose bound variables by `xs.len()`.
    ///
    /// This is the inverse of `abstract_fvars`: for a telescope opened
    /// outermost-first into `xs`, `body.instantiate_rev(xs)` fills in all of them.
    /// Substituted values that themselves contain loose bound variables are
    /// lifted under binders as needed.
    pub fn instantiate_rev(&self, xs: &[Expr]) -> Expr {
        let n = xs.len() as u32;
        if n == 0 || !self.has_loose_bvars() {
            return self.clone();
        }
        self.replace(&mut |e, d| {
            if e.loose_bvar_range() <= d {
                return Some(e.clone());
            }
            if let ExprKind::BVar(i) = e.kind() {
                let i = *i;
                // i >= d holds since loose range > d and BVar range = i+1.
                return Some(if i - d < n {
                    xs[(n - 1 - (i - d)) as usize].lift_loose_bvars(0, d)
                } else {
                    Expr::bvar(i - n)
                });
            }
            None
        })
    }

    /// Replace `BVar(i)` by `xs[i]` (innermost-first order).
    pub fn instantiate(&self, xs: &[Expr]) -> Expr {
        let rev: Vec<Expr> = xs.iter().rev().cloned().collect();
        self.instantiate_rev(&rev)
    }

    /// Substitute the body of a binder with `v`.
    pub fn instantiate1(&self, v: &Expr) -> Expr {
        self.instantiate_rev(std::slice::from_ref(v))
    }

    /// Abstract free variables: `xs[j]` becomes `BVar(depth + n - 1 - j)`.
    pub fn abstract_fvars(&self, xs: &[FVarId]) -> Expr {
        if xs.is_empty() || !self.has_fvar() {
            return self.clone();
        }
        let n = xs.len() as u32;
        self.replace(&mut |e, d| {
            if !e.has_fvar() {
                return Some(e.clone());
            }
            if let ExprKind::FVar(id) = e.kind() {
                return Some(match xs.iter().rposition(|x| x == id) {
                    Some(j) => Expr::bvar(d + n - 1 - j as u32),
                    None => e.clone(),
                });
            }
            None
        })
    }

    /// Shift loose bound variables `>= s` up by `d`.
    pub fn lift_loose_bvars(&self, s: u32, d: u32) -> Expr {
        if d == 0 || self.loose_bvar_range() <= s {
            return self.clone();
        }
        self.replace(&mut |e, off| {
            if e.loose_bvar_range() <= s + off {
                return Some(e.clone());
            }
            if let ExprKind::BVar(i) = e.kind() {
                return Some(Expr::bvar(i.saturating_add(d)));
            }
            None
        })
    }

    /// Shift loose bound variables `>= s` down by `d`. Caller ensures no loose
    /// variable in `[s - d, s)` exists.
    pub fn lower_loose_bvars(&self, s: u32, d: u32) -> Expr {
        if d == 0 || self.loose_bvar_range() <= s {
            return self.clone();
        }
        self.replace(&mut |e, off| {
            if e.loose_bvar_range() <= s + off {
                return Some(e.clone());
            }
            if let ExprKind::BVar(i) = e.kind() {
                return Some(Expr::bvar(i - d));
            }
            None
        })
    }

    /// Does loose `BVar(i)` occur?
    pub fn has_loose_bvar(&self, i: u32) -> bool {
        fn go(e: &Expr, i: u32) -> bool {
            if e.loose_bvar_range() <= i {
                return false;
            }
            match e.kind() {
                ExprKind::BVar(j) => *j == i,
                ExprKind::App(f, a) => go(f, i) || go(a, i),
                ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => go(t, i) || go(b, i + 1),
                ExprKind::Let(_, t, v, b) => go(t, i) || go(v, i) || go(b, i + 1),
                ExprKind::Proj(_, _, e) => go(e, i),
                _ => false,
            }
        }
        if self.depth() < SHALLOW {
            return go(self, i);
        }
        let mut stack: Vec<(&Expr, u32)> = vec![(self, i)];
        while let Some((e, i)) = stack.pop() {
            if e.loose_bvar_range() <= i {
                continue;
            }
            match e.kind() {
                ExprKind::BVar(j) => {
                    if *j == i {
                        return true;
                    }
                }
                ExprKind::App(f, a) => {
                    stack.push((a, i));
                    stack.push((f, i));
                }
                ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => {
                    stack.push((b, i + 1));
                    stack.push((t, i));
                }
                ExprKind::Let(_, t, v, b) => {
                    stack.push((b, i + 1));
                    stack.push((v, i));
                    stack.push((t, i));
                }
                ExprKind::Proj(_, _, e) => stack.push((e, i)),
                _ => {}
            }
        }
        false
    }

    /// Substitute universe parameters.
    pub fn instantiate_lparams(&self, ps: &[Name], ls: &[Level]) -> Expr {
        if ps.is_empty() || !self.has_lparam() {
            return self.clone();
        }
        self.replace(&mut |e, _| {
            if !e.has_lparam() {
                return Some(e.clone());
            }
            match e.kind() {
                ExprKind::Sort(l) => Some(Expr::sort(l.instantiate(ps, ls))),
                ExprKind::Const(n, us) => {
                    Some(Expr::cnst(n.clone(), us.iter().map(|u| u.instantiate(ps, ls)).collect::<Vec<_>>()))
                }
                _ => None,
            }
        })
    }

    /// Visit every subterm (with sharing: each node visited once per depth).
    /// `f` returns `false` to skip the children.
    /// Pre-order, children left to right; iterative (explicit stack).
    pub fn for_each(&self, f: &mut impl FnMut(&Expr, u32) -> bool) {
        let mut seen: rustc_hash::FxHashSet<(usize, u32)> = Default::default();
        let mut stack: Vec<(&Expr, u32)> = vec![(self, 0)];
        while let Some((e, d)) = stack.pop() {
            if !seen.insert((e.ptr_id(), d)) {
                continue;
            }
            if !f(e, d) {
                continue;
            }
            match e.kind() {
                ExprKind::App(a, b) => {
                    stack.push((b, d));
                    stack.push((a, d));
                }
                ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => {
                    stack.push((b, d + 1));
                    stack.push((t, d));
                }
                ExprKind::Let(_, t, v, b) => {
                    stack.push((b, d + 1));
                    stack.push((v, d));
                    stack.push((t, d));
                }
                ExprKind::Proj(_, _, e) => stack.push((e, d)),
                _ => {}
            }
        }
    }

    /// Does any constant satisfying `p` occur?
    pub fn find_const(&self, p: &mut impl FnMut(&Name) -> bool) -> bool {
        let mut found = false;
        self.for_each(&mut |e, _| {
            if found {
                return false;
            }
            if let ExprKind::Const(n, _) = e.kind()
                && p(n)
            {
                found = true;
            }
            true
        });
        found
    }

    /// Does free variable `id` occur?
    pub fn has_fvar_id(&self, id: FVarId) -> bool {
        if !self.has_fvar() {
            return false;
        }
        let mut found = false;
        self.for_each(&mut |e, _| {
            if found || !e.has_fvar() {
                return false;
            }
            if e.as_fvar() == Some(id) {
                found = true;
            }
            true
        });
        found
    }
}

enum ReplaceFrame<'a> {
    /// Visit `e` at binder depth `d`.
    Visit(&'a Expr, u32),
    /// The children of `e` have been processed; their results are on top of
    /// the result stack. Rebuild `e` and cache it under `(e, d)`.
    Build(&'a Expr, u32),
}

/// Recursive `replace` for shallow terms (recursion depth < `SHALLOW`).
fn replace_rec(
    e: &Expr,
    d: u32,
    f: &mut impl FnMut(&Expr, u32) -> Option<Expr>,
    cache: &mut FxHashMap<(usize, u32), Expr>,
) -> Expr {
    // Only shared nodes can be reached twice (Lean caches the same way):
    // an unshared node's only parent is visited at most once per offset.
    let key = (e.ptr_id(), d);
    let shared = e.is_shared();
    if shared && let Some(r) = cache.get(&key) {
        return r.clone();
    }
    let r = if let Some(r) = f(e, d) {
        r
    } else {
        match e.kind() {
            ExprKind::App(a, b) => {
                let a2 = replace_rec(a, d, f, cache);
                let b2 = replace_rec(b, d, f, cache);
                if a2.ptr_eq(a) && b2.ptr_eq(b) { e.clone() } else { Expr::app(a2, b2) }
            }
            ExprKind::Lam(n, bi, t, b) | ExprKind::Pi(n, bi, t, b) => {
                let t2 = replace_rec(t, d, f, cache);
                let b2 = replace_rec(b, d + 1, f, cache);
                if t2.ptr_eq(t) && b2.ptr_eq(b) {
                    e.clone()
                } else if e.is_lambda() {
                    Expr::lam(n.clone(), *bi, t2, b2)
                } else {
                    Expr::pi(n.clone(), *bi, t2, b2)
                }
            }
            ExprKind::Let(n, t, v, b) => {
                let t2 = replace_rec(t, d, f, cache);
                let v2 = replace_rec(v, d, f, cache);
                let b2 = replace_rec(b, d + 1, f, cache);
                if t2.ptr_eq(t) && v2.ptr_eq(v) && b2.ptr_eq(b) {
                    e.clone()
                } else {
                    Expr::let_(n.clone(), t2, v2, b2)
                }
            }
            ExprKind::Proj(s, i, x) => {
                let x2 = replace_rec(x, d, f, cache);
                if x2.ptr_eq(x) { e.clone() } else { Expr::proj(s.clone(), *i, x2) }
            }
            _ => e.clone(),
        }
    };
    if shared {
        cache.insert(key, r.clone());
    }
    r
}

/// Iterative `replace` for deep terms; shallow subterms are handed to
/// `replace_rec`.
fn replace_iter(
    root: &Expr,
    f: &mut impl FnMut(&Expr, u32) -> Option<Expr>,
    cache: &mut FxHashMap<(usize, u32), Expr>,
) -> Expr {
    let mut work: Vec<ReplaceFrame<'_>> = vec![ReplaceFrame::Visit(root, 0)];
    let mut results: Vec<Expr> = Vec::new();
    while let Some(fr) = work.pop() {
        match fr {
            ReplaceFrame::Visit(e, d) => {
                if e.depth() < SHALLOW {
                    let r = replace_rec(e, d, f, cache);
                    results.push(r);
                    continue;
                }
                if e.is_shared() && let Some(r) = cache.get(&(e.ptr_id(), d)) {
                    results.push(r.clone());
                    continue;
                }
                if let Some(r) = f(e, d) {
                    if e.is_shared() {
                        cache.insert((e.ptr_id(), d), r.clone());
                    }
                    results.push(r);
                    continue;
                }
                match e.kind() {
                    ExprKind::App(a, b) => {
                        work.push(ReplaceFrame::Build(e, d));
                        work.push(ReplaceFrame::Visit(b, d));
                        work.push(ReplaceFrame::Visit(a, d));
                    }
                    ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => {
                        work.push(ReplaceFrame::Build(e, d));
                        work.push(ReplaceFrame::Visit(b, d + 1));
                        work.push(ReplaceFrame::Visit(t, d));
                    }
                    ExprKind::Let(_, t, v, b) => {
                        work.push(ReplaceFrame::Build(e, d));
                        work.push(ReplaceFrame::Visit(b, d + 1));
                        work.push(ReplaceFrame::Visit(v, d));
                        work.push(ReplaceFrame::Visit(t, d));
                    }
                    ExprKind::Proj(_, _, x) => {
                        work.push(ReplaceFrame::Build(e, d));
                        work.push(ReplaceFrame::Visit(x, d));
                    }
                    _ => results.push(e.clone()),
                }
            }
            ReplaceFrame::Build(e, d) => {
                let r = match e.kind() {
                    ExprKind::App(a, b) => {
                        let b2 = results.pop().expect("replace: result stack underflow");
                        let a2 = results.pop().expect("replace: result stack underflow");
                        if a2.ptr_eq(a) && b2.ptr_eq(b) { e.clone() } else { Expr::app(a2, b2) }
                    }
                    ExprKind::Lam(n, bi, t, b) | ExprKind::Pi(n, bi, t, b) => {
                        let b2 = results.pop().expect("replace: result stack underflow");
                        let t2 = results.pop().expect("replace: result stack underflow");
                        if t2.ptr_eq(t) && b2.ptr_eq(b) {
                            e.clone()
                        } else if e.is_lambda() {
                            Expr::lam(n.clone(), *bi, t2, b2)
                        } else {
                            Expr::pi(n.clone(), *bi, t2, b2)
                        }
                    }
                    ExprKind::Let(n, t, v, b) => {
                        let b2 = results.pop().expect("replace: result stack underflow");
                        let v2 = results.pop().expect("replace: result stack underflow");
                        let t2 = results.pop().expect("replace: result stack underflow");
                        if t2.ptr_eq(t) && v2.ptr_eq(v) && b2.ptr_eq(b) {
                            e.clone()
                        } else {
                            Expr::let_(n.clone(), t2, v2, b2)
                        }
                    }
                    ExprKind::Proj(sn, i, x) => {
                        let x2 = results.pop().expect("replace: result stack underflow");
                        if x2.ptr_eq(x) { e.clone() } else { Expr::proj(sn.clone(), *i, x2) }
                    }
                    _ => unreachable!("replace: leaf scheduled for rebuilding"),
                };
                if e.is_shared() {
                    cache.insert((e.ptr_id(), d), r.clone());
                }
                results.push(r);
            }
        }
    }
    debug_assert_eq!(results.len(), 1);
    results.pop().expect("replace: no result")
}

/// Alpha-equivalence: structure only, binder names and info ignored.
impl PartialEq for Expr {
    fn eq(&self, other: &Expr) -> bool {
        expr_eq(self, other)
    }
}
impl Eq for Expr {}

/// Recursion depth after which `expr_eq` switches to an explicit stack.
const EQ_RECURSION_LIMIT: u32 = 128;

/// Node comparisons before `expr_eq` starts to remember pairs: most
/// comparisons end sooner, and need no allocation.
const EQ_FREE_STEPS: u32 = 256;

/// The state of one comparison. Two terms built apart share no nodes, so
/// comparing them walks every path through them; with internal sharing there
/// can be exponentially many. `seen` holds the pairs already met, by address
/// (the terms are borrowed, so the addresses stay valid).
///
/// Skipping a met pair is sound: a pair that differs ends the whole
/// comparison with `false`, so a met pair is equal or still being compared,
/// and in the second case it decides the result there. **[soundness]**
#[derive(Default)]
struct EqState {
    steps: u32,
    seen: FxHashSet<(usize, usize)>,
}

impl EqState {
    /// Was this pair met before? If not, remembers it once the comparison
    /// is long. A pair of unshared nodes is met only through its parents'
    /// pair, so it need not be stored.
    fn met(&mut self, a: &Expr, b: &Expr) -> bool {
        if self.steps < EQ_FREE_STEPS {
            self.steps += 1;
            return false;
        }
        (a.is_shared() || b.is_shared()) && !self.seen.insert((a.ptr_id(), b.ptr_id()))
    }
}

/// Recursive on shallow terms (fast); below `EQ_RECURSION_LIMIT` nested
/// calls the remaining comparison continues with an explicit stack, so deep
/// terms cannot exhaust the native stack.
fn expr_eq(a: &Expr, b: &Expr) -> bool {
    expr_eq_rec(a, b, 0, &mut EqState::default())
}

/// Compare the nodes themselves; `Some(children)` if the children still
/// need to be compared pairwise.
type EqChildren<'a> = [Option<(&'a Expr, &'a Expr)>; 3];

#[inline]
fn eq_node<'a>(a: &'a Expr, b: &'a Expr) -> Result<Option<EqChildren<'a>>, ()> {
    if a.ptr_eq(b) {
        return Ok(None);
    }
    if a.hash_val() != b.hash_val() {
        return Err(());
    }
    use ExprKind::*;
    let ok = |c: bool| if c { Ok(None) } else { Err(()) };
    match (a.kind(), b.kind()) {
        (BVar(i), BVar(j)) => ok(i == j),
        (FVar(i), FVar(j)) => ok(i == j),
        (Sort(l), Sort(m)) => ok(l == m),
        (Const(n, ls), Const(m, ms)) => ok(n == m && ls == ms),
        (App(f, x), App(g, y)) => Ok(Some([Some((f, g)), Some((x, y)), None])),
        (Lam(_, _, t1, b1), Lam(_, _, t2, b2)) | (Pi(_, _, t1, b1), Pi(_, _, t2, b2)) => {
            Ok(Some([Some((t1, t2)), Some((b1, b2)), None]))
        }
        (Let(_, t1, v1, b1), Let(_, t2, v2, b2)) => Ok(Some([Some((t1, t2)), Some((v1, v2)), Some((b1, b2))])),
        (Lit(l1), Lit(l2)) => ok(l1 == l2),
        (Proj(s1, i1, e1), Proj(s2, i2, e2)) => {
            if s1 == s2 && i1 == i2 {
                Ok(Some([Some((e1, e2)), None, None]))
            } else {
                Err(())
            }
        }
        (MVar(a), MVar(b)) => ok(a == b),
        _ => Err(()),
    }
}

fn expr_eq_rec(a: &Expr, b: &Expr, depth: u32, st: &mut EqState) -> bool {
    if depth >= EQ_RECURSION_LIMIT && a.depth() >= SHALLOW {
        return expr_eq_iter(a, b, st);
    }
    match eq_node(a, b) {
        Err(()) => false,
        Ok(None) => true,
        Ok(Some(children)) => {
            st.met(a, b) || children.into_iter().flatten().all(|(x, y)| expr_eq_rec(x, y, depth + 1, st))
        }
    }
}

fn expr_eq_iter(a: &Expr, b: &Expr, st: &mut EqState) -> bool {
    let mut stack: Vec<(&Expr, &Expr)> = vec![(a, b)];
    while let Some((a, b)) = stack.pop() {
        if a.depth() < SHALLOW {
            if !expr_eq_rec(a, b, 0, st) {
                return false;
            }
            continue;
        }
        match eq_node(a, b) {
            Err(()) => return false,
            Ok(None) => {}
            Ok(Some(_)) if st.met(a, b) => {}
            Ok(Some(children)) => {
                for c in children.into_iter().rev().flatten() {
                    stack.push(c);
                }
            }
        }
    }
    true
}

/// Terms are dropped iteratively: freeing a deep, uniquely owned term
/// (e.g. 10⁶ nested applications) through the recursive `Drop` of `Arc`s
/// would exhaust the stack. Nodes that are still shared elsewhere are left
/// alone (only their reference count drops).
impl Drop for Expr {
    fn drop(&mut self) {
        // Shallow terms use the ordinary recursive drop: each child's own
        // `drop` takes this fast path again, so the recursion is < SHALLOW.
        if self.0.depth < SHALLOW || Arc::strong_count(&self.0) != 1 {
            return;
        }
        let Some(node) = Arc::get_mut(&mut self.0) else { return };
        // `cur` is processed without touching `stack`; the stack (and its
        // allocation) is only needed when a node has two or more uniquely
        // owned non-leaf children.
        let mut cur = std::mem::replace(&mut node.kind, ExprKind::BVar(0));
        let mut stack: Vec<ExprKind> = Vec::new();
        loop {
            let mut next: Option<ExprKind> = None;
            let mut take = |mut e: Expr| {
                // Shallow children are dropped recursively (bounded).
                if e.0.depth >= SHALLOW
                    && Arc::strong_count(&e.0) == 1
                    && let Some(n) = Arc::get_mut(&mut e.0)
                {
                    let k = std::mem::replace(&mut n.kind, ExprKind::BVar(0));
                    if let Some(prev) = next.replace(k) {
                        stack.push(prev);
                    }
                }
            };
            match cur {
                ExprKind::App(a, b) | ExprKind::Lam(_, _, a, b) | ExprKind::Pi(_, _, a, b) => {
                    take(a);
                    take(b);
                }
                ExprKind::Let(_, t, v, b) => {
                    take(t);
                    take(v);
                    take(b);
                }
                ExprKind::Proj(_, _, e) => take(e),
                _ => {}
            }
            match next.or_else(|| stack.pop()) {
                Some(k) => cur = k,
                None => break,
            }
        }
    }
}


impl Hash for Expr {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

// ----- printing (for diagnostics only; never used for checking) -----

/// Printing is depth-limited: below `PP_MAX_DEPTH` nested nodes a subterm
/// is printed as `…`, so error messages about deep terms are finite in
/// depth and cannot exhaust the stack.
impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = Vec::new();
        pp(self, &mut names, f, 0, PP_MAX_DEPTH)
    }
}

const PP_MAX_DEPTH: u32 = 64;

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

fn binder_name(n: &Name, names: &[String]) -> String {
    let base = if n.is_anon() { "x".to_string() } else { n.to_string() };
    let mut s = base.clone();
    let mut k = 1;
    while names.contains(&s) {
        s = format!("{base}{k}");
        k += 1;
    }
    s
}

/// prec: 0 = top, 1 = function position / arrow lhs, 2 = argument.
fn pp(e: &Expr, names: &mut Vec<String>, f: &mut fmt::Formatter<'_>, prec: u8, fuel: u32) -> fmt::Result {
    use ExprKind::*;
    if fuel == 0 {
        return write!(f, "…");
    }
    let fuel = fuel - 1;
    match e.kind() {
        BVar(i) => {
            let i = *i as usize;
            if i < names.len() {
                write!(f, "{}", names[names.len() - 1 - i])
            } else {
                write!(f, "#{i}")
            }
        }
        FVar(id) => write!(f, "_fv{}", id.0),
        Sort(l) => {
            let s = if l.is_explicit_zero() {
                "Prop".to_string()
            } else if l.to_explicit() == Some(1) {
                "Type".to_string()
            } else {
                format!("Sort {l}")
            };
            if prec >= 2 && s.contains(' ') { write!(f, "({s})") } else { write!(f, "{s}") }
        }
        Const(n, ls) => {
            if ls.is_empty() {
                write!(f, "{n}")
            } else {
                write!(f, "{n}.{{")?;
                for (i, l) in ls.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{l}")?;
                }
                write!(f, "}}")
            }
        }
        App(..) => {
            if prec >= 2 {
                write!(f, "(")?;
            }
            let (h, args) = e.get_app_fn_args();
            pp(h, names, f, 1, fuel)?;
            for a in &args {
                write!(f, " ")?;
                pp(a, names, f, 2, fuel)?;
            }
            if prec >= 2 {
                write!(f, ")")?;
            }
            Ok(())
        }
        Lam(n, _, t, b) => {
            if prec >= 1 {
                write!(f, "(")?;
            }
            let x = binder_name(n, names);
            write!(f, "fun ({x} : ")?;
            pp(t, names, f, 0, fuel)?;
            write!(f, ") => ")?;
            names.push(x);
            pp(b, names, f, 0, fuel)?;
            names.pop();
            if prec >= 1 {
                write!(f, ")")?;
            }
            Ok(())
        }
        Pi(n, _, t, b) => {
            if prec >= 1 {
                write!(f, "(")?;
            }
            if b.has_loose_bvar(0) {
                let x = binder_name(n, names);
                write!(f, "({x} : ")?;
                pp(t, names, f, 0, fuel)?;
                write!(f, ") -> ")?;
                names.push(x);
                pp(b, names, f, 0, fuel)?;
                names.pop();
            } else {
                pp(t, names, f, 1, fuel)?;
                write!(f, " -> ")?;
                names.push("_".into());
                pp(b, names, f, 0, fuel)?;
                names.pop();
            }
            if prec >= 1 {
                write!(f, ")")?;
            }
            Ok(())
        }
        Let(n, t, v, b) => {
            if prec >= 1 {
                write!(f, "(")?;
            }
            let x = binder_name(n, names);
            write!(f, "let {x} : ")?;
            pp(t, names, f, 0, fuel)?;
            write!(f, " := ")?;
            pp(v, names, f, 0, fuel)?;
            write!(f, "; ")?;
            names.push(x);
            pp(b, names, f, 0, fuel)?;
            names.pop();
            if prec >= 1 {
                write!(f, ")")?;
            }
            Ok(())
        }
        Lit(Literal::Nat(n)) => write!(f, "{n}"),
        Lit(Literal::Str(s)) => write!(f, "{s:?}"),
        Proj(s, i, x) => {
            pp(x, names, f, 2, fuel)?;
            write!(f, ".{}#{}", s, i)
        }
        MVar(m) => write!(f, "?m.{}", m.0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nm(s: &str) -> Name {
        Name::from(s)
    }

    #[test]
    fn alpha_eq_ignores_names() {
        let a = Expr::lam(nm("x"), BinderInfo::Default, Expr::prop(), Expr::bvar(0));
        let b = Expr::lam(nm("y"), BinderInfo::Implicit, Expr::prop(), Expr::bvar(0));
        assert_eq!(a, b);
        assert_eq!(a.hash_val(), b.hash_val());
    }

    #[test]
    fn instantiate_abstract_roundtrip() {
        let x = FVarId::fresh();
        let y = FVarId::fresh();
        // f x y under one binder that refers to BVar(0)
        let body = Expr::apps(Expr::cnst(nm("f"), vec![]), [Expr::fvar(x), Expr::fvar(y), Expr::bvar(0)]);
        let lam = Expr::lam(nm("z"), BinderInfo::Default, Expr::prop(), body.clone());
        let abs = lam.abstract_fvars(&[x, y]);
        assert_eq!(abs.loose_bvar_range(), 2);
        let back = abs.instantiate_rev(&[Expr::fvar(x), Expr::fvar(y)]);
        assert_eq!(back, lam);
    }

    #[test]
    fn instantiate_lifts() {
        // (fun z => #1)[#1 := #0] under nothing: substituting a value with a
        // loose bvar under a binder lifts it.
        let lam = Expr::lam(nm("z"), BinderInfo::Default, Expr::prop(), Expr::bvar(1));
        let r = lam.instantiate1(&Expr::bvar(5));
        assert_eq!(r, Expr::lam(nm("z"), BinderInfo::Default, Expr::prop(), Expr::bvar(6)));
        // and loose vars above the substituted one are lowered
        let e = Expr::app(Expr::bvar(0), Expr::bvar(3));
        assert_eq!(e.instantiate1(&Expr::prop()), Expr::app(Expr::prop(), Expr::bvar(2)));
    }
}
