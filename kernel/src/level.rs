//! Universe levels: `0`, `succ l`, `max l₁ l₂`, `imax l₁ l₂`, and parameters.
//!
//! Semantics: a level denotes a natural number once every parameter is
//! assigned a natural number; `imax a b` is `0` if `b = 0` and `max a b`
//! otherwise.
//!
//! `is_geq` / `is_equiv` are a **complete** decision procedure for the
//! universally-quantified (in)equalities (see `DESIGN.md`, "Universe levels"):
//! `imax` is eliminated by case-splitting a parameter into `0` and `succ p`,
//! and the resulting `imax`-free levels are compared through a normal form
//! `max(c, p₁+k₁, …, pₙ+kₙ)`.

use crate::name::Name;
use rustc_hash::FxHashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Debug)]
pub enum LevelKind {
    Zero,
    Succ(Level),
    Max(Level, Level),
    IMax(Level, Level),
    Param(Name),
    /// Universe metavariable. Only the elaborator creates these; the kernel
    /// rejects any declaration containing one. Level comparison treats it
    /// as an opaque parameter.
    MVar(LMVarId),
}

/// Universe metavariable id.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct LMVarId(pub u64);

#[derive(Debug)]
struct LevelNode {
    kind: LevelKind,
    hash: u64,
    /// Nesting depth (1 for a leaf), saturating. Recursive level operations
    /// recurse at most this deep; the kernel refuses levels deeper than
    /// [`MAX_DEPTH`] before running the decision procedure on them.
    depth: u32,
    has_param: bool,
    has_mvar: bool,
    never_zero: bool,
}

/// Levels deeper than this are refused by the kernel's level checks (with
/// `KernelError::DeepRecursion`) instead of being traversed recursively.
pub const MAX_DEPTH: u32 = 512;

#[derive(Clone)]
pub struct Level(Arc<LevelNode>);

fn mix(a: u64, b: u64) -> u64 {
    let mut z = a.rotate_left(17) ^ b.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 29)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z ^ (z >> 32)
}

impl Level {
    fn mk(kind: LevelKind) -> Level {
        let (hash, depth, has_param, has_mvar, never_zero) = match &kind {
            LevelKind::Zero => (11, 1, false, false, false),
            LevelKind::Succ(l) => (mix(13, l.hash_val()), l.depth().saturating_add(1), l.has_param(), l.has_mvar(), true),
            LevelKind::Max(a, b) => (
                mix(mix(17, a.hash_val()), b.hash_val()),
                a.depth().max(b.depth()).saturating_add(1),
                a.has_param() || b.has_param(),
                a.has_mvar() || b.has_mvar(),
                a.is_never_zero() || b.is_never_zero(),
            ),
            LevelKind::IMax(a, b) => (
                mix(mix(19, a.hash_val()), b.hash_val()),
                a.depth().max(b.depth()).saturating_add(1),
                a.has_param() || b.has_param(),
                a.has_mvar() || b.has_mvar(),
                b.is_never_zero(),
            ),
            LevelKind::Param(n) => (mix(23, n.hash_val()), 1, true, false, false),
            LevelKind::MVar(m) => (mix(29, m.0), 1, false, true, false),
        };
        Level(Arc::new(LevelNode { kind, hash, depth, has_param, has_mvar, never_zero }))
    }

    /// Nesting depth (a leaf has depth 1), saturating at `u32::MAX`.
    pub fn depth(&self) -> u32 {
        self.0.depth
    }

    /// Deeper than [`MAX_DEPTH`]: the kernel refuses to decide anything about it.
    pub fn is_too_deep(&self) -> bool {
        self.depth() > MAX_DEPTH
    }

    pub fn zero() -> Level {
        Level::mk(LevelKind::Zero)
    }
    pub fn one() -> Level {
        Level::zero().succ()
    }
    pub fn succ(&self) -> Level {
        Level::mk(LevelKind::Succ(self.clone()))
    }
    pub fn param(n: Name) -> Level {
        Level::mk(LevelKind::Param(n))
    }
    pub fn mvar(m: LMVarId) -> Level {
        Level::mk(LevelKind::MVar(m))
    }

    pub fn has_mvar(&self) -> bool {
        self.0.has_mvar
    }

    /// Replace metavariables using `f` (unassigned ones: return `None`).
    pub fn instantiate_mvars(&self, f: &mut impl FnMut(LMVarId) -> Option<Level>) -> Level {
        if !self.has_mvar() {
            return self.clone();
        }
        match self.kind() {
            LevelKind::Zero | LevelKind::Param(_) => self.clone(),
            LevelKind::MVar(m) => f(*m).unwrap_or_else(|| self.clone()),
            LevelKind::Succ(l) => l.instantiate_mvars(f).succ(),
            LevelKind::Max(a, b) => Level::max(&a.instantiate_mvars(f), &b.instantiate_mvars(f)),
            LevelKind::IMax(a, b) => Level::imax(&a.instantiate_mvars(f), &b.instantiate_mvars(f)),
        }
    }

    /// Metavariables as reserved parameters `_mvar.N`, so the decision
    /// procedure can treat them as opaque atoms.
    /// Metavariables as parameters `prefix.N`, so the decision procedure
    /// can treat them as opaque atoms. `prefix` must not be a prefix of any
    /// parameter occurring in the levels being compared (see `fresh_mvar_prefix`).
    fn mvars_as_params(&self, prefix: &Name) -> Level {
        self.instantiate_mvars(&mut |m| Some(Level::param(prefix.num(m.0))))
    }
    pub fn of_nat(n: u32) -> Level {
        let mut l = Level::zero();
        for _ in 0..n {
            l = l.succ();
        }
        l
    }
    /// Raw `max` without simplification.
    pub fn max_core(a: &Level, b: &Level) -> Level {
        Level::mk(LevelKind::Max(a.clone(), b.clone()))
    }
    /// Raw `imax` without simplification.
    pub fn imax_core(a: &Level, b: &Level) -> Level {
        Level::mk(LevelKind::IMax(a.clone(), b.clone()))
    }

    /// `max` with cheap, semantics-preserving simplifications.
    pub fn max(a: &Level, b: &Level) -> Level {
        if a.is_explicit_zero() || a == b {
            return b.clone();
        }
        if b.is_explicit_zero() {
            return a.clone();
        }
        if let (Some(x), Some(y)) = (a.to_explicit(), b.to_explicit()) {
            return if x >= y { a.clone() } else { b.clone() };
        }
        let (ba, ka) = a.offset();
        let (bb, kb) = b.offset();
        if ba == bb {
            return if ka >= kb { a.clone() } else { b.clone() };
        }
        Level::max_core(a, b)
    }

    /// `imax` with cheap, semantics-preserving simplifications.
    pub fn imax(a: &Level, b: &Level) -> Level {
        if b.is_never_zero() {
            Level::max(a, b)
        } else if b.is_explicit_zero() || a.is_explicit_zero() || a == b {
            b.clone()
        } else if a.is_explicit_one() {
            // imax 1 b = b when b = 0 is 0, otherwise max 1 b = b (b ≥ 1).
            b.clone()
        } else {
            Level::imax_core(a, b)
        }
    }

    pub fn kind(&self) -> &LevelKind {
        &self.0.kind
    }
    pub fn hash_val(&self) -> u64 {
        self.0.hash
    }
    pub fn is_explicit_zero(&self) -> bool {
        matches!(self.kind(), LevelKind::Zero)
    }
    fn is_explicit_one(&self) -> bool {
        matches!(self.kind(), LevelKind::Succ(l) if l.is_explicit_zero())
    }
    /// `Some(n)` if the level is literally `succⁿ 0`.
    pub fn to_explicit(&self) -> Option<u64> {
        let (b, k) = self.offset();
        b.is_explicit_zero().then_some(k)
    }
    /// Strip `succ`s: `succᵏ b ↦ (b, k)`.
    pub fn offset(&self) -> (&Level, u64) {
        let mut l = self;
        let mut k = 0;
        while let LevelKind::Succ(x) = l.kind() {
            l = x;
            k += 1;
        }
        (l, k)
    }

    /// Syntactic sufficient condition for `l ≥ 1` under every assignment.
    pub fn is_never_zero(&self) -> bool {
        self.0.never_zero
    }

    pub fn has_param(&self) -> bool {
        self.0.has_param
    }

    /// Calls `f` on every parameter occurring in the level.
    pub fn for_each_param(&self, f: &mut impl FnMut(&Name)) {
        match self.kind() {
            LevelKind::Zero | LevelKind::MVar(_) => {}
            LevelKind::Param(n) => f(n),
            LevelKind::Succ(l) => l.for_each_param(f),
            LevelKind::Max(a, b) | LevelKind::IMax(a, b) => {
                a.for_each_param(f);
                b.for_each_param(f);
            }
        }
    }

    /// First parameter not in `allowed`, if any.
    pub fn undeclared_param(&self, allowed: &[Name]) -> Option<Name> {
        let mut bad = None;
        self.for_each_param(&mut |n| {
            if bad.is_none() && !allowed.contains(n) {
                bad = Some(n.clone());
            }
        });
        bad
    }

    /// Simultaneous substitution of parameters. Parameters not in `ps` are kept.
    pub fn instantiate(&self, ps: &[Name], ls: &[Level]) -> Level {
        if !self.has_param() {
            return self.clone();
        }
        match self.kind() {
            LevelKind::Zero | LevelKind::MVar(_) => self.clone(),
            LevelKind::Param(n) => match ps.iter().position(|p| p == n) {
                Some(i) => ls[i].clone(),
                None => self.clone(),
            },
            LevelKind::Succ(l) => l.instantiate(ps, ls).succ(),
            LevelKind::Max(a, b) => Level::max(&a.instantiate(ps, ls), &b.instantiate(ps, ls)),
            LevelKind::IMax(a, b) => Level::imax(&a.instantiate(ps, ls), &b.instantiate(ps, ls)),
        }
    }

    /// Decides `∀ σ, ⟦self⟧σ ≥ ⟦other⟧σ`.
    pub fn is_geq(&self, other: &Level) -> bool {
        if self.has_mvar() || other.has_mvar() {
            let prefix = fresh_mvar_prefix(self, other);
            return geq(&self.mvars_as_params(&prefix), &other.mvars_as_params(&prefix));
        }
        geq(self, other)
    }

    /// Decides `∀ σ, ⟦self⟧σ = ⟦other⟧σ`.
    pub fn is_equiv(&self, other: &Level) -> bool {
        self == other || (self.is_geq(other) && other.is_geq(self))
    }

    /// `∀ σ, ⟦self⟧σ = 0`.
    pub fn is_zero(&self) -> bool {
        Level::zero().is_geq(self)
    }

    /// `∀ σ, ⟦self⟧σ ≥ 1`.
    pub fn is_nonzero(&self) -> bool {
        self.is_geq(&Level::one())
    }

    /// `is_geq`, or `None` if either level is deeper than [`MAX_DEPTH`]
    /// (the decision procedure recurses on level structure).
    pub fn try_is_geq(&self, other: &Level) -> Option<bool> {
        (!self.is_too_deep() && !other.is_too_deep()).then(|| self.is_geq(other))
    }

    /// `is_equiv`, or `None` if either level is too deep.
    pub fn try_is_equiv(&self, other: &Level) -> Option<bool> {
        (!self.is_too_deep() && !other.is_too_deep()).then(|| self.is_equiv(other))
    }
}

/// Levels are dropped iteratively: a deep `succ` chain must not exhaust the
/// stack through recursive `Drop` of `Arc`s.
impl Drop for Level {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) != 1
            || matches!(self.0.kind, LevelKind::Zero | LevelKind::Param(_) | LevelKind::MVar(_))
        {
            return;
        }
        let Some(node) = Arc::get_mut(&mut self.0) else { return };
        if matches!(node.kind, LevelKind::Zero | LevelKind::Param(_) | LevelKind::MVar(_)) {
            return;
        }
        let mut stack = vec![std::mem::replace(&mut node.kind, LevelKind::Zero)];
        while let Some(k) = stack.pop() {
            let mut take = |mut l: Level| {
                if let Some(n) = Arc::get_mut(&mut l.0)
                    && matches!(n.kind, LevelKind::Succ(_) | LevelKind::Max(..) | LevelKind::IMax(..))
                {
                    stack.push(std::mem::replace(&mut n.kind, LevelKind::Zero));
                }
            };
            match k {
                LevelKind::Succ(a) => take(a),
                LevelKind::Max(a, b) | LevelKind::IMax(a, b) => {
                    take(a);
                    take(b);
                }
                _ => {}
            }
        }
    }
}

/// Structural equality (not semantic equivalence; use `is_equiv` for that).
/// Iterative (an explicit stack), so deep levels cannot exhaust the stack.
impl PartialEq for Level {
    fn eq(&self, other: &Level) -> bool {
        let mut stack: Vec<(&Level, &Level)> = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            if Arc::ptr_eq(&a.0, &b.0) {
                continue;
            }
            if a.0.hash != b.0.hash || a.0.depth != b.0.depth {
                return false;
            }
            match (a.kind(), b.kind()) {
                (LevelKind::Zero, LevelKind::Zero) => {}
                (LevelKind::Succ(x), LevelKind::Succ(y)) => stack.push((x, y)),
                (LevelKind::Max(a1, b1), LevelKind::Max(a2, b2))
                | (LevelKind::IMax(a1, b1), LevelKind::IMax(a2, b2)) => {
                    stack.push((b1, b2));
                    stack.push((a1, a2));
                }
                (LevelKind::Param(x), LevelKind::Param(y)) if x == y => {}
                (LevelKind::MVar(x), LevelKind::MVar(y)) if x == y => {}
                _ => return false,
            }
        }
        true
    }
}
impl Eq for Level {}

impl Hash for Level {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

/// A name `_mvar`, `_mvar_1`, … that is not a prefix of any parameter in
/// `a` or `b`, so renamed metavariables cannot collide with real parameters.
fn fresh_mvar_prefix(a: &Level, b: &Level) -> Name {
    let mut params: Vec<Name> = Vec::new();
    a.for_each_param(&mut |p| params.push(p.clone()));
    b.for_each_param(&mut |p| params.push(p.clone()));
    let roots: Vec<Name> = params
        .iter()
        .filter_map(|p| p.components().first().map(|c| match c {
            crate::name::NamePart::Str(s) => Name::anon().str(s),
            crate::name::NamePart::Num(k) => Name::anon().num(*k),
        }))
        .collect();
    let mut k = 0u64;
    loop {
        let cand = if k == 0 { Name::from("_mvar") } else { Name::anon().str(&format!("_mvar_{k}")) };
        if !roots.contains(&cand) {
            return cand;
        }
        k += 1;
    }
}

// ---------------------------------------------------------------------------
// Decision procedure.

/// Substitute `p := r` everywhere, simplifying as we go.
fn subst(l: &Level, p: &Name, r: &Level) -> Level {
    l.instantiate(std::slice::from_ref(p), std::slice::from_ref(r))
}

/// Resolve `imax` nodes whose right side is syntactically decided.
fn simp(l: &Level) -> Level {
    match l.kind() {
        LevelKind::Zero | LevelKind::Param(_) | LevelKind::MVar(_) => l.clone(),
        LevelKind::Succ(x) => simp(x).succ(),
        LevelKind::Max(a, b) => Level::max(&simp(a), &simp(b)),
        LevelKind::IMax(a, b) => {
            let b = simp(b);
            let a = simp(a);
            if b.is_never_zero() {
                Level::max(&a, &b)
            } else if b.is_explicit_zero() {
                Level::zero()
            } else {
                Level::imax_core(&a, &b)
            }
        }
    }
}

/// A parameter whose value (zero vs. nonzero) would decide some remaining
/// `imax`. Its occurrences are never under `succ` in the chosen position, so
/// after substituting `p := succ p` it is never chosen again.
fn undecided_param(l: &Level) -> Option<Name> {
    fn zero_deciding(b: &Level) -> Option<Name> {
        match b.kind() {
            LevelKind::Param(p) => Some(p.clone()),
            LevelKind::Zero | LevelKind::Succ(_) | LevelKind::MVar(_) => None,
            LevelKind::Max(x, y) => zero_deciding(x).or_else(|| zero_deciding(y)),
            LevelKind::IMax(_, y) => zero_deciding(y),
        }
    }
    match l.kind() {
        LevelKind::Zero | LevelKind::Param(_) | LevelKind::MVar(_) => None,
        LevelKind::Succ(x) => undecided_param(x),
        LevelKind::Max(a, b) => undecided_param(a).or_else(|| undecided_param(b)),
        LevelKind::IMax(a, b) => zero_deciding(b).or_else(|| undecided_param(a)).or_else(|| undecided_param(b)),
    }
}

/// Normal form of an `imax`-free level: `max(c, p₁+k₁, …)`.
struct Normal {
    constant: u64,
    params: FxHashMap<Name, u64>,
}

fn normal(l: &Level) -> Normal {
    fn go(l: &Level, k: u64, out: &mut Normal) {
        match l.kind() {
            LevelKind::Zero => out.constant = out.constant.max(k),
            LevelKind::Succ(x) => go(x, k + 1, out),
            LevelKind::Max(a, b) => {
                go(a, k, out);
                go(b, k, out);
            }
            LevelKind::Param(p) => {
                let e = out.params.entry(p.clone()).or_insert(k);
                *e = (*e).max(k);
                // p + k ≥ k: the constant part is implied.
                out.constant = out.constant.max(k);
            }
            LevelKind::IMax(..) => unreachable!("normal: imax must be eliminated first"),
            LevelKind::MVar(_) => unreachable!("normal: metavariables are renamed to parameters first"),
        }
    }
    let mut out = Normal { constant: 0, params: FxHashMap::default() };
    go(l, 0, &mut out);
    out
}

/// Decide `∀σ. ⟦l1⟧σ ≥ ⟦l2⟧σ`.
///
/// Polynomial in practice, complete, and sound. It relies on three facts
/// (see DESIGN.md §3):
/// 1. `l1 ≥ max a b` iff `l1 ≥ a` and `l1 ≥ b`, so the right side is split
///    into its `max` components;
/// 2. a component `imax a b` with undecided `b` is split on one parameter
///    of `b` (`p := 0` / `p := p+1`, substituted on both sides);
/// 3. every level is monotone in every parameter, so against an atom `p+k`
///    or `k` the parameters of `l1` other than `p` can be set to `0` (the
///    worst case), leaving at most one parameter to split on.
fn geq(l1: &Level, l2: &Level) -> bool {
    let l1 = simp(l1);
    let l2 = simp(l2);
    if l1 == l2 || l2.is_explicit_zero() {
        return true;
    }
    let (base, k) = l2.offset();
    match base.kind() {
        LevelKind::Max(a, b) => {
            let lift = |x: &Level| (0..k).fold(x.clone(), |acc, _| acc.succ());
            geq(&l1, &lift(a)) && geq(&l1, &lift(b))
        }
        LevelKind::IMax(_, b) => match zero_deciding_param(b) {
            Some(p) => split(&l1, &l2, &p),
            None => geq_exhaustive(&l1, &l2),
        },
        LevelKind::MVar(_) => unreachable!("geq: metavariables are renamed to parameters first"),
        LevelKind::Zero | LevelKind::Param(_) => {
            // Atom `p+k` or `k`: zero every other parameter of l1 (monotonicity).
            let keep = match base.kind() {
                LevelKind::Param(p) => Some(p.clone()),
                _ => None,
            };
            let mut others: Vec<Name> = Vec::new();
            l1.for_each_param(&mut |q| {
                if Some(q) != keep.as_ref() && !others.contains(q) {
                    others.push(q.clone());
                }
            });
            let zeros = vec![Level::zero(); others.len()];
            geq_exhaustive(&l1.instantiate(&others, &zeros), &l2)
        }
        LevelKind::Succ(_) => unreachable!("offset strips succ"),
    }
}

fn split(l1: &Level, l2: &Level, p: &Name) -> bool {
    let z = Level::zero();
    let s = Level::param(p.clone()).succ();
    geq(&subst(l1, p, &z), &subst(l2, p, &z)) && geq(&subst(l1, p, &s), &subst(l2, p, &s))
}

fn zero_deciding_param(b: &Level) -> Option<Name> {
    match b.kind() {
        LevelKind::Param(p) => Some(p.clone()),
        LevelKind::Zero | LevelKind::Succ(_) | LevelKind::MVar(_) => None,
        LevelKind::Max(x, y) => zero_deciding_param(x).or_else(|| zero_deciding_param(y)),
        LevelKind::IMax(_, y) => zero_deciding_param(y),
    }
}

/// Reference procedure: split on every undecided parameter, then compare
/// normal forms. Exponential in the number of undecided parameters, so it's
/// only called once `geq` has reduced the problem to at most one of them.
fn geq_exhaustive(l1: &Level, l2: &Level) -> bool {
    let l1 = simp(l1);
    let l2 = simp(l2);
    if l1 == l2 || l2.is_explicit_zero() {
        return true;
    }
    if let Some(p) = undecided_param(&l1).or_else(|| undecided_param(&l2)) {
        let z = Level::zero();
        let s = Level::param(p.clone()).succ();
        return geq_exhaustive(&subst(&l1, &p, &z), &subst(&l2, &p, &z))
            && geq_exhaustive(&subst(&l1, &p, &s), &subst(&l2, &p, &s));
    }
    let n1 = normal(&l1);
    let n2 = normal(&l2);
    // Constant part of l2: evaluate both at σ = 0.
    if n1.constant < n2.constant {
        return false;
    }
    // Each p+k of l2 needs a p+k' with k' ≥ k in l1 (take σ(p) → ∞).
    n2.params.iter().all(|(p, k)| n1.params.get(p).is_some_and(|k1| k1 >= k))
}

/// Printing is depth-limited (`…` below 64 levels of `max`/`imax`), so a
/// deep level in an error message cannot exhaust the stack.
impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_level(self, f, 64)
    }
}

fn fmt_level(l: &Level, f: &mut fmt::Formatter<'_>, fuel: u32) -> fmt::Result {
    if let Some(n) = l.to_explicit() {
        return write!(f, "{n}");
    }
    if fuel == 0 {
        return write!(f, "…");
    }
    match l.kind() {
        LevelKind::Zero => write!(f, "0"),
        LevelKind::Succ(_) => {
            let (b, k) = l.offset();
            fmt_level(b, f, fuel - 1)?;
            write!(f, "+{k}")
        }
        LevelKind::Max(a, b) | LevelKind::IMax(a, b) => {
            write!(f, "({} ", if matches!(l.kind(), LevelKind::Max(..)) { "max" } else { "imax" })?;
            fmt_level(a, f, fuel - 1)?;
            write!(f, " ")?;
            fmt_level(b, f, fuel - 1)?;
            write!(f, ")")
        }
        LevelKind::Param(n) => write!(f, "{n}"),
        LevelKind::MVar(m) => write!(f, "?u.{}", m.0),
    }
}

impl fmt::Debug for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(s: &str) -> Level {
        Level::param(Name::from(s))
    }
    fn mx(a: &Level, b: &Level) -> Level {
        Level::max_core(a, b)
    }
    fn imx(a: &Level, b: &Level) -> Level {
        Level::imax_core(a, b)
    }

    #[test]
    fn basics() {
        let (u, v, z, one) = (p("u"), p("v"), Level::zero(), Level::one());
        assert!(u.succ().is_geq(&u));
        assert!(!u.is_geq(&u.succ()));
        assert!(mx(&u, &v).is_geq(&u));
        assert!(!u.is_geq(&v));
        assert!(mx(&u, &v).is_equiv(&mx(&v, &u)));
        assert!(mx(&u, &u).is_equiv(&u));
        assert!(!one.is_geq(&u));
        assert!(u.is_geq(&z));
        assert!(mx(&u, &one).is_geq(&one));
        assert!(u.succ().is_equiv(&mx(&u.succ(), &one)));
        assert!(!u.is_zero());
        assert!(!u.is_nonzero());
        assert!(u.succ().is_nonzero());
    }

    #[test]
    fn imax_cases() {
        let (u, v, z) = (p("u"), p("v"), Level::zero());
        assert!(imx(&u, &z).is_zero());
        assert!(imx(&u, &v.succ()).is_equiv(&mx(&u, &v.succ())));
        // imax u v ≤ max u v always, but not ≥.
        assert!(mx(&u, &v).is_geq(&imx(&u, &v)));
        assert!(!imx(&u, &v).is_geq(&mx(&u, &v)));
        // imax u u = u
        assert!(imx(&u, &u).is_equiv(&u));
        // imax u (imax v w) = imax (max u v) w
        let w = p("w");
        assert!(imx(&u, &imx(&v, &w)).is_equiv(&imx(&mx(&u, &v), &w)));
        // imax 0 v = v
        assert!(imx(&z, &v).is_equiv(&v));
        // v ≥ imax u v fails (u could be bigger, v nonzero)
        assert!(!v.is_geq(&imx(&u, &v)));
        // max 1 (imax u v) is not ≥ max u 1
        assert!(!mx(&Level::one(), &imx(&u, &v)).is_geq(&mx(&u, &Level::one())));
    }

    #[test]
    fn mvars_do_not_collide_with_params() {
        // A user parameter literally named `_mvar.1` is not the metavariable ?u.1.
        let m = Level::mvar(LMVarId(1));
        let fake = Level::param(Name::from("_mvar").num(1));
        assert!(!m.is_equiv(&fake));
        assert!(!fake.is_geq(&m));
        assert!(m.is_equiv(&m));
    }

    #[test]
    fn instantiate() {
        let u = p("u");
        let l = imx(&u, &p("v"));
        let r = l.instantiate(&[Name::from("v")], &[Level::zero()]);
        assert!(r.is_zero());
    }
}
