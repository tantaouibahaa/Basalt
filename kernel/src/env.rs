//! Declarations, constants and the environment.
//!
//! The only way to put a constant into an [`Environment`] is
//! [`Environment::add`], which type-checks the declaration first. There is
//! no unchecked insertion API.

use crate::error::{KResult, KernelError};
use crate::expr::{Expr, ExprKind};
use crate::level::Level;
use crate::name::Name;
use crate::tc::TypeChecker;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// How eagerly a definition is unfolded by the conversion checker. Hints only
/// affect performance and completeness of the heuristics, never soundness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReducibilityHint {
    /// Never unfolded by lazy delta unless nothing else applies.
    Opaque,
    /// Always unfolded first.
    Abbrev,
    /// Unfolded by decreasing height. The kernel computes the height itself.
    Regular(u32),
}

/// What a user hands to the kernel.
#[derive(Clone, Debug)]
pub enum Declaration {
    Axiom { name: Name, lparams: Vec<Name>, ty: Expr },
    /// `hint = None` means "regular, height computed by the kernel".
    Definition { name: Name, lparams: Vec<Name>, ty: Expr, value: Expr, hint: Option<ReducibilityHint> },
    Theorem { name: Name, lparams: Vec<Name>, ty: Expr, value: Expr },
    /// Like a definition, but never unfolded: the value is only checked.
    Opaque { name: Name, lparams: Vec<Name>, ty: Expr, value: Expr },
    Inductive(InductiveDecl),
    /// Introduce the built-in quotient constants `Quot`, `Quot.mk`,
    /// `Quot.lift`, `Quot.ind`. Requires `Eq` with exactly Lean's shape.
    /// (`Quot.sound` is an ordinary axiom, declared by the library.)
    QuotInit,
}

impl Declaration {
    pub fn name(&self) -> Name {
        match self {
            Declaration::Axiom { name, .. }
            | Declaration::Definition { name, .. }
            | Declaration::Theorem { name, .. }
            | Declaration::Opaque { name, .. } => name.clone(),
            Declaration::Inductive(d) => d.types.first().map(|t| t.name.clone()).unwrap_or_else(Name::anon),
            Declaration::QuotInit => names::quot(),
        }
    }
}

/// A (possibly mutual) inductive declaration. All types share the level
/// parameters and the first `nparams` Pi-binders of their types.
#[derive(Clone, Debug)]
pub struct InductiveDecl {
    pub lparams: Vec<Name>,
    pub nparams: u32,
    pub types: Vec<InductiveType>,
}

#[derive(Clone, Debug)]
pub struct InductiveType {
    pub name: Name,
    pub ty: Expr,
    pub ctors: Vec<Constructor>,
}

#[derive(Clone, Debug)]
pub struct Constructor {
    pub name: Name,
    pub ty: Expr,
}

// ---------------------------------------------------------------------------
// Constants stored in the environment.

#[derive(Clone, Debug)]
pub struct ConstantVal {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
}

#[derive(Clone, Debug)]
pub struct InductiveVal {
    pub cval: ConstantVal,
    pub nparams: u32,
    pub nindices: u32,
    /// All types of the mutual block, in declaration order.
    pub all: Vec<Name>,
    pub ctors: Vec<Name>,
    pub is_rec: bool,
    /// Some constructor has a field of function type returning this family.
    pub is_reflexive: bool,
    /// Type lives in `Prop` for every universe assignment.
    pub is_prop: bool,
    /// Number of auxiliary types the kernel introduced to eliminate nested
    /// occurrences (`List I`) in the block; 0 for a non-nested block. The
    /// block has one auxiliary recursor (`I.rec_1`, ...) per auxiliary type.
    pub nnested: u32,
}

#[derive(Clone, Debug)]
pub struct ConstructorVal {
    pub cval: ConstantVal,
    pub induct: Name,
    /// Position among the constructors of `induct`.
    pub cidx: u32,
    pub nparams: u32,
    pub nfields: u32,
}

/// Iota rule: `rec params motives minors indices (ctor params fields) extra`
/// reduces to `rhs params motives minors fields extra`, where `rhs` is closed
/// and starts with `nparams + nmotives + nminors + nfields` lambdas.
#[derive(Clone, Debug)]
pub struct RecursorRule {
    pub ctor: Name,
    pub nfields: u32,
    pub rhs: Expr,
}

#[derive(Clone, Debug)]
pub struct RecursorVal {
    pub cval: ConstantVal,
    /// The mutual block this recursor eliminates.
    pub all: Vec<Name>,
    /// The inductive type whose values this recursor's major premise ranges
    /// over. For the auxiliary recursors of a nested block (`I.rec_1`, ...)
    /// this is the nested type `J` (e.g. `List`), not a type of the block:
    /// it is what Lean calls `get_major_induct`.
    pub induct: Name,
    pub nparams: u32,
    pub nindices: u32,
    pub nmotives: u32,
    pub nminors: u32,
    pub rules: Vec<RecursorRule>,
    /// K-like reduction (Prop, one constructor, zero fields): the major premise
    /// need not be a constructor application.
    pub k: bool,
}

impl RecursorVal {
    /// Index of the major premise among the recursor's arguments.
    pub fn major_idx(&self) -> u32 {
        self.nparams + self.nmotives + self.nminors + self.nindices
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Mk,
    Lift,
    Ind,
}

#[derive(Clone, Debug)]
pub enum ConstantInfo {
    Axiom(ConstantVal),
    Definition { cval: ConstantVal, value: Expr, hint: ReducibilityHint },
    Theorem { cval: ConstantVal, value: Expr },
    Opaque { cval: ConstantVal, value: Expr },
    Quot { cval: ConstantVal, kind: QuotKind },
    Inductive(InductiveVal),
    Constructor(ConstructorVal),
    Recursor(RecursorVal),
}

impl ConstantInfo {
    pub fn cval(&self) -> &ConstantVal {
        match self {
            ConstantInfo::Axiom(c) => c,
            ConstantInfo::Definition { cval, .. }
            | ConstantInfo::Theorem { cval, .. }
            | ConstantInfo::Opaque { cval, .. }
            | ConstantInfo::Quot { cval, .. } => cval,
            ConstantInfo::Inductive(v) => &v.cval,
            ConstantInfo::Constructor(v) => &v.cval,
            ConstantInfo::Recursor(v) => &v.cval,
        }
    }
    pub fn name(&self) -> &Name {
        &self.cval().name
    }
    pub fn lparams(&self) -> &[Name] {
        &self.cval().lparams
    }
    pub fn ty(&self) -> &Expr {
        &self.cval().ty
    }
    /// Value if delta-reduction may unfold this constant (definitions and
    /// theorems; never opaques or axioms).
    pub fn unfoldable_value(&self) -> Option<&Expr> {
        match self {
            ConstantInfo::Definition { value, .. } | ConstantInfo::Theorem { value, .. } => Some(value),
            _ => None,
        }
    }
    pub fn hint(&self) -> ReducibilityHint {
        match self {
            ConstantInfo::Definition { hint, .. } => *hint,
            _ => ReducibilityHint::Opaque,
        }
    }
}

// ---------------------------------------------------------------------------

/// Built-in features the kernel enables only after it has verified that
/// the relevant declarations have exactly the expected shape.
#[derive(Clone, Debug, Default)]
pub struct Extensions {
    /// `Nat`, `Nat.zero`, `Nat.succ` exist with the standard shape, so Nat
    /// literals may be typed and converted to constructors.
    pub nat: bool,
    /// `Bool`, `Bool.false`, `Bool.true` exist with the standard shape (a
    /// prerequisite of the Nat operations whose reference bodies use `Bool`).
    pub bool: bool,
    /// The quotient constants are present (reduction of `Quot.lift`/`Quot.ind`).
    pub quot: bool,
    /// Nat operations whose declarations matched the kernel's reference
    /// definitions and are therefore evaluated with big integers.
    pub nat_ops: Vec<crate::nat::NatOp>,
    /// `String` literals may be typed and expanded (see `string.rs`).
    pub string: bool,
}

impl Extensions {
    pub fn nat_op(&self, op: crate::nat::NatOp) -> bool {
        self.nat_ops.contains(&op)
    }
}

/// An environment: a map from names to checked constants. Environments are
/// layered so a large checked base can be frozen behind an `Arc` and
/// shared by many independent extensions (e.g. parallel proof attempts).
#[derive(Clone, Debug, Default)]
pub struct Environment {
    parent: Option<Arc<Environment>>,
    consts: FxHashMap<Name, Arc<ConstantInfo>>,
    ext: Extensions,
    /// Recursion-depth budget of the checkers this environment creates
    /// (`0` = `tc::DEFAULT_MAX_REC_DEPTH`).
    max_rec_depth: u32,
    /// Memory budget of the checkers this environment creates
    /// (`0` = `tc::DEFAULT_MAX_MEMORY`).
    max_memory: u64,
}

impl Environment {
    pub fn new() -> Environment {
        Environment::default()
    }

    /// A fresh layer on top of a frozen environment.
    pub fn extend(parent: Arc<Environment>) -> Environment {
        let ext = parent.ext.clone();
        let (max_rec_depth, max_memory) = (parent.max_rec_depth, parent.max_memory);
        Environment { parent: Some(parent), consts: FxHashMap::default(), ext, max_rec_depth, max_memory }
    }

    /// The recursion-depth budget of every type checker working on this
    /// environment. Exceeding it is `KernelError::DeepRecursion`. The
    /// default (`tc::DEFAULT_MAX_REC_DEPTH`) is safe on an 8 MiB stack;
    /// front ends that run the kernel on a bigger stack may raise it
    /// (roughly proportionally to the stack size).
    pub fn max_rec_depth(&self) -> u32 {
        if self.max_rec_depth == 0 { crate::tc::DEFAULT_MAX_REC_DEPTH } else { self.max_rec_depth }
    }

    pub fn set_max_rec_depth(&mut self, depth: u32) {
        self.max_rec_depth = depth.max(1);
    }

    /// The memory budget, in units, of every type checker working on this
    /// environment (DESIGN.md §7a). Exceeding it is `KernelError::MemoryLimit`.
    pub fn max_memory(&self) -> u64 {
        if self.max_memory == 0 { crate::tc::DEFAULT_MAX_MEMORY } else { self.max_memory }
    }

    pub fn set_max_memory(&mut self, units: u64) {
        self.max_memory = units.max(1);
    }

    pub fn freeze(self) -> Arc<Environment> {
        Arc::new(self)
    }

    pub fn get(&self, n: &Name) -> Option<&ConstantInfo> {
        let mut env = self;
        loop {
            if let Some(c) = env.consts.get(n) {
                return Some(c);
            }
            env = env.parent.as_deref()?;
        }
    }

    /// `Some` if `n` is an inductive type with one constructor, no indices,
    /// not recursive and not part of a mutual block ("structure-like":
    /// eligible for projections, structure eta and unit-like conversion).
    pub fn structure_like(&self, n: &Name) -> Option<&InductiveVal> {
        match self.get(n) {
            Some(ConstantInfo::Inductive(iv)) if iv.ctors.len() == 1 && iv.nindices == 0 && !iv.is_rec && iv.all.len() == 1 => {
                Some(iv)
            }
            _ => None,
        }
    }

    pub fn contains(&self, n: &Name) -> bool {
        self.get(n).is_some()
    }

    pub fn extensions(&self) -> &Extensions {
        &self.ext
    }

    /// Number of constants (all layers).
    pub fn len(&self) -> usize {
        self.consts.len() + self.parent.as_ref().map_or(0, |p| p.len())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Constants of this layer and its ancestors, in no particular order.
    pub fn constants(&self) -> Vec<&ConstantInfo> {
        let mut out: Vec<&ConstantInfo> = Vec::new();
        let mut env = Some(self);
        while let Some(e) = env {
            out.extend(e.consts.values().map(|c| &**c));
            env = e.parent.as_deref();
        }
        out
    }

    /// Insert a constant that has already been checked. Crate-private: every
    /// public path goes through `add`.
    pub(crate) fn insert(&mut self, c: ConstantInfo) -> KResult<()> {
        let n = c.name().clone();
        if self.contains(&n) {
            return Err(KernelError::AlreadyDeclared(n));
        }
        self.consts.insert(n, Arc::new(c));
        Ok(())
    }

    /// Type-check `decl` and add the resulting constant(s).
    pub fn add(&mut self, decl: Declaration) -> KResult<()> {
        match decl {
            Declaration::Axiom { name, lparams, ty } => {
                self.check_header(&name, &lparams, &ty)?;
                self.insert(ConstantInfo::Axiom(ConstantVal { name, lparams, ty }))
            }
            Declaration::Definition { name, lparams, ty, value, hint } => {
                self.check_header(&name, &lparams, &ty)?;
                self.check_value(&name, &lparams, &ty, &value)?;
                let hint = match hint {
                    Some(ReducibilityHint::Opaque) => ReducibilityHint::Opaque,
                    Some(ReducibilityHint::Abbrev) => ReducibilityHint::Abbrev,
                    _ => ReducibilityHint::Regular(self.height_of(&value) + 1),
                };
                let op = self.matching_nat_op(&name, &lparams, &ty, &value);
                self.insert(ConstantInfo::Definition { cval: ConstantVal { name, lparams, ty }, value, hint })?;
                if let Some(op) = op {
                    self.ext.nat_ops.push(op);
                }
                self.update_extensions();
                Ok(())
            }
            Declaration::Theorem { name, lparams, ty, value } => {
                self.check_header(&name, &lparams, &ty)?;
                {
                    let mut tc = TypeChecker::new(self, &lparams);
                    if !tc.is_prop(&ty)? {
                        return Err(KernelError::TheoremNotProp(name));
                    }
                }
                self.check_value(&name, &lparams, &ty, &value)?;
                self.insert(ConstantInfo::Theorem { cval: ConstantVal { name, lparams, ty }, value })
            }
            Declaration::Opaque { name, lparams, ty, value } => {
                self.check_header(&name, &lparams, &ty)?;
                self.check_value(&name, &lparams, &ty, &value)?;
                self.insert(ConstantInfo::Opaque { cval: ConstantVal { name, lparams, ty }, value })
            }
            Declaration::Inductive(d) => {
                // Checked against a frozen, shared copy of `self` (moved, not
                // cloned) that the inductive checker layers on.
                let base = Arc::new(std::mem::take(self));
                let r = crate::inductive::check_inductive(&base, &d);
                *self = Arc::try_unwrap(base).unwrap_or_else(|a| (*a).clone());
                let consts = r?;
                for c in consts {
                    self.insert(c)?;
                }
                self.update_extensions();
                Ok(())
            }
            Declaration::QuotInit => {
                let consts = crate::quot::quot_constants(self)?;
                for c in consts {
                    self.insert(c)?;
                }
                self.ext.quot = true;
                Ok(())
            }
        }
    }

    /// Name fresh, level params distinct, type closed and a type.
    pub(crate) fn check_header(&self, name: &Name, lparams: &[Name], ty: &Expr) -> KResult<()> {
        if self.contains(name) {
            return Err(KernelError::AlreadyDeclared(name.clone()));
        }
        check_lparams(lparams)?;
        check_closed(name, ty)?;
        let mut tc = TypeChecker::new(self, lparams);
        tc.ensure_type(ty)?;
        Ok(())
    }

    fn check_value(&self, name: &Name, lparams: &[Name], ty: &Expr, value: &Expr) -> KResult<()> {
        check_closed(name, value)?;
        let mut tc = TypeChecker::new(self, lparams);
        let vty = tc.infer(value)?;
        if !tc.is_def_eq(&vty, ty)? {
            return Err(KernelError::DeclTypeMismatch { name: name.clone(), expected: ty.clone(), got: vty });
        }
        Ok(())
    }

    /// Maximum definitional height of definitions referenced by `e`.
    fn height_of(&self, e: &Expr) -> u32 {
        let mut h = 0;
        e.for_each(&mut |s, _| {
            if let ExprKind::Const(n, _) = s.kind()
                && let Some(ConstantInfo::Definition { hint: ReducibilityHint::Regular(k), .. }) = self.get(n)
            {
                h = h.max(*k);
            }
            true
        });
        h
    }

    /// The Nat operation this (already checked) definition implements, if it
    /// is exactly the kernel's reference definition and its dependencies
    /// are accelerated.
    fn matching_nat_op(&self, name: &Name, lparams: &[Name], ty: &Expr, value: &Expr) -> Option<crate::nat::NatOp> {
        let op = crate::nat::NatOp::from_name(name)?;
        let ok = self.ext.nat
            && (!op.needs_bool() || self.ext.bool)
            && lparams.is_empty()
            && !self.ext.nat_op(op)
            && op.deps().iter().all(|d| self.ext.nat_op(*d))
            && *ty == op.ref_type()
            && *value == op.ref_value();
        ok.then_some(op)
    }

    /// Enable built-in extensions whose prerequisites are now present.
    fn update_extensions(&mut self) {
        if !self.ext.nat && nat_shape_ok(self) {
            self.ext.nat = true;
        }
        if !self.ext.bool && bool_shape_ok(self) {
            self.ext.bool = true;
        }
        if !self.ext.string && crate::string::string_shape_ok(self) {
            self.ext.string = true;
        }
    }
}

pub(crate) fn check_lparams(lparams: &[Name]) -> KResult<()> {
    for (i, p) in lparams.iter().enumerate() {
        if lparams[..i].contains(p) {
            return Err(KernelError::DuplicateLevelParam(p.clone()));
        }
    }
    Ok(())
}

pub(crate) fn check_closed(name: &Name, e: &Expr) -> KResult<()> {
    if e.has_loose_bvars() || e.has_fvar() {
        return Err(KernelError::NotClosed(name.clone()));
    }
    if e.has_mvar() {
        return Err(KernelError::HasMetavariable(e.clone()));
    }
    Ok(())
}

/// Names the kernel refers to. Each is built once per thread (the hot paths
/// compare against them constantly).
pub mod names {
    use crate::name::Name;
    macro_rules! cached_names {
        ($($f:ident => $s:literal),* $(,)?) => {
            $(
                pub fn $f() -> Name {
                    thread_local! { static N: Name = Name::from($s); }
                    N.with(|n| n.clone())
                }
            )*
        };
    }
    cached_names! {
        nat => "Nat",
        nat_zero => "Nat.zero",
        nat_succ => "Nat.succ",
        bool => "Bool",
        bool_false => "Bool.false",
        bool_true => "Bool.true",
        bool_rec => "Bool.rec",
        eq => "Eq",
        eq_refl => "Eq.refl",
        string => "String",
        string_mk => "String.mk",
        quot => "Quot",
        quot_mk => "Quot.mk",
        quot_lift => "Quot.lift",
        quot_ind => "Quot.ind",
    }
}

/// `Nat : Type`, `Nat.zero : Nat`, `Nat.succ : Nat → Nat`, no params, no
/// level params, exactly those two constructors in that order.
fn nat_shape_ok(env: &Environment) -> bool {
    let nat = Expr::cnst(names::nat(), Vec::<Level>::new());
    let Some(ConstantInfo::Inductive(iv)) = env.get(&names::nat()) else { return false };
    let ok_ind = iv.cval.lparams.is_empty()
        && iv.nparams == 0
        && iv.nindices == 0
        && iv.all.len() == 1
        && iv.cval.ty == Expr::sort(Level::one())
        && iv.ctors == [names::nat_zero(), names::nat_succ()];
    if !ok_ind {
        return false;
    }
    let zero_ok = matches!(env.get(&names::nat_zero()), Some(ConstantInfo::Constructor(c)) if c.cval.ty == nat);
    let succ_ok = matches!(env.get(&names::nat_succ()), Some(ConstantInfo::Constructor(c)) if c.cval.ty == Expr::arrow(nat.clone(), nat.clone()));
    zero_ok && succ_ok
}

/// `Bool : Type`, `Bool.false : Bool`, `Bool.true : Bool`, no params, no
/// level params, exactly those two constructors in that order (Lean's
/// order: `Bool.rec`'s first minor premise is the `false` case).
/// **[soundness]** The reference bodies of the Nat operations use `Bool.rec`
/// as `if`; with any other shape they are not accelerated.
fn bool_shape_ok(env: &Environment) -> bool {
    let b = Expr::cnst(names::bool(), Vec::<Level>::new());
    let Some(ConstantInfo::Inductive(iv)) = env.get(&names::bool()) else { return false };
    let ok_ind = iv.cval.lparams.is_empty()
        && iv.nparams == 0
        && iv.nindices == 0
        && iv.all.len() == 1
        && iv.nnested == 0
        && iv.cval.ty == Expr::sort(Level::one())
        && iv.ctors == [names::bool_false(), names::bool_true()];
    ok_ind
        && [names::bool_false(), names::bool_true()]
            .iter()
            .all(|c| matches!(env.get(c), Some(ConstantInfo::Constructor(cv)) if cv.cval.ty == b && cv.nfields == 0))
}
