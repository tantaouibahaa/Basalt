//! Errors of the Meta layer.

use kernel::expr::MVarId;
use kernel::{Expr, FVarId, KernelError, Level, Name};
use std::fmt;

#[derive(Debug, Clone)]
pub enum MetaError {
    UnknownConstant(Name),
    UnknownFVar(FVarId),
    UnknownMVar(MVarId),
    LooseBVar(Expr),
    WrongNumLevels { name: Name, expected: usize, got: usize },
    FunctionExpected { expr: Expr, ty: Expr },
    TypeExpected { expr: Expr, ty: Expr },
    InvalidProj(Expr),
    InvalidLiteral(Expr),
    /// A metavariable whose context contains a local being abstracted
    /// could not be reverted (it belongs to an outer depth).
    RevertFailed(MVarId),
    /// Expected a local (free variable).
    NotALocal(Expr),
    /// A postponed constraint turned out to be false.
    UnificationFailed { lhs: Expr, rhs: Expr },
    /// Postponed unification constraints that could not be solved.
    Stuck(Vec<(Expr, Expr)>),
    /// Postponed universe constraints that could not be solved.
    StuckLevels(Vec<(Level, Level)>),
    /// A term still contains unassigned metavariables where a complete
    /// term was required.
    UnassignedMVars(Expr),
    /// The kernel rejected an elaborated term.
    Kernel(KernelError),
    /// The kernel inferred a type that is not defeq to the expected one.
    KernelTypeMismatch { term: Expr, expected: Expr, got: Expr },
    /// The elaborator's recursion budget (`depth.rs`) is exhausted: a
    /// resource limit, not a verdict.
    DeepRecursion,
}

pub type MetaResult<T> = Result<T, MetaError>;

impl From<KernelError> for MetaError {
    fn from(e: KernelError) -> MetaError {
        MetaError::Kernel(e)
    }
}

impl fmt::Display for MetaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use MetaError::*;
        match self {
            UnknownConstant(n) => write!(f, "unknown constant `{n}`"),
            UnknownFVar(x) => write!(f, "unknown free variable _fv{}", x.0),
            UnknownMVar(m) => write!(f, "unknown metavariable ?m.{}", m.0),
            LooseBVar(e) => write!(f, "loose bound variable in {e}"),
            WrongNumLevels { name, expected, got } => {
                write!(f, "`{name}` expects {expected} universe arguments, got {got}")
            }
            FunctionExpected { expr, ty } => write!(f, "function expected: {expr} : {ty}"),
            TypeExpected { expr, ty } => write!(f, "type expected: {expr} : {ty}"),
            InvalidProj(e) => write!(f, "invalid projection {e}"),
            InvalidLiteral(e) => write!(f, "unsupported literal {e}"),
            RevertFailed(m) => write!(f, "cannot revert locals of metavariable ?m.{} (outer depth)", m.0),
            NotALocal(e) => write!(f, "expected a local, got {e}"),
            UnificationFailed { lhs, rhs } => write!(f, "failed to unify {lhs} =?= {rhs}"),
            Stuck(cs) => {
                write!(f, "stuck unification constraints:")?;
                for (a, b) in cs {
                    write!(f, " [{a} =?= {b}]")?;
                }
                Ok(())
            }
            StuckLevels(cs) => {
                write!(f, "stuck universe constraints:")?;
                for (a, b) in cs {
                    write!(f, " [{a} =?= {b}]")?;
                }
                Ok(())
            }
            UnassignedMVars(e) => write!(f, "unassigned metavariables in {e}"),
            Kernel(e) => write!(f, "kernel: {e}"),
            KernelTypeMismatch { term, expected, got } => {
                write!(f, "kernel: {term} has type {got} but is expected to have type {expected}")
            }
            DeepRecursion => write!(f, "{}", crate::depth::limit_message()),
        }
    }
}

impl std::error::Error for MetaError {}
