//! Kernel errors. The kernel never panics on bad input: every rejection is
//! one of these values. `code()` is a stable identifier used by tests.

use crate::expr::Expr;
use crate::name::Name;
use std::fmt;

#[derive(Debug, Clone)]
pub enum KernelError {
    AlreadyDeclared(Name),
    UnknownConstant(Name),
    DuplicateLevelParam(Name),
    UndeclaredLevelParam(Name),
    WrongNumLevels { name: Name, expected: usize, got: usize },
    /// A declaration's type or value has loose bound variables or free variables.
    NotClosed(Name),
    LooseBVar(Expr),
    /// Metavariables are elaborator-only and never accepted by the kernel.
    HasMetavariable(Expr),
    UnknownFVar(Expr),
    TypeExpected { expr: Expr, ty: Expr },
    FunctionExpected { expr: Expr, ty: Expr },
    AppTypeMismatch { app: Expr, expected: Expr, got: Expr },
    LetTypeMismatch { expected: Expr, got: Expr },
    DeclTypeMismatch { name: Name, expected: Expr, got: Expr },
    TheoremNotProp(Name),
    InvalidProj(Expr),
    InvalidLiteral(String),
    /// Inductive declaration problems.
    InvalidInductive { name: Name, msg: String },
    NonPositive { ctor: Name, msg: String },
    UniverseTooBig { ctor: Name, msg: String },
    BadConstructor { ctor: Name, msg: String },
    /// Reserved names / environment shape (e.g. Quot already initialized).
    InvalidDecl { name: Name, msg: String },
    /// A resource limit was hit: the checker's recursion-depth budget, or a
    /// universe level nested deeper than `level::MAX_DEPTH`. This is not a
    /// verdict about the declaration (it may be well-typed); the kernel
    /// refuses it instead of exhausting the native stack.
    DeepRecursion(String),
    /// A resource limit on memory: the checker's memory budget, or a Nat
    /// literal that would exceed `nat::MAX_BITS` (DESIGN.md §7a). Like
    /// `DeepRecursion`, not a verdict.
    MemoryLimit(String),
}

pub type KResult<T> = Result<T, KernelError>;

impl KernelError {
    pub fn code(&self) -> &'static str {
        use KernelError::*;
        match self {
            AlreadyDeclared(_) => "AlreadyDeclared",
            UnknownConstant(_) => "UnknownConstant",
            DuplicateLevelParam(_) => "DuplicateLevelParam",
            UndeclaredLevelParam(_) => "UndeclaredLevelParam",
            WrongNumLevels { .. } => "WrongNumLevels",
            NotClosed(_) => "NotClosed",
            LooseBVar(_) => "LooseBVar",
            HasMetavariable(_) => "HasMetavariable",
            UnknownFVar(_) => "UnknownFVar",
            TypeExpected { .. } => "TypeExpected",
            FunctionExpected { .. } => "FunctionExpected",
            AppTypeMismatch { .. } => "AppTypeMismatch",
            LetTypeMismatch { .. } => "LetTypeMismatch",
            DeclTypeMismatch { .. } => "DeclTypeMismatch",
            TheoremNotProp(_) => "TheoremNotProp",
            InvalidProj(_) => "InvalidProj",
            InvalidLiteral(_) => "InvalidLiteral",
            InvalidInductive { .. } => "InvalidInductive",
            NonPositive { .. } => "NonPositive",
            UniverseTooBig { .. } => "UniverseTooBig",
            BadConstructor { .. } => "BadConstructor",
            InvalidDecl { .. } => "InvalidDecl",
            DeepRecursion(_) => "DeepRecursion",
            MemoryLimit(_) => "MemoryLimit",
        }
    }

    /// A resource limit, not a judgment about the input (see `DeepRecursion`
    /// and `MemoryLimit`).
    pub fn is_resource(&self) -> bool {
        matches!(self, KernelError::DeepRecursion(_) | KernelError::MemoryLimit(_))
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use KernelError::*;
        write!(f, "{}: ", self.code())?;
        match self {
            AlreadyDeclared(n) => write!(f, "`{n}` is already declared"),
            UnknownConstant(n) => write!(f, "unknown constant `{n}`"),
            DuplicateLevelParam(n) => write!(f, "duplicate universe parameter `{n}`"),
            UndeclaredLevelParam(n) => write!(f, "undeclared universe parameter `{n}`"),
            WrongNumLevels { name, expected, got } => {
                write!(f, "`{name}` expects {expected} universe arguments, got {got}")
            }
            NotClosed(n) => write!(f, "declaration `{n}` is not closed"),
            LooseBVar(e) => write!(f, "loose bound variable in {e}"),
            HasMetavariable(e) => write!(f, "metavariable in {e}"),
            UnknownFVar(e) => write!(f, "unknown free variable {e}"),
            TypeExpected { expr, ty } => write!(f, "type expected: {expr} has type {ty}"),
            FunctionExpected { expr, ty } => write!(f, "function expected: {expr} has type {ty}"),
            AppTypeMismatch { app, expected, got } => {
                write!(f, "application type mismatch in {app}: argument expected {expected}, got {got}")
            }
            LetTypeMismatch { expected, got } => write!(f, "let value expected {expected}, got {got}"),
            DeclTypeMismatch { name, expected, got } => {
                write!(f, "`{name}`: value has type {got} but is declared with type {expected}")
            }
            TheoremNotProp(n) => write!(f, "theorem `{n}`: type is not a proposition"),
            InvalidProj(e) => write!(f, "invalid projection {e}"),
            InvalidLiteral(m) => write!(f, "{m}"),
            InvalidInductive { name, msg } => write!(f, "inductive `{name}`: {msg}"),
            NonPositive { ctor, msg } => write!(f, "constructor `{ctor}`: non-positive occurrence: {msg}"),
            UniverseTooBig { ctor, msg } => write!(f, "constructor `{ctor}`: universe too big: {msg}"),
            BadConstructor { ctor, msg } => write!(f, "constructor `{ctor}`: {msg}"),
            InvalidDecl { name, msg } => write!(f, "`{name}`: {msg}"),
            DeepRecursion(m) | MemoryLimit(m) => write!(f, "resource limit: {m}"),
        }
    }
}

impl std::error::Error for KernelError {}
