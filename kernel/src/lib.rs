//! The trusted kernel: a Calculus of Inductive Constructions close to Lean 4's.
//!
//! Everything a declaration needs in order to be accepted is checked here;
//! nothing outside this crate can add a constant to an [`env::Environment`]
//! without going through [`env::Environment::add`]. See `DESIGN.md` at the
//! repository root for the design and the soundness argument for each choice.

#![forbid(unsafe_code)]

pub mod env;
pub mod error;
pub mod expr;
pub mod inductive;
pub mod level;
pub mod name;
pub mod nat;
pub mod quot;
pub mod string;
pub mod tc;

pub use env::{Constructor, Declaration, Environment, InductiveDecl, InductiveType};
pub use error::{KResult, KernelError};
pub use expr::{BinderInfo, Expr, ExprKind, FVarId, Literal};
pub use level::Level;
pub use name::Name;
pub use tc::TypeChecker;
