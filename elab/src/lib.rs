//! Elaborator: metavariables, higher-order pattern unification, implicit and instance arguments, typeclasses, coercions, match compilation, structural and well-founded recursion.
//!
//! This crate currently provides the core "Meta" layer (Lean's `Lean.Meta`),
//! working purely on kernel terms (`kernel::Expr` with `ExprKind::MVar`,
//! `kernel::Level` with `LevelKind::MVar`):
//! - [`mctx`]: the metavariable context (declarations, assignments, delayed
//!   assignments, postponed constraints, O(1) checkpoints, `instantiate_mvars`);
//! - [`lctx`]: local contexts;
//! - [`meta`]: the `Meta` context (local context management, fresh
//!   metavariables, `mk_lambda_fvars` / `mk_pi_fvars`, transparency);
//! - [`whnf`], [`infer`]: reduction and type inference with metavariables;
//! - [`defeq`], [`level`]: unification of terms and universe levels;
//! - [`check`]: re-checking finished terms with the kernel.

#![forbid(unsafe_code)]

pub mod check;
pub mod defeq;
pub mod error;
pub mod infer;
pub mod lctx;
pub mod level;
pub mod mctx;
pub mod meta;
pub mod util;
pub mod whnf;

pub use error::{MetaError, MetaResult};
pub use lctx::{LocalContext, LocalDecl};
pub use mctx::{Checkpoint, DelayedAssignment, MVarDecl, MVarKind, MetaCtx, PostponedEq, PostponedLevelEq};
pub use meta::{Meta, MetaConfig, Reducibility, ReducibilityStatus, Transparency};
