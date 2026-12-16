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
//! - [`check`]: re-checking finished terms with the kernel;
//! - [`depth`]: the recursion budget that keeps deep reductions off the
//!   native stack.
//!
//! On top of it, the front end (Lean's `Lean.Elab`) turns the `syntax`
//! crate's AST into kernel declarations:
//! - [`term`], [`app`], [`binders`]: term elaboration with expected types,
//!   implicit arguments, postponement and field notation; string and
//!   character literals, `Σ` types and `if let` are elaborated there too,
//!   and `do` notation in `do_notation`;
//! - [`matcher`], [`structural`]: pattern matching compiled to recursors
//!   and structural recursion through the recursors' induction hypotheses;
//! - [`instance`]: instance resolution;
//! - [`synth`]: synthesis of pending metavariables;
//! - [`command`], [`inductive`]: commands, definitions, inductive types and
//!   structures; [`command::Frontend`] is the entry point;
//! - [`tactic_hook`]: the interface a tactic framework implements;
//! - [`info`]: opt-in recording of what identifiers resolved to, for
//!   editor tooling.

#![forbid(unsafe_code)]

pub mod app;
pub mod binders;
pub mod brecon;
pub mod check;
pub mod command;
pub mod defeq;
pub mod depth;
pub mod diag;
mod do_notation;
pub mod error;
pub mod inductive;
pub mod infer;
pub mod info;
pub mod instance;
pub mod lctx;
pub mod level;
pub mod matcher;
pub mod mutual;
pub mod mutual_wf;
mod mutual_block;
pub mod mctx;
pub mod meta;
pub mod pp;
pub mod state;
pub mod structural;
pub mod subst;
pub mod synth;
pub mod tactic_hook;
pub mod term;
pub mod util;
pub mod wf;
pub mod whnf;

pub use error::{MetaError, MetaResult};
pub use lctx::{LocalContext, LocalDecl};
pub use mctx::{Checkpoint, DelayedAssignment, MVarDecl, MVarKind, MetaCtx, PostponedEq, PostponedLevelEq};
pub use meta::{Meta, MetaConfig, Reducibility, ReducibilityStatus, Transparency};
pub use command::Frontend;
pub use diag::{EResult, ElabError, Message, Severity};
pub use state::State;
pub use tactic_hook::TacticRunner;
pub use term::{Elab, ElabSnapshot, Origin};
