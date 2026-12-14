//! The hook through which a tactic framework solves `by …` blocks.
//!
//! The elaborator turns `by tacs` into a synthetic-opaque metavariable
//! `?g : T` (unification never assigns it) and records the block. After
//! everything else in the declaration has been elaborated and unified (as
//! Lean does: tactic blocks run last, so their goals are as instantiated
//! as possible), each recorded block is handed to the [`TacticRunner`], if
//! one is installed, together with the goal. The runner sees the goal's
//! local context through `elab.meta.mctx.decl(goal)`, may elaborate terms
//! with the full term elaborator, create new goals, and must assign `goal`
//! (with `elab.meta.mctx.assign`) or return an error. Without a runner the
//! block is reported as "tactics not implemented".

use crate::diag::EResult;
use crate::term::Elab;
use kernel::expr::MVarId;
use syntax::TacticSeq;

pub trait TacticRunner {
    /// Solve `goal` (a synthetic-opaque metavariable whose declaration
    /// holds the goal type and local context) by running `tactics`.
    fn run(&self, elab: &mut Elab<'_>, goal: MVarId, tactics: &TacticSeq) -> EResult<()>;
}
