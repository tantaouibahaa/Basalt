//! Tactic framework: the `TacticRunner` that the elaborator calls for
//! `by` blocks.
//!
//! * [`tacm`]: the tactic state (goals, save/restore, goal operations);
//! * [`core`]: the interpreter, combinators and basic tactics;
//! * [`cases`]: `cases`, `induction`, `rcases`/`obtain`, `subst`,
//!   `injection`, `contradiction`;
//! * [`rewrite`]: `rw` (`kabstract` + `Eq.mpr`);
//! * [`simp`]: the simplifier and `unfold`;
//! * [`info`]: opt-in goal states per tactic, for the goal view;
//! * [`decide`]: `decide` (kernel evaluation of a `Decidable` instance);
//! * [`linnorm`], [`omega`]: linear arithmetic over `Nat` with
//!   certificate-based proofs; [`omega_int`]: `Int` goals, translated to
//!   `Nat` when the `Int` library is loaded;
//! * [`stdlib`]: the standard library sources, embedded in the binary.
//!
//! Tactics are untrusted: they only assign goal metavariables, and the
//! resulting proof term is checked by the kernel when the declaration is
//! added (`Environment::add`).

#![forbid(unsafe_code)]

pub mod canon;
pub mod cases;
pub mod core;
pub mod decide;
pub mod info;
pub mod linnorm;
pub mod omega;
pub mod omega_int;
pub mod omega_solve;
pub mod raw;
pub mod ring;
pub mod rewrite;
pub mod simp;
pub mod stdlib;
pub mod tacm;

use elab::{EResult, Elab, ElabError, Frontend, TacticRunner};
use kernel::expr::MVarId;
use syntax::TacticSeq;

/// The tactic runner.
#[derive(Clone, Copy, Debug, Default)]
pub struct Runner;

impl TacticRunner for Runner {
    fn run(&self, el: &mut Elab<'_>, goal: MVarId, tactics: &TacticSeq) -> EResult<()> {
        let mut tm = tacm::TacM::new(el, vec![goal], tactics.span);
        let rec = info::before(&mut tm, tactics.span);
        let r = tm.eval_seq(tactics);
        tm.prune();
        if let Some(before) = rec {
            info::after(&mut tm, tactics.span, "by".to_string(), true, before, &r);
        }
        r?;
        if !tm.goals.is_empty() {
            let gs = tm.goals.clone();
            let s = tm.pp_goals(&gs);
            return Err(ElabError::new(tactics.span, format!("unsolved goals\n{s}")));
        }
        Ok(())
    }
}

/// A frontend that runs `by` blocks with this crate's tactics.
pub fn frontend() -> Frontend {
    Frontend::with_tactics(Box::new(Runner))
}
