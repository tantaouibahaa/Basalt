//! The elaborator's recursion budget.
//!
//! Every recursion cycle of the Meta layer goes through one of its hubs:
//! `whnf`, `whnf_core`, `infer_type` and `def_eq`. Each entry counts
//! against a per-thread budget (the native stack is per thread, and a
//! tactic may build a second `Meta` while the first is deep, so the count
//! is per thread rather than per `Meta`). The budget is a count, not a
//! stack measurement, so outcomes are deterministic across builds.
//!
//! When the budget is exhausted the hub gives up instead of recursing:
//! `whnf` and `whnf_core` return their argument unreduced (zero reduction
//! steps, which is still a correct, if incomplete, answer), and
//! `infer_type` and `def_eq` fail with [`MetaError::DeepRecursion`]. Each
//! refusal is counted ([`trips`]).
//!
//! **Abort to the outermost call.** After a refusal every hub refuses at
//! once, until the outermost hub has returned (the depth is back to 0).
//! Otherwise each frame of a deep reduction would, on getting an unreduced
//! answer back, try its other options, each of which goes down to the limit
//! again: the time would grow with the number of frames on the stack times
//! the cost of a descent. This way an operation that hits the limit costs
//! one descent, as a resource error in the kernel does, and the next
//! operation of the elaborator starts with the full budget. The one
//! exception mirrors the kernel: unification's same-head shortcut in lazy
//! delta (compare the arguments before unfolding) falls back to unfolding
//! when the argument comparison runs out of depth ([`resume`]).
//!
//! A partial answer only makes elaboration less complete, never unsound,
//! since the kernel re-checks every declaration; but an error after a
//! refusal may be caused by it, so the front end adds a resource-limit
//! error to a command that failed after a refusal, and results computed
//! after a refusal are not cached.
//!
//! [`MetaError::DeepRecursion`]: crate::MetaError::DeepRecursion

use std::cell::Cell;

/// Default budget. The elaborator runs on 256 MiB stacks (the CLI, the
/// LSP workers and the test harness). Measured over the whole test suite
/// in release builds: stack use is at most ~0.5 KiB per unit, so the
/// default needs about 10 MiB (100 MiB even at ten times that), and no
/// test goes deeper than 3000 units (the pt-os vector proofs). Unoptimized
/// builds use more per unit: run them on a big stack or lower the budget
/// with [`set_max_rec_depth`].
pub const DEFAULT_MAX_REC_DEPTH: u32 = 20_000;

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
    static MAX_DEPTH: Cell<u32> = const { Cell::new(DEFAULT_MAX_REC_DEPTH) };
    static TRIPS: Cell<u64> = const { Cell::new(0) };
    /// A hub refused since the outermost hub was entered.
    static ABORTING: Cell<bool> = const { Cell::new(false) };
}

/// Held while inside a hub; leaving the hub (also by unwinding) gives the
/// unit back.
pub(crate) struct DepthGuard(());

impl Drop for DepthGuard {
    fn drop(&mut self) {
        let d = DEPTH.with(|d| {
            d.set(d.get() - 1);
            d.get()
        });
        if d == 0 {
            ABORTING.with(|a| a.set(false));
        }
    }
}

/// Enter a recursive hub: `None` (and one more trip) once the budget of
/// the current thread is exhausted, and from then on until the outermost
/// hub has returned.
#[inline]
pub(crate) fn enter() -> Option<DepthGuard> {
    let d = DEPTH.with(Cell::get);
    if d >= MAX_DEPTH.with(Cell::get) || ABORTING.with(Cell::get) {
        TRIPS.with(|t| t.set(t.get() + 1));
        ABORTING.with(|a| a.set(true));
        return None;
    }
    DEPTH.with(|c| c.set(d + 1));
    Some(DepthGuard(()))
}

/// Is the current operation being aborted (a hub refused and the
/// outermost hub has not returned yet)?
pub(crate) fn aborting() -> bool {
    ABORTING.with(Cell::get)
}

/// Stop aborting: for a caller that discards the result of a
/// sub-computation that ran out of depth and has a complete fallback for
/// it, and was not itself aborting before it (see `defeq.rs`, same-head
/// argument comparison in lazy delta). The refusals inside the discarded
/// computation are forgotten (`trips` goes back to `trips_before`, its
/// value when the sub-computation started): they cannot have affected the
/// caller's result. The fallback then runs with the budget left at the
/// caller's depth.
pub(crate) fn resume(trips_before: u64) {
    ABORTING.with(|a| a.set(false));
    TRIPS.with(|t| t.set(trips_before));
}

/// How many times a hub of this thread refused to go deeper (monotone,
/// except that [`resume`] forgets the refusals of a discarded computation).
pub fn trips() -> u64 {
    TRIPS.with(Cell::get)
}

/// The budget of the current thread.
pub fn max_rec_depth() -> u32 {
    MAX_DEPTH.with(Cell::get)
}

/// Set the budget of the current thread (at least 1).
pub fn set_max_rec_depth(n: u32) {
    MAX_DEPTH.with(|m| m.set(n.max(1)));
}

/// The message of a resource-limit error.
pub fn limit_message() -> String {
    format!("resource limit: elaborator recursion depth exceeds {}", max_rec_depth())
}
