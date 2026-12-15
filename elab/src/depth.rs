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
    /// Nesting of open Nat evaluations ([`enter_open_nat`]).
    static OPEN_NAT_NESTING: Cell<u32> = const { Cell::new(0) };
    /// The depth the hubs may not reach during an open Nat evaluation
    /// (0: none is running).
    static OPEN_NAT_LIMIT: Cell<u32> = const { Cell::new(0) };
    /// A hub refused because of `OPEN_NAT_LIMIT`; the open evaluation is
    /// being abandoned.
    static OPEN_NAT_ABORTING: Cell<bool> = const { Cell::new(false) };
    /// Open Nat evaluations since the outermost hub was entered.
    static OPEN_NAT_WORK: Cell<u32> = const { Cell::new(0) };
    static SOFT_TRIPS: Cell<u64> = const { Cell::new(0) };
    static OPEN_NAT_EVALS: Cell<u64> = const { Cell::new(0) };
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
            OPEN_NAT_WORK.with(|w| w.set(0));
        }
    }
}

/// Enter a recursive hub: `None` (and one more trip) once the budget of
/// the current thread is exhausted, and from then on until the outermost
/// hub has returned.
#[inline]
pub(crate) fn enter() -> Option<DepthGuard> {
    let d = DEPTH.with(Cell::get);
    let open_limit = OPEN_NAT_LIMIT.with(Cell::get).min(MAX_DEPTH.with(Cell::get));
    if open_limit != 0 && (d >= open_limit || OPEN_NAT_ABORTING.with(Cell::get)) && !ABORTING.with(Cell::get) {
        // Only the open Nat evaluation is abandoned (`enter_open_nat`).
        SOFT_TRIPS.with(|t| t.set(t.get() + 1));
        OPEN_NAT_ABORTING.with(|a| a.set(true));
        return None;
    }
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

/// How much deeper than where the outermost open Nat evaluation started
/// the evaluation of its arguments may go (see [`enter_open_nat`]).
pub const OPEN_NAT_MAX_DEPTH: u32 = 1024;
/// Most open Nat evaluations in one outermost operation.
pub const OPEN_NAT_MAX_WORK: u32 = 4096;

/// Held while the arguments of an accelerated Nat operation that mentions
/// free variables (or metavariables) are put in weak head normal form.
pub(crate) struct OpenNatGuard(());

impl Drop for OpenNatGuard {
    fn drop(&mut self) {
        let n = OPEN_NAT_NESTING.with(|n| {
            n.set(n.get() - 1);
            n.get()
        });
        if n == 0 {
            OPEN_NAT_LIMIT.with(|l| l.set(0));
            OPEN_NAT_ABORTING.with(|a| a.set(false));
        }
    }
}

/// Start evaluating an open application of an accelerated Nat operation
/// (`whnf.rs`, `reduce_nat`): `None` while an open evaluation is being
/// abandoned or once the operation has done [`OPEN_NAT_MAX_WORK`] of them.
///
/// Why a budget of its own: the arguments of an open application need not
/// reduce to numerals, and putting them in weak head normal form can be
/// deep where the old behaviour (unfold the operation, get stuck on the
/// local) was shallow: `va - 274877906944` peels the literal one `Nat.pred`
/// at a time, and `y * 1000000` unfolds into `y * 999999 + y`, whose first
/// argument is again an open application, once per unit. The general
/// budget would stop that only by aborting the whole command. So while the
/// outermost open evaluation runs, the hubs ([`enter`]) refuse to go more
/// than [`OPEN_NAT_MAX_DEPTH`] deeper than where it started; after such a
/// refusal every hub refuses until it returns (as after an ordinary
/// refusal, so that one failed attempt costs one descent), it reports
/// failure ([`open_nat_aborting`]), and the caller falls back to ordinary
/// unfolding, as before open applications were evaluated. Such refusals
/// are counted by [`soft_trips`], not [`trips`]: they abort nothing but the
/// open evaluation. Results computed after one are not cached.
#[inline]
pub(crate) fn enter_open_nat() -> Option<OpenNatGuard> {
    if OPEN_NAT_ABORTING.with(Cell::get) {
        return None;
    }
    let w = OPEN_NAT_WORK.with(Cell::get);
    if w >= OPEN_NAT_MAX_WORK {
        SOFT_TRIPS.with(|t| t.set(t.get() + 1));
        return None;
    }
    OPEN_NAT_WORK.with(|c| c.set(w + 1));
    let n = OPEN_NAT_NESTING.with(Cell::get);
    if n == 0 {
        let d = DEPTH.with(Cell::get);
        OPEN_NAT_LIMIT.with(|l| l.set(d.saturating_add(OPEN_NAT_MAX_DEPTH)));
    }
    OPEN_NAT_NESTING.with(|c| c.set(n + 1));
    Some(OpenNatGuard(()))
}

/// Is the current open Nat evaluation being abandoned (its depth budget
/// ran out)? Its result must then be ignored.
pub(crate) fn open_nat_aborting() -> bool {
    OPEN_NAT_ABORTING.with(Cell::get)
}

/// Count one open Nat application evaluated to a numeral.
pub(crate) fn count_open_nat_eval() {
    OPEN_NAT_EVALS.with(|c| c.set(c.get() + 1));
}

/// How many open Nat applications this thread evaluated (monotone). The
/// kernels do not evaluate them (DESIGN.md §9a): a proof found with their
/// help may be one the kernels can only check by unary reduction, so the
/// tactics that can also prove the goal another way (`decide`, `rfl`,
/// `cases` on literals) compare this count before and after.
pub fn open_nat_evals() -> u64 {
    OPEN_NAT_EVALS.with(Cell::get)
}

/// How many times a hub refused because of the budget of open Nat
/// evaluation, or that evaluation was refused (monotone). Results computed
/// after such a refusal are not cached.
pub fn soft_trips() -> u64 {
    SOFT_TRIPS.with(Cell::get)
}

/// The message of a resource-limit error.
pub fn limit_message() -> String {
    format!("resource limit: elaborator recursion depth exceeds {}", max_rec_depth())
}
