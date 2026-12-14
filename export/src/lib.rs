//! Stable textual export format for environments, replayable by any checker
//! (see `EXPORT.md` at the repository root, which is normative).
//!
//! * [`write`] / [`write_parts`]: the canonical exporter (§10).
//! * [`read`]: the strict reader (§2–§6, §9.2). It never panics.
//! * [`replay`]: read, check every declaration in a fresh kernel
//!   environment, compare the `EXPECTED` section and classify axioms (§8–§10).

#![forbid(unsafe_code)]

mod read;
mod replay;
mod syntax;
mod write;

pub use read::{
    Export, ExpectedConst, MAJOR, MAX_EXPR_DEPTH, MAX_LEVEL_DEPTH, MAX_NAME_DEPTH, MINOR, ReadError, ReadErrorKind,
    read, read_bytes, read_partial,
};
pub use replay::{
    AxiomUse, Mismatch, Options, Outcome, Verdict, is_standard_axiom, replay, replay_bytes, replay_with,
};
pub use syntax::{escape, unescape};
pub use write::{WriteError, expected_constants, try_write, write, write_parts};
