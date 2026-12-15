//! Validation of the ARM64 model against QEMU at the scale of PHASE2.md
//! milestone 2.1 (10^5 random executions per opcode).
//!
//! * [`model`] loads the Lean model (`arm64/model/`) through the kernel;
//! * [`term`] turns a test vector (`arm64/VECTORS.md`) into the kernel
//!   term `Arm64.runVector v` (or `runFpVector`);
//! * [`check`] evaluates it with `basalt-eval` (the fast path) or the
//!   kernel's own `TypeChecker::whnf` (the cross-check).
//!
//! See `arm64/VECTORS.md` §10 for the run and its trust argument.

pub mod check;
pub mod full;
pub mod model;
pub mod term;
