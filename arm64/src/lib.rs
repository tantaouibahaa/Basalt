//! Formal semantics of the ARM64 subset used by pt-os, and the test oracle
//! that validates it.
//!
//! The oracle side (this crate's Rust code) is test tooling, not part of the
//! trusted base: [`encode`] and [`cases`] produce test cases, [`native`] and
//! [`qemu`] run them natively (EL0) or under QEMU (EL1), [`vectors`] reads
//! and writes the recorded results (see `VECTORS.md`), and [`refsim`] is an
//! independent reference interpreter the recorded vectors are checked
//! against.

#![forbid(unsafe_code)]

pub mod cases;
pub mod encode;
pub mod frame;
pub mod native;
pub mod oracle;
pub mod qemu;
pub mod record;
pub mod refsim;
pub mod sys;
pub mod tools;
pub mod vectors;
