//! Formal semantics of the ARM64 subset used by pt-os, and the test oracle
//! that validates it.
//!
//! The oracle side (this crate's Rust code) is test tooling, not part of the
//! trusted base: [`encode`] and [`cases`] produce test cases, [`harness`] runs
//! them natively (EL0) or under QEMU (EL1), [`vectors`] reads and writes the
//! recorded results (see `VECTORS.md`), and [`refsim`] is an independent
//! reference interpreter that the recorded vectors are checked against.

#![forbid(unsafe_code)]

pub mod encode;
pub mod frame;
pub mod cases;
pub mod tools;
