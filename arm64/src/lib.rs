//! Formal semantics of the ARM64 subset used by pt-os, and the test oracle
//! that validates it.
//!
//! The oracle (this crate's Rust code) is test tooling, not part of the
//! trusted base:
//!
//! - [`encode`] encodes the integer subset (cross-checked against `llvm-mc`)
//!   and [`cases`]/[`sys`]/[`fppair`]/[`simd`] generate edge-biased test cases from a seed;
//! - [`native`] runs integer cases at EL0 on an AArch64 macOS host, and
//!   [`qemu`] runs any case at EL1/EL0 in a bare-metal image for
//!   `qemu-system-aarch64 -M virt -cpu cortex-a53`;
//! - [`vectors`] reads and writes the recorded results (`VECTORS.md`), and
//!   `arm64/vectors/*.vec` holds the checked-in vectors;
//! - [`refsim`] is an independent reference interpreter written from the Arm
//!   ARM pseudocode; every checked-in vector it models must agree with it;
//! - [`isa`] annotates `tools/isa-subset.sh` output with coverage
//!   (`arm64/isa/ptos-subset.txt`);
//! - [`extract`] pulls a function's words out of an ELF image ([`elf`],
//!   [`sha256`], [`disasm`] are its hand-written helpers) and renders them as
//!   a `.lean` file for binary-level proofs, and [`cfg`] the call closure
//!   of a function with the basic blocks of each function in it.
//!
//! Harness conventions (both runners): SP is the anchor pointing at the
//! case's frame and is never an operand; X18 is reserved (Apple's platform
//! register) and never an operand; every other X register, NZCV and a
//! 64-byte memory sandbox at [`frame::SANDBOX`] are set before and dumped
//! after each case. The `arm64-oracle` binary drives generation (`gen`) and
//! checking (`check --refsim | --native | --qemu`).

#![forbid(unsafe_code)]
// Registers are numbered: indexing state arrays by register number reads
// more plainly than iterator chains.
#![allow(clippy::needless_range_loop)]

pub mod cases;
pub mod cfg;
pub mod disasm;
pub mod elf;
pub mod extract;
pub mod encode;
pub mod extra;
pub mod fppair;
pub mod simd;
pub mod frame;
pub mod native;
pub mod opcodes;
pub mod oracle;
pub mod probe;
pub mod qemu;
pub mod record;
pub mod refsim;
pub mod sha256;
pub mod suite;
pub mod sys;
pub mod tools;
pub mod vectors;
pub mod isa;
