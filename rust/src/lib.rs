//! `basalt-rust`: a translator from a small subset of safe Rust (plus three
//! raw-memory primitives) into Basalt definitions over `rust/Rust/Core.lean`.
//!
//! `rust/README.md` describes the subset, its semantics and what is trusted.
//! [`translate::translate_unit`] translates one source file described by a
//! [`translate::Unit`]; [`units`] holds the units of pt-os that are
//! translated.

#![forbid(unsafe_code)]

pub mod translate;
pub mod units;
