//! The QEMU runner (placeholder).
use crate::cases::Case;
use crate::frame::Frame;
pub fn run_int(_cases: &[Case]) -> Result<Vec<Frame>, String> { Err("not yet".into()) }
pub fn source_tag() -> String { "qemu".into() }
