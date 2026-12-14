//! System classes (placeholder).
use crate::oracle::Report;
use crate::vectors::VecFile;
pub const CLASSES: [&str; 0] = [];
pub fn generate(_c: &str, _s: u64, _n: usize) -> Result<VecFile, String> { Err("not yet".into()) }
pub fn replay(_f: &VecFile) -> Result<Report, String> { Err("not yet".into()) }
