//! Inductive declarations: well-formedness, strict positivity, universe
//! constraints, elimination level, and recursor generation.

use crate::env::{ConstantInfo, Environment, InductiveDecl};
use crate::error::{KResult, KernelError};

/// Check a (mutual) inductive declaration and produce the constants to add:
/// the inductive types, their constructors and their recursors.
pub fn check_inductive(_env: &Environment, d: &InductiveDecl) -> KResult<Vec<ConstantInfo>> {
    let name = d.types.first().map(|t| t.name.clone()).unwrap_or_else(crate::name::Name::anon);
    Err(KernelError::InvalidInductive { name, msg: "not implemented".into() })
}
