//! String literals (see DESIGN.md §9b).

use crate::expr::Expr;

/// The constructor form of a string literal.
pub fn str_lit_to_ctor(_s: &str) -> Expr {
    unreachable!("string literals are not enabled yet")
}
