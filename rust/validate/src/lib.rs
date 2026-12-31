//! Tests the translator (`basalt-rust`) against rustc: pt-os's sources,
//! compiled unchanged, and their Basalt translations run the same calls,
//! and must return the same results, panic at the same calls and leave the
//! same state and memory (`rust/README.md`, "Tested against rustc").

pub mod frame;
pub mod mutants;

use kernel::{Expr, Level, Name};

pub(crate) fn cnst(n: &str) -> Expr {
    Expr::cnst(Name::from(n), Vec::<Level>::new())
}

pub(crate) fn nat(n: u64) -> Expr {
    Expr::nat_lit(n.into())
}

pub(crate) fn list(ty: Expr, xs: Vec<Expr>) -> Expr {
    let lz = || vec![Level::zero()];
    let nil = Expr::app(Expr::cnst(Name::from("List.nil"), lz()), ty.clone());
    xs.into_iter().rev().fold(nil, |acc, x| Expr::apps(Expr::cnst(Name::from("List.cons"), lz()), [ty.clone(), x, acc]))
}
