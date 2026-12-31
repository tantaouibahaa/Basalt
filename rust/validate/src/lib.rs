//! Tests the translator (`basalt-rust`) against rustc: pt-os's sources,
//! compiled by rustc, and their Basalt translations run the same calls, and
//! must return the same results, panic at the same calls and leave the same
//! state and memory (`rust/README.md`, "Tested against rustc").

pub mod compiled;
pub mod frame;
pub mod mmu;
pub mod mutants;

use compiled::{Board, Overflow, Rows};
use eval::Evaluator;
use kernel::{Expr, Level, Name};

fn cnst(n: &str) -> Expr {
    Expr::cnst(Name::from(n), Vec::<Level>::new())
}

fn nat(n: u64) -> Expr {
    Expr::nat_lit(n.into())
}

fn u64_(n: u64) -> Expr {
    Expr::app(cnst("UInt64.ofNat"), nat(n))
}

fn list(ty: Expr, xs: Vec<Expr>) -> Expr {
    let lz = || vec![Level::zero()];
    let nil = Expr::app(Expr::cnst(Name::from("List.nil"), lz()), ty.clone());
    xs.into_iter().rev().fold(nil, |acc, x| Expr::apps(Expr::cnst(Name::from("List.cons"), lz()), [ty.clone(), x, acc]))
}

fn nats(v: &[u64]) -> Expr {
    list(cnst("Nat"), v.iter().map(|&x| nat(x)).collect())
}

/// The first arguments of a driver's `run`: the build profile and the board.
fn board_args(b: Board, ov: Overflow) -> [Expr; 3] {
    let ov = match ov {
        Overflow::Panic => "Rust.Overflow.panic",
        Overflow::Wrap => "Rust.Overflow.wrap",
    };
    [cnst(ov), u64_(b.ram_start), u64_(b.ram_end)]
}

/// `RustValidate.same run rows : Bool`, for the kernel.
pub fn same_term(run: Expr, rows: &Rows) -> Expr {
    let ty = Expr::app(Expr::cnst(Name::from("List"), vec![Level::zero()]), cnst("Nat"));
    let rows = list(ty, rows.iter().map(|r| nats(r)).collect());
    Expr::apps(cnst("RustValidate.same"), [run, rows])
}

/// Evaluate a driver's `run`. A last row `[2]` is undefined behaviour.
pub fn evaluate(ev: &Evaluator, run: &Expr) -> Result<Rows, String> {
    let text = |e: eval::EvalError| e.to_string();
    let rows = ev.eval(run).map_err(text)?;
    let mut out = vec![];
    for r in ev.list(&rows).map_err(text)? {
        let mut row = vec![];
        for x in ev.list(&r).map_err(text)? {
            let n = Evaluator::as_nat(&x).ok_or("not a number")?;
            row.push(n.try_into().map_err(|_| "a number over 64 bits")?);
        }
        out.push(row);
    }
    Ok(out)
}

/// The first call on which the two runs differ, described; `calls` are the
/// calls made.
pub fn difference(calls: &[impl std::fmt::Debug], compiled: &Rows, translated: &Rows) -> Option<String> {
    let i = (0..compiled.len().max(translated.len())).find(|&i| compiled.get(i) != translated.get(i))?;
    Some(format!(
        "call {i} of {:x?}\n  compiled:   {:x?}\n  translated: {:x?}",
        &calls[..calls.len().min(i + 1)],
        compiled.get(i),
        translated.get(i)
    ))
}
