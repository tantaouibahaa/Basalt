//! `checker2 [--memory UNITS] FILE`: replay an export file and print the
//! verdict. Exit status 0 iff ACCEPT. `--memory` sets each checker's memory
//! budget (default `tc::MEMORY`, DESIGN.md §7a); raising it can only turn
//! `RESOURCE` into a verdict.

use checker2::{Verdict, check_export_bytes_with};
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut memory = checker2::tc::MEMORY;
    if args.first().is_some_and(|a| a == "--memory") && args.len() >= 2 {
        match args[1].parse::<u64>() {
            Ok(m) if m > 0 => memory = m,
            _ => {
                eprintln!("checker2: --memory takes a positive number of units");
                return ExitCode::from(2);
            }
        }
        args.drain(..2);
    }
    if args.len() != 1 {
        eprintln!("usage: checker2 [--memory UNITS] FILE");
        return ExitCode::from(2);
    }
    let bytes = match std::fs::read(&args[0]) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("checker2: cannot read {}: {e}", args[0]);
            return ExitCode::from(2);
        }
    };
    let report = check_export_bytes_with(&bytes, memory);
    println!("{}", report.verdict);
    if report.verdict == Verdict::Accept {
        println!("declarations: {}", report.declarations);
        for a in &report.nonstandard_axioms {
            println!("non-standard axiom: {a}");
        }
    }
    for m in &report.expected_mismatches {
        println!("expected-mismatch: {m}");
    }
    if report.verdict == Verdict::Accept { ExitCode::SUCCESS } else { ExitCode::from(1) }
}
