//! `checker2 FILE`: replay an export file and print the verdict.
//! Exit status 0 iff ACCEPT.

use checker2::{Verdict, check_export_bytes};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: checker2 FILE");
        return ExitCode::from(2);
    }
    let bytes = match std::fs::read(&args[1]) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("checker2: cannot read {}: {e}", args[1]);
            return ExitCode::from(2);
        }
    };
    let report = check_export_bytes(&bytes);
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
