//! `prover-check FILE...`: check s-expression files with the kernel.
//!
//! Each file is checked with a fresh environment (files import what they
//! need). Prints `ok NAME` per accepted declaration,
//! `rejected-as-expected NAME CODE` per satisfied `expect-error`, and an
//! `error ...` line per unexpected outcome. Exits with 1 if anything was
//! unexpected, 2 on usage errors.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    let files: Vec<String> = std::env::args().skip(1).collect();
    if files.is_empty() || files.iter().any(|f| f == "-h" || f == "--help") {
        eprintln!("usage: prover-check FILE...");
        return ExitCode::from(2);
    }
    let all_ok = sexp::with_big_stack(move || {
        let mut all_ok = true;
        for f in &files {
            let report = sexp::Driver::new().run_file(f);
            for o in &report.outcomes {
                println!("{o}");
            }
            all_ok &= report.is_success();
        }
        all_ok
    });
    if all_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
