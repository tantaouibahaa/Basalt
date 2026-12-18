//! `basalt-extract [--check] [OUT]`: extract the reference checker of
//! `selfcheck/Selfcheck/Checker.lean` into Rust (by default
//! `refcheck/src/extracted.rs`, relative to the repository root, which is
//! the current directory). With `--check`, compare instead of writing.

use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let check = args.iter().any(|a| a == "--check");
    let out = args
        .iter()
        .find(|a| !a.starts_with("--"))
        .map_or_else(|| PathBuf::from("refcheck/src/extracted.rs"), PathBuf::from);
    let root = PathBuf::from(".");
    let code = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || extract::extract_refcheck(&root))
        .expect("spawn")
        .join()
        .expect("extractor panicked");
    let code = match code {
        Ok(c) => c,
        Err(e) => {
            eprintln!("basalt-extract: {e}");
            return ExitCode::FAILURE;
        }
    };
    if check {
        let old = std::fs::read_to_string(&out).unwrap_or_default();
        if old == code {
            ExitCode::SUCCESS
        } else {
            eprintln!("basalt-extract: {} is out of date", out.display());
            ExitCode::FAILURE
        }
    } else if let Err(e) = std::fs::write(&out, code) {
        eprintln!("basalt-extract: cannot write {}: {e}", out.display());
        ExitCode::from(2)
    } else {
        ExitCode::SUCCESS
    }
}
