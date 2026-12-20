//! `basalt-refcheck FILE.export [FUEL]`: check an export with the extracted
//! reference checker. Prints `ACCEPT`, `REJECT line N` or `UNSUPPORTED line
//! N: …`; exits with 0, 1 and 3 respectively (2 for usage errors).

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(path) = args.first().cloned() else {
        eprintln!("usage: basalt-refcheck FILE.export [FUEL]");
        return ExitCode::from(2);
    };
    let fuel = match args.get(1).map(|s| s.parse::<u64>()) {
        None => refcheck::FUEL,
        Some(Ok(f)) => f,
        Some(Err(_)) => {
            eprintln!("basalt-refcheck: FUEL must be a number");
            return ExitCode::from(2);
        }
    };
    let text = match std::fs::read(&path).map(String::from_utf8) {
        Ok(Ok(t)) => t,
        Ok(Err(_)) => {
            println!("REJECT line 1 (not UTF-8)");
            return ExitCode::from(1);
        }
        Err(e) => {
            eprintln!("basalt-refcheck: cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let v = refcheck::with_stack(move || refcheck::check(&text, fuel));
    println!("{v}");
    match v {
        refcheck::Verdict::Accept => ExitCode::SUCCESS,
        refcheck::Verdict::Reject { .. } => ExitCode::from(1),
        refcheck::Verdict::Unsupported { .. } => ExitCode::from(3),
    }
}
