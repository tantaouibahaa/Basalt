//! `basalt-refcheck [--strict] FILE.export [FUEL]`: check an export with the
//! extracted reference checker. Prints `ACCEPT`, `REJECT line N` or
//! `UNSUPPORTED line N: …`, then the axioms the file declares; exits with 0,
//! 1 and 3 respectively (2 for usage errors). With `--strict` a file that
//! declares a non-standard axiom is rejected.

use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: basalt-refcheck [--strict] FILE.export [FUEL]");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let n = args.len();
    args.retain(|a| a != "--strict");
    let strict = args.len() < n;
    let (path, fuel) = match &args[..] {
        [p] if !p.starts_with('-') => (p.clone(), refcheck::FUEL),
        [p, f] if !p.starts_with('-') => match f.parse() {
            Ok(f) => (p.clone(), f),
            Err(_) => {
                eprintln!("basalt-refcheck: FUEL must be a number");
                return ExitCode::from(2);
            }
        },
        _ => return usage(),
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
    // The axioms first: with `--strict` they can decide the verdict, and the
    // check can take long.
    let (axioms, text) = refcheck::with_stack(move || (refcheck::axioms(&text), text));
    let nonstd = axioms.as_ref().map_or(0, |v| v.iter().filter(|a| !a.standard).count());
    let v = if strict && nonstd > 0 {
        println!("REJECT (non-standard axioms, strict mode)");
        None
    } else {
        let v = refcheck::with_stack(move || refcheck::check(&text, fuel));
        println!("{v}");
        Some(v)
    };
    match &axioms {
        Ok(v) => {
            println!("axioms: {} ({nonstd} non-standard)", v.len());
            for a in v {
                let tag = if a.standard { "standard" } else { "NON-STANDARD" };
                println!("  {tag} axiom: {} : {}", a.name, a.ty);
            }
        }
        Err(e) => println!("axioms: unknown, the file does not parse: {e}"),
    }
    match v {
        // The two readers must agree that the file is well formed.
        Some(refcheck::Verdict::Accept) if axioms.is_ok() => ExitCode::SUCCESS,
        Some(refcheck::Verdict::Unsupported { .. }) => ExitCode::from(3),
        _ => ExitCode::from(1),
    }
}
