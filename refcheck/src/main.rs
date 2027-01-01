//! `basalt-refcheck [--strict] [--part=K/M] FILE.export [FUEL]`: check an export with the
//! extracted reference checker. Prints `ACCEPT`, `REJECT line N` or
//! `UNSUPPORTED line N: …`, then the axioms the file declares; exits with 0,
//! 1 and 3 respectively (2 for usage errors). With `--strict` a file that
//! declares a non-standard axiom is rejected. With `--part=K/M` (`K` from 0)
//! only part `K` of `M` is checked, and the verdict is `PART K/M ACCEPT`: the
//! file is accepted if all `M` parts are (`Selfcheck.firstRejectPart_all`).

use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: basalt-refcheck [--strict] [--part=K/M] FILE.export [FUEL]");
    ExitCode::from(2)
}

/// `K/M` with `K < M`.
fn parse_part(s: &str) -> Option<(u64, u64)> {
    let (k, m) = s.split_once('/')?;
    let (k, m) = (k.parse().ok()?, m.parse().ok()?);
    (k < m).then_some((k, m))
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let n = args.len();
    args.retain(|a| a != "--strict");
    let strict = args.len() < n;
    let mut part = None;
    if let Some(i) = args.iter().position(|a| a.starts_with("--part=")) {
        part = parse_part(&args.remove(i)["--part=".len()..]);
        if part.is_none() {
            eprintln!("basalt-refcheck: --part=K/M needs numbers with K < M");
            return ExitCode::from(2);
        }
    }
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
        let v = refcheck::with_stack(move || refcheck::check_part(&text, fuel, part));
        match part {
            Some((k, m)) => println!("PART {k}/{m} {v}"),
            None => println!("{v}"),
        }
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
