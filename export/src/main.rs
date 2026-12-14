//! `prover-replay [--strict] [--no-expected] FILE`: replay an export file and
//! print the verdict, the axioms and any expected-mismatches. Exits 0 only
//! on `ACCEPT`.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: prover-replay [--strict] [--no-expected] FILE");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut opts = export::Options::default();
    let mut file = None;
    for a in std::env::args().skip(1) {
        match a.as_str() {
            "--strict" => opts.strict_axioms = true,
            "--no-expected" => opts.skip_expected = true,
            "-h" | "--help" => return usage(),
            _ if file.is_none() && !a.starts_with('-') => file = Some(a),
            _ => return usage(),
        }
    }
    let Some(file) = file else { return usage() };
    let bytes = match std::fs::read(&file) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("prover-replay: cannot read {file}: {e}");
            return ExitCode::from(2);
        }
    };
    // The kernel recurses on term structure; give it room (the reader caps
    // nesting depth, see `export::MAX_EXPR_DEPTH`).
    let worker = std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || export::replay_bytes(&bytes, &opts).0)
        .and_then(|h| h.join().map_err(|_| std::io::Error::other("replay panicked")));
    let verdict = match worker {
        Ok(v) => v,
        Err(e) => {
            eprintln!("prover-replay: internal error: {e}");
            return ExitCode::from(3);
        }
    };
    println!("{}", verdict.outcome);
    if verdict.is_accept() {
        println!("declarations: {}", verdict.decls_checked);
    }
    let nonstd = verdict.nonstandard_axioms().count();
    println!("axioms: {} ({} non-standard)", verdict.axioms.len(), nonstd);
    for a in &verdict.axioms {
        let tag = if a.standard { "standard" } else { "NON-STANDARD" };
        println!("  {tag} axiom: {} : {}", a.name, a.ty);
    }
    for m in &verdict.mismatches {
        println!("expected-mismatch line {}: `{}`: {}", m.line, m.name, m.msg);
    }
    if verdict.is_accept() { ExitCode::SUCCESS } else { ExitCode::from(1) }
}
