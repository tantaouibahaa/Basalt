//! `basalt-leanexport [--transparent NAME]... [--all-transparent] FILE.export
//! OUT.ndjson`: check an export with the kernel, then write it in
//! `lean4export`'s format. With `--pins`, `FILE.export` is the export of
//! `Certs.lean` and `OUT` is con-leche's pin file for Basalt's `Nat`
//! operations.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn run(file: &str, out: &str, opts: &leanexport::Options, pins: bool) -> Result<(), String> {
    let bytes = std::fs::read(file).map_err(|e| format!("cannot read {file}: {e}"))?;
    let (verdict, env) = export::replay_bytes(
        &bytes,
        &export::Options {
            strict_axioms: true,
            ..Default::default()
        },
    );
    if !verdict.is_accept() {
        return Err(format!(
            "the kernel does not accept {file}: {}",
            verdict.outcome
        ));
    }
    let e = export::read_bytes(&bytes).map_err(|e| e.to_string())?;
    let text = if pins {
        leanexport::pins(&e.decls, &env)?
    } else {
        let text = leanexport::write(&e.decls, &env, opts)?;
        leanexport::check_back(&text, &e.decls, opts)?;
        text
    };
    std::fs::write(out, text).map_err(|e| format!("cannot write {out}: {e}"))?;
    println!("{} declarations", e.decls.len());
    Ok(())
}

fn main() -> ExitCode {
    let mut opts = leanexport::Options::default();
    let mut pins = false;
    let mut files = vec![];
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--pins" => pins = true,
            "--all-transparent" => opts.all_transparent = true,
            "--transparent" => opts.transparent.extend(args.next()),
            _ => files.push(a),
        }
    }
    let [file, out] = &files[..] else {
        eprintln!(
            "usage: basalt-leanexport [--transparent NAME]... [--all-transparent] FILE.export OUT.ndjson"
        );
        eprintln!("       basalt-leanexport --pins CERTS.export OUT.json");
        return ExitCode::from(2);
    };
    let (file, out) = (file.clone(), out.clone());
    // Terms are written by recursion on their structure.
    let r = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || run(&file, &out, &opts, pins))
        .map_err(|e| e.to_string())
        .and_then(|h| h.join().unwrap_or_else(|_| Err("internal error".into())));
    match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("basalt-leanexport: {e}");
            ExitCode::from(1)
        }
    }
}
