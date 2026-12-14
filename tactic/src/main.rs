//! `prover FILE.lean... [--export OUT]`: elaborate Lean-like source files
//! (with the tactic framework running `by` blocks).
//!
//! The files are processed in order in one environment (a later file sees
//! the declarations of the earlier ones; `import` is ignored). Errors are
//! printed as `file:line:col: message`, the output of `#check` /
//! `#reduce` as `file:line:col: info: …`. With `--export OUT`, every
//! declaration the kernel accepted is written to `OUT` in the export
//! format (only if there were no errors). Exit status: 0 on success, 1 on
//! errors, 2 on usage errors.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: prover FILE.lean... [--export OUT]");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut files = Vec::new();
    let mut export: Option<String> = None;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-h" | "--help" => return usage(),
            "--export" => match args.next() {
                Some(o) => export = Some(o),
                None => return usage(),
            },
            _ => files.push(a),
        }
    }
    if files.is_empty() {
        return usage();
    }
    let r = std::thread::Builder::new().stack_size(256 << 20).spawn(move || run(files, export));
    match r.map(|h| h.join()) {
        Ok(Ok(code)) => ExitCode::from(code),
        _ => {
            eprintln!("prover: internal error");
            ExitCode::from(1)
        }
    }
}

fn run(files: Vec<String>, export: Option<String>) -> u8 {
    let mut fe = tactic::frontend();
    let mut ok = true;
    for f in &files {
        let src = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("{f}: {e}");
                ok = false;
                continue;
            }
        };
        let index = syntax::LineIndex::new(&src);
        for m in fe.process_source(&src) {
            let line = format!("{f}:{}", m.render(&index));
            if m.is_error() {
                ok = false;
                eprintln!("{line}");
            } else {
                println!("{line}");
            }
        }
    }
    if let Some(out) = export {
        if !ok {
            eprintln!("prover: not exporting because of errors");
            return 1;
        }
        let text = match export::try_write(&fe.decls, Some(&fe.env)) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("prover: export failed: {e}");
                return 1;
            }
        };
        if let Err(e) = std::fs::write(&out, text) {
            eprintln!("{out}: {e}");
            return 1;
        }
    }
    if ok { 0 } else { 1 }
}
