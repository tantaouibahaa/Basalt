//! `basalt FILE.lean... [--export OUT]`: elaborate Lean-like source files
//! (with the tactic framework running `by` blocks).
//!
//! The files are processed in order in one environment (a later file sees
//! the declarations of the earlier ones).
//!
//! **The standard library.** Unless a `Prelude.lean` is among the files
//! (`basalt stdlib/Prelude.lean my.lean`), the standard library's Prelude
//! is loaded first: from `--stdlib DIR`, else from `$BASALT_STDLIB`, else
//! from the copy of `stdlib/` compiled into the binary, so that
//! `basalt my.lean` works from any directory. `--no-stdlib` loads nothing.
//!
//! `import Foo.Bar` elaborates `Foo/Bar.lean` once, from the search path:
//! the roots given with `-I DIR`, then the directory of the Prelude (given
//! on the command line, with `--stdlib` or with `$BASALT_STDLIB`), then the
//! embedded standard library (when that is the Prelude used). So
//! `import BitVec` resolves to the standard library's `BitVec.lean`. A
//! command-line file under a root counts as imported.
//!
//! Errors are printed as `file:line:col: message`, the output of `#check` /
//! `#reduce` as `file:line:col: info: …` (the embedded Prelude is
//! `<stdlib>/Prelude.lean`). With `--export OUT`, every declaration the
//! kernel accepted, the Prelude's included, is written to `OUT` in the
//! export format (only if there were no errors). Exit status: 0 on
//! success, 1 on errors, 2 on usage errors.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!(
        "usage: basalt [--stdlib DIR | --no-stdlib] [-I DIR]... FILE.lean... [--export OUT]\n\
         \n\
         Unless a Prelude.lean is among the files, the standard library is loaded first:\n\
         from --stdlib DIR, else from $BASALT_STDLIB, else the copy built into basalt."
    );
    ExitCode::from(2)
}

fn is_prelude(f: &str) -> bool {
    Path::new(f).file_name().is_some_and(|n| n == "Prelude.lean")
}

fn main() -> ExitCode {
    let mut files = Vec::new();
    let mut export: Option<String> = None;
    let mut roots: Vec<PathBuf> = Vec::new();
    let mut stdlib_dir: Option<PathBuf> = None;
    let mut no_stdlib = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-h" | "--help" => return usage(),
            "-I" => match args.next() {
                Some(d) => roots.push(d.into()),
                None => return usage(),
            },
            "--stdlib" => match args.next() {
                Some(d) => stdlib_dir = Some(d.into()),
                None => return usage(),
            },
            "--no-stdlib" => no_stdlib = true,
            "--export" => match args.next() {
                Some(o) => export = Some(o),
                None => return usage(),
            },
            _ => files.push(a),
        }
    }
    if files.is_empty() || (no_stdlib && stdlib_dir.is_some()) {
        return usage();
    }
    let mut embedded = false;
    if !no_stdlib && !files.iter().any(|f| is_prelude(f)) {
        let dir = stdlib_dir.or_else(|| std::env::var_os("BASALT_STDLIB").filter(|d| !d.is_empty()).map(PathBuf::from));
        match dir {
            Some(d) => {
                let prelude = d.join("Prelude.lean");
                if !prelude.is_file() {
                    eprintln!("basalt: {} not found (the standard library from --stdlib or $BASALT_STDLIB)", prelude.display());
                    return ExitCode::from(2);
                }
                files.insert(0, prelude.to_string_lossy().into_owned());
            }
            None => embedded = true,
        }
    }
    for f in &files {
        if is_prelude(f) {
            let p = Path::new(f);
            let dir = p.parent().map(|d| if d.as_os_str().is_empty() { Path::new(".") } else { d });
            roots.extend(dir.map(|d| d.to_path_buf()));
        }
    }
    let r = std::thread::Builder::new().stack_size(256 << 20).spawn(move || run(files, roots, embedded, export));
    match r.map(|h| h.join()) {
        Ok(Ok(code)) => ExitCode::from(code),
        _ => {
            eprintln!("basalt: internal error");
            ExitCode::from(1)
        }
    }
}

/// Elaborate `src`, printing its messages as coming from `name`. Returns
/// whether there were no errors.
fn process(fe: &mut elab::Frontend, name: &str, src: &str) -> bool {
    let mut ok = true;
    let index = syntax::LineIndex::new(src);
    for m in fe.process_source(src) {
        let line = format!("{name}:{}", m.render(&index));
        if m.is_error() {
            ok = false;
            eprintln!("{line}");
        } else {
            println!("{line}");
        }
    }
    ok
}

fn run(files: Vec<String>, roots: Vec<PathBuf>, embedded: bool, export: Option<String>) -> u8 {
    let mut fe = tactic::frontend();
    fe.search_path = roots;
    let mut ok = true;
    if embedded {
        fe.embedded_modules = tactic::stdlib::embedded_modules();
        fe.imported.insert("Prelude".to_string());
        ok &= process(&mut fe, "<stdlib>/Prelude.lean", tactic::stdlib::PRELUDE);
    }
    for f in &files {
        fe.mark_loaded(Path::new(f));
        let src = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("{f}: {e}");
                ok = false;
                continue;
            }
        };
        ok &= process(&mut fe, f, &src);
    }
    if let Some(out) = export {
        if !ok {
            eprintln!("basalt: not exporting because of errors");
            return 1;
        }
        let text = match export::try_write(&fe.decls, Some(&fe.env)) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("basalt: export failed: {e}");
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
