//! The tactic corpus: `tests/lean/tactics/*.lean` (no errors, every proof
//! kernel-checked, export round trip through both checkers) and
//! `tests/lean/tactics/reject/*.lean` (each `-- expect-error: <substring>`
//! line must match an error).

mod common;

use common::{big_stack, render_errors, root, round_trip, with_prelude};
use std::path::PathBuf;

fn lean_files(dir: &str) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(root().join(dir))
        .expect("corpus dir")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    v.sort();
    v
}

#[test]
fn accept_corpus_and_export_round_trip() {
    let files = lean_files("tests/lean/tactics");
    assert!(files.len() >= 7);
    big_stack(move || {
        let mut failures = Vec::new();
        for f in &files {
            let src = std::fs::read_to_string(f).expect("read");
            let mut fe = with_prelude();
            let msgs = fe.process_source(&src);
            let errs = render_errors(&src, &msgs);
            if !errs.is_empty() {
                failures.push(format!("{}:\n  {}", f.display(), errs.join("\n  ")));
                continue;
            }
            round_trip(&fe, &f.display().to_string());
        }
        assert!(failures.is_empty(), "tactic corpus failures:\n{}", failures.join("\n"));
    });
}

#[test]
fn reject_corpus() {
    let files = lean_files("tests/lean/tactics/reject");
    assert!(files.len() >= 10);
    big_stack(move || {
        let mut failures = Vec::new();
        for f in files {
            let src = std::fs::read_to_string(&f).expect("read");
            let needles: Vec<&str> =
                src.lines().filter_map(|l| l.trim().strip_prefix("-- expect-error:")).map(str::trim).collect();
            assert!(!needles.is_empty(), "{}: no `-- expect-error:` line", f.display());
            let mut fe = with_prelude();
            let n0 = fe.decls.len();
            let msgs = fe.process_source(&src);
            let errs = render_errors(&src, &msgs);
            for n in needles {
                if !errs.iter().any(|e| e.contains(n)) {
                    failures.push(format!(
                        "{}: expected error containing {n:?}, got:\n  {}",
                        f.display(),
                        errs.join("\n  ")
                    ));
                }
            }
            // A failed proof must not add the declaration.
            assert_eq!(fe.decls.len(), n0, "{}: a rejected theorem was added", f.display());
        }
        assert!(failures.is_empty(), "reject corpus failures:\n{}", failures.join("\n"));
    });
}

/// The Prelude is still tactic-free and round trips with the tactic frontend.
#[test]
fn prelude_round_trip() {
    big_stack(|| {
        let fe = with_prelude();
        round_trip(&fe, "Prelude");
    });
}
