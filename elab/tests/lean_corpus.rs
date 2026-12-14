//! The `.lean` corpus: `stdlib/Prelude.lean`, `tests/lean/accept/*.lean`
//! (no errors, everything kernel-checked) and `tests/lean/reject/*.lean`
//! (each has `-- expect-error: <substring>` lines that must all match an
//! error). Also the export round trip through both checkers.

mod front;

use front::{big_stack, prelude_src, render_errors, root, with_prelude};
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
fn prelude_elaborates() {
    big_stack(|| {
        let fe = with_prelude();
        assert!(fe.decls.len() > 50);
    });
}

#[test]
fn accept_corpus() {
    let files = lean_files("tests/lean/accept");
    assert!(files.len() >= 5);
    big_stack(move || {
        let mut failures = Vec::new();
        for f in files {
            let src = std::fs::read_to_string(&f).expect("read");
            let mut fe = with_prelude();
            let msgs = fe.process_source(&src);
            let errs = render_errors(&src, &msgs);
            if !errs.is_empty() {
                failures.push(format!("{}:\n  {}", f.display(), errs.join("\n  ")));
            }
        }
        assert!(failures.is_empty(), "accept corpus failures:\n{}", failures.join("\n"));
    });
}

#[test]
fn reject_corpus() {
    let files = lean_files("tests/lean/reject");
    assert!(files.len() >= 10);
    big_stack(move || {
        let mut failures = Vec::new();
        for f in files {
            let src = std::fs::read_to_string(&f).expect("read");
            let needles: Vec<&str> =
                src.lines().filter_map(|l| l.trim().strip_prefix("-- expect-error:")).map(str::trim).collect();
            assert!(!needles.is_empty(), "{}: no `-- expect-error:` line", f.display());
            let mut fe = with_prelude();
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
        }
        assert!(failures.is_empty(), "reject corpus failures:\n{}", failures.join("\n"));
    });
}

fn round_trip(fe: &elab::Frontend, what: &str) {
    let text = export::write(&fe.decls, Some(&fe.env));
    let v = export::replay(&text);
    assert!(v.is_accept(), "{what}: export::replay: {v:?}");
    let r = checker2::check_export_report(&text);
    assert!(matches!(r.verdict, checker2::Verdict::Accept), "{what}: checker2: {:?}", r.verdict);
    assert!(r.nonstandard_axioms.is_empty(), "{what}: {:?}", r.nonstandard_axioms);
    assert_eq!(r.declarations, fe.decls.len(), "{what}");
}

/// Prelude + each accept file: export, then both checkers must accept.
#[test]
fn export_round_trip() {
    let files = lean_files("tests/lean/accept");
    big_stack(move || {
        let fe = with_prelude();
        round_trip(&fe, "Prelude");
        for f in &files {
            let src = std::fs::read_to_string(f).expect("read");
            let mut fe = with_prelude();
            let msgs = fe.process_source(&src);
            let errs = render_errors(&src, &msgs);
            assert!(errs.is_empty(), "{}:\n{}", f.display(), errs.join("\n"));
            round_trip(&fe, &f.display().to_string());
        }
    });
}

#[test]
fn prelude_source_mentions_reference_bodies() {
    // Guard against accidentally rewriting the accelerated definitions.
    let src = prelude_src();
    for op in ["protected def add", "def pred", "protected def sub", "protected def mul", "protected def pow"] {
        assert!(src.contains(op), "{op}");
    }
}
