//! Runs the corpus: `tests/corpus/accept/*.sexp` (every command must be
//! accepted), `tests/corpus/reject/*.sexp` (every command must behave as
//! expected, and each file must contain at least one `expect-error`) and
//! `stdlib/prelude.sexp`.

use sexp::{Driver, OutcomeKind, Report};
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    p.canonicalize().unwrap_or(p)
}

fn sexp_files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", dir.display()))
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "sexp"))
        .collect();
    v.sort();
    v
}

fn run(path: &Path) -> Report {
    let path = path.to_path_buf();
    sexp::with_big_stack(move || Driver::new().run_file(&path))
}

/// Problems with one file, as printable lines.
fn check_file(path: &Path, reject: bool) -> Vec<String> {
    let report = run(path);
    let mut problems: Vec<String> = report.failures().map(|o| o.to_string()).collect();
    let n_expect = report.expect_error_count(path);
    if reject && n_expect == 0 {
        problems.push(format!(
            "{}: a reject file must contain at least one expect-error",
            path.display()
        ));
    }
    if !reject && n_expect > 0 {
        problems.push(format!(
            "{}: an accept file must not contain expect-error",
            path.display()
        ));
    }
    if report.outcomes.iter().all(|o| o.file != path) {
        problems.push(format!("{}: no commands", path.display()));
    }
    problems
}

fn check_all(files: &[PathBuf], reject: bool) {
    assert!(!files.is_empty(), "no corpus files found");
    let mut failed = Vec::new();
    for f in files {
        let problems = check_file(f, reject);
        if problems.is_empty() {
            println!("PASS {}", f.display());
        } else {
            println!("FAIL {}", f.display());
            for p in &problems {
                println!("    {p}");
            }
            failed.push(f.display().to_string());
        }
    }
    assert!(
        failed.is_empty(),
        "{} corpus file(s) failed:\n  {}",
        failed.len(),
        failed.join("\n  ")
    );
}

#[test]
fn prelude() {
    check_all(&[root().join("stdlib/prelude.sexp")], false);
}

#[test]
fn accept_corpus() {
    check_all(&sexp_files(&root().join("tests/corpus/accept")), false);
}

#[test]
fn reject_corpus() {
    check_all(&sexp_files(&root().join("tests/corpus/reject")), true);
}

#[test]
fn imports_are_relative_and_run_once() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("sexp-imports");
    let sub = dir.join("sub");
    std::fs::create_dir_all(&sub).unwrap();
    std::fs::write(dir.join("base.sexp"), "(axiom A () Type)\n").unwrap();
    // sub/mid.sexp imports ../base.sexp relative to itself.
    std::fs::write(
        sub.join("mid.sexp"),
        "(import \"../base.sexp\")\n(axiom a () A)\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("main.sexp"),
        "(import \"base.sexp\")\n(import \"sub/mid.sexp\")\n(import \"./base.sexp\")\n(def b () A a)\n",
    )
    .unwrap();
    let main = dir.join("main.sexp");
    let r = Driver::new().run_file(&main);
    let names: Vec<&str> = r.outcomes.iter().map(|o| o.name.as_str()).collect();
    assert_eq!(names, ["A", "a", "b"], "{:#?}", r.outcomes);
    assert!(r.is_success());
    assert_eq!(r.outcomes[1].file, sub.join("mid.sexp"));
    assert_eq!(r.outcomes[1].pos.line, 2);

    // A missing import is reported at the import command.
    std::fs::write(
        dir.join("bad.sexp"),
        "(axiom A () Type)\n  (import \"nope.sexp\")\n",
    )
    .unwrap();
    let r = Driver::new().run_file(dir.join("bad.sexp"));
    assert!(!r.is_success());
    let o = r.failures().next().unwrap();
    assert!(matches!(o.kind, OutcomeKind::FileError { .. }));
    assert_eq!((o.pos.line, o.pos.col), (2, 3));

    // A file importing itself is not run twice.
    std::fs::write(
        dir.join("selfimp.sexp"),
        "(import \"selfimp.sexp\")\n(axiom S () Type)\n",
    )
    .unwrap();
    let r = Driver::new().run_file(dir.join("selfimp.sexp"));
    assert!(r.is_success(), "{:#?}", r.outcomes);
    assert_eq!(r.outcomes.len(), 1);
}
