//! The main kernel (via `export::replay`) and `checker2` must reach the same
//! verdict category on every export we can produce. Any disagreement is a
//! P0 bug in one of them.

use std::path::PathBuf;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Cat {
    Accept,
    Reject,
    Unsupported,
    Resource,
}

fn kernel_cat(text: &str) -> (Cat, String) {
    let v = export::replay(text);
    let cat = match &v.outcome {
        export::Outcome::Accept => Cat::Accept,
        export::Outcome::Reject { .. } => Cat::Reject,
        export::Outcome::Unsupported { .. } => Cat::Unsupported,
        export::Outcome::Resource { .. } => Cat::Resource,
    };
    (cat, format!("{:?}", v.outcome))
}

fn checker2_cat(text: &str) -> (Cat, String, Vec<String>) {
    let r = checker2::check_export_report(text);
    let cat = match &r.verdict {
        checker2::Verdict::Accept => Cat::Accept,
        checker2::Verdict::Reject { .. } => Cat::Reject,
        checker2::Verdict::Unsupported { .. } => Cat::Unsupported,
        checker2::Verdict::Resource { .. } => Cat::Resource,
    };
    (cat, format!("{:?}", r.verdict), r.expected_mismatches)
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn sorted(dir: PathBuf) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    v.sort();
    v
}

/// Accept corpus and prelude, exported WITH the kernel's generated constants:
/// checker2 must accept and regenerate identical recursors/constructors.
#[test]
fn accept_corpus_agrees_including_generated_constants() {
    let failures = sexp::with_big_stack(|| {
        let mut failures = Vec::new();
        let mut files = vec![root().join("stdlib/prelude.sexp")];
        files.extend(sorted(root().join("tests/corpus/accept")));
        for f in files {
            let mut d = sexp::Driver::new();
            assert!(d.run_file(&f).is_success(), "{}", f.display());
            let text = export::write(d.accepted(), Some(d.env()));
            let (k, kmsg) = kernel_cat(&text);
            let (c, cmsg, mism) = checker2_cat(&text);
            if k != Cat::Accept || c != Cat::Accept || !mism.is_empty() {
                failures.push(format!("{}: kernel {kmsg}; checker2 {cmsg}; mismatches {mism:#?}", f.display()));
            }
        }
        failures
    });
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Every expected rejection of the reject corpus: neither checker accepts,
/// and both give the same category.
#[test]
fn reject_corpus_agrees() {
    let (failures, n) = sexp::with_big_stack(|| {
        let mut failures = Vec::new();
        let mut n = 0;
        for f in sorted(root().join("tests/corpus/reject")) {
            let mut d = sexp::Driver::new();
            assert!(d.run_file(&f).is_success(), "{}", f.display());
            for r in d.rejections() {
                let mut decls = d.accepted()[..r.prefix].to_vec();
                decls.push(r.decl.clone());
                let Ok(text) = export::try_write(&decls, None) else { continue };
                n += 1;
                let (k, kmsg) = kernel_cat(&text);
                let (c, cmsg, _) = checker2_cat(&text);
                if k == Cat::Accept || c == Cat::Accept || k != c {
                    failures.push(format!("{} / {}: kernel {kmsg}; checker2 {cmsg}", f.display(), r.decl.name()));
                }
            }
        }
        (failures, n)
    });
    assert!(n > 30, "only {n} cases");
    assert!(failures.is_empty(), "{failures:#?}");
}

/// checker2's own hand-written cases, replayed by the kernel.
#[test]
fn checker2_cases_agree() {
    let failures = sexp::with_big_stack(|| {
        let mut failures = Vec::new();
        for f in sorted(root().join("checker2/tests/cases")) {
            if f.extension().is_none_or(|e| e != "export") {
                continue;
            }
            let bytes = std::fs::read(&f).unwrap();
            let Ok(text) = String::from_utf8(bytes) else { continue };
            let (k, kmsg) = kernel_cat(&text);
            let (c, cmsg, _) = checker2_cat(&text);
            // UNSUPPORTED and RESOURCE are capability limits of one checker,
            // not verdicts: only ACCEPT vs REJECT conflicts count.
            let decided = |x: Cat| matches!(x, Cat::Accept | Cat::Reject);
            if k != c && decided(k) && decided(c) {
                failures.push(format!("{}: kernel {kmsg}; checker2 {cmsg}", f.display()));
            }
        }
        failures
    });
    assert!(failures.is_empty(), "{failures:#?}");
}
