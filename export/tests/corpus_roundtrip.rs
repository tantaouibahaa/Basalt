//! Every accept-corpus file and the stdlib prelude, run through the
//! s-expression front end, exported with an EXPECTED section, and replayed
//! by a fresh kernel, must be accepted with no mismatches; and the export
//! must be canonical (read → write gives the same text).

use export::Outcome;
use std::path::PathBuf;

fn files() -> Vec<PathBuf> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut v = vec![root.join("stdlib/prelude.sexp")];
    let mut acc: Vec<PathBuf> =
        std::fs::read_dir(root.join("tests/corpus/accept")).unwrap().map(|e| e.unwrap().path()).collect();
    acc.sort();
    v.extend(acc);
    v
}

#[test]
fn corpus_exports_and_replays() {
    let failures = sexp::with_big_stack(|| {
        let mut failures = Vec::new();
        for f in files() {
            let mut d = sexp::Driver::new();
            let report = d.run_file(&f);
            assert!(report.is_success(), "{} does not pass the front end", f.display());
            let text = export::write(d.accepted(), Some(d.env()));
            let v = export::replay(&text);
            if !matches!(v.outcome, Outcome::Accept) || !v.mismatches.is_empty() {
                failures.push(format!("{}: {:?} {:?}", f.display(), v.outcome, v.mismatches));
                continue;
            }
            let back = export::read(&text).expect("re-read");
            let again = export::write(&back.decls, Some(d.env()));
            if again != text {
                failures.push(format!("{}: export not canonical", f.display()));
            }
        }
        failures
    });
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Every expected rejection in the reject corpus, exported together with the
/// declarations it was checked against, must not be accepted on replay; when
/// the replay rejects, it must be with the same error code.
#[test]
fn reject_corpus_exports_are_rejected() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files: Vec<PathBuf> =
        std::fs::read_dir(root.join("tests/corpus/reject")).unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    let (failures, count) = sexp::with_big_stack(move || {
        let mut failures = Vec::new();
        let mut count = 0;
        for f in files {
            let mut d = sexp::Driver::new();
            let report = d.run_file(&f);
            assert!(report.is_success(), "{} does not pass the front end", f.display());
            for r in d.rejections() {
                count += 1;
                let mut decls = d.accepted()[..r.prefix].to_vec();
                decls.push(r.decl.clone());
                let Ok(text) = export::try_write(&decls, None) else { continue };
                match export::replay(&text).outcome {
                    Outcome::Accept => failures.push(format!("{}: {} ACCEPTED on replay", f.display(), r.decl.name())),
                    Outcome::Reject { code, .. } if code != r.code => {
                        failures.push(format!("{}: {} rejected with {code}, expected {}", f.display(), r.decl.name(), r.code))
                    }
                    _ => {}
                }
            }
        }
        (failures, count)
    });
    assert!(count > 30, "only {count} rejections exercised");
    assert!(failures.is_empty(), "{failures:#?}");
}
