//! The extracted reference checker on real exports: the selfcheck corpus
//! (`selfcheck/corpus/*.lean`, the nested cases of `selfcheck/tests/nested`,
//! `checker2/tests/cases/*.export`) and the Prelude, exported. For every
//! file, `basalt-refcheck`'s verdict must agree with `checker2`'s and with
//! the kernel's (`export::replay`), as EXPORT.md §9.1 defines agreement:
//! ACCEPT, or REJECT at the same line. Where the converter stops at a line
//! the formal syntax does not cover, the declarations before it must be
//! accepted, and neither checker may reject one of them.
//!
//! `REFCHECK_HEAVY=1` adds the slow cases (`HEAVY`) and a large export, the
//! reference checker's own source (`Selfcheck.Checker` with the Prelude).
//! `REFCHECK_ONLY=a,b` restricts the run to the cases whose names contain
//! `a` or `b`.

#[path = "../../checker2/tests/common/mod.rs"]
mod c2b;
#[path = "../../selfcheck/tests/nested/mod.rs"]
mod nested;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn sorted(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .map(|d| d.map(|e| e.expect("dir entry").path()).collect())
        .unwrap_or_default();
    v.retain(|p| p.extension().is_some_and(|e| e == ext));
    v.sort();
    v
}

fn errors(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter()
        .filter(|m| m.is_error())
        .map(|m| m.render(&idx))
        .collect()
}

/// Elaborate a Basalt file without the Prelude and export it.
fn export_file(path: &Path) -> String {
    let src = std::fs::read_to_string(path).expect("source");
    let mut fe = tactic::frontend();
    let errs = errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{}:\n{}", path.display(), errs.join("\n"));
    export::write(&fe.decls, None)
}

/// Cases the reference checker does not decide in reasonable time: counted,
/// not compared, with the reason.
const BLOCKED: &[(&str, &str)] = &[(
    "nested_too_many_aux",
    "2049 nested levels of `List`: rejected by both kernels for exceeding the \
     auxiliary-type limit before admission; the reference checker eliminates \
     them one by one and does not finish in two minutes",
)];

/// Cases compared only with `REFCHECK_HEAVY=1` (each takes 15 s or more).
const HEAVY: &[&str] = &[
    // A chain of 60 symbolic additions: about 20 s and 1 GB (out of reach
    // of `decide`, see selfcheck/README.md).
    "nat_accel_symbolic",
    // Seven nested structure updates, each using its source six times: the
    // checker's substitutions (`Expr.inst`, `Expr.liftN`) are structural
    // recursions, which turn the shared graph into a tree of 6^7 nodes
    // (the kernels substitute with sharing, DESIGN.md §7a): about a minute
    // and 3 GB each.
    "nested_updates",
];

struct Case {
    name: String,
    text: String,
}

/// Elaborate modules (after the Prelude, with these search paths) and
/// export everything.
fn export_modules(paths: &[&str], modules: &[&str]) -> String {
    let mut fe = tactic::frontend();
    let prelude = std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("Prelude");
    let errs = errors(&prelude, &fe.process_source(&prelude));
    assert!(errs.is_empty(), "Prelude:\n{}", errs.join("\n"));
    fe.mark_loaded(&root().join("stdlib/Prelude.lean"));
    fe.search_path = std::iter::once("stdlib").chain(paths.iter().copied()).map(|p| root().join(p)).collect();
    for m in modules {
        let src = format!("import {m}\n");
        let errs = errors(&src, &fe.process_source(&src));
        assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    }
    export::write(&fe.decls, Some(&fe.env))
}

fn corpus(heavy: bool) -> Vec<Case> {
    let mut cases = vec![Case {
        name: "stdlib/Prelude.lean".into(),
        text: export_file(&root().join("stdlib/Prelude.lean")),
    }];
    if heavy {
        // The reference checker's own source. pt-os's isolation proof
        // (`ptos-spec/`) is not run: see selfcheck/README.md.
        cases.push(Case {
            name: "selfcheck/Selfcheck/Checker.lean (with the Prelude)".into(),
            text: export_modules(&["selfcheck"], &["Selfcheck.Checker"]),
        });
    }
    for f in sorted(&root().join("selfcheck/corpus"), "lean") {
        cases.push(Case {
            name: format!("selfcheck/corpus/{}", f.file_name().unwrap().to_string_lossy()),
            text: export_file(&f),
        });
    }
    for (name, text) in nested::cases() {
        cases.push(Case {
            name: format!("selfcheck/tests/nested/{name}"),
            text,
        });
    }
    for f in sorted(&root().join("checker2/tests/cases"), "export") {
        let Ok(text) = String::from_utf8(std::fs::read(&f).expect("case")) else {
            continue;
        };
        cases.push(Case {
            name: format!("checker2/tests/cases/{}", f.file_name().unwrap().to_string_lossy()),
            text,
        });
    }
    cases
}

/// A verdict both checkers can give.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum V {
    Accept,
    Reject(usize),
}

fn checker2_verdict(text: &str) -> Result<V, String> {
    match checker2::check_export_report(text).verdict {
        checker2::Verdict::Accept => Ok(V::Accept),
        checker2::Verdict::Reject { line, .. } => Ok(V::Reject(line)),
        other => Err(format!("checker2 {other}")),
    }
}

fn kernel_verdict(text: &str) -> Result<V, String> {
    match export::replay(text).outcome {
        export::Outcome::Accept => Ok(V::Accept),
        export::Outcome::Reject { line, .. } => Ok(V::Reject(line)),
        other => Err(format!("export::replay {other:?}")),
    }
}

/// Does the reference checker's verdict agree with `v`?
fn agrees(r: &refcheck::Verdict, v: V) -> bool {
    match (r, v) {
        (refcheck::Verdict::Accept, V::Accept) => true,
        (refcheck::Verdict::Reject { line, .. }, V::Reject(l)) => *line == l,
        // The declarations before the unsupported line are accepted: the
        // other checker must not reject one of them.
        (refcheck::Verdict::Unsupported { line, .. }, V::Accept) => *line > 0,
        (refcheck::Verdict::Unsupported { line, .. }, V::Reject(l)) => l >= *line,
        _ => false,
    }
}

#[test]
fn corpus_agrees_with_checker2_and_the_kernel() {
    let report = refcheck::with_stack(|| {
        let only = std::env::var("REFCHECK_ONLY").ok();
        let heavy = std::env::var_os("REFCHECK_HEAVY").is_some_and(|v| v != "0");
        let mut report = String::new();
        let mut failures = Vec::new();
        let (mut agree, mut prefix, mut skipped, mut undecided) = (0, 0, 0, 0);
        let mut total = 0.0;
        for case in corpus(heavy) {
            if only.as_ref().is_some_and(|o| !o.split(',').any(|o| case.name.contains(o))) {
                continue;
            }
            if !heavy && HEAVY.iter().any(|h| case.name.contains(h)) {
                skipped += 1;
                let _ = writeln!(report, "skip {}: slow, runs with REFCHECK_HEAVY=1", case.name);
                continue;
            }
            if let Some((_, why)) = BLOCKED.iter().find(|(b, _)| case.name.contains(b)) {
                skipped += 1;
                let _ = writeln!(report, "skip {}: {why}", case.name);
                continue;
            }
            let c2 = checker2_verdict(&case.text);
            let k = kernel_verdict(&case.text);
            if let (Err(e2), Err(ek)) = (&c2, &k) {
                // Neither checker decides (RESOURCE, UNSUPPORTED): nothing to
                // compare with.
                undecided += 1;
                let _ = writeln!(report, "undecided {}: {e2}; {ek}", case.name);
                continue;
            }
            let started = Instant::now();
            let r = refcheck::check(&case.text, refcheck::FUEL);
            let secs = started.elapsed().as_secs_f64();
            total += secs;
            let mut bad = Vec::new();
            for (who, v) in [("checker2", &c2), ("kernel", &k)] {
                if let Ok(v) = v
                    && !agrees(&r, *v)
                {
                    bad.push(format!("{who} {v:?}"));
                }
            }
            let line = format!(
                "{} {}: refcheck {r}; checker2 {}; kernel {} ({secs:.2}s)",
                if bad.is_empty() { "agree" } else { "DISAGREE" },
                case.name,
                c2.map_or_else(|e| e, |v| format!("{v:?}")),
                k.map_or_else(|e| e, |v| format!("{v:?}")),
            );
            eprintln!("{line}");
            let _ = writeln!(report, "{line}");
            if !bad.is_empty() {
                failures.push(line);
            } else if matches!(r, refcheck::Verdict::Unsupported { .. }) {
                prefix += 1;
            } else {
                agree += 1;
            }
        }
        let _ = writeln!(
            report,
            "{agree} agree, {prefix} prefixes accepted, {undecided} decided by neither checker, \
             {skipped} skipped, {} disagree; reference checker {total:.1}s in all",
            failures.len()
        );
        assert!(failures.is_empty(), "{report}\n{}", failures.join("\n"));
        assert!(only.is_some() || agree >= 190, "only {agree} cases compared\n{report}");
        report
    });
    println!("{report}");
}
