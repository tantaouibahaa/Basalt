//! The formalization (`selfcheck/Selfcheck/*.lean`) elaborates and round
//! trips through both kernels, and the reference checker it defines agrees
//! with `checker2` on a corpus of exports, evaluated inside Basalt.
//!
//! For each export of the corpus, `checker2` gives a verdict, the converter
//! (`selfcheck::convert`) turns the file into the formal syntax, and Basalt
//! proves, by `decide`, what the reference checker answers:
//!
//! * when `checker2` accepts, `accepts F .nil decls = true`, and then
//!   `Replays .nil decls ((checkDecls F .nil decls).getD .nil)` by
//!   `checkDecls_valid`;
//! * when `checker2` rejects declaration `k`, `firstReject F .nil decls 0 =
//!   .some k` (or the converter itself rejects the same line, for malformed
//!   files and duplicate universe parameters).
//!
//! All these theorems are then exported and replayed by both kernels.
//! Files the converter does not support (string literals) are checked up to
//! the first unsupported line, and `UNSUPPORTED`/`RESOURCE` verdicts of
//! `checker2` are counted, not compared. For files with nested inductive
//! types (`FEAT nested-inductive`), `export::replay` must also give
//! `checker2`'s verdict.
//!
//! The reference checker accelerates Nat operations as the kernel does
//! (DESIGN.md §9a), proved sound (`NatOp.eval_sound`). The few cases it
//! cannot decide inside Basalt are listed in `BLOCKED`, with the reason, and
//! counted, not compared. The Prelude (`stdlib/Prelude.lean`, exported and
//! checked in full) and the slow cases (`HEAVY_CASES`) run only with
//! `SELFCHECK_HEAVY=1`. `SELFCHECK_ONLY=a,b` restricts the run to the cases
//! whose names start with `a` or `b`; `SELFCHECK_BLOCKED=1` tries the
//! `BLOCKED` cases too, and `SELFCHECK_MEMORY=n` and `SELFCHECK_PART=n` set
//! the kernel's memory budget and the size of the parts (see `BUDGETS` and
//! `PARTS`) for every case, for measurements.

#[path = "../../checker2/tests/common/mod.rs"]
mod c2b;
mod nested;

use elab::Frontend;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// Fuel for the reference checker. It bounds the recursion depth and gives the
/// shortcut of lazy delta 32 levels (`Selfcheck.fns`). With 25, the Prelude's
/// `List.length_take` and `List.length_zipWith` fall back to unfolding
/// `Nat.min`, and their `decide` proofs exceed the kernel's memory budget.
const FUEL: u32 = 1_600_000;

/// Cases whose verdict the reference checker cannot reach inside Basalt:
/// counted, not compared.
const BLOCKED: &[(&str, &str)] = &[
    (
        "nested_updates",
        "seven nested structure updates, each using its source six times: every projection step types its \
         redex, and evaluation by `decide` does not share that work between the copies (over 60 s of CPU \
         time; the extracted checker takes under a second, refcheck/tests/corpus.rs)",
    ),
    (
        "nested_too_many_aux",
        "2049 nested levels of `List`: rejected by both checkers before \
         admission; deciding the converted file inside Basalt did not finish in \
         3 minutes",
    ),
    (
        "nat_accel_symbolic",
        "a chain of 60 symbolic additions: every level of the chain is \
         re-reduced through copies of the same term that the kernel's caches \
         compare structurally, so the cost grows exponentially with the length \
         (12 additions take about 3 s, each 2 more about 2.5 times as long)",
    ),
    (
        "nat_accel_user_add",
        "`Nat.mul 30 20` over a user `Nat.add` that recurses on its first \
         argument nests 20 reductions of a major premise; the kernel's \
         re-check of the `decide` proof exceeds its memory budget even at \
         twice the default (10 GB resident)",
    ),
];

/// Cases compared only with `SELFCHECK_HEAVY=1`: the reference checker has
/// no caches, so the first ones take 10 s or more each; the default run
/// keeps four of the sixteen `nat_wrong_*` (`add`, `mod`, `gcd`, `xor`;
/// `nat_accel_big` evaluates every operation) and five of the generated
/// nested cases (`tests/nested`: an accepted tree with `Tree.rec_1`, a
/// wrong computation, a negative occurrence, dropped parameters, a taken
/// auxiliary recursor name); `corpus/Nested.lean` takes about 23 s.
const HEAVY_CASES: &[&str] = &[
    "whnf_cache_",
    "nat_accel_matches_unfolding",
    "nat_wrong_beq",
    "nat_wrong_ble",
    "nat_wrong_div",
    "nat_wrong_land",
    "nat_wrong_log2",
    "nat_wrong_lor",
    "nat_wrong_mul",
    "nat_wrong_pow",
    "nat_wrong_pred",
    "nat_wrong_shl",
    "nat_wrong_shr",
    "nat_wrong_sub",
    "Nested.lean",
    "nested_in_index",
    "nested_negative_domain",
    "nested_negative_parameter_use",
    "nested_only_index",
    "nested_param_and_index",
    "nested_parameters_with_locals",
    "nested_prop",
    "nested_rec_name_ctor",
    "nested_through_",
    "nested_two_blocks",
    "nested_universe_",
    "nested_unknown_aux",
    "nested_user_aux_name",
    "nested_dropped_ill_typed",
    "nested_dropped_nonuniform",
    // checker2's nested cases (`checker2/tests/cases/`, matched with the
    // extension); the default run keeps `nested_with_feat`,
    // `nested_rule_tampered` (a computation through `Tree.rec_1`'s rules)
    // and `lean_nested_structure` (elaborated by `basalt`).
    "nested_aux_count_extra",
    "nested_dropped_ok.export",
    "nested_negative_param.export",
    "nested_parameter_mentions_field",
    "nested_rec_name_taken.export",
    "nested_tree_wrong.export",
    "lean_nested_indexed",
    "lean_nested_mutual",
    "lean_nested_option_prod",
    "lean_nested_tree",
    "nested_aux_count_missing",
    "nested_defeq_params",
    "nested_expected_tampered",
    "nested_feat_twice",
    "nested_in_result_index",
    "nested_index_depends_on_param",
    "nested_indexed",
    "nested_let_field",
    "nested_mutual",
    "nested_option_prod",
    "nested_param_alias",
    "nested_parameter_mentions_binder",
    "nested_rec_type_tampered",
    "nested_rose",
    "nested_structure",
    "nested_tree.",
    "nested_two_levels",
    "nested_type_alias",
    "nested_under_lambda",
];

/// Cases on which the extracted checker (`refcheck/`) takes a minute or
/// more (see `refcheck/tests/corpus.rs`, `HEAVY`): it is compared with
/// `decide` on them only with `SELFCHECK_HEAVY=1`.
const EXTRACTED_SLOW: &[&str] = &["nested_updates"];

/// Kernel memory budgets (DESIGN.md §7a) for the cases whose `decide`
/// proofs are legitimately larger than the default
/// (`kernel::tc::DEFAULT_MAX_MEMORY` = 2^22 units): the budget is raised
/// while that case's theorems are elaborated, and the final round trip
/// replays every corpus theorem with the largest budget used
/// (`export::replay` with the same budget, `checker2` with its own default
/// scaled by the same factor). A larger budget can only turn a resource
/// error into a verdict, never change an acceptance or a rejection; no
/// default is raised. The Prelude's part with `List.length_take` and
/// `List.length_zipWith` needs it. `SELFCHECK_MEMORY=n` sets the budget of
/// every case (for measurements).
const BUDGETS: &[(&str, u64)] = &[("Prelude.lean", 1 << 23)];

/// The kernel memory budget for a case.
fn budget(stem: &str) -> u64 {
    if let Some(n) = std::env::var("SELFCHECK_MEMORY").ok().and_then(|v| v.parse().ok()) {
        return n;
    }
    BUDGETS
        .iter()
        .find(|(b, _)| stem.starts_with(b))
        .map_or(kernel::tc::DEFAULT_MAX_MEMORY, |(_, n)| *n)
}

/// Accepted files decided in parts of this many declarations
/// (`Selfcheck/Chunks.lean`): each part is its own theorem, decided in the
/// environment the parts before it build (`envAfter`), so the kernel
/// re-checks each evaluation as a separate declaration, with its own caches
/// and memory budget, and no part re-evaluates the proofs before it. The
/// parts are joined by `accepts_append`. `SELFCHECK_PART=n` sets the size
/// for every accepted file (for measurements).
const PARTS: &[(&str, usize)] = &[
    ("Prelude.lean", 10),
    ("Nested.lean", 10),
    ("nat_accel_matches_unfolding", 20),
];

fn part_size(stem: &str) -> Option<usize> {
    if let Some(n) = std::env::var("SELFCHECK_PART").ok().and_then(|v| v.parse().ok()) {
        return Some(n);
    }
    PARTS.iter().find(|(b, _)| stem.starts_with(b)).map(|(_, n)| *n)
}

/// Split the converted file's `decls` into parts of `k` declarations:
/// the new body and the theorems deciding each part and joining them into
/// `verdict`, or `None` when there is only one part. With `n` parts:
///
/// ```text
/// def part{j} : List Decl := [...]                       -- j < n
/// def tail{n-1} := part{n-1}   def tail{j} := part{j} ++ tail{j+1}
/// def decls : List Decl := tail0
/// def env0 : Env := .nil       def env{j+1} : Env := envAfter F env{j} part{j}
/// theorem part{j}_ok : isSome (checkDecls F env{j} part{j}) = true := by decide
/// theorem tail{j}_ok : isSome (checkDecls F env{j} tail{j}) = true :=
///   accepts_append part{j}_ok tail{j+1}_ok
/// theorem verdict : accepts F .nil decls = true := tail0_ok
/// ```
///
/// (definitions rather than nested terms, which would exceed the parser's
/// nesting limit for the Prelude).
fn split_decide(body: &str, k: usize) -> Option<(String, String)> {
    const HEAD: &str = "\ndef decls : List Decl := [\n  ";
    let at = body.find(HEAD)?;
    let list = body[at + HEAD.len()..].trim_end().strip_suffix(']')?;
    let items: Vec<&str> = list.split(",\n  ").collect();
    if items.len() <= k {
        return None;
    }
    let chunks: Vec<&[&str]> = items.chunks(k).collect();
    let n = chunks.len();
    let mut out = body[..at].to_string();
    for (j, c) in chunks.iter().enumerate() {
        let _ = write!(out, "\ndef part{j} : List Decl := [\n  {}]\n", c.join(",\n  "));
    }
    let _ = writeln!(out, "\ndef tail{} : List Decl := part{}", n - 1, n - 1);
    for j in (0..n - 1).rev() {
        let _ = writeln!(out, "def tail{j} : List Decl := part{j} ++ tail{}", j + 1);
    }
    let _ = writeln!(out, "def decls : List Decl := tail0");
    let _ = writeln!(out, "def env0 : Env := .nil");
    for j in 0..n - 1 {
        let _ = writeln!(out, "def env{} : Env := Selfcheck.envAfter {FUEL} env{j} part{j}", j + 1);
    }
    let mut thms = String::new();
    for j in 0..n {
        let _ = writeln!(
            thms,
            "theorem part{j}_ok : Option.isSome (Selfcheck.checkDecls {FUEL} env{j} part{j}) = true := by decide"
        );
    }
    let _ = writeln!(
        thms,
        "theorem tail{}_ok : Option.isSome (Selfcheck.checkDecls {FUEL} env{} tail{}) = true := part{}_ok",
        n - 1,
        n - 1,
        n - 1,
        n - 1
    );
    for j in (0..n - 1).rev() {
        let _ = writeln!(
            thms,
            "theorem tail{j}_ok : Option.isSome (Selfcheck.checkDecls {FUEL} env{j} tail{j}) = true := \
             Selfcheck.accepts_append part{j}_ok tail{}_ok",
            j + 1
        );
    }
    let _ = writeln!(thms, "theorem verdict : Selfcheck.accepts {FUEL} .nil decls = true := tail0_ok");
    Some((out, thms))
}

fn heavy_enabled() -> bool {
    std::env::var_os("SELFCHECK_HEAVY").is_some_and(|v| v != "0")
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("test thread panicked")
}

fn errors(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter()
        .filter(|m| m.is_error())
        .map(|m| m.render(&idx))
        .collect()
}

fn infos(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter()
        .filter(|m| !m.is_error())
        .map(|m| m.render(&idx))
        .collect()
}

/// A tactic frontend with the Prelude and the formalization loaded.
fn selfcheck_frontend() -> Frontend {
    frontend_importing("import Selfcheck.Chunks\n")
}

/// A tactic frontend with the Prelude and the given imports loaded.
fn frontend_importing(src: &str) -> Frontend {
    let mut fe = tactic::frontend();
    let prelude = std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("Prelude");
    let errs = errors(&prelude, &fe.process_source(&prelude));
    assert!(errs.is_empty(), "Prelude:\n{}", errs.join("\n"));
    fe.search_path = vec![root().join("stdlib"), root().join("selfcheck")];
    fe.mark_loaded(&root().join("stdlib/Prelude.lean"));
    let errs = errors(src, &fe.process_source(src));
    assert!(errs.is_empty(), "Selfcheck:\n{}", errs.join("\n"));
    fe
}

/// `export::replay` and `checker2` both accept the frontend's
/// declarations, with standard axioms only.
fn round_trip(fe: &Frontend, what: &str) {
    round_trip_with(fe, what, kernel::tc::DEFAULT_MAX_MEMORY);
}

/// `round_trip` with the kernel memory budget `memory` (see `BUDGETS`):
/// `export::replay` gets it, and `checker2` its own default scaled by the
/// same factor.
fn round_trip_with(fe: &Frontend, what: &str, memory: u64) {
    let text = export::write(&fe.decls, Some(&fe.env));
    let opts = export::Options { max_memory: memory, ..Default::default() };
    let v = export::replay_with(&text, &opts).0;
    assert!(v.is_accept(), "{what}: export::replay: {v:?}");
    let factor = memory.div_ceil(kernel::tc::DEFAULT_MAX_MEMORY).max(1);
    let r = checker2::check_export_report_with(&text, checker2::tc::MEMORY * factor);
    assert!(
        matches!(r.verdict, checker2::Verdict::Accept),
        "{what}: checker2: {:?}",
        r.verdict
    );
    assert!(
        r.nonstandard_axioms.is_empty(),
        "{what}: {:?}",
        r.nonstandard_axioms
    );
    assert_eq!(r.declarations, fe.decls.len(), "{what}");
}

#[test]
fn formalization_round_trip() {
    big_stack(|| {
        let fe = selfcheck_frontend();
        for n in [
            "Selfcheck.HasType",
            "Selfcheck.IsDefEq",
            "Selfcheck.Replays",
            "Selfcheck.checkDecls",
            "Selfcheck.fns_sound",
            "Selfcheck.NatOp.eval_sound",
            "Selfcheck.natStep_sound",
            "Selfcheck.strCtor_sound",
            "Selfcheck.checkDecls_sound",
            "Selfcheck.firstRejectPart_sound",
            "Selfcheck.checkDecls_valid",
            "Selfcheck.NestedOK",
            "Selfcheck.checkNested_sound",
            "Selfcheck.restore_iota",
            "Selfcheck.lazyDelta_sound",
            "Selfcheck.accepts_append",
        ] {
            assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
        }
        round_trip(&fe, "selfcheck");
    });
}

/// A corpus export: its name and text.
struct Case {
    name: String,
    text: String,
}

fn sorted(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .map(|d| d.map(|e| e.expect("dir entry").path()).collect())
        .unwrap_or_default();
    v.retain(|p| p.extension().is_some_and(|e| e == ext));
    v.sort();
    v
}

/// `selfcheck/corpus/*.lean`, elaborated without the Prelude and exported,
/// plus `checker2`'s own hand-written cases, plus (heavy) the Prelude.
fn corpus(heavy: bool) -> Vec<Case> {
    let mut cases = Vec::new();
    if heavy {
        let src = std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("Prelude");
        let mut fe = tactic::frontend();
        let errs = errors(&src, &fe.process_source(&src));
        assert!(errs.is_empty(), "Prelude:\n{}", errs.join("\n"));
        cases.push(Case {
            name: "stdlib/Prelude.lean".into(),
            text: export::write(&fe.decls, None),
        });
    }
    for f in sorted(&root().join("selfcheck/corpus"), "lean") {
        let src = std::fs::read_to_string(&f).expect("corpus file");
        let mut fe = tactic::frontend();
        let errs = errors(&src, &fe.process_source(&src));
        assert!(errs.is_empty(), "{}:\n{}", f.display(), errs.join("\n"));
        let text = export::write(&fe.decls, None);
        cases.push(Case {
            name: format!(
                "selfcheck/corpus/{}",
                f.file_name().unwrap().to_string_lossy()
            ),
            text,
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
            name: format!(
                "checker2/tests/cases/{}",
                f.file_name().unwrap().to_string_lossy()
            ),
            text,
        });
    }
    cases
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Verdict {
    Accept,
    Reject(usize),
}

/// The theorem stating the reference checker's answer on `decls`, given
/// `checker2`'s verdict, and how the comparison counts.
enum Plan {
    /// Compare: prove this statement (and, for an accepted file, derive
    /// `Replays` from it).
    Compare { stmt: String, accepted: bool },
    /// The converter stops at an unsupported line: only prove that the
    /// declarations before it are accepted.
    Prefix,
    /// The verdicts cannot agree.
    Disagree(String),
}

fn plan(c2v: Verdict, conv: &selfcheck::Converted) -> Plan {
    let accept_all = format!("Selfcheck.accepts {FUEL} .nil decls = true");
    if let Verdict::Reject(line) = c2v
        && let Some(k) = conv.decl_lines.iter().position(|l| *l == line)
    {
        return Plan::Compare {
            stmt: format!("Selfcheck.firstReject {FUEL} .nil decls 0 = .some {k}"),
            accepted: false,
        };
    }
    match (&conv.stop, c2v) {
        (None, Verdict::Accept) => Plan::Compare {
            stmt: accept_all,
            accepted: true,
        },
        // The reader rejects the line `checker2` rejects; every declaration
        // before it is accepted.
        (
            Some(selfcheck::Error::Malformed { line, .. } | selfcheck::Error::Invalid { line, .. }),
            Verdict::Reject(l),
        ) if *line == l => Plan::Compare {
            stmt: accept_all,
            accepted: false,
        },
        (Some(selfcheck::Error::Unsupported { line, .. }), Verdict::Reject(l)) if l < *line => {
            Plan::Disagree(format!(
                "checker2 rejects line {l}, which the converter reads"
            ))
        }
        (Some(selfcheck::Error::Unsupported { .. }), _) => Plan::Prefix,
        (stop, v) => Plan::Disagree(format!("checker2 {v:?}, converter stops at {stop:?}")),
    }
}

#[test]
fn corpus_agrees_with_checker2() {
    let report = big_stack(|| {
        let mut fe = selfcheck_frontend();
        let mut report = String::new();
        let (mut agree, mut agree_nested, mut prefix, mut skipped) = (0, 0, 0, 0);
        let mut failures = Vec::new();
        let heavy = heavy_enabled();
        let only = std::env::var("SELFCHECK_ONLY").ok();
        let mut max_budget = kernel::tc::DEFAULT_MAX_MEMORY;
        for (i, case) in corpus(heavy).into_iter().enumerate() {
            let stem = case.name.rsplit('/').next().unwrap_or_default();
            if only.as_ref().is_some_and(|o| !o.split(',').any(|o| stem.starts_with(o))) {
                continue;
            }
            if let Some((_, why)) = BLOCKED.iter().find(|(b, _)| stem.starts_with(b))
                && std::env::var_os("SELFCHECK_BLOCKED").is_none()
            {
                skipped += 1;
                let _ = writeln!(report, "skip {}: {why}", case.name);
                continue;
            }
            if !heavy && only.is_none() && HEAVY_CASES.iter().any(|h| stem.starts_with(h)) {
                skipped += 1;
                let _ = writeln!(report, "skip {}: slow, runs with SELFCHECK_HEAVY=1", case.name);
                continue;
            }
            let c2 = checker2::check_export_report(&case.text);
            let c2v = match &c2.verdict {
                checker2::Verdict::Accept => Verdict::Accept,
                checker2::Verdict::Reject { line, .. } => Verdict::Reject(*line),
                other => {
                    skipped += 1;
                    let _ = writeln!(report, "skip {}: checker2 {other}", case.name);
                    continue;
                }
            };
            // Nested inductive types (EXPORT.md §9.3) are also compared with
            // the kernel (`export::replay`): the three must agree.
            let nested = case.text.lines().take(4).any(|l| l == "FEAT nested-inductive");
            if nested {
                let kv = match export::replay(&case.text).outcome {
                    export::Outcome::Accept => Some(Verdict::Accept),
                    export::Outcome::Reject { line, .. } => Some(Verdict::Reject(line)),
                    _ => None,
                };
                if kv != Some(c2v) {
                    failures.push(format!("{}: checker2 {c2v:?}, export::replay {kv:?}", case.name));
                    continue;
                }
            }
            let reference = if nested { "checker2 and export::replay" } else { "checker2" };
            let ns = format!("SelfcheckCorpus.C{i}");
            let conv = selfcheck::convert(&case.text, &ns);
            let (stmt, accepted) = match plan(c2v, &conv) {
                Plan::Compare { stmt, accepted } => (stmt, accepted),
                Plan::Prefix => (format!("Selfcheck.accepts {FUEL} .nil decls = true"), false),
                Plan::Disagree(msg) => {
                    failures.push(format!("{}: {msg}", case.name));
                    continue;
                }
            };
            // The extracted checker (`refcheck/`) must answer what `decide`
            // proves: `firstReject … = .some k`, or no rejection.
            let expected = stmt
                .strip_prefix(&format!("Selfcheck.firstReject {FUEL} .nil decls 0 = .some "))
                .map(|k| k.parse::<usize>().expect("position"));
            let text = case.text.clone();
            let started_ex = std::time::Instant::now();
            let extracted = if !heavy && EXTRACTED_SLOW.iter().any(|h| stem.starts_with(h)) {
                expected
            } else {
                refcheck::with_stack(move || {
                    refcheck::first_reject(&selfcheck::convert(&text, "X").data, u64::from(FUEL))
                })
            };
            let extracted_secs = started_ex.elapsed().as_secs_f64();
            if extracted != expected {
                failures.push(format!(
                    "{}: decide is asked to prove {stmt}; the extracted checker answers {extracted:?}",
                    case.name
                ));
                continue;
            }
            let proof = if accepted {
                format!(
                    "theorem valid : Selfcheck.Replays .nil decls \
                     (Option.getD (Selfcheck.checkDecls {FUEL} .nil decls) .nil) := \
                     Selfcheck.checkDecls_valid verdict\n"
                )
            } else {
                String::new()
            };
            let started = std::time::Instant::now();
            let body = conv.lean.replace("import Selfcheck.Decls\n", "");
            let body = body
                .trim_end()
                .strip_suffix(&format!("end {ns}"))
                .expect("namespace end");
            let decide = match part_size(stem) {
                Some(k) if accepted && conv.stop.is_none() => split_decide(body, k),
                _ => None,
            };
            let src = match decide {
                Some((body, parts)) => format!("{body}\n{parts}{proof}\nend {ns}\n"),
                None => format!("{body}\ntheorem verdict : {stmt} := by decide\n{proof}\nend {ns}\n"),
            };
            let mem = budget(stem);
            max_budget = max_budget.max(mem);
            fe.env.set_max_memory(mem);
            let errs = errors(&src, &fe.process_source(&src));
            fe.env.set_max_memory(kernel::tc::DEFAULT_MAX_MEMORY);
            let stop = conv
                .stop
                .as_ref()
                .map_or(String::new(), |e| format!(" (converter stops at {e})"));
            if !errs.is_empty() {
                // Show what the reference checker does answer.
                let probe = format!("#reduce Selfcheck.firstReject {FUEL} .nil {ns}.decls 0\n");
                let answer = infos(&probe, &fe.process_source(&probe)).join(" ");
                failures.push(format!(
                    "{}: {reference} {c2v:?}{stop}; reference checker: {answer}\n{}",
                    case.name,
                    errs.join("\n")
                ));
            } else if matches!(conv.stop, Some(selfcheck::Error::Unsupported { .. }))
                && !stmt.contains("firstReject")
            {
                prefix += 1;
                let _ = writeln!(
                    report,
                    "prefix {}: {} declarations accepted{stop}",
                    case.name,
                    conv.decl_lines.len()
                );
            } else {
                agree += 1;
                if nested {
                    agree_nested += 1;
                }
                let line = format!(
                    "agree {}: {reference} {c2v:?}{stop} ({:.1}s; extracted checker {extracted_secs:.2}s)",
                    case.name,
                    started.elapsed().as_secs_f64()
                );
                if only.is_some() || heavy {
                    eprintln!("{line}");
                }
                let _ = writeln!(report, "{line}");
            }
        }
        let _ = writeln!(
            report,
            "{agree} agree ({agree_nested} of them nested inductive types, where export::replay \
             agrees too), {prefix} prefixes accepted, {skipped} skipped, {} disagree",
            failures.len()
        );
        assert!(failures.is_empty(), "{report}\n{}", failures.join("\n"));
        assert!(only.is_some() || agree >= 92, "only {agree} cases compared\n{report}");
        let started = std::time::Instant::now();
        round_trip_with(&fe, "corpus theorems", max_budget);
        let _ = writeln!(report, "round trip of the corpus theorems: {:.1}s", started.elapsed().as_secs_f64());
        report
    });
    println!("{report}");
}

/// String literals (DESIGN.md §9b). No export carries them (`ET` has Lean
/// 4's semantics, which both kernels report as `UNSUPPORTED`), so the
/// reference checker's support is exercised on declarations written in the
/// formal syntax (`StringLiterals.lean`): the prerequisites of a corpus
/// file, then `List`, `Nat.isValidChar`, `Char` and `String` with the
/// kernel's shapes, then theorems about literals, accepted or rejected by
/// `decide` and re-checked by both kernels.
#[test]
fn string_literals() {
    big_stack(|| {
        let mut fe = selfcheck_frontend();
        let path = root().join("checker2/tests/cases/nat_accel_big.export");
        let text = std::fs::read_to_string(path).expect("case");
        let conv = selfcheck::convert(&text, "StrBase");
        assert!(conv.stop.is_none(), "{:?}", conv.stop);
        let base = conv.lean.replace("import Selfcheck.Decls\n", "");
        let errs = errors(&base, &fe.process_source(&base));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        let src = include_str!("StringLiterals.lean");
        let errs = errors(src, &fe.process_source(src));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        round_trip(&fe, "string literals");
    });
}

/// With untyped beta the judgment was inconsistent (`Collapse.lean`:
/// replay accepted `theorem bad : ∀ p : Prop, p := Prop`); the reference
/// checker always rejected `bad`, and still does.
#[test]
fn reference_checker_rejects_bad() {
    big_stack(|| {
        let mut fe = selfcheck_frontend();
        let src = format!(
            "theorem Selfcheck.bad_rejected : Selfcheck.accepts {FUEL} .nil \
             [Selfcheck.Decl.thm 0 0 (.pi (.sort .zero) (.bvar 0)) (.sort .zero)] = false := by decide\n"
        );
        let errs = errors(&src, &fe.process_source(&src));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        round_trip(&fe, "bad rejected");
    });
}

/// The judgment was inconsistent through projections of data out of a proof
/// (`ProjCollapse.lean`): the rule now asks for the sort condition of the
/// typing rule, so the attack needs `Prop : Prop`, which injectivity
/// refutes, and the reference checker rejects the proof.
#[test]
fn proj_out_of_proof_collapse() {
    big_stack(|| {
        let mut fe = frontend_importing("import Selfcheck.Sound\nimport Selfcheck.InjReplay\n");
        let src = include_str!("ProjCollapse.lean");
        let errs = errors(src, &fe.process_source(src));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        for n in [
            "ProjCollapse.props_eq_typed",
            "ProjCollapse.attack_blocked",
            "ProjCollapse.checker_rejects_bad",
            "ProjCollapse.checker_projects",
            "ProjCollapse.checker_keeps",
        ] {
            assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
        }
        round_trip(&fe, "projection collapse");
    });
}

/// The judgment was inconsistent through the untyped iota of an auxiliary
/// recursor (`NestedCollapse.lean`): a nested block of level 1 through an
/// inductive `Two : Sort u → Sort u` with two constructors. Both kernels
/// accept the declarations, and so does the reference checker on the
/// converted file; the auxiliary recursor's iota is now typed, so replay
/// accepts a closed proof of `∀ p : Prop, p` only given types for the two
/// redexes the attack contracts, which injectivity (`InjWF`) refutes, and
/// the reference checker rejects it.
#[test]
fn nested_aux_iota_collapse() {
    big_stack(|| {
        let src = "universe u\n\
            inductive Two (α : Sort u) : Sort u where\n  | a : Two α\n  | b : Two α\n\
            inductive T where\n  | mk : Two T → T\n\
            def M1 : T → Type := fun _ => Prop\n\
            def M2 : Two T → Type := fun _ => Prop\n\
            def MK : (x : Two T) → M2 x → M1 (T.mk x) := fun _ _ => ((p : Prop) → p → p)\n\
            def MA : M2 (@Two.a T) := (p : Prop) → p → p\n\
            def MB : M2 (@Two.b T) := (p : Prop) → p\n";
        let mut base = tactic::frontend();
        let errs = errors(src, &base.process_source(src));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        let text = export::write(&base.decls, None);
        assert!(export::replay(&text).is_accept(), "export::replay rejects the declarations");
        assert!(
            matches!(checker2::check_export_report(&text).verdict, checker2::Verdict::Accept),
            "checker2 rejects the declarations"
        );
        let conv = selfcheck::convert(&text, "NCBase");
        assert!(conv.stop.is_none(), "{:?}", conv.stop);
        // The record uses the checker's soundness and the consequences of
        // injectivity (`InjReplay`), not `NestedSound`.
        let mut fe = frontend_importing("import Selfcheck.Sound\nimport Selfcheck.InjReplay\n");
        let lean = conv.lean.replace("import Selfcheck.Decls\n", "");
        let errs = errors(&lean, &fe.process_source(&lean));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        let src = include_str!("NestedCollapse.lean");
        let errs = errors(src, &fe.process_source(src));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        for n in [
            "NestedCollapse.rec1_prop",
            "NestedCollapse.minors_eq_typed",
            "NestedCollapse.replays_bad_typed",
            "NestedCollapse.attack_blocked",
            "NestedCollapse.checker_rejects_bad",
        ] {
            assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
        }
        round_trip(&fe, "nested collapse");
    });
}
