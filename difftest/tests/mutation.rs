//! Differential fuzzing: mutate real exports at the term level (rewire an
//! application to an earlier expression, shift a de Bruijn index, swap a
//! sort's level) and require the kernel and checker2 to agree on
//! ACCEPT vs REJECT for every mutant. Mutants either checker cannot decide
//! (UNSUPPORTED/RESOURCE) are skipped.

use std::path::PathBuf;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn exports() -> Vec<(String, String)> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files = vec![root.join("stdlib/prelude.sexp")];
    let mut acc: Vec<PathBuf> =
        std::fs::read_dir(root.join("tests/corpus/accept")).unwrap().map(|e| e.unwrap().path()).collect();
    acc.sort();
    files.extend(acc);
    files
        .into_iter()
        .map(|f| {
            let mut d = sexp::Driver::new();
            assert!(d.run_file(&f).is_success());
            (f.display().to_string(), export::write(d.accepted(), None))
        })
        .collect()
}

/// Mutate one term-table line; `None` if the chosen line can't be mutated.
fn mutate(text: &str, r: &mut Rng) -> Option<String> {
    let lines: Vec<&str> = text.lines().collect();
    let candidates: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| l.starts_with("EA ") || l.starts_with("EV ") || l.starts_with("ES "))
        .map(|(i, _)| i)
        .collect();
    if candidates.is_empty() {
        return None;
    }
    let i = candidates[r.below(candidates.len())];
    let toks: Vec<&str> = lines[i].split(' ').collect();
    let id: u64 = toks[1].parse().ok()?;
    let new = match toks[0] {
        // EA id f a: rewire f or a to another earlier expression
        "EA" if id > 0 => {
            let pos = 2 + r.below(2);
            let mut t: Vec<String> = toks.iter().map(|s| s.to_string()).collect();
            t[pos] = (r.next() % id).to_string();
            t.join(" ")
        }
        // EV id k: shift the index
        "EV" => {
            let k: u64 = toks[2].parse().ok()?;
            let k2 = if k > 0 && r.below(2) == 0 { k - 1 } else { k + 1 };
            format!("EV {id} {k2}")
        }
        // ES id l: use level 0 or the level of another sort id-ish
        "ES" => {
            let l: u64 = toks[2].parse().ok()?;
            let l2 = if l == 0 { 1 } else { r.next() % (l + 1) };
            if l2 == l {
                return None;
            }
            format!("ES {id} {l2}")
        }
        _ => return None,
    };
    let mut out: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
    out[i] = new;
    Some(out.join("\n") + "\n")
}

fn decided_kernel(text: &str) -> Option<bool> {
    match export::replay(text).outcome {
        export::Outcome::Accept => Some(true),
        export::Outcome::Reject { .. } => Some(false),
        _ => None,
    }
}

fn decided_checker2(text: &str) -> Option<bool> {
    match checker2::check_export_report(text).verdict {
        checker2::Verdict::Accept => Some(true),
        checker2::Verdict::Reject { .. } => Some(false),
        _ => None,
    }
}

#[test]
fn mutants_get_the_same_verdict() {
    let scale: usize = std::env::var("DIFF_SCALE").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let (disagree, stats) = sexp::with_big_stack(move || {
        let exps = exports();
        let mut r = Rng(0x00c0_ffee_1234_5678);
        let (mut acc, mut rej, mut skipped) = (0, 0, 0);
        let mut disagree = Vec::new();
        for _ in 0..(300 * scale) {
            let (name, text) = &exps[r.below(exps.len())];
            let Some(m) = mutate(text, &mut r) else { continue };
            match (decided_kernel(&m), decided_checker2(&m)) {
                (Some(a), Some(b)) if a == b => {
                    if a {
                        acc += 1
                    } else {
                        rej += 1
                    }
                }
                (Some(a), Some(b)) => {
                    let path = std::env::temp_dir().join(format!("basalt-disagree-{}.export", disagree.len()));
                    let _ = std::fs::write(&path, &m);
                    disagree.push(format!("{name}: kernel accept={a}, checker2 accept={b}; mutant saved to {}", path.display()));
                }
                _ => skipped += 1,
            }
        }
        (disagree, (acc, rej, skipped))
    });
    eprintln!("mutants: {} accepted by both, {} rejected by both, {} skipped", stats.0, stats.1, stats.2);
    assert!(disagree.is_empty(), "{disagree:#?}");
    assert!(stats.1 > 50, "mutation produced too few rejections: {stats:?}");
}

/// The accepted case files of checker2 (`checker2/tests/cases`), which
/// exercise reducibility hints, Nat acceleration and evaluation through
/// shared states (the weak head normal form cache).
fn checker2_accepted_cases() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../checker2/tests/cases");
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    files
        .into_iter()
        .filter(|f| f.extension().is_some_and(|e| e == "export"))
        .filter_map(|f| {
            let text = std::fs::read_to_string(&f).ok()?;
            text.lines().nth(1).is_some_and(|l| l == "# expect: ACCEPT").then(|| (f.display().to_string(), text))
        })
        .collect()
}

/// The accepted case files with nested inductive types (built with the
/// test builder, and exported from `difftest/nested/*.lean` by `basalt`).
fn nested_accepted_cases() -> Vec<(String, String)> {
    let v: Vec<(String, String)> = checker2_accepted_cases()
        .into_iter()
        .filter(|(_, text)| text.lines().take(4).any(|l| l == "FEAT nested-inductive"))
        .collect();
    assert!(v.len() >= 20, "{}", v.len());
    v
}

/// Mutants of the nested exports: they exercise elimination, the
/// auxiliary block's admission, restoration and iota through `T.rec_k`.
#[test]
fn nested_mutants_get_the_same_verdict() {
    let scale: usize = std::env::var("DIFF_SCALE").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let (disagree, stats) = sexp::with_big_stack(move || {
        let exps = nested_accepted_cases();
        let mut r = Rng(0x005e_ed0f_0e57_ed00);
        let (mut acc, mut rej, mut skipped) = (0, 0, 0);
        let mut disagree = Vec::new();
        for _ in 0..(300 * scale) {
            let (name, text) = &exps[r.below(exps.len())];
            let Some(m) = mutate(text, &mut r) else {
                continue;
            };
            match (decided_kernel(&m), decided_checker2(&m)) {
                (Some(a), Some(b)) if a == b => {
                    if a {
                        acc += 1
                    } else {
                        rej += 1
                    }
                }
                (Some(a), Some(b)) => {
                    let path = std::env::temp_dir().join(format!("basalt-nested-disagree-{}.export", disagree.len()));
                    let _ = std::fs::write(&path, &m);
                    disagree.push(format!(
                        "{name}: kernel accept={a}, checker2 accept={b}; mutant saved to {}",
                        path.display()
                    ));
                }
                _ => skipped += 1,
            }
        }
        (disagree, (acc, rej, skipped))
    });
    eprintln!("nested mutants: {} accepted by both, {} rejected by both, {} skipped", stats.0, stats.1, stats.2);
    assert!(disagree.is_empty(), "{disagree:#?}");
    assert!(stats.1 > 50, "mutation produced too few rejections: {stats:?}");
}

#[test]
fn checker2_case_mutants_get_the_same_verdict() {
    let scale: usize = std::env::var("DIFF_SCALE").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let (disagree, stats) = sexp::with_big_stack(move || {
        let exps = checker2_accepted_cases();
        assert!(exps.len() >= 10, "{}", exps.len());
        let mut r = Rng(0x0bad_cafe_8765_4321);
        let (mut acc, mut rej, mut skipped) = (0, 0, 0);
        let mut disagree = Vec::new();
        for _ in 0..(300 * scale) {
            let (name, text) = &exps[r.below(exps.len())];
            let Some(m) = mutate(text, &mut r) else {
                continue;
            };
            match (decided_kernel(&m), decided_checker2(&m)) {
                (Some(a), Some(b)) if a == b => {
                    if a {
                        acc += 1
                    } else {
                        rej += 1
                    }
                }
                (Some(a), Some(b)) => {
                    let path = std::env::temp_dir().join(format!("basalt-case-disagree-{}.export", disagree.len()));
                    let _ = std::fs::write(&path, &m);
                    disagree.push(format!(
                        "{name}: kernel accept={a}, checker2 accept={b}; mutant saved to {}",
                        path.display()
                    ));
                }
                _ => skipped += 1,
            }
        }
        (disagree, (acc, rej, skipped))
    });
    eprintln!("case mutants: {} accepted by both, {} rejected by both, {} skipped", stats.0, stats.1, stats.2);
    assert!(disagree.is_empty(), "{disagree:#?}");
    assert!(stats.1 > 50, "mutation produced too few rejections: {stats:?}");
}

/// The extracted reference checker (`refcheck/`, proved sound in Basalt) as
/// a third checker on mutants of every corpus above: whenever the kernel and
/// `checker2` agree, it must give their verdict. It is sound by proof, so
/// an ACCEPT where both kernels reject would be a bug in a kernel or in the
/// trusted base of the extraction. It is not complete (its universe level
/// test is a sound but incomplete simplification, `selfcheck/README.md`),
/// so a REJECT where both accept is counted and printed, not a failure:
/// a mutated sort level such as `imax (u+1) (imax u u)` against
/// `imax (u+1) u` is one.
#[test]
fn refcheck_agrees_on_mutants() {
    let scale: usize = std::env::var("DIFF_SCALE").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let (unsound, incomplete, stats) = refcheck::with_stack(move || {
        let corpora = [
            (exports(), 0x00c0_ffee_1234_5678_u64),
            (checker2_accepted_cases(), 0x0bad_cafe_8765_4321),
            (nested_accepted_cases(), 0x005e_ed0f_0e57_ed00),
        ];
        let (mut acc, mut rej, mut skipped) = (0, 0, 0);
        let (mut unsound, mut incomplete) = (Vec::new(), Vec::new());
        for (exps, seed) in corpora {
            let mut r = Rng(seed ^ 0x5eed);
            for _ in 0..(50 * scale) {
                let (name, text) = &exps[r.below(exps.len())];
                let Some(m) = mutate(text, &mut r) else { continue };
                let (Some(a), Some(b)) = (decided_kernel(&m), decided_checker2(&m)) else {
                    skipped += 1;
                    continue;
                };
                if a != b {
                    skipped += 1;
                    continue;
                }
                match refcheck::check(&m, refcheck::FUEL) {
                    refcheck::Verdict::Accept if a => acc += 1,
                    refcheck::Verdict::Reject { .. } if !a => rej += 1,
                    refcheck::Verdict::Unsupported { .. } => skipped += 1,
                    v => {
                        let path = std::env::temp_dir().join(format!(
                            "basalt-refcheck-disagree-{}.export",
                            unsound.len() + incomplete.len()
                        ));
                        let _ = std::fs::write(&path, &m);
                        let msg = format!("{name}: kernels accept={a}, refcheck {v}; mutant saved to {}", path.display());
                        if a { incomplete.push(msg) } else { unsound.push(msg) }
                    }
                }
            }
        }
        (unsound, incomplete, (acc, rej, skipped))
    });
    eprintln!(
        "refcheck on mutants: {} accepted by all three, {} rejected by all three, {} skipped, {} incomplete",
        stats.0,
        stats.1,
        stats.2,
        incomplete.len()
    );
    for m in &incomplete {
        eprintln!("incomplete: {m}");
    }
    assert!(unsound.is_empty(), "{unsound:#?}");
    assert!(stats.0 >= 5 && stats.1 > 50, "too few mutants compared: {stats:?}");
    assert!(incomplete.len() * 20 <= stats.0 + stats.1, "too many incomplete answers: {incomplete:#?}");
}
