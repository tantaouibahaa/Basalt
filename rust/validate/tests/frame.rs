//! pt-os's frame allocator, compiled by rustc, against its translation.
//! `RUST_VALIDATE_SEQS` sets the number of call sequences per profile.

use arm64_validate::check::{Verdict, kernel_bool};
use arm64_validate::model::{big_stack, process, root};
use basalt_arm64::cases::Rng;
use eval::Evaluator;
use kernel::Environment;
use rust_validate::frame::*;
use rust_validate::mutants::{BAD_CORE, FRAME};
use std::path::Path;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

fn read(p: &str) -> String {
    std::fs::read_to_string(root().join(p)).unwrap_or_else(|e| panic!("{p}: {e}"))
}

/// The namespace of mutant `k`'s copy of the translation.
fn mutant_ns(k: usize) -> String {
    format!("Mutant{k}.Frame")
}

/// The translation and its driver, and a copy of both for each mutant.
fn load() -> Environment {
    let mut fe = tactic_frontend();
    let text = read("ptos-spec/PtOs/Generated/Frame.lean");
    let driver = read("rust/validate/lean/frame.lean");
    process(&mut fe, "import PtOs.Generated.Frame\n").unwrap();
    process(&mut fe, &driver).unwrap();
    process(&mut fe, BAD_CORE).unwrap();
    for (k, m) in FRAME.iter().enumerate() {
        let copy = m.apply(&text).unwrap() + &driver;
        let copy = copy.replace("PtOs.Frame", &mutant_ns(k)).replace("import Rust.Core", "");
        process(&mut fe, &copy).unwrap_or_else(|e| panic!("\"{}\": {e}", m.bug));
    }
    fe.env.clone()
}

fn tactic_frontend() -> elab::Frontend {
    let mut fe = arm64_validate::model::load().expect("the standard library loads");
    fe.search_path.extend([root().join("rust"), root().join("ptos-spec")]);
    fe
}

fn env() -> &'static Environment {
    static ENV: OnceLock<Environment> = OnceLock::new();
    ENV.get_or_init(|| big_stack(load))
}

fn boards() -> Vec<(&'static str, Board)> {
    let mut v = vec![("high", HIGH)];
    if cfg!(target_os = "linux") {
        v.push(("virt", VIRT));
    }
    v
}

fn sequences(b: Board) -> Vec<Vec<Step>> {
    let n = std::env::var("RUST_VALIDATE_SEQS").map_or(300, |s| s.parse().expect("a number"));
    let mut rng = Rng::new(0xf4a3e);
    (0..n).map(|_| sequence(&mut rng, b, 20)).collect()
}

fn build(test: &str, name: &str, b: Board, ov: Overflow) -> Compiled {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("frame-{test}-{name}-{ov:?}"));
    Compiled::build(&dir, b, ov).unwrap_or_else(|e| panic!("{e}"))
}

/// `f` on each of `xs`, on at most four threads with big stacks.
fn par<X: Sync, T: Send>(xs: &[X], f: impl Fn(usize, &X) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(2, |n| n.get()).min(4);
    let mut out: Vec<(usize, T)> = std::thread::scope(|s| {
        let work = || {
            let mut done = vec![];
            loop {
                let i = next.fetch_add(1, Relaxed);
                let Some(x) = xs.get(i) else { return done };
                done.push((i, f(i, x)));
            }
        };
        let hs: Vec<_> = (0..threads)
            .map(|_| std::thread::Builder::new().stack_size(512 << 20).spawn_scoped(s, work).unwrap())
            .collect();
        hs.into_iter().flat_map(|h| h.join().expect("a worker panicked")).collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}

/// Both build profiles: overflow checks on, unoptimized, and off, optimized.
#[test]
fn compiled_code_agrees_with_its_translation() {
    let env = env();
    for (name, b) in boards() {
        let seqs = sequences(b);
        for ov in PROFILES {
            let rows = build("agree", name, b, ov).run(&seqs).unwrap();
            let work: Vec<_> = seqs.iter().zip(&rows).collect();
            let chunks: Vec<_> = work.chunks(25).collect();
            let bad = par(&chunks, |_, chunk| {
                let ev = Evaluator::new(env).unwrap();
                chunk.iter().find_map(|(s, compiled)| {
                    difference(s, compiled, &evaluate(&ev, "PtOs.Frame", b, ov, s).unwrap())
                })
            });
            if let Some(d) = bad.into_iter().flatten().next() {
                panic!("{name}, {ov:?}: {d}");
            }
            let calls: usize = rows.iter().map(Vec::len).sum();
            let panics = rows.iter().flatten().filter(|r| **r == [1]).count();
            println!("{name}, {ov:?}: {} sequences, {calls} calls, {panics} panics: all agree", seqs.len());
        }
    }
}

/// The kernel itself evaluates a few short sequences: the evaluator is not
/// the only witness.
#[test]
fn the_kernel_agrees_on_short_sequences() {
    let env = env();
    let mut rng = Rng::new(0x5407);
    let seqs: Vec<_> = (0..12).map(|_| sequence(&mut rng, HIGH, 3)).collect();
    for ov in PROFILES {
        let rows = build("kernel", "high", HIGH, ov).run(&seqs).unwrap();
        let work: Vec<_> = seqs.iter().zip(rows).collect();
        par(&work, |_, (s, r)| {
            assert_eq!(kernel_bool(env, &same_term("PtOs.Frame", HIGH, ov, s, r)), Verdict::Agree, "{s:x?}");
            let mut wrong = r.clone();
            *wrong.last_mut().unwrap().last_mut().unwrap() ^= 1;
            assert_eq!(kernel_bool(env, &same_term("PtOs.Frame", HIGH, ov, s, &wrong)), Verdict::Disagree, "{s:x?}");
        });
    }
}

/// The comparison catches every planted translator bug.
#[test]
fn planted_translator_bugs_are_caught() {
    let env = env();
    let seqs = sequences(HIGH);
    let runs: Vec<_> =
        PROFILES.iter().map(|&ov| (ov, build("planted", "high", HIGH, ov).run(&seqs).unwrap())).collect();
    let caught = par(FRAME, |k, _| {
        let ev = Evaluator::new(env).unwrap();
        runs.iter().find_map(|(ov, rows)| {
            let at = seqs.iter().zip(rows).position(|(s, compiled)| {
                let t = evaluate(&ev, &mutant_ns(k), HIGH, *ov, s).unwrap();
                difference(s, compiled, &t).is_some()
            })?;
            Some((*ov, at))
        })
    });
    for (m, c) in FRAME.iter().zip(&caught) {
        println!("{}: {c:?}", m.bug);
    }
    let missed: Vec<_> = FRAME.iter().zip(&caught).filter(|(_, c)| c.is_none()).map(|(m, _)| m.bug).collect();
    assert!(missed.is_empty(), "planted bugs not caught: {missed:#?}");
}
