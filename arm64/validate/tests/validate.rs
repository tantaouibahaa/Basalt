//! The fast path on the checked-in vectors (every 6th; all with
//! `ARM64_VECTORS=all`), its agreement with the kernel,
//! negative controls, and the opcode classifier against the Lean decoder
//! (VECTORS.md §10). The full run is `ARM64_FULL=<vectors per opcode>`
//! (needs QEMU): `ARM64_FULL=100000 cargo test --release -p
//! basalt-arm64-validate --test validate -- full --nocapture`.

use arm64_validate::{check, full, model};
use basalt_arm64::cases::Rng;
use basalt_arm64::opcodes;
use basalt_arm64::vectors::VecFile;
use eval::Evaluator;
use kernel::Environment;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

/// The kernel environment of the loaded model (every declaration checked).
fn model_env() -> &'static Environment {
    static ENV: OnceLock<Environment> = OnceLock::new();
    ENV.get_or_init(|| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(|| model::load().expect("the model loads").env.clone())
            .unwrap()
            .join()
            .unwrap()
    })
}

fn files() -> Vec<VecFile> {
    let dir = model::root().join("arm64/vectors");
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "vec"))
        .collect();
    paths.sort();
    paths.iter().map(|p| VecFile::parse(&std::fs::read_to_string(p).unwrap()).unwrap()).collect()
}

fn threads() -> usize {
    std::thread::available_parallelism().map(|n| n.get()).unwrap_or(2).clamp(1, 16)
}

/// Run `f` on `n` threads with big stacks; collect the results.
fn par<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..n)
            .map(|k| {
                let f = &f;
                std::thread::Builder::new().stack_size(512 << 20).spawn_scoped(s, move || f(k)).unwrap()
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

#[test]
fn checked_in_vectors_pass_the_fast_path() {
    let env = model_env();
    let fs = files();
    // Every 6th vector of every file (all of them with `ARM64_VECTORS=all`).
    let stride = if std::env::var("ARM64_VECTORS").as_deref() == Ok("all") { 1 } else { 6 };
    let all: Vec<(usize, usize)> =
        fs.iter().enumerate().flat_map(|(i, f)| (0..f.vectors.len()).step_by(stride).map(move |k| (i, k))).collect();
    let n = threads();
    let t = std::time::Instant::now();
    let bad: Vec<String> = par(n, |k| {
        let ev = Evaluator::new(env).unwrap();
        let mut bad = vec![];
        for &(i, j) in all.iter().skip(k).step_by(n) {
            let (f, v) = (&fs[i], &fs[i].vectors[j]);
            let r = check::fast_verdict(&ev, v, &f.reserved);
            if r != check::Verdict::Agree {
                bad.push(format!("{} vector {}: {r:?} {:?}", f.class, v.index, check::diffs(&ev, v, &f.reserved)));
            }
        }
        bad
    })
    .into_iter()
    .flatten()
    .collect();
    eprintln!("{} vectors in {} files, {:.1?} on {n} threads", all.len(), fs.len(), t.elapsed());
    assert!(bad.is_empty(), "{} vectors fail:\n{}", bad.len(), bad[..bad.len().min(20)].join("\n"));
}

#[test]
fn the_kernel_agrees_with_the_fast_path_and_controls_fail() {
    let env = model_env();
    let fs = files();
    let per_file = 6;
    let n = threads();
    let bad: Vec<String> = par(n, |k| {
        let ev = Evaluator::new(env).unwrap();
        let mut bad = vec![];
        for (i, f) in fs.iter().enumerate() {
            for j in 0..per_file {
                if (i * per_file + j) % n != k {
                    continue;
                }
                let v = &f.vectors[(j * 997) % f.vectors.len()];
                let fast = check::fast_verdict(&ev, v, &f.reserved);
                let kern = check::kernel_verdict(env, v, &f.reserved);
                if fast != check::Verdict::Agree || kern != fast {
                    bad.push(format!("{} vector {}: fast {fast:?}, kernel {kern:?}", f.class, v.index));
                }
                let m = full::negative_control(v, &f.reserved).expect("a checked register");
                let (mf, mk) = (check::fast_verdict(&ev, &m, &f.reserved), check::kernel_verdict(env, &m, &f.reserved));
                if mf != check::Verdict::Disagree || mk != check::Verdict::Disagree {
                    bad.push(format!("{} vector {} (control): fast {mf:?}, kernel {mk:?}", f.class, v.index));
                }
            }
        }
        bad
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
fn the_classifier_matches_the_lean_decoder() {
    let env = model_env();
    // Every word of the checked-in vectors, every opcode's examples, and
    // random words (uniform, and within each major encoding group).
    let mut words: BTreeSet<u32> = files().iter().flat_map(|f| f.vectors.iter().flat_map(|v| v.insns.iter().map(|i| i.0))).collect();
    let mut rng = Rng::new(0x0dec0de);
    for _ in 0..6_000 {
        let w = rng.next_u64() as u32;
        words.insert(w);
        for op0 in [0x8u32, 0xa, 0x4, 0x5, 0x6, 0x7] {
            words.insert((w & !(0xf << 25)) | op0 << 25);
        }
    }
    let words: Vec<u32> = words.into_iter().collect();
    let n = threads();
    let results: Vec<(Vec<String>, BTreeMap<&'static str, u64>)> = par(n, |k| {
        let ev = Evaluator::new(env).unwrap();
        let mut bad = vec![];
        let mut seen = BTreeMap::new();
        for &w in words.iter().skip(k).step_by(n) {
            let o = opcodes::classify(w);
            *seen.entry(o.name).or_insert(0) += 1;
            match full::lean_ctor(&ev, w) {
                Ok(l) if l == o.ctor => {}
                r => bad.push(format!("{w:08x}: {} ({}), Lean {r:?}", o.name, o.ctor)),
            }
        }
        (bad, seen)
    });
    let mut seen: BTreeMap<&str, u64> = BTreeMap::new();
    let mut bad = vec![];
    for (b, s) in results {
        bad.extend(b);
        for (k, v) in s {
            *seen.entry(k).or_default() += v;
        }
    }
    assert!(bad.is_empty(), "{} words:\n{}", bad.len(), bad[..bad.len().min(30)].join("\n"));
    let missing: Vec<&str> = opcodes::ALL.iter().map(|o| o.name).filter(|n| !seen.contains_key(n)).collect();
    assert!(missing.is_empty(), "opcodes without a word: {missing:?}");
    eprintln!("{} words, {} opcodes", words.len(), seen.len());
}

/// The validation bar (needs QEMU; minutes to hours): `ARM64_FULL=<n>`
/// vectors per opcode.
#[test]
fn full() {
    let Some(n) = std::env::var("ARM64_FULL").ok().and_then(|s| s.parse::<usize>().ok()) else {
        eprintln!("SKIPPED: set ARM64_FULL=<vectors per opcode> to run the full validation");
        return;
    };
    assert!(basalt_arm64::qemu::available(), "QEMU and the LLVM tools are needed");
    let env = model_env();
    let cfg = full::Config { per_opcode: n, ..full::Config::default() };
    let r = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || full::run(env, &cfg, &|l| eprintln!("{l}")))
        .unwrap()
        .join()
        .unwrap()
        .expect("run");
    let text = full::render(&r, &full::Config { per_opcode: n, ..full::Config::default() });
    println!("{text}");
    assert!(r.ok(), "the full validation failed (see the report above)");
}
