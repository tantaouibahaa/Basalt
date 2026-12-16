//! The checked-in vectors: they parse, refsim agrees with them, and (ignored
//! tests, needing the host CPU or QEMU) the runners reproduce them.

use basalt_arm64::oracle::{self, Runner};
use basalt_arm64::vectors::{Item, VecFile};
use basalt_arm64::{cases, fppair, isa, native, probe, qemu, refsim, sys};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn files() -> Vec<(String, String, VecFile)> {
    let mut out = vec![];
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir().join("vectors"))
        .expect("arm64/vectors")
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "vec"))
        .collect();
    paths.sort();
    for p in paths {
        let text = std::fs::read_to_string(&p).unwrap();
        let f = VecFile::parse(&text).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
        out.push((p.file_stem().unwrap().to_string_lossy().to_string(), text, f));
    }
    out
}

#[test]
fn checked_in_vectors_parse_and_are_canonical() {
    let fs = files();
    let classes: BTreeSet<&str> = fs.iter().map(|(n, _, _)| n.as_str()).collect();
    for c in basalt_arm64::suite::classes() {
        assert!(classes.contains(c), "no vectors for class {c}");
    }
    let mut total = 0;
    for (name, text, f) in &fs {
        assert_eq!(&f.class, name, "file name and CLASS");
        assert!(f.vectors.len() >= 500, "{name}: only {} vectors", f.vectors.len());
        // Writing the parsed file back gives the same bytes.
        let mut canon = f.clone();
        for v in &mut canon.vectors {
            v.canonicalize();
        }
        assert!(canon.write() == *text, "{name}: not in canonical form");
        total += f.vectors.len();
    }
    eprintln!("{total} vectors in {} files", fs.len());
}

#[test]
fn refsim_agrees_with_checked_in_vectors() {
    for (name, _, f) in files() {
        // refsim models everything but translated memory and the SIMD&FP
        // registers of the classes it was written for; the classes added
        // for the validation bar are checked against the model itself
        // (`arm64/validate`).
        if basalt_arm64::extra::CLASSES.contains(&name.as_str())
            || probe::CLASSES.contains(&name.as_str())
            || basalt_arm64::simd::CLASSES.contains(&name.as_str())
        {
            continue;
        }
        let strict = name != "mmu" && name != fppair::CLASS;
        let r = oracle::check_refsim(&f, strict);
        assert!(r.ok(), "{name}: {} disagreements, e.g.\n{}", r.failures.len(), r.failures[..r.failures.len().min(10)].join("\n"));
        if strict {
            assert_eq!(r.checked, f.vectors.len(), "{name}");
        }
    }
}

#[test]
fn qemu_nzcv_deviation_is_marked_and_refsim_keeps_nzcv() {
    // Every QEMU vector that takes an exception marks NZCV as a QEMU
    // deviation, and refsim (the architecture) leaves NZCV unchanged, as the
    // recorded SPSR_EL1 confirms.
    let mut seen = 0;
    for (_, _, f) in files().into_iter().filter(|(n, _, _)| n == "exc" || n == "excl") {
        for v in &f.vectors {
            let esr = v.post.iter().any(|i| matches!(i, Item::Sys(n, _) if n == "ESR_EL1"));
            let marked = v.unchecked.iter().any(|(n, why)| n == "NZCV" && why == "qemu-deviation");
            assert_eq!(esr, marked, "{} vector {}", f.class, v.index);
            if !esr {
                continue;
            }
            seen += 1;
            let pre = v.pre_state(&f.reserved);
            let post = v.post_state(&f.reserved);
            let spsr = post.sys["SPSR_EL1"];
            assert_eq!((spsr >> 28) as u8, pre.nzcv.unwrap());
            let sim = refsim::run_vector(&f, v).unwrap();
            assert_eq!(sim.nzcv, pre.nzcv);
        }
    }
    assert!(seen > 100);
}

#[test]
fn ptos_subset_coverage_claims_hold() {
    let text = std::fs::read_to_string(dir().join("isa/ptos-subset.txt")).unwrap();
    let subset = isa::parse_rendered(&text).unwrap();
    assert!(subset.instructions > 0 && subset.mnemonics.len() > 50);
    let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, _, f) in files() {
        for v in &f.vectors {
            for (_, t) in &v.insns {
                found.entry(name.clone()).or_default().insert(t.split(' ').next().unwrap().to_string());
            }
        }
    }
    for (_, m) in &subset.mnemonics {
        for c in isa::classes_for(m) {
            assert!(found.get(*c).is_some_and(|s| s.contains(m)), "`{m}` is claimed for class {c} but never generated");
        }
    }
}

/// Compare a regenerated file with the checked-in one, ignoring SOURCE.
fn same_vectors(a: &VecFile, b: &VecFile) {
    assert_eq!(a.vectors.len(), b.vectors.len());
    for (x, y) in a.vectors.iter().zip(&b.vectors) {
        assert_eq!(x, y, "{} vector {}", a.class, x.index);
    }
}

#[test]
#[ignore = "needs an AArch64 macOS host"]
fn native_regenerates_and_replays_integer_vectors() {
    assert!(native::available());
    for (name, _, f) in files().into_iter().filter(|(n, _, _)| cases::INT_CLASSES.contains(&n.as_str())) {
        let g = oracle::generate(&name, f.seed.unwrap(), f.vectors.len(), Runner::Native).unwrap();
        same_vectors(&g, &f);
        let r = oracle::check_replay(&f, Runner::Native).unwrap();
        assert!(r.ok(), "{name}: {:?}", &r.failures[..r.failures.len().min(5)]);
    }
}

#[test]
#[ignore = "needs qemu-system-aarch64 and LLVM"]
fn qemu_replays_every_vector_and_regenerates_system_vectors() {
    assert!(qemu::available());
    for (name, _, f) in files() {
        // Integer vectors were recorded natively: this is the native/QEMU
        // comparison.
        let r = oracle::check_replay(&f, Runner::Qemu).unwrap();
        assert!(r.ok(), "{name}: {} mismatches, e.g. {:?}", r.failures.len(), &r.failures[..r.failures.len().min(5)]);
        if sys::all_classes().contains(&name.as_str())
            || name == fppair::CLASS
            || basalt_arm64::simd::CLASSES.contains(&name.as_str())
            || probe::CLASSES.contains(&name.as_str())
        {
            let g = oracle::generate(&name, f.seed.unwrap(), f.vectors.len(), Runner::Qemu).unwrap();
            same_vectors(&g, &f);
        }
    }
}
