//! The checked-in translations of the Rust functions pt-os's exception
//! paths call (`ptos-spec/PtOs/Generated/{Arch,Percpu,Sched,User,Kernel}.lean`)
//! are what `basalt-rust` makes of the pinned copies of pt-os's sources in
//! `rust/tests/ptos-src`, and the copies are the files whose hashes the
//! translations record (each unit's file and those of the units it depends
//! on). With `PTOS_SRC` set to a pt-os checkout, the checkout's files must
//! match too (that is, the proofs are about the code in that checkout).

use basalt_rust::translate::{Unit, all_deps, recorded_hashes, sha256_hex, translate_unit};
use basalt_rust::units::{PTOS_ARCH, PTOS_KERNEL, PTOS_PERCPU, PTOS_SCHED, PTOS_USER};
use std::path::{Path, PathBuf};

const UNITS: [&Unit; 5] = [&PTOS_ARCH, &PTOS_PERCPU, &PTOS_SCHED, &PTOS_USER, &PTOS_KERNEL];

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn generated(u: &Unit) -> String {
    std::fs::read_to_string(workspace().join(u.output)).expect("generated file")
}

fn check_hashes(u: &Unit, root: &Path) {
    let rec = recorded_hashes(&generated(u));
    assert_eq!(rec.len(), 1 + all_deps(u).len(), "{}: {rec:?}", u.name);
    for (file, hash) in rec {
        let data = std::fs::read(root.join(&file)).unwrap_or_else(|e| panic!("{}: {e}", root.join(&file).display()));
        assert_eq!(sha256_hex(&data), hash, "{} differs from the translated source", root.join(&file).display());
    }
}

#[test]
fn copies_match_recorded_hashes() {
    for u in UNITS {
        check_hashes(u, &workspace().join(u.copies));
    }
}

#[test]
fn translation_is_up_to_date() {
    for u in UNITS {
        let text = translate_unit(u, &workspace().join(u.copies)).expect("translates");
        assert!(
            text == generated(u),
            "{} is not the translation of {}: run `basalt-rust {} --root {} --out {}`",
            u.output,
            u.copies,
            u.name,
            u.copies,
            u.output
        );
    }
}

#[test]
fn ptos_checkout_matches() {
    match std::env::var_os("PTOS_SRC") {
        Some(dir) => {
            for u in UNITS {
                check_hashes(u, Path::new(&dir));
            }
        }
        None => println!("PTOS_SRC not set: not comparing with a pt-os checkout"),
    }
}
