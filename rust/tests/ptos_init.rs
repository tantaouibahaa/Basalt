//! The checked-in translation of pt-os's Rust boot path
//! (`ptos-spec/PtOs/Generated/Init.lean`: `boot_primary` and what it calls
//! on the `virt` board, from `src/kernel.rs` and six more files) is what
//! `basalt-rust` makes of the pinned copies in `rust/tests/ptos-src`, and
//! the copies are the files whose hashes the translation records (the
//! unit's files and those of the frame allocator it calls). With
//! `PTOS_SRC` set to a pt-os checkout, the checkout's files must match too.

use basalt_rust::translate::{Unit, all_deps, recorded_hashes, sha256_hex, translate_unit};
use basalt_rust::units::PTOS_INIT;
use std::path::{Path, PathBuf};

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn generated(u: &Unit) -> String {
    std::fs::read_to_string(workspace().join(u.output)).expect("generated file")
}

fn check_hashes(u: &Unit, root: &Path) {
    let rec = recorded_hashes(&generated(u));
    assert_eq!(rec.len(), 1 + u.files.len() + all_deps(u).len(), "{}: {rec:?}", u.name);
    let mut files: Vec<&str> = vec![u.file];
    files.extend(u.files.iter().map(|f| f.file));
    for f in files {
        assert!(rec.iter().any(|(r, _)| r == f), "{f} is not recorded");
    }
    for (file, hash) in rec {
        let data = std::fs::read(root.join(&file)).unwrap_or_else(|e| panic!("{}: {e}", root.join(&file).display()));
        assert_eq!(sha256_hex(&data), hash, "{} differs from the translated source", root.join(&file).display());
    }
}

#[test]
fn copies_match_recorded_hashes() {
    check_hashes(&PTOS_INIT, &workspace().join(PTOS_INIT.copies));
}

#[test]
fn translation_is_up_to_date() {
    let u = &PTOS_INIT;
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

#[test]
fn ptos_checkout_matches() {
    match std::env::var_os("PTOS_SRC") {
        Some(dir) => check_hashes(&PTOS_INIT, Path::new(&dir)),
        None => println!("PTOS_SRC not set: not comparing with a pt-os checkout"),
    }
}
