//! The checked-in translation of pt-os's memory map
//! (`ptos-spec/PtOs/Generated/Mm.lean`) is what `basalt-rust` makes of
//! the pinned copies of pt-os's sources in `rust/tests/ptos-src`, and the
//! copies are the files whose hashes the translation records. With
//! `PTOS_SRC` set to a pt-os checkout, the checkout's files must match
//! too (that is, the proofs are about the code in that checkout).

use basalt_rust::translate::{all_deps, recorded_hashes, sha256_hex, translate_unit};
use basalt_rust::units::PTOS_MM;
use std::path::{Path, PathBuf};

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn generated() -> String {
    std::fs::read_to_string(workspace().join(PTOS_MM.output)).expect("generated file")
}

fn check_hashes(root: &Path) {
    let rec = recorded_hashes(&generated());
    assert_eq!(rec.len(), 1 + PTOS_MM.files.len() + all_deps(&PTOS_MM).len(), "{rec:?}");
    for (file, hash) in rec {
        let data = std::fs::read(root.join(&file)).unwrap_or_else(|e| panic!("{}: {e}", root.join(&file).display()));
        assert_eq!(sha256_hex(&data), hash, "{} differs from the translated source", root.join(&file).display());
    }
}

#[test]
fn copies_match_recorded_hashes() {
    check_hashes(&workspace().join(PTOS_MM.copies));
}

#[test]
fn translation_is_up_to_date() {
    let text = translate_unit(&PTOS_MM, &workspace().join(PTOS_MM.copies)).expect("translates");
    assert!(
        text == generated(),
        "{} is not the translation of {}: run `basalt-rust {} --root {} --out {}`",
        PTOS_MM.output,
        PTOS_MM.copies,
        PTOS_MM.name,
        PTOS_MM.copies,
        PTOS_MM.output
    );
}

#[test]
fn ptos_checkout_matches() {
    match std::env::var_os("PTOS_SRC") {
        Some(dir) => check_hashes(Path::new(&dir)),
        None => println!("PTOS_SRC not set: not comparing with a pt-os checkout"),
    }
}
