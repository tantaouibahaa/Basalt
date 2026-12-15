//! The checked-in `ptos-spec/PtOs/Generated/{PtSwitch,PtThreadEntry}.lean`
//! are exactly what `arm64-oracle extract` produces from the ELF they record (skipped when
//! that ELF is not present; `PTOS_ELF` overrides where to read it, the
//! recorded path must still match). Its disassembly comments agree with
//! `llvm-objdump` when LLVM is installed.

use prover_arm64::extract::{extract, recorded_elf_path, render_lean};
use prover_arm64::tools;
use std::path::PathBuf;

fn generated_file(name: &str) -> (PathBuf, String) {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../ptos-spec/PtOs/Generated").join(name);
    let t = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    (p, t)
}

fn generated() -> (PathBuf, String) {
    generated_file("PtSwitch.lean")
}

fn elf_bytes(recorded: &str) -> Option<Vec<u8>> {
    let path = std::env::var("PTOS_ELF").unwrap_or_else(|_| recorded.to_string());
    match std::fs::read(&path) {
        Ok(d) => Some(d),
        Err(_) => {
            eprintln!("SKIPPED: {path} not found (build pt-os or set PTOS_ELF)");
            None
        }
    }
}

#[test]
fn pt_switch_reextracts_identically() {
    let (p, text) = generated();
    let recorded = recorded_elf_path(&text).expect("header records the ELF path");
    let Some(data) = elf_bytes(&recorded) else { return };
    let x = extract(&data, "__pt_switch").expect("extract");
    let again = render_lean(&x, &recorded, "PtOs", "ptSwitch");
    assert!(
        again == text,
        "{} is stale: the ELF (sha256 {}) no longer gives the same words; re-run `arm64-oracle extract` and re-check the proofs",
        p.display(),
        x.sha256
    );
    assert_eq!(x.words.len(), 43);
    assert_eq!(*x.words.last().unwrap(), 0xd65f03c0, "ends in `ret`");
    let (p, text) = generated_file("PtThreadEntry.lean");
    let x = extract(&data, "__pt_thread_entry").expect("extract");
    assert!(render_lean(&x, &recorded, "PtOs", "ptThreadEntry") == text, "{} is stale", p.display());
}

#[test]
fn disassembly_matches_llvm_objdump() {
    let (_, text) = generated();
    let recorded = recorded_elf_path(&text).expect("header");
    let Some(objdump) = tools::find("llvm-objdump") else {
        eprintln!("SKIPPED: llvm-objdump not found");
        return;
    };
    let path = std::env::var("PTOS_ELF").unwrap_or(recorded);
    if !std::path::Path::new(&path).exists() {
        eprintln!("SKIPPED: {path} not found");
        return;
    }
    let out = std::process::Command::new(objdump)
        .args(["-d", "--no-show-raw-insn", "--disassemble-symbols=__pt_switch", &path])
        .output()
        .expect("run llvm-objdump");
    let dump = String::from_utf8_lossy(&out.stdout);
    let norm = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    let theirs: Vec<String> = dump
        .lines()
        .filter_map(|l| l.split_once(":\t").or_else(|| l.split_once(": ")))
        .filter(|(a, _)| a.trim().len() == 8 && u64::from_str_radix(a.trim(), 16).is_ok())
        .map(|(_, i)| norm(i.split("//").next().unwrap_or("")))
        .collect();
    let ours: Vec<String> = text
        .lines()
        .filter_map(|l| l.split_once(" -- "))
        .filter_map(|(_, c)| c.split_once(": ").map(|(_, i)| norm(i)))
        .collect();
    assert_eq!(ours.len(), 43);
    assert_eq!(ours, theirs);
}
