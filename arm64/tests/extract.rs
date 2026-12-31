//! The checked-in `ptos-spec/PtOs/Generated/*.lean` (`__pt_switch`,
//! `__pt_thread_entry`, the vector table and the EL0 entry/exit code, the
//! boot path and the boot tables' initial contents, the compiled
//! `irq_stack_top` and `kernel::irq_exit`) are exactly what `arm64-oracle extract` produces from the ELF they record (skipped when
//! that ELF is not present; `PTOS_ELF` overrides where to read it, the
//! recorded path must still match). Its disassembly comments agree with
//! `llvm-objdump` when LLVM is installed.

use basalt_arm64::cfg::closure_files;
use basalt_arm64::extract::{extract, extract_data, recorded_elf_path, render_lean, render_lean_data};
use basalt_arm64::tools;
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

/// The vector table and the EL0 entry/exit code: symbol,
/// generated file, Lean base name, number of words.
const TRAP_CODE: [(&str, &str, &str, usize); 21] = [
    ("__pt_vectors", "PtVectors.lean", "ptVectors", 483),
    ("__pt_run_user", "PtRunUser.lean", "ptRunUser", 13),
    ("__pt_eret_to_user", "PtEretToUser.lean", "ptEretToUser", 40),
    ("__pt_leave_user", "PtLeaveUser.lean", "ptLeaveUser", 15),
    ("__pt_el0_sync", "PtEl0Sync.lean", "ptEl0Sync", 42),
    ("__pt_el0_irq", "PtEl0Irq.lean", "ptEl0Irq", 56),
    ("__pt_sync_el1h", "PtSyncEl1h.lean", "ptSyncEl1h", 41),
    ("__pt_irq_el1h", "PtIrqEl1h.lean", "ptIrqEl1h", 45),
    ("__pt_trap_return", "PtTrapReturn.lean", "ptTrapReturn", 40),
    ("__pt_fatal_0", "PtFatal0.lean", "ptFatal0", 41),
    ("__pt_fatal_1", "PtFatal1.lean", "ptFatal1", 41),
    ("__pt_fatal_2", "PtFatal2.lean", "ptFatal2", 41),
    ("__pt_fatal_3", "PtFatal3.lean", "ptFatal3", 41),
    ("__pt_fatal_6", "PtFatal6.lean", "ptFatal6", 41),
    ("__pt_fatal_7", "PtFatal7.lean", "ptFatal7", 41),
    ("__pt_fatal_10", "PtFatal10.lean", "ptFatal10", 41),
    ("__pt_fatal_11", "PtFatal11.lean", "ptFatal11", 41),
    ("__pt_fatal_12", "PtFatal12.lean", "ptFatal12", 41),
    ("__pt_fatal_13", "PtFatal13.lean", "ptFatal13", 41),
    ("__pt_fatal_14", "PtFatal14.lean", "ptFatal14", 41),
    ("__pt_fatal_15", "PtFatal15.lean", "ptFatal15", 41),
];

#[test]
fn trap_code_reextracts_identically() {
    let (_, text) = generated();
    let recorded = recorded_elf_path(&text).expect("header records the ELF path");
    let Some(data) = elf_bytes(&recorded) else { return };
    for (sym, file, base, n) in TRAP_CODE {
        let (p, text) = generated_file(file);
        assert_eq!(recorded_elf_path(&text).as_deref(), Some(recorded.as_str()), "{file}: same ELF as PtSwitch.lean");
        let x = extract(&data, sym).expect("extract");
        assert!(render_lean(&x, &recorded, "PtOs", base) == text, "{} is stale (sha256 {})", p.display(), x.sha256);
        assert_eq!(x.words.len(), n, "{sym}");
    }
}

/// The boot path: symbol, generated file, Lean base name,
/// number of words, number of instruction words (`__pt_cpu_setup` ends in
/// its literal pool, which `llvm-objdump` does not disassemble).
const BOOT_CODE: [(&str, &str, &str, usize, usize); 3] = [
    ("_start", "PtStart.lean", "ptStart", 65, 65),
    ("__pt_el_to_el1", "PtElToEl1.lean", "ptElToEl1", 43, 43),
    ("__pt_cpu_setup", "PtCpuSetup.lean", "ptCpuSetup", 42, 30),
];

/// The boot tables' initial contents: symbol, generated file, Lean base
/// name.
const BOOT_DATA: [(&str, &str, &str); 2] =
    [("BOOT_L1", "PtBootL1.lean", "ptBootL1"), ("BOOT_L2", "PtBootL2.lean", "ptBootL2")];

#[test]
fn boot_reextracts_identically() {
    let (_, text) = generated();
    let recorded = recorded_elf_path(&text).expect("header records the ELF path");
    let Some(data) = elf_bytes(&recorded) else { return };
    for (sym, file, base, n, _) in BOOT_CODE {
        let (p, text) = generated_file(file);
        assert_eq!(recorded_elf_path(&text).as_deref(), Some(recorded.as_str()), "{file}: same ELF as PtSwitch.lean");
        let x = extract(&data, sym).expect("extract");
        assert!(render_lean(&x, &recorded, "PtOs", base) == text, "{} is stale (sha256 {})", p.display(), x.sha256);
        assert_eq!(x.words.len(), n, "{sym}");
    }
    for (sym, file, base) in BOOT_DATA {
        let (p, text) = generated_file(file);
        assert_eq!(recorded_elf_path(&text).as_deref(), Some(recorded.as_str()), "{file}: same ELF as PtSwitch.lean");
        let x = extract_data(&data, sym).expect("extract");
        assert!(render_lean_data(&x, &recorded, "PtOs", base) == text, "{} is stale (sha256 {})", p.display(), x.sha256);
        assert_eq!(x.quads.len(), 512, "{sym}");
    }
}

/// Compiled Rust functions the IRQ path calls (`ptos-spec/PtOs/RustCalls.lean`):
/// mangled symbol, generated file, Lean base name, number of words.
const RUST_CODE: [(&str, &str, &str, usize); 5] = [
    ("_RNvNtNtCsqYqTX1usE1_18preemptive_threads5sched6percpu13irq_stack_top", "IrqStackTop.lean", "irqStackTop", 13),
    ("_RNvNtCsqYqTX1usE1_18preemptive_threads6kernel8irq_exit", "KernelIrqExit.lean", "kernelIrqExit", 6),
    // `ptos-spec/PtOs/El0IrqBin.lean`.
    ("_RNvNtNtCsqYqTX1usE1_18preemptive_threads4arch4user13el0_irq_leave", "El0IrqLeave.lean", "el0IrqLeave", 22),
    // `ptos-spec/PtOs/FrameBin.lean`.
    ("_RNvNtNtCsqYqTX1usE1_18preemptive_threads3mem5frame14try_free_frame", "TryFreeFrame.lean", "tryFreeFrame", 71),
    // `ptos-spec/PtOs/UnmapBin.lean`.
    (
        "_RNvMs_NtNtCsqYqTX1usE1_18preemptive_threads4arch3mmuNtB4_12AddressSpace5unmap",
        "SpaceUnmap.lean",
        "addressSpaceUnmap",
        61,
    ),
];

/// Symbols whose addresses the proofs about `RUST_CODE` name as numbers:
/// `IRQ_STACKS` (what `adr` in `irq_stack_top` computes) and
/// `schedule_impl` (the target of `irq_exit`'s tail call), and
/// `irq_dispatch` (called by `__pt_el0_irq` and `__pt_irq_el1h`).
const RUST_SYMBOLS: [(&str, u64); 16] = [
    ("_RNvNtNtCsqYqTX1usE1_18preemptive_threads5sched6percpu10IRQ_STACKS", 0x40120030),
    ("_RNvNtCsqYqTX1usE1_18preemptive_threads5sched13schedule_impl", 0x40089220),
    ("_RNvNtCsqYqTX1usE1_18preemptive_threads6kernel12irq_dispatch", 0x4008f330),
    // The link-time facts of the Rust boot path (`PtOs.InitRust.Link`,
    // `PtOs.InitRust.InHeap`, `initElf`, `mmuElf`, `kregion`, `ktext`).
    ("__kernel_start", 0x40080000),
    ("__text_end", 0x400ab000),
    ("__kernel_end", 0x44171000),
    ("__heap_start", 0x40171000),
    ("__heap_end", 0x44171000),
    ("BOOT_L1", 0x40118000),
    ("BOOT_L2", 0x40119000),
    ("BOOT_L3", 0x4011a000),
    ("_RNvNtNtCsqYqTX1usE1_18preemptive_threads5sched6percpu6PERCPU", 0x4011b1b0),
    // `PtOs.FrameBin.poolAddr`, `tryFree`.
    ("_RNvNtNtCsqYqTX1usE1_18preemptive_threads3mem5frame4POOL", 0x4011c000),
    ("_RNvNtNtCsqYqTX1usE1_18preemptive_threads3mem5frame14try_free_frame", 0x4008be70),
    // `PtOs.FrameBin.unmapB`.
    ("_RNvMs_NtNtCsqYqTX1usE1_18preemptive_threads4arch3mmuNtB4_12AddressSpace5unmap", 0x4008bf90),
    ("_RNvNtCsqYqTX1usE1_18preemptive_threads6kernel12boot_primary", 0x4008e890),
];

#[test]
fn rust_code_reextracts_identically() {
    let (_, text) = generated();
    let recorded = recorded_elf_path(&text).expect("header records the ELF path");
    let Some(data) = elf_bytes(&recorded) else { return };
    for (sym, file, base, n) in RUST_CODE {
        let (p, text) = generated_file(file);
        assert_eq!(recorded_elf_path(&text).as_deref(), Some(recorded.as_str()), "{file}: same ELF as PtSwitch.lean");
        let x = extract(&data, sym).expect("extract");
        assert!(render_lean(&x, &recorded, "PtOs", base) == text, "{} is stale (sha256 {})", p.display(), x.sha256);
        assert_eq!(x.words.len(), n, "{sym}");
    }
    let elf = basalt_arm64::elf::Elf::parse(&data).expect("parse");
    for (sym, addr) in RUST_SYMBOLS {
        assert_eq!(elf.symbol(sym).map(|s| s.value), Some(addr), "{sym}");
    }
}

/// The call closure of `irq_dispatch` and `schedule_impl` (`ptos-spec/PtOs/Generated/Bin/`,
/// `arm64-oracle closure`): the roots, the sinks (substrings of the
/// functions that do not return) and the external functions.
const CLOSURE_ROOTS: [&str; 2] = [
    "_RNvNtCsqYqTX1usE1_18preemptive_threads6kernel12irq_dispatch",
    "_RNvNtCsqYqTX1usE1_18preemptive_threads5sched13schedule_impl",
];
const CLOSURE_SINKS: [&str; 4] = ["9panicking", "expect_failed", "unwrap_failed", "handle_error"];
const CLOSURE_EXTERNS: [&str; 1] = ["__pt_switch"];

#[test]
fn closure_reextracts_identically() {
    let (_, text) = generated();
    let recorded = recorded_elf_path(&text).expect("header records the ELF path");
    let Some(data) = elf_bytes(&recorded) else { return };
    let roots: Vec<String> = CLOSURE_ROOTS.iter().map(|s| s.to_string()).collect();
    let sinks: Vec<String> = CLOSURE_SINKS.iter().map(|s| s.to_string()).collect();
    let externs: Vec<String> = CLOSURE_EXTERNS.iter().map(|s| s.to_string()).collect();
    let (c, files, cfg) = closure_files(&data, &recorded, &roots, "PtOs.Bin", &sinks, &externs).expect("closure");
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../ptos-spec/PtOs/Generated/Bin");
    for (name, t) in &files {
        let p = dir.join(name);
        let old = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
        assert!(&old == t, "{} is stale; re-run `arm64-oracle closure`", p.display());
    }
    let p = dir.join("closure.cfg");
    let old = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    assert!(old == cfg, "{} is stale", p.display());
    // Every function file in the directory is one of the closure's.
    let n = std::fs::read_dir(&dir).unwrap().filter(|e| e.as_ref().unwrap().path().extension().is_some_and(|x| x == "lean")).count();
    assert_eq!(n, files.len());
    assert_eq!(c.funcs.len(), 16);
    assert_eq!(c.funcs[0].words.len(), 564);
    assert_eq!(c.funcs[1].words.len(), 634);
}

/// Our disassembly comments of `file` against `llvm-objdump` on `sym`
/// (which prints runs of zero words as `...` and a lone one as `udf #0x0`,
/// so zero words are skipped).
fn objdump_matches(objdump: &std::path::Path, path: &str, sym: &str, file: &str) {
    objdump_matches_upto(objdump, path, sym, file, usize::MAX);
}

/// The same, for the first `code` words of `file` only (a lone zero word
/// among them prints as `udf #0x0` on both sides).
fn objdump_matches_upto(objdump: &std::path::Path, path: &str, sym: &str, file: &str, code: usize) {
    let (_, text) = generated_file(file);
    let out = std::process::Command::new(objdump)
        .args(["-d", "--no-show-raw-insn", &format!("--disassemble-symbols={sym}"), path])
        .output()
        .expect("run llvm-objdump");
    let dump = String::from_utf8_lossy(&out.stdout);
    let norm = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    let theirs: Vec<String> = dump
        .lines()
        .filter_map(|l| l.split_once(":\t").or_else(|| l.split_once(": ")))
        .filter(|(a, _)| a.trim().len() == 8 && u64::from_str_radix(a.trim(), 16).is_ok())
        .map(|(_, i)| norm(i.split("//").next().unwrap_or("").split(" <").next().unwrap_or("")))
        .filter(|i| code != usize::MAX || i != "udf #0x0")
        .collect();
    let ours: Vec<String> = text
        .lines()
        .filter_map(|l| l.split_once(" -- "))
        .take(code)
        .filter(|(w, _)| code != usize::MAX || !w.trim().trim_end_matches(',').ends_with("0x00000000"))
        .filter_map(|(_, c)| c.split_once(": ").map(|(_, i)| norm(i)))
        .collect();
    assert!(!ours.is_empty(), "{file}");
    assert_eq!(ours, theirs, "{sym}");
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
    objdump_matches(&objdump, &path, "__pt_switch", "PtSwitch.lean");
    for (sym, file, _, _) in TRAP_CODE.iter().chain(RUST_CODE.iter()) {
        objdump_matches(&objdump, &path, sym, file);
    }
    for (sym, file, _, _, code) in BOOT_CODE {
        objdump_matches_upto(&objdump, &path, sym, file, code);
    }
}
