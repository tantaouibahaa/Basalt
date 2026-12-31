//! The compiled Rust calls of pt-os's EL1 IRQ path on their bytes
//! (`ptos-spec/PtOs/RustCalls.lean`: `irq_stack_top` and `kernel::irq_exit`
//! extracted from the pinned ELF, tied to their `basalt-rust` translation,
//! and `el1_irq_round_trip` with their `Returns` hypotheses discharged):
//! every module elaborates, every declaration is kernel-checked, and the
//! export round trips through `export::replay` and `checker2` with the
//! standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order (the EL1 paths of `ptos_el1.rs` and the translated
/// Rust of `ptos_kernel.rs` first).
const MODULES: [&str; 6] = [
    "PtOs.El1",
    "PtOs.El1Rust",
    "PtOs.Generated.IrqStackTop",
    "PtOs.Generated.KernelIrqExit",
    "PtOs.InstrForms",
    "PtOs.RustCalls",
];

const THEOREMS: [&str; 14] = [
    "PtOs.exec_ldr_self",
    "PtOs.exec_ldrb",
    "PtOs.exec_cmpImm",
    "PtOs.hi_cmp",
    "PtOs.returns_of_call",
    "PtOs.returns_tail",
    "PtOs.ist_run",
    "PtOs.ist_panic",
    "PtOs.kx_quiet",
    "PtOs.kx_tail",
    "PtOs.irq_stack_top_bin",
    "PtOs.kernel_irq_exit_bin",
    "PtOs.resumed_of",
    "PtOs.el1_irq_round_trip_bin",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_rust_calls_round_trip() {
    big_stack(|| {
        let mut fe = with_stdlib();
        fe.search_path.push(root().join("rust"));
        fe.search_path.push(root().join("arm64/model"));
        fe.search_path.push(root().join("ptos-spec"));
        for m in MODULES {
            let t = std::time::Instant::now();
            load(&mut fe, m);
            println!("{m}: {:?}", t.elapsed());
        }
        for n in THEOREMS {
            assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
        }
        let t = std::time::Instant::now();
        round_trip(&fe, "ptos_rust_calls");
        println!("round trip: {:?}", t.elapsed());
    });
}
