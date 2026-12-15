//! The Rust functions pt-os's exception paths call (`irq_stack_top`,
//! `el0_irq_leave`, `irq_exit`, with `set_address_space` and `load_ttbr0`),
//! translated by `basalt-rust` (`ptos-spec/PtOs/Generated/{Arch,Percpu,
//! Sched,User,Kernel}.lean`), act on the ARM64 model as the isolation
//! theorem's steps (`ptos-spec/PtOs/El1Rust.lean`): every module elaborates,
//! every declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 11] = [
    "Rust.Core",
    "Rust.Arm",
    "PtOs.Generated.Frame",
    "PtOs.Generated.Mmu",
    "PtOs.Generated.Arch",
    "PtOs.Generated.Percpu",
    "PtOs.Generated.Sched",
    "PtOs.Generated.User",
    "PtOs.Generated.Kernel",
    "PtOs.MmuRefine",
    "PtOs.El1Rust",
];

const THEOREMS: [&str; 29] = [
    "Rust.Field.set_same",
    "Rust.Field.set_other",
    "Rust.Arm.daifSet_exec",
    "Rust.Arm.daifClr_exec",
    "Rust.Arm.msrDaif_exec",
    "Rust.Arm.decode_daifset2",
    "Rust.Arm.decode_msr_daif",
    "PtOs.El1Rust.run_steps",
    "PtOs.El1Rust.accepted_steps",
    "PtOs.El1Rust.this_cpu_ok",
    "PtOs.El1Rust.irq_stack_top_ok",
    "PtOs.El1Rust.irq_stack_top_panic",
    "PtOs.El1Rust.take_user_interrupt_ok",
    "PtOs.El1Rust.take_user_interrupt_sched",
    "PtOs.El1Rust.el0_irq_leave_ok",
    "PtOs.El1Rust.el0_irq_leave_steps",
    "PtOs.El1Rust.kernel_ttbr0_ok",
    "PtOs.El1Rust.load_ttbr0_cases",
    "PtOs.El1Rust.load_ttbr0_ok",
    "PtOs.El1Rust.set_address_space_ok",
    "PtOs.El1Rust.set_address_space_tcb",
    "PtOs.El1Rust.set_address_space_steps",
    "PtOs.El1Rust.ttbr0_ok",
    "PtOs.El1Rust.irq_exit_cases",
    "PtOs.El1Rust.irq_exit_quiet",
    "PtOs.El1Rust.irq_exit_sched",
    "PtOs.El1Rust.irq_exit_steps",
    "PtOs.El1Rust.kernel_irq_exit_cases",
    "PtOs.El1Rust.schedOk_rel",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_kernel_round_trip() {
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
        round_trip(&fe, "ptos_kernel");
        println!("round trip: {:?}", t.elapsed());
    });
}
