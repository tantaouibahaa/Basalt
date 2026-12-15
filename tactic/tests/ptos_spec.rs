//! The pt-os isolation proof (`ptos-spec/PtOs/*.lean`, over the ARM64 model
//! in `arm64/model/`): every module elaborates, every declaration is
//! kernel-checked, and the export round trips through `export::replay` and
//! `checker2`.
//!
//! The concrete modules (`PtOs.Concrete`, `PtOs.Examples`) check pt-os's
//! actual tables, register values and sample walks by evaluation on 64-bit
//! values; they round trip like the rest.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// The symbolic modules, in dependency order.
const CORE: [&str; 10] = [
    "PtOs.Arith",
    "PtOs.Layout",
    "PtOs.Walk",
    "PtOs.Mem",
    "PtOs.AddressSpace",
    "PtOs.Tlb",
    "PtOs.System",
    "PtOs.Isolation",
    "PtOs.Step",
    "PtOs.El0Step",
];

/// The modules that evaluate concrete descriptors and register values.
const CONCRETE: [&str; 2] = ["PtOs.Concrete", "PtOs.Examples"];

/// The headline theorems.
const THEOREMS: [&str; 24] = [
    "PtOs.el0_isolation",
    "PtOs.el0_not_kernel",
    "PtOs.el0_not_table",
    "PtOs.el0_not_other",
    "PtOs.el0_kernel_tables",
    "PtOs.el1_no_user_exec",
    "PtOs.el1_fetch_text",
    "PtOs.el1_no_user_frame_exec",
    "PtOs.reachable_el1_no_user_frame_exec",
    "PtOs.run_el1_no_user_frame_exec",
    "PtOs.Concrete.rpi_kernelOk",
    "PtOs.Concrete.virt_kernelOk",
    "PtOs.Concrete.rust_desc_kl3",
    "PtOs.reachable_isolation",
    "PtOs.kstep_good",
    "PtOs.steps_good",
    "PtOs.el0_isolation_offset",
    "PtOs.memWrite_confined",
    "Arm64.Proofs.decode_sizes",
    "Arm64.Proofs.stepWith_el0",
    "PtOs.el0_step_confined",
    "PtOs.el0_step_kstep",
    "PtOs.run_isolation",
    "PtOs.run_step_confined",
];

fn with_spec() -> Frontend {
    let mut fe = with_stdlib();
    fe.search_path.push(root().join("arm64/model"));
    fe.search_path.push(root().join("ptos-spec"));
    fe
}

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_spec_round_trip() {
    big_stack(|| {
        let mut fe = with_spec();
        let t = std::time::Instant::now();
        for m in CORE.iter().chain(CONCRETE.iter()) {
            load(&mut fe, m);
        }
        println!("pt-os spec: {:?}", t.elapsed());
        for n in THEOREMS {
            assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
        }
        round_trip(&fe, "pt-os spec");
    });
}
