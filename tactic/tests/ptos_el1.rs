//! The EL1 vector entries of pt-os proved on the bytes of the kernel
//! (`ptos-spec/PtOs/El1*.lean`) and the chain from `__pt_run_user`'s `eret`
//! through user code to the vectors (`ptos-spec/PtOs/TrapChain.lean`): every
//! module elaborates, every declaration is kernel-checked, and the export
//! round trips through `export::replay` and `checker2`.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order (the EL0 paths of `ptos_vectors.rs` first).
const MODULES: [&str; 33] = [
    "Arm64.Program",
    "Arm64.FpExt",
    "Arm64.SymExec",
    "Arm64.SymTrap",
    "PtOs.Generated.PtVectors",
    "PtOs.Generated.PtRunUser",
    "PtOs.Generated.PtEretToUser",
    "PtOs.Generated.PtLeaveUser",
    "PtOs.Generated.PtEl0Sync",
    "PtOs.Generated.PtEl0Irq",
    "PtOs.TrapSpec",
    "PtOs.TrapSteps",
    "PtOs.El0Step",
    "PtOs.Trap",
    "PtOs.Generated.PtSyncEl1h",
    "PtOs.Generated.PtIrqEl1h",
    "PtOs.Generated.PtTrapReturn",
    "PtOs.Generated.PtFatal0",
    "PtOs.Generated.PtFatal1",
    "PtOs.Generated.PtFatal2",
    "PtOs.Generated.PtFatal3",
    "PtOs.Generated.PtFatal6",
    "PtOs.Generated.PtFatal7",
    "PtOs.Generated.PtFatal10",
    "PtOs.Generated.PtFatal11",
    "PtOs.Generated.PtFatal12",
    "PtOs.Generated.PtFatal13",
    "PtOs.Generated.PtFatal14",
    "PtOs.Generated.PtFatal15",
    "PtOs.El1Spec",
    "PtOs.El1Steps",
    "PtOs.El1",
    "PtOs.TrapChain",
];

const THEOREMS: [&str; 26] = [
    "PtOs.takeException_vector",
    "PtOs.takeInterrupt_vector",
    "PtOs.takeInterrupt_masked",
    "PtOs.eret_el1h",
    "PtOs.rs_run",
    "PtOs.tr_run",
    "PtOs.fatal_path",
    "PtOs.fatal_spin",
    "PtOs.fatal_keeps",
    "PtOs.el1_sync_fatal",
    "PtOs.el1_irq_enter",
    "PtOs.el1_irq_dispatch",
    "PtOs.el1_irq_exit",
    "PtOs.el1_irq_return",
    "PtOs.el1_irq_round_trip",
    "PtOs.el1_paths_good",
    "PtOs.el1_irq_tail_good",
    "PtOs.vectors_layout",
    "PtOs.xstep_el0",
    "PtOs.el0_run",
    "PtOs.user_run_trapped",
    "PtOs.user_irq_trapped",
    "PtOs.user_trap_exit",
    "PtOs.user_syscall_round_trip",
    "PtOs.user_irq_enter",
    "PtOs.syscall_round_trip",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn pt_el1_round_trip() {
    big_stack(|| {
        let mut fe = with_stdlib();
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
        round_trip(&fe, "pt_el1");
        println!("round trip: {:?}", t.elapsed());
    });
}
