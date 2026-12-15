//! The EL0 exception paths of pt-os proved on the bytes of the kernel
//! (`ptos-spec/PtOs/Trap*.lean` over `arm64/model/Arm64/{FpExt,SymExec,SymTrap}.lean`):
//! every module elaborates, every declaration is kernel-checked, and the
//! export round trips through `export::replay` and `checker2`.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 14] = [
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
];

const THEOREMS: [&str; 22] = [
    "Arm64.xstep_conservative",
    "Arm64.qPair_words_undefined",
    "Arm64.takeException_el0",
    "Arm64.takeInterrupt_el0",
    "Arm64.eret_userPState",
    "PtOs.pu_run",
    "PtOs.re_run",
    "PtOs.vs_run",
    "PtOs.vi_run",
    "PtOs.sa_run",
    "PtOs.le_run",
    "PtOs.el0_exception_entry",
    "PtOs.el0_irq_entry",
    "PtOs.run_user_enter",
    "PtOs.el0_sync_exit",
    "PtOs.el0_irq_enter",
    "PtOs.el0_irq_resume",
    "PtOs.el0_irq_leave",
    "PtOs.syscall_round_trip",
    "PtOs.trap_path_kstep",
    "PtOs.el0_paths_good",
    "PtOs.vectors_layout",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn pt_vectors_round_trip() {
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
        round_trip(&fe, "pt_vectors");
        println!("round trip: {:?}", t.elapsed());
    });
}
