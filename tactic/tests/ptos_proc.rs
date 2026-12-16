//! pt-os's process creation and reaping, as `basalt-rust` translates them
//! (`ptos-spec/PtOs/Generated/Mm.lean`: `process::spawn`, `Mm::setup_stack`,
//! `wait_child`, the counted `Arc<Process>` and its drop `Process.dropArc`),
//! and the system call layer over them: dropping a process reference is a
//! run of accepted steps (`ProcDrop.lean`), `wait_child` and `sys_wait` touch
//! only kernel objects (`WaitRust.lean`), `setup_stack` and `spawn` are runs
//! of accepted steps keeping `Mmu.Rel` (`StackRust.lean`, `SpawnRust.lean`,
//! `SyscallSpawn.lean`), `sys_kill`, `sys_setfg`, `sys_procinfo` and
//! `dispatch` too (`SyscallProc.lean`, `SyscallDispatch.lean`), and the
//! lifecycle protocol's drop discipline (`ProcLife.lean`): every module
//! elaborates, every declaration is kernel-checked, and the export round
//! trips through `export::replay` and `checker2` with the standard axioms
//! only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 12] = [
    "Rust.Std",
    "PtOs.Generated.Mm",
    "PtOs.SyscallInfo",
    "PtOs.ProcDrop",
    "PtOs.WaitRust",
    "PtOs.SyscallProc",
    "PtOs.StackRust",
    "PtOs.SpawnRust",
    "PtOs.SyscallSpawn",
    "PtOs.SyscallFs",
    "PtOs.SyscallDispatch",
    "PtOs.ProcLife",
];

const THEOREMS: [&str; 19] = [
    "PtOs.MmRust.dropArc_ran",
    "PtOs.MmRust.wait_child_uk",
    "PtOs.MmRust.sys_wait_uk",
    "PtOs.MmRust.sys_kill_ran",
    "PtOs.MmRust.sys_setfg_ran",
    "PtOs.MmRust.sys_procinfo_ran",
    "PtOs.MmRust.ran_dropList",
    "PtOs.MmRust.setup_stack_reach",
    "PtOs.MmRust.load_reachB",
    "PtOs.MmRust.live_drop",
    "PtOs.MmRust.free_pn",
    "PtOs.MmRust.spawn_done",
    "PtOs.MmRust.sys_spawn_split",
    "PtOs.MmRust.sys_spawn_done",
    "PtOs.MmRust.dispatch_done",
    "PtOs.ProcLife.inv_reach",
    "PtOs.ProcLife.last_drop",
    "PtOs.ProcLife.exited_no_mm",
    "PtOs.ProcLife.race",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_proc_round_trip() {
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
        round_trip(&fe, "ptos_proc");
        println!("round trip: {:?}", t.elapsed());
    });
}
