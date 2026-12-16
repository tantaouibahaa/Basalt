//! pt-os's process lifecycle on the translation
//! (`ptos-spec/PtOs/{SyscallLife,Lifecycle}.lean`): `dispatch` keeps the
//! calling process's invariants and changes the process objects only as
//! `LifeW` says, `process_main`'s prologue, run loop and end
//! (`exit_process`), the kernel's own `spawn` and `wait`, other kernel code
//! and switches keep the lifecycle invariant, which so holds in every
//! reachable state, and pt-os's v1 isolation theorem
//! (`ptos_v1_isolation`): from reset, every reachable state is
//! `Mmu.RelF`-related to a state of the isolation model satisfying `Good`.
//! Every module elaborates, every declaration is kernel-checked, and the
//! export round trips through `export::replay` and `checker2` with the
//! standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 2] = ["PtOs.SyscallLife", "PtOs.Lifecycle"];

const THEOREMS: [&str; 16] = [
    "PtOs.MmRust.spawn_post",
    "PtOs.MmRust.sys_wait_life",
    "PtOs.MmRust.dispatch_life",
    "PtOs.Life.ops_dispatch_life",
    "PtOs.Life.inv_life",
    "PtOs.Life.iter_life",
    "PtOs.Life.pre_life",
    "PtOs.Life.post_life",
    "PtOs.Life.spawnK_life",
    "PtOs.Life.waitK_life",
    "PtOs.Life.inv_kernel",
    "PtOs.Life.inv_switch",
    "PtOs.Life.reach_inv",
    "PtOs.Life.reach_pre",
    "PtOs.Life.inv_init",
    "PtOs.Life.ptos_v1_isolation",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_life_round_trip() {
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
        round_trip(&fe, "ptos_life");
        println!("round trip: {:?}", t.elapsed());
    });
}
