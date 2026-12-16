//! pt-os's boot path proved on the bytes of the kernel
//! (`ptos-spec/PtOs/Boot*.lean`): `_start`, `__pt_el_to_el1` at EL1, the
//! `BOOT_L1`/`BOOT_L2` patches, the `BOOT_L3` loop (all 512 iterations, by
//! induction), `__pt_cpu_setup` (the MMU on) and the `.bss` loop, to the
//! call of `boot_primary`; the state it leaves is `Good` (`init_good`) and
//! discharges `rel_boot`'s hypotheses about the model. Then the Rust code
//! from `boot_primary` to its call of `kernel_main`, as `basalt-rust`
//! translates it (`ptos-spec/PtOs/Generated/Init.lean`): it returns and is
//! `Kept` (`ptos-spec/PtOs/InitRust.lean`), and composed with the assembly
//! path it establishes `Mmu.Rel` from reset (`ptos-spec/PtOs/InitMain.lean`:
//! `init_rel`, `reset_to_rel`). Every module elaborates, every declaration
//! is kernel-checked, and the export round trips through `export::replay`
//! and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 23] = [
    "Rust.Core",
    "Rust.Arm",
    "Arm64.Program",
    "Arm64.SymExec",
    "Arm64.SymTrap",
    "PtOs.Concrete",
    "PtOs.Generated.PtStart",
    "PtOs.Generated.PtElToEl1",
    "PtOs.Generated.PtCpuSetup",
    "PtOs.Generated.PtBootL1",
    "PtOs.Generated.PtBootL2",
    "PtOs.BootSym",
    "PtOs.BootSpec",
    "PtOs.BootMem",
    "PtOs.BootWalk",
    "PtOs.BootSteps",
    "PtOs.BootLoop",
    "PtOs.MmuBoot",
    "PtOs.BootMain",
    "Rust.Std",
    "PtOs.Generated.Init",
    "PtOs.InitRust",
    "PtOs.InitMain",
];

const THEOREMS: [&str; 34] = [
    "PtOs.Boot.l1_data",
    "PtOs.Boot.l2_data",
    "PtOs.Boot.l3v_all",
    "PtOs.Boot.bootK_ok",
    "PtOs.Boot.bootK_mem",
    "PtOs.Boot.walk_boot",
    "PtOs.Boot.idT_on",
    "PtOs.Boot.fetchOn",
    "PtOs.Boot.segA",
    "PtOs.Boot.segB",
    "PtOs.Boot.segC",
    "PtOs.Boot.l3Loop",
    "PtOs.Boot.bssLoop",
    "PtOs.Boot.boot_reach",
    "PtOs.Boot.bss_zero",
    "PtOs.Boot.boot_correct",
    "PtOs.Boot.boot_good",
    "PtOs.Boot.boot_isolation",
    "PtOs.Boot.init_start",
    "PtOs.Boot.boot_pool",
    "PtOs.Boot.boot_l1",
    "PtOs.Boot.boot_rel",
    "PtOs.InitRust.pl011_init_total",
    "PtOs.InitRust.init_distributor_total",
    "PtOs.InitRust.init_cpu_total",
    "PtOs.InitRust.init_this_cpu_total",
    "PtOs.InitRust.frame_init_ok",
    "PtOs.InitRust.boot_primary_spec",
    "PtOs.InitRust.heap_not_protected",
    "PtOs.InitRust.heap_not_pool",
    "PtOs.InitRust.init_rel",
    "PtOs.InitRust.reset_to_rel",
    "PtOs.InitRust.link_elf",
    "PtOs.InitRust.reset_to_rel_elf",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_boot_round_trip() {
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
        round_trip(&fe, "ptos_boot");
        println!("round trip: {:?}", t.elapsed());
    });
}
