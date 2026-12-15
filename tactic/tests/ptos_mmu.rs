//! pt-os's page tables (`src/arch/mmu.rs`), translated by `basalt-rust`
//! (`ptos-spec/PtOs/Generated/Mmu.lean` over `rust/Rust/{Core,Arm}.lean`),
//! refine the model of `ptos-spec/PtOs/{AddressSpace,System}.lean`
//! (`ptos-spec/PtOs/{MmuBits,MmuRefine}.lean`): every module elaborates,
//! every declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 13] = [
    "Rust.Core",
    "Rust.Arm",
    "PtOs.Generated.Frame",
    "PtOs.Generated.Mmu",
    "PtOs.FrameRuns",
    "PtOs.MmuBits",
    "PtOs.MmuRefine",
    "PtOs.MmuAsid",
    "PtOs.MmuNew",
    "PtOs.MmuDrop",
    "PtOs.MmuSafe",
    "PtOs.MmuIcache",
    "PtOs.MmuBoot",
];

const THEOREMS: [&str; 31] = [
    "Rust.Arm.run_append",
    "Rust.Arm.tlbiVae1is_exec",
    "Rust.Arm.tlbiAside1is_exec",
    "Rust.Arm.tlbiVmalle1is_exec",
    "Rust.Arm.decode_tlbi_vae1is",
    "PtOs.MmuBits.readUsize_desc",
    "PtOs.MmuBits.writeUsize_slot",
    "PtOs.Mmu.l2_spec",
    "PtOs.Mmu.pte_read",
    "PtOs.Mmu.pte_alloc_rel",
    "PtOs.Mmu.alloc_frame_zero",
    "PtOs.Mmu.pageEntry_val",
    "PtOs.Mmu.flushArg_val",
    "PtOs.Mmu.unmap_refines",
    "PtOs.Mmu.map_aligned",
    "PtOs.Mmu.map_refines",
    "PtOs.pageCount_le",
    "PtOs.Mmu.asid_alloc_some",
    "PtOs.Mmu.asid_alloc_none",
    "PtOs.Mmu.asid_free_spec",
    "PtOs.Mmu.new_refines",
    "PtOs.Mmu.drop_refines",
    "PtOs.Mmu.pages_inc",
    "PtOs.Mmu.pages_dec",
    "PtOs.Mmu.alloc_frame_ok",
    "PtOs.Mmu.pte_ok",
    "PtOs.Mmu.map_ok",
    "PtOs.Mmu.unmap_ok",
    "PtOs.Mmu.sync_icache_ok",
    "PtOs.Mmu.rel_boot",
    "PtOs.Mmu.handle_asid_inj",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_mmu_round_trip() {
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
        round_trip(&fe, "ptos_mmu");
        println!("round trip: {:?}", t.elapsed());
    });
}
