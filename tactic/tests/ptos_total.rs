//! Total correctness where pt-os's isolation depends on it
//! (`ptos-spec/PtOs/{FrameList,MmuTotal,MmuLife,MmTotal,SchedTotal,KernelFree}.lean`):
//! the frame allocator's free list stays intact in every reachable state,
//! from `frame::init` through every allocator call and every memory write
//! that leaves free frames alone, and connected to the boot path; so
//! `alloc_frame`, `AddressSpace::{map, unmap, new}`, `Drop for
//! AddressSpace`, `Mm::map_region` and `Mm::sbrk` return (no panic, no
//! undefined behaviour) in every such state, and `schedule_impl` returns
//! under stated conditions. Every module elaborates, every declaration is
//! kernel-checked, and the export round trips through `export::replay` and
//! `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 6] = [
    "PtOs.FrameList",
    "PtOs.MmuTotal",
    "PtOs.MmuLife",
    "PtOs.MmTotal",
    "PtOs.SchedTotal",
    "PtOs.KernelFree",
];

const THEOREMS: [&str; 39] = [
    "PtOs.Frame.frames_len_le",
    "PtOs.Frame.le64_writeUsize",
    "PtOs.Frame.freeList_init",
    "PtOs.Frame.freeList_alloc",
    "PtOs.Frame.freeList_tryFree",
    "PtOs.Frame.freeList_free",
    "PtOs.Frame.freeList_mem",
    "PtOs.Frame.freeList_owner",
    "PtOs.Frame.alloc_frame_total",
    "PtOs.Frame.free_lt",
    "PtOs.Frame.free_frame_total",
    "PtOs.Frame.safeRuns_inv",
    "PtOs.Frame.safeRuns_alloc",
    "PtOs.Frame.safeRuns_free",
    "PtOs.Frame.safeRuns_runs",
    "PtOs.Mmu.relF_boot",
    "PtOs.Mmu.map_total",
    "PtOs.Mmu.unmap_total",
    "PtOs.Mmu.map_relF",
    "PtOs.Mmu.unmap_relF",
    "PtOs.Mmu.relF_mem",
    "PtOs.Mmu.new_total",
    "PtOs.Mmu.new_relF",
    "PtOs.Mmu.drop_total",
    "PtOs.Mmu.drop_relF",
    "PtOs.MmRust.map_region_total",
    "PtOs.MmRust.sbrk_total",
    "PtOs.MmRust.map_region_relF",
    "PtOs.MmRust.sbrk_relF",
    "PtOs.SchedTotal.schedule_impl_total",
    "PtOs.SchedTotal.schedule_total",
    "PtOs.KernelFree.init_relF",
    "PtOs.KernelFree.reset_to_relF",
    "PtOs.KernelFree.write_unchecked_relF",
    "PtOs.KernelFree.copy_to_user_relF",
    "PtOs.KernelFree.copy_from_user_relF",
    "PtOs.KernelFree.kernelOwned_relF",
    "PtOs.KernelFree.irq_dispatch_exit_relF",
    "PtOs.KernelFree.exit_relF",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_total_round_trip() {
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
        round_trip(&fe, "ptos_total");
        println!("round trip: {:?}", t.elapsed());
    });
}
