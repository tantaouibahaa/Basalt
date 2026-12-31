//! pt-os's `try_free_frame` and `AddressSpace::unmap` on their bytes
//! (`ptos-spec/PtOs/FrameBin.lean`, `UnmapBin.lean`: the 71 and 61 words
//! extracted from the pinned ELF do what the `basalt-rust` translations of
//! the functions say): every module elaborates, every
//! declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 14] = [
    "PtOs.FrameAlloc",
    "PtOs.InstrForms",
    "PtOs.Generated.TryFreeFrame",
    "PtOs.FrameBinSym",
    "PtOs.FrameBinArith",
    "PtOs.FrameBinMem",
    "PtOs.FrameBin",
    "PtOs.FrameBinCheck",
    "PtOs.UnmapBinArith",
    "PtOs.UnmapBinSym",
    "PtOs.UnmapSplit",
    "PtOs.Generated.SpaceUnmap",
    "PtOs.UnmapBin",
    "PtOs.UnmapBinCheck",
];

const THEOREMS: [&str; 12] = [
    "PtOs.FrameBin.tryFree_addr",
    "PtOs.FrameBin.tf_bad",
    "PtOs.FrameBin.tf_double",
    "PtOs.FrameBin.tf_live",
    "PtOs.FrameBin.try_free_frame_bin",
    "PtOs.FrameBin.Check.exCodeOk",
    "PtOs.FrameBin.Check.exPre",
    "PtOs.FrameBin.Check.exRun",
    "PtOs.FrameBin.unmapB_addr",
    "PtOs.Mmu.unmap_split",
    "PtOs.FrameBin.unmap_bin",
    "PtOs.FrameBin.UmCheck.um_exists",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_frame_bin_round_trip() {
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
        round_trip(&fe, "ptos_frame_bin");
        println!("round trip: {:?}", t.elapsed());
    });
}
