//! pt-os's frame allocator (`src/mem/frame.rs`), translated by
//! `basalt-rust` (`ptos-spec/PtOs/Generated/Frame.lean` over
//! `rust/Rust/Core.lean`), refines the abstract allocator
//! (`ptos-spec/PtOs/Frame{Bits,Alloc,Runs,Examples}.lean`): every module
//! elaborates, every declaration is kernel-checked, and the export round
//! trips through `export::replay` and `checker2` with the standard axioms
//! only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 6] = [
    "Rust.Core",
    "PtOs.Generated.Frame",
    "PtOs.FrameBits",
    "PtOs.FrameAlloc",
    "PtOs.FrameRuns",
    "PtOs.FrameExamples",
];

const THEOREMS: [&str; 28] = [
    "PtOs.Frame.virt_ok",
    "PtOs.Frame.rpi_ok",
    "PtOs.Frame.init_inv",
    "PtOs.Frame.alloc_frame_some",
    "PtOs.Frame.alloc_frame_none",
    "PtOs.Frame.alloc_frame_bad_head",
    "PtOs.Frame.AllocPost.inv",
    "PtOs.Frame.try_free_frame_cases",
    "PtOs.Frame.try_free_frame_live",
    "PtOs.Frame.try_free_frame_double",
    "PtOs.Frame.try_free_frame_bad",
    "PtOs.Frame.free_frame_ok",
    "PtOs.Frame.free_frame_not_live",
    "PtOs.Frame.alloc_frame_mem",
    "PtOs.Frame.try_free_frame_mem",
    "PtOs.Frame.alloc_frame_not_ub",
    "PtOs.Frame.try_free_frame_not_ub",
    "PtOs.Frame.free_frame_not_ub",
    "PtOs.Frame.runs_inv",
    "PtOs.Frame.alloc_fresh",
    "PtOs.Frame.alloc_coupled",
    "PtOs.Frame.free_coupled",
    "PtOs.Frame.coupled_model",
    "PtOs.Frame.createPre_of_allocs",
    "PtOs.Frame.allocL3Pre_of_alloc",
    "PtOs.Frame.mapLeafPre_of_alloc",
    "PtOs.Frame.Examples.alloc_reuses",
    "PtOs.Frame.Examples.corrupt_head",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_frame_round_trip() {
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
        round_trip(&fe, "ptos_frame");
        println!("round trip: {:?}", t.elapsed());
    });
}
