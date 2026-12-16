//! The calling-convention discipline of pt-os's `irq_dispatch` and
//! `schedule_impl` and of the functions they call, on their bytes
//! (`ptos-spec/PtOs/Disc.lean`, the certificates `PtOs/Generated/Disc/*.lean`
//! checked by evaluation, `PtOs/DiscCompose.lean` and
//! `PtOs/Generated/Disc/Closure.lean`: a checked callee's obligations
//! discharge its contract, `PtOs/DiscCalls.lean` and `PtOs/DiscEl0.lean`:
//! the `Returns` and `Returns0` of the two functions and both IRQ round trips
//! under A1, A2 and the contracts of their callees, `PtOs/DiscClosure.lean`:
//! both round trips with the checked callees composed): every module
//! elaborates, every declaration is kernel-checked, and the export round
//! trips through `export::replay` and `checker2` with the standard axioms
//! only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 30] = [
    "PtOs.Disc",
    "PtOs.DiscEntry",
    "PtOs.DiscCompose",
    "PtOs.Generated.Bin.IrqDispatch",
    "PtOs.Generated.Bin.ScheduleImpl",
    "PtOs.Generated.Disc.IrqDispatch",
    "PtOs.Generated.Disc.ScheduleImpl",
    "PtOs.Generated.Disc.AllocateFirstFit",
    "PtOs.Generated.Disc.Deallocate",
    "PtOs.Generated.Disc.MemMemmove",
    "PtOs.Generated.Disc.Memcpy",
    "PtOs.Generated.Disc.FinishGrow",
    "PtOs.Generated.Disc.Memmove",
    "PtOs.Generated.Disc.DropSlow",
    "PtOs.Generated.Disc.Remove",
    "PtOs.Generated.Disc.TryStealWork",
    "PtOs.Generated.Disc.GrowOne",
    "PtOs.Generated.Disc.TcbGrowOne",
    "PtOs.Generated.Disc.FinishSwitch",
    "PtOs.Generated.Disc.Grow",
    "PtOs.Generated.Disc.MakeReady",
    "PtOs.Generated.Disc.Closure",
    "PtOs.El1",
    "PtOs.RustCalls",
    "PtOs.DiscCalls",
    "PtOs.Trap",
    "PtOs.Generated.El0IrqLeave",
    "PtOs.El0IrqBin",
    "PtOs.DiscEl0",
    "PtOs.DiscClosure",
];

const THEOREMS: [&str; 40] = [
    "PtOs.Disc.exec_simple",
    "PtOs.Disc.exec_mem",
    "PtOs.Disc.fact_sound",
    "PtOs.Disc.sound_simple",
    "PtOs.Disc.sound_cellLoad",
    "PtOs.Disc.sound_tp",
    "PtOs.Disc.sound_mem",
    "PtOs.Disc.sound_frameSt",
    "PtOs.Disc.sound_frameLoad",
    "PtOs.Disc.sound_framePrSt",
    "PtOs.Disc.sound_framePrLd",
    "PtOs.Disc.sound_frame",
    "PtOs.Disc.sound_O",
    "PtOs.Disc.tf_sound",
    "PtOs.Disc.gam_after",
    "PtOs.Disc.inv_step",
    "PtOs.Disc.inv_run",
    "PtOs.Disc.disc_returns",
    "PtOs.Disc.irqDispatch_check",
    "PtOs.Disc.scheduleImpl_check",
    "PtOs.Disc.makeReady_check",
    "PtOs.Disc.finishSwitch_check",
    "PtOs.post_of_disc",
    "PtOs.contracts_of_obl",
    "PtOs.run_of_disc",
    "PtOs.kidCall_of_obl",
    "PtOs.kidTail_of_obl",
    "PtOs.irqDispatch_kc",
    "PtOs.scheduleImpl_kt",
    "PtOs.returns_of_disc",
    "PtOs.irq_dispatch_returns",
    "PtOs.schedule_impl_returns",
    "PtOs.el1_irq_round_trip_disc",
    "PtOs.returns0_of_disc",
    "PtOs.el0_irq_round_trip_disc",
    "PtOs.el0_irq_round_trip_bin",
    "PtOs.callEntry_of_root",
    "PtOs.dispatchEntry_of_root",
    "PtOs.el1_irq_round_trip_comp",
    "PtOs.el0_irq_round_trip_comp",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_disc_round_trip() {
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
        round_trip(&fe, "ptos_disc");
        println!("round trip: {:?}", t.elapsed());
    });
}
