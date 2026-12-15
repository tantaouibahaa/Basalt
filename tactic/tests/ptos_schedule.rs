//! pt-os's scheduler core, `schedule_impl` with its helpers, as
//! `basalt-rust` translates it (`ptos-spec/PtOs/Generated/Schedule.lean`),
//! is accepted by the isolation theorem's steps (`ptos-spec/PtOs/SchedRust.lean`:
//! `SchedOk` for `schedule_impl(true)` and `schedule_impl(false)`, every
//! TTBR0 written live, `TcbTtbrOk` kept, reaping freeing only the dead
//! thread's blocks, and `irq_exit_steps` with its scheduling hypothesis
//! discharged): every module elaborates, every declaration is
//! kernel-checked, and the export round trips through `export::replay` and
//! `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order (the earlier translations and `El1Rust` of
/// `ptos_kernel.rs`, `pt_switch` of `ptos_switch.rs`, first).
const MODULES: [&str; 5] = ["Rust.Std", "PtOs.Generated.Schedule", "PtOs.El1Rust", "PtOs.Switch", "PtOs.SchedRust"];

const THEOREMS: [&str; 12] = [
    "PtOs.SchedRust.pop_where_kept",
    "PtOs.SchedRust.pick_next_kept",
    "PtOs.SchedRust.finish_switch_kept",
    "PtOs.SchedRust.load_ttbr0_kept",
    "PtOs.SchedRust.schedule_impl_kept",
    "PtOs.SchedRust.schedule_impl_ttbr0",
    "PtOs.SchedRust.schedule_impl_tcb",
    "PtOs.SchedRust.reap_frees",
    "PtOs.SchedRust.pt_switch_accepted",
    "PtOs.SchedRust.schedOf_true",
    "PtOs.SchedRust.schedOf_false",
    "PtOs.SchedRust.irq_exit_steps_sched",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_schedule_round_trip() {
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
        round_trip(&fe, "ptos_schedule");
        println!("round trip: {:?}", t.elapsed());
    });
}
