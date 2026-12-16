//! pt-os's interrupt dispatch, `irq_dispatch` with what it calls on the
//! timer and GIC paths, as `basalt-rust` translates it
//! (`ptos-spec/PtOs/Generated/Irq.lean`), is accepted by the isolation
//! theorem's steps and returns (`ptos-spec/PtOs/IrqRust.lean`: `Kept` for
//! every function, `irq_dispatch_accepted`/`_steps`, device addresses
//! outside every protected frame, the composition with `irq_exit`, and
//! total correctness under `TInv`): every module elaborates, every
//! declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order (`SchedRust` and what it imports first).
const MODULES: [&str; 6] =
    ["Rust.Std", "PtOs.Generated.Schedule", "PtOs.El1Rust", "PtOs.SchedRust", "PtOs.Generated.Irq", "PtOs.IrqRust"];

const THEOREMS: [&str; 15] = [
    "PtOs.IrqRust.select_cpu_kept",
    "PtOs.IrqRust.wake_expired_kept",
    "PtOs.IrqRust.on_tick_kept",
    "PtOs.IrqRust.dispatch_irqs_kept",
    "PtOs.IrqRust.irq_dispatch_kept",
    "PtOs.IrqRust.irq_dispatch_accepted",
    "PtOs.IrqRust.irq_dispatch_steps",
    "PtOs.IrqRust.dev_not_protected",
    "PtOs.IrqRust.irq_dispatch_sched",
    "PtOs.IrqRust.irq_dispatch_rel",
    "PtOs.IrqRust.irq_dispatch_exit",
    "PtOs.IrqRust.irq_dispatch_exit_steps",
    "PtOs.IrqRust.wake_expired_total",
    "PtOs.IrqRust.on_tick_total",
    "PtOs.IrqRust.irq_dispatch_total",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_irq_round_trip() {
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
        round_trip(&fe, "ptos_irq");
        println!("round trip: {:?}", t.elapsed());
    });
}
