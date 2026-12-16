//! The EL0 IRQ path of pt-os with its glue words and small Rust calls on
//! the bytes (`ptos-spec/PtOs/El0IrqBin.lean`: words 44–48 of
//! `__pt_el0_irq`, `irq_stack_top`, `kernel::irq_exit` and
//! `arch::user::el0_irq_leave` extracted from the pinned ELF, and
//! `el0_irq_round_trip_bin` with only `irq_dispatch`'s and
//! `schedule_impl`'s `Returns0` assumed): every module elaborates, every
//! declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order (the EL0 paths of `ptos_vectors.rs` and the calls
/// of `ptos_rust_calls.rs` first).
const MODULES: [&str; 4] = ["PtOs.Trap", "PtOs.RustCalls", "PtOs.Generated.El0IrqLeave", "PtOs.El0IrqBin"];

const THEOREMS: [&str; 11] = [
    "PtOs.gm_run",
    "PtOs.gx_run",
    "PtOs.gl_run",
    "PtOs.exec_stxrb",
    "PtOs.lv_run",
    "PtOs.lv_panic",
    "PtOs.el0_irq_leave_bin",
    "PtOs.el0_irq_tail",
    "PtOs.el0_irq_enter_ctx",
    "PtOs.el0_done",
    "PtOs.el0_irq_round_trip_bin",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_el0_irq_round_trip() {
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
        round_trip(&fe, "ptos_el0_irq");
        println!("round trip: {:?}", t.elapsed());
    });
}
