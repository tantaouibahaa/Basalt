//! pt-os's fatal-exception handler, translated by `basalt-rust` from its
//! Rust source (`ptos-spec/PtOs/Generated/Fatal.lean`), prints its report
//! and stops without writing anything the isolation theorem looks at, and
//! composes with the fatal vector stubs proved on their bytes
//! (`ptos-spec/PtOs/FatalRust.lean`): every module elaborates, every
//! declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 5] = ["Rust.Std", "PtOs.Generated.Fatal", "PtOs.El1", "PtOs.MmuTotal", "PtOs.FatalRust"];

const THEOREMS: [&str; 18] = [
    "PtOs.FatalRust.writeFmt_quiet",
    "PtOs.FatalRust.writeFmt_keeps",
    "PtOs.FatalRust.stop_other_cpus_eq",
    "PtOs.FatalRust.fatal_exception_tail",
    "PtOs.FatalRust.keeps_quietP",
    "PtOs.FatalRust.fatal_exception_panicked",
    "PtOs.FatalRust.forStep2_total",
    "PtOs.FatalRust.exception_class_ok",
    "PtOs.FatalRust.j_1_tail",
    "PtOs.FatalRust.j_tail",
    "PtOs.FatalRust.fatal_exception_stops",
    "PtOs.FatalRust.fatal_exception_returns",
    "PtOs.FatalRust.fatal_exception_no_return",
    "PtOs.FatalRust.frameSt_mem",
    "PtOs.FatalRust.fatal_stub_relF",
    "PtOs.FatalRust.quiet_relF",
    "PtOs.FatalRust.fatal_vector_stops",
    "PtOs.fatal_spin",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_fatal_round_trip() {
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
        round_trip(&fe, "ptos_fatal");
        println!("round trip: {:?}", t.elapsed());
    });
}
