//! `__pt_switch` proved on the bytes of the pt-os kernel
//! (`ptos-spec/PtOs/Switch*.lean` over `arm64/model/Arm64/{Program,FpExt,SymExec}.lean`):
//! every module elaborates, every declaration is kernel-checked, and the
//! export round trips through `export::replay` and `checker2`.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 8] = [
    "Arm64.Program",
    "Arm64.FpExt",
    "Arm64.SymExec",
    "PtOs.Generated.PtSwitch",
    "PtOs.SwitchSpec",
    "PtOs.SwitchSteps",
    "PtOs.Switch",
    "PtOs.SwitchCheck",
];

const THEOREMS: [&str; 13] = [
    "Arm64.xstep_conservative",
    "Arm64.decodeFpPair_undefined",
    "Arm64.decodeSimd_undefined",
    "PtOs.sw_run",
    "PtOs.pt_switch",
    "PtOs.pt_switch_round_trip",
    "PtOs.pt_switch_init",
    "PtOs.Check.cPredicted",
    "PtOs.Check.cRun_ok0",
    "PtOs.Check.cRun_ok12",
    "PtOs.Check.cBad_differs",
    "PtOs.Check.cBad_swapped",
    "PtOs.Check.core_undefined",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn pt_switch_round_trip() {
    big_stack(|| {
        let mut fe = with_stdlib();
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
        round_trip(&fe, "pt_switch");
        println!("round trip: {:?}", t.elapsed());
    });
}
