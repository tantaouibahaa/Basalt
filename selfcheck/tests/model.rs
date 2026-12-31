//! The set-theoretic model of the typing rules (`selfcheck/Selfcheck/Model/`):
//! it elaborates and round trips through both kernels with standard axioms
//! only. Set theory is a hypothesis of its theorems (`SetTheory`), not an
//! axiom.

use elab::Frontend;
use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root").to_path_buf()
}

fn errors(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter().filter(|m| m.is_error()).map(|m| m.render(&idx)).collect()
}

fn frontend() -> Frontend {
    let mut fe = tactic::frontend();
    let prelude = std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("Prelude");
    let errs = errors(&prelude, &fe.process_source(&prelude));
    assert!(errs.is_empty(), "Prelude:\n{}", errs.join("\n"));
    fe.search_path = vec![root().join("stdlib"), root().join("selfcheck")];
    fe.mark_loaded(&root().join("stdlib/Prelude.lean"));
    let src = "import Selfcheck.Model.Defs\n";
    let errs = errors(src, &fe.process_source(src));
    assert!(errs.is_empty(), "Selfcheck.Model.Defs:\n{}", errs.join("\n"));
    fe
}

#[test]
fn model_round_trip() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(|| {
            let fe = frontend();
            for n in [
                "Selfcheck.Model.SetTheory.proof_eq",
                "Selfcheck.Model.SetTheory.pi_sort",
                "Selfcheck.Model.interp_inst",
                "Selfcheck.Model.interp_sound",
                "Selfcheck.Model.interp_defEq",
                "Selfcheck.Model.defs_model",
                "Selfcheck.Model.defs_consistent",
            ] {
                assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
            }
            let text = export::write(&fe.decls, Some(&fe.env));
            let v = export::replay(&text);
            assert!(v.is_accept(), "export::replay: {v:?}");
            let r = checker2::check_export_report(&text);
            assert!(matches!(r.verdict, checker2::Verdict::Accept), "checker2: {:?}", r.verdict);
            assert!(r.nonstandard_axioms.is_empty(), "{:?}", r.nonstandard_axioms);
            assert_eq!(r.declarations, fe.decls.len());
        })
        .expect("spawn")
        .join()
        .expect("test thread panicked");
}
