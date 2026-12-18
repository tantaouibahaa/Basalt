//! The metatheory of the formalized judgment (`selfcheck/Selfcheck/Subst.lean`,
//! `Weakening.lean`, `Substitution.lean`, `CtxConv.lean`, `Inversion.lean`,
//! `Metatheory.lean`, `Closed.lean`, `ParRed.lean`, `Confluence.lean`,
//! `Injectivity.lean`, `Ortho.lean`, `SubjectReduction.lean`, the
//! consequences of injectivity: `InstSeq.lean`, `Congr.lean`, `Walk.lean`,
//! `Obstruction.lean`, `Unique.lean`, `ProjIota.lean`, `CtorShape.lean`,
//! `InjReplay.lean`, the record of the collapse typed beta stops,
//! `Collapse.lean`, and the first two fragments of injectivity,
//! `DefEqT.lean` and `DefEqP.lean`)
//! elaborates and round trips through both kernels with
//! standard axioms only.
//!
//! It is kept apart from `selfcheck.rs`, whose frontends import the
//! reference checker (`Selfcheck.NestedSound`) for the corpus: the
//! metatheory depends only on the judgment (`Typing.lean`) and on replay
//! (`Nested.lean`), not on the checker.

use elab::Frontend;
use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn errors(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter()
        .filter(|m| m.is_error())
        .map(|m| m.render(&idx))
        .collect()
}

fn frontend() -> Frontend {
    let mut fe = tactic::frontend();
    let prelude = std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("Prelude");
    let errs = errors(&prelude, &fe.process_source(&prelude));
    assert!(errs.is_empty(), "Prelude:\n{}", errs.join("\n"));
    fe.search_path = vec![root().join("stdlib"), root().join("selfcheck")];
    fe.mark_loaded(&root().join("stdlib/Prelude.lean"));
    let src = "import Selfcheck.Collapse\nimport Selfcheck.DefEqP\n";
    let errs = errors(src, &fe.process_source(src));
    assert!(errs.is_empty(), "Selfcheck.Collapse, Selfcheck.DefEqP:\n{}", errs.join("\n"));
    fe
}

#[test]
fn metatheory_round_trip() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let fe = frontend();
            for n in [
                "Selfcheck.Expr.liftN_liftN_comm",
                "Selfcheck.Expr.instN_instN",
                "Selfcheck.HasType.weaken",
                "Selfcheck.IsDefEq.weaken",
                "Selfcheck.HasType.extend",
                "Selfcheck.IsDefEq.extend",
                "Selfcheck.HasType.subst",
                "Selfcheck.IsDefEq.subst",
                "Selfcheck.HasType.subst1",
                "Selfcheck.HasType.instL",
                "Selfcheck.IsDefEq.instL",
                "Selfcheck.HasType.ctxConv",
                "Selfcheck.HasType.gen",
                "Selfcheck.HasType.zeta_sr",
                "Selfcheck.HasType.beta_sr",
                "Selfcheck.Replays.extends",
                "Selfcheck.Replays.hasType",
                "Selfcheck.HasType.closed",
                "Selfcheck.Replays.closed",
                "Selfcheck.Replays.closed_nil",
                "Selfcheck.PRed.lift",
                "Selfcheck.PRed.subst",
                "Selfcheck.Dev.exists",
                "Selfcheck.PRed.triangle",
                "Selfcheck.PRed.diamond",
                "Selfcheck.PRedStar.confluent",
                "Selfcheck.PConv.church_rosser",
                "Selfcheck.PConv.pi_inj",
                "Selfcheck.PConv.sort_inj",
                "Selfcheck.PConv.sort_ne_pi",
                "Selfcheck.DefEqU.pconv",
                "Selfcheck.PConv.defEqU",
                "Selfcheck.DefEqU.pi_inj",
                "Selfcheck.DefEqU.sort_inj",
                "Selfcheck.DefEqU.sort_ne_pi",
                "Selfcheck.piInj_sortInj_false",
                "Selfcheck.HasType.beta_sr_wf",
                "Selfcheck.Env.OrthoInv.ortho",
                "Selfcheck.Env.Ortho.nil",
                "Selfcheck.DeclOK.orthoInv",
                "Selfcheck.Replays.orthoInv",
                "Selfcheck.Replays.ortho",
                "Selfcheck.Replays.ortho_nil",
                "Selfcheck.ortho_not_preserved",
                "Selfcheck.elimNested_sigs",
                "Selfcheck.Replays.valsTyped_nil",
                "Selfcheck.HasType.delta_sr",
                "Selfcheck.HasType.delta_sr_replay",
                "Selfcheck.PConv.spine_inj",
                "Selfcheck.DefEqU.spine_inj",
                "Selfcheck.Replays.church_rosser",
                "Selfcheck.Replays.defEqU_pi_inj",
                "Selfcheck.Replays.defEqU_sort_inj",
                "Selfcheck.IsDefEq.instSeq_congr",
                "Selfcheck.instParams_seq",
                "Selfcheck.projWalk_seq",
                "Selfcheck.isDefEq_not_pconv",
                "Selfcheck.HasType.unique",
                "Selfcheck.HasType.beta_sr_inj",
                "Selfcheck.HasType.projIota_sr",
                "Selfcheck.Replays.structShape",
                "Selfcheck.DefEqU.spine_ne_pi",
                "Selfcheck.HasType.inv_spine",
                "Selfcheck.Replays.structCtor",
                "Selfcheck.Replays.unique",
                "Selfcheck.Replays.beta_sr",
                "Selfcheck.Replays.projIota_sr",
                "Selfcheck.IsDefEq.inst_typed",
                "Selfcheck.ctxXYZ_wf",
                "Selfcheck.kFst_kSnd",
                "Selfcheck.kFst_beta",
                "Selfcheck.kSnd_beta",
                "Selfcheck.attack_typed",
                "Selfcheck.Env.structInfo_indHead",
                "Selfcheck.injWF_spine_inert_false",
                "Selfcheck.DefEqT.isDefEq",
                "Selfcheck.DefEqT.defEqU",
                "Selfcheck.DefEqT.church_rosser",
                "Selfcheck.DefEqT.pi_inj",
                "Selfcheck.DefEqT.sort_inj",
                "Selfcheck.DefEqT.sort_ne_pi",
                "Selfcheck.DefEqT.spine_inj",
                "Selfcheck.DefEqT.spine_ne_pi",
                "Selfcheck.Replays.defEqT_pi_inj",
                "Selfcheck.Replays.defEqT_sort_inj",
                "Selfcheck.Replays.defEqT_sort_ne_pi",
                "Selfcheck.Replays.defEqT_spine_inj",
                "Selfcheck.Replays.defEqT_spine_ne_pi",
                "Selfcheck.DefEqP.isDefEq",
                "Selfcheck.DefEqT.defEqP",
                "Selfcheck.ctxP_wf",
                "Selfcheck.probes_defEqP",
                "Selfcheck.defEqP_untypedBeta",
                "Selfcheck.isDefEq_untypedBeta",
            ] {
                assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
            }
            let text = export::write(&fe.decls, Some(&fe.env));
            let v = export::replay(&text);
            assert!(v.is_accept(), "export::replay: {v:?}");
            let r = checker2::check_export_report(&text);
            assert!(
                matches!(r.verdict, checker2::Verdict::Accept),
                "checker2: {:?}",
                r.verdict
            );
            assert!(r.nonstandard_axioms.is_empty(), "{:?}", r.nonstandard_axioms);
            assert_eq!(r.declarations, fe.decls.len());
        })
        .expect("spawn")
        .join()
        .expect("test thread panicked");
}
