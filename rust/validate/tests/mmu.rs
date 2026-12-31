//! pt-os's page tables and ASIDs, compiled by rustc, against their
//! translation, in both build profiles.

mod common;

use basalt_arm64::cases::Rng;
use common::*;
use rust_validate::compiled::*;
use rust_validate::mmu::*;
use rust_validate::mutants;

static UNIT: Unit = Unit { ns: "PtOs.Mmu", module: "PtOs.Generated.Mmu", driver: "rust/validate/lean/mmu.lean" };

/// `small` random sequences without address spaces, the directed ones, and
/// `spaces` random ones with address spaces, per profile.
fn cases(test: &str, (name, b): (&str, Board), small: usize, with_directed: bool, spaces: usize) -> Vec<Case<'static>> {
    let mut rng = Rng::new(0x33a);
    let mut all = vec![];
    for ov in PROFILES {
        let mut seqs: Vec<_> = (0..small).map(|_| small_sequence(&mut rng, b, ov)).collect();
        if with_directed {
            seqs.extend(directed(b));
        }
        seqs.extend((0..spaces).map(|_| space_sequence(&mut rng, b, ov)));
        let exe = build(&dir(test, name, ov), b, ov).unwrap_or_else(|e| panic!("{e}"));
        let (tables, rows) = run(&exe, b, &seqs).unwrap();
        all.extend(seqs.into_iter().zip(rows).map(|(s, rows)| Case {
            ov,
            calls: s.steps.iter().map(|s| format!("{:x?}", s.op)).collect(),
            rows,
            term: Box::new(move |ns| run_term(ns, b, ov, tables, &s)),
        }));
    }
    all
}

#[test]
fn compiled_code_agrees_with_its_translation() {
    let env = UNIT.load(&[]);
    for b in boards() {
        all_agree(&env, &UNIT, b.0, &cases("mmu-agree", b, 100 * scale(), true, 8 * scale()));
    }
}

#[test]
fn the_kernel_agrees_on_short_sequences() {
    kernel_agrees(&UNIT.load(&[]), &UNIT, &cases("mmu-kernel", ("high", HIGH), 6, false, 0));
}

#[test]
fn planted_translator_bugs_are_caught() {
    let env = UNIT.load(mutants::MMU);
    let cases = cases("mmu-planted", ("high", HIGH), 60, true, 0);
    all_caught(&env, &UNIT, mutants::MMU, &cases);
}
