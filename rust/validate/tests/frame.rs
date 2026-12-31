//! pt-os's frame allocator, compiled by rustc, against its translation, in
//! both build profiles.

mod common;

use basalt_arm64::cases::Rng;
use common::*;
use rust_validate::compiled::*;
use rust_validate::frame::*;
use rust_validate::mutants;

static UNIT: Unit =
    Unit { ns: "PtOs.Frame", module: "PtOs.Generated.Frame", driver: "rust/validate/lean/frame.lean" };

fn cases(test: &str, (name, b): (&str, Board), n: usize, len: u64) -> Vec<Case<'static>> {
    let mut rng = Rng::new(0xf4a3e);
    let seqs: Vec<_> = (0..n).map(|_| sequence(&mut rng, b, len)).collect();
    PROFILES
        .iter()
        .flat_map(|&ov| {
            let exe = build(&dir(test, name, ov), b, ov).unwrap_or_else(|e| panic!("{e}"));
            let rows = run(&exe, b, &seqs).unwrap();
            seqs.iter().cloned().zip(rows).map(move |(s, rows)| Case {
                ov,
                calls: s.iter().map(|s| format!("{:x?}", s.op)).collect(),
                rows,
                term: Box::new(move |ns| run_term(ns, b, ov, &s)),
            })
        })
        .collect()
}

#[test]
fn compiled_code_agrees_with_its_translation() {
    let env = UNIT.load(&[]);
    for b in boards() {
        all_agree(&env, &UNIT, b.0, &cases("frame-agree", b, 300 * scale(), 20));
    }
}

#[test]
fn the_kernel_agrees_on_short_sequences() {
    kernel_agrees(&UNIT.load(&[]), &UNIT, &cases("frame-kernel", ("high", HIGH), 12, 3));
}

#[test]
fn planted_translator_bugs_are_caught() {
    let env = UNIT.load(mutants::FRAME);
    all_caught(&env, &UNIT, mutants::FRAME, &cases("frame-planted", ("high", HIGH), 300, 20));
}
