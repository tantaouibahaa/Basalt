//! Cross-check every encoding the generator can produce against `llvm-mc`.

use basalt_arm64::encode::*;
use basalt_arm64::cases::{self, Rng};
use basalt_arm64::tools;

fn check(insns: &[Insn]) {
    let Some(mc) = tools::find("llvm-mc") else {
        eprintln!("SKIPPED: llvm-mc not found (set ARM64_LLVM_MC or put it on PATH)");
        return;
    };
    let src: String = insns.iter().map(|i| i.text() + "\n").collect();
    let encs = tools::llvm_mc_encode(&mc, &src).unwrap();
    assert_eq!(encs.len(), insns.len(), "llvm-mc output count");
    let mut bad = vec![];
    for (i, e) in insns.iter().zip(&encs) {
        if i.encode() != *e {
            bad.push(format!("{:<40} ours {:08x} llvm-mc {:08x}", i.text(), i.encode(), e));
        }
    }
    assert!(bad.is_empty(), "{} mismatches:\n{}", bad.len(), bad[..bad.len().min(40)].join("\n"));
}

#[test]
fn generated_classes_match_llvm_mc() {
    let mut all = vec![];
    for class in cases::INT_CLASSES {
        for case in cases::generate(class, 0xe4c0de, 3000).unwrap() {
            all.extend(case.insns);
        }
    }
    check(&all);
}

#[test]
fn every_logical_immediate_matches_llvm_mc() {
    let mut all = vec![];
    let mut rng = Rng::new(7);
    for sf in [false, true] {
        for n in [false, true] {
            for imms in 0u8..64 {
                for immr in 0u8..64 {
                    let w = if sf { 64 } else { 32 };
                    let lenbits = ((n as u32) << 6) | (!imms as u32 & 63);
                    if (!sf && n) || lenbits < 2 {
                        continue;
                    }
                    let len = 31 - lenbits.leading_zeros();
                    let lev = (1u8 << len) - 1;
                    if imms & lev == lev || immr > lev || (1u32 << len) > w {
                        continue;
                    }
                    let opc = rng.below(4) as u8;
                    let rd = if opc == 3 { 5 } else { 31 };
                    all.push(Insn::LogImm { sf, opc, n, immr, imms, rn: 7, rd });
                    // And through the value-level encoder.
                    let v = match all.last().unwrap().text().rsplit_once('#') {
                        Some((_, v)) => u64::from_str_radix(v.trim_start_matches("0x"), 16).unwrap(),
                        None => unreachable!(),
                    };
                    assert_eq!(encode_bitmask(v, w), Some((n, immr, imms)));
                }
            }
        }
    }
    assert_eq!(all.len(), 5334 + 1302);
    check(&all);
}

#[test]
fn every_bitfield_alias_matches_llvm_mc() {
    let mut all = vec![];
    for sf in [false, true] {
        let w = if sf { 64 } else { 32 };
        for opc in 0..3u8 {
            for immr in 0..w {
                for imms in 0..w {
                    all.push(Insn::Bitfield { sf, opc, immr, imms, rn: if immr % 7 == 0 { 31 } else { 3 }, rd: 4 });
                }
            }
        }
        for imms in 0..w {
            all.push(Insn::Extr { sf, rm: 2, imms, rn: 2, rd: 1 });
            all.push(Insn::Extr { sf, rm: 3, imms, rn: 2, rd: 1 });
        }
    }
    check(&all);
}

#[test]
fn system_class_instructions_match_llvm_mc() {
    let mut all = vec![];
    let mut rng = Rng::new(3);
    for class in basalt_arm64::sys::all_classes() {
        for _ in 0..1500 {
            all.extend(basalt_arm64::sys::gen_case(class, &mut rng).case.insns);
        }
    }
    for class in basalt_arm64::probe::CLASSES {
        for _ in 0..3000 {
            all.extend(basalt_arm64::probe::gen_case(class, &mut rng).case.insns);
        }
    }
    // `.inst` words (the `undef` class) are their own text.
    all.retain(|i| !i.text().starts_with(".inst"));
    check(&all);
}
