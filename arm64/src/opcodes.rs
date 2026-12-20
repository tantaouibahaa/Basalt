//! The opcode inventory of the ARM64 model (`arm64/VECTORS.md` §10.1:
//! the unit of "10^5 random instruction executions per opcode").
//!
//! An *opcode* is an instruction of the Arm ARM's A64 index (one
//! instruction page: `ADD (immediate)`, `LDR (register)`, `CBNZ`, ...),
//! restricted to what the model's decoder (`Arm64.decode` in
//! `arm64/model/Arm64/Decode.lean`, plus `decodeFpPair` of `FpExt.lean`)
//! decodes. Data sizes (W/X) and addressing variants of one page are one
//! opcode; every word the decoder maps to `UNDEFINED` is the opcode
//! `UNDEFINED`.
//!
//! [`classify`] maps a word to its opcode and to the decoder constructor
//! (`Arm64.Instr.*`, `FpPair` for the SIMD&FP pair extension, or
//! `SimdOp.*` for the second SIMD&FP extension, `decodeSimd`) the model
//! must decode it to. It is written from the A64 encoding tables, mirroring
//! the decoder's case split; `arm64/validate` checks it against the Lean
//! decoder (evaluated) on every word it runs, so a disagreement between the
//! two is reported, not hidden.

/// An opcode of the inventory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Opcode {
    /// The Arm ARM instruction (page) name.
    pub name: &'static str,
    /// The model's decoder constructor: `Arm64.Instr.<ctor>`, `FpPair`, or
    /// `SimdOp.<ctor>`.
    pub ctor: &'static str,
}

const fn op(name: &'static str, ctor: &'static str) -> Opcode {
    Opcode { name, ctor }
}

/// Every opcode the model decodes, in inventory order.
pub const ALL: &[Opcode] = &[
    op("ADD (immediate)", "ADD_SUB_IMM"),
    op("ADDS (immediate)", "ADD_SUB_IMM"),
    op("SUB (immediate)", "ADD_SUB_IMM"),
    op("SUBS (immediate)", "ADD_SUB_IMM"),
    op("ADD (shifted register)", "ADD_SUB_SHIFT"),
    op("ADDS (shifted register)", "ADD_SUB_SHIFT"),
    op("SUB (shifted register)", "ADD_SUB_SHIFT"),
    op("SUBS (shifted register)", "ADD_SUB_SHIFT"),
    op("ADD (extended register)", "ADD_SUB_EXT"),
    op("ADDS (extended register)", "ADD_SUB_EXT"),
    op("SUB (extended register)", "ADD_SUB_EXT"),
    op("SUBS (extended register)", "ADD_SUB_EXT"),
    op("ADC", "ADC_SBC"),
    op("ADCS", "ADC_SBC"),
    op("SBC", "ADC_SBC"),
    op("SBCS", "ADC_SBC"),
    op("AND (immediate)", "LOGICAL_IMM"),
    op("ORR (immediate)", "LOGICAL_IMM"),
    op("EOR (immediate)", "LOGICAL_IMM"),
    op("ANDS (immediate)", "LOGICAL_IMM"),
    op("AND (shifted register)", "LOGICAL_SHIFT"),
    op("BIC (shifted register)", "LOGICAL_SHIFT"),
    op("ORR (shifted register)", "LOGICAL_SHIFT"),
    op("ORN (shifted register)", "LOGICAL_SHIFT"),
    op("EOR (shifted register)", "LOGICAL_SHIFT"),
    op("EON (shifted register)", "LOGICAL_SHIFT"),
    op("ANDS (shifted register)", "LOGICAL_SHIFT"),
    op("BICS (shifted register)", "LOGICAL_SHIFT"),
    op("MOVN", "MOVE_WIDE"),
    op("MOVZ", "MOVE_WIDE"),
    op("MOVK", "MOVE_WIDE"),
    op("SBFM", "BITFIELD"),
    op("BFM", "BITFIELD"),
    op("UBFM", "BITFIELD"),
    op("EXTR", "EXTR"),
    op("LSLV", "SHIFTV"),
    op("LSRV", "SHIFTV"),
    op("ASRV", "SHIFTV"),
    op("RORV", "SHIFTV"),
    op("RBIT", "RBIT"),
    op("REV16", "REV"),
    op("REV32", "REV"),
    op("REV", "REV"),
    op("CLZ", "CLZ"),
    op("CLS", "CLS"),
    op("UDIV", "DIV"),
    op("SDIV", "DIV"),
    op("MADD", "MADD_MSUB"),
    op("MSUB", "MADD_MSUB"),
    op("SMADDL", "MADDL"),
    op("SMSUBL", "MADDL"),
    op("UMADDL", "MADDL"),
    op("UMSUBL", "MADDL"),
    op("SMULH", "MULH"),
    op("UMULH", "MULH"),
    op("CSEL", "CSEL"),
    op("CSINC", "CSEL"),
    op("CSINV", "CSEL"),
    op("CSNEG", "CSEL"),
    op("CCMN (register)", "CCMP"),
    op("CCMN (immediate)", "CCMP"),
    op("CCMP (register)", "CCMP"),
    op("CCMP (immediate)", "CCMP"),
    op("STRB (immediate)", "LDST"),
    op("STRB (register)", "LDST"),
    op("STURB", "LDST"),
    op("STRH (immediate)", "LDST"),
    op("STRH (register)", "LDST"),
    op("STURH", "LDST"),
    op("STR (immediate)", "LDST"),
    op("STR (register)", "LDST"),
    op("STUR", "LDST"),
    op("LDRB (immediate)", "LDST"),
    op("LDRB (register)", "LDST"),
    op("LDURB", "LDST"),
    op("LDRH (immediate)", "LDST"),
    op("LDRH (register)", "LDST"),
    op("LDURH", "LDST"),
    op("LDR (immediate)", "LDST"),
    op("LDR (register)", "LDST"),
    op("LDUR", "LDST"),
    op("LDRSB (immediate)", "LDST"),
    op("LDRSB (register)", "LDST"),
    op("LDURSB", "LDST"),
    op("LDRSH (immediate)", "LDST"),
    op("LDRSH (register)", "LDST"),
    op("LDURSH", "LDST"),
    op("LDRSW (immediate)", "LDST"),
    op("LDRSW (register)", "LDST"),
    op("LDURSW", "LDST"),
    op("LDARB", "LDST"),
    op("LDARH", "LDST"),
    op("LDAR", "LDST"),
    op("STLRB", "LDST"),
    op("STLRH", "LDST"),
    op("STLR", "LDST"),
    op("PRFM (immediate)", "NOP"),
    op("PRFM (register)", "NOP"),
    op("PRFUM", "NOP"),
    op("PRFM (literal)", "NOP"),
    op("STP", "LDST_PAIR"),
    op("LDP", "LDST_PAIR"),
    op("LDPSW", "LDST_PAIR"),
    op("STNP", "LDST_PAIR"),
    op("LDNP", "LDST_PAIR"),
    op("LDR (literal)", "LDR_LIT"),
    op("LDRSW (literal)", "LDR_LIT"),
    op("LDXRB", "LDXR"),
    op("LDXRH", "LDXR"),
    op("LDXR", "LDXR"),
    op("LDAXRB", "LDXR"),
    op("LDAXRH", "LDXR"),
    op("LDAXR", "LDXR"),
    op("STXRB", "STXR"),
    op("STXRH", "STXR"),
    op("STXR", "STXR"),
    op("STLXRB", "STXR"),
    op("STLXRH", "STXR"),
    op("STLXR", "STXR"),
    op("B", "B"),
    op("BL", "B"),
    op("B.cond", "B_COND"),
    op("BR", "BRANCH_REG"),
    op("BLR", "BRANCH_REG"),
    op("RET", "BRANCH_REG"),
    op("CBZ", "CBZ"),
    op("CBNZ", "CBZ"),
    op("TBZ", "TBZ"),
    op("TBNZ", "TBZ"),
    op("ADR", "ADR"),
    op("ADRP", "ADR"),
    op("HINT", "NOP"),
    op("WFE", "WFX"),
    op("WFI", "WFX"),
    op("DSB", "NOP"),
    op("DMB", "NOP"),
    op("ISB", "NOP"),
    op("DC", "NOP"),
    op("IC", "NOP"),
    op("CLREX", "CLREX"),
    op("MRS", "MRS"),
    op("MSR (register)", "MSR_REG"),
    op("MSR (immediate)", "MSR_IMM"),
    op("SVC", "SVC"),
    op("BRK", "BRK"),
    op("ERET", "ERET"),
    op("TLBI", "TLBI"),
    op("UNDEFINED", "UNDEFINED"),
    op("STP (SIMD&FP)", "FpPair"),
    op("LDP (SIMD&FP)", "FpPair"),
    op("STP (SIMD&FP, pre/post-index)", "SimdOp.dpairWb"),
    op("LDP (SIMD&FP, pre/post-index)", "SimdOp.dpairWb"),
    op("LDR (immediate, SIMD&FP)", "SimdOp.ldstQ"),
    op("STR (immediate, SIMD&FP)", "SimdOp.ldstQ"),
    op("DUP (element)", "SimdOp.dupD"),
];

/// The opcode with this name.
pub fn by_name(name: &str) -> Option<Opcode> {
    ALL.iter().copied().find(|o| o.name == name)
}

fn get(name: &'static str) -> Opcode {
    by_name(name).unwrap_or_else(|| panic!("opcode {name} is not in the inventory"))
}

fn bits(w: u32, lo: u32, len: u32) -> u32 {
    (w >> lo) & ((1u32 << len) - 1)
}

fn bit(w: u32, i: u32) -> bool {
    (w >> i) & 1 == 1
}

const UNDEF: &str = "UNDEFINED";

/// `DecodeBitMasks(N, imms, immr, immediate)` succeeds (the logical
/// immediate or bitfield is valid) at width `m`.
fn bitmask_ok(n: u32, imms: u32, immediate: bool, m: u32) -> bool {
    let lenbits = (n << 6) | (!imms & 0x3f);
    if lenbits == 0 {
        return false;
    }
    let len = 31 - lenbits.leading_zeros();
    if len < 1 || (1u32 << len) > m {
        return false;
    }
    let levels = (1u32 << len) - 1;
    !(immediate && (imms & levels) == levels)
}

/// The opcode of a word, as the model decodes it.
pub fn classify(w: u32) -> Opcode {
    if let Some(name) = classify_fp(w) {
        return get(name);
    }
    get(classify_core(w))
}

fn classify_fp(w: u32) -> Option<&'static str> {
    // LDP/STP (SIMD&FP): signed offset, D and Q (`decodeFpPair`); D with
    // post- and pre-index (`decodeSimd`), opcodes of their own since the
    // decoder constructor differs.
    match w >> 23 {
        0x0da | 0x15a => return Some(if bit(w, 22) { "LDP (SIMD&FP)" } else { "STP (SIMD&FP)" }),
        0x0d9 | 0x0db => {
            return Some(if bit(w, 22) { "LDP (SIMD&FP, pre/post-index)" } else { "STP (SIMD&FP, pre/post-index)" });
        }
        _ => {}
    }
    // LDR/STR (immediate, SIMD&FP), 128-bit, unsigned offset.
    match w >> 22 {
        0x0f7 => return Some("LDR (immediate, SIMD&FP)"),
        0x0f6 => return Some("STR (immediate, SIMD&FP)"),
        _ => {}
    }
    // DUP (element), scalar, 64-bit element.
    if w >> 21 == 0x2f0 && bits(w, 10, 6) == 1 && bits(w, 16, 4) == 8 {
        return Some("DUP (element)");
    }
    None
}

fn classify_core(w: u32) -> &'static str {
    let op0 = bits(w, 25, 4);
    if op0 >> 1 == 4 {
        dp_imm(w)
    } else if op0 >> 1 == 5 {
        branch_sys(w)
    } else if op0 & 1 == 0 && (op0 >> 2) & 1 == 1 {
        ldst(w)
    } else if op0 & 7 == 5 {
        dp_reg(w)
    } else {
        UNDEF
    }
}

const ADDSUB: [&str; 4] = ["ADD", "ADDS", "SUB", "SUBS"];

fn dp_imm(w: u32) -> &'static str {
    let sf = bit(w, 31);
    let op = bits(w, 23, 3);
    let opc = bits(w, 29, 2);
    match op {
        0 | 1 => {
            if sf {
                "ADRP"
            } else {
                "ADR"
            }
        }
        2 => ["ADD (immediate)", "ADDS (immediate)", "SUB (immediate)", "SUBS (immediate)"][opc as usize],
        4 => {
            let n = bits(w, 22, 1);
            if !sf && n == 1 || !bitmask_ok(n, bits(w, 10, 6), true, if sf { 64 } else { 32 }) {
                UNDEF
            } else {
                ["AND (immediate)", "ORR (immediate)", "EOR (immediate)", "ANDS (immediate)"][opc as usize]
            }
        }
        5 => {
            let hw = bits(w, 21, 2);
            if opc == 1 || !sf && hw >= 2 {
                UNDEF
            } else {
                ["MOVN", "", "MOVZ", "MOVK"][opc as usize]
            }
        }
        6 => {
            let n = bits(w, 22, 1);
            let (immr, imms) = (bits(w, 16, 6), bits(w, 10, 6));
            if opc == 3
                || sf && n == 0
                || !sf && (n == 1 || immr >= 32 || imms >= 32)
                || !bitmask_ok(n, imms, false, if sf { 64 } else { 32 })
            {
                UNDEF
            } else {
                ["SBFM", "BFM", "UBFM"][opc as usize]
            }
        }
        7 => {
            if opc != 0 || bit(w, 21) || bit(w, 22) != sf || !sf && bits(w, 10, 6) >= 32 {
                UNDEF
            } else {
                "EXTR"
            }
        }
        _ => UNDEF,
    }
}

fn system(w: u32) -> &'static str {
    let l = bit(w, 21);
    let op0 = bits(w, 19, 2);
    let op1 = bits(w, 16, 3);
    let crn = bits(w, 12, 4);
    let crm = bits(w, 8, 4);
    let op2 = bits(w, 5, 3);
    let t = bits(w, 0, 5);
    match op0 {
        0 => {
            if l {
                UNDEF
            } else if crn == 2 && op1 == 3 && t == 31 {
                match (crm, op2) {
                    (0, 2) => "WFE",
                    (0, 3) => "WFI",
                    _ => "HINT",
                }
            } else if crn == 3 && op1 == 3 && t == 31 {
                match op2 {
                    2 => "CLREX",
                    4 => "DSB",
                    5 => "DMB",
                    6 => "ISB",
                    _ => UNDEF,
                }
            } else if crn == 4 && t == 31 && (op1 == 3 && (op2 == 6 || op2 == 7) || op1 == 0 && op2 == 5) {
                "MSR (immediate)"
            } else {
                UNDEF
            }
        }
        1 => {
            if l {
                UNDEF
            } else if crn == 8 && op1 == 0 && (crm == 3 || crm == 7) && matches!(op2, 0 | 1 | 2 | 3 | 5 | 7) {
                "TLBI"
            } else if crn == 7
                && (op1 == 0 && (crm == 1 || crm == 5) && op2 == 0 || op1 == 3 && crm == 5 && op2 == 1)
            {
                "IC"
            } else if crn == 7
                && (op1 == 0 && crm == 6 && (op2 == 1 || op2 == 2)
                    || op1 == 0 && (crm == 10 || crm == 14) && op2 == 2
                    || op1 == 3 && matches!(crm, 10 | 11 | 14) && op2 == 1)
            {
                "DC"
            } else {
                UNDEF
            }
        }
        _ => {
            if l {
                "MRS"
            } else {
                "MSR (register)"
            }
        }
    }
}

fn branch_sys(w: u32) -> &'static str {
    if bits(w, 26, 5) == 5 {
        if bit(w, 31) { "BL" } else { "B" }
    } else if bits(w, 25, 6) == 0x1a {
        if bit(w, 24) { "CBNZ" } else { "CBZ" }
    } else if bits(w, 25, 6) == 0x1b {
        if bit(w, 24) { "TBNZ" } else { "TBZ" }
    } else if bits(w, 24, 8) == 0x54 {
        if bit(w, 4) { UNDEF } else { "B.cond" }
    } else if bits(w, 24, 8) == 0xd4 {
        let opc = bits(w, 21, 3);
        let ll = bits(w, 0, 2);
        if bits(w, 2, 3) != 0 {
            UNDEF
        } else if opc == 0 && ll == 1 {
            "SVC"
        } else if opc == 1 && ll == 0 {
            "BRK"
        } else {
            UNDEF
        }
    } else if bits(w, 22, 10) == 0x354 {
        system(w)
    } else if bits(w, 25, 7) == 0x6b {
        let opc = bits(w, 21, 4);
        let n = bits(w, 5, 5);
        if bits(w, 16, 5) != 31 || bits(w, 10, 6) != 0 || bits(w, 0, 5) != 0 {
            UNDEF
        } else {
            match opc {
                0 => "BR",
                1 => "BLR",
                2 => "RET",
                4 if n == 31 => "ERET",
                _ => UNDEF,
            }
        }
    } else {
        UNDEF
    }
}

/// The single-register load/store forms (bits 29:27 = 111).
fn ldst_reg(w: u32) -> &'static str {
    let size = bits(w, 30, 2);
    let opc = bits(w, 22, 2);
    // 0: immediate (unsigned offset, pre/post-index), 1: unscaled, 2: register
    let form = if bit(w, 24) {
        0
    } else if !bit(w, 21) {
        match bits(w, 10, 2) {
            0 => 1,
            1 | 3 => 0,
            _ => return UNDEF,
        }
    } else if bits(w, 10, 2) == 2 {
        if bits(w, 13, 3) % 4 < 2 {
            return UNDEF;
        }
        2
    } else {
        return UNDEF;
    };
    let pick = |names: [&'static str; 3]| names[form];
    match (opc, size) {
        (0, 0) => pick(["STRB (immediate)", "STURB", "STRB (register)"]),
        (0, 1) => pick(["STRH (immediate)", "STURH", "STRH (register)"]),
        (0, _) => pick(["STR (immediate)", "STUR", "STR (register)"]),
        (1, 0) => pick(["LDRB (immediate)", "LDURB", "LDRB (register)"]),
        (1, 1) => pick(["LDRH (immediate)", "LDURH", "LDRH (register)"]),
        (1, _) => pick(["LDR (immediate)", "LDUR", "LDR (register)"]),
        (2, 3) => {
            // Prefetch: only the unsigned-offset, unscaled and register forms.
            if bit(w, 24) {
                "PRFM (immediate)"
            } else if form == 1 {
                "PRFUM"
            } else if form == 2 {
                "PRFM (register)"
            } else {
                UNDEF
            }
        }
        (2 | 3, 0) => pick(["LDRSB (immediate)", "LDURSB", "LDRSB (register)"]),
        (2 | 3, 1) => pick(["LDRSH (immediate)", "LDURSH", "LDRSH (register)"]),
        (2, 2) => pick(["LDRSW (immediate)", "LDURSW", "LDRSW (register)"]),
        _ => UNDEF,
    }
}

fn ldst(w: u32) -> &'static str {
    let size = bits(w, 30, 2);
    if bit(w, 26) {
        return UNDEF;
    }
    if bits(w, 24, 6) == 8 {
        let l = bit(w, 22);
        if bit(w, 21) {
            return UNDEF;
        }
        let sfx = ["B", "H", "", ""][size as usize];
        let name = |base: &str| -> &'static str {
            let full = format!("{base}{sfx}");
            ALL.iter().find(|o| o.name == full).map(|o| o.name).unwrap_or(UNDEF)
        };
        return if !bit(w, 23) {
            let acq = bit(w, 15);
            match (l, acq) {
                (true, false) => name("LDXR"),
                (true, true) => name("LDAXR"),
                (false, false) => name("STXR"),
                (false, true) => name("STLXR"),
            }
        } else if !bit(w, 15) {
            UNDEF
        } else if l {
            name("LDAR")
        } else {
            name("STLR")
        };
    }
    if bits(w, 27, 3) == 3 && bits(w, 24, 2) == 0 {
        return match size {
            0 | 1 => "LDR (literal)",
            2 => "LDRSW (literal)",
            _ => "PRFM (literal)",
        };
    }
    if bits(w, 27, 3) == 5 {
        let l = bit(w, 22);
        let mode = bits(w, 23, 3);
        if size == 3 || mode >= 4 || size == 1 && (!l || mode == 0) {
            return UNDEF;
        }
        return match (mode, l, size) {
            (0, false, _) => "STNP",
            (0, true, _) => "LDNP",
            (_, true, 1) => "LDPSW",
            (_, false, _) => "STP",
            (_, true, _) => "LDP",
        };
    }
    if bits(w, 27, 3) == 7 {
        return ldst_reg(w);
    }
    UNDEF
}

fn dp_reg(w: u32) -> &'static str {
    let sf = bit(w, 31);
    let op = bit(w, 30);
    let s = bit(w, 29);
    let m = bits(w, 16, 5);
    if !bit(w, 28) {
        let shift = bits(w, 22, 2);
        let imm6 = bits(w, 10, 6);
        if !bit(w, 24) {
            if !sf && imm6 >= 32 {
                return UNDEF;
            }
            let opc = bits(w, 29, 2) as usize;
            let n = bit(w, 21) as usize;
            return [
                ["AND (shifted register)", "BIC (shifted register)"],
                ["ORR (shifted register)", "ORN (shifted register)"],
                ["EOR (shifted register)", "EON (shifted register)"],
                ["ANDS (shifted register)", "BICS (shifted register)"],
            ][opc][n];
        }
        let k = (op as usize) * 2 + s as usize;
        if !bit(w, 21) {
            if shift == 3 || !sf && imm6 >= 32 {
                return UNDEF;
            }
            return ["ADD (shifted register)", "ADDS (shifted register)", "SUB (shifted register)", "SUBS (shifted register)"][k];
        }
        if shift != 0 || bits(w, 10, 3) > 4 {
            return UNDEF;
        }
        let _ = ADDSUB;
        return ["ADD (extended register)", "ADDS (extended register)", "SUB (extended register)", "SUBS (extended register)"]
            [k];
    }
    let op2 = bits(w, 21, 4);
    match op2 {
        0 => {
            if bits(w, 10, 6) != 0 {
                UNDEF
            } else {
                ["ADC", "ADCS", "SBC", "SBCS"][(op as usize) * 2 + s as usize]
            }
        }
        2 => {
            if !s || bit(w, 10) || bit(w, 4) {
                UNDEF
            } else {
                match (op, bit(w, 11)) {
                    (false, false) => "CCMN (register)",
                    (false, true) => "CCMN (immediate)",
                    (true, false) => "CCMP (register)",
                    (true, true) => "CCMP (immediate)",
                }
            }
        }
        4 => {
            if s || bit(w, 11) {
                UNDEF
            } else {
                ["CSEL", "CSINC", "CSINV", "CSNEG"][(op as usize) * 2 + bit(w, 10) as usize]
            }
        }
        6 => {
            let opcode = bits(w, 10, 6);
            if s {
                UNDEF
            } else if op {
                if m != 0 {
                    UNDEF
                } else {
                    match opcode {
                        0 => "RBIT",
                        1 => "REV16",
                        2 => {
                            if sf {
                                "REV32"
                            } else {
                                "REV"
                            }
                        }
                        3 if sf => "REV",
                        4 => "CLZ",
                        5 => "CLS",
                        _ => UNDEF,
                    }
                }
            } else {
                match opcode {
                    2 => "UDIV",
                    3 => "SDIV",
                    8 => "LSLV",
                    9 => "LSRV",
                    10 => "ASRV",
                    11 => "RORV",
                    _ => UNDEF,
                }
            }
        }
        8..=15 => {
            let op31 = bits(w, 21, 3);
            let o0 = bit(w, 15);
            if bits(w, 29, 2) != 0 {
                UNDEF
            } else if op31 == 0 {
                if o0 { "MSUB" } else { "MADD" }
            } else if !sf {
                UNDEF
            } else {
                match (op31, o0) {
                    (1, false) => "SMADDL",
                    (1, true) => "SMSUBL",
                    (5, false) => "UMADDL",
                    (5, true) => "UMSUBL",
                    (2, false) => "SMULH",
                    (6, false) => "UMULH",
                    _ => UNDEF,
                }
            }
        }
        _ => UNDEF,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inventory_is_consistent() {
        let mut names: Vec<&str> = ALL.iter().map(|o| o.name).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), ALL.len(), "duplicate opcode names");
        // A few known encodings.
        for (w, n) in [
            (0x91000400, "ADD (immediate)"),
            (0xab020020, "ADDS (shifted register)"),
            (0xa9bf7bfd, "STP"),
            (0xd4000841, "SVC"),
            (0xd69f03e0, "ERET"),
            (0xd503201f, "HINT"),
            (0xd503205f, "WFE"),
            (0xd503207f, "WFI"),
            (0xd5033f5f, "CLREX"),
            (0xd503379f, "DSB"),
            (0xd5033fdf, "ISB"),
            (0xd508871f, "TLBI"),
            (0xf9400020, "LDR (immediate)"),
            (0xb8616800, "LDR (register)"),
            (0xf8400000, "LDUR"),
            (0x00000000, "UNDEFINED"),
            (0xad3f07e0, "STP (SIMD&FP)"),
            (0x6d5fa408, "LDP (SIMD&FP)"),
            (0x6c841963, "STP (SIMD&FP, pre/post-index)"),
            (0x6dff0440, "LDP (SIMD&FP, pre/post-index)"),
            (0x3dc017e0, "LDR (immediate, SIMD&FP)"),
            (0x3d8017e0, "STR (immediate, SIMD&FP)"),
            (0x5e180404, "DUP (element)"),
            (0x5e080404, "DUP (element)"),
            (0x5e040404, "UNDEFINED"),
            (0x6cc41963, "LDP (SIMD&FP, pre/post-index)"),
            (0xacc41963, "UNDEFINED"),
            (0x14000001, "B"),
            (0x94000001, "BL"),
            (0x54000020, "B.cond"),
            (0xd65f03c0, "RET"),
            (0x10000000, "ADR"),
            (0x90000000, "ADRP"),
            (0x18000000, "LDR (literal)"),
            (0x98000000, "LDRSW (literal)"),
            (0xd8000000, "PRFM (literal)"),
            (0x885f7c00, "LDXR"),
            (0x08dffc00, "LDARB"),
        ] {
            assert_eq!(classify(w).name, n, "{w:#010x}");
        }
    }
}
