//! A small A64 disassembler for the comments of extracted code: the
//! classes that occur in pt-os's hand-written assembly (add/sub immediate,
//! register moves, load/store pairs and unsigned-offset loads/stores of
//! X/W/D/Q registers, MRS/MSR, branches, `eret`, `nop`, `udf`; for the boot
//! path also `adr`/`adrp`, logical immediates, shifted-register
//! add/sub/orr and compares, `lsr`/`ubfx`, literal loads,
//! register-offset stores, `b.cond`, barriers, `wfe`, `ic iallu`,
//! `tlbi vmalle1`; for the compiled `irq_stack_top` and `irq_exit`
//! pre/post-indexed loads/stores and shifted add immediates; for
//! `try_free_frame` the other logical operations, variable shifts and
//! `clrex`; for `AddressSpace::unmap` test-and-branch, bit-field inserts,
//! 32-bit logical immediates and `tlbi vae1is`). Anything else prints as `.inst 0x…`. The text follows `llvm-objdump` (aliases, hex
//! immediates), which a test cross-checks when LLVM is installed. It is
//! commentary only: the proofs use the instruction words.

fn xreg(r: u32, sf: bool, sp: bool) -> String {
    match (r, sf, sp) {
        (31, true, true) => "sp".into(),
        (31, false, true) => "wsp".into(),
        (31, true, false) => "xzr".into(),
        (31, false, false) => "wzr".into(),
        (r, true, _) => format!("x{r}"),
        (r, false, _) => format!("w{r}"),
    }
}

/// A system register key `(op0, op1, CRn, CRm, op2)`.
type SysKey = (u32, u32, u32, u32, u32);

/// The name LLVM prints for a system register (`op0:op1:CRn:CRm:op2`).
pub fn sysreg_name(op0: u32, op1: u32, crn: u32, crm: u32, op2: u32) -> String {
    let known: &[(SysKey, &str)] = &[
        ((3, 3, 4, 2, 0), "NZCV"),
        ((3, 3, 4, 2, 1), "DAIF"),
        ((3, 3, 4, 4, 0), "FPCR"),
        ((3, 3, 4, 4, 1), "FPSR"),
        ((3, 0, 4, 1, 0), "SP_EL0"),
        ((3, 0, 4, 2, 0), "SPSel"),
        ((3, 0, 4, 2, 2), "CurrentEL"),
        ((3, 0, 4, 0, 0), "SPSR_EL1"),
        ((3, 0, 4, 0, 1), "ELR_EL1"),
        ((3, 0, 1, 0, 0), "SCTLR_EL1"),
        ((3, 0, 1, 0, 2), "CPACR_EL1"),
        ((3, 0, 2, 0, 0), "TTBR0_EL1"),
        ((3, 0, 2, 0, 1), "TTBR1_EL1"),
        ((3, 0, 2, 0, 2), "TCR_EL1"),
        ((3, 0, 5, 2, 0), "ESR_EL1"),
        ((3, 0, 6, 0, 0), "FAR_EL1"),
        ((3, 0, 10, 2, 0), "MAIR_EL1"),
        ((3, 0, 12, 0, 0), "VBAR_EL1"),
        ((3, 0, 13, 0, 1), "CONTEXTIDR_EL1"),
        ((3, 0, 13, 0, 4), "TPIDR_EL1"),
        ((3, 3, 13, 0, 2), "TPIDR_EL0"),
        ((3, 3, 13, 0, 3), "TPIDRRO_EL0"),
        ((3, 0, 0, 0, 5), "MPIDR_EL1"),
        ((3, 3, 14, 0, 0), "CNTFRQ_EL0"),
        ((3, 3, 14, 0, 1), "CNTPCT_EL0"),
        ((3, 3, 14, 0, 2), "CNTVCT_EL0"),
        ((3, 3, 14, 2, 0), "CNTP_TVAL_EL0"),
        ((3, 3, 14, 2, 1), "CNTP_CTL_EL0"),
        ((3, 3, 14, 2, 2), "CNTP_CVAL_EL0"),
        ((3, 3, 14, 3, 1), "CNTV_CTL_EL0"),
        ((3, 0, 14, 1, 0), "CNTKCTL_EL1"),
        ((3, 0, 0, 0, 0), "MIDR_EL1"),
        ((2, 0, 0, 2, 2), "MDSCR_EL1"),
        ((3, 3, 9, 12, 0), "PMCR_EL0"),
        ((3, 3, 9, 14, 0), "PMUSERENR_EL0"),
        ((3, 4, 0, 0, 0), "VPIDR_EL2"),
        ((3, 4, 0, 0, 5), "VMPIDR_EL2"),
        ((3, 4, 1, 0, 0), "SCTLR_EL2"),
        ((3, 4, 1, 1, 0), "HCR_EL2"),
        ((3, 4, 1, 1, 1), "MDCR_EL2"),
        ((3, 4, 1, 1, 2), "CPTR_EL2"),
        ((3, 4, 1, 1, 3), "HSTR_EL2"),
        ((3, 4, 2, 1, 0), "VTTBR_EL2"),
        ((3, 4, 4, 0, 0), "SPSR_EL2"),
        ((3, 4, 4, 0, 1), "ELR_EL2"),
        ((3, 4, 14, 0, 3), "CNTVOFF_EL2"),
        ((3, 4, 14, 1, 0), "CNTHCTL_EL2"),
        ((3, 4, 14, 2, 1), "CNTHP_CTL_EL2"),
        ((3, 6, 1, 1, 0), "SCR_EL3"),
        ((3, 6, 1, 1, 2), "CPTR_EL3"),
        ((3, 6, 1, 3, 1), "MDCR_EL3"),
        ((3, 6, 4, 0, 0), "SPSR_EL3"),
        ((3, 6, 4, 0, 1), "ELR_EL3"),
    ];
    let k = (op0, op1, crn, crm, op2);
    match known.iter().find(|(kk, _)| *kk == k) {
        Some((_, n)) => (*n).to_string(),
        None => format!("S{op0}_{op1}_C{crn}_C{crm}_{op2}"),
    }
}

fn imm(v: i64) -> String {
    if v < 0 { format!("#-0x{:x}", v.unsigned_abs()) } else { format!("#0x{v:x}") }
}

fn mem(base: u32, off: i64) -> String {
    let b = xreg(base, true, true);
    if off == 0 { format!("[{b}]") } else { format!("[{b}, {}]", imm(off)) }
}

fn sext(v: u32, bits: u32) -> i64 {
    let s = 64 - bits;
    ((u64::from(v) << s) as i64) >> s
}

/// `DecodeBitMasks(N, imms, immr)`'s `(wmask, tmask)` at 64 bits, or
/// `None` for a reserved encoding.
pub fn bit_masks(n: u32, imms: u32, immr: u32) -> Option<(u64, u64)> {
    let v = (n << 6) | (!imms & 0x3f);
    if v == 0 {
        return None;
    }
    let len = 31 - v.leading_zeros();
    if len < 1 {
        return None;
    }
    let levels = (1u32 << len) - 1;
    let (s, r) = (imms & levels, immr & levels);
    if s == levels {
        return None;
    }
    let esize = 1u32 << len;
    let emask = if esize == 64 { u64::MAX } else { (1u64 << esize) - 1 };
    let ones = |k: u32| if k >= 64 { u64::MAX } else { (1u64 << k) - 1 };
    let welem = ones(s + 1);
    let telem = ones(((s.wrapping_sub(r)) & levels) + 1);
    let wm = if r == 0 { welem } else { ((welem >> r) | (welem << (esize - r))) & emask };
    let rep = |e: u64| (0..64 / esize).fold(0u64, |a, i| a | (e << (i * esize)));
    Some((rep(wm), rep(telem)))
}

const CONDS: [&str; 16] = ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"];

fn shift_suffix(t: u32, amt: u32) -> String {
    if amt == 0 && t == 0 { String::new() } else { format!(", {} #{amt}", ["lsl", "lsr", "asr", "ror"][t as usize]) }
}

/// The boot path's forms (after the others, so they never change how a
/// word of the forms above prints).
fn disasm_more(w: u32, pc: u64) -> Option<String> {
    let bits = |lo: u32, len: u32| (w >> lo) & ((1u32 << len) - 1);
    let (rd, rn) = (bits(0, 5), bits(5, 5));
    let sf = bits(31, 1) == 1;
    let named = [(0xd5033f9f, "dsb sy"), (0xd5033b9f, "dsb ish"), (0xd5033a9f, "dsb ishst"), (0xd50339bf, "dmb ishld"), (0xd5033fdf, "isb"), (0xd503205f, "wfe"), (0xd5033f5f, "clrex"), (0xd508751f, "ic iallu"), (0xd508871f, "tlbi vmalle1")];
    if let Some((_, n)) = named.iter().find(|(x, _)| *x == w) {
        return Some((*n).to_string());
    }
    // TLBI VAE1IS, Xt.
    if w & 0xffffffe0 == 0xd5088320 {
        return Some(format!("tlbi vae1is, {}", xreg(rd, true, false)));
    }
    // TBZ / TBNZ: a W register for bits 0 to 31.
    if bits(25, 6) == 0b011011 {
        let target = pc.wrapping_add((sext(bits(5, 14), 14) << 2) as u64);
        let bit = (bits(31, 1) << 5) | bits(19, 5);
        let op = if bits(24, 1) == 1 { "tbnz" } else { "tbz" };
        return Some(format!("{op} {}, #0x{bit:x}, 0x{target:x}", xreg(rd, sf, false)));
    }
    // Logical (immediate), 32-bit, but for the MOV alias.
    if !sf && bits(22, 7) == 0b1001000 && rn != 31 {
        let (wm, _) = bit_masks(0, bits(10, 6), bits(16, 6))?;
        let (n, m) = (xreg(rn, false, false), wm as u32);
        return Some(match bits(29, 2) {
            3 if rd == 31 => format!("tst {n}, #0x{m:x}"),
            3 => format!("ands {}, {n}, #0x{m:x}", xreg(rd, false, false)),
            o => format!("{} {}, {n}, #0x{m:x}", ["and", "orr", "eor"][o as usize], xreg(rd, false, true)),
        });
    }
    // BFM, 64-bit: BFI / BFXIL.
    if sf && bits(22, 9) == 0b011001101 && rn != 31 {
        let (immr, imms) = (bits(16, 6), bits(10, 6));
        let (d, n) = (xreg(rd, true, false), xreg(rn, true, false));
        return Some(if imms < immr {
            format!("bfi {d}, {n}, #{}, #{}", 64 - immr, imms + 1)
        } else {
            format!("bfxil {d}, {n}, #{immr}, #{}", imms - immr + 1)
        });
    }
    // ADR / ADRP.
    if bits(24, 5) == 0b10000 {
        let page = bits(31, 1) == 1;
        let off = sext((bits(5, 19) << 2) | bits(29, 2), 21);
        let target = if page {
            (pc & !0xfff).wrapping_add((off << 12) as u64)
        } else {
            pc.wrapping_add(off as u64)
        };
        let op = if page { "adrp" } else { "adr" };
        return Some(format!("{op} {}, 0x{target:x}", xreg(rd, true, false)));
    }
    // Logical (immediate), 64-bit: AND/ORR/EOR, ANDS (TST to XZR), and ORR
    // from XZR as MOV unless a MOVZ or MOVN could load the value.
    if sf && bits(23, 6) == 0b100100 {
        let (wm, _) = bit_masks(bits(22, 1), bits(10, 6), bits(16, 6))?;
        if bits(29, 2) == 3 {
            let n = xreg(rn, true, false);
            return Some(if rd == 31 { format!("tst {n}, #0x{wm:x}") } else { format!("ands {}, {n}, #0x{wm:x}", xreg(rd, true, false)) });
        }
        let one_half = |v: u64| (0..4).any(|i| v & !(0xffffu64 << (16 * i)) == 0);
        if bits(29, 2) == 1 && rn == 31 && !one_half(wm) && !one_half(!wm) {
            return Some(format!("mov {}, {}", xreg(rd, true, true), imm(wm as i64)));
        }
        let op = ["and", "orr", "eor"][bits(29, 2) as usize];
        return Some(format!("{op} {}, {}, #0x{wm:x}", xreg(rd, true, true), xreg(rn, true, false)));
    }
    // UBFM, 64-bit: LSR / UBFX / LSL / UBFIZ.
    if sf && bits(23, 8) == 0b10100110 && bits(22, 1) == 1 {
        let (immr, imms) = (bits(16, 6), bits(10, 6));
        let (d, n) = (xreg(rd, true, false), xreg(rn, true, false));
        if imms == 63 {
            return Some(format!("lsr {d}, {n}, #{immr}"));
        }
        if imms >= immr {
            return Some(format!("ubfx {d}, {n}, #{immr}, #{}", imms - immr + 1));
        }
        if imms + 1 == immr {
            return Some(format!("lsl {d}, {n}, #{}", 63 - imms));
        }
        return Some(format!("ubfiz {d}, {n}, #{}, #{}", 64 - immr, imms + 1));
    }
    // ADD/SUB (shifted register), 64-bit; SUBS to XZR is CMP.
    if sf && bits(24, 5) == 0b01011 && bits(21, 1) == 0 {
        let (rm, t, amt) = (bits(16, 5), bits(22, 2), bits(10, 6));
        let (sub, s) = (bits(30, 1) == 1, bits(29, 1) == 1);
        let tail = format!("{}{}", xreg(rm, true, false), shift_suffix(t, amt));
        if sub && s && rd == 31 {
            return Some(format!("cmp {}, {tail}", xreg(rn, true, false)));
        }
        if sub && !s && rn == 31 {
            return Some(format!("neg {}, {tail}", xreg(rd, true, false)));
        }
        let op = match (sub, s) {
            (false, false) => "add",
            (false, true) => "adds",
            (true, false) => "sub",
            (true, true) => "subs",
        };
        return Some(format!("{op} {}, {}, {tail}", xreg(rd, true, false), xreg(rn, true, false)));
    }
    // ORR (shifted register), 64-bit, not the MOV alias.
    if sf && bits(24, 5) == 0b01010 && bits(29, 2) == 0b01 && bits(21, 1) == 0 && rn != 31 {
        let (rm, t, amt) = (bits(16, 5), bits(22, 2), bits(10, 6));
        return Some(format!(
            "orr {}, {}, {}{}",
            xreg(rd, true, false),
            xreg(rn, true, false),
            xreg(rm, true, false),
            shift_suffix(t, amt)
        ));
    }
    // The other logical operations (shifted register), 64-bit; ANDS to XZR
    // is TST, ORN from XZR is MVN.
    if sf && bits(24, 5) == 0b01010 && (bits(29, 2) != 0b01 || bits(21, 1) == 1) {
        let (opc, n) = (bits(29, 2), bits(21, 1));
        let (d, a) = (xreg(rd, true, false), xreg(rn, true, false));
        let tail = format!("{}{}", xreg(bits(16, 5), true, false), shift_suffix(bits(22, 2), bits(10, 6)));
        return Some(match (opc, n) {
            (3, 0) if rd == 31 => format!("tst {a}, {tail}"),
            (1, 1) if rn == 31 => format!("mvn {d}, {tail}"),
            _ => format!("{} {d}, {a}, {tail}", [["and", "bic"], ["orr", "orn"], ["eor", "eon"], ["ands", "bics"]][opc as usize][n as usize]),
        });
    }
    // Shifts by a register: LSL, LSR, ASR, ROR.
    if w & 0x7fe0f000 == 0x1ac02000 {
        let r = |i: u32| xreg(i, sf, false);
        return Some(format!("{} {}, {}, {}", ["lsl", "lsr", "asr", "ror"][bits(10, 2) as usize], r(rd), r(rn), r(bits(16, 5))));
    }
    // SUBS (immediate) to XZR: CMP.
    if bits(23, 6) == 0b100010 && bits(29, 2) == 0b11 && rd == 31 {
        let v = i64::from(bits(10, 12)) << (12 * bits(22, 1));
        return Some(format!("cmp {}, {}", xreg(rn, sf, true), imm(v)));
    }
    // B.cond.
    if w & 0xff000010 == 0x54000000 {
        let target = pc.wrapping_add((sext(bits(5, 19), 19) << 2) as u64);
        return Some(format!("b.{} 0x{target:x}", CONDS[bits(0, 4) as usize]));
    }
    // LDR (literal), X.
    if w & 0xff000000 == 0x58000000 {
        let target = pc.wrapping_add((sext(bits(5, 19), 19) << 2) as u64);
        return Some(format!("ldr {}, 0x{target:x}", xreg(rd, true, false)));
    }
    // STR/LDR X or W, pre-index and post-index.
    if bits(27, 3) == 0b111 && bits(24, 3) == 0b000 && bits(21, 1) == 0 && bits(10, 1) == 1 && bits(30, 1) == 1 {
        let off = sext(bits(12, 9), 9);
        let r = xreg(rd, bits(31, 1) == 1, false);
        let op = match bits(22, 2) {
            0 => "str",
            1 => "ldr",
            _ => return None,
        };
        let b = xreg(rn, true, true);
        return Some(if bits(11, 1) == 1 {
            format!("{op} {r}, [{b}, {}]!", imm(off))
        } else {
            format!("{op} {r}, [{b}], {}", imm(off))
        });
    }
    // MSR DAIFSet / DAIFClr, #imm.
    if w & 0xfffff0df == 0xd50340df {
        let field = if bits(5, 1) == 0 { "DAIFSet" } else { "DAIFClr" };
        return Some(format!("msr {field}, #0x{:x}", bits(8, 4)));
    }
    // Load/store exclusive (LDXR/LDAXR/STXR/STLXR) and ordered (LDAR/STLR),
    // bytes, halfwords, words and doublewords.
    if bits(24, 6) == 0b001000 && bits(21, 1) == 0 && bits(10, 5) == 31 {
        let (size, o2, l, o0, rs) = (bits(30, 2), bits(23, 1), bits(22, 1) == 1, bits(15, 1) == 1, bits(16, 5));
        let suffix = ["b", "h", "", ""][size as usize];
        let t = xreg(rd, size == 3, false);
        let b = format!("[{}]", xreg(rn, true, true));
        return match (o2, l, o0) {
            (0, true, _) if rs == 31 => Some(format!("ld{}xr{suffix} {t}, {b}", if o0 { "a" } else { "" })),
            (0, false, _) => Some(format!("st{}xr{suffix} {}, {t}, {b}", if o0 { "l" } else { "" }, xreg(rs, false, false))),
            (1, true, true) if rs == 31 => Some(format!("ldar{suffix} {t}, {b}")),
            (1, false, true) if rs == 31 => Some(format!("stlr{suffix} {t}, {b}")),
            _ => None,
        };
    }
    // Conditional select: CSEL, CSINC (CSET, CINC), CSINV (CSETM, CINV),
    // CSNEG (CNEG).
    if bits(21, 8) == 0b11010100 && bits(11, 1) == 0 && bits(29, 1) == 0 {
        let (op, o2, rm, cond) = (bits(30, 1), bits(10, 1), bits(16, 5), bits(12, 4));
        let (d, n, m) = (xreg(rd, sf, false), xreg(rn, sf, false), xreg(rm, sf, false));
        let c = CONDS[cond as usize];
        let inv = CONDS[(cond ^ 1) as usize];
        let al = cond >> 1 == 7;
        return Some(match (op, o2) {
            (0, 0) => format!("csel {d}, {n}, {m}, {c}"),
            (0, 1) if rm == 31 && rn == 31 && !al => format!("cset {d}, {inv}"),
            (0, 1) if rm == rn && !al => format!("cinc {d}, {n}, {inv}"),
            (0, 1) => format!("csinc {d}, {n}, {m}, {c}"),
            (1, 0) if rm == 31 && rn == 31 && !al => format!("csetm {d}, {inv}"),
            (1, 0) if rm == rn && !al => format!("cinv {d}, {n}, {inv}"),
            (1, 0) => format!("csinv {d}, {n}, {m}, {c}"),
            _ if rm == rn && !al => format!("cneg {d}, {n}, {inv}"),
            _ => format!("csneg {d}, {n}, {m}, {c}"),
        });
    }
    // STR/LDR X (register offset), LSL #3 or no shift.
    if bits(21, 11) & 0b11111111101 == 0b11111000001 && bits(10, 2) == 0b10 && bits(13, 3) == 0b011 {
        let op = if bits(22, 1) == 1 { "ldr" } else { "str" };
        let sh = if bits(12, 1) == 1 { ", lsl #3" } else { "" };
        return Some(format!(
            "{op} {}, [{}, {}{sh}]",
            xreg(rd, true, false),
            xreg(rn, true, true),
            xreg(bits(16, 5), true, false)
        ));
    }
    None
}

/// Disassemble one word at address `pc` (used for branch targets).
pub fn disasm(w: u32, pc: u64) -> String {
    let bits = |lo: u32, len: u32| (w >> lo) & ((1u32 << len) - 1);
    let (rd, rn) = (bits(0, 5), bits(5, 5));
    let sf = bits(31, 1) == 1;
    // ADD/SUB (immediate), without flags: MOV to/from SP when #0; a
    // shifted immediate prints as `#imm, lsl #12`, as `llvm-objdump` does.
    if bits(23, 6) == 0b100010 && bits(29, 1) == 0 {
        let sub = bits(30, 1) == 1;
        let sh = bits(22, 1);
        let v = i64::from(bits(10, 12));
        if !sub && v == 0 && (rd == 31 || rn == 31) {
            return format!("mov {}, {}", xreg(rd, sf, true), xreg(rn, sf, true));
        }
        let op = if sub { "sub" } else { "add" };
        let opnd = if sh == 1 { format!("{}, lsl #12", imm(v)) } else { imm(v) };
        return format!("{op} {}, {}, {opnd}", xreg(rd, sf, true), xreg(rn, sf, true));
    }
    // ORR (shifted register) with XZR, LSL #0: MOV.
    if bits(24, 5) == 0b01010 && bits(29, 2) == 0b01 && bits(21, 1) == 0 && bits(22, 2) == 0 && bits(10, 6) == 0 && rn == 31 {
        return format!("mov {}, {}", xreg(rd, sf, false), xreg(bits(16, 5), sf, false));
    }
    // MOVZ: MOV (wide immediate).
    if bits(23, 6) == 0b100101 && bits(29, 2) == 0b10 {
        let v = u64::from(bits(5, 16)) << (16 * bits(21, 2));
        return format!("mov {}, {}", xreg(rd, sf, false), imm(v as i64));
    }
    // Load/store pair, signed offset / pre-index / post-index.
    if bits(27, 3) == 0b101 && matches!(bits(23, 3), 1..=3) {
        let v = bits(26, 1) == 1;
        let opc = bits(30, 2);
        let l = bits(22, 1) == 1;
        let (prefix, scale) = match (v, opc) {
            (false, 0) => ("w", 2),
            (false, 2) => ("x", 3),
            (true, 0) => ("s", 2),
            (true, 1) => ("d", 3),
            (true, 2) => ("q", 4),
            _ => return format!(".inst 0x{w:08x}"),
        };
        let off = sext(bits(15, 7), 7) << scale;
        let r = |n: u32| if !v { xreg(n, prefix == "x", false) } else { format!("{prefix}{n}") };
        let addr = match bits(23, 3) {
            2 => mem(rn, off),
            3 => format!("[{}, {}]!", xreg(rn, true, true), imm(off)),
            _ => format!("[{}], {}", xreg(rn, true, true), imm(off)),
        };
        let op = if l { "ldp" } else { "stp" };
        return format!("{op} {}, {}, {addr}", r(rd), r(bits(10, 5)));
    }
    // Load/store register, unsigned offset (integer and D registers).
    if bits(27, 3) == 0b111 && bits(24, 2) == 0b01 {
        let size = bits(30, 2);
        let v = bits(26, 1) == 1;
        let opc = bits(22, 2);
        let off = i64::from(bits(10, 12)) << size;
        let (op, r) = match (v, size, opc) {
            (false, 3, 0) => ("str", xreg(rd, true, false)),
            (false, 3, 1) => ("ldr", xreg(rd, true, false)),
            (false, 2, 0) => ("str", xreg(rd, false, false)),
            (false, 2, 1) => ("ldr", xreg(rd, false, false)),
            (false, 0, 0) => ("strb", xreg(rd, false, false)),
            (false, 0, 1) => ("ldrb", xreg(rd, false, false)),
            (true, 3, 0) => ("str", format!("d{rd}")),
            (true, 3, 1) => ("ldr", format!("d{rd}")),
            _ => return format!(".inst 0x{w:08x}"),
        };
        return format!("{op} {r}, {}", mem(rn, off));
    }
    // MRS / MSR (register).
    if bits(22, 10) == 0b1101010100 && bits(20, 1) == 1 {
        let name = sysreg_name(2 + bits(19, 1), bits(16, 3), bits(12, 4), bits(8, 4), bits(5, 3));
        let t = xreg(rd, true, false);
        return if bits(21, 1) == 1 { format!("mrs {t}, {name}") } else { format!("msr {name}, {t}") };
    }
    // Branches.
    if w & 0xfffffc1f == 0xd65f0000 {
        return if rn == 30 { "ret".into() } else { format!("ret {}", xreg(rn, true, false)) };
    }
    if w & 0xfffffc1f == 0xd61f0000 {
        return format!("br {}", xreg(rn, true, false));
    }
    if w & 0xfffffc1f == 0xd63f0000 {
        return format!("blr {}", xreg(rn, true, false));
    }
    if bits(26, 5) == 0b00101 {
        let target = pc.wrapping_add((sext(bits(0, 26), 26) << 2) as u64);
        let op = if bits(31, 1) == 1 { "bl" } else { "b" };
        return format!("{op} 0x{target:x}");
    }
    if bits(25, 6) == 0b011010 {
        let target = pc.wrapping_add((sext(bits(5, 19), 19) << 2) as u64);
        let op = if bits(24, 1) == 1 { "cbnz" } else { "cbz" };
        return format!("{op} {}, 0x{target:x}", xreg(rd, sf, false));
    }
    if w == 0xd69f03e0 {
        return "eret".into();
    }
    if w == 0xd503201f {
        return "nop".into();
    }
    if w >> 16 == 0 {
        return format!("udf #0x{:x}", w & 0xffff);
    }
    if bits(21, 11) == 0b11010100001 && bits(0, 5) == 0 {
        return format!("brk #0x{:x}", bits(5, 16));
    }
    disasm_more(w, pc).unwrap_or_else(|| format!(".inst 0x{w:08x}"))
}

#[cfg(test)]
mod tests {
    use super::disasm;

    #[test]
    fn pt_switch_forms() {
        let cases: &[(u32, &str)] = &[
            (0xd10303ff, "sub sp, sp, #0xc0"),
            (0xa90053f3, "stp x19, x20, [sp]"),
            (0xa9015bf5, "stp x21, x22, [sp, #0x10]"),
            (0x6d0627e8, "stp d8, d9, [sp, #0x60]"),
            (0xd53b4229, "mrs x9, DAIF"),
            (0xd53b440a, "mrs x10, FPCR"),
            (0xf90053e9, "str x9, [sp, #0xa0]"),
            (0x29152fea, "stp w10, w11, [sp, #0xa8]"),
            (0xd5384109, "mrs x9, SP_EL0"),
            (0xd53bd04a, "mrs x10, TPIDR_EL0"),
            (0x910003e9, "mov x9, sp"),
            (0xf9000009, "str x9, [x0]"),
            (0x9100003f, "mov sp, x1"),
            (0xa94053f3, "ldp x19, x20, [sp]"),
            (0x6d4627e8, "ldp d8, d9, [sp, #0x60]"),
            (0x29552fea, "ldp w10, w11, [sp, #0xa8]"),
            (0xd51b440a, "msr FPCR, x10"),
            (0xd5184109, "msr SP_EL0, x9"),
            (0xf94053e9, "ldr x9, [sp, #0xa0]"),
            (0x910303ff, "add sp, sp, #0xc0"),
            (0xaa0203e0, "mov x0, x2"),
            (0xd65f03c0, "ret"),
            (0xa9bf7bfd, "stp x29, x30, [sp, #-0x10]!"),
            (0xd280001d, "mov x29, #0x0"),
            (0xd4200020, "brk #0x1"),
            (0x00000000, "udf #0x0"),
            (0xd503201f, "nop"),
            (0xd69f03e0, "eret"),
            (0xad490400, "ldp q0, q1, [x0, #0x120]"),
            (0xad187c1e, "stp q30, q31, [x0, #0x300]"),
            (0xa8c10fe2, "ldp x2, x3, [sp], #0x10"),
            (0xd5384022, "mrs x2, ELR_EL1"),
            (0xd5184002, "msr SPSR_EL1, x2"),
        ];
        for &(w, t) in cases {
            assert_eq!(disasm(w, 0), t, "{w:08x}");
        }
        assert_eq!(disasm(0x94001b20, 0x40081cf0), "bl 0x40088970");
        assert_eq!(disasm(0x35000060, 0x40081ce4), "cbnz w0, 0x40081cf0");
    }

    #[test]
    fn boot_forms() {
        let cases: &[(u32, u64, &str)] = &[
            (0x92401e73, 0, "and x19, x19, #0xff"),
            (0x926ba94b, 0, "and x11, x10, #0xffffffffffe00000"),
            (0xb2400529, 0, "orr x9, x9, #0x3"),
            (0x8b130d29, 0, "add x9, x9, x19, lsl #3"),
            (0xeb0a021f, 0, "cmp x16, x10"),
            (0xaa0d0211, 0, "orr x17, x16, x13"),
            (0xf10801ff, 0, "cmp x15, #0x200"),
            (0xd342fe94, 0, "lsr x20, x20, #2"),
            (0xd355754c, 0, "ubfx x12, x10, #21, #9"),
            (0xf82c7969, 0, "str x9, [x11, x12, lsl #3]"),
            (0xd5033f9f, 0, "dsb sy"),
            (0xd508871f, 0, "tlbi vmalle1"),
            (0xf00004a9, 0x4008002c, "adrp x9, 0x40117000"),
            (0x10fffd8a, 0x40080050, "adr x10, 0x40080000"),
            (0x54fffec3, 0x400800cc, "b.lo 0x400800a4"),
            (0x58000e0d, 0x40080098, "ldr x13, 0x40080258"),
            (0xd51be33f, 0, "msr CNTV_CTL_EL0, xzr"),
            // `irq_stack_top` and `kernel::irq_exit`.
            (0xf1000c1f, 0, "cmp x0, #0x3"),
            (0x540000c8, 0x4008bb58, "b.hi 0x4008bb70"),
            (0x104a2688, 0x4008bb60, "adr x8, 0x40120030"),
            (0x8b003908, 0, "add x8, x8, x0, lsl #14"),
            (0x91401100, 0, "add x0, x8, #0x4, lsl #12"),
            (0xf81f0ffe, 0, "str x30, [sp, #-0x10]!"),
            (0xf84107fe, 0, "ldr x30, [sp], #0x10"),
            (0x34000068, 0x40090088, "cbz w8, 0x40090094"),
            // `arch::user::el0_irq_leave`.
            (0xd50342df, 0, "msr DAIFSet, #0x2"),
            (0x085ffd2a, 0, "ldaxrb w10, [x9]"),
            (0x080bfd3f, 0, "stlxrb w11, wzr, [x9]"),
            (0x1a9f07e0, 0, "cset w0, ne"),
            (0xb4000169, 0x4008e144, "cbz x9, 0x4008e170"),
        ];
        for &(w, pc, t) in cases {
            assert_eq!(disasm(w, pc), t, "{w:08x}");
        }
    }

    #[test]
    fn try_free_frame_forms() {
        for (w, text) in [
            (0xf2402c1f, "tst x0, #0xfff"),
            (0xb26287e8, "mov x8, #-0x40000000"),
            (0x9acd210d, "lsl x13, x8, x13"),
            (0xea0d019f, "tst x12, x13"),
            (0x8a2d0188, "bic x8, x12, x13"),
            (0xd5033f5f, "clrex"),
            (0xcb0b03ec, "neg x12, x11"),
            (0xd2f00009, "mov x9, #-0x8000000000000000"),
        ] {
            assert_eq!(disasm(w, 0), text);
        }
    }

    #[test]
    fn unmap_forms() {
        for (w, pc, text) in [
            (0x36000328, 0x4008bfc0, "tbz w8, #0x0, 0x4008c024"),
            (0xb37d2109, 0, "bfi x9, x8, #3, #9"),
            (0xd5033a9f, 0, "dsb ishst"),
            (0xd5088328, 0, "tlbi vae1is, x8"),
            (0xd5033b9f, 0, "dsb ish"),
            (0x12001c08, 0, "and w8, w0, #0xff"),
            (0xd37df382, 0, "lsl x2, x28, #3"),
        ] {
            assert_eq!(disasm(w, pc), text);
        }
    }
}
