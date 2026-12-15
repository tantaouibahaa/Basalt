//! A small A64 disassembler for the comments of extracted code: the
//! classes that occur in pt-os's hand-written assembly (add/sub immediate,
//! register moves, load/store pairs and unsigned-offset loads/stores of
//! X/W/D/Q registers, MRS/MSR, branches, `eret`, `nop`, `udf`). Anything else prints as
//! `.inst 0x…`. The text follows `llvm-objdump` (aliases, hex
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
    ];
    let k = (op0, op1, crn, crm, op2);
    match known.iter().find(|(kk, _)| *kk == k) {
        Some((_, n)) => (*n).to_string(),
        None => format!("S{op0}_{op1}_C{crn}_C{crm}_{op2}"),
    }
}

fn imm(v: i64) -> String {
    if v < 0 { format!("#-0x{:x}", -v) } else { format!("#0x{v:x}") }
}

fn mem(base: u32, off: i64) -> String {
    let b = xreg(base, true, true);
    if off == 0 { format!("[{b}]") } else { format!("[{b}, {}]", imm(off)) }
}

fn sext(v: u32, bits: u32) -> i64 {
    let s = 64 - bits;
    ((u64::from(v) << s) as i64) >> s
}

/// Disassemble one word at address `pc` (used for branch targets).
pub fn disasm(w: u32, pc: u64) -> String {
    let bits = |lo: u32, len: u32| (w >> lo) & ((1u32 << len) - 1);
    let (rd, rn) = (bits(0, 5), bits(5, 5));
    let sf = bits(31, 1) == 1;
    // ADD/SUB (immediate), without flags: MOV to/from SP when #0.
    if bits(23, 6) == 0b100010 && bits(29, 1) == 0 {
        let sub = bits(30, 1) == 1;
        let sh = bits(22, 1);
        let v = i64::from(bits(10, 12)) << (12 * sh);
        if !sub && v == 0 && (rd == 31 || rn == 31) {
            return format!("mov {}, {}", xreg(rd, sf, true), xreg(rn, sf, true));
        }
        let op = if sub { "sub" } else { "add" };
        return format!("{op} {}, {}, {}", xreg(rd, sf, true), xreg(rn, sf, true), imm(v));
    }
    // ORR (shifted register) with XZR, LSL #0: MOV.
    if bits(24, 5) == 0b01010 && bits(29, 2) == 0b01 && bits(21, 1) == 0 && bits(22, 2) == 0 && bits(10, 6) == 0 && rn == 31 {
        return format!("mov {}, {}", xreg(rd, sf, false), xreg(bits(16, 5), sf, false));
    }
    // MOVZ: MOV (wide immediate).
    if bits(23, 6) == 0b100101 && bits(29, 2) == 0b10 {
        let v = u64::from(bits(5, 16)) << (16 * bits(21, 2));
        return format!("mov {}, #0x{v:x}", xreg(rd, sf, false));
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
    format!(".inst 0x{w:08x}")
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
}
