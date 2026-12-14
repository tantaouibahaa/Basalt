//! An encoder for the A64 integer subset: each [`Insn`] knows its 32-bit
//! encoding and an assembler spelling that `llvm-mc` accepts.
//!
//! The encoder is written from the encoding tables of the Arm ARM (C4.1).
//! It is deliberately separate from the decoder in [`crate::refsim`], which
//! works from the bits alone, so the two check each other.

use std::fmt::Write as _;

/// Shift type of a shifted-register operand (`shift` field).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shift {
    Lsl = 0,
    Lsr = 1,
    Asr = 2,
    Ror = 3,
}

impl Shift {
    pub const ALL: [Shift; 4] = [Shift::Lsl, Shift::Lsr, Shift::Asr, Shift::Ror];
    pub fn name(self) -> &'static str {
        ["lsl", "lsr", "asr", "ror"][self as usize]
    }
}

/// Extend type of an extended-register operand (`option` field).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extend {
    Uxtb = 0,
    Uxth = 1,
    Uxtw = 2,
    Uxtx = 3,
    Sxtb = 4,
    Sxth = 5,
    Sxtw = 6,
    Sxtx = 7,
}

impl Extend {
    pub const ALL: [Extend; 8] = [
        Extend::Uxtb,
        Extend::Uxth,
        Extend::Uxtw,
        Extend::Uxtx,
        Extend::Sxtb,
        Extend::Sxth,
        Extend::Sxtw,
        Extend::Sxtx,
    ];
    pub fn from_bits(b: u32) -> Extend {
        Extend::ALL[(b & 7) as usize]
    }
    pub fn name(self) -> &'static str {
        ["uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx"][self as usize]
    }
}

/// Condition codes (`cond` field).
pub const COND_NAMES: [&str; 16] = [
    "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv",
];

/// Addressing mode of a single-register load/store with an immediate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Addr {
    /// `[Xn, #imm12 * size]`
    Unsigned(u16),
    /// `[Xn, #simm9]!`
    Pre(i16),
    /// `[Xn], #simm9`
    Post(i16),
    /// `[Xn, #simm9]` (LDUR/STUR)
    Unscaled(i16),
}

/// Addressing mode of a load/store pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairAddr {
    Offset(i8),
    Pre(i8),
    Post(i8),
}

/// Single-register load/store kinds, as (`size`, `opc`) of the
/// "load/store register" encodings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LdSt {
    Strb,
    Ldrb,
    Ldrsbx,
    Ldrsbw,
    Strh,
    Ldrh,
    Ldrshx,
    Ldrshw,
    Strw,
    Ldrw,
    Ldrsw,
    Strx,
    Ldrx,
}

impl LdSt {
    pub const ALL: [LdSt; 13] = [
        LdSt::Strb,
        LdSt::Ldrb,
        LdSt::Ldrsbx,
        LdSt::Ldrsbw,
        LdSt::Strh,
        LdSt::Ldrh,
        LdSt::Ldrshx,
        LdSt::Ldrshw,
        LdSt::Strw,
        LdSt::Ldrw,
        LdSt::Ldrsw,
        LdSt::Strx,
        LdSt::Ldrx,
    ];
    /// (size, opc)
    pub fn bits(self) -> (u32, u32) {
        match self {
            LdSt::Strb => (0, 0),
            LdSt::Ldrb => (0, 1),
            LdSt::Ldrsbx => (0, 2),
            LdSt::Ldrsbw => (0, 3),
            LdSt::Strh => (1, 0),
            LdSt::Ldrh => (1, 1),
            LdSt::Ldrshx => (1, 2),
            LdSt::Ldrshw => (1, 3),
            LdSt::Strw => (2, 0),
            LdSt::Ldrw => (2, 1),
            LdSt::Ldrsw => (2, 2),
            LdSt::Strx => (3, 0),
            LdSt::Ldrx => (3, 1),
        }
    }
    pub fn size_log2(self) -> u32 {
        self.bits().0
    }
    pub fn is_store(self) -> bool {
        self.bits().1 == 0
    }
    /// Whether the transfer register is an X register.
    pub fn xt(self) -> bool {
        matches!(self, LdSt::Ldrsbx | LdSt::Ldrshx | LdSt::Ldrsw | LdSt::Strx | LdSt::Ldrx)
    }
    fn stem(self) -> &'static str {
        match self {
            LdSt::Strb => "strb",
            LdSt::Ldrb => "ldrb",
            LdSt::Ldrsbx | LdSt::Ldrsbw => "ldrsb",
            LdSt::Strh => "strh",
            LdSt::Ldrh => "ldrh",
            LdSt::Ldrshx | LdSt::Ldrshw => "ldrsh",
            LdSt::Strw | LdSt::Strx => "str",
            LdSt::Ldrw | LdSt::Ldrx => "ldr",
            LdSt::Ldrsw => "ldrsw",
        }
    }
}

/// Pair kinds: (`opc`, L).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pair {
    Stpw,
    Ldpw,
    Ldpsw,
    Stpx,
    Ldpx,
}

impl Pair {
    pub const ALL: [Pair; 5] = [Pair::Stpw, Pair::Ldpw, Pair::Ldpsw, Pair::Stpx, Pair::Ldpx];
    pub fn bits(self) -> (u32, u32) {
        match self {
            Pair::Stpw => (0, 0),
            Pair::Ldpw => (0, 1),
            Pair::Ldpsw => (1, 1),
            Pair::Stpx => (2, 0),
            Pair::Ldpx => (2, 1),
        }
    }
    pub fn is_store(self) -> bool {
        self.bits().1 == 0
    }
    /// Bytes per element.
    pub fn elem(self) -> u32 {
        if matches!(self, Pair::Stpx | Pair::Ldpx) { 8 } else { 4 }
    }
    pub fn xt(self) -> bool {
        matches!(self, Pair::Stpx | Pair::Ldpx | Pair::Ldpsw)
    }
}

/// One instruction of the integer subset. Register numbers are 0..=31;
/// whether 31 means SP or ZR is decided by the form, as in the Arm ARM.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Insn {
    AddSubImm { sf: bool, sub: bool, s: bool, sh: bool, imm12: u16, rn: u8, rd: u8 },
    AddSubShift { sf: bool, sub: bool, s: bool, shift: Shift, rm: u8, imm6: u8, rn: u8, rd: u8 },
    AddSubExt { sf: bool, sub: bool, s: bool, rm: u8, ext: Extend, imm3: u8, rn: u8, rd: u8 },
    AdcSbc { sf: bool, sub: bool, s: bool, rm: u8, rn: u8, rd: u8 },
    /// opc: 0 AND, 1 ORR, 2 EOR, 3 ANDS.
    LogImm { sf: bool, opc: u8, n: bool, immr: u8, imms: u8, rn: u8, rd: u8 },
    /// opc as for LogImm; `inv` is the N bit (BIC, ORN, EON, BICS).
    LogShift { sf: bool, opc: u8, inv: bool, shift: Shift, rm: u8, imm6: u8, rn: u8, rd: u8 },
    /// op2: 0 LSLV, 1 LSRV, 2 ASRV, 3 RORV.
    ShiftV { sf: bool, op2: u8, rm: u8, rn: u8, rd: u8 },
    /// op31: 0 MADD/MSUB, 1 SMADDL/SMSUBL, 2 SMULH, 5 UMADDL/UMSUBL, 6 UMULH.
    MulAdd { sf: bool, op31: u8, o0: bool, rm: u8, ra: u8, rn: u8, rd: u8 },
    Div { sf: bool, signed: bool, rm: u8, rn: u8, rd: u8 },
    /// (op, op2): CSEL (0,0), CSINC (0,1), CSINV (1,0), CSNEG (1,1).
    CondSel { sf: bool, op: bool, o2: bool, rm: u8, cond: u8, rn: u8, rd: u8 },
    /// CCMN (`cmp` false) / CCMP (`cmp` true); `imm` selects imm5 in `rm`.
    CondCmp { sf: bool, cmp: bool, imm: bool, rm: u8, cond: u8, rn: u8, nzcv: u8 },
    /// opc: 0 SBFM, 1 BFM, 2 UBFM.
    Bitfield { sf: bool, opc: u8, immr: u8, imms: u8, rn: u8, rd: u8 },
    Extr { sf: bool, rm: u8, imms: u8, rn: u8, rd: u8 },
    /// opcode: 0 RBIT, 1 REV16, 2 REV32 (X) / REV (W), 3 REV (X), 4 CLZ, 5 CLS.
    Dp1 { sf: bool, opcode: u8, rn: u8, rd: u8 },
    /// opc: 0 MOVN, 2 MOVZ, 3 MOVK.
    MovWide { sf: bool, opc: u8, hw: u8, imm16: u16, rd: u8 },
    LdStImm { kind: LdSt, addr: Addr, rn: u8, rt: u8 },
    /// Register offset: `option` is the extend (UXTW, LSL=UXTX, SXTW, SXTX),
    /// `s` scales the index by the access size.
    LdStReg { kind: LdSt, rm: u8, ext: Extend, s: bool, rn: u8, rt: u8 },
    LdStPair { kind: Pair, addr: PairAddr, rt2: u8, rn: u8, rt: u8 },
    /// Anything else (system instructions, exclusives, branches): the
    /// encoding and text are supplied by the caller.
    Raw { enc: u32, text: String },
}

fn b(x: bool) -> u32 {
    x as u32
}

/// Register name: `sp_form` means register 31 is SP rather than ZR.
pub fn reg(sf: bool, r: u8, sp_form: bool) -> String {
    match (r, sf, sp_form) {
        (31, true, true) => "sp".into(),
        (31, false, true) => "wsp".into(),
        (31, true, false) => "xzr".into(),
        (31, false, false) => "wzr".into(),
        (_, true, _) => format!("x{r}"),
        (_, false, _) => format!("w{r}"),
    }
}

fn hex(v: u64) -> String {
    if v < 10 { format!("{v}") } else { format!("{v:#x}") }
}

/// Mask of the low `n` bits (n in 0..=64).
pub fn ones(n: u32) -> u64 {
    if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}

/// Rotate right within an `e`-bit element.
fn ror_e(x: u64, r: u32, e: u32) -> u64 {
    let r = r % e;
    let m = ones(e);
    let x = x & m;
    if r == 0 { x } else { ((x >> r) | (x << (e - r))) & m }
}

/// Encode `value` as an A64 logical (bitmask) immediate for a `width`-bit
/// operation (32 or 64). Returns (N, immr, imms), or `None` when the value
/// is not representable (0, all ones, or not a replicated rotated run).
pub fn encode_bitmask(value: u64, width: u32) -> Option<(bool, u8, u8)> {
    let v = value & ones(width);
    if width == 32 && value >> 32 != 0 {
        return None;
    }
    if v == 0 || v == ones(width) {
        return None;
    }
    // Smallest element size whose replication gives v.
    let mut e = 2;
    loop {
        let elem = v & ones(e);
        let mut rep = 0u64;
        let mut i = 0;
        while i < width {
            rep |= elem << i;
            i += e;
        }
        if rep == v {
            break;
        }
        e *= 2;
        if e > width {
            return None;
        }
    }
    let elem = v & ones(e);
    let k = elem.count_ones();
    if k == 0 || k == e {
        return None;
    }
    // elem must equal ROR(Ones(k), r) for some r.
    let run = ones(k);
    let r = (0..e).find(|&r| ror_e(run, r, e) == elem)?;
    let n = e == 64;
    let imms = ((!(2 * e - 1)) & 0x3f) as u8 | (k - 1) as u8;
    Some((n, r as u8, imms))
}

impl Insn {
    /// The 32-bit encoding.
    pub fn encode(&self) -> u32 {
        use Insn::*;
        let r = |x: u8| x as u32 & 31;
        match self {
            AddSubImm { sf, sub, s, sh, imm12, rn, rd } => {
                b(*sf) << 31
                    | b(*sub) << 30
                    | b(*s) << 29
                    | 0b100010 << 23
                    | b(*sh) << 22
                    | (*imm12 as u32 & 0xfff) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            AddSubShift { sf, sub, s, shift, rm, imm6, rn, rd } => {
                b(*sf) << 31
                    | b(*sub) << 30
                    | b(*s) << 29
                    | 0b01011 << 24
                    | (*shift as u32) << 22
                    | r(*rm) << 16
                    | (*imm6 as u32 & 63) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            AddSubExt { sf, sub, s, rm, ext, imm3, rn, rd } => {
                b(*sf) << 31
                    | b(*sub) << 30
                    | b(*s) << 29
                    | 0b01011001 << 21
                    | r(*rm) << 16
                    | (*ext as u32) << 13
                    | (*imm3 as u32 & 7) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            AdcSbc { sf, sub, s, rm, rn, rd } => {
                b(*sf) << 31 | b(*sub) << 30 | b(*s) << 29 | 0b11010000 << 21 | r(*rm) << 16 | r(*rn) << 5 | r(*rd)
            }
            LogImm { sf, opc, n, immr, imms, rn, rd } => {
                b(*sf) << 31
                    | (*opc as u32 & 3) << 29
                    | 0b100100 << 23
                    | b(*n) << 22
                    | (*immr as u32 & 63) << 16
                    | (*imms as u32 & 63) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            LogShift { sf, opc, inv, shift, rm, imm6, rn, rd } => {
                b(*sf) << 31
                    | (*opc as u32 & 3) << 29
                    | 0b01010 << 24
                    | (*shift as u32) << 22
                    | b(*inv) << 21
                    | r(*rm) << 16
                    | (*imm6 as u32 & 63) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            ShiftV { sf, op2, rm, rn, rd } => {
                b(*sf) << 31 | 0b0011010110 << 21 | r(*rm) << 16 | 0b0010 << 12 | (*op2 as u32 & 3) << 10 | r(*rn) << 5 | r(*rd)
            }
            MulAdd { sf, op31, o0, rm, ra, rn, rd } => {
                b(*sf) << 31
                    | 0b0011011 << 24
                    | (*op31 as u32 & 7) << 21
                    | r(*rm) << 16
                    | b(*o0) << 15
                    | r(*ra) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            Div { sf, signed, rm, rn, rd } => {
                b(*sf) << 31 | 0b0011010110 << 21 | r(*rm) << 16 | 0b00001 << 11 | b(*signed) << 10 | r(*rn) << 5 | r(*rd)
            }
            CondSel { sf, op, o2, rm, cond, rn, rd } => {
                b(*sf) << 31
                    | b(*op) << 30
                    | 0b11010100 << 21
                    | r(*rm) << 16
                    | (*cond as u32 & 15) << 12
                    | b(*o2) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            CondCmp { sf, cmp, imm, rm, cond, rn, nzcv } => {
                b(*sf) << 31
                    | b(*cmp) << 30
                    | 1 << 29
                    | 0b11010010 << 21
                    | r(*rm) << 16
                    | (*cond as u32 & 15) << 12
                    | b(*imm) << 11
                    | r(*rn) << 5
                    | (*nzcv as u32 & 15)
            }
            Bitfield { sf, opc, immr, imms, rn, rd } => {
                b(*sf) << 31
                    | (*opc as u32 & 3) << 29
                    | 0b100110 << 23
                    | b(*sf) << 22
                    | (*immr as u32 & 63) << 16
                    | (*imms as u32 & 63) << 10
                    | r(*rn) << 5
                    | r(*rd)
            }
            Extr { sf, rm, imms, rn, rd } => {
                b(*sf) << 31 | 0b00100111 << 23 | b(*sf) << 22 | r(*rm) << 16 | (*imms as u32 & 63) << 10 | r(*rn) << 5 | r(*rd)
            }
            Dp1 { sf, opcode, rn, rd } => {
                b(*sf) << 31 | 0b1011010110 << 21 | (*opcode as u32 & 63) << 10 | r(*rn) << 5 | r(*rd)
            }
            MovWide { sf, opc, hw, imm16, rd } => {
                b(*sf) << 31 | (*opc as u32 & 3) << 29 | 0b100101 << 23 | (*hw as u32 & 3) << 21 | (*imm16 as u32) << 5 | r(*rd)
            }
            LdStImm { kind, addr, rn, rt } => {
                let (size, opc) = kind.bits();
                let base = size << 30 | 0b111 << 27 | opc << 22 | r(*rn) << 5 | r(*rt);
                match addr {
                    Addr::Unsigned(i) => base | 1 << 24 | (*i as u32 & 0xfff) << 10,
                    Addr::Pre(i) => base | (*i as u32 & 0x1ff) << 12 | 0b11 << 10,
                    Addr::Post(i) => base | (*i as u32 & 0x1ff) << 12 | 0b01 << 10,
                    Addr::Unscaled(i) => base | (*i as u32 & 0x1ff) << 12,
                }
            }
            LdStReg { kind, rm, ext, s, rn, rt } => {
                let (size, opc) = kind.bits();
                size << 30
                    | 0b111 << 27
                    | opc << 22
                    | 1 << 21
                    | r(*rm) << 16
                    | (*ext as u32) << 13
                    | b(*s) << 12
                    | 0b10 << 10
                    | r(*rn) << 5
                    | r(*rt)
            }
            LdStPair { kind, addr, rt2, rn, rt } => {
                let (opc, l) = kind.bits();
                let (mode, imm) = match addr {
                    PairAddr::Post(i) => (1, *i),
                    PairAddr::Offset(i) => (2, *i),
                    PairAddr::Pre(i) => (3, *i),
                };
                opc << 30 | 0b101 << 27 | mode << 23 | l << 22 | (imm as u32 & 0x7f) << 15 | r(*rt2) << 10 | r(*rn) << 5 | r(*rt)
            }
            Raw { enc, .. } => *enc,
        }
    }

    /// Assembler text in a spelling `llvm-mc` accepts. Common aliases are
    /// used where the Arm ARM marks them as the preferred disassembly, so
    /// that the cross-check also covers the alias rules.
    pub fn text(&self) -> String {
        use Insn::*;
        match self {
            AddSubImm { sf, sub, s, sh, imm12, rn, rd } => {
                let op = if *sub { "sub" } else { "add" };
                let sfx = if *s { "s" } else { "" };
                let sh = if *sh { ", lsl #12" } else { "" };
                let rdn = reg(*sf, *rd, !*s);
                let rnn = reg(*sf, *rn, true);
                if *s && *rd == 31 {
                    let a = if *sub { "cmp" } else { "cmn" };
                    format!("{a} {rnn}, #{}{sh}", hex(*imm12 as u64))
                } else if !*s && !*sub && *imm12 == 0 && sh.is_empty() && (*rd == 31 || *rn == 31) {
                    format!("mov {rdn}, {rnn}")
                } else {
                    format!("{op}{sfx} {rdn}, {rnn}, #{}{sh}", hex(*imm12 as u64))
                }
            }
            AddSubShift { sf, sub, s, shift, rm, imm6, rn, rd } => {
                let sfx = if *s { "s" } else { "" };
                let sh = if *imm6 == 0 && *shift == Shift::Lsl {
                    String::new()
                } else {
                    format!(", {} #{}", shift.name(), imm6)
                };
                let (rdn, rnn, rmn) = (reg(*sf, *rd, false), reg(*sf, *rn, false), reg(*sf, *rm, false));
                if *s && *rd == 31 {
                    let a = if *sub { "cmp" } else { "cmn" };
                    format!("{a} {rnn}, {rmn}{sh}")
                } else if *sub && *rn == 31 {
                    format!("neg{sfx} {rdn}, {rmn}{sh}")
                } else {
                    let op = if *sub { "sub" } else { "add" };
                    format!("{op}{sfx} {rdn}, {rnn}, {rmn}{sh}")
                }
            }
            AddSubExt { sf, sub, s, rm, ext, imm3, rn, rd } => {
                let op = if *sub { "sub" } else { "add" };
                let sfx = if *s { "s" } else { "" };
                let mx = *sf && matches!(ext, Extend::Uxtx | Extend::Sxtx);
                let amt = if *imm3 == 0 { String::new() } else { format!(" #{imm3}") };
                let rmn = reg(mx, *rm, false);
                let rnn = reg(*sf, *rn, true);
                if *s && *rd == 31 {
                    let a = if *sub { "cmp" } else { "cmn" };
                    format!("{a} {rnn}, {rmn}, {}{amt}", ext.name())
                } else {
                    format!("{op}{sfx} {}, {rnn}, {rmn}, {}{amt}", reg(*sf, *rd, !*s), ext.name())
                }
            }
            AdcSbc { sf, sub, s, rm, rn, rd } => {
                let sfx = if *s { "s" } else { "" };
                let (rdn, rnn, rmn) = (reg(*sf, *rd, false), reg(*sf, *rn, false), reg(*sf, *rm, false));
                if *sub && *rn == 31 {
                    format!("ngc{sfx} {rdn}, {rmn}")
                } else {
                    let op = if *sub { "sbc" } else { "adc" };
                    format!("{op}{sfx} {rdn}, {rnn}, {rmn}")
                }
            }
            LogImm { sf, opc, n, immr, imms, rn, rd } => {
                let w = if *sf { 64 } else { 32 };
                let imm = decode_bitmask_for_text(*n, *imms, *immr, w);
                let rdn = reg(*sf, *rd, *opc != 3);
                let rnn = reg(*sf, *rn, false);
                if *opc == 3 && *rd == 31 {
                    format!("tst {rnn}, #{}", hex(imm))
                } else {
                    let op = ["and", "orr", "eor", "ands"][*opc as usize];
                    format!("{op} {rdn}, {rnn}, #{}", hex(imm))
                }
            }
            LogShift { sf, opc, inv, shift, rm, imm6, rn, rd } => {
                let sh = if *imm6 == 0 && *shift == Shift::Lsl {
                    String::new()
                } else {
                    format!(", {} #{}", shift.name(), imm6)
                };
                let (rdn, rnn, rmn) = (reg(*sf, *rd, false), reg(*sf, *rn, false), reg(*sf, *rm, false));
                match (opc, inv) {
                    (3, false) if *rd == 31 => format!("tst {rnn}, {rmn}{sh}"),
                    (1, true) if *rn == 31 => format!("mvn {rdn}, {rmn}{sh}"),
                    (1, false) if *rn == 31 && sh.is_empty() => format!("mov {rdn}, {rmn}"),
                    _ => {
                        let op = match (opc, inv) {
                            (0, false) => "and",
                            (0, true) => "bic",
                            (1, false) => "orr",
                            (1, true) => "orn",
                            (2, false) => "eor",
                            (2, true) => "eon",
                            (3, false) => "ands",
                            _ => "bics",
                        };
                        format!("{op} {rdn}, {rnn}, {rmn}{sh}")
                    }
                }
            }
            ShiftV { sf, op2, rm, rn, rd } => {
                let op = ["lsl", "lsr", "asr", "ror"][*op2 as usize];
                format!("{op} {}, {}, {}", reg(*sf, *rd, false), reg(*sf, *rn, false), reg(*sf, *rm, false))
            }
            MulAdd { sf, op31, o0, rm, ra, rn, rd } => {
                let long = matches!(op31, 1 | 5);
                let (rdn, ran) = (reg(*sf, *rd, false), reg(*sf, *ra, false));
                let (rnn, rmn) = (reg(*sf && !long, *rn, false), reg(*sf && !long, *rm, false));
                match op31 {
                    2 => format!("smulh {rdn}, {rnn}, {rmn}"),
                    6 => format!("umulh {rdn}, {rnn}, {rmn}"),
                    _ => {
                        let pre = match op31 {
                            1 => "s",
                            5 => "u",
                            _ => "",
                        };
                        let l = if long { "l" } else { "" };
                        if *ra == 31 {
                            let m = if *o0 { "mneg" } else { "mul" };
                            format!("{pre}{m}{l} {rdn}, {rnn}, {rmn}")
                        } else {
                            let m = if *o0 { "msub" } else { "madd" };
                            format!("{pre}{m}{l} {rdn}, {rnn}, {rmn}, {ran}")
                        }
                    }
                }
            }
            Div { sf, signed, rm, rn, rd } => {
                let op = if *signed { "sdiv" } else { "udiv" };
                format!("{op} {}, {}, {}", reg(*sf, *rd, false), reg(*sf, *rn, false), reg(*sf, *rm, false))
            }
            CondSel { sf, op, o2, rm, cond, rn, rd } => {
                let (rdn, rnn, rmn) = (reg(*sf, *rd, false), reg(*sf, *rn, false), reg(*sf, *rm, false));
                let inv = COND_NAMES[(*cond ^ 1) as usize];
                let c = COND_NAMES[*cond as usize];
                let aliasable = *cond < 14 && rm == rn;
                match (op, o2) {
                    (false, true) if aliasable && *rn == 31 => format!("cset {rdn}, {inv}"),
                    (true, false) if aliasable && *rn == 31 => format!("csetm {rdn}, {inv}"),
                    (false, true) if aliasable => format!("cinc {rdn}, {rnn}, {inv}"),
                    (true, false) if aliasable => format!("cinv {rdn}, {rnn}, {inv}"),
                    (true, true) if aliasable => format!("cneg {rdn}, {rnn}, {inv}"),
                    _ => {
                        let m = match (op, o2) {
                            (false, false) => "csel",
                            (false, true) => "csinc",
                            (true, false) => "csinv",
                            (true, true) => "csneg",
                        };
                        format!("{m} {rdn}, {rnn}, {rmn}, {c}")
                    }
                }
            }
            CondCmp { sf, cmp, imm, rm, cond, rn, nzcv } => {
                let m = if *cmp { "ccmp" } else { "ccmn" };
                let opnd = if *imm { format!("#{}", rm & 31) } else { reg(*sf, *rm, false) };
                format!("{m} {}, {opnd}, #{}, {}", reg(*sf, *rn, false), nzcv, COND_NAMES[*cond as usize])
            }
            Bitfield { sf, opc, immr, imms, rn, rd } => bitfield_text(*sf, *opc, *immr, *imms, *rn, *rd),
            Extr { sf, rm, imms, rn, rd } => {
                let (rdn, rnn, rmn) = (reg(*sf, *rd, false), reg(*sf, *rn, false), reg(*sf, *rm, false));
                if rn == rm {
                    format!("ror {rdn}, {rnn}, #{imms}")
                } else {
                    format!("extr {rdn}, {rnn}, {rmn}, #{imms}")
                }
            }
            Dp1 { sf, opcode, rn, rd } => {
                let m = match (opcode, sf) {
                    (0, _) => "rbit",
                    (1, _) => "rev16",
                    (2, true) => "rev32",
                    (2, false) | (3, _) => "rev",
                    (4, _) => "clz",
                    _ => "cls",
                };
                format!("{m} {}, {}", reg(*sf, *rd, false), reg(*sf, *rn, false))
            }
            MovWide { sf, opc, hw, imm16, rd } => {
                let m = ["movn", "?", "movz", "movk"][*opc as usize];
                let sh = if *hw == 0 { String::new() } else { format!(", lsl #{}", hw * 16) };
                format!("{m} {}, #{}{sh}", reg(*sf, *rd, false), hex(*imm16 as u64))
            }
            LdStImm { kind, addr, rn, rt } => {
                let rtn = reg(kind.xt(), *rt, false);
                let rnn = reg(true, *rn, true);
                match addr {
                    Addr::Unsigned(i) => {
                        let off = (*i as u64) << kind.size_log2();
                        if off == 0 {
                            format!("{} {rtn}, [{rnn}]", kind.stem())
                        } else {
                            format!("{} {rtn}, [{rnn}, #{off}]", kind.stem())
                        }
                    }
                    Addr::Pre(i) => format!("{} {rtn}, [{rnn}, #{i}]!", kind.stem()),
                    Addr::Post(i) => format!("{} {rtn}, [{rnn}], #{i}", kind.stem()),
                    Addr::Unscaled(i) => {
                        let stem = kind.stem().replacen("ldr", "ldur", 1).replacen("str", "stur", 1);
                        format!("{stem} {rtn}, [{rnn}, #{i}]")
                    }
                }
            }
            LdStReg { kind, rm, ext, s, rn, rt } => {
                let rtn = reg(kind.xt(), *rt, false);
                let rnn = reg(true, *rn, true);
                let mx = matches!(ext, Extend::Uxtx | Extend::Sxtx);
                let rmn = reg(mx, *rm, false);
                let amt = if *s { format!(" #{}", kind.size_log2()) } else { String::new() };
                let e = if *ext == Extend::Uxtx {
                    if *s { format!(", lsl{amt}") } else { String::new() }
                } else {
                    format!(", {}{amt}", ext.name())
                };
                format!("{} {rtn}, [{rnn}, {rmn}{e}]", kind.stem())
            }
            LdStPair { kind, addr, rt2, rn, rt } => {
                let m = match kind {
                    Pair::Stpw | Pair::Stpx => "stp",
                    Pair::Ldpw | Pair::Ldpx => "ldp",
                    Pair::Ldpsw => "ldpsw",
                };
                let (a, b2) = (reg(kind.xt(), *rt, false), reg(kind.xt(), *rt2, false));
                let rnn = reg(true, *rn, true);
                let sc = |i: i8| i as i64 * kind.elem() as i64;
                match addr {
                    PairAddr::Offset(0) => format!("{m} {a}, {b2}, [{rnn}]"),
                    PairAddr::Offset(i) => format!("{m} {a}, {b2}, [{rnn}, #{}]", sc(*i)),
                    PairAddr::Pre(i) => format!("{m} {a}, {b2}, [{rnn}, #{}]!", sc(*i)),
                    PairAddr::Post(i) => format!("{m} {a}, {b2}, [{rnn}], #{}", sc(*i)),
                }
            }
            Raw { text, .. } => text.clone(),
        }
    }
}

/// The immediate a LogImm field triple denotes, for printing only.
fn decode_bitmask_for_text(n: bool, imms: u8, immr: u8, width: u32) -> u64 {
    let len = 31 - (((n as u32) << 6) | (!imms as u32 & 63)).leading_zeros();
    let e = 1u32 << len;
    let lev = e - 1;
    let s = imms as u32 & lev;
    let r = immr as u32 & lev;
    let elem = ror_e(ones(s + 1), r, e);
    let mut v = 0u64;
    let mut i = 0;
    while i < width {
        v |= elem << i;
        i += e;
    }
    v
}

fn bitfield_text(sf: bool, opc: u8, immr: u8, imms: u8, rn: u8, rd: u8) -> String {
    let w: u8 = if sf { 64 } else { 32 };
    let (rdn, rnn) = (reg(sf, rd, false), reg(sf, rn, false));
    let r = immr;
    let s = imms;
    match opc {
        // SBFM
        0 => {
            if s == w - 1 {
                format!("asr {rdn}, {rnn}, #{r}")
            } else if r == 0 && s == 7 {
                format!("sxtb {rdn}, {}", reg(false, rn, false))
            } else if r == 0 && s == 15 {
                format!("sxth {rdn}, {}", reg(false, rn, false))
            } else if r == 0 && s == 31 && sf {
                format!("sxtw {rdn}, {}", reg(false, rn, false))
            } else if s < r {
                format!("sbfiz {rdn}, {rnn}, #{}, #{}", (w - r) % w, s + 1)
            } else {
                format!("sbfx {rdn}, {rnn}, #{r}, #{}", s - r + 1)
            }
        }
        // BFM
        1 => {
            if s < r {
                if rn == 31 {
                    format!("bfc {rdn}, #{}, #{}", (w - r) % w, s + 1)
                } else {
                    format!("bfi {rdn}, {rnn}, #{}, #{}", (w - r) % w, s + 1)
                }
            } else {
                format!("bfxil {rdn}, {rnn}, #{r}, #{}", s - r + 1)
            }
        }
        // UBFM
        _ => {
            if s != w - 1 && s + 1 == r {
                format!("lsl {rdn}, {rnn}, #{}", w - 1 - s)
            } else if s == w - 1 {
                format!("lsr {rdn}, {rnn}, #{r}")
            } else if !sf && r == 0 && s == 7 {
                format!("uxtb {}, {}", reg(false, rd, false), reg(false, rn, false))
            } else if !sf && r == 0 && s == 15 {
                format!("uxth {}, {}", reg(false, rd, false), reg(false, rn, false))
            } else if s < r {
                format!("ubfiz {rdn}, {rnn}, #{}, #{}", (w - r) % w, s + 1)
            } else {
                format!("ubfx {rdn}, {rnn}, #{r}, #{}", s - r + 1)
            }
        }
    }
}

/// Render a sequence of instructions as `hex text` lines (debug helper).
pub fn listing(insns: &[Insn]) -> String {
    let mut s = String::new();
    for i in insns {
        let _ = writeln!(s, "{:08x} {}", i.encode(), i.text());
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitmask_examples() {
        assert_eq!(encode_bitmask(0xff, 64), Some((true, 0, 7)));
        assert_eq!(encode_bitmask(0x5555_5555_5555_5555, 64), Some((false, 0, 0b111100)));
        assert_eq!(encode_bitmask(0, 64), None);
        assert_eq!(encode_bitmask(u64::MAX, 64), None);
        assert_eq!(encode_bitmask(0xffff_ffff, 32), None);
        assert_eq!(encode_bitmask(0x8000_0001, 32), Some((false, 1, 1)));
        assert_eq!(encode_bitmask(0x1234, 64), None);
    }

    #[test]
    fn bitmask_round_trip_all_encodings() {
        // Every valid (N, immr, imms) decodes to a value that encodes back to
        // the same triple (logical immediates have unique encodings).
        let mut count = 0;
        for width in [32u32, 64] {
            for n in [false, true] {
                if width == 32 && n {
                    continue;
                }
                for imms in 0u8..64 {
                    let lenbits = ((n as u32) << 6) | (!imms as u32 & 63);
                    if lenbits == 0 {
                        continue;
                    }
                    let len = 31 - lenbits.leading_zeros();
                    if len < 1 {
                        continue;
                    }
                    let lev = (1u8 << len) - 1;
                    if imms & lev == lev {
                        continue;
                    }
                    if (1u32 << len) > width {
                        continue;
                    }
                    for immr in 0u8..(1 << len) {
                        let v = decode_bitmask_for_text(n, imms, immr, width);
                        assert_eq!(encode_bitmask(v, width), Some((n, immr, imms)), "{v:#x} w{width}");
                        count += 1;
                    }
                }
            }
        }
        assert_eq!(count, 5334 + 1302);
    }
}
