//! Deterministic generation of integer test cases, biased toward edge
//! cases (0, 1, all ones, INT_MIN/INT_MAX, shift amounts at and beyond the
//! width, division by zero, INT_MIN / -1, ...).

use crate::encode::*;
use crate::frame::*;

/// xoshiro256** seeded through splitmix64. Fixed here (not a crate) so the
/// vectors stay reproducible from their seed forever.
pub struct Rng([u64; 4]);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        let mut z = seed;
        let mut next = || {
            z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut x = z;
            x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            x ^ (x >> 31)
        };
        Rng([next(), next(), next(), next()])
    }
    pub fn next_u64(&mut self) -> u64 {
        let s = &mut self.0;
        let r = s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        r
    }
    /// Uniform in 0..n (n > 0).
    pub fn below(&mut self, n: u64) -> u64 {
        ((self.next_u64() as u128 * n as u128) >> 64) as u64
    }
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }
    pub fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }
    pub fn bool(&mut self) -> bool {
        self.next_u64() >> 63 == 1
    }
    pub fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len() as u64) as usize]
    }

    /// A 64-bit value biased toward edge cases.
    pub fn val64(&mut self) -> u64 {
        const EDGE: [u64; 30] = [
            0,
            1,
            2,
            3,
            0x7f,
            0x80,
            0xff,
            0x100,
            0x7fff,
            0x8000,
            0xffff,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_ffff,
            0x1_0000_0000,
            0x7fff_ffff_ffff_ffff,
            0x8000_0000_0000_0000,
            0x8000_0000_0000_0001,
            u64::MAX,
            u64::MAX - 1,
            0xffff_ffff_8000_0000,
            0xffff_ffff_0000_0000,
            31,
            32,
            33,
            63,
            64,
            65,
            128,
            0x5555_5555_5555_5555,
        ];
        match self.below(10) {
            0..=4 => self.pick(&EDGE),
            5 | 6 => self.next_u64(),
            7 => self.below(257),
            8 => (self.below(257) as i64).wrapping_neg() as u64,
            _ => {
                // A run of ones at a random position.
                let len = self.range(1, 63) as u32;
                let pos = self.below(64) as u32;
                ones(len).rotate_left(pos)
            }
        }
    }

    /// A value for a 32-bit operand: the low half is biased toward 32-bit
    /// edge cases; the high half is often garbage, which W forms ignore.
    pub fn val32(&mut self) -> u64 {
        const EDGE: [u32; 16] = [
            0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, 0xffff_ffff,
            0xffff_fffe, 31, 32,
        ];
        let lo = match self.below(10) {
            0..=4 => self.pick(&EDGE) as u64,
            5..=7 => self.next_u64() & 0xffff_ffff,
            8 => self.below(65),
            _ => (self.below(65) as u32).wrapping_neg() as u64,
        };
        let hi = match self.below(4) {
            0 => 0,
            1 => 0xffff_ffff,
            _ => self.next_u64() >> 32,
        };
        hi << 32 | lo
    }

    pub fn val(&mut self, sf: bool) -> u64 {
        if sf { self.val64() } else { self.val32() }
    }

    /// A shift amount register value: mostly in 0..=width+1, sometimes
    /// larger (taken modulo the width by the variable shifts).
    pub fn shift_amount(&mut self, sf: bool) -> u64 {
        let w = if sf { 64 } else { 32 };
        match self.below(4) {
            0 | 1 => self.below(w + 2),
            2 => self.pick(&[w - 1, w, w + 1, 2 * w, 2 * w - 1, 255, 256]),
            _ => self.val(sf),
        }
    }

    /// A general register number for an operand: never X18 (reserved by
    /// the native platform). `zr` allows 31 (XZR/WZR).
    pub fn reg(&mut self, zr: bool) -> u8 {
        if zr && self.chance(1, 12) {
            return 31;
        }
        loop {
            let r = self.below(31) as u8;
            if r != 18 {
                return r;
            }
        }
    }
}

/// Registers the harnesses reserve: never operands, not recorded.
pub const RESERVED_REGS: [usize; 1] = [18];

/// A generated test case: the instructions and the pre-state.
#[derive(Clone)]
pub struct Case {
    pub insns: Vec<Insn>,
    pub frame: Frame,
}

impl Case {
    fn new() -> Case {
        let mut frame = Frame::new();
        for n in 0..31 {
            frame.set_x(n, fill(n));
        }
        frame.set_x(18, 0);
        frame.set_nzcv(0);
        for (i, b) in frame.mem_mut().iter_mut().enumerate() {
            *b = (0xc0 + i) as u8;
        }
        Case { insns: vec![], frame }
    }
    fn set(&mut self, r: u8, v: u64) {
        if r < 31 {
            self.frame.set_x(r as usize, v);
        }
    }
}

/// The integer instruction classes.
pub const INT_CLASSES: [&str; 9] = ["alu", "logic", "shift", "muldiv", "cond", "bitfield", "movw", "ldst", "seq"];

/// Generate `count` cases of `class` from `seed`.
pub fn generate(class: &str, seed: u64, count: usize) -> Result<Vec<Case>, String> {
    let salt = class.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    let mut rng = Rng::new(seed ^ salt);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(gen_case(class, &mut rng)?);
    }
    Ok(out)
}

/// The next case of an integer class from `rng`.
pub fn gen_case(class: &str, rng: &mut Rng) -> Result<Case, String> {
    let mut c = Case::new();
    c.frame.set_nzcv(rng.below(16) as u8);
    match class {
        "alu" => gen_alu(rng, &mut c),
        "logic" => gen_logic(rng, &mut c),
        "shift" => gen_shift(rng, &mut c),
        "muldiv" => gen_muldiv(rng, &mut c),
        "cond" => gen_cond(rng, &mut c),
        "bitfield" => gen_bitfield(rng, &mut c),
        "movw" => gen_movw(rng, &mut c),
        "ldst" => gen_ldst(rng, &mut c),
        "seq" => gen_seq(rng, &mut c),
        _ => return Err(format!("unknown integer class `{class}`")),
    }
    Ok(c)
}

/// The per-class salt of the generators' seeds (FNV-1a of the class name).
pub fn class_salt(class: &str) -> u64 {
    class.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3))
}

fn gen_alu(rng: &mut Rng, c: &mut Case) {
    let sf = rng.bool();
    let sub = rng.bool();
    let s = rng.bool();
    match rng.below(4) {
        0 => {
            // Immediate: Rn/Rd 31 would be SP (the harness's anchor), so only
            // the flag-setting form may use 31 as Rd (XZR: CMP/CMN).
            let rn = rng.reg(false);
            let rd = if s { rng.reg(true) } else { rng.reg(false) };
            let imm12 = if rng.bool() { rng.pick(&[0, 1, 0xfff, 0x800, 0x7ff]) } else { rng.below(4096) as u16 };
            c.set(rn, rng.val(sf));
            c.insns.push(Insn::AddSubImm { sf, sub, s, sh: rng.bool(), imm12, rn, rd });
        }
        1 => {
            let shift = rng.pick(&[Shift::Lsl, Shift::Lsr, Shift::Asr]);
            let w = if sf { 64 } else { 32 };
            let imm6 = if rng.bool() { rng.pick(&[0, 1, w as u8 - 1]) } else { rng.below(w) as u8 };
            let (rm, rn, rd) = (rng.reg(true), rng.reg(true), rng.reg(true));
            c.set(rn, rng.val(sf));
            c.set(rm, rng.val(sf));
            c.insns.push(Insn::AddSubShift { sf, sub, s, shift, rm, imm6, rn, rd });
        }
        2 => {
            let ext = rng.pick(&Extend::ALL);
            let imm3 = rng.below(5) as u8;
            let rn = rng.reg(false);
            let rd = if s { rng.reg(true) } else { rng.reg(false) };
            let rm = rng.reg(true);
            c.set(rn, rng.val(sf));
            c.set(rm, rng.val(sf && matches!(ext, Extend::Uxtx | Extend::Sxtx)));
            c.insns.push(Insn::AddSubExt { sf, sub, s, rm, ext, imm3, rn, rd });
        }
        _ => {
            let (rm, rn, rd) = (rng.reg(true), rng.reg(true), rng.reg(true));
            c.set(rn, rng.val(sf));
            c.set(rm, rng.val(sf));
            c.insns.push(Insn::AdcSbc { sf, sub, s, rm, rn, rd });
        }
    }
}

/// A random valid logical immediate for the width.
pub fn rand_bitmask(rng: &mut Rng, sf: bool) -> (bool, u8, u8) {
    loop {
        let n = sf && rng.bool();
        let imms = rng.below(64) as u8;
        let immr = rng.below(64) as u8;
        let lenbits = ((n as u32) << 6) | (!imms as u32 & 63);
        if lenbits < 2 {
            continue;
        }
        let len = 31 - lenbits.leading_zeros();
        let lev = (1u8 << len) - 1;
        if imms & lev == lev {
            continue;
        }
        return (n, immr & lev, imms);
    }
}

fn gen_logic(rng: &mut Rng, c: &mut Case) {
    let sf = rng.bool();
    let opc = rng.below(4) as u8;
    if rng.chance(2, 5) {
        let (n, immr, imms) = rand_bitmask(rng, sf);
        let rn = rng.reg(true);
        // AND/ORR/EOR immediate take SP as Rd; ANDS takes XZR.
        let rd = if opc == 3 { rng.reg(true) } else { rng.reg(false) };
        c.set(rn, rng.val(sf));
        c.insns.push(Insn::LogImm { sf, opc, n, immr, imms, rn, rd });
    } else {
        let shift = rng.pick(&Shift::ALL);
        let w = if sf { 64 } else { 32 };
        let imm6 = if rng.bool() { rng.pick(&[0, 1, w as u8 - 1]) } else { rng.below(w) as u8 };
        let (rm, rn, rd) = (rng.reg(true), rng.reg(true), rng.reg(true));
        c.set(rn, rng.val(sf));
        c.set(rm, rng.val(sf));
        c.insns.push(Insn::LogShift { sf, opc, inv: rng.bool(), shift, rm, imm6, rn, rd });
    }
}

fn gen_shift(rng: &mut Rng, c: &mut Case) {
    let sf = rng.bool();
    let w: u8 = if sf { 64 } else { 32 };
    let (rm, rn, rd) = (rng.reg(true), rng.reg(true), rng.reg(true));
    c.set(rn, rng.val(sf));
    match rng.below(3) {
        0 | 1 => {
            c.set(rm, rng.shift_amount(sf));
            c.insns.push(Insn::ShiftV { sf, op2: rng.below(4) as u8, rm, rn, rd });
        }
        _ => {
            // LSL/LSR/ASR/ROR by immediate (UBFM/SBFM/EXTR aliases).
            let sh = rng.below(w as u64) as u8;
            let insn = match rng.below(4) {
                0 => Insn::Bitfield { sf, opc: 2, immr: (w - sh) % w, imms: w - 1 - sh, rn, rd },
                1 => Insn::Bitfield { sf, opc: 2, immr: sh, imms: w - 1, rn, rd },
                2 => Insn::Bitfield { sf, opc: 0, immr: sh, imms: w - 1, rn, rd },
                _ => Insn::Extr { sf, rm: rn, imms: sh, rn, rd },
            };
            c.insns.push(insn);
        }
    }
}

fn gen_muldiv(rng: &mut Rng, c: &mut Case) {
    let (rm, rn, rd, ra) = (rng.reg(true), rng.reg(true), rng.reg(true), rng.reg(true));
    if rng.chance(1, 3) {
        let sf = rng.bool();
        let signed = rng.bool();
        let (a, b) = match rng.below(10) {
            0 | 1 => (rng.val(sf), 0),
            2 => {
                let min = if sf { 1u64 << 63 } else { (rng.next_u64() & !0xffff_ffff) | 0x8000_0000 };
                (min, u64::MAX)
            }
            _ => (rng.val(sf), rng.val(sf)),
        };
        c.set(rn, a);
        c.set(rm, b);
        c.insns.push(Insn::Div { sf, signed, rm, rn, rd });
    } else {
        let (sf, op31) = match rng.below(6) {
            0 => (false, 0),
            1 | 2 => (true, 0),
            3 => (true, rng.pick(&[1, 5])),
            _ => (true, rng.pick(&[2, 6])),
        };
        let long = matches!(op31, 1 | 5);
        let o0 = !matches!(op31, 2 | 6) && rng.bool();
        let ra = if matches!(op31, 2 | 6) { 31 } else { ra };
        c.set(rn, rng.val(sf && !long));
        c.set(rm, rng.val(sf && !long));
        c.set(ra, rng.val(sf));
        c.insns.push(Insn::MulAdd { sf, op31, o0, rm, ra, rn, rd });
    }
}

fn gen_cond(rng: &mut Rng, c: &mut Case) {
    let sf = rng.bool();
    let cond = rng.below(16) as u8;
    let (rm, rn, rd) = (rng.reg(true), rng.reg(true), rng.reg(true));
    c.set(rn, rng.val(sf));
    if rng.chance(3, 5) {
        // Bias toward the alias forms (Rm == Rn, CSET/CINC/...).
        let rm = if rng.chance(1, 3) { rn } else { rm };
        c.set(rm, rng.val(sf));
        c.insns.push(Insn::CondSel { sf, op: rng.bool(), o2: rng.bool(), rm, cond, rn, rd });
    } else {
        let imm = rng.bool();
        let rm = if imm { rng.below(32) as u8 } else { rm };
        if !imm {
            c.set(rm, rng.val(sf));
        }
        let nzcv = rng.below(16) as u8;
        c.insns.push(Insn::CondCmp { sf, cmp: rng.bool(), imm, rm, cond, rn, nzcv });
    }
}

fn gen_bitfield(rng: &mut Rng, c: &mut Case) {
    let sf = rng.bool();
    let w = if sf { 64 } else { 32 };
    let (rm, rn, rd) = (rng.reg(true), rng.reg(true), rng.reg(true));
    c.set(rn, rng.val(sf));
    c.set(rd, rng.val(sf));
    match rng.below(10) {
        0..=5 => {
            let opc = rng.pick(&[0u8, 1, 2]);
            let w8 = w as u8;
            // Half the time, field values that select an alias's boundary
            // (SXTB/SXTH/SXTW/UXTB/UXTH, LSL/LSR/ASR, BFI/BFXIL at the edges).
            let (immr, imms) = if rng.bool() {
                let r = rng.below(w) as u8;
                rng.pick(&[(0, 7), (0, 15), (0, 31), (r, w8 - 1), ((r + 1) % w8, r), (0, r), (r, 0), (w8 - 1, 0)])
            } else {
                (rng.below(w) as u8, rng.below(w) as u8)
            };
            let imms = if sf { imms } else { imms & 31 };
            c.insns.push(Insn::Bitfield { sf, opc, immr, imms, rn, rd });
        }
        6 => {
            c.set(rm, rng.val(sf));
            c.insns.push(Insn::Extr { sf, rm, imms: rng.below(w) as u8, rn, rd });
        }
        _ => {
            let opcode = if sf { rng.below(6) as u8 } else { rng.pick(&[0u8, 1, 2, 4, 5]) };
            c.insns.push(Insn::Dp1 { sf, opcode, rn, rd });
        }
    }
}

fn gen_movw(rng: &mut Rng, c: &mut Case) {
    let sf = rng.bool();
    let rd = rng.reg(true);
    c.set(rd, rng.val(sf));
    let opc = rng.pick(&[0u8, 2, 3]);
    let hw = rng.below(if sf { 4 } else { 2 }) as u8;
    let imm16 = if rng.bool() { rng.pick(&[0, 1, 0xffff, 0x8000, 0x7fff]) } else { rng.next_u64() as u16 };
    c.insns.push(Insn::MovWide { sf, opc, hw, imm16, rd });
}

fn gen_ldst(rng: &mut Rng, c: &mut Case) {
    for b in c.frame.mem_mut().iter_mut() {
        *b = match rng.below(4) {
            0 => [0, 0x7f, 0x80, 0xff][rng.below(4) as usize],
            _ => rng.next_u64() as u8,
        };
    }
    // An address inside the sandbox for an access of `size` bytes, aligned
    // to `align` half of the time.
    let addr_for = |rng: &mut Rng, size: u64, align: u64| -> u64 {
        let max = SANDBOX_LEN as u64 - size;
        let a = rng.below(max + 1);
        let a = if rng.bool() { a & !(align - 1) } else { a };
        SANDBOX + a
    };
    let rn = rng.reg(false);
    match rng.below(20) {
        0..=9 => {
            let kind = rng.pick(&LdSt::ALL);
            let size = 1u64 << kind.size_log2();
            let a = addr_for(rng, size, size);
            let simm9 = |rng: &mut Rng| -> i16 {
                if rng.bool() { rng.range(-16, 16) as i16 } else { rng.range(-256, 255) as i16 }
            };
            let (addr, base) = match rng.below(4) {
                0 => {
                    let imm12 = if rng.chance(3, 4) { rng.below(16) as u16 } else { rng.below(4096) as u16 };
                    (Addr::Unsigned(imm12), a.wrapping_sub((imm12 as u64) << kind.size_log2()))
                }
                1 => {
                    let i = simm9(rng);
                    (Addr::Pre(i), a.wrapping_sub(i as i64 as u64))
                }
                2 => (Addr::Post(simm9(rng)), a),
                _ => {
                    let i = simm9(rng);
                    (Addr::Unscaled(i), a.wrapping_sub(i as i64 as u64))
                }
            };
            let wb = matches!(addr, Addr::Pre(_) | Addr::Post(_));
            // Writeback with Rt == Rn is CONSTRAINED UNPREDICTABLE.
            let rt = loop {
                let rt = rng.reg(true);
                if !(wb && rt == rn) {
                    break rt;
                }
            };
            c.set(rt, rng.val64());
            c.set(rn, base);
            c.insns.push(Insn::LdStImm { kind, addr, rn, rt });
        }
        10..=12 => {
            let kind = rng.pick(&LdSt::ALL);
            let size = 1u64 << kind.size_log2();
            let a = addr_for(rng, size, size);
            let ext = rng.pick(&[Extend::Uxtw, Extend::Uxtx, Extend::Sxtw, Extend::Sxtx]);
            let s = rng.bool();
            let rm = loop {
                let rm = rng.reg(true);
                if rm != rn {
                    break rm;
                }
            };
            let idx = if rm == 31 {
                0
            } else if matches!(ext, Extend::Uxtw | Extend::Sxtw) {
                rng.val32()
            } else {
                rng.val64()
            };
            let ext_v = match ext {
                Extend::Uxtw => idx & 0xffff_ffff,
                Extend::Sxtw => idx as u32 as i32 as i64 as u64,
                _ => idx,
            };
            let off = if s { ext_v << kind.size_log2() } else { ext_v };
            let rt = rng.reg(true);
            c.set(rt, rng.val64());
            c.set(rm, idx);
            c.set(rn, a.wrapping_sub(off));
            c.insns.push(Insn::LdStReg { kind, rm, ext, s, rn, rt });
        }
        _ => {
            let kind = rng.pick(&Pair::ALL);
            let elem = kind.elem() as u64;
            let a = addr_for(rng, 2 * elem, elem);
            let imm7 = if rng.bool() { rng.range(-4, 4) as i8 } else { rng.range(-64, 63) as i8 };
            let off = (imm7 as i64 * elem as i64) as u64;
            let (addr, base) = match rng.below(3) {
                0 => (PairAddr::Offset(imm7), a.wrapping_sub(off)),
                1 => (PairAddr::Pre(imm7), a.wrapping_sub(off)),
                _ => (PairAddr::Post(imm7), a),
            };
            let wb = !matches!(addr, PairAddr::Offset(_));
            let (rt, rt2) = loop {
                let (rt, rt2) = (rng.reg(true), rng.reg(true));
                // Loads with Rt == Rt2, and writeback with Rn in {Rt, Rt2},
                // are CONSTRAINED UNPREDICTABLE.
                if (kind.is_store() || rt != rt2) && !(wb && (rt == rn || rt2 == rn)) {
                    break (rt, rt2);
                }
            };
            c.set(rt, rng.val64());
            c.set(rt2, rng.val64());
            c.set(rn, base);
            c.insns.push(Insn::LdStPair { kind, addr, rt2, rn, rt });
        }
    }
}

fn gen_seq(rng: &mut Rng, c: &mut Case) {
    // A short straight-line sequence: flag producers and consumers mixed.
    let n = rng.range(2, 4);
    for _ in 0..n {
        let mut sub = Case::new();
        match rng.below(6) {
            0 => gen_alu(rng, &mut sub),
            1 => gen_logic(rng, &mut sub),
            2 => gen_cond(rng, &mut sub),
            3 => gen_bitfield(rng, &mut sub),
            4 => gen_muldiv(rng, &mut sub),
            _ => gen_shift(rng, &mut sub),
        }
        // Inherit the operand values the sub-generator chose, unless an
        // earlier instruction already gave the register a value.
        for r in 0..31 {
            let v = sub.frame.x(r);
            if v != fill(r) && c.frame.x(r) == fill(r) {
                c.frame.set_x(r, v);
            }
        }
        c.insns.extend(sub.insns);
    }
}
