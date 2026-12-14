//! A small reference interpreter for the A64 integer subset, written
//! directly from the Arm ARM pseudocode (shared/functions: AddWithCarry,
//! DecodeBitMasks, ShiftReg, ExtendReg, ConditionHolds; and the per-encoding
//! decode/execute blocks). It decodes from the 32-bit encodings alone and
//! shares no code with the encoder in [`crate::encode`].
//!
//! It runs on the resolved [`State`] of a test vector: reading a register or
//! memory byte the vector leaves unspecified is an error, so a vector whose
//! instruction touches more than it records is caught as well.
//!
//! Not modelled: SP-relative forms (SP is reserved by the harnesses),
//! PC-relative forms, and system instructions (see [`run_vector`] for the
//! classes it checks).

use crate::vectors::{State, VecFile, Vector};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimError {
    /// An encoding outside the modelled subset.
    Unsupported(u32),
    /// An encoding the Arm ARM makes UNDEFINED or unallocated.
    Undefined(u32),
    /// A CONSTRAINED UNPREDICTABLE case.
    Unpredictable(u32, &'static str),
    /// The instruction reads state the vector leaves unspecified.
    Unspecified(String),
}

type R<T> = Result<T, SimError>;

// ---------------------------------------------------------------------------
// Bit helpers
// ---------------------------------------------------------------------------

fn bits(x: u32, hi: u32, lo: u32) -> u32 {
    (x >> lo) & ((1u32 << (hi - lo + 1)) - 1)
}
fn bit(x: u32, i: u32) -> bool {
    (x >> i) & 1 == 1
}
/// Ones(n) as a u64 (n <= 64).
fn ones(n: u32) -> u64 {
    if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}
fn mask(n: u32) -> u64 {
    ones(n)
}
/// SignExtend(x<n-1:0>, 64)
fn sext(x: u64, n: u32) -> u64 {
    if n >= 64 {
        x
    } else {
        let s = 64 - n;
        (((x << s) as i64) >> s) as u64
    }
}
/// SInt(x<n-1:0>)
fn sint(x: u64, n: u32) -> i128 {
    sext(x & mask(n), n) as i64 as i128
}
/// ROR(x, shift) on an n-bit value.
fn ror(x: u64, shift: u32, n: u32) -> u64 {
    let x = x & mask(n);
    let s = shift % n;
    if s == 0 { x } else { ((x >> s) | (x << (n - s))) & mask(n) }
}
/// Replicate(x<e-1:0>, n)
fn replicate(x: u64, e: u32, n: u32) -> u64 {
    let mut r = 0u64;
    let mut i = 0;
    while i < n {
        r |= (x & mask(e)) << i;
        i += e;
    }
    r & mask(n)
}
/// HighestSetBit of a 7-bit value, or -1.
fn highest_set_bit(x: u32) -> i32 {
    31 - x.leading_zeros() as i32
}

// ---------------------------------------------------------------------------
// shared/functions pseudocode
// ---------------------------------------------------------------------------

/// AddWithCarry(x, y, carry_in) on N bits: (result, NZCV).
pub fn add_with_carry(x: u64, y: u64, carry_in: bool, n: u32) -> (u64, u8) {
    let (x, y) = (x & mask(n), y & mask(n));
    let unsigned_sum = x as u128 + y as u128 + carry_in as u128;
    let signed_sum = sint(x, n) + sint(y, n) + carry_in as i128;
    let result = (unsigned_sum as u64) & mask(n);
    let nf = (result >> (n - 1)) & 1 == 1;
    let zf = result == 0;
    let cf = result as u128 != unsigned_sum;
    let vf = sint(result, n) != signed_sum;
    (result, (nf as u8) << 3 | (zf as u8) << 2 | (cf as u8) << 1 | vf as u8)
}

/// DecodeBitMasks(immN, imms, immr, immediate, M): (wmask, tmask), or
/// None where the pseudocode says UNDEFINED.
pub fn decode_bit_masks(imm_n: bool, imms: u32, immr: u32, immediate: bool, m: u32) -> Option<(u64, u64)> {
    let len = highest_set_bit(((imm_n as u32) << 6) | (!imms & 0x3f));
    if len < 1 {
        return None;
    }
    let len = len as u32;
    if m < (1 << len) {
        return None;
    }
    let levels = ones(len) as u32;
    if immediate && (imms & levels) == levels {
        return None;
    }
    let s = imms & levels;
    let r = immr & levels;
    let diff = s.wrapping_sub(r) & 0x3f;
    let esize = 1u32 << len;
    let d = diff & ((1 << len) - 1);
    let welem = ones(s + 1) & mask(esize);
    let telem = ones(d + 1) & mask(esize);
    let wmask = replicate(ror(welem, r, esize), esize, m);
    let tmask = replicate(telem, esize, m);
    Some((wmask, tmask))
}

/// ShiftReg: shift type 0 LSL, 1 LSR, 2 ASR, 3 ROR.
fn shift_value(v: u64, ty: u32, amount: u32, n: u32) -> u64 {
    let v = v & mask(n);
    match ty {
        0 => {
            if amount >= 64 {
                0
            } else {
                (v << amount) & mask(n)
            }
        }
        1 => {
            if amount >= 64 {
                0
            } else {
                v >> amount
            }
        }
        2 => (sext(v, n) as i64 >> amount.min(63)) as u64 & mask(n),
        _ => ror(v, amount, n),
    }
}

/// ExtendReg(val, exttype, shift, N) on an already-read register value.
fn extend_value(val: u64, exttype: u32, shift: u32, n: u32) -> u64 {
    let unsigned = exttype & 4 == 0;
    let len = 8u32 << (exttype & 3);
    let len = len.min(n - shift);
    let part = val & mask(len);
    let ext = if unsigned { part } else { sext(part, len) };
    (ext << shift) & mask(n)
}

/// ConditionHolds(cond, NZCV)
pub fn condition_holds(cond: u32, nzcv: u8) -> bool {
    let (n, z, c, v) = (nzcv & 8 != 0, nzcv & 4 != 0, nzcv & 2 != 0, nzcv & 1 != 0);
    let result = match cond >> 1 {
        0 => z,
        1 => c,
        2 => n,
        3 => v,
        4 => c && !z,
        5 => n == v,
        6 => n == v && !z,
        _ => true,
    };
    if cond & 1 == 1 && cond != 15 { !result } else { result }
}

// ---------------------------------------------------------------------------
// The machine
// ---------------------------------------------------------------------------

struct M<'a> {
    st: &'a mut State,
    insn: u32,
}

impl M<'_> {
    /// X[n] with 31 as the zero register.
    fn x(&self, n: u32, width: u32) -> R<u64> {
        if n == 31 {
            return Ok(0);
        }
        self.st.x[n as usize]
            .map(|v| v & mask(width))
            .ok_or_else(|| SimError::Unspecified(format!("X{n}")))
    }
    /// X[n] or SP (31).
    fn x_or_sp(&self, n: u32, width: u32) -> R<u64> {
        if n == 31 {
            return Err(SimError::Unspecified("SP".into()));
        }
        self.x(n, width)
    }
    /// X[n] = value (zero-extended from `width`); 31 discards.
    fn set_x(&mut self, n: u32, v: u64, width: u32) {
        if n != 31 {
            self.st.x[n as usize] = Some(v & mask(width));
        }
    }
    fn set_x_or_sp(&mut self, n: u32, v: u64, width: u32) -> R<()> {
        if n == 31 {
            return Err(SimError::Unspecified("SP (write)".into()));
        }
        self.set_x(n, v, width);
        Ok(())
    }
    fn nzcv(&self) -> R<u8> {
        self.st.nzcv.ok_or_else(|| SimError::Unspecified("NZCV".into()))
    }
    fn mem_read(&self, addr: u64, size: u32) -> R<u64> {
        let mut v = 0u64;
        for i in 0..size as u64 {
            let a = addr.wrapping_add(i);
            let b = self.st.mem.get(&a).ok_or_else(|| SimError::Unspecified(format!("MEM[{a:016x}]")))?;
            v |= (*b as u64) << (8 * i);
        }
        Ok(v)
    }
    fn mem_write(&mut self, addr: u64, size: u32, v: u64) {
        for i in 0..size as u64 {
            self.st.mem.insert(addr.wrapping_add(i), (v >> (8 * i)) as u8);
        }
    }
    fn undef<T>(&self) -> R<T> {
        Err(SimError::Undefined(self.insn))
    }
    fn unsupported<T>(&self) -> R<T> {
        Err(SimError::Unsupported(self.insn))
    }
}

/// Execute one instruction on `st`.
pub fn step(st: &mut State, insn: u32) -> R<()> {
    let mut m = M { st, insn };
    let r = exec(&mut m);
    if r.is_ok()
        && let Some(pc) = m.st.pc
    {
        m.st.pc = Some(pc.wrapping_add(4));
    }
    r
}

fn exec(m: &mut M) -> R<()> {
    let i = m.insn;
    if i == 0xd503_201f {
        return Ok(()); // NOP
    }
    let op0 = bits(i, 28, 25);
    match op0 {
        0b1000 | 0b1001 => dp_imm(m),
        0b0101 | 0b1101 => dp_reg(m),
        0b0100 | 0b0110 | 0b1100 | 0b1110 => ldst(m),
        _ => m.unsupported(),
    }
}

// ---------------------------------------------------------------------------
// Data processing -- immediate
// ---------------------------------------------------------------------------

fn dp_imm(m: &mut M) -> R<()> {
    let i = m.insn;
    let sf = bit(i, 31);
    let datasize = if sf { 64 } else { 32 };
    let (rd, rn) = (bits(i, 4, 0), bits(i, 9, 5));
    match bits(i, 28, 23) {
        // Add/subtract (immediate)
        0b100010 => {
            let sub_op = bit(i, 30);
            let setflags = bit(i, 29);
            let imm12 = bits(i, 21, 10) as u64;
            let imm = if bit(i, 22) { imm12 << 12 } else { imm12 };
            let operand1 = m.x_or_sp(rn, datasize)?;
            let (operand2, carry_in) = if sub_op { (!imm, true) } else { (imm, false) };
            let (result, nzcv) = add_with_carry(operand1, operand2, carry_in, datasize);
            if setflags {
                m.st.nzcv = Some(nzcv);
                m.set_x(rd, result, datasize);
            } else {
                m.set_x_or_sp(rd, result, datasize)?;
            }
            Ok(())
        }
        // Logical (immediate)
        0b100100 => {
            let imm_n = bit(i, 22);
            if !sf && imm_n {
                return m.undef();
            }
            let Some((imm, _)) = decode_bit_masks(imm_n, bits(i, 15, 10), bits(i, 21, 16), true, datasize) else {
                return m.undef();
            };
            let opc = bits(i, 30, 29);
            let operand1 = m.x(rn, datasize)?;
            let result = match opc {
                0 | 3 => operand1 & imm,
                1 => operand1 | imm,
                _ => operand1 ^ imm,
            };
            if opc == 3 {
                let nf = (result >> (datasize - 1)) & 1;
                m.st.nzcv = Some((nf as u8) << 3 | ((result == 0) as u8) << 2);
                m.set_x(rd, result, datasize);
            } else {
                m.set_x_or_sp(rd, result, datasize)?;
            }
            Ok(())
        }
        // Move wide (immediate)
        0b100101 => {
            let opc = bits(i, 30, 29);
            let hw = bits(i, 22, 21);
            if opc == 1 || (!sf && hw & 2 != 0) {
                return m.undef();
            }
            let pos = hw * 16;
            let imm16 = bits(i, 20, 5) as u64;
            let mut result = if opc == 3 { m.x(rd, datasize)? } else { 0 };
            result = (result & !(0xffff << pos)) | (imm16 << pos);
            if opc == 0 {
                result = !result;
            }
            m.set_x(rd, result, datasize);
            Ok(())
        }
        // Bitfield
        0b100110 => {
            let opc = bits(i, 30, 29);
            let n = bit(i, 22);
            let (immr, imms) = (bits(i, 21, 16), bits(i, 15, 10));
            if opc == 3 || (sf && !n) || (!sf && (n || immr & 0x20 != 0 || imms & 0x20 != 0)) {
                return m.undef();
            }
            let (inzero, extend) = match opc {
                0 => (true, true),   // SBFM
                1 => (false, false), // BFM
                _ => (true, false),  // UBFM
            };
            let Some((wmask, tmask)) = decode_bit_masks(n, imms, immr, false, datasize) else {
                return m.undef();
            };
            let dst = if inzero { 0 } else { m.x(rd, datasize)? };
            let src = m.x(rn, datasize)?;
            let bot = (dst & !wmask) | (ror(src, immr, datasize) & wmask);
            let top = if extend {
                if (src >> imms) & 1 == 1 { mask(datasize) } else { 0 }
            } else {
                dst
            };
            m.set_x(rd, (top & !tmask) | (bot & tmask), datasize);
            Ok(())
        }
        // Extract
        0b100111 => {
            let n = bit(i, 22);
            let op21 = bits(i, 30, 29);
            let o0 = bit(i, 21);
            let imms = bits(i, 15, 10);
            if op21 != 0 || o0 || n != sf || (!sf && imms & 0x20 != 0) {
                return m.undef();
            }
            let rm = bits(i, 20, 16);
            let hi = m.x(rn, datasize)? as u128;
            let lo = m.x(rm, datasize)? as u128;
            let concat = (hi << datasize) | lo;
            m.set_x(rd, (concat >> imms) as u64, datasize);
            Ok(())
        }
        _ => m.unsupported(),
    }
}

// ---------------------------------------------------------------------------
// Data processing -- register
// ---------------------------------------------------------------------------

fn dp_reg(m: &mut M) -> R<()> {
    let i = m.insn;
    let sf = bit(i, 31);
    let datasize = if sf { 64 } else { 32 };
    let (rd, rn, rm) = (bits(i, 4, 0), bits(i, 9, 5), bits(i, 20, 16));
    let op1 = bit(i, 28);
    let op2 = bits(i, 24, 21);
    if !op1 {
        let setflags = bit(i, 29);
        if op2 & 0b1000 == 0 {
            // Logical (shifted register)
            let imm6 = bits(i, 15, 10);
            if !sf && imm6 & 0x20 != 0 {
                return m.undef();
            }
            let opc = bits(i, 30, 29);
            let operand1 = m.x(rn, datasize)?;
            let mut operand2 = shift_value(m.x(rm, datasize)?, bits(i, 23, 22), imm6, datasize);
            if bit(i, 21) {
                operand2 = !operand2 & mask(datasize);
            }
            let result = match opc {
                0 | 3 => operand1 & operand2,
                1 => operand1 | operand2,
                _ => operand1 ^ operand2,
            };
            if opc == 3 {
                let nf = (result >> (datasize - 1)) & 1;
                m.st.nzcv = Some((nf as u8) << 3 | ((result == 0) as u8) << 2);
            }
            m.set_x(rd, result, datasize);
            return Ok(());
        }
        let sub_op = bit(i, 30);
        if op2 & 1 == 0 {
            // Add/subtract (shifted register)
            let shift = bits(i, 23, 22);
            let imm6 = bits(i, 15, 10);
            if shift == 3 || (!sf && imm6 & 0x20 != 0) {
                return m.undef();
            }
            let operand1 = m.x(rn, datasize)?;
            let operand2 = shift_value(m.x(rm, datasize)?, shift, imm6, datasize);
            let (op2v, carry) = if sub_op { (!operand2, true) } else { (operand2, false) };
            let (result, nzcv) = add_with_carry(operand1, op2v, carry, datasize);
            if setflags {
                m.st.nzcv = Some(nzcv);
            }
            m.set_x(rd, result, datasize);
        } else {
            // Add/subtract (extended register)
            let opt = bits(i, 23, 22);
            let imm3 = bits(i, 12, 10);
            if opt != 0 || imm3 > 4 {
                return m.undef();
            }
            let exttype = bits(i, 15, 13);
            let operand1 = m.x_or_sp(rn, datasize)?;
            // X[m] read at the width ExtendReg asks for (64 is safe: it masks).
            let operand2 = extend_value(m.x(rm, 64)?, exttype, imm3, datasize);
            let (op2v, carry) = if sub_op { (!operand2, true) } else { (operand2, false) };
            let (result, nzcv) = add_with_carry(operand1, op2v, carry, datasize);
            if setflags {
                m.st.nzcv = Some(nzcv);
                m.set_x(rd, result, datasize);
            } else {
                m.set_x_or_sp(rd, result, datasize)?;
            }
        }
        return Ok(());
    }
    // op1 == 1
    if bits(i, 24, 24) == 1 {
        return dp3(m);
    }
    match op2 {
        0b0000 => {
            // Add/subtract with carry
            if bits(i, 15, 10) != 0 {
                return m.unsupported(); // RMIF/SETF (v8.4) and unallocated
            }
            let sub_op = bit(i, 30);
            let operand1 = m.x(rn, datasize)?;
            let mut operand2 = m.x(rm, datasize)?;
            if sub_op {
                operand2 = !operand2;
            }
            let c = m.nzcv()? & 2 != 0;
            let (result, nzcv) = add_with_carry(operand1, operand2, c, datasize);
            if bit(i, 29) {
                m.st.nzcv = Some(nzcv);
            }
            m.set_x(rd, result, datasize);
            Ok(())
        }
        0b0010 => {
            // Conditional compare (register / immediate)
            if !bit(i, 29) || bit(i, 10) || bit(i, 4) {
                return m.undef();
            }
            let sub_op = bit(i, 30);
            let cond = bits(i, 15, 12);
            let flags = bits(i, 3, 0) as u8;
            let operand1 = m.x(rn, datasize)?;
            let mut operand2 = if bit(i, 11) { rm as u64 } else { m.x(rm, datasize)? };
            let mut carry_in = false;
            if sub_op {
                operand2 = !operand2;
                carry_in = true;
            }
            let cur = m.nzcv()?;
            let new = if condition_holds(cond, cur) {
                add_with_carry(operand1, operand2, carry_in, datasize).1
            } else {
                flags
            };
            m.st.nzcv = Some(new);
            Ok(())
        }
        0b0100 => {
            // Conditional select
            if bit(i, 29) || bit(i, 11) {
                return m.undef();
            }
            let else_inv = bit(i, 30);
            let else_inc = bit(i, 10);
            let cond = bits(i, 15, 12);
            let operand1 = m.x(rn, datasize)?;
            let operand2 = m.x(rm, datasize)?;
            let result = if condition_holds(cond, m.nzcv()?) {
                operand1
            } else {
                let mut r = operand2;
                if else_inv {
                    r = !r;
                }
                if else_inc {
                    r = r.wrapping_add(1);
                }
                r & mask(datasize)
            };
            m.set_x(rd, result, datasize);
            Ok(())
        }
        0b0110 => {
            if bit(i, 29) {
                return m.undef();
            }
            if bit(i, 30) {
                dp1(m)
            } else {
                dp2(m)
            }
        }
        _ => m.unsupported(),
    }
}

/// Data-processing (1 source).
fn dp1(m: &mut M) -> R<()> {
    let i = m.insn;
    let sf = bit(i, 31);
    let datasize = if sf { 64 } else { 32 };
    let (rd, rn) = (bits(i, 4, 0), bits(i, 9, 5));
    if bits(i, 20, 16) != 0 {
        return m.unsupported(); // PAC etc.
    }
    let opcode = bits(i, 15, 10);
    let operand = m.x(rn, datasize)?;
    // Reverse the bytes within each `container`-bit container.
    let rev = |v: u64, container: u32| -> u64 {
        let mut out = 0u64;
        let mut c = 0;
        while c < datasize {
            let part = (v >> c) & mask(container);
            let bytes = container / 8;
            let mut r = 0u64;
            for b in 0..bytes {
                r |= ((part >> (8 * b)) & 0xff) << (8 * (bytes - 1 - b));
            }
            out |= r << c;
            c += container;
        }
        out
    };
    let clz = |v: u64, n: u32| -> u64 {
        if v == 0 { n as u64 } else { (v.leading_zeros() - (64 - n)) as u64 }
    };
    let result = match opcode {
        0 => {
            let mut r = 0u64;
            for b in 0..datasize {
                if (operand >> b) & 1 == 1 {
                    r |= 1 << (datasize - 1 - b);
                }
            }
            r
        }
        1 => rev(operand, 16),
        2 => rev(operand, 32),
        3 if sf => rev(operand, 64),
        4 => clz(operand, datasize),
        // CLS: CountLeadingZeroBits(x<N-1:1> EOR x<N-2:0>)
        5 => {
            let t = ((operand >> 1) ^ operand) & mask(datasize - 1);
            clz(t, datasize - 1)
        }
        _ => return m.unsupported(),
    };
    m.set_x(rd, result, datasize);
    Ok(())
}

/// Data-processing (2 source).
fn dp2(m: &mut M) -> R<()> {
    let i = m.insn;
    let sf = bit(i, 31);
    let datasize = if sf { 64 } else { 32 };
    let (rd, rn, rm) = (bits(i, 4, 0), bits(i, 9, 5), bits(i, 20, 16));
    let opcode = bits(i, 15, 10);
    match opcode {
        2 | 3 => {
            let operand1 = m.x(rn, datasize)?;
            let operand2 = m.x(rm, datasize)?;
            let result = if operand2 == 0 {
                0
            } else if opcode == 2 {
                operand1 / operand2
            } else {
                // RoundTowardsZero(Real(Int(op1)) / Real(Int(op2)))
                let q = sint(operand1, datasize) / sint(operand2, datasize);
                q as u64 & mask(datasize)
            };
            m.set_x(rd, result, datasize);
            Ok(())
        }
        8..=11 => {
            let operand2 = m.x(rm, datasize)?;
            let amount = (operand2 % datasize as u64) as u32;
            let r = shift_value(m.x(rn, datasize)?, opcode - 8, amount, datasize);
            m.set_x(rd, r, datasize);
            Ok(())
        }
        _ => m.unsupported(),
    }
}

/// Data-processing (3 source).
fn dp3(m: &mut M) -> R<()> {
    let i = m.insn;
    let sf = bit(i, 31);
    let (rd, rn, ra, rm) = (bits(i, 4, 0), bits(i, 9, 5), bits(i, 14, 10), bits(i, 20, 16));
    let op54 = bits(i, 30, 29);
    let op31 = bits(i, 23, 21);
    let o0 = bit(i, 15);
    if op54 != 0 {
        return m.undef();
    }
    match (sf, op31, o0) {
        (_, 0, _) => {
            let ds = if sf { 64 } else { 32 };
            let (a, b, c) = (m.x(rn, ds)? as u128, m.x(rm, ds)? as u128, m.x(ra, ds)? as u128);
            let prod = a.wrapping_mul(b);
            let r = if o0 { c.wrapping_sub(prod) } else { c.wrapping_add(prod) };
            m.set_x(rd, r as u64, ds);
            Ok(())
        }
        (true, 1 | 5, _) => {
            let unsigned = op31 == 5;
            let conv = |v: u64| -> i128 { if unsigned { v as i128 } else { sint(v, 32) } };
            let a = conv(m.x(rn, 32)?);
            let b = conv(m.x(rm, 32)?);
            let c = m.x(ra, 64)? as i128;
            let r = if o0 { c - a * b } else { c + a * b };
            m.set_x(rd, r as u64, 64);
            Ok(())
        }
        (true, 2 | 6, false) => {
            let unsigned = op31 == 6;
            let (a, b) = (m.x(rn, 64)?, m.x(rm, 64)?);
            let hi = if unsigned {
                ((a as u128 * b as u128) >> 64) as u64
            } else {
                ((a as i64 as i128 * b as i64 as i128) >> 64) as u64
            };
            m.set_x(rd, hi, 64);
            Ok(())
        }
        _ => m.unsupported(),
    }
}

// ---------------------------------------------------------------------------
// Loads and stores
// ---------------------------------------------------------------------------

fn ldst(m: &mut M) -> R<()> {
    let i = m.insn;
    if bit(i, 26) {
        return m.unsupported(); // SIMD&FP
    }
    let op = bits(i, 29, 27);
    match op {
        0b111 => ldst_reg(m),
        0b101 => ldst_pair(m),
        _ => m.unsupported(),
    }
}

/// Decode (memop is load, signed, regsize) from size:opc.
fn reg_kind(m: &M, size: u32, opc: u32) -> R<(bool, bool, u32)> {
    if opc & 2 == 0 {
        Ok((opc & 1 == 1, false, if size == 3 { 64 } else { 32 }))
    } else if size == 3 {
        m.unsupported() // PRFM / unallocated
    } else {
        if size == 2 && opc & 1 == 1 {
            return m.undef();
        }
        Ok((true, true, if opc & 1 == 1 { 32 } else { 64 }))
    }
}

fn ldst_reg(m: &mut M) -> R<()> {
    let i = m.insn;
    let size = bits(i, 31, 30);
    let opc = bits(i, 23, 22);
    let (rt, rn) = (bits(i, 4, 0), bits(i, 9, 5));
    let scale = size;
    let datasize = 8u32 << scale;
    let (load, signed, regsize) = reg_kind(m, size, opc)?;
    let (wback, postindex, offset) = if bit(i, 24) {
        // Unsigned offset
        (false, false, (bits(i, 21, 10) as u64) << scale)
    } else if bit(i, 21) {
        // Register offset
        if bits(i, 11, 10) != 0b10 {
            return m.unsupported();
        }
        let option = bits(i, 15, 13);
        if option & 2 == 0 {
            return m.undef();
        }
        let shift = if bit(i, 12) { scale } else { 0 };
        let rm = bits(i, 20, 16);
        (false, false, extend_value(m.x(rm, 64)?, option, shift, 64))
    } else {
        let imm9 = sext(bits(i, 20, 12) as u64, 9);
        match bits(i, 11, 10) {
            0b00 => (false, false, imm9),
            0b01 => (true, true, imm9),
            0b11 => (true, false, imm9),
            _ => return m.unsupported(), // LDTR/STTR
        }
    };
    if wback && rn == rt && rn != 31 {
        return Err(SimError::Unpredictable(i, "writeback with Rt == Rn"));
    }
    let mut address = m.x_or_sp(rn, 64)?;
    if !postindex {
        address = address.wrapping_add(offset);
    }
    let bytes = datasize / 8;
    if load {
        let data = m.mem_read(address, bytes)?;
        let v = if signed { sext(data, datasize) } else { data };
        m.set_x(rt, v, regsize);
    } else {
        let data = m.x(rt, datasize)?;
        m.mem_write(address, bytes, data);
    }
    if wback {
        if postindex {
            address = address.wrapping_add(offset);
        }
        m.set_x_or_sp(rn, address, 64)?;
    }
    Ok(())
}

fn ldst_pair(m: &mut M) -> R<()> {
    let i = m.insn;
    let opc = bits(i, 31, 30);
    let load = bit(i, 22);
    let (rt, rn, rt2) = (bits(i, 4, 0), bits(i, 9, 5), bits(i, 14, 10));
    if (!load && opc & 1 == 1) || opc == 3 {
        return m.undef();
    }
    let (wback, postindex) = match bits(i, 24, 23) {
        0b01 => (true, true),
        0b10 => (false, false),
        0b11 => (true, false),
        _ => return m.unsupported(), // LDNP/STNP
    };
    let signed = opc & 1 == 1;
    let scale = 2 + (opc >> 1);
    let datasize = 8u32 << scale;
    let offset = sext(bits(i, 21, 15) as u64, 7) << scale;
    if load && rt == rt2 {
        return Err(SimError::Unpredictable(i, "load pair with Rt == Rt2"));
    }
    if wback && (rt == rn || rt2 == rn) && rn != 31 {
        return Err(SimError::Unpredictable(i, "pair writeback with Rn in {Rt, Rt2}"));
    }
    let mut address = m.x_or_sp(rn, 64)?;
    if !postindex {
        address = address.wrapping_add(offset);
    }
    let dbytes = datasize / 8;
    if load {
        let d1 = m.mem_read(address, dbytes)?;
        let d2 = m.mem_read(address.wrapping_add(dbytes as u64), dbytes)?;
        if signed {
            m.set_x(rt, sext(d1, datasize), 64);
            m.set_x(rt2, sext(d2, datasize), 64);
        } else {
            m.set_x(rt, d1, datasize);
            m.set_x(rt2, d2, datasize);
        }
    } else {
        let d1 = m.x(rt, datasize)?;
        let d2 = m.x(rt2, datasize)?;
        m.mem_write(address, dbytes, d1);
        m.mem_write(address.wrapping_add(dbytes as u64), dbytes, d2);
    }
    if wback {
        if postindex {
            address = address.wrapping_add(offset);
        }
        m.set_x_or_sp(rn, address, 64)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Vectors
// ---------------------------------------------------------------------------

/// Run a vector's instructions on its pre-state.
pub fn run_vector(file: &VecFile, v: &Vector) -> R<State> {
    let mut st = v.pre_state(&file.reserved);
    for (enc, _) in &v.insns {
        step(&mut st, *enc)?;
    }
    Ok(st)
}

/// Check a vector: Ok(None) if refsim agrees, Ok(Some(diffs)) if not, and
/// Err if refsim cannot run it.
pub fn check_vector(file: &VecFile, v: &Vector) -> R<Option<Vec<String>>> {
    let actual = run_vector(file, v)?;
    let expected = v.post_state(&file.reserved);
    let d = expected.diff(&actual);
    Ok(if d.is_empty() { None } else { Some(d) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn add_with_carry_flags() {
        assert_eq!(add_with_carry(u64::MAX, 1, false, 64), (0, 0b0110));
        assert_eq!(add_with_carry(0x7fff_ffff, 1, false, 32), (0x8000_0000, 0b1001));
        // CMP 0, 0: 0 + ~0 + 1
        assert_eq!(add_with_carry(0, !0, true, 64), (0, 0b0110));
    }

    #[test]
    fn bit_masks() {
        assert_eq!(decode_bit_masks(true, 7, 0, true, 64).unwrap().0, 0xff);
        assert_eq!(decode_bit_masks(false, 0b111100, 0, true, 64).unwrap().0, 0x5555_5555_5555_5555);
        assert!(decode_bit_masks(true, 63, 0, true, 64).is_none());
        // UBFM lsl #4 (immr=60, imms=59)
        let (w, t) = decode_bit_masks(true, 59, 60, false, 64).unwrap();
        assert_eq!(w, !0xf);
        assert_eq!(t, u64::MAX);
    }

    #[test]
    fn conditions() {
        assert!(condition_holds(0, 0b0100));
        assert!(!condition_holds(1, 0b0100));
        assert!(condition_holds(14, 0));
        assert!(condition_holds(15, 0));
        assert!(condition_holds(10, 0b1001)); // GE: N == V
        assert!(!condition_holds(12, 0b1101)); // GT needs !Z
    }
}
