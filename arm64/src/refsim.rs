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

/// The local exclusive monitor: the (address, size) of the reservation,
/// or `None` in the Open Access state. Every vector starts Open.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Monitor(pub Option<(u64, u64)>);

/// How an instruction left the PC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// Fall through to the next instruction.
    Next,
    /// A branch or exception return set the PC.
    Jump,
    /// An exception was taken; the PC is the vector.
    Exception,
}

struct M<'a> {
    st: &'a mut State,
    insn: u32,
    mon: &'a mut Monitor,
    flow: Flow,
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
pub fn step(st: &mut State, mon: &mut Monitor, insn: u32) -> R<Flow> {
    let mut m = M { st, insn, mon, flow: Flow::Next };
    exec(&mut m)?;
    if m.flow == Flow::Next
        && let Some(pc) = m.st.pc
    {
        m.st.pc = Some(pc.wrapping_add(4));
    }
    Ok(m.flow)
}

fn exec(m: &mut M) -> R<()> {
    let i = m.insn;
    if i == 0xd503_201f {
        return Ok(()); // NOP
    }
    if let Some(r) = sys_exec(m) {
        return r;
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
// System instructions, exceptions and exclusives
// (MRS/MSR, AArch64.TakeException, AArch64.ExceptionReturn, the exclusive
// monitor). The machine has EL0 and EL1 only, as QEMU's virt board.
// ---------------------------------------------------------------------------

/// Exception classes (ESR_ELx.EC).
const EC_UNKNOWN: u64 = 0x00;
const EC_SVC64: u64 = 0x15;
const EC_DABORT_LOWER: u64 = 0x24;
const EC_DABORT_SAME: u64 = 0x25;
const EC_BRK: u64 = 0x3c;
/// Fault status code of an alignment fault.
const FSC_ALIGNMENT: u64 = 0x21;

impl M<'_> {
    fn el(&self) -> R<u8> {
        self.st.el.ok_or_else(|| SimError::Unspecified("EL".into()))
    }
    fn sysreg(&self, name: &str) -> R<u64> {
        self.st.sys.get(name).copied().ok_or_else(|| SimError::Unspecified(name.into()))
    }
    fn pc(&self) -> R<u64> {
        self.st.pc.ok_or_else(|| SimError::Unspecified("PC".into()))
    }
    fn daif(&self) -> R<u8> {
        self.st.daif.ok_or_else(|| SimError::Unspecified("DAIF".into()))
    }
    /// SCTLR_EL1.UMA: EL0 may access DAIF.
    fn uma(&self) -> R<bool> {
        Ok(self.sysreg("SCTLR_EL1")? >> 9 & 1 == 1)
    }

    /// AArch64.TakeException to EL1 (synchronous): SPSR from PSTATE, ELR,
    /// ESR (IL = 1), FAR for aborts; PSTATE.{EL, SP, D, A, I, F} set and
    /// NZCV left unchanged; PC := VBAR_EL1 + offset.
    fn take_exception(&mut self, ec: u64, iss: u64, preferred_return: u64, far: Option<u64>) -> R<()> {
        let el = self.el()?;
        let spsel = if el == 0 { 0 } else { self.st.spsel.ok_or_else(|| SimError::Unspecified("SPSEL".into()))? };
        let vbar = self.sysreg("VBAR_EL1")?;
        let offset = if el == 0 {
            0x400
        } else if spsel == 1 {
            0x200
        } else {
            0
        };
        let spsr = (self.nzcv()? as u64) << 28 | (self.daif()? as u64) << 6 | (el as u64) << 2 | spsel as u64;
        self.st.sys.insert("SPSR_EL1".into(), spsr);
        self.st.sys.insert("ELR_EL1".into(), preferred_return);
        self.st.sys.insert("ESR_EL1".into(), ec << 26 | 1 << 25 | iss);
        if let Some(far) = far {
            self.st.sys.insert("FAR_EL1".into(), far);
        }
        self.st.el = Some(1);
        self.st.spsel = Some(1);
        self.st.daif = Some(0xf);
        self.st.pc = Some((vbar & !0x7ff) + offset);
        self.flow = Flow::Exception;
        Ok(())
    }

    fn undefined_exception(&mut self) -> R<()> {
        let pc = self.pc()?;
        self.take_exception(EC_UNKNOWN, 0, pc, None)
    }

    fn alignment_fault(&mut self, addr: u64, write: bool) -> R<()> {
        let ec = if self.el()? == 0 { EC_DABORT_LOWER } else { EC_DABORT_SAME };
        let pc = self.pc()?;
        self.take_exception(ec, (write as u64) << 6 | FSC_ALIGNMENT, pc, Some(addr))
    }
}

/// System register by its MRS/MSR encoding (o0:op1:CRn:CRm:op2 = bits
/// 19:5, op0 = 2 + o0), with whether EL0 may access it.
fn sysreg_name(key: u32) -> Option<(&'static str, bool)> {
    let k = |op0: u32, op1: u32, crn: u32, crm: u32, op2: u32| (op0 & 1) << 14 | op1 << 11 | crn << 7 | crm << 3 | op2;
    let table = [
        (k(3, 3, 4, 2, 0), "NZCV", true),
        (k(3, 3, 4, 2, 1), "DAIF", true),
        (k(3, 0, 13, 0, 4), "TPIDR_EL1", false),
        (k(3, 0, 4, 0, 1), "ELR_EL1", false),
        (k(3, 0, 4, 0, 0), "SPSR_EL1", false),
        (k(3, 0, 4, 2, 2), "CurrentEL", false),
        (k(3, 0, 4, 2, 0), "SPSel", false),
        (k(3, 0, 12, 0, 0), "VBAR_EL1", false),
    ];
    table.iter().find(|e| e.0 == key).map(|e| (e.1, e.2))
}

/// System instructions; None if `m.insn` is not one.
fn sys_exec(m: &mut M) -> Option<R<()>> {
    let i = m.insn;
    let imm16 = bits(i, 20, 5) as u64;
    let r = if i & 0xffe0_001f == 0xd400_0001 {
        // SVC: preferred return is the next instruction.
        (|| {
            let pc = m.pc()?;
            m.take_exception(EC_SVC64, imm16, pc.wrapping_add(4), None)
        })()
    } else if i & 0xffe0_001f == 0xd400_0002 || i & 0xffe0_001f == 0xd400_0003 {
        // HVC/SMC: UNDEFINED without EL2/EL3.
        m.undefined_exception()
    } else if i & 0xffe0_001f == 0xd420_0000 {
        (|| {
            let pc = m.pc()?;
            m.take_exception(EC_BRK, imm16, pc, None)
        })()
    } else if i >> 16 == 0 {
        m.undefined_exception() // UDF
    } else if i == 0xd69f_03e0 {
        eret(m)
    } else if i & 0xffff_f0ff == 0xd503_305f {
        *m.mon = Monitor(None); // CLREX
        Ok(())
    } else if i & 0xffd0_0000 == 0xd510_0000 {
        mrs_msr(m)
    } else if i & 0xfff8_f01f == 0xd500_401f {
        msr_imm(m)
    } else if bits(i, 29, 24) == 0b001000 {
        exclusive(m)
    } else {
        return None;
    };
    Some(r)
}

/// AArch64.ExceptionReturn from EL1 to EL0t, EL1t or EL1h.
fn eret(m: &mut M) -> R<()> {
    if m.el()? == 0 {
        return m.undefined_exception();
    }
    let spsr = m.sysreg("SPSR_EL1")?;
    let elr = m.sysreg("ELR_EL1")?;
    let mode = spsr & 0x1f;
    if !matches!(mode, 0b00000 | 0b00100 | 0b00101) || spsr >> 20 & 3 != 0 {
        return m.unsupported(); // illegal return, IL or SS set
    }
    m.st.nzcv = Some((spsr >> 28) as u8 & 15);
    m.st.daif = Some((spsr >> 6) as u8 & 15);
    m.st.el = Some((mode >> 2) as u8);
    m.st.spsel = Some((mode & 1) as u8);
    m.st.pc = Some(elr);
    *m.mon = Monitor(None);
    m.flow = Flow::Jump;
    Ok(())
}

fn mrs_msr(m: &mut M) -> R<()> {
    let i = m.insn;
    let read = bit(i, 21);
    let rt = bits(i, 4, 0);
    let Some((name, el0_ok)) = sysreg_name(bits(i, 19, 5)) else {
        return m.unsupported();
    };
    let el = m.el()?;
    if el == 0 && !el0_ok {
        return m.undefined_exception();
    }
    if el == 0 && name == "DAIF" && !m.uma()? {
        return m.unsupported(); // trapped to EL1 (EC 0x18): not modelled
    }
    if read {
        let v = match name {
            "NZCV" => (m.nzcv()? as u64) << 28,
            "DAIF" => (m.daif()? as u64) << 6,
            "CurrentEL" => (el as u64) << 2,
            "SPSel" => m.st.spsel.ok_or_else(|| SimError::Unspecified("SPSEL".into()))? as u64,
            _ => m.sysreg(name)?,
        };
        m.set_x(rt, v, 64);
    } else {
        let v = m.x(rt, 64)?;
        match name {
            "NZCV" => m.st.nzcv = Some((v >> 28) as u8 & 15),
            "DAIF" => m.st.daif = Some((v >> 6) as u8 & 15),
            "CurrentEL" => return m.undef(),
            "SPSel" => return m.unsupported(), // would move SP
            _ => {
                m.st.sys.insert(name.into(), v);
            }
        }
    }
    Ok(())
}

/// MSR DAIFSet/DAIFClr, #imm.
fn msr_imm(m: &mut M) -> R<()> {
    let i = m.insn;
    let (op1, crm, op2) = (bits(i, 18, 16), bits(i, 11, 8) as u8, bits(i, 7, 5));
    if op1 != 3 || !matches!(op2, 6 | 7) {
        return m.unsupported();
    }
    if m.el()? == 0 && !m.uma()? {
        return m.unsupported();
    }
    let d = m.daif()?;
    m.st.daif = Some(if op2 == 6 { d | crm } else { d & !crm });
    Ok(())
}

/// LDXR/LDAXR/STXR/STLXR and LDAR/STLR (single register).
fn exclusive(m: &mut M) -> R<()> {
    let i = m.insn;
    let size = bits(i, 31, 30);
    let (o2, load, o1, o0) = (bit(i, 23), bit(i, 22), bit(i, 21), bit(i, 15));
    let (rs, rn, rt) = (bits(i, 20, 16), bits(i, 9, 5), bits(i, 4, 0));
    if o1 || (o2 && !o0) {
        return m.unsupported(); // pairs, CAS, LDLAR/STLLR
    }
    let bytes = 1u64 << size;
    let regsize = if size == 3 { 64 } else { 32 };
    let address = m.x_or_sp(rn, 64)?;
    // Exclusives and load-acquire/store-release check alignment whatever
    // SCTLR_EL1.A says (Armv8.0).
    if address % bytes != 0 {
        return m.alignment_fault(address, !load);
    }
    if o2 {
        // LDAR/STLR: ordinary single-copy access with ordering.
        if load {
            let v = m.mem_read(address, bytes as u32)?;
            m.set_x(rt, v, regsize);
        } else {
            let v = m.x(rt, regsize)?;
            m.mem_write(address, bytes as u32, v);
        }
        return Ok(());
    }
    if load {
        let v = m.mem_read(address, bytes as u32)?;
        m.set_x(rt, v, regsize);
        *m.mon = Monitor(Some((address, bytes)));
    } else {
        if rs == rt || (rs == rn && rn != 31) {
            return Err(SimError::Unpredictable(i, "store-exclusive status register overlaps"));
        }
        // The store succeeds only while the monitor holds this reservation
        // (a successful store may also fail spuriously architecturally;
        // that outcome is not modelled).
        let ok = m.mon.0 == Some((address, bytes));
        if ok {
            let v = m.x(rt, regsize)?;
            m.mem_write(address, bytes as u32, v);
        }
        m.set_x(rs, (!ok) as u64, 32);
        *m.mon = Monitor(None);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Vectors
// ---------------------------------------------------------------------------

/// Run a vector's instructions on its pre-state, stopping after an
/// instruction that takes an exception or returns from one.
pub fn run_vector(file: &VecFile, v: &Vector) -> R<State> {
    let mut st = v.pre_state(&file.reserved);
    if st.sys.contains_key("TTBR0_EL1") {
        // Translated memory (the `mmu` class) is not modelled.
        return Err(SimError::Unsupported(v.insns[0].0));
    }
    let mut mon = Monitor::default();
    for (enc, _) in &v.insns {
        if step(&mut st, &mut mon, *enc)? != Flow::Next {
            break;
        }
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
