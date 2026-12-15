//! The `fppair` class, run under QEMU at EL1: `STP`/`LDP` of SIMD&FP
//! register pairs, `Dt1, Dt2` and `Qt1, Qt2`, with a signed offset from an
//! X register, over the 64-byte sandbox. These are the four instructions of
//! the model's conservative extension (`arm64/model/Arm64/FpExt.lean`).
//!
//! The harness loads the case's two registers from the frame (`ldr q`)
//! right before the instruction and stores them back (`str q`) right after
//! it, so a vector lists exactly those two registers as `Q<n>` items
//! (`VECTORS.md` minor version 1). Memory is flat and every access lies in
//! the sandbox, so no case faults.

use crate::cases::{Case, Rng};
use crate::encode::Insn;
use crate::frame::*;
use crate::oracle::Report;
use crate::record::{self, int_reserved};
use crate::vectors::{Item, State, VecFile, Vector, post_items};

pub const CLASS: &str = "fppair";

/// One `STP`/`LDP` (SIMD&FP, signed offset).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FpPair {
    pub load: bool,
    pub q: bool,
    pub t: u8,
    pub t2: u8,
    pub n: u8,
    /// The unscaled 7-bit immediate, -64..=63.
    pub imm7: i8,
}

impl FpPair {
    pub fn size(&self) -> i64 {
        if self.q { 16 } else { 8 }
    }

    pub fn encode(&self) -> u32 {
        let opc: u32 = if self.q { 0b10 } else { 0b01 };
        opc << 30
            | 0b101 << 27
            | 1 << 26
            | 0b010 << 23
            | (self.load as u32) << 22
            | ((self.imm7 as u32) & 0x7f) << 15
            | (self.t2 as u32) << 10
            | (self.n as u32) << 5
            | self.t as u32
    }

    /// `llvm-mc` syntax.
    pub fn text(&self) -> String {
        let r = if self.q { 'q' } else { 'd' };
        let m = if self.load { "ldp" } else { "stp" };
        let off = self.imm7 as i64 * self.size();
        let base = if self.n == 31 { "sp".to_string() } else { format!("x{}", self.n) };
        let addr = if off == 0 { format!("[{base}]") } else { format!("[{base}, #{off}]") };
        format!("{m} {r}{}, {r}{}, {addr}", self.t, self.t2)
    }

    pub fn decode(w: u32) -> Option<FpPair> {
        let q = match w >> 23 {
            0x0da => false,
            0x15a => true,
            _ => return None,
        };
        let imm = ((w >> 15) & 0x7f) as u8;
        Some(FpPair {
            load: w >> 22 & 1 == 1,
            q,
            t: (w & 31) as u8,
            t2: (w >> 10 & 31) as u8,
            n: (w >> 5 & 31) as u8,
            imm7: ((imm << 1) as i8) >> 1,
        })
    }

    pub fn insn(&self) -> Insn {
        Insn::Raw { enc: self.encode(), text: self.text() }
    }
}

/// Set the harness fields of a frame for an instruction: the registers the
/// stub loads and stores, and the two `ldr q` before the instruction.
fn mark(frame: &mut Frame, i: &FpPair) {
    frame.set(F_QREGS, i.t as u64 | (i.t2 as u64) << 8 | 1 << 16);
    frame.set(F_PC0ADJ, 8);
}

fn rand128(rng: &mut Rng) -> u128 {
    (rng.next_u64() as u128) << 64 | rng.next_u64() as u128
}

pub fn gen_case(rng: &mut Rng) -> Case {
    let mut frame = Frame::new();
    for n in 0..31 {
        frame.set_x(n, fill(n));
    }
    frame.set_x(18, 0);
    frame.set_nzcv(rng.below(16) as u8);
    for b in frame.mem_mut().iter_mut() {
        *b = rng.next_u64() as u8;
    }
    let load = rng.bool();
    let q = rng.bool();
    let n = rng.reg(false);
    let t = rng.below(32) as u8;
    // LDP with t == t2 is CONSTRAINED UNPREDICTABLE; STP with t == t2 is
    // defined, and tested now and then.
    let t2 = loop {
        let r = rng.below(32) as u8;
        if r != t || (!load && rng.chance(1, 4)) {
            break r;
        }
    };
    let i0 = FpPair { load, q, t, t2, n, imm7: 0 };
    let size = i0.size();
    // The accessed bytes [base + off, base + off + 2 * size) lie in the
    // sandbox; the start is any byte (unaligned accesses are allowed with
    // SCTLR_EL1.A = 0), the offset any multiple of the size.
    let start = rng.below((SANDBOX_LEN as i64 - 2 * size + 1) as u64) as i64;
    let imm7 = rng.range(-64, 63) as i8;
    let i = FpPair { imm7, ..i0 };
    let base = (SANDBOX as i64 + start - imm7 as i64 * size) as u64;
    frame.set_x(n as usize, base);
    frame.set128(F_Q1, rand128(rng));
    frame.set128(F_Q2, if t2 == t { frame.get128(F_Q1) } else { rand128(rng) });
    mark(&mut frame, &i);
    Case { insns: vec![i.insn()], frame }
}

fn pair_of(c: &Case) -> FpPair {
    FpPair::decode(c.insns[0].encode()).expect("an fppair case")
}

/// The resolved state of a frame: the integer state with the sandbox, and
/// the two registers.
fn state(c: &Case, f: &Frame, post: bool) -> State {
    let i = pair_of(c);
    let mut s = record::int_state(f, post, true);
    let (q1, q2) = if post { (P_Q1, P_Q2) } else { (F_Q1, F_Q2) };
    s.q[i.t as usize] = Some(f.get128(q1));
    s.q[i.t2 as usize] = Some(f.get128(q2));
    s
}

pub fn vector(index: usize, c: &Case, out: &Frame) -> Result<Vector, String> {
    if out.get(P_STATUS) != STATUS_DONE {
        return Err(format!("case did not complete (status {})", out.get(P_STATUS)));
    }
    let i = pair_of(c);
    let mut pre = record::int_pre_items(&c.frame, true);
    pre.push(Item::Q(i.t, c.frame.get128(F_Q1)));
    if i.t2 != i.t {
        pre.push(Item::Q(i.t2, c.frame.get128(F_Q2)));
    }
    let mut v = Vector {
        index,
        insns: c.insns.iter().map(|i| (i.encode(), i.text())).collect(),
        pre,
        post: post_items(&state(c, &c.frame, false), &state(c, out, true)),
        unchecked: vec![],
    };
    v.canonicalize();
    Ok(v)
}

pub fn generate(seed: u64, count: usize) -> Result<VecFile, String> {
    let salt = CLASS.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    let mut rng = Rng::new(seed ^ salt);
    let cases: Vec<Case> = (0..count).map(|_| gen_case(&mut rng)).collect();
    let frames = crate::qemu::run(&cases)?;
    let mut vectors = vec![];
    for (k, (c, f)) in cases.iter().zip(&frames).enumerate() {
        vectors.push(vector(k, c, f).map_err(|e| format!("case {k} ({}): {e}", c.insns[0].text()))?);
    }
    Ok(VecFile { source: crate::qemu::source_tag(), class: CLASS.into(), seed: Some(seed), reserved: int_reserved(), vectors })
}

/// Rebuild a case from a vector.
pub fn case_from_vector(f: &VecFile, v: &Vector) -> Result<Case, String> {
    let mut c = record::case_from_vector(f, v)?;
    let i = FpPair::decode(v.insns[0].0).ok_or_else(|| format!("vector {}: not an fppair instruction", v.index))?;
    if v.insns.len() != 1 {
        return Err(format!("vector {}: one instruction expected", v.index));
    }
    let pre = v.pre_state(&f.reserved);
    let q = |n: u8| pre.q[n as usize].ok_or_else(|| format!("vector {}: Q{n} unspecified", v.index));
    c.frame.set128(F_Q1, q(i.t)?);
    c.frame.set128(F_Q2, q(i.t2)?);
    mark(&mut c.frame, &i);
    Ok(c)
}

/// Replay a vector file under QEMU and compare.
pub fn replay(f: &VecFile) -> Result<Report, String> {
    let cases: Vec<Case> = f.vectors.iter().map(|v| case_from_vector(f, v)).collect::<Result<_, _>>()?;
    let frames = crate::qemu::run(&cases)?;
    let mut r = Report::default();
    for (k, ((v, c), out)) in f.vectors.iter().zip(&cases).zip(&frames).enumerate() {
        r.checked += 1;
        let desc = format!("{CLASS} vector {k} ({})", v.insns[0].1);
        if out.get(P_STATUS) != STATUS_DONE {
            r.failures.push(format!("{desc}: did not complete"));
            continue;
        }
        let expected = v.post_state(&f.reserved);
        let pre = state(c, &c.frame, false);
        let mut actual = state(c, out, true);
        actual.mem.retain(|a, b| expected.mem.contains_key(a) || pre.mem.get(a) != Some(b));
        let d = expected.diff(&actual);
        if !d.is_empty() {
            r.failures.push(format!("{desc}: {}", d.join("; ")));
        }
    }
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_decode_round_trip() {
        let mut rng = Rng::new(7);
        for _ in 0..1000 {
            let c = gen_case(&mut rng);
            let i = pair_of(&c);
            assert_eq!(FpPair::decode(i.encode()), Some(i));
            assert!(!i.load || i.t != i.t2);
            let base = c.frame.x(i.n as usize) as i64;
            let a = base + i.imm7 as i64 * i.size();
            assert!(a >= SANDBOX as i64 && a + 2 * i.size() <= SANDBOX as i64 + SANDBOX_LEN as i64);
        }
        // `stp q0, q1, [sp, #-32]` and `ldp d8, d9, [x0, #504]`.
        let a = FpPair { load: false, q: true, t: 0, t2: 1, n: 31, imm7: -2 };
        assert_eq!(a.encode(), 0xad3f07e0);
        assert_eq!(a.text(), "stp q0, q1, [sp, #-32]");
        let b = FpPair { load: true, q: false, t: 8, t2: 9, n: 0, imm7: 63 };
        assert_eq!(b.encode(), 0x6d5fa408);
        assert_eq!(b.text(), "ldp d8, d9, [x0, #504]");
    }
}
