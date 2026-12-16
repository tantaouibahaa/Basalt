//! The SIMD&FP classes of the model's second extension
//! (`arm64/model/Arm64/FpExt.lean`, `decodeSimd`), run under QEMU at EL1
//! over the 64-byte sandbox like the `fppair` class:
//!
//! * `simdq`: `LDR`/`STR Qt, [Xn, #imm]` (128-bit, unsigned offset);
//! * `simddup`: `DUP Dd, Vn.D[i]` (`MOV Dd, Vn.D[i]`);
//! * `fppost`, `fppre`: `STP`/`LDP Dt1, Dt2, [Xn], #imm` (post-index) and
//!   `[Xn, #imm]!` (pre-index).
//!
//! The harness loads two vector registers from the frame (`ldr q`) right
//! before the instruction and stores them back right after it (the
//! instruction's registers: `t` twice for `simdq`, `d` and `n` for
//! `simddup`, `t` and `t2` for the pairs), so a vector lists exactly those
//! as `Q<n>` items, as `fppair` vectors do. Memory is flat and every access
//! lies in the sandbox, so no case faults. Each class is one form, so a run
//! of one class counts exactly the executions of that form.

use crate::cases::{Case, Rng};
use crate::encode::Insn;
use crate::frame::*;
use crate::oracle::Report;
use crate::record::{self, int_reserved};
use crate::vectors::{Item, State, VecFile, Vector, post_items};

pub const CLASSES: [&str; 4] = ["simdq", "simddup", "fppost", "fppre"];

/// One instruction of the extension.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Simd {
    /// `LDR`/`STR Qt, [Xn|SP, #imm12 * 16]`.
    LdstQ { load: bool, t: u8, n: u8, imm12: u16 },
    /// `DUP Dd, Vn.D[idx]`.
    DupD { d: u8, n: u8, idx: u8 },
    /// `STP`/`LDP Dt1, Dt2, [Xn|SP], #imm7 * 8` (`post`) or
    /// `[Xn|SP, #imm7 * 8]!`.
    DPairWb { load: bool, t: u8, t2: u8, n: u8, imm7: i8, post: bool },
}

impl Simd {
    pub fn encode(&self) -> u32 {
        match *self {
            Simd::LdstQ { load, t, n, imm12 } => {
                0x3d80_0000 | (load as u32) << 22 | (imm12 as u32) << 10 | (n as u32) << 5 | t as u32
            }
            Simd::DupD { d, n, idx } => 0x5e00_0400 | ((idx as u32) << 4 | 0b1000) << 16 | (n as u32) << 5 | d as u32,
            Simd::DPairWb { load, t, t2, n, imm7, post } => {
                let mode: u32 = if post { 0b001 } else { 0b011 };
                0b01 << 30
                    | 0b101 << 27
                    | 1 << 26
                    | mode << 23
                    | (load as u32) << 22
                    | ((imm7 as u32) & 0x7f) << 15
                    | (t2 as u32) << 10
                    | (n as u32) << 5
                    | t as u32
            }
        }
    }

    /// `llvm-mc` syntax.
    pub fn text(&self) -> String {
        let base = |n: u8| if n == 31 { "sp".to_string() } else { format!("x{n}") };
        match *self {
            Simd::LdstQ { load, t, n, imm12 } => {
                let m = if load { "ldr" } else { "str" };
                format!("{m} q{t}, [{}, #{}]", base(n), imm12 as u32 * 16)
            }
            Simd::DupD { d, n, idx } => format!("mov d{d}, v{n}.d[{idx}]"),
            Simd::DPairWb { load, t, t2, n, imm7, post } => {
                let m = if load { "ldp" } else { "stp" };
                let off = imm7 as i64 * 8;
                if post {
                    format!("{m} d{t}, d{t2}, [{}], #{off}", base(n))
                } else {
                    format!("{m} d{t}, d{t2}, [{}, #{off}]!", base(n))
                }
            }
        }
    }

    pub fn decode(w: u32) -> Option<Simd> {
        let t = (w & 31) as u8;
        let n = (w >> 5 & 31) as u8;
        if w >> 22 == 0x0f6 || w >> 22 == 0x0f7 {
            return Some(Simd::LdstQ { load: w >> 22 & 1 == 1, t, n, imm12: (w >> 10 & 0xfff) as u16 });
        }
        if w >> 21 == 0x2f0 && w >> 10 & 0x3f == 1 && w >> 16 & 0xf == 8 {
            return Some(Simd::DupD { d: t, n, idx: (w >> 20 & 1) as u8 });
        }
        if w >> 23 == 0x0d9 || w >> 23 == 0x0db {
            let imm = ((w >> 15) & 0x7f) as u8;
            return Some(Simd::DPairWb {
                load: w >> 22 & 1 == 1,
                t,
                t2: (w >> 10 & 31) as u8,
                n,
                imm7: ((imm << 1) as i8) >> 1,
                post: w >> 23 == 0x0d9,
            });
        }
        None
    }

    pub fn insn(&self) -> Insn {
        Insn::Raw { enc: self.encode(), text: self.text() }
    }

    /// The two vector registers the harness loads and stores.
    fn qregs(&self) -> (u8, u8) {
        match *self {
            Simd::LdstQ { t, .. } => (t, t),
            Simd::DupD { d, n, .. } => (d, n),
            Simd::DPairWb { t, t2, .. } => (t, t2),
        }
    }
}

fn mark(frame: &mut Frame, i: &Simd) {
    let (a, b) = i.qregs();
    frame.set(F_QREGS, a as u64 | (b as u64) << 8 | 1 << 16);
    frame.set(F_PC0ADJ, 8);
}

fn rand128(rng: &mut Rng) -> u128 {
    (rng.next_u64() as u128) << 64 | rng.next_u64() as u128
}

pub fn gen_case(class: &str, rng: &mut Rng) -> Case {
    let mut frame = Frame::new();
    for n in 0..31 {
        frame.set_x(n, fill(n));
    }
    frame.set_x(18, 0);
    frame.set_nzcv(rng.below(16) as u8);
    for b in frame.mem_mut().iter_mut() {
        *b = rng.next_u64() as u8;
    }
    let i = match class {
        "simdq" => {
            let load = rng.bool();
            let n = rng.reg(false);
            let t = rng.below(32) as u8;
            // The 16 accessed bytes lie in the sandbox, at any byte
            // (unaligned accesses are allowed with SCTLR_EL1.A = 0).
            let start = rng.below((SANDBOX_LEN - 16 + 1) as u64);
            let imm12 = if rng.chance(1, 4) { rng.below(8) as u16 } else { rng.below(4096) as u16 };
            frame.set_x(n as usize, SANDBOX + start - imm12 as u64 * 16);
            Simd::LdstQ { load, t, n, imm12 }
        }
        "simddup" => Simd::DupD { d: rng.below(32) as u8, n: rng.below(32) as u8, idx: rng.below(2) as u8 },
        "fppost" | "fppre" => {
            let post = class == "fppost";
            let load = rng.bool();
            let n = rng.reg(false);
            let t = rng.below(32) as u8;
            // LDP with t == t2 is CONSTRAINED UNPREDICTABLE; STP with
            // t == t2 is defined, and tested now and then.
            let t2 = loop {
                let r = rng.below(32) as u8;
                if r != t || (!load && rng.chance(1, 4)) {
                    break r;
                }
            };
            let start = rng.below((SANDBOX_LEN - 16 + 1) as u64) as i64;
            let imm7 = rng.range(-64, 63) as i8;
            // The accessed bytes [addr, addr + 16): `addr` is the base
            // (post-index) or the base plus the offset (pre-index).
            let base = if post { SANDBOX as i64 + start } else { SANDBOX as i64 + start - imm7 as i64 * 8 };
            frame.set_x(n as usize, base as u64);
            Simd::DPairWb { load, t, t2, n, imm7, post }
        }
        _ => panic!("unknown SIMD class `{class}`"),
    };
    let (a, b) = i.qregs();
    frame.set128(F_Q1, rand128(rng));
    frame.set128(F_Q2, if a == b { frame.get128(F_Q1) } else { rand128(rng) });
    mark(&mut frame, &i);
    Case { insns: vec![i.insn()], frame }
}

fn insn_of(c: &Case) -> Simd {
    Simd::decode(c.insns[0].encode()).expect("a SIMD case")
}

fn state(c: &Case, f: &Frame, post: bool) -> State {
    let (a, b) = insn_of(c).qregs();
    let mut s = record::int_state(f, post, true);
    let (q1, q2) = if post { (P_Q1, P_Q2) } else { (F_Q1, F_Q2) };
    s.q[a as usize] = Some(f.get128(q1));
    s.q[b as usize] = Some(f.get128(q2));
    s
}

pub fn vector(index: usize, c: &Case, out: &Frame) -> Result<Vector, String> {
    if out.get(P_STATUS) != STATUS_DONE {
        return Err(format!("case did not complete (status {})", out.get(P_STATUS)));
    }
    let (a, b) = insn_of(c).qregs();
    let mut pre = record::int_pre_items(&c.frame, true);
    pre.push(Item::Q(a, c.frame.get128(F_Q1)));
    if b != a {
        pre.push(Item::Q(b, c.frame.get128(F_Q2)));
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

pub fn generate(class: &str, seed: u64, count: usize) -> Result<VecFile, String> {
    let salt = crate::cases::class_salt(class);
    let mut rng = Rng::new(seed ^ salt);
    let cases: Vec<Case> = (0..count).map(|_| gen_case(class, &mut rng)).collect();
    let frames = crate::qemu::run(&cases)?;
    let mut vectors = vec![];
    for (k, (c, f)) in cases.iter().zip(&frames).enumerate() {
        vectors.push(vector(k, c, f).map_err(|e| format!("case {k} ({}): {e}", c.insns[0].text()))?);
    }
    Ok(VecFile { source: crate::qemu::source_tag(), class: class.into(), seed: Some(seed), reserved: int_reserved(), vectors })
}

/// Rebuild a case from a vector.
pub fn case_from_vector(f: &VecFile, v: &Vector) -> Result<Case, String> {
    let mut c = record::case_from_vector(f, v)?;
    let i = Simd::decode(v.insns[0].0).ok_or_else(|| format!("vector {}: not a SIMD instruction", v.index))?;
    if v.insns.len() != 1 {
        return Err(format!("vector {}: one instruction expected", v.index));
    }
    let pre = v.pre_state(&f.reserved);
    let q = |n: u8| pre.q[n as usize].ok_or_else(|| format!("vector {}: Q{n} unspecified", v.index));
    let (a, b) = i.qregs();
    c.frame.set128(F_Q1, q(a)?);
    c.frame.set128(F_Q2, q(b)?);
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
        let desc = format!("{} vector {k} ({})", f.class, v.insns[0].1);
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
        for class in CLASSES {
            let mut rng = Rng::new(11);
            for _ in 0..1000 {
                let c = gen_case(class, &mut rng);
                let i = insn_of(&c);
                assert_eq!(Simd::decode(i.encode()), Some(i));
            }
        }
        // The words of `irq_dispatch`'s vectorized copy.
        assert_eq!(Simd::decode(0x3dc017e0), Some(Simd::LdstQ { load: true, t: 0, n: 31, imm12: 5 }));
        assert_eq!(Simd::LdstQ { load: true, t: 0, n: 31, imm12: 5 }.text(), "ldr q0, [sp, #80]");
        assert_eq!(Simd::decode(0x5e180404), Some(Simd::DupD { d: 4, n: 0, idx: 1 }));
        assert_eq!(Simd::DupD { d: 4, n: 0, idx: 1 }.text(), "mov d4, v0.d[1]");
        let p = Simd::DPairWb { load: false, t: 3, t2: 6, n: 11, imm7: 8, post: true };
        assert_eq!(Simd::decode(0x6c841963), Some(p));
        assert_eq!(p.text(), "stp d3, d6, [x11], #64");
        let q = Simd::DPairWb { load: true, t: 0, t2: 1, n: 2, imm7: -2, post: false };
        assert_eq!(q.encode(), 0x6dff0440);
        // The signed-offset pairs are `fppair`'s, not these.
        assert_eq!(Simd::decode(0x6d3f0961), None);
    }
}
