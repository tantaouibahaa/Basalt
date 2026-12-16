//! Probe classes (QEMU only): one instruction run from the probe region
//! (`qemu::PROBE_PC`), for instructions whose effect depends on their own
//! address — branches and PC-relative literal loads.
//!
//! The harness writes the instruction at PROBE_PC, `eret`s to it at EL1
//! (EL1t or EL1h, with the case's NZCV and DAIF) and the rest of the region
//! holds `brk #0`. The instruction's successor is therefore always an
//! exception at the *next* PC:
//!
//! - a `brk #0` there (ESR_EL1 = 0xf2000000): the instruction completed;
//!   its post-state is the dumped registers with NZCV, DAIF, EL and SPSel
//!   from SPSR_EL1 and the PC from ELR_EL1 (the BRK's own effects on ESR,
//!   ELR, SPSR and PSTATE are not part of the vector);
//! - an instruction abort or PC alignment fault at the target: the model
//!   takes it too, because a translated vector's run fetches the next
//!   instruction after a non-sequential PC change (`runInsns` in
//!   `Arm64/Vector.lean`), so the vector records the exception.
//!
//! Vectors are translated: PRE lists the configuration registers and the
//! descriptors of the walks of PROBE_PC and of the target, and for literal
//! loads the bytes read (the region's `brk #0` words, or the probe word).
//!
//! - `branch`: B, BL, B.cond, CBZ/CBNZ, TBZ/TBNZ, BR, BLR, RET; immediate
//!   targets anywhere in their range (in the region, or unmapped beyond
//!   it), register targets in the region (aligned or not), unmapped,
//!   execute-never or outside the 39-bit range.
//! - `literal`: LDR (literal) W and X, LDRSW (literal), PRFM (literal).

use crate::cases::{Case, Rng, RESERVED_REGS};
use crate::encode::Insn;
use crate::frame::*;
use crate::oracle::Report;
use crate::qemu::{self, BRK0, PROBE_PC, SLED_LEN, SLED_PA, SLED_VA, TEST_VA, VBAR};
use crate::record::int_reserved;
use crate::sys::{SPSR_MASK, is_abort};
use crate::vectors::{Item, State, VecFile, Vector, post_items};

pub const CLASSES: [&str; 2] = ["branch", "literal"];

/// ESR_EL1 of `brk #0` (EC 0x3c, IL).
const ESR_BRK0: u64 = 0xf200_0000;

/// The configuration registers every probe vector lists.
const CONFIG: [&str; 5] = ["VBAR_EL1", "SCTLR_EL1", "TCR_EL1", "MAIR_EL1", "TTBR0_EL1"];

fn config_value(r: &str) -> u64 {
    match r {
        "VBAR_EL1" => VBAR,
        "SCTLR_EL1" => qemu::SCTLR,
        "TCR_EL1" => qemu::TCR,
        "MAIR_EL1" => qemu::MAIR,
        _ => qemu::L1,
    }
}

/// A probe case: the harness case, the PC after the instruction if it
/// completes without an exception of its own, and the bytes a literal
/// load reads (VA, length).
pub struct ProbeCase {
    pub case: Case,
    pub next: u64,
    pub literal: Option<(u64, u64)>,
}

fn raw(enc: u32, text: String) -> Insn {
    Insn::Raw { enc, text }
}

fn xr(sf: bool, r: u8) -> String {
    match (sf, r) {
        (true, 31) => "xzr".into(),
        (false, 31) => "wzr".into(),
        (true, r) => format!("x{r}"),
        (false, r) => format!("w{r}"),
    }
}

/// Whether running at `t` is safe: not executable code of the image (its
/// RAM blocks), not the EL1-executable MMU test page, not the probe itself.
fn safe_target(t: u64) -> bool {
    !(0x4000_0000..0x4040_0000).contains(&t) && !(TEST_VA..TEST_VA + 0x1000).contains(&t) && t != PROBE_PC
}

/// A register branch target.
fn reg_target(rng: &mut Rng) -> u64 {
    loop {
        let t = match rng.below(10) {
            0..=3 => {
                let off = rng.below(SLED_LEN / 4) * 4;
                SLED_VA + off
            }
            4 => SLED_VA + rng.below(SLED_LEN),
            5 => rng.pick(&[0x8_0000_0000, TEST_VA + 0x1000, TEST_VA + 0x2000, TEST_VA + 0x4000, qemu::TEST_BLOCK_VA, 0x4400_0000, 0x0900_0000])
                + rng.below(0x1000),
            6 => rng.pick(&[0x2_0000_0000u64, 0x1_4000_0000, SLED_VA + SLED_LEN, 0x80_0000_0000]) + rng.below(1 << 20) * 4,
            7 => rng.pick(&[0, u64::MAX, 1 << 63, (1 << 63) - 1, 1 << 39, (1 << 39) - 4, 4]),
            _ => rng.val64(),
        };
        if safe_target(t) {
            return t;
        }
    }
}

/// A signed word offset of `bits` bits, never 0 (a branch to itself would
/// not terminate).
fn offset(rng: &mut Rng, bits: u32) -> i64 {
    let max = 1i64 << (bits - 1);
    loop {
        let o = match rng.below(4) {
            0 => rng.range(-16, 16),
            1 => rng.pick(&[-max, max - 1, 1, -1, 2]),
            _ => rng.range(-max, max - 1),
        };
        if o != 0 {
            return o;
        }
    }
}

fn new_case(rng: &mut Rng) -> Case {
    let mut c = crate::sys::new_case(rng, 2);
    let spsel = rng.bool() as u64;
    let spsr = (c.frame.nzcv() as u64) << 28 | c.frame.get(F_DAIF) | 4 | spsel;
    c.frame.set(F_SPSR, spsr & SPSR_MASK);
    c
}

fn cond_holds(nzcv: u8, cond: u32) -> bool {
    let (n, z, c, v) = (nzcv & 8 != 0, nzcv & 4 != 0, nzcv & 2 != 0, nzcv & 1 != 0);
    let r = match cond >> 1 {
        0 => z,
        1 => c,
        2 => n,
        3 => v,
        4 => c && !z,
        5 => n == v,
        6 => n == v && !z,
        _ => true,
    };
    if cond & 1 == 1 && cond != 15 { !r } else { r }
}

const CONDS: [&str; 16] = ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"];

fn gen_branch(rng: &mut Rng) -> ProbeCase {
    let mut c = new_case(rng);
    let nzcv = c.frame.nzcv();
    for _ in 0..2 {
        let r = rng.reg(false);
        crate::sys::set(&mut c, r, rng.val64());
    }
    let fall = PROBE_PC + 4;
    let rel = |o: i64| PROBE_PC.wrapping_add((o * 4) as u64);
    let (insn, next) = match rng.below(9) {
        0 | 1 => {
            let link = rng.bool();
            let o = offset(rng, 26);
            let enc = (link as u32) << 31 | 0x1400_0000 | (o as u32 & 0x3ff_ffff);
            (raw(enc, format!("{} #{}", if link { "bl" } else { "b" }, o * 4)), rel(o))
        }
        2 | 3 => {
            let cond = rng.below(16) as u32;
            let o = offset(rng, 19);
            let enc = 0x5400_0000 | (o as u32 & 0x7ffff) << 5 | cond;
            (raw(enc, format!("b.{} #{}", CONDS[cond as usize], o * 4)), if cond_holds(nzcv, cond) { rel(o) } else { fall })
        }
        4 | 5 => {
            let sf = rng.bool();
            let nz = rng.bool();
            let rt = rng.reg(true);
            let v = match rng.below(4) {
                0 => 0,
                1 => rng.val64() << 32,
                _ => rng.val64(),
            };
            crate::sys::set(&mut c, rt, v);
            let v = if rt == 31 { 0 } else { v };
            let o = offset(rng, 19);
            let enc = (sf as u32) << 31 | 0x3400_0000 | (nz as u32) << 24 | (o as u32 & 0x7ffff) << 5 | rt as u32;
            let zero = if sf { v == 0 } else { v as u32 == 0 };
            let name = if nz { "cbnz" } else { "cbz" };
            (raw(enc, format!("{name} {}, #{}", xr(sf, rt), o * 4)), if zero != nz { rel(o) } else { fall })
        }
        6 => {
            let nz = rng.bool();
            let rt = rng.reg(true);
            let b = rng.below(64) as u32;
            let v = rng.val64();
            crate::sys::set(&mut c, rt, v);
            let v = if rt == 31 { 0 } else { v };
            let o = offset(rng, 14);
            let enc = (b >> 5) << 31 | 0x3600_0000 | (nz as u32) << 24 | (b & 31) << 19 | (o as u32 & 0x3fff) << 5 | rt as u32;
            let set = (v >> b) & 1 == 1;
            let name = if nz { "tbnz" } else { "tbz" };
            (raw(enc, format!("{name} {}, #{b}, #{}", xr(b >= 32, rt), o * 4)), if set == nz { rel(o) } else { fall })
        }
        _ => {
            let (opc, name) = rng.pick(&[(0u32, "br"), (1, "blr"), (2, "ret")]);
            let rn = if name == "ret" && rng.chance(2, 3) { 30 } else { rng.reg(false) };
            let t = reg_target(rng);
            crate::sys::set(&mut c, rn, t);
            let enc = 0xd61f_0000 | opc << 21 | (rn as u32) << 5;
            let text = if name == "ret" && rn == 30 { "ret".into() } else { format!("{name} x{rn}") };
            (raw(enc, text), t)
        }
    };
    c.frame.set(F_PROBE, insn.encode() as u64);
    c.insns.push(insn);
    ProbeCase { case: c, next, literal: None }
}

fn gen_literal(rng: &mut Rng) -> ProbeCase {
    let mut c = new_case(rng);
    for _ in 0..2 {
        let r = rng.reg(false);
        crate::sys::set(&mut c, r, rng.val64());
    }
    let (opc, len) = rng.pick(&[(0u32, 4u64), (1, 8), (2, 4), (3, 0)]);
    let rt = rng.reg(true);
    crate::sys::set(&mut c, rt, rng.val64());
    // Offsets of 0 and -1 read the probe word itself.
    let o = match rng.below(4) {
        0 => rng.range(-2, 2),
        _ => offset(rng, 19),
    };
    let enc = opc << 30 | 0x1800_0000 | (o as u32 & 0x7ffff) << 5 | rt as u32;
    let text = match opc {
        0 => format!("ldr {}, #{}", xr(false, rt), o * 4),
        1 => format!("ldr {}, #{}", xr(true, rt), o * 4),
        2 => format!("ldrsw {}, #{}", xr(true, rt), o * 4),
        _ => format!("prfm #{rt}, #{}", o * 4),
    };
    let insn = raw(enc, text);
    c.frame.set(F_PROBE, insn.encode() as u64);
    c.insns.push(insn);
    let addr = PROBE_PC.wrapping_add((o * 4) as u64);
    ProbeCase { case: c, next: PROBE_PC + 4, literal: (len > 0).then_some((addr, len)) }
}

pub fn gen_case(class: &str, rng: &mut Rng) -> ProbeCase {
    match class {
        "branch" => gen_branch(rng),
        "literal" => gen_literal(rng),
        _ => panic!("unknown class {class}"),
    }
}

/// The probe region's byte at `va` (the probe word at PROBE_PC, else
/// `brk #0`).
fn region_byte(probe: u32, va: u64) -> u8 {
    let word = va & !3;
    let w = if word == PROBE_PC { probe } else { BRK0 };
    w.to_le_bytes()[(va & 3) as usize]
}

fn pre_items(pc: &ProbeCase) -> Vec<Item> {
    let f = &pc.case.frame;
    let spsr = f.get(F_SPSR);
    let mut pre = vec![];
    for n in 0..31 {
        if !RESERVED_REGS.contains(&n) && f.x(n) != fill(n) {
            pre.push(Item::X(n as u8, f.x(n)));
        }
    }
    pre.push(Item::Nzcv((spsr >> 28) as u8 & 15));
    pre.push(Item::Daif((spsr >> 6) as u8 & 15));
    pre.push(Item::El(1));
    pre.push(Item::SpSel((spsr & 1) as u8));
    pre.push(Item::Pc(PROBE_PC));
    pre.push(Item::Sys("TPIDR_EL1".into(), f.get(F_TPIDR)));
    for r in CONFIG {
        pre.push(Item::Sys(r.into(), config_value(r)));
    }
    let mut descs: Vec<(u64, u64)> = vec![];
    for va in [PROBE_PC, pc.next] {
        for d in qemu::walk(va).unwrap_or_default() {
            if !descs.contains(&d) {
                descs.push(d);
            }
        }
    }
    for (pa, d) in descs {
        pre.push(Item::Mem(pa, d.to_le_bytes().to_vec()));
    }
    if let Some((va, len)) = pc.literal {
        let probe = f.get(F_PROBE) as u32;
        let bytes = (0..len).map(|k| region_byte(probe, va + k)).collect();
        pre.push(Item::Mem(SLED_PA + (va - SLED_VA), bytes));
    }
    pre
}

fn post_state(pc: &ProbeCase, out: &Frame) -> Result<(State, Vec<(String, String)>), String> {
    let mut s = State::default();
    for n in 0..31 {
        if !RESERVED_REGS.contains(&n) {
            s.x[n] = Some(out.post_x(n));
        }
    }
    s.sys.insert("TPIDR_EL1".into(), out.get(P_TPIDR));
    for (k, r) in CONFIG.iter().enumerate() {
        s.sys.insert(r.to_string(), out.get(P_CONFIG + 8 * k));
    }
    if out.get(P_STATUS) != STATUS_EXC {
        return Err(format!("probe ended with status {}", out.get(P_STATUS)));
    }
    let (esr, elr, spsr) = (out.get(P_ESR), out.get(P_ELR), out.get(P_SPSR));
    let mut unchecked = vec![];
    if esr == ESR_BRK0 && elr != PROBE_PC {
        // Completed; stopped by the region's `brk #0` at the next PC.
        if elr != pc.next {
            return Err(format!("probe completed at {elr:#x}, expected {:#x}", pc.next));
        }
        s.nzcv = Some((spsr >> 28) as u8 & 15);
        s.daif = Some((spsr >> 6) as u8 & 15);
        s.el = Some((spsr >> 2) as u8 & 3);
        s.spsel = Some((spsr & 1) as u8);
        s.pc = Some(elr);
    } else {
        // The fetch at the target (or the probe itself) faulted.
        s.daif = Some((out.get(P_DAIF) >> 6) as u8 & 15);
        s.el = Some(out.get(P_EL) as u8);
        s.spsel = Some(out.get(P_SPSEL) as u8);
        s.pc = Some(out.get(P_PC));
        s.sys.insert("ESR_EL1".into(), esr);
        s.sys.insert("ELR_EL1".into(), elr);
        s.sys.insert("SPSR_EL1".into(), spsr);
        if is_abort(esr) || esr >> 26 == 0x22 {
            s.sys.insert("FAR_EL1".into(), out.get(P_FAR));
        }
        // QEMU clears NZCV on exception entry (VECTORS.md §8).
        unchecked.push(("NZCV".into(), "qemu-deviation".into()));
    }
    Ok((s, unchecked))
}

pub fn probe_vector(index: usize, pc: &ProbeCase, out: &Frame) -> Result<Vector, String> {
    let pre = pre_items(pc);
    let mut pre_state = Vector { index, insns: vec![], pre: pre.clone(), post: vec![], unchecked: vec![] }.pre_state(&int_reserved());
    // Memory is read-only here: no MEM in POST.
    pre_state.mem.clear();
    let (post_state, unchecked) = post_state(pc, out)?;
    let mut v = Vector {
        index,
        insns: pc.case.insns.iter().map(|i| (i.encode(), i.text())).collect(),
        pre,
        post: post_items(&pre_state, &post_state),
        unchecked,
    };
    v.canonicalize();
    Ok(v)
}

/// Run probe cases under QEMU, at most 4096 per QEMU process.
pub fn run(cases: &[ProbeCase]) -> Result<Vec<Frame>, String> {
    let mut out = vec![];
    for chunk in cases.chunks(4096) {
        let plain: Vec<Case> = chunk.iter().map(|c| c.case.clone()).collect();
        out.extend(qemu::run(&plain)?);
    }
    Ok(out)
}

pub fn generate(class: &str, seed: u64, count: usize) -> Result<VecFile, String> {
    let salt = class.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    let mut rng = Rng::new(seed ^ salt);
    let cases: Vec<ProbeCase> = (0..count).map(|_| gen_case(class, &mut rng)).collect();
    let frames = run(&cases)?;
    let mut vectors = vec![];
    for (i, (c, f)) in cases.iter().zip(&frames).enumerate() {
        vectors.push(probe_vector(i, c, f).map_err(|e| format!("case {i} ({}): {e}", c.case.insns[0].text()))?);
    }
    Ok(VecFile { source: qemu::source_tag(), class: class.into(), seed: Some(seed), reserved: int_reserved(), vectors })
}

/// Rebuild a probe case from a vector.
fn case_from_vector(f: &VecFile, v: &Vector) -> Result<ProbeCase, String> {
    let pre = v.pre_state(&f.reserved);
    if v.insns.len() != 1 || pre.pc != Some(PROBE_PC) {
        return Err(format!("vector {}: not a probe", v.index));
    }
    let mut frame = Frame::new();
    for n in 0..31 {
        frame.set_x(n, pre.x[n].unwrap_or(0));
    }
    let nzcv = pre.nzcv.unwrap_or(0) as u64;
    let daif = pre.daif.ok_or("vector without DAIF")? as u64;
    let spsel = pre.spsel.ok_or("vector without SPSEL")? as u64;
    frame.set_nzcv(nzcv as u8);
    frame.set(F_DAIF, daif << 6);
    frame.set(F_MODE, 2);
    frame.set(F_SPSR, nzcv << 28 | daif << 6 | 4 | spsel);
    frame.set(F_TPIDR, pre.sys.get("TPIDR_EL1").copied().unwrap_or(0));
    frame.set(F_PROBE, v.insns[0].0 as u64);
    let insns = vec![Insn::Raw { enc: v.insns[0].0, text: v.insns[0].1.clone() }];
    let post = v.post_state(&f.reserved);
    let next = match post.sys.get("ELR_EL1") {
        Some(_) => post.pc.unwrap_or(0),
        None => post.pc.ok_or("vector without PC")?,
    };
    Ok(ProbeCase { case: Case { insns, frame }, next, literal: None })
}

/// Replay a probe vector file under QEMU and compare.
pub fn replay(f: &VecFile) -> Result<Report, String> {
    let cases: Vec<ProbeCase> = f.vectors.iter().map(|v| case_from_vector(f, v)).collect::<Result<_, _>>()?;
    let frames = run(&cases)?;
    let mut r = Report::default();
    for (i, ((v, c), out)) in f.vectors.iter().zip(&cases).zip(&frames).enumerate() {
        r.checked += 1;
        let expected = v.post_state(&f.reserved);
        let desc = format!("{} vector {i} ({})", f.class, v.insns[0].1);
        let mut c2 = ProbeCase { case: c.case.clone(), next: c.next, literal: None };
        if expected.sys.contains_key("ELR_EL1") {
            // An exception: the completion check does not apply.
            c2.next = out.get(P_ELR);
        }
        match post_state(&c2, out) {
            Ok((mut actual, _)) => {
                actual.mem = expected.mem.clone();
                if expected.nzcv.is_none() {
                    actual.nzcv = None;
                }
                let d = expected.diff(&actual);
                if !d.is_empty() {
                    r.failures.push(format!("{desc}: {}", d.join("; ")));
                }
            }
            Err(e) => r.failures.push(format!("{desc}: {e}")),
        }
    }
    Ok(r)
}
