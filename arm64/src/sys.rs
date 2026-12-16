//! The system classes, run under QEMU at EL1 (or dropped to EL0):
//!
//! - `sysreg`: `msr`/`mrs` of NZCV, DAIF (and DAIFSet/DAIFClr), TPIDR_EL1,
//!   ELR_EL1, SPSR_EL1, and reads of CurrentEL and SPSel;
//! - `exc`: `svc`, `brk`, `hvc`, `udf` and an EL1-only `mrs` from EL0 and
//!   EL1 (exception entry: ESR_EL1, ELR_EL1, SPSR_EL1, vector, PSTATE), and
//!   `eret` to EL0, EL1t and EL1h;
//! - `excl`: load/store exclusives and acquire/release on one core;
//! - `mmu`: loads, stores and branches through pt-os's stage-1
//!   configuration, with permission, translation and access-flag faults.
//!
//! Vectors of these classes always list `EL`, `PC` and `VBAR_EL1` in PRE;
//! `mmu` vectors also list the translation registers and the descriptors
//! the walk reads, with memory given by physical address.

use crate::cases::{Case, Rng, RESERVED_REGS};
use crate::encode::{Addr, Insn, LdSt};
use crate::frame::*;
use crate::oracle::Report;
use crate::qemu::{self, EL0_LAND, EL1_LAND, SANDBOX_PA, TEST_BLOCK_VA, TEST_VA, VBAR};
use crate::record::int_reserved;
use crate::vectors::{Item, State, VecFile, Vector, post_items};

pub const CLASSES: [&str; 4] = ["sysreg", "exc", "excl", "mmu"];

/// Every class this module records: the four above and the classes added
/// for the validation bar ([`crate::extra`]).
pub fn all_classes() -> Vec<&'static str> {
    CLASSES.iter().chain(crate::extra::CLASSES.iter()).copied().collect()
}

// ---------------------------------------------------------------------------
// Encodings of the system instructions used here (cross-checked against
// llvm-mc in tests/encodings.rs).
// ---------------------------------------------------------------------------

/// (name, op0, op1, CRn, CRm, op2)
pub const SYSREG_ENC: [(&str, u32, u32, u32, u32, u32); 8] = [
    ("nzcv", 3, 3, 4, 2, 0),
    ("daif", 3, 3, 4, 2, 1),
    ("tpidr_el1", 3, 0, 13, 0, 4),
    ("elr_el1", 3, 0, 4, 0, 1),
    ("spsr_el1", 3, 0, 4, 0, 0),
    ("CurrentEL", 3, 0, 4, 2, 2),
    ("SPSel", 3, 0, 4, 2, 0),
    ("vbar_el1", 3, 0, 12, 0, 0),
];

fn sysreg_bits(name: &str) -> u32 {
    let (_, op0, op1, crn, crm, op2) = *SYSREG_ENC.iter().find(|e| e.0 == name).expect("sysreg");
    (op0 & 1) << 19 | op1 << 16 | crn << 12 | crm << 8 | op2 << 5
}

pub fn mrs(rt: u8, name: &str) -> Insn {
    let t = if rt == 31 { "xzr".to_string() } else { format!("x{rt}") };
    Insn::Raw { enc: 0xd530_0000 | sysreg_bits(name) | rt as u32, text: format!("mrs {t}, {name}") }
}

pub fn msr(name: &str, rt: u8) -> Insn {
    let t = if rt == 31 { "xzr".to_string() } else { format!("x{rt}") };
    Insn::Raw { enc: 0xd510_0000 | sysreg_bits(name) | rt as u32, text: format!("msr {name}, {t}") }
}

/// MSR (immediate) to DAIFSet (`set`) or DAIFClr.
pub fn msr_daif_imm(set: bool, imm: u8) -> Insn {
    let op2 = if set { 6 } else { 7 };
    let name = if set { "daifset" } else { "daifclr" };
    Insn::Raw { enc: 0xd500_401f | 3 << 16 | (imm as u32 & 15) << 8 | op2 << 5, text: format!("msr {name}, #{imm}") }
}

pub fn exc_insn(kind: &str, imm: u16) -> Insn {
    let (enc, text) = match kind {
        "svc" => (0xd400_0001 | (imm as u32) << 5, format!("svc #{imm:#x}")),
        "hvc" => (0xd400_0002 | (imm as u32) << 5, format!("hvc #{imm:#x}")),
        "brk" => (0xd420_0000 | (imm as u32) << 5, format!("brk #{imm:#x}")),
        "udf" => (imm as u32, format!("udf #{imm}")),
        _ => unreachable!(),
    };
    Insn::Raw { enc, text }
}

pub fn eret() -> Insn {
    Insn::Raw { enc: 0xd69f_03e0, text: "eret".into() }
}

pub fn clrex() -> Insn {
    Insn::Raw { enc: 0xd503_3f5f, text: "clrex".into() }
}

pub fn br(rn: u8) -> Insn {
    Insn::Raw { enc: 0xd61f_0000 | (rn as u32) << 5, text: format!("br x{rn}") }
}

fn wx(size: u32, r: u8) -> String {
    match (size == 3, r) {
        (true, 31) => "xzr".into(),
        (false, 31) => "wzr".into(),
        (true, r) => format!("x{r}"),
        (false, r) => format!("w{r}"),
    }
}

fn sfx(size: u32) -> &'static str {
    ["b", "h", "", ""][size as usize]
}

/// LDXR/LDAXR (`acq`) of 1 << size bytes.
pub fn ldxr(size: u32, acq: bool, rt: u8, rn: u8) -> Insn {
    let enc = size << 30 | 0x085f_7c00 | (acq as u32) << 15 | (rn as u32) << 5 | rt as u32;
    let m = if acq { "ldaxr" } else { "ldxr" };
    Insn::Raw { enc, text: format!("{m}{} {}, [x{rn}]", sfx(size), wx(size, rt)) }
}

/// STXR/STLXR (`rel`) of 1 << size bytes, status in Ws.
pub fn stxr(size: u32, rel: bool, rs: u8, rt: u8, rn: u8) -> Insn {
    let enc = size << 30 | 0x0800_7c00 | (rel as u32) << 15 | (rs as u32) << 16 | (rn as u32) << 5 | rt as u32;
    let m = if rel { "stlxr" } else { "stxr" };
    Insn::Raw { enc, text: format!("{m}{} w{rs}, {}, [x{rn}]", sfx(size), wx(size, rt)) }
}

pub fn ldar(size: u32, rt: u8, rn: u8) -> Insn {
    let enc = size << 30 | 0x08df_fc00 | (rn as u32) << 5 | rt as u32;
    Insn::Raw { enc, text: format!("ldar{} {}, [x{rn}]", sfx(size), wx(size, rt)) }
}

pub fn stlr(size: u32, rt: u8, rn: u8) -> Insn {
    let enc = size << 30 | 0x089f_fc00 | (rn as u32) << 5 | rt as u32;
    Insn::Raw { enc, text: format!("stlr{} {}, [x{rn}]", sfx(size), wx(size, rt)) }
}

// ---------------------------------------------------------------------------
// Case generation
// ---------------------------------------------------------------------------

/// A system case: the harness case plus the VA an `mmu` case accesses.
pub struct SysCase {
    pub case: Case,
    pub va: Option<u64>,
}

pub(crate) const SPSR_MASK: u64 = 0xf030_03df; // N Z C V, SS, IL, D A I F, M[4:0] (v8.0)

pub(crate) fn new_case(rng: &mut Rng, mode: u64) -> Case {
    let mut frame = Frame::new();
    for n in 0..31 {
        frame.set_x(n, fill(n));
    }
    frame.set_x(18, 0);
    frame.set_nzcv(rng.below(16) as u8);
    frame.set(F_MODE, mode);
    frame.set(F_DAIF, rng.below(16) << 6);
    frame.set(F_TPIDR, rng.val64());
    frame.set(F_ELR, rng.val64());
    frame.set(F_SPSR, rng.next_u64() & SPSR_MASK);
    for (i, b) in frame.mem_mut().iter_mut().enumerate() {
        *b = (0xc0 + i) as u8;
    }
    if mode == 1 {
        // EL0t with the case's NZCV and DAIF.
        let spsr = (frame.nzcv() as u64) << 28 | frame.get(F_DAIF);
        frame.set(F_SPSR, spsr);
    }
    Case { insns: vec![], frame }
}

pub(crate) fn set(c: &mut Case, r: u8, v: u64) {
    if r < 31 {
        c.frame.set_x(r as usize, v);
    }
}

pub(crate) fn random_mem(rng: &mut Rng, c: &mut Case) {
    for b in c.frame.mem_mut().iter_mut() {
        *b = rng.next_u64() as u8;
    }
}

/// Distinct operand registers (never X18).
pub(crate) fn regs<const N: usize>(rng: &mut Rng) -> [u8; N] {
    let mut out = [0u8; N];
    let mut i = 0;
    while i < N {
        let r = rng.reg(false);
        if !out[..i].contains(&r) {
            out[i] = r;
            i += 1;
        }
    }
    out
}

pub fn gen_case(class: &str, rng: &mut Rng) -> SysCase {
    match class {
        "sysreg" => gen_sysreg(rng),
        "exc" => gen_exc(rng),
        "excl" => gen_excl(rng),
        "mmu" => gen_mmu(rng),
        _ => crate::extra::gen_case(class, rng),
    }
}

fn gen_sysreg(rng: &mut Rng) -> SysCase {
    let mut c = new_case(rng, 0);
    let [a, b] = regs::<2>(rng);
    let rt = if rng.chance(1, 10) { 31 } else { a };
    let names = ["nzcv", "daif", "tpidr_el1", "elr_el1", "spsr_el1", "CurrentEL", "SPSel"];
    match rng.below(9) {
        0..=2 => c.insns.push(mrs(rt, rng.pick(&names))),
        3..=5 => {
            let name = rng.pick(&names[..5]);
            // SPSR_EL1 is written with defined bits only: its RES0 bits may
            // or may not be stored (an IMPLEMENTATION choice).
            let v = if name == "spsr_el1" { rng.next_u64() & SPSR_MASK } else { rng.val64() };
            set(&mut c, rt, v);
            c.insns.push(msr(name, rt));
        }
        6 | 7 => c.insns.push(msr_daif_imm(rng.bool(), rng.below(16) as u8)),
        _ => {
            let name = rng.pick(&["tpidr_el1", "elr_el1", "daif", "nzcv"]);
            set(&mut c, a, rng.val64());
            c.insns.push(msr(name, a));
            c.insns.push(mrs(b, name));
        }
    }
    SysCase { case: c, va: None }
}

fn gen_exc(rng: &mut Rng) -> SysCase {
    let mode = rng.below(2);
    let mut c = new_case(rng, mode);
    for _ in 0..4 {
        let r = rng.reg(false);
        set(&mut c, r, rng.val64());
    }
    let imm = loop {
        let v = if rng.bool() { rng.pick(&[0u16, 1, 0x7fff, 0x8000, 0xfffe]) } else { rng.next_u64() as u16 };
        if v != 0xffff {
            break v; // svc #0xffff is the landing pad's trap
        }
    };
    match rng.below(10) {
        0..=3 => c.insns.push(exc_insn("svc", imm)),
        4 => c.insns.push(exc_insn("brk", imm)),
        // HVC at EL1 is not tested: without EL2 it is UNDEFINED, but QEMU's
        // virt board routes it to its built-in PSCI firmware instead.
        5 if mode == 1 => c.insns.push(exc_insn("hvc", imm)),
        5 => c.insns.push(exc_insn("svc", imm)),
        6 => c.insns.push(exc_insn("udf", imm)),
        7 if mode == 1 => {
            // EL1 registers are UNDEFINED at EL0; DAIF is readable (UMA).
            let r = rng.reg(false);
            c.insns.push(if rng.bool() { mrs(r, "tpidr_el1") } else { mrs(r, "daif") });
        }
        _ => {
            // ERET from EL1 to a landing pad.
            let mut c0 = new_case(rng, 0);
            c0.frame.0[F_X..F_X + 8 * 31].copy_from_slice(&c.frame.0[F_X..F_X + 8 * 31]);
            let nzcv = rng.below(16);
            let daif = rng.below(16);
            let (m, elr) = match rng.below(3) {
                0 => (0b0100, EL1_LAND),
                1 => (0b0101, EL1_LAND),
                _ => (0b0000, EL0_LAND),
            };
            c0.frame.set(F_SPSR, nzcv << 28 | daif << 6 | m);
            c0.frame.set(F_ELR, elr);
            c0.insns.push(eret());
            return SysCase { case: c0, va: None };
        }
    }
    SysCase { case: c, va: None }
}

fn gen_excl(rng: &mut Rng) -> SysCase {
    let mut c = new_case(rng, 0);
    random_mem(rng, &mut c);
    let size = rng.below(4) as u32;
    let bytes = 1u64 << size;
    let off = rng.below(SANDBOX_LEN as u64 / bytes) * bytes;
    let [rn, rt, rt2, rs, rs2] = regs::<5>(rng);
    set(&mut c, rn, SANDBOX + off);
    set(&mut c, rt, rng.val64());
    set(&mut c, rt2, rng.val64());
    set(&mut c, rs, rng.val64());
    set(&mut c, rs2, rng.val64());
    let (acq, rel) = (rng.bool(), rng.bool());
    match rng.below(9) {
        0 | 1 => c.insns.extend([ldxr(size, acq, rt, rn), stxr(size, rel, rs, rt2, rn)]),
        2 => c.insns.push(stxr(size, rel, rs, rt2, rn)),
        3 => c.insns.extend([ldxr(size, acq, rt, rn), clrex(), stxr(size, rel, rs, rt2, rn)]),
        4 => c.insns.extend([ldxr(size, acq, rt, rn), stxr(size, rel, rs, rt2, rn), stxr(size, rel, rs2, rt, rn)]),
        5 => c.insns.push(if rng.bool() { ldar(size, rt, rn) } else { stlr(size, rt2, rn) }),
        6 => {
            // The atomic-increment idiom.
            let sf = size == 3;
            c.insns.extend([
                ldxr(size, true, rt, rn),
                Insn::AddSubImm { sf, sub: false, s: false, sh: false, imm12: 1, rn: rt, rd: rt },
                stxr(size, true, rs, rt, rn),
            ]);
        }
        7 if size > 0 => {
            // Misaligned exclusive: alignment fault.
            set(&mut c, rn, SANDBOX + off + 1);
            c.insns.push(ldxr(size, acq, rt, rn));
        }
        _ => c.insns.push(ldxr(size, acq, rt, rn)),
    }
    SysCase { case: c, va: None }
}

fn gen_mmu(rng: &mut Rng) -> SysCase {
    let el0 = rng.bool();
    let mut c = new_case(rng, el0 as u64);
    random_mem(rng, &mut c);
    let [rn, rt] = regs::<2>(rng);
    set(&mut c, rt, rng.val64());
    // Target: one of the L3 pages, the L2 block, an unmapped L1 slot, or a
    // VA beyond the 39-bit range.
    let base = match rng.below(9) {
        0..=4 => TEST_VA + 0x1000 * rng.below(5),
        5 | 6 => TEST_BLOCK_VA,
        7 => 0x2_0000_0000,
        _ => 0x80_0000_0000,
    };
    if rng.chance(1, 8) {
        // A branch to the target: instruction fetch permissions (UXN/PXN).
        // The targets hold random bytes, so a branch must fault: page 2 is
        // EL0-executable and page 0 EL1-executable, and neither is a target
        // at that level.
        let base = match (el0, base) {
            (true, b) if b == TEST_VA + 0x2000 => TEST_VA,
            (false, b) if b == TEST_VA => TEST_VA + 0x1000,
            (_, b) => b,
        };
        set(&mut c, rn, base);
        c.insns.push(br(rn));
        return SysCase { case: c, va: Some(base) };
    }
    let kind = rng.pick(&[LdSt::Ldrx, LdSt::Strx, LdSt::Ldrw, LdSt::Strw, LdSt::Ldrb, LdSt::Strb, LdSt::Ldrh]);
    let size = 1u64 << kind.size_log2();
    let off = rng.below(SANDBOX_LEN as u64 / size) * size;
    let va = base + off;
    set(&mut c, rn, va);
    c.insns.push(Insn::LdStImm { kind, addr: Addr::Unsigned(0), rn, rt });
    SysCase { case: c, va: Some(va) }
}

// ---------------------------------------------------------------------------
// Recording
// ---------------------------------------------------------------------------

pub(crate) fn is_abort(esr: u64) -> bool {
    matches!(esr >> 26, 0x20 | 0x21 | 0x24 | 0x25)
}

/// The configuration registers a class's vectors record (PRE, and POST as
/// read back by the harness). EL0 access to DAIF depends on SCTLR_EL1.UMA;
/// only `mmu` vectors describe translated memory, so only they list the
/// translation registers.
fn config_regs(class: &str) -> &'static [&'static str] {
    match class {
        "exc" => &CONFIG_REGS[..2],
        "mmu" | "mmuldst" | "sysreg2" => &CONFIG_REGS,
        "sysreg" | "excl" => &CONFIG_REGS[..1],
        _ => &CONFIG_REGS[..2],
    }
}

/// Pre-state items of a system case.
fn pre_items(class: &str, sc: &SysCase, pc0: u64) -> Vec<Item> {
    let f = &sc.case.frame;
    let mode = f.get(F_MODE);
    let mut pre = vec![];
    for n in 0..31 {
        if !RESERVED_REGS.contains(&n) && f.x(n) != fill(n) {
            pre.push(Item::X(n as u8, f.x(n)));
        }
    }
    if mode == 0 {
        pre.push(Item::Nzcv(f.nzcv()));
        pre.push(Item::Daif((f.get(F_DAIF) >> 6) as u8 & 15));
        pre.push(Item::El(1));
        pre.push(Item::SpSel(1));
        pre.push(Item::Sys("ELR_EL1".into(), f.get(F_ELR)));
        pre.push(Item::Sys("SPSR_EL1".into(), f.get(F_SPSR)));
    } else {
        let spsr = f.get(F_SPSR);
        pre.push(Item::Nzcv((spsr >> 28) as u8 & 15));
        pre.push(Item::Daif((spsr >> 6) as u8 & 15));
        pre.push(Item::El(0));
    }
    pre.push(Item::Pc(pc0));
    pre.push(Item::Sys("TPIDR_EL1".into(), f.get(F_TPIDR)));
    for r in config_regs(class) {
        let v = match *r {
            "VBAR_EL1" => VBAR,
            "SCTLR_EL1" => qemu::SCTLR,
            "TCR_EL1" => qemu::TCR,
            "MAIR_EL1" => qemu::MAIR,
            _ => qemu::L1,
        };
        pre.push(Item::Sys(r.to_string(), v));
    }
    match class {
        "excl" | "ldnp" => pre.push(Item::Mem(SANDBOX, f.mem().to_vec())),
        "mmu" | "mmuldst" => {
            pre.push(Item::Mem(SANDBOX_PA, f.mem().to_vec()));
            if let Some(walk) = sc.va.and_then(qemu::walk) {
                for (pa, d) in walk {
                    pre.push(Item::Mem(pa, d.to_le_bytes().to_vec()));
                }
            }
        }
        _ => {}
    }
    pre
}

/// The memory base a class's sandbox is described at.
fn mem_base(class: &str) -> Option<u64> {
    match class {
        "excl" | "ldnp" => Some(SANDBOX),
        "mmu" | "mmuldst" => Some(SANDBOX_PA),
        _ => None,
    }
}

/// The observed post-state and the items the harness could not observe.
fn post_state(class: &str, sc: &SysCase, out: &Frame) -> Result<(State, Vec<(String, String)>), String> {
    let f = &sc.case.frame;
    let mode = f.get(F_MODE);
    let status = out.get(P_STATUS);
    let pc0 = out.get(P_PC0);
    let mut s = State::default();
    for n in 0..31 {
        if !RESERVED_REGS.contains(&n) {
            s.x[n] = Some(out.post_x(n));
        }
    }
    s.nzcv = Some(out.post_nzcv());
    s.daif = Some((out.get(P_DAIF) >> 6) as u8 & 15);
    s.sys.insert("TPIDR_EL1".into(), out.get(P_TPIDR));
    for (k, r) in CONFIG_REGS.iter().enumerate() {
        if config_regs(class).contains(r) {
            s.sys.insert(r.to_string(), out.get(P_CONFIG + 8 * k));
        }
    }
    let mut unchecked: Vec<(String, String)> = vec![];
    match status {
        STATUS_DONE | STATUS_EXC | STATUS_EL1_LAND => {
            s.el = Some(out.get(P_EL) as u8);
            s.spsel = Some(out.get(P_SPSEL) as u8);
            s.sys.insert("ELR_EL1".into(), out.get(P_ELR));
            s.sys.insert("SPSR_EL1".into(), out.get(P_SPSR));
            s.pc = Some(if status == STATUS_DONE { pc0 + 4 * sc.case.insns.len() as u64 } else { out.get(P_PC) });
            if status == STATUS_EXC {
                // QEMU's exception entry writes PSTATE with NZCV = 0
                // (`pstate_write(env, PSTATE_DAIF | new_mode)` in
                // arm_cpu_do_interrupt_aarch64); the architecture leaves
                // NZCV unchanged (AArch64.TakeException assigns no N, Z, C
                // or V). The recorded value is QEMU's, so it is not a
                // reference.
                s.nzcv = None;
                unchecked.push(("NZCV".into(), "qemu-deviation".into()));
                let esr = out.get(P_ESR);
                s.sys.insert("ESR_EL1".into(), esr);
                if is_abort(esr) {
                    s.sys.insert("FAR_EL1".into(), out.get(P_FAR));
                }
            }
        }
        STATUS_EL0_LAND => {
            // Observed at EL0 (X, NZCV, DAIF) and by the landing pad's trap
            // (its SPSR gives the EL0 PSTATE; TPIDR_EL1 is unchanged by it).
            let mark = out.get(P_MARK_SPSR);
            if mark & 0xf != 0 || (mark >> 28) as u8 != out.post_nzcv() {
                return Err(format!("EL0 landing pad trap SPSR {mark:#x} is inconsistent"));
            }
            s.el = Some(0);
            if mode == 0 {
                // An ERET test: PSTATE.SP comes from SPSR.M[0]; ELR_EL1 and
                // SPSR_EL1 are not observable from EL0.
                s.spsel = Some(0);
                s.pc = Some(EL0_LAND);
                unchecked.push(("SYS ELR_EL1".into(), "unobservable".into()));
                unchecked.push(("SYS SPSR_EL1".into(), "unobservable".into()));
            } else {
                s.pc = Some(pc0 + 4 * sc.case.insns.len() as u64);
            }
        }
        _ => return Err(format!("case did not complete (status {status})")),
    }
    if let Some(base) = mem_base(class) {
        for (i, b) in out.post_mem().iter().enumerate() {
            s.mem.insert(base + i as u64, *b);
        }
    }
    Ok((s, unchecked))
}

pub fn sys_vector(class: &str, index: usize, sc: &SysCase, out: &Frame) -> Result<Vector, String> {
    let pc0 = out.get(P_PC0);
    let pre = pre_items(class, sc, pc0);
    let mut pre_state = Vector { index, insns: vec![], pre: pre.clone(), post: vec![], unchecked: vec![] }
        .pre_state(&int_reserved());
    // Only the sandbox counts for post memory: descriptors are not
    // re-read by the harness.
    if let Some(base) = mem_base(class) {
        pre_state.mem.retain(|a, _| (base..base + SANDBOX_LEN as u64).contains(a));
    }
    let (post_state, unchecked) = post_state(class, sc, out)?;
    let mut v = Vector {
        index,
        insns: sc.case.insns.iter().map(|i| (i.encode(), i.text())).collect(),
        pre,
        post: post_items(&pre_state, &post_state),
        unchecked,
    };
    v.canonicalize();
    Ok(v)
}

pub fn generate(class: &str, seed: u64, count: usize) -> Result<VecFile, String> {
    let salt = class.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    let mut rng = Rng::new(seed ^ salt);
    let cases: Vec<SysCase> = (0..count).map(|_| gen_case(class, &mut rng)).collect();
    let plain: Vec<Case> = cases.iter().map(|c| c.case.clone()).collect();
    let frames = qemu::run(&plain)?;
    let mut vectors = vec![];
    for (i, (c, f)) in cases.iter().zip(&frames).enumerate() {
        vectors.push(sys_vector(class, i, c, f).map_err(|e| format!("case {i} ({}): {e}", c.case.insns[0].text()))?);
    }
    Ok(VecFile { source: qemu::source_tag(), class: class.into(), seed: Some(seed), reserved: int_reserved(), vectors })
}

/// Rebuild a system case from a vector.
fn case_from_vector(f: &VecFile, v: &Vector) -> Result<SysCase, String> {
    let pre = v.pre_state(&f.reserved);
    let mut frame = Frame::new();
    for n in 0..31 {
        frame.set_x(n, pre.x[n].unwrap_or(0));
    }
    let el = pre.el.ok_or("vector without EL")?;
    let nzcv = pre.nzcv.unwrap_or(0) as u64;
    let daif = pre.daif.unwrap_or(0) as u64;
    frame.set_nzcv(nzcv as u8);
    frame.set(F_TPIDR, pre.sys.get("TPIDR_EL1").copied().unwrap_or(0));
    if el == 0 {
        frame.set(F_MODE, 1);
        frame.set(F_SPSR, nzcv << 28 | daif << 6);
    } else {
        frame.set(F_DAIF, daif << 6);
        frame.set(F_ELR, pre.sys.get("ELR_EL1").copied().unwrap_or(0));
        frame.set(F_SPSR, pre.sys.get("SPSR_EL1").copied().unwrap_or(0));
    }
    if let Some(base) = mem_base(&f.class) {
        for (i, b) in frame.mem_mut().iter_mut().enumerate() {
            *b = *pre.mem.get(&(base + i as u64)).ok_or("vector without the sandbox")?;
        }
    }
    let insns = v.insns.iter().map(|(e, t)| Insn::Raw { enc: *e, text: t.clone() }).collect();
    Ok(SysCase { case: Case { insns, frame }, va: None })
}

/// Replay a system vector file under QEMU and compare. Images are
/// deterministic, so the instructions land at the recorded PCs again.
pub fn replay(f: &VecFile) -> Result<Report, String> {
    let cases: Vec<SysCase> = f.vectors.iter().map(|v| case_from_vector(f, v)).collect::<Result<_, _>>()?;
    let plain: Vec<Case> = cases.iter().map(|c| c.case.clone()).collect();
    let frames = qemu::run(&plain)?;
    let mut r = Report::default();
    for (i, ((v, c), out)) in f.vectors.iter().zip(&cases).zip(&frames).enumerate() {
        r.checked += 1;
        let expected = v.post_state(&f.reserved);
        let desc = format!("{} vector {i} ({})", f.class, v.insns.iter().map(|x| x.1.as_str()).collect::<Vec<_>>().join("; "));
        match post_state(&f.class, c, out) {
            Ok((mut actual, _)) => {
                let pre = v.pre_state(&f.reserved);
                actual.mem.retain(|a, b| expected.mem.contains_key(a) || pre.mem.get(a) != Some(b));
                // Descriptor memory is static and not re-read by the harness.
                let base = mem_base(&f.class).unwrap_or(0);
                for (a, b) in &expected.mem {
                    if !(base..base + SANDBOX_LEN as u64).contains(a) {
                        actual.mem.insert(*a, *b);
                    }
                }
                if pre.pc != Some(out.get(P_PC0)) {
                    r.failures.push(format!("{desc}: replayed at PC {:#x}", out.get(P_PC0)));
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
