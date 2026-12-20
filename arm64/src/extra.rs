//! Classes added for the validation bar (`arm64/VECTORS.md` §10), recorded under
//! QEMU by the system harness of [`crate::sys`] (EL1, or dropped to EL0):
//!
//! - `adr`: ADR/ADRP (the PC is in the vector);
//! - `hint`: every HINT encoding at EL1 and EL0, except WFI at EL1 (which
//!   would halt QEMU); WFI traps at EL0 (pt-os's SCTLR_EL1 has nTWI = 0),
//!   and WFE runs with the event register set (the harness's SEVL);
//! - `barrier`: DSB, DMB and ISB with every CRm, CLREX;
//! - `cache`: the DC and IC operations the decoder accepts, by set/way or
//!   on a mapped address, at EL1;
//! - `tlbi`: every TLBI operation the decoder accepts, at EL1 and (all
//!   UNDEFINED) at EL0;
//! - `prfm`: PRFM (immediate, register, literal) and PRFUM with any
//!   operation and any address (prefetches never fault);
//! - `ldnp`: STNP/LDNP over the sandbox (flat);
//! - `sysreg2`: MRS of the configuration registers, MSR/MRS pairs of
//!   ESR_EL1 and FAR_EL1, MSR SPSel, and EL0 accesses (allowed or
//!   UNDEFINED);
//! - `undef`: UDF and unallocated encodings in the model's instruction
//!   groups that are also unallocated in Armv8.0 (as implemented by the
//!   Cortex-A53), at EL1 and EL0;
//! - `mmuldst`: every single-register and pair load/store, LDAR/STLR and
//!   the exclusives, through pt-os's stage-1 configuration (the `mmu`
//!   class's pages): translation, permission and access-flag faults,
//!   alignment faults of the ordered and exclusive accesses.

use crate::cases::{Case, Rng};
use crate::encode::{Addr, Extend, Insn, LdSt, Pair, PairAddr};
use crate::frame::*;
use crate::qemu::{TEST_BLOCK_VA, TEST_VA};
use crate::sys::{SysCase, ldar, ldxr, new_case, random_mem, regs, set, stlr, stxr};

pub const CLASSES: [&str; 10] =
    ["adr", "hint", "barrier", "cache", "tlbi", "prfm", "ldnp", "sysreg2", "undef", "mmuldst"];

fn raw(enc: u32, text: String) -> Insn {
    Insn::Raw { enc, text }
}

fn xr(r: u8) -> String {
    if r == 31 { "xzr".into() } else { format!("x{r}") }
}

pub fn gen_case(class: &str, rng: &mut Rng) -> SysCase {
    match class {
        "adr" => gen_adr(rng),
        "hint" => gen_hint(rng),
        "barrier" => gen_barrier(rng),
        "cache" => gen_cache(rng),
        "tlbi" => gen_tlbi(rng),
        "prfm" => gen_prfm(rng),
        "ldnp" => gen_ldnp(rng),
        "sysreg2" => gen_sysreg2(rng),
        "undef" => gen_undef(rng),
        "mmuldst" => gen_mmuldst(rng),
        _ => panic!("unknown class {class}"),
    }
}

fn plain(c: Case) -> SysCase {
    SysCase { case: c, va: None }
}

/// Fill a few random registers with random values.
fn scramble(rng: &mut Rng, c: &mut Case, n: usize) {
    for _ in 0..n {
        let r = rng.reg(false);
        set(c, r, rng.val64());
    }
}

fn gen_adr(rng: &mut Rng) -> SysCase {
    let mut c = new_case(rng, 0);
    scramble(rng, &mut c, 2);
    let page = rng.bool();
    let imm: u32 = match rng.below(4) {
        0 => rng.pick(&[0, 1, 0xfffff, 0x100000, 0x1fffff, 0xff000, 0x101000]),
        _ => rng.below(1 << 21) as u32,
    };
    let rd = rng.reg(true);
    let enc = (page as u32) << 31 | (imm & 3) << 29 | 0x1000_0000 | (imm >> 2) << 5 | rd as u32;
    let off = ((imm << 11) as i32 >> 11) as i64;
    let text = if page { format!("adrp {}, #{}", xr(rd), off * 4096) } else { format!("adr {}, #{off}", xr(rd)) };
    c.insns.push(raw(enc, text));
    plain(c)
}

fn gen_hint(rng: &mut Rng) -> SysCase {
    let el0 = rng.bool();
    let mut c = new_case(rng, el0 as u64);
    scramble(rng, &mut c, 2);
    let imm = loop {
        let i = rng.below(128) as u32;
        // WFI at EL1 halts QEMU (nothing wakes it); at EL0 it traps to
        // EL1 (pt-os's SCTLR_EL1 has nTWI = 0). The harness sets the event
        // register, so WFE completes.
        if el0 || i != 3 {
            break i;
        }
    };
    c.insns.push(raw(0xd503_201f | imm << 5, format!("hint #{imm}")));
    plain(c)
}

fn gen_barrier(rng: &mut Rng) -> SysCase {
    let el0 = rng.chance(1, 3);
    let mut c = new_case(rng, el0 as u64);
    scramble(rng, &mut c, 2);
    let crm = rng.below(16) as u32;
    let (op2, name) = rng.pick(&[(4u32, "dsb"), (5, "dmb"), (6, "isb"), (2, "clrex")]);
    c.insns.push(raw(0xd503_301f | crm << 8 | op2 << 5, format!("{name} #{crm}")));
    plain(c)
}

/// `SYS #op1, C<crn>, C<crm>, #op2, Xt`.
fn sys_insn(op1: u32, crn: u32, crm: u32, op2: u32, rt: u8, name: &str) -> Insn {
    let enc = 0xd508_0000 | op1 << 16 | crn << 12 | crm << 8 | op2 << 5 | rt as u32;
    let text = if rt == 31 && !name.contains(',') { name.to_string() } else { format!("{name}, {}", xr(rt)) };
    raw(enc, text)
}

fn gen_cache(rng: &mut Rng) -> SysCase {
    let mut c = new_case(rng, 0);
    scramble(rng, &mut c, 2);
    // (op1, CRm, op2, name, by address)
    let ops: [(u32, u32, u32, &str, bool); 11] = [
        (0, 1, 0, "ic ialluis", false),
        (0, 5, 0, "ic iallu", false),
        (3, 5, 1, "ic ivau", true),
        (0, 6, 1, "dc ivac", true),
        (0, 6, 2, "dc isw", false),
        (0, 10, 2, "dc csw", false),
        (0, 14, 2, "dc cisw", false),
        (3, 10, 1, "dc cvac", true),
        (3, 11, 1, "dc cvau", true),
        // DC CVAP (Armv8.2): UNDEFINED on the Cortex-A53 and in the model.
        (3, 12, 1, "sys #3, c7, c12, #1", true),
        (3, 14, 1, "dc civac", true),
    ];
    let (op1, crm, op2, name, by_va) = rng.pick(&ops);
    let rt = if name.starts_with("ic i") && !by_va { 31 } else { rng.reg(false) };
    if by_va {
        // A mapped, writable address (the sandbox), any byte of it.
        set(&mut c, rt, SANDBOX + rng.below(SANDBOX_LEN as u64));
    } else if rt != 31 {
        set(&mut c, rt, rng.val64());
    }
    let mut i = sys_insn(op1, 7, crm, op2, rt, name);
    if name.starts_with("dc") || name.starts_with("sys") || by_va {
        i = raw(i.encode(), format!("{name}, {}", xr(rt)));
    }
    c.insns.push(i);
    plain(c)
}

fn gen_tlbi(rng: &mut Rng) -> SysCase {
    let el0 = rng.chance(1, 4);
    let mut c = new_case(rng, el0 as u64);
    scramble(rng, &mut c, 2);
    let is = rng.bool();
    let crm = if is { 3 } else { 7 };
    let (op2, base) = rng.pick(&[(0u32, "vmalle1"), (1, "vae1"), (2, "aside1"), (3, "vaae1"), (5, "vale1"), (7, "vaale1")]);
    let name = format!("tlbi {base}{}", if is { "is" } else { "" });
    let rt = if op2 == 0 { 31 } else { rng.reg(false) };
    if rt != 31 {
        set(&mut c, rt, rng.val64());
    }
    let enc = 0xd508_0000 | 8 << 12 | crm << 8 | op2 << 5 | rt as u32;
    let text = if rt == 31 { name } else { format!("{name}, {}", xr(rt)) };
    c.insns.push(raw(enc, text));
    plain(c)
}

fn prfop_text(op: u32) -> String {
    let kind = ["pld", "pli", "pst"];
    let target = ["l1", "l2", "l3"];
    let pol = ["keep", "strm"];
    let (k, t, p) = (op >> 3, (op >> 1) & 3, op & 1);
    if k < 3 && t < 3 { format!("{}{}{}", kind[k as usize], target[t as usize], pol[p as usize]) } else { format!("#{op}") }
}

fn gen_prfm(rng: &mut Rng) -> SysCase {
    let el0 = rng.chance(1, 4);
    let mut c = new_case(rng, el0 as u64);
    let prfop = rng.below(32) as u32;
    let rn = rng.reg(false);
    set(&mut c, rn, rng.val64());
    let p = prfop_text(prfop);
    let insn = match rng.below(4) {
        0 => {
            let imm12 = if rng.bool() { rng.below(16) as u32 } else { rng.below(4096) as u32 };
            raw(0xf980_0000 | imm12 << 10 | (rn as u32) << 5 | prfop, format!("prfm {p}, [x{rn}, #{}]", imm12 * 8))
        }
        1 => {
            let imm9 = rng.range(-256, 255) as i32;
            raw(0xf880_0000 | ((imm9 as u32) & 0x1ff) << 12 | (rn as u32) << 5 | prfop, format!("prfum {p}, [x{rn}, #{imm9}]"))
        }
        2 => {
            let rm = rng.reg(true);
            set(&mut c, rm, rng.val64());
            let (option, ext) = rng.pick(&[(2u32, "uxtw"), (3, "lsl"), (6, "sxtw"), (7, "sxtx")]);
            let s = rng.bool();
            let enc = 0xf8a0_0800 | (rm as u32) << 16 | option << 13 | (s as u32) << 12 | (rn as u32) << 5 | prfop;
            let m = if option == 3 || option == 7 { xr(rm) } else if rm == 31 { "wzr".into() } else { format!("w{rm}") };
            let amount = if s { " #3" } else { "" };
            let text = if option == 3 && !s {
                format!("prfm {p}, [x{rn}, {m}]")
            } else {
                format!("prfm {p}, [x{rn}, {m}, {ext}{amount}]")
            };
            raw(enc, text)
        }
        _ => {
            let imm19 = rng.range(-(1 << 18), (1 << 18) - 1) as i32;
            raw(0xd800_0000 | ((imm19 as u32) & 0x7ffff) << 5 | prfop, format!("prfm {p}, #{}", imm19 * 4))
        }
    };
    c.insns.push(insn);
    plain(c)
}

fn gen_ldnp(rng: &mut Rng) -> SysCase {
    let mut c = new_case(rng, 0);
    random_mem(rng, &mut c);
    let x = rng.bool();
    let load = rng.bool();
    let elem: u64 = if x { 8 } else { 4 };
    let [rn] = regs::<1>(rng);
    let (rt, rt2) = loop {
        let (a, b) = (rng.reg(true), rng.reg(true));
        // LDNP with Rt == Rt2 is CONSTRAINED UNPREDICTABLE.
        if !(load && a == b) {
            break (a, b);
        }
    };
    set(&mut c, rt, rng.val64());
    set(&mut c, rt2, rng.val64());
    let a = SANDBOX + rng.below(SANDBOX_LEN as u64 - 2 * elem + 1);
    let a = if rng.bool() { a & !(elem - 1) } else { a };
    let imm7 = if rng.bool() { rng.range(-4, 4) as i32 } else { rng.range(-64, 63) as i32 };
    set(&mut c, rn, a.wrapping_sub((imm7 as i64 * elem as i64) as u64));
    let enc = (if x { 2u32 } else { 0 }) << 30
        | 0b101 << 27
        | (load as u32) << 22
        | ((imm7 as u32) & 0x7f) << 15
        | (rt2 as u32) << 10
        | (rn as u32) << 5
        | rt as u32;
    let r = |n: u8| if n == 31 { if x { "xzr".to_string() } else { "wzr".into() } } else { format!("{}{n}", if x { 'x' } else { 'w' }) };
    let off = imm7 as i64 * elem as i64;
    let addr = if off == 0 { format!("[x{rn}]") } else { format!("[x{rn}, #{off}]") };
    c.insns.push(raw(enc, format!("{} {}, {}, {addr}", if load { "ldnp" } else { "stnp" }, r(rt), r(rt2))));
    plain(c)
}

/// (name, op0, op1, CRn, CRm, op2)
const SYSREG2: [(&str, u32, u32, u32, u32, u32); 7] = [
    ("vbar_el1", 3, 0, 12, 0, 0),
    ("sctlr_el1", 3, 0, 1, 0, 0),
    ("tcr_el1", 3, 0, 2, 0, 2),
    ("mair_el1", 3, 0, 10, 2, 0),
    ("ttbr0_el1", 3, 0, 2, 0, 0),
    ("esr_el1", 3, 0, 5, 2, 0),
    ("far_el1", 3, 0, 6, 0, 0),
];

fn sysreg_enc(name: &str) -> u32 {
    let all = SYSREG2.iter().copied().chain(crate::sys::SYSREG_ENC.iter().copied());
    let (_, op0, op1, crn, crm, op2) = all.into_iter().find(|e| e.0 == name).expect("sysreg");
    (op0 & 1) << 19 | op1 << 16 | crn << 12 | crm << 8 | op2 << 5
}

fn mrs2(rt: u8, name: &str) -> Insn {
    raw(0xd530_0000 | sysreg_enc(name) | rt as u32, format!("mrs {}, {name}", xr(rt)))
}

fn msr2(name: &str, rt: u8) -> Insn {
    raw(0xd510_0000 | sysreg_enc(name) | rt as u32, format!("msr {name}, {}", xr(rt)))
}

fn gen_sysreg2(rng: &mut Rng) -> SysCase {
    let el0 = rng.chance(1, 3);
    let mut c = new_case(rng, el0 as u64);
    let [a, b] = regs::<2>(rng);
    let rt = if rng.chance(1, 10) { 31 } else { a };
    let config = ["vbar_el1", "sctlr_el1", "tcr_el1", "mair_el1", "ttbr0_el1"];
    if el0 {
        // EL1 registers are UNDEFINED at EL0, as are CurrentEL, SPSel and
        // MSR SPSel; NZCV and DAIF (SCTLR_EL1.UMA = 1) are accessible.
        let names = ["vbar_el1", "sctlr_el1", "esr_el1", "far_el1", "tpidr_el1", "elr_el1", "spsr_el1", "CurrentEL", "SPSel", "nzcv", "daif"];
        set(&mut c, rt, rng.val64());
        let n = rng.pick(&names);
        let i = match rng.below(4) {
            0 => {
                let k = rng.below(16) as u32;
                raw(0xd500_401f | k << 8 | 5 << 5, format!("msr spsel, #{k}"))
            }
            1 if n != "CurrentEL" && n != "SPSel" => msr2(n, rt),
            _ => mrs2(rt, n),
        };
        c.insns.push(i);
        return plain(c);
    }
    match rng.below(4) {
        0 => c.insns.push(mrs2(rt, rng.pick(&config))),
        1 => {
            let name = rng.pick(&["esr_el1", "far_el1"]);
            set(&mut c, a, rng.val64());
            c.insns.push(msr2(name, a));
            c.insns.push(mrs2(b, name));
        }
        _ => {
            let imm = rng.below(16) as u32;
            c.insns.push(raw(0xd500_401f | imm << 8 | 5 << 5, format!("msr spsel, #{imm}")));
            if rng.bool() {
                c.insns.push(mrs2(b, "SPSel"));
            }
        }
    }
    plain(c)
}

/// A word in an unallocated part of the model's instruction groups that
/// Armv8.0 (Cortex-A53) leaves unallocated too.
pub fn undef_word(rng: &mut Rng) -> u32 {
    let r = |rng: &mut Rng, n: u32| (rng.next_u64() as u32) & ((1u32 << n) - 1);
    let regs = |rng: &mut Rng| r(rng, 5) | r(rng, 5) << 5 | r(rng, 5) << 16;
    loop {
        let w = match rng.below(18) {
            // UDF #imm16
            0 | 1 => r(rng, 16),
            // ADD/SUB (shifted register), shift = 11
            2 => r(rng, 3) << 29 | 0b01011 << 24 | 3 << 22 | r(rng, 6) << 10 | regs(rng),
            // 32-bit shifted-register ops with imm6 >= 32
            3 => {
                let logical = rng.bool();
                let sh = if logical { r(rng, 2) } else { r(rng, 1) };
                r(rng, 2) << 29 | (if logical { 0b01010 } else { 0b01011 }) << 24 | sh << 22
                    | (if logical { r(rng, 1) } else { 0 }) << 21
                    | (32 + r(rng, 5)) << 10
                    | regs(rng)
            }
            // ADD/SUB (extended register): opt != 0 or imm3 > 4
            4 => {
                let (opt, imm3) = if rng.bool() { (1 + rng.below(3) as u32, r(rng, 3)) } else { (0, 5 + rng.below(3) as u32) };
                r(rng, 3) << 29 | 0b01011 << 24 | opt << 22 | 1 << 21 | r(rng, 3) << 13 | imm3 << 10 | regs(rng)
            }
            // logical (immediate), 32-bit with N = 1
            5 => r(rng, 2) << 29 | 0b100100 << 23 | 1 << 22 | r(rng, 22),
            // move wide: opc = 01, or 32-bit with hw >= 2
            6 => {
                if rng.bool() {
                    r(rng, 1) << 31 | 1 << 29 | 0b100101 << 23 | r(rng, 23)
                } else {
                    rng.pick(&[0u32, 2, 3]) << 29 | 0b100101 << 23 | (2 + r(rng, 1)) << 21 | r(rng, 21)
                }
            }
            // bitfield: opc = 11, sf != N, 32-bit with immr or imms >= 32
            7 => match rng.below(3) {
                0 => r(rng, 1) << 31 | 3 << 29 | 0b100110 << 23 | r(rng, 23),
                1 => {
                    let sf = r(rng, 1);
                    sf << 31 | r(rng, 2).min(2) << 29 | 0b100110 << 23 | (1 - sf) << 22 | r(rng, 22)
                }
                _ => r(rng, 2).min(2) << 29 | 0b100110 << 23 | (32 + r(rng, 5)) << 16 | r(rng, 16),
            },
            // EXTR: op21 != 0, o0 = 1, or N != sf
            8 => {
                let sf = r(rng, 1);
                let (op21, n, o0) = match rng.below(3) {
                    0 => (1 + rng.below(3) as u32, sf, 0),
                    1 => (0, sf, 1),
                    _ => (0, 1 - sf, 0),
                };
                sf << 31 | op21 << 29 | 0b100111 << 23 | n << 22 | o0 << 21 | r(rng, 21)
            }
            // data processing (1 source): opcode2 != 0, or opcode >= 6, or
            // 32-bit REV with opcode 3
            9 => {
                let (opcode2, opcode) = match rng.below(3) {
                    0 => (2 + r(rng, 4), r(rng, 6)),
                    1 => (0, 8 + rng.below(56) as u32),
                    _ => (0, 3),
                };
                let sf = if opcode == 3 { 0 } else { r(rng, 1) };
                sf << 31 | 1 << 30 | 0b11010110 << 21 | opcode2 << 16 | opcode << 10 | r(rng, 10)
            }
            // data processing (2 source): unallocated opcodes (not CRC32)
            10 => {
                let opcode = rng.pick(&[0u32, 1, 4, 5, 6, 7, 12, 13, 14, 15, 24, 31, 32, 40, 63]);
                r(rng, 1) << 31 | 0b0011010110 << 21 | r(rng, 5) << 16 | opcode << 10 | r(rng, 10)
            }
            // data processing (3 source): op54 != 0, op31 in {3, 4, 7}, or
            // UMULH/SMULH with o0 = 1
            11 => {
                let (op54, op31, o0) = match rng.below(3) {
                    0 => (1 + rng.below(3) as u32, r(rng, 3), r(rng, 1)),
                    1 => (0, rng.pick(&[3u32, 4, 7]), r(rng, 1)),
                    _ => (0, rng.pick(&[2u32, 6]), 1),
                };
                1 << 31 | op54 << 29 | 0b11011 << 24 | op31 << 21 | r(rng, 5) << 16 | o0 << 15 | r(rng, 15)
            }
            // conditional select with S = 1 or op2 >= 2; conditional
            // compare with S = 0, o2 = 1 or o3 = 1
            12 => {
                if rng.bool() {
                    let (s, op2) = if rng.bool() { (1, r(rng, 2)) } else { (0, 2 + r(rng, 1)) };
                    r(rng, 2) << 30 | s << 29 | 0b11010100 << 21 | r(rng, 9) << 12 | op2 << 10 | r(rng, 10)
                } else {
                    let (s, o2, o3) = match rng.below(3) {
                        0 => (0, 0, 0),
                        1 => (1, 1, 0),
                        _ => (1, 0, 1),
                    };
                    r(rng, 2) << 30 | s << 29 | 0b11010010 << 21 | r(rng, 10) << 11 | o2 << 10 | r(rng, 5) << 5 | o3 << 4 | r(rng, 4)
                }
            }
            // ADC/SBC with bits 15:10 != 0 (FlagM, not in Armv8.0)
            13 => r(rng, 3) << 29 | 0b11010000 << 21 | r(rng, 5) << 16 | (1 + rng.below(63) as u32) << 10 | r(rng, 10),
            // loads/stores: size = 11 with opc = 11, LDRSW with opc = 11,
            // register offset with option in {0, 1, 4, 5}
            14 => match rng.below(3) {
                0 => 3 << 30 | 0b111 << 27 | 3 << 22 | r(rng, 22),
                1 => 2 << 30 | 0b111 << 27 | 3 << 22 | r(rng, 22),
                _ => {
                    let opt = rng.pick(&[0u32, 1, 4, 5]);
                    r(rng, 2) << 30 | 0b111 << 27 | r(rng, 2) << 22 | 1 << 21 | r(rng, 5) << 16 | opt << 13 | r(rng, 1) << 12 | 2 << 10 | r(rng, 10)
                }
            },
            // load/store pair: opc = 11; STP with LDPSW's opc (STGP is not
            // in Armv8.0); LDNP with opc = 01
            15 => match rng.below(3) {
                0 => 3 << 30 | 0b101 << 27 | r(rng, 3) << 23 | r(rng, 23),
                1 => 1 << 30 | 0b101 << 27 | (1 + rng.below(3) as u32) << 23 | r(rng, 22),
                _ => 1 << 30 | 0b101 << 27 | 1 << 22 | r(rng, 22),
            },
            // B.cond with bit 4 set; exception generation with reserved
            // opc/LL (never HLT: QEMU's semihosting traps it); SMC
            16 => match rng.below(3) {
                0 => 0x5400_0010 | r(rng, 19) << 5 | r(rng, 4),
                1 => {
                    let (opc, ll) = rng.pick(&[(0u32, 0u32), (1, 1), (1, 2), (1, 3), (3, 0), (4, 1), (5, 1), (5, 2), (5, 3), (6, 0), (7, 0)]);
                    0xd400_0000 | opc << 21 | r(rng, 16) << 5 | ll
                }
                _ => 0xd400_0003 | r(rng, 16) << 5,
            },
            // system: reserved barriers (CRn = 3, op2 in {0, 1, 3, 7}),
            // MSR (immediate) to fields not in Armv8.0, SYSL, SYS outside
            // DC/IC/TLBI/AT
            _ => match rng.below(4) {
                0 => 0xd503_301f | r(rng, 4) << 8 | rng.pick(&[0u32, 1, 3, 7]) << 5,
                1 => {
                    let (op1, op2) = rng.pick(&[(0u32, 3u32), (0, 4), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (1, 0), (2, 0)]);
                    0xd500_401f | op1 << 16 | r(rng, 4) << 8 | op2 << 5
                }
                2 => 0xd528_0000 | r(rng, 19),
                _ => {
                    let crn = rng.pick(&[0u32, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15]);
                    0xd508_0000 | r(rng, 3) << 16 | crn << 12 | r(rng, 12)
                }
            },
        };
        if crate::opcodes::classify(w).name == "UNDEFINED" {
            return w;
        }
    }
}

fn gen_undef(rng: &mut Rng) -> SysCase {
    let el0 = rng.bool();
    let mut c = new_case(rng, el0 as u64);
    scramble(rng, &mut c, 3);
    let w = undef_word(rng);
    c.insns.push(raw(w, format!(".inst {w:#010x}")));
    plain(c)
}

/// `mmuldst`: a load or store through the MMU test pages.
fn gen_mmuldst(rng: &mut Rng) -> SysCase {
    let el0 = rng.bool();
    let mut c = new_case(rng, el0 as u64);
    random_mem(rng, &mut c);
    // A page (or the block) of the test region, an unmapped L1 slot, or a
    // VA beyond the 39-bit range; accesses stay in its first 64 bytes.
    let page = match rng.below(9) {
        0..=5 => TEST_VA + 0x1000 * rng.below(5),
        6 => TEST_BLOCK_VA,
        7 => 0x2_0000_0000,
        _ => 0x80_0000_0000,
    };
    let [rn, rt, rt2, rm, rs] = regs::<5>(rng);
    set(&mut c, rt, rng.val64());
    set(&mut c, rt2, rng.val64());
    let window = |rng: &mut Rng, size: u64, align: u64| -> u64 {
        let a = rng.below(SANDBOX_LEN as u64 - size + 1);
        page + if rng.bool() { a & !(align - 1) } else { a }
    };
    match rng.below(10) {
        0..=3 => {
            let kind = rng.pick(&LdSt::ALL);
            let size = 1u64 << kind.size_log2();
            let va = window(rng, size, size);
            let simm9 = rng.range(-256, 255) as i16;
            let (addr, base) = match rng.below(4) {
                0 => {
                    let imm12 = rng.below(16) as u16;
                    (Addr::Unsigned(imm12), va.wrapping_sub((imm12 as u64) << kind.size_log2()))
                }
                1 => (Addr::Pre(simm9), va.wrapping_sub(simm9 as i64 as u64)),
                2 => (Addr::Post(simm9), va),
                _ => (Addr::Unscaled(simm9), va.wrapping_sub(simm9 as i64 as u64)),
            };
            set(&mut c, rn, base);
            c.insns.push(Insn::LdStImm { kind, addr, rn, rt });
            SysCase { case: c, va: Some(page) }
        }
        4 => {
            let kind = rng.pick(&LdSt::ALL);
            let size = 1u64 << kind.size_log2();
            let va = window(rng, size, size);
            let ext = rng.pick(&[Extend::Uxtw, Extend::Uxtx, Extend::Sxtw, Extend::Sxtx]);
            let s = rng.bool();
            let idx = rng.below(64);
            let off = if s { idx << kind.size_log2() } else { idx };
            set(&mut c, rm, idx);
            set(&mut c, rn, va.wrapping_sub(off));
            c.insns.push(Insn::LdStReg { kind, rm, ext, s, rn, rt });
            SysCase { case: c, va: Some(page) }
        }
        5 | 6 => {
            let np = rng.chance(1, 3);
            let kind = if np { rng.pick(&[Pair::Stpw, Pair::Ldpw, Pair::Stpx, Pair::Ldpx]) } else { rng.pick(&Pair::ALL) };
            let elem = kind.elem() as u64;
            let va = window(rng, 2 * elem, elem);
            let imm7 = rng.range(-8, 8) as i8;
            let off = (imm7 as i64 * elem as i64) as u64;
            let rt2 = if kind.is_store() || rt2 != rt { rt2 } else { rs };
            if np {
                set(&mut c, rn, va.wrapping_sub(off));
                let x = elem == 8;
                let enc = (if x { 2u32 } else { 0 }) << 30
                    | 0b101 << 27
                    | (!kind.is_store() as u32) << 22
                    | ((imm7 as u32) & 0x7f) << 15
                    | (rt2 as u32) << 10
                    | (rn as u32) << 5
                    | rt as u32;
                let r = |n: u8| format!("{}{n}", if x { 'x' } else { 'w' });
                let m = if kind.is_store() { "stnp" } else { "ldnp" };
                c.insns.push(raw(enc, format!("{m} {}, {}, [x{rn}, #{}]", r(rt), r(rt2), off as i64)));
            } else {
                let (addr, base) = match rng.below(3) {
                    0 => (PairAddr::Offset(imm7), va.wrapping_sub(off)),
                    1 => (PairAddr::Pre(imm7), va.wrapping_sub(off)),
                    _ => (PairAddr::Post(imm7), va),
                };
                set(&mut c, rn, base);
                c.insns.push(Insn::LdStPair { kind, addr, rt2, rn, rt });
            }
            SysCase { case: c, va: Some(page) }
        }
        7 => {
            let size = rng.below(4) as u32;
            let bytes = 1u64 << size;
            let va = if rng.chance(1, 4) && size > 0 { window(rng, bytes, 1) | 1 } else { window(rng, bytes, bytes) & !(bytes - 1) };
            set(&mut c, rn, va);
            c.insns.push(if rng.bool() { ldar(size, rt, rn) } else { stlr(size, rt, rn) });
            SysCase { case: c, va: Some(page) }
        }
        _ => {
            let size = rng.below(4) as u32;
            let bytes = 1u64 << size;
            let va = if rng.chance(1, 4) && size > 0 { window(rng, bytes, 1) | 1 } else { window(rng, bytes, bytes) & !(bytes - 1) };
            set(&mut c, rn, va);
            set(&mut c, rs, rng.val64());
            let (acq, rel) = (rng.bool(), rng.bool());
            if rng.bool() {
                c.insns.push(ldxr(size, acq, rt, rn));
            } else {
                c.insns.extend([ldxr(size, acq, rt, rn), stxr(size, rel, rs, rt2, rn)]);
            }
            SysCase { case: c, va: Some(page) }
        }
    }
}
