//! The QEMU runner: a bare-metal image for `qemu-system-aarch64 -M virt
//! -cpu cortex-a53` that runs test cases at EL1 (or EL0) with the MMU on,
//! and writes the frames back over semihosting.
//!
//! The image is one assembly file, assembled with `llvm-mc` to an ELF
//! object without relocations (every address is a constant chosen here) and
//! flattened with `llvm-objcopy -O binary`. QEMU loads it with `-device
//! loader` at [`IMG`] and starts the CPU there at EL1 (the virt board
//! implements neither EL2 nor EL3 by default).
//!
//! # Memory map (VA = PA except where noted)
//!
//! | address | contents | stage-1 attributes |
//! |---|---|---|
//! | `IMG` (0x4020_0000) | entry, vectors (`VBAR`), landing pads, harness, case stubs | 2 MiB block, Normal, AP=11 (RO at EL1 and EL0), executable at both |
//! | `DATA` (0x4040_0000) | globals, semihosting block, translation tables | 2 MiB blocks, Normal, AP=01, PXN, UXN |
//! | `FRAMES` (0x4050_0000) | the frames (`.incbin`) | as `DATA` |
//! | `SANDBOX` (VA 0x8_0000_0000) | the memory sandbox, PA [`SANDBOX_PA`] | 2 MiB block, Normal, AP=01, PXN, UXN |
//! | `TEST_VA` (VA 0x1_0000_0000) | MMU test pages, all aliasing `SANDBOX_PA` | see [`test_pages`] |
//!
//! Translation uses pt-os's configuration: 4 KiB granule, T0SZ=25 (39-bit
//! VA, walks start at level 1), TCR_EL1 and MAIR_EL1 as in pt-os's `mmu.rs`,
//! block and page descriptors with AP/UXN/PXN. SCTLR_EL1 is pt-os's value
//! plus UMA (so the EL0 landing pad may read DAIF). CPACR_EL1.FPEN = 0b11,
//! so SIMD&FP instructions do not trap.
//!
//! # Case stubs
//!
//! ```text
//! stub:  bl   h_pre          // SP_EL1 = SP_EL0 := frame; sandbox, system registers, X0..X29
//!        b    next           // resume point after an exception or landing
//!        ldr  x30, [sp, #240]
//!        [eret]              // mode 1: drop to EL0 at the next instruction
//!        [ldr qt, [sp, #F_Q1]; ldr qt2, [sp, #F_Q2]]   // `fppair` cases
//!        <test instructions>
//!        [str qt, [sp, #P_Q1]; str qt2, [sp, #P_Q2]]   // `fppair` cases
//!        [b   el0_land]      // mode 1: dump at EL0
//!        str  x30, [sp, #P_X+240]   // mode 0
//!        bl   h_post                // mode 0
//! next:
//! ```
//!
//! Every exception vector saves X0/X1 to scratch slots of the frame and
//! jumps to a common handler that dumps the full state, including ESR_EL1,
//! FAR_EL1, ELR_EL1, SPSR_EL1 and the vector offset, then resumes at the
//! stub's `b next`. An `svc #0xffff` from the EL0 landing pad is the
//! harness's own trap back to EL1 and is recognised by its syndrome.
//!
//! Register conventions: SP (SP_EL1 and SP_EL0) is the harness anchor and
//! must not be used by the test instructions; X18 is kept reserved as in the
//! native runner so the same vectors replay unchanged.

use crate::cases::Case;
use crate::frame::*;
use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const IMG: u64 = 0x4020_0000;
pub const VBAR: u64 = IMG + 0x800;
pub const EL0_LAND: u64 = IMG + 0x1000;
pub const EL1_LAND: u64 = IMG + 0x1200;
const HARNESS: u64 = IMG + 0x1400;
const STUBS: u64 = IMG + 0x4000;
pub const DATA: u64 = 0x4040_0000;
const G_CUR: u64 = DATA;
const G_RESUME: u64 = DATA + 8;
const G_SEMI: u64 = DATA + 0x40;
const G_NAME: u64 = DATA + 0x80;
pub const L1: u64 = DATA + 0x1000;
pub const L2_RAM: u64 = DATA + 0x2000;
pub const L2_SB: u64 = DATA + 0x3000;
pub const L2_TEST: u64 = DATA + 0x4000;
pub const L3_TEST: u64 = DATA + 0x5000;
pub const L2_SLED: u64 = DATA + 0x6000;
pub const FRAMES: u64 = 0x4050_0000;
pub const SANDBOX_PA: u64 = 0x4800_0000;
/// Base of the MMU test region: L1 index 4 -> L2_TEST.
pub const TEST_VA: u64 = 0x1_0000_0000;
/// The probe region (`F_MODE` 2, see [`program`]): a 2 MiB block at L1
/// index 6, EL1 read/write/execute (AP=00, UXN), filled with `brk #0` at
/// boot. The rest of L1 index 6 and L1 index 5 are unmapped.
pub const SLED_VA: u64 = 0x1_8000_0000;
pub const SLED_PA: u64 = 0x4a00_0000;
pub const SLED_LEN: u64 = 0x20_0000;
/// Where a probe's instruction is placed: the middle of the region, so
/// branches and literal loads within +-1 MiB land in it.
pub const PROBE_PC: u64 = SLED_VA + 0x10_0000;
/// `brk #0`, the filler of the probe region.
pub const BRK0: u32 = 0xd420_0000;
const RAM_MB: u64 = 256;

// Descriptor bits (as in pt-os's mmu.rs).
const VALID_BLOCK: u64 = 0b01;
const VALID_TABLE: u64 = 0b11;
const VALID_PAGE: u64 = 0b11;
const ATTR_DEVICE: u64 = 0 << 2;
const ATTR_NORMAL: u64 = 1 << 2;
const SH_INNER: u64 = 0b11 << 8;
const AF: u64 = 1 << 10;
const NG: u64 = 1 << 11;
const PXN: u64 = 1 << 53;
const UXN: u64 = 1 << 54;
const fn ap(v: u64) -> u64 {
    v << 6
}

/// pt-os's MAIR_EL1 and TCR_EL1 (`src/arch/mmu.rs`).
pub const MAIR: u64 = 0x0000_ff00;
pub const TCR: u64 = 25 | (1 << 8) | (1 << 10) | (3 << 12) | (1 << 23) | (2 << 30);
/// pt-os's SCTLR_EL1 with the MMU on, plus UMA (bit 9).
pub const SCTLR: u64 = 0x30D0_0800 | (1 << 12) | (1 << 2) | 1 | (1 << 9);

/// The MMU test pages: (VA, L3 descriptor) for the level-3 pages, all
/// mapping the sandbox's physical page.
pub fn test_pages() -> [(u64, u64); 5] {
    let normal = ATTR_NORMAL | SH_INNER;
    [
        // 0: kernel data page (EL1 RW, no EL0 access, UXN), like pt-os's kernel map.
        (TEST_VA, SANDBOX_PA | VALID_PAGE | normal | AF | ap(0b00) | UXN),
        // 1: user data page (RW at EL0 and EL1), nG, PXN, UXN.
        (TEST_VA + 0x1000, SANDBOX_PA | VALID_PAGE | normal | AF | ap(0b01) | NG | PXN | UXN),
        // 2: user read-only page (RO at both), nG, PXN, EL0-executable.
        (TEST_VA + 0x2000, SANDBOX_PA | VALID_PAGE | normal | AF | ap(0b11) | NG | PXN),
        // 3: invalid.
        (TEST_VA + 0x3000, 0),
        // 4: user data page with the access flag clear.
        (TEST_VA + 0x4000, SANDBOX_PA | VALID_PAGE | normal | ap(0b01) | NG | PXN | UXN),
    ]
}

/// The level-2 block of the MMU test region: 2 MiB at TEST_VA + 2 MiB,
/// read-only at EL1, no EL0 access.
pub const TEST_BLOCK_VA: u64 = TEST_VA + 0x20_0000;
pub fn test_block() -> u64 {
    SANDBOX_PA | VALID_BLOCK | ATTR_NORMAL | SH_INNER | AF | ap(0b10) | PXN | UXN
}

/// All translation-table entries of the image: (physical address, value).
pub fn table_entries() -> Vec<(u64, u64)> {
    let normal = ATTR_NORMAL | SH_INNER | AF;
    let mut t = vec![
        (L1, VALID_BLOCK | ATTR_DEVICE | AF | PXN | UXN), // 0..1 GiB: devices
        (L1 + 8, L2_RAM | VALID_TABLE),
        (L1 + 8 * 4, L2_TEST | VALID_TABLE),
        (L1 + 8 * 32, L2_SB | VALID_TABLE),
        (L2_RAM, 0x4000_0000 | VALID_BLOCK | normal | UXN),
        (L2_RAM + 8, IMG | VALID_BLOCK | normal | ap(0b11)),
        (L2_SB, SANDBOX_PA | VALID_BLOCK | normal | ap(0b01) | PXN | UXN),
        (L2_TEST, L3_TEST | VALID_TABLE),
        (L2_TEST + 8, test_block()),
        (L1 + 8 * 6, L2_SLED | VALID_TABLE),
        (L2_SLED, SLED_PA | VALID_BLOCK | normal | ap(0b00) | UXN),
    ];
    for k in 2..(RAM_MB / 2) {
        t.push((L2_RAM + 8 * k, (0x4000_0000 + (k << 21)) | VALID_BLOCK | normal | ap(0b01) | PXN | UXN));
    }
    for (i, (_, d)) in test_pages().iter().enumerate() {
        if *d != 0 {
            t.push((L3_TEST + 8 * i as u64, *d));
        }
    }
    t
}

/// The descriptors a stage-1 walk of `va` reads, as (PA, value), stopping
/// at the first block, page or invalid entry. `None` if the VA is outside
/// the 39-bit TTBR0 range.
pub fn walk(va: u64) -> Option<Vec<(u64, u64)>> {
    if va >> 39 != 0 {
        return None;
    }
    let tables = table_entries();
    let read = |pa: u64| tables.iter().find(|(a, _)| *a == pa).map(|(_, v)| *v).unwrap_or(0);
    let mut out = vec![];
    let mut table = L1;
    for level in 1..=3 {
        let idx = (va >> (39 - 9 * level)) & 0x1ff;
        let pa = table + 8 * idx;
        let d = read(pa);
        out.push((pa, d));
        if d & 1 == 0 || level == 3 || d & 2 == 0 {
            break;
        }
        table = d & 0x0000_ffff_ffff_f000;
    }
    Some(out)
}

fn movx(s: &mut String, r: &str, v: u64) {
    let _ = writeln!(s, "    movz {r}, #{:#x}", v & 0xffff);
    for hw in 1..4 {
        let part = (v >> (16 * hw)) & 0xffff;
        if part != 0 {
            let _ = writeln!(s, "    movk {r}, #{part:#x}, lsl #{}", 16 * hw);
        }
    }
}

fn org(s: &mut String, addr: u64) {
    let _ = writeln!(s, "    .org {:#x}", addr - IMG);
}

/// Read back the configuration registers into P_CONFIG (via x0).
fn dump_config(s: &mut String) {
    for (k, r) in ["vbar_el1", "sctlr_el1", "tcr_el1", "mair_el1", "ttbr0_el1"].iter().enumerate() {
        let _ = writeln!(s, "    mrs x0, {r}\n    str x0, [sp, #{}]", P_CONFIG + 8 * k);
    }
}

/// Copy the sandbox into the post area (via x10..x12).
fn dump_sandbox(s: &mut String) {
    movx(s, "x10", SANDBOX);
    for k in (0..SANDBOX_LEN).step_by(16) {
        let _ = writeln!(
            s,
            "    ldp x11, x12, [x10, #{k}]\n    str x11, [sp, #{}]\n    str x12, [sp, #{}]",
            P_MEM + k,
            P_MEM + k + 8
        );
    }
}

/// The image's assembly source for `cases`, reading frames from `frames`.
pub fn program(cases: &[Case], frames: &Path) -> String {
    let mut s = String::new();
    let n = cases.len();
    let _ = writeln!(s, "// Generated by basalt-arm64 (QEMU runner): {n} cases.\n    .text\n    b start");

    // Exception vectors: 16 entries of 0x80 bytes.
    org(&mut s, VBAR);
    for k in 0..16u64 {
        let _ = writeln!(
            s,
            "    .p2align 7\n    str x0, [sp, #{S_X0}]\n    str x1, [sp, #{S_X1}]\n    mrs x0, nzcv\n    \
             str x0, [sp, #{S_NZCV}]\n    mov x1, #{:#x}\n    b exc_common",
            k * 0x80
        );
    }

    // EL0 landing pad: dump at EL0 (SP_EL0 = frame), then trap back.
    org(&mut s, EL0_LAND);
    s.push_str("el0_land:\n");
    for r in 0..31 {
        let _ = writeln!(s, "    str x{r}, [sp, #{}]", P_X + 8 * r);
    }
    let _ = writeln!(
        s,
        "    mrs x0, nzcv\n    str x0, [sp, #{P_NZCV}]\n    mrs x0, daif\n    str x0, [sp, #{P_DAIF}]\n    svc #0xffff"
    );

    // EL1 landing pad (eret to EL1h or EL1t; both SPs point at the frame).
    org(&mut s, EL1_LAND);
    s.push_str("el1_land:\n");
    for r in 0..31 {
        let _ = writeln!(s, "    str x{r}, [sp, #{}]", P_X + 8 * r);
    }
    let _ = writeln!(
        s,
        "    mrs x0, nzcv\n    str x0, [sp, #{P_NZCV}]\n    mrs x0, daif\n    str x0, [sp, #{P_DAIF}]\n\
    mrs x0, tpidr_el1\n    str x0, [sp, #{P_TPIDR}]\n    mrs x0, elr_el1\n    str x0, [sp, #{P_ELR}]\n\
    mrs x0, spsr_el1\n    str x0, [sp, #{P_SPSR}]\n    mrs x0, CurrentEL\n    lsr x0, x0, #2\n    str x0, [sp, #{P_EL}]\n\
    mrs x0, spsel\n    str x0, [sp, #{P_SPSEL}]\n    msr spsel, #1\n    mov x0, #{STATUS_EL1_LAND}\n    str x0, [sp, #{P_STATUS}]"
    );
    movx(&mut s, "x0", EL1_LAND);
    let _ = writeln!(s, "    str x0, [sp, #{P_PC}]");
    dump_config(&mut s);
    dump_sandbox(&mut s);
    s.push_str("    b resume\n");

    // Harness code.
    org(&mut s, HARNESS);
    s.push_str("start:\n");
    // The probe region: `brk #0` everywhere (MMU off: physical addresses).
    movx(&mut s, "x0", SLED_PA);
    movx(&mut s, "x1", SLED_PA + SLED_LEN);
    movx(&mut s, "x2", BRK0 as u64);
    s.push_str("1:  str w2, [x0], #4\n    cmp x0, x1\n    b.ne 1b\n");
    movx(&mut s, "x0", VBAR);
    s.push_str("    msr vbar_el1, x0\n");
    movx(&mut s, "x0", MAIR);
    s.push_str("    msr mair_el1, x0\n");
    movx(&mut s, "x0", TCR);
    s.push_str("    msr tcr_el1, x0\n");
    movx(&mut s, "x0", L1);
    s.push_str("    msr ttbr0_el1, x0\n    dsb sy\n    tlbi vmalle1\n    ic iallu\n    dsb sy\n    isb\n");
    movx(&mut s, "x0", SCTLR);
    s.push_str("    msr sctlr_el1, x0\n    isb\n");
    // SIMD&FP at EL1 and EL0 (CPACR_EL1.FPEN = 0b11), for the `fppair` cases.
    s.push_str("    mov x0, #0x300000\n    msr cpacr_el1, x0\n    isb\n");
    movx(&mut s, "x0", FRAMES);
    movx(&mut s, "x1", G_CUR);
    s.push_str("    str x0, [x1]\n    b stubs\n\n");

    // h_pre
    // SEVL: the event register is set when the case starts, so a WFE
    // completes at once (as in the model, which does not model it).
    s.push_str("h_pre:\n    msr spsel, #1\n    sevl\n");
    movx(&mut s, "x9", G_CUR);
    s.push_str("    ldr x9, [x9]\n    mov sp, x9\n    msr sp_el0, x9\n");
    movx(&mut s, "x10", G_RESUME);
    s.push_str("    str x30, [x10]\n");
    movx(&mut s, "x10", SANDBOX);
    for k in (0..SANDBOX_LEN).step_by(16) {
        let _ = writeln!(s, "    ldp x11, x12, [sp, #{}]\n    stp x11, x12, [x10, #{k}]", F_MEM + k);
    }
    let _ = writeln!(
        s,
        "    clrex\n    ldr x0, [sp, #{F_TPIDR}]\n    msr tpidr_el1, x0\n    ldr x0, [sp, #{F_MODE}]\n    cbnz x0, 1f\n\
    add x1, x30, #8\n    ldr x2, [sp, #{F_PC0ADJ}]\n    add x1, x1, x2\n    str x1, [sp, #{P_PC0}]\n\
    ldr x0, [sp, #{F_ELR}]\n    msr elr_el1, x0\n    ldr x0, [sp, #{F_SPSR}]\n    msr spsr_el1, x0\n\
    ldr x0, [sp, #{F_DAIF}]\n    msr daif, x0\n    b 2f\n\
1:  cmp x0, #2\n    b.eq 3f\n    add x1, x30, #12\n    str x1, [sp, #{P_PC0}]\n    msr elr_el1, x1\n    ldr x0, [sp, #{F_SPSR}]\n    msr spsr_el1, x0\n    b 2f\n\
3:  ldr w1, [sp, #{F_PROBE}]"
    );
    // A probe: its word at PROBE_PC, then `eret` there with F_SPSR (EL1t
    // or EL1h, the case's NZCV and DAIF).
    movx(&mut s, "x2", PROBE_PC);
    let _ = writeln!(
        s,
        "    str w1, [x2]\n    dc cvau, x2\n    dsb ish\n    ic ivau, x2\n    dsb ish\n    isb\n    str x2, [sp, #{P_PC0}]\n\
    msr elr_el1, x2\n    ldr x0, [sp, #{F_SPSR}]\n    msr spsr_el1, x0\n\
2:  ldr x0, [sp, #{F_NZCV}]\n    msr nzcv, x0"
    );
    for r in (0..30).step_by(2) {
        let _ = writeln!(s, "    ldp x{r}, x{}, [sp, #{}]", r + 1, F_X + 8 * r);
    }
    // Return past the stub's `b next`.
    s.push_str("    add x30, x30, #4\n    ret\n\n");

    // h_post (mode 0, normal completion)
    s.push_str("h_post:\n");
    for r in 0..30 {
        let _ = writeln!(s, "    str x{r}, [sp, #{}]", P_X + 8 * r);
    }
    let _ = writeln!(
        s,
        "    mrs x0, nzcv\n    str x0, [sp, #{P_NZCV}]\n    mrs x0, daif\n    str x0, [sp, #{P_DAIF}]\n\
    mrs x0, tpidr_el1\n    str x0, [sp, #{P_TPIDR}]\n    mrs x0, elr_el1\n    str x0, [sp, #{P_ELR}]\n\
    mrs x0, spsr_el1\n    str x0, [sp, #{P_SPSR}]\n    mrs x0, CurrentEL\n    lsr x0, x0, #2\n    str x0, [sp, #{P_EL}]\n\
    mrs x0, spsel\n    str x0, [sp, #{P_SPSEL}]\n    mov x0, #{STATUS_DONE}\n    str x0, [sp, #{P_STATUS}]"
    );
    dump_config(&mut s);
    dump_sandbox(&mut s);
    let _ = writeln!(s, "    add x9, sp, #{FRAME}");
    movx(&mut s, "x10", G_CUR);
    s.push_str("    str x9, [x10]\n    ret\n\n");

    // Common exception handler. x1 = vector offset; x0, x1, NZCV saved.
    // x2 is saved before it is used to recognise the landing pad's trap.
    let _ = writeln!(s, "exc_common:\n    str x2, [sp, #{}]\n    mrs x0, esr_el1", P_X + 16);
    movx(&mut s, "x2", 0x5600_ffff);
    let _ = writeln!(
        s,
        "    cmp x0, x2\n    b.eq el0_mark\n    ldr x0, [sp, #{S_X0}]\n    str x0, [sp, #{}]\n    ldr x0, [sp, #{S_X1}]\n    str x0, [sp, #{}]",
        P_X,
        P_X + 8
    );
    for r in 3..31 {
        let _ = writeln!(s, "    str x{r}, [sp, #{}]", P_X + 8 * r);
    }
    let _ = writeln!(
        s,
        "    ldr x0, [sp, #{S_NZCV}]\n    str x0, [sp, #{P_NZCV}]\n    mrs x0, daif\n    str x0, [sp, #{P_DAIF}]\n\
    mrs x0, tpidr_el1\n    str x0, [sp, #{P_TPIDR}]\n    mrs x0, elr_el1\n    str x0, [sp, #{P_ELR}]\n\
    mrs x0, spsr_el1\n    str x0, [sp, #{P_SPSR}]\n    mrs x0, esr_el1\n    str x0, [sp, #{P_ESR}]\n\
    mrs x0, far_el1\n    str x0, [sp, #{P_FAR}]\n    mrs x0, CurrentEL\n    lsr x0, x0, #2\n    str x0, [sp, #{P_EL}]\n\
    mrs x0, spsel\n    str x0, [sp, #{P_SPSEL}]\n    mov x0, #{STATUS_EXC}\n    str x0, [sp, #{P_STATUS}]"
    );
    movx(&mut s, "x0", VBAR);
    let _ = writeln!(s, "    add x0, x0, x1\n    str x0, [sp, #{P_PC}]");
    dump_config(&mut s);
    dump_sandbox(&mut s);
    s.push_str("    b resume\n\n");

    // The EL0 landing pad's trap: X, NZCV and DAIF are already dumped.
    let _ = writeln!(
        s,
        "el0_mark:\n    mrs x0, spsr_el1\n    str x0, [sp, #{P_MARK_SPSR}]\n    mrs x0, tpidr_el1\n    str x0, [sp, #{P_TPIDR}]\n\
    mov x0, #{STATUS_EL0_LAND}\n    str x0, [sp, #{P_STATUS}]\n    str xzr, [sp, #{P_EL}]\n    str xzr, [sp, #{P_SPSEL}]"
    );
    movx(&mut s, "x0", EL0_LAND);
    let _ = writeln!(s, "    str x0, [sp, #{P_PC}]");
    dump_config(&mut s);
    dump_sandbox(&mut s);
    s.push_str("    b resume\n\n");

    // resume: next frame, back to the stub's `b next`.
    let _ = writeln!(s, "resume:\n    add x9, sp, #{FRAME}");
    movx(&mut s, "x10", G_CUR);
    s.push_str("    str x9, [x10]\n");
    movx(&mut s, "x10", G_RESUME);
    s.push_str("    ldr x10, [x10]\n    br x10\n\n");

    // finish: write the frames to out.bin over semihosting and exit.
    s.push_str("finish:\n");
    movx(&mut s, "x1", G_SEMI);
    movx(&mut s, "x2", G_NAME);
    s.push_str(
        "    str x2, [x1]\n    mov x2, #5\n    str x2, [x1, #8]\n    mov x2, #7\n    str x2, [x1, #16]\n\
    mov w0, #1\n    hlt #0xf000\n    str x0, [x1]\n",
    );
    movx(&mut s, "x2", FRAMES);
    s.push_str("    str x2, [x1, #8]\n");
    movx(&mut s, "x2", (n * FRAME) as u64);
    s.push_str("    str x2, [x1, #16]\n    mov w0, #5\n    hlt #0xf000\n    mov x3, x0\n");
    s.push_str("    ldr x2, [x1]\n    str x2, [x1]\n    mov w0, #2\n    hlt #0xf000\n");
    movx(&mut s, "x2", 0x20026);
    s.push_str("    str x2, [x1]\n    str x3, [x1, #8]\n    mov w0, #0x18\n    hlt #0xf000\n    b .\n\n");

    // Case stubs.
    org(&mut s, STUBS);
    s.push_str("stubs:\n");
    for (i, c) in cases.iter().enumerate() {
        let mode = c.frame.get(F_MODE);
        let q = c.frame.get(F_QREGS);
        let (t, t2) = (q & 31, (q >> 8) & 31);
        let _ = writeln!(s, "// case {i}\n    bl h_pre\n    b 9f\n    ldr x30, [sp, #240]");
        if mode == 2 {
            // A probe runs at PROBE_PC and always ends in an exception.
            s.push_str("    eret\n9:\n");
            continue;
        }
        if mode == 1 {
            s.push_str("    eret\n");
        }
        if q >> 16 & 1 == 1 {
            let _ = writeln!(s, "    ldr q{t}, [sp, #{F_Q1}]\n    ldr q{t2}, [sp, #{F_Q2}]");
        }
        for insn in &c.insns {
            let _ = writeln!(s, "    .inst {:#010x} // {}", insn.encode(), insn.text());
        }
        if q >> 16 & 1 == 1 {
            let _ = writeln!(s, "    str q{t}, [sp, #{P_Q1}]\n    str q{t2}, [sp, #{P_Q2}]");
        }
        if mode == 1 {
            s.push_str("    b el0_land\n");
        } else {
            let _ = writeln!(s, "    str x30, [sp, #{}]\n    bl h_post", P_X + 240);
        }
        s.push_str("9:\n");
    }
    s.push_str("    b finish\n");

    // Data.
    org(&mut s, DATA);
    s.push_str("    .quad 0, 0\n");
    org(&mut s, G_NAME);
    s.push_str("    .asciz \"out.bin\"\n");
    let mut tables = table_entries();
    tables.sort();
    for (a, v) in tables {
        org(&mut s, a);
        let _ = writeln!(s, "    .quad {v:#x}");
    }
    org(&mut s, FRAMES);
    let _ = writeln!(s, "    .incbin \"{}\"", frames.display());
    s
}

/// `qemu-<version>-cortex-a53`.
pub fn source_tag() -> String {
    let v = crate::tools::find("qemu-system-aarch64")
        .and_then(|q| Command::new(q).arg("--version").output().ok())
        .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
        .and_then(|t| t.split_whitespace().nth(3).map(str::to_string))
        .unwrap_or_else(|| "unknown".into());
    format!("qemu-{v}-cortex-a53")
}

/// Whether QEMU and the LLVM tools are available.
pub fn available() -> bool {
    ["qemu-system-aarch64", "llvm-mc", "llvm-objcopy"].iter().all(|t| crate::tools::find(t).is_some())
}

/// Run `cases` (frames with F_MODE set) in one QEMU process.
pub fn run(cases: &[Case]) -> Result<Vec<Frame>, String> {
    let tool = |n: &str| crate::tools::find(n).ok_or_else(|| format!("{n} not found"));
    let (qemu, mc, objcopy) = (tool("qemu-system-aarch64")?, tool("llvm-mc")?, tool("llvm-objcopy")?);
    let dir = crate::native::scratch_dir("qemu")?;
    let frames = dir.join("frames.bin");
    let mut bin = Vec::with_capacity(cases.len() * FRAME);
    for c in cases {
        bin.extend_from_slice(&c.frame.0);
    }
    std::fs::write(&frames, &bin).map_err(|e| e.to_string())?;
    let src = dir.join("image.s");
    std::fs::write(&src, program(cases, &frames)).map_err(|e| e.to_string())?;
    let obj = dir.join("image.o");
    let o = Command::new(&mc)
        .args(["-triple=aarch64", "-mattr=+v8a,+fp-armv8", "-filetype=obj", "-o"])
        .arg(&obj)
        .arg(&src)
        .output()
        .map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err(format!("llvm-mc failed:\n{}", String::from_utf8_lossy(&o.stderr)));
    }
    let img = dir.join("image.bin");
    let o = Command::new(&objcopy).args(["-O", "binary"]).arg(&obj).arg(&img).output().map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err(format!("llvm-objcopy failed:\n{}", String::from_utf8_lossy(&o.stderr)));
    }
    let mut child = Command::new(&qemu)
        .current_dir(&dir)
        .args(["-M", "virt", "-cpu", "cortex-a53", "-m", &format!("{RAM_MB}M"), "-display", "none"])
        .args(["-monitor", "none", "-serial", "none", "-semihosting-config", "enable=on,target=native"])
        .arg("-device")
        .arg(format!("loader,file={},addr={IMG:#x},cpu-num=0", img.display()))
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawning QEMU: {e}"))?;
    let deadline = Instant::now() + Duration::from_secs(60 + cases.len() as u64 / 100);
    let status = loop {
        if let Some(st) = child.try_wait().map_err(|e| e.to_string())? {
            break st;
        }
        if Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("QEMU timed out (harness hang?); kept {}", dir.display()));
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    if !status.success() {
        let mut err = String::new();
        if let Some(mut e) = child.stderr.take() {
            use std::io::Read;
            let _ = e.read_to_string(&mut err);
        }
        return Err(format!("QEMU exited with {status}: {err}; kept {}", dir.display()));
    }
    let out = std::fs::read(dir.join("out.bin")).map_err(|e| format!("reading out.bin: {e}"))?;
    if out.len() != cases.len() * FRAME {
        return Err(format!("QEMU wrote {} bytes, expected {}", out.len(), cases.len() * FRAME));
    }
    if std::env::var_os("ARM64_KEEP").is_none() {
        let _ = std::fs::remove_dir_all(&dir);
    } else {
        eprintln!("kept {}", dir.display());
    }
    Ok(out.chunks(FRAME).map(|f| Frame(f.to_vec())).collect())
}

/// Run integer cases at EL1 (DAIF masked).
pub fn run_int(cases: &[Case]) -> Result<Vec<Frame>, String> {
    let mut cs = cases.to_vec();
    for c in &mut cs {
        c.frame.set(F_MODE, 0);
        c.frame.set(F_DAIF, 0xf << 6);
    }
    let mut out = vec![];
    for chunk in cs.chunks(4096) {
        out.extend(run(chunk)?);
    }
    Ok(out)
}
