"""Generate `ptos-spec/PtOs/BootSteps.lean`: the straight-line parts of
pt-os's boot path (`_start` to the `BOOT_L3` loop, the end of the loop
through `__pt_cpu_setup` to the `.bss` loop, and the `.bss` loop's exit to
`boot_primary`), one lemma per instruction, on the extracted words.

Usage (from the repository root):

    python3 ptos-spec/tools/gen_boot_steps.py ptos-spec/PtOs/BootSteps.lean

The generator decodes the words it steps through and tracks the known
registers concretely; every fact it emits (the decoding, each value, each
flag, each branch) is checked by Basalt (`rfl` or `decide`), so a wrong
guess here only makes the file fail to check.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
M64 = (1 << 64) - 1


def words(name):
    text = open(os.path.join(ROOT, "PtOs", "Generated", name + ".lean")).read()
    return [int(x, 16) for x in re.findall(r"(?m)^  0x([0-9a-f]{8})", text)]


CODE = {}
for name, base in [("PtStart", 0x40080000), ("PtElToEl1", 0x40080134), ("PtCpuSetup", 0x400801E0)]:
    for k, w in enumerate(words(name)):
        CODE[base + 4 * k] = w
SETUP = 0x400801E0


def sext(x, bits):
    return x - (1 << bits) if x >> (bits - 1) & 1 else x


def bv(x):
    return f"0x{x & M64:x}"


def ror(x, r, n):
    r %= n
    return ((x >> r) | (x << (n - r))) & ((1 << n) - 1)


def decode_bit_masks(N, imms, immr):
    """`DecodeBitMasks` (immediate = false irrelevant here): (wmask, tmask)
    at 64 bits."""
    v = (N << 6) | (~imms & 0x3F)
    length = v.bit_length() - 1
    levels = (1 << length) - 1
    S, R = imms & levels, immr & levels
    diff = (S - R) & levels
    esize = 1 << length
    welem = (1 << (S + 1)) - 1
    telem = (1 << (diff + 1)) - 1
    wm = ror(welem, R, esize)
    rep = lambda e: sum(e << (i * esize) for i in range(64 // esize))  # noqa: E731
    return rep(wm), rep(telem)


SYSNAME = {
    (3, 0, 0, 0, 5): "MPIDR",
    (3, 0, 4, 2, 2): "CurrentEL",
    (3, 0, 1, 0, 2): "cpacr",
    (2, 0, 0, 2, 2): "mdscr",
    (3, 3, 9, 14, 0): "pmuserenr",
    (3, 3, 13, 0, 3): "tpidrro",
    (3, 0, 13, 0, 4): "tpidr1",
    (3, 3, 14, 2, 1): "cntp",
    (3, 3, 14, 3, 1): "cntv",
    (3, 0, 14, 1, 0): "cntkctl",
    (3, 0, 10, 2, 0): "mair",
    (3, 0, 2, 0, 2): "tcr",
    (3, 0, 2, 0, 0): "ttbr0",
    (3, 0, 1, 0, 0): "sctlr",
    (3, 0, 12, 0, 0): "vbar",
}


def sysfields(w):
    return ((w >> 19) & 3, (w >> 16) & 7, (w >> 12) & 15, (w >> 8) & 15, (w >> 5) & 7)


def sreg(f):
    return "sreg " + " ".join(map(str, f))


def decode(w, pc):
    """(kind, Lean `Instr`, fields) for the forms on the boot path."""
    rd, rn = w & 31, (w >> 5) & 31
    if w in (0xD503201F, 0xD503205F, 0xD5033F9F, 0xD5033FDF, 0xD508751F):
        return "nop", ".NOP", {}
    if w >> 20 == 0xD53:
        f = sysfields(w)
        return "mrs", f".MRS {rd} ({sreg(f)})", {"t": rd, "key": f}
    if w >> 20 == 0xD51:
        f = sysfields(w)
        return "msr", f".MSR_REG ({sreg(f)}) {rd}", {"t": rd, "key": f}
    if w == 0xD508871F:
        return "tlbi", ".TLBI .VMALLE1 31", {}
    if w & 0x1F000000 == 0x10000000:
        page = w >> 31
        imm = sext(((w >> 5) & 0x7FFFF) << 2 | (w >> 29) & 3, 21)
        imm = imm << 12 if page else imm
        return "adr", f".ADR {'true' if page else 'false'} {rd} ({bv(imm)})", {"d": rd, "page": page, "imm": imm}
    if w & 0xFF800000 == 0xD2800000:  # movz x
        hw, imm16 = (w >> 21) & 3, (w >> 5) & 0xFFFF
        return "movz", f".MOVE_WIDE true .Z {rd} {imm16} {16 * hw}", {"d": rd, "v": imm16 << (16 * hw)}
    if w & 0xFF800000 in (0x92000000, 0xB2000000):  # and/orr x, imm
        N, immr, imms = (w >> 22) & 1, (w >> 16) & 63, (w >> 10) & 63
        imm, _ = decode_bit_masks(N, imms, immr)
        op = ".AND" if w & 0xFF800000 == 0x92000000 else ".ORR"
        return "logImm", f".LOGICAL_IMM true {op} false {rd} {rn} ({bv(imm)})", {"d": rd, "n": rn, "op": op, "imm": imm}
    if w & 0xFFC00000 == 0xD3400000:  # ubfm x
        immr, imms = (w >> 16) & 63, (w >> 10) & 63
        wm, tm = decode_bit_masks(1, imms, immr)
        return ("ubfm", f".BITFIELD true true false {rd} {rn} {immr} {imms} {wm} {tm}",
                {"d": rd, "n": rn, "R": immr, "S": imms, "wm": wm, "tm": tm})
    if w & 0xFF000000 in (0x91000000, 0xF1000000):  # add / subs x, imm
        sh = (w >> 22) & 1
        imm = ((w >> 10) & 0xFFF) << (12 * sh)
        if w & 0xFF000000 == 0xF1000000:
            assert rd == 31
            return "cmpImm", f".ADD_SUB_IMM true true true 31 {rn} ({bv(imm)})", {"n": rn, "imm": imm}
        if rd == 31:
            assert imm == 0
            return "movToSP", f".ADD_SUB_IMM true false false 31 {rn} 0", {"n": rn}
        return "addImm", f".ADD_SUB_IMM true false false {rd} {rn} ({bv(imm)})", {"d": rd, "n": rn, "imm": imm}
    if w & 0xFF200000 in (0x8B000000, 0xEB000000):  # add / subs x, shifted
        rm, amt, st = (w >> 16) & 31, (w >> 10) & 63, (w >> 22) & 3
        assert st == 0
        if w & 0xFF200000 == 0xEB000000:
            assert rd == 31
            return "cmpShift", f".ADD_SUB_SHIFT true true true 31 {rn} {rm} .LSL {amt}", {"n": rn, "k": rm, "amt": amt}
        return "addShift", f".ADD_SUB_SHIFT true false false {rd} {rn} {rm} .LSL {amt}", {"d": rd, "n": rn, "k": rm, "amt": amt}
    if w & 0xFF200000 == 0xAA000000:  # orr x, shifted
        rm, amt = (w >> 16) & 31, (w >> 10) & 63
        assert (w >> 22) & 3 == 0
        return "logShift", f".LOGICAL_SHIFT true .ORR false false {rd} {rn} {rm} .LSL {amt}", {"d": rd, "n": rn, "k": rm, "amt": amt}
    if w & 0xFFC00000 == 0xF9000000:  # str x, [xn, #imm]
        off = ((w >> 10) & 0xFFF) << 3
        return "strImm", f".LDST .STORE 3 false 64 {rd} {rn} (.imm ({bv(off)}) false false) false", {"t": rd, "n": rn, "off": off}
    if w & 0xFFE0FC00 == 0xF8207800:  # str x, [xn, xm, lsl #3]
        rm = (w >> 16) & 31
        return "strReg", f".LDST .STORE 3 false 64 {rd} {rn} (.reg {rm} .UXTX 3) false", {"t": rd, "n": rn, "k": rm}
    if w & 0xFF000000 == 0x58000000:  # ldr x, literal
        off = sext((w >> 5) & 0x7FFFF, 19) << 2
        return "ldrLit", f".LDR_LIT 3 false {rd} ({bv(off)})", {"t": rd, "off": off}
    if w & 0xFC000000 in (0x14000000, 0x94000000):
        off = sext(w & 0x3FFFFFF, 26) << 2
        link = w & 0x80000000 != 0
        return ("bl" if link else "b"), f".B {'true' if link else 'false'} ({bv(off)})", {"off": off}
    if w & 0xFF000010 == 0x54000000:
        off = sext((w >> 5) & 0x7FFFF, 19) << 2
        return "bcond", f".B_COND {w & 15} ({bv(off)})", {"c": w & 15, "off": off}
    if w & 0xFF000000 == 0xB4000000:
        off = sext((w >> 5) & 0x7FFFF, 19) << 2
        return "cbz", f".CBZ true false {rd} ({bv(off)})", {"t": rd, "off": off}
    if w == 0xD65F03C0:
        return "ret", ".BRANCH_REG .RET 30", {}
    raise ValueError(f"{pc:#x}: {w:#010x} not handled")


def flags_sub(x, y):
    """NZCV of x - y at 64 bits."""
    r = (x - y) & M64
    n = r >> 63
    z = r == 0
    c = x >= y
    sx, sy, sr = x >> 63, y >> 63, r >> 63
    v = sx != sy and sr != sx
    return (bool(n), z, c, v)


def cond(c, f):
    n, z, cc, v = f
    r = [z, cc, n, v, cc and not z, n == v, n == v and not z, True][c >> 1]
    return (not r) if (c & 1 and c != 15) else r


def lb(b):
    return "true" if b else "false"


class Gen:
    def __init__(self, prefix, pc, regs, mem, agree, on_mem, sysw=(), tlb0=False, sp=None):
        self.prefix, self.pc = prefix, pc
        self.regs = list(regs)  # [(n, lean, int|None)], newest first
        self.mem, self.agree, self.on_mem = mem, agree, on_mem
        self.sysw = list(sysw)  # [(field-tuple, lean value)], newest first
        self.tlb0, self.sp, self.flags = tlb0, sp, None
        self.out, self.n, self.pts = [], 0, []

    def get(self, n):
        if n == 31:
            return ("0", 0)
        for d, s, v in self.regs:
            if d == n:
                return (s, v)
        raise KeyError(f"{self.pc:#x}: x{n} unknown")

    def set(self, d, s, v):
        self.regs = [(d, s, v)] + [r for r in self.regs if r[0] != d]

    def mmu_on(self):
        return any(SYSNAME[k] == "sctlr" for k, _ in self.sysw)

    def dep(self):
        return any("s0" in s for _, s, _ in self.regs)

    def pt_lean(self):
        regs = ", ".join(f"({d}, {s})" for d, s, _ in self.regs)
        sp = "Option.none" if self.sp is None else f"Option.some {bv(self.sp)}"
        fl = "Option.none" if self.flags is None else f"Option.some ⟨{', '.join(map(lb, self.flags))}⟩"
        sysw = ", ".join(f"({sreg(k)}, {s})" for k, s in self.sysw)
        return f"⟨{self.pc:#x}, [{regs}], {sp}, {fl}, [{sysw}], {lb(self.tlb0)}⟩"

    def pt_name(self, i=None):
        i = self.n if i is None else i
        return f"{self.prefix}{i}"

    def pt_ref(self, i=None):
        nm = self.pt_name(i)
        return f"({nm} s0)" if self.ptdep[i if i is not None else self.n] else nm

    def emit_pt(self):
        dep = self.dep()
        self.ptdep = getattr(self, "ptdep", {})
        self.ptdep[self.n] = dep
        arg = " (s0 : State)" if dep else ""
        self.out.append(f"def {self.pt_name()}{arg} : Pt := {self.pt_lean()}\n")

    def sysw_lean(self):
        return "[" + ", ".join(f"({sreg(k)}, {s})" for k, s in self.sysw) + "]"

    def onregs(self):
        return f"(onRegs_of (r := applySys {self.sysw_lean()} s0.sys) rfl rfl rfl)"

    def hm(self):
        return "h.mmu" if not self.sysw else f"(mmu_off h (l := {self.sysw_lean()}) rfl)"

    def fetch(self):
        if self.mmu_on():
            return f"(fetchOn h {self.agree} {self.onregs()} {self.on_mem} (N := {self.pc:#x}) rfl rfl)"
        return f"(fetchOff h {self.agree} {self.hm()} (N := {self.pc:#x}) rfl rfl)"

    def idt(self, acc, a):
        if self.mmu_on():
            return f"(idT_on {self.onregs()} {self.on_mem} (by decide) (by decide) (by decide))"
        return f"(idT_off .{acc} {self.hm()} (by decide))"

    def regis(self, n):
        return "(Or.inl ⟨rfl, rfl⟩)" if n == 31 else "(Or.inr rfl)"

    def step(self):
        pc, w = self.pc, CODE[self.pc]
        kind, instr, f = decode(w, pc)
        if self.n == 0:
            self.emit_pt()
        pre_mem = self.mem
        hd = f"(w := {w:#010x})"
        args = None
        nxt = pc + 4
        flags_keep = self.flags
        fetch = self.fetch()
        if kind == "nop":
            lemma, args = "at_nop", f"{fetch} rfl"
        elif kind == "mrs":
            name = SYSNAME[f["key"]]
            if name == "MPIDR":
                self.set(f["t"], "s0.sys.MPIDR_EL1", None)
                args = f"{fetch} rfl (by decide) read_mpidr"
                lemma = "at_mrs (v := s0.sys.MPIDR_EL1)"
            else:
                self.set(f["t"], "4", 4)
                args = f"{fetch} rfl (by decide) read_currentEL"
                lemma = "at_mrs"
        elif kind == "logImm":
            xs, x = self.get(f["n"])
            if x is None:
                assert f["op"] == ".AND" and f["imm"] == 0xFF and "MPIDR" in xs
                v = 0
                hv = "h.core0"
            else:
                v = (x & f["imm"]) if f["op"] == ".AND" else (x | f["imm"])
                hv = "(by decide)"
            self.set(f["d"], bv(v), v)
            lemma, args = "at_logImm", f"{fetch} rfl (by decide) {self.regis(f['n'])} {hv}"
        elif kind == "logShift":
            x, y = self.get(f["n"])[1], self.get(f["k"])[1]
            v = x | ((y << f["amt"]) & M64)
            self.set(f["d"], bv(v), v)
            lemma, args = "at_logShift", f"{fetch} rfl (by decide) {self.regis(f['n'])} {self.regis(f['k'])} (by decide)"
        elif kind == "ubfm":
            x = self.get(f["n"])[1]
            R, S = f["R"], f["S"]
            if S >= R:
                v = (x >> R) & ((1 << (S - R + 1)) - 1)
            else:
                raise ValueError("lsl form")
            self.set(f["d"], bv(v), v)
            lemma, args = "at_ubfm", f"{fetch} rfl (by decide) {self.regis(f['n'])} (by decide)"
        elif kind == "adr":
            base = (pc & ~0xFFF) if f["page"] else pc
            v = (base + f["imm"]) & M64
            self.set(f["d"], bv(v), v)
            lemma, args = "at_adr", f"{fetch} rfl rfl (by decide) (by decide)"
        elif kind == "movz":
            self.set(f["d"], bv(f["v"]), f["v"])
            lemma, args = "at_movz", f"{fetch} rfl (by decide) (by decide)"
        elif kind == "movToSP":
            self.sp = self.get(f["n"])[1]
            lemma, args = "at_movToSP", f"{fetch} rfl (by decide) {self.regis(f['n'])}"
        elif kind == "addImm":
            x = self.get(f["n"])[1]
            v = (x + f["imm"]) & M64
            self.set(f["d"], bv(v), v)
            lemma, args = "at_addImm", f"{fetch} rfl (by decide) (by decide) {self.regis(f['n'])} (by decide)"
        elif kind == "cmpImm":
            x = self.get(f["n"])[1]
            self.flags = flags_sub(x, f["imm"])
            lemma, args = "at_cmpImm", f"{fetch} rfl (by decide) {self.regis(f['n'])} rfl"
        elif kind == "cmpShift":
            x, y = self.get(f["n"])[1], self.get(f["k"])[1]
            self.flags = flags_sub(x, (y << f["amt"]) & M64)
            lemma, args = "at_cmpShift", f"{fetch} rfl {self.regis(f['n'])} {self.regis(f['k'])} rfl"
        elif kind == "bcond":
            taken = cond(f["c"], self.flags)
            if taken:
                nxt = (pc + f["off"]) & M64
                lemma, args = "at_bcondT", f"{fetch} rfl rfl rfl rfl (by decide)"
            else:
                lemma, args = "at_bcondF", f"{fetch} rfl rfl rfl"
        elif kind == "cbz":
            assert self.get(f["t"])[1] == 0
            nxt = (pc + f["off"]) & M64
            lemma, args = "at_cbzT", f"{fetch} rfl rfl {self.regis(f['t'])} rfl (by decide)"
        elif kind == "b":
            nxt = (pc + f["off"]) & M64
            lemma, args = "at_b", f"{fetch} rfl rfl (by decide)"
        elif kind == "bl":
            nxt = (pc + f["off"]) & M64
            self.set(30, bv(pc + 4), pc + 4)
            lemma, args = "at_bl", f"{fetch} rfl rfl (by decide)"
        elif kind == "ret":
            nxt = self.get(30)[1]
            lemma, args = "at_ret", f"{fetch} rfl {self.regis(30)}"
        elif kind == "msr":
            vs, v = self.get(f["t"])
            name = SYSNAME[f["key"]]
            if name in ("cntp", "cntv") and v != 0:
                raise ValueError("timer controls take bits 1:0; write xzr only")
            self.sysw = [(f["key"], vs if f["t"] != 31 else "0")] + self.sysw
            lemma, args = "at_msr", f"{fetch} rfl plain_{name} {self.regis(f['t'])}"
        elif kind == "tlbi":
            self.tlb0 = True
            lemma, args = "at_tlbiAll", f"{fetch} rfl"
        elif kind == "strImm":
            b, v = self.get(f["n"])[1], self.get(f["t"])
            A = (b + f["off"]) & M64
            idt = self.idt("WRITE", A)
            self.mem = self.store(A)
            lemma, args = "at_strImm", (f"{fetch} rfl (by decide) {self.regis(f['n'])} {self.regis(f['t'])} "
                                       f"(by decide) (by decide) (by decide) {idt}")
            lemma += f" (A := {A:#x})"
        elif kind == "strReg":
            b, y = self.get(f["n"])[1], self.get(f["k"])[1]
            A = (b + (y << 3)) & M64
            idt = self.idt("WRITE", A)
            self.mem = self.store(A)
            lemma, args = "at_strReg", (f"{fetch} rfl (by decide) {self.regis(f['n'])} {self.regis(f['k'])} "
                                       f"{self.regis(f['t'])} (by decide) (by decide) (by decide) {self.idt('WRITE', A)}")
            lemma += f" (A := {A:#x})"
        elif kind == "ldrLit":
            A = (pc + f["off"]) & M64
            k = (A - SETUP) // 4
            r = CODE[A] | (CODE[A + 4] << 32)
            self.set(f["t"], bv(r), r)
            lemma = f"at_ldrLit (A := {A:#x}) (r := {r:#x})"
            args = (f"{fetch} rfl rfl (by decide) (by decide) (by decide) (by decide) {self.idt('READ', A)} "
                    f"((lit_read h {self.agree} {k} rfl (by decide)).trans (by decide))")
        else:
            raise ValueError(kind)
        if kind not in ("cmpImm", "cmpShift"):
            self.flags = flags_keep
        pre = self.pt_ref()
        self.pc = nxt
        self.n += 1
        self.emit_pt()
        post = self.pt_ref()
        self.out.append(
            f"/-- `{pc:#x}`: `{instr}`. -/\n"
            f"theorem {self.prefix}{self.n - 1}_step {{s0 : State}} (h : BootPre s0) :\n"
            f"    Triple (At s0 {pre} {pre_mem}) 1 (At s0 {post} {self.mem}) :=\n"
            f"  {lemma} {hd} {args}\n"
        )
        self.out.append("")

    def store(self, A):
        nxt = self.stores.pop(0)
        assert nxt[0] == A, (hex(A), nxt)
        self.agree = nxt[2]
        return nxt[1]

    def run_to(self, stop):
        while self.pc != stop:
            self.step()

    def chain(self, name):
        """`name`: the composed triple from the first to the last point."""
        n = self.n
        lines = [f"theorem {name} {{s0 : State}} (h : BootPre s0) :",
                 f"    Triple (At s0 {self.pt_ref(0)} {self.mem0}) {n} (At s0 {self.pt_ref(n)} {self.mem}) :="]
        expr = f"{self.prefix}0_step h"
        for i in range(1, n):
            expr = f"Triple.seq ({expr}) ({self.prefix}{i}_step h)"
        lines.append("  " + expr)
        self.out.append("\n".join(lines) + "\n")


HEADER = '''/-!
# The straight-line parts of the boot path, step by step

Generated by `python3 ptos-spec/tools/gen_boot_steps.py`; do not edit.
One lemma per instruction (`PtOs.BootSym`'s class lemmas on the words of
`PtOs.Generated.Pt{Start,ElToEl1,CpuSetup}`), and their composition:

* `segA`: `_start` (`0x40080000`) to the head of the `BOOT_L3` loop
  (`0x400800a4`), through `__pt_el_to_el1` at EL1;
* `segB`: the end of the loop (`0x400800d0`) through `__pt_cpu_setup` (the
  MMU goes on at `0x4008023c`) to the head of the `.bss` loop
  (`0x400800e8`);
* `segC`: the exit of the `.bss` loop (`0x400800f8`) to the call of
  `boot_primary`.
-/

import PtOs.BootWalk

namespace PtOs.Boot

open Arm64

theorem onRegs_of {r : SysRegs} (h1 : r.TCR_EL1 = 0x80803519) (h2 : r.SCTLR_EL1 = 0x30d81805)
    (h3 : r.TTBR0_EL1 = 0x40118000) : OnRegs r :=
  ⟨by rw [h1]; decide, by rw [h2]; decide, by rw [h3]; decide⟩

'''


def main(path):
    out = [HEADER]
    # Segment A.
    g = Gen("pa", 0x40080000, [(0, "s0.rX 0", None)], "s0.mem", "(agree_refl _ _)", None)
    g.mem0 = "s0.mem"
    g.stores = [(0x40117000, "(M1 s0)", "(agree_M1 s0)"), (0x40118008, "(M2 s0)", "(agree_M2 s0)"),
                (0x40119000, "(M3 s0)", "(agree_M3 s0)")]
    g.run_to(0x400800A4)
    g.chain("segA")
    out += g.out
    head = g
    # Segment B: from the loop's exit, as `BootLoop` leaves it.
    regs = [(d, s, v) for d, s, v in head.regs if d not in (15, 16, 17)]
    regs = [(15, "0x200", 0x200)] + regs
    g = Gen("pb", 0x400800D0, regs, "(ML s0 512)", "(agree_ML s0 512 (by decide))",
            None, sp=head.sp)
    g.mem0 = "(ML s0 512)"
    g.on_mem = "(bootK_mem h 0 (by decide))"
    g.stores = []
    g.run_to(0x400800E8)
    g.chain("segB")
    out += g.out
    bss = g
    # Segment C: from the `.bss` loop's exit.
    regs = [(d, s, v) for d, s, v in bss.regs if d != 9]
    regs = [(9, "0x40130260", 0x40130260)] + regs
    g = Gen("pc", 0x400800F8, regs, "(MB s0 NB)", "(agree_MB s0 NB (Nat.le_refl _))",
            "(bootK_mem h NB (Nat.le_refl _))", sysw=bss.sysw, tlb0=bss.tlb0, sp=bss.sp)
    g.mem0 = "(MB s0 NB)"
    g.stores = []
    g.run_to(0x4008E890)
    g.chain("segC")
    out += g.out
    out.append("end PtOs.Boot\n")
    open(path, "w").write("\n".join(out))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "PtOs", "BootSteps.lean"))
