"""Generate `ptos-spec/PtOs/El1Steps.lean`: the one-step lemmas of the EL1
vector entries of pt-os (`__pt_vectors` entries 0-7 and 10-15,
`__pt_fatal_*`, `__pt_sync_el1h`, `__pt_irq_el1h`, `__pt_trap_return`),
segment by segment, on the extracted words.

Usage (from the repository root):

    python3 ptos-spec/tools/gen_el1_steps.py ptos-spec/PtOs/El1Steps.lean [segment ...]

Uses the generator of `gen_trap_steps.py`; the segments are those of
`PtOs.El1Spec`.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_trap_steps as g  # noqa: E402
from gen_trap_steps import Seg, boff, words, addr, ELR, SPSR, FPCR, FPSR, TPIDR1  # noqa: E402

VEC, A_VEC = g.VEC, g.A_VEC
IRQ1, A_IRQ1 = words("PtIrqEl1h"), addr("PtIrqEl1h")
TR, A_TR = words("PtTrapReturn"), addr("PtTrapReturn")

# The entries that go to `PT_FATAL e` (entry 4 is `__pt_sync_el1h`).
FATAL = [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 15]


def handler(e):
    """(generated file, Lean code name, Lean address name) of entry `e`'s handler."""
    if e == 4:
        return "PtSyncEl1h", "ptSyncEl1hCode", "sync1Lo"
    if e == 5:
        return "PtIrqEl1h", "ptIrqEl1hCode", "irq1Lo"
    return f"PtFatal{e}", f"ptFatal{e}Code", f"fatal{e}Lo"


def bl_target(ws, a, k):
    return a + 4 * k + 4 * (ws[k] & 0x3ffffff)


FATAL_EXC = None
SEGS = []


def build():
    global FATAL_EXC
    assert IRQ1[:37] == words("PtFatal0")[:37]
    assert A_IRQ1 + 4 * len(IRQ1) == A_TR
    # Vector entries other than 8 and 9: `sub sp, sp, #800; stp x0, x1, [sp]; b handler`.
    for e in FATAL + [5]:
        f, _, lo = handler(e)
        target = addr(f)
        assert VEC[32 * e: 32 * e + 2] == [0xd10c83ff, 0xa90007e0]
        sg = Seg(f"en{e}x", f"EntryPre r W y {32 * e}", "y : XState", "vecLo", 32 * e, "ptVectorsCode", VEC,
                 "(frW (enF y))")
        sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
        sg.bases = {"F": ("enF y", "sp", "(entry_sub y h)", "entry_wr")}
        sg.bound = {"enF y": ("(entry_K y h).1", 800, "(entry_K y h).2")}
        sg.add("subsp", 800)
        sg.add("stpX", 0, 1, "F", 0, "y.core.rX 0", "y.core.rX 1")
        sg.add("b", boff(A_VEC + 4 * (32 * e + 2), target), lo, 0)
        SEGS.append(sg)

    # PT_SAVE_REST, generic base.
    sg = Seg("rs", "RestSavePre r W y B ws", "y : XState) (B : Nat) (ws : List (BitVec 32)", "B", 0, "ws", IRQ1,
             "(frW (rsF y))", fixed=False)
    sg.lenfn, sg.wordfn = "rs_len", "rs_word"
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState} {B : Nat} {ws : List (BitVec 32)}"
    sg.bases = {"F": ("rsF y", "sp", "(rs_sp (y := y) h)", "rs_wr")}
    sg.bound = {"rsF y": ("h.fr_lt", 800, "h.fr_al")}
    for i in range(14):
        a = 2 + 2 * i
        sg.add("stpX", a, a + 1, "F", 8 * a, f"y.core.rX {a}", f"y.core.rX {a + 1}")
    sg.add("mrs", 9, ELR, "y.core.sys.ELR_EL1")
    sg.add("stpX", 30, 9, "F", 240, "y.core.rX 30", "y.core.sys.ELR_EL1")
    sg.add("mrs", 9, SPSR, "y.core.sys.SPSR_EL1")
    sg.add("mrs", 10, FPCR, "y.core.sys.FPCR")
    sg.add("stpX", 9, 10, "F", 256, "y.core.sys.SPSR_EL1", "y.core.sys.FPCR")
    sg.add("mrs", 9, FPSR, "y.core.sys.FPSR")
    sg.add("strX", 9, "F", 272, "y.core.sys.FPSR")
    for i in range(16):
        a = 2 * i
        sg.add("stpQ", a, a + 1, "F", 288 + 32 * i, f"y.rQ {a}", f"y.rQ {a + 1}")
    sg.extra = rest_extra
    SEGS.append(sg)

    # PT_FATAL tails: `mov x0, sp; mov x1, #e; bl fatal_exception`.
    for e in FATAL:
        f, code, lo = handler(e)
        ws, a = words(f), addr(f)
        assert ws[:37] == IRQ1[:37] and len(ws) == 41 and ws[40] == 0x14000000
        t = bl_target(ws, a, 39)
        FATAL_EXC = FATAL_EXC or t
        assert t == FATAL_EXC == 0x4008b760
        sg = Seg(f"fk{e}x", f"AtPre r W y {lo} {code} 37", "y : XState", lo, 37, code, ws, None)
        sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
        sg.bases, sg.bound = {}, {}
        sg.add("movFromSP", 0)
        sg.add("movz", 1, e)
        sg.add("bl", boff(a + 4 * 39, t), "fatalExc", 0)
        SEGS.append(sg)

    # __pt_irq_el1h after PT_SAVE_REST.
    def irqseg(p, k0):
        sg = Seg(p, f"AtPre r W y irq1Lo ptIrqEl1hCode {k0}", "y : XState", "irq1Lo", k0, "ptIrqEl1hCode", IRQ1, None)
        sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
        sg.bases, sg.bound = {}, {}
        return sg

    sg = irqseg("ik", 37)
    sg.add("movFromSP", 19)
    sg.add("mrs", 0, TPIDR1, "y.core.sys.TPIDR_EL1")
    assert bl_target(IRQ1, A_IRQ1, 39) == 0x4008bc70
    sg.add("bl", boff(A_IRQ1 + 4 * 39, 0x4008bc70), "irqStackTop", 0)
    SEGS.append(sg)
    sg = irqseg("im", 40)
    sg.add("movToSP", 0)
    assert bl_target(IRQ1, A_IRQ1, 41) == 0x4008f330
    sg.add("bl", boff(A_IRQ1 + 4 * 41, 0x4008f330), "irqDispatch", 0)
    SEGS.append(sg)
    sg = irqseg("ix", 42)
    sg.add("movToSP", 19)
    assert bl_target(IRQ1, A_IRQ1, 43) == 0x400901a0
    sg.add("bl", boff(A_IRQ1 + 4 * 43, 0x400901a0), "irqExit", 0)
    SEGS.append(sg)
    sg = irqseg("ib", 44)
    assert IRQ1[44] == 0x14000001
    sg.add("b", boff(A_IRQ1 + 4 * 44, A_TR), "trLo", 0)
    SEGS.append(sg)

    # __pt_trap_return.
    sg = Seg("tr", "TrapRetPre r W y f", "y : XState) (f : TrapFrame", "trLo", 0, "ptTrapReturnCode", TR, None)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState} {f : TrapFrame}"
    sg.bases = {"F": ("trF y", "sp", "(tr_sp (y := y) h)", "tr_rd")}
    sg.bound = {"trF y": ("h.fr_lt", 800, "h.fr_al")}

    def rd8(i, o):
        return f"rest_rd8 h.frame h.fr_lt {i} {o} (by decide) rfl"

    def rd16(k, o):
        return f"rest_rd16 h.frame h.fr_lt {k} {o} (by decide) rfl"

    for i in range(16):
        a, o = 2 * i, 288 + 32 * i
        sg.add("ldpQ", a, a + 1, "F", o, f"f.q {a}", f"f.q {a + 1}", rd16(a, o), rd16(a + 1, f"({o} + 16)"))
    sg.add("ldpX", 9, 10, "F", 256, "f.spsr", "f.fpcr", rd8(32, 256), rd8(33, "(256 + 8)"))
    sg.add("msr", SPSR, 9, "f.spsr")
    sg.add("msr", FPCR, 10, "f.fpcr")
    sg.add("ldrX", 9, "F", 272, "f.fpsr", rd8(34, 272))
    sg.add("msr", FPSR, 9, "f.fpsr")
    sg.add("ldpX", 30, 9, "F", 240, "f.x 30", "f.elr", rd8(30, 240), rd8(31, "(240 + 8)"))
    sg.add("msr", ELR, 9, "f.elr")
    sg.add("ldpX", 0, 1, "F", 0, "f.x 0", "f.x 1", rd8(0, 0), rd8(1, "(0 + 8)"))
    for i in range(1, 15):
        a = 2 * i
        sg.add("ldpX", a, a + 1, "F", 8 * a, f"f.x {a}", f"f.x {a + 1}", rd8(a, 8 * a), rd8(a + 1, f"({8 * a} + 8)"))
    sg.add("addsp", 800)
    sg.add("eret")
    SEGS.append(sg)


def instances():
    """`en<e>_entered`, `fk<e>_tail`: the per-entry segments as instances of
    `Entered` and `FatalTail` (`PtOs.El1Spec`)."""
    w = g.w
    w("/-! ## The entries and tails as instances -/\n")
    w("section\n")
    w("variable {r : State} {W : Nat → Prop} {x y : XState}\n")
    for e in FATAL + [5]:
        lo = handler(e)[2]
        w(f"theorem en{e}_entered (h : EntryPre r W x {32 * e}) : Entered r W x (en{e}x3 x) {lo} :=\n"
          f"  ⟨en{e}x_run h, en{e}xC3 h, en{e}xP3 h, rfl, rfl, en{e}xA1 h⟩\n")
    for e in FATAL:
        _, code, lo = handler(e)
        w(f"theorem fk{e}_tail (h : AtPre r W y {lo} {code} 37) : FatalTail y (fk{e}x3 y) {lo} {e} :=\n"
          f"  ⟨fk{e}x_run h, fk{e}xP3 h, rfl, by decide, pc_add4 _ {lo} 39 40 rfl (fk{e}xP2 h), rfl, rfl, rfl, rfl, rfl, rfl,\n"
          f"    rfl⟩\n")
    w("end\n")


def rest_extra(sg, M, H, writes):
    """`rsL j`: bytes [0, c) of the frame after the `j`-th store (from the
    vector entry's 16 on); `rsH j`: bytes [288, c) once the `q` stores
    start; `rsR`: the whole frame but the `SP_EL0` slot."""
    w = g.w
    E = "(trapByte (restFrame y))"
    hF = lambda c, n: f"(off_le (rsF y) 800 {c} {n} _ h.fr_lt (by decide))"
    hv8 = lambda i, cc, v: f"(trap_hv8 _ {i} {cc} (by decide) rfl ({v}) rfl)"
    hv16 = lambda i, cc, v: f"(trap_hv16 _ {i} {cc} (by decide) rfl ({v}) rfl)"
    lo280 = "(le_of_add_le (rsF y) 280 800 _ h.fr_lt (by decide))"
    w(f"theorem rsL0 {H} : Span y.core.mem (rsF y) 0 16 {E} := h.lo\n")
    c, hi = 16, None
    stores = [i for i in sg.ins if i[0] in ("stpX", "strX", "stpQ")]
    for j, ins in enumerate(stores):
        if ins[0] == "stpX":
            o = ins[4]
            assert o == c
            pr = (f"span_write (span_write (rsL{j} h) _ 8 {hF(c, 8)} {hv8(o // 8, c, ins[5])}) _ 8 {hF(c + 8, 8)} "
                  f"{hv8(o // 8 + 1, c + 8, ins[6])}")
            c += 16
            w(f"theorem rsL{j + 1} {H} : Span {M(j + 1)} (rsF y) 0 {c} {E} :=\n  {pr}\n")
        elif ins[0] == "strX":
            o = ins[3]
            assert o == c == 272
            pr = f"span_write (rsL{j} h) _ 8 {hF(c, 8)} {hv8(34, c, ins[4])}"
            c += 8
            w(f"theorem rsL{j + 1} {H} : Span {M(j + 1)} (rsF y) 0 {c} {E} :=\n  {pr}\n")
        else:
            o = ins[4]
            q = (o - 288) // 16
            base = f"(span_empty {M(j)} (rsF y) 288 {E})" if hi is None else f"(rsH{j} h)"
            hi = o if hi is None else hi
            assert o == hi
            pr = (f"span_out (span_out (rsL{j} h) _ _ 16 {lo280} {hF(o, 16)} (Or.inr (by omega))) _ _ 16 {lo280} "
                  f"{hF(f'({o} + 16)', 16)} (Or.inr (by omega))")
            w(f"theorem rsL{j + 1} {H} : Span {M(j + 1)} (rsF y) 0 280 {E} :=\n  {pr}\n")
            pr = (f"span_write (span_write {base} _ 16 {hF(o, 16)} {hv16(q, o, ins[5])}) _ 16 {hF(o + 16, 16)} "
                  f"{hv16(q + 1, o + 16, ins[6])}")
            hi += 32
            w(f"theorem rsH{j + 1} {H} : Span {M(j + 1)} (rsF y) 288 {hi} {E} :=\n  {pr}\n")
    assert c == 280 and hi == 800
    n = len(stores)
    w(f"theorem rsR {H} : RestAt {M(n)} (rsF y) (restFrame y) := ⟨rsL{n} h, rsH{n} h⟩\n")


HEADER = """/-!
# The EL1 vector entries on the extracted bytes: the steps

Generated by `ptos-spec/tools/gen_el1_steps.py`; do not edit.

For each segment `p` of `PtOs.El1Spec` (entered in `y`): `p1 … pn` are
the states after each instruction, written with the values in terms of
`y` and the segment's parameters; `pMj` the memory after the `j`-th
store, `pAj` that it agrees with `y`'s outside the segment's bytes; `pCk`
the translation context of state `k`, `pPk` its PC; `pSk` one step of
the (SIMD&FP-extended) model and `p_run` the whole segment.
-/

import PtOs.El1Spec

namespace PtOs

open Arm64
"""

if __name__ == "__main__":
    build()
    only = set(sys.argv[2:])
    g.w(HEADER)
    for sg in SEGS:
        if not only or sg.p in only:
            g.gen(sg)
    if not only:
        instances()
    g.w("end PtOs\n")
    open(sys.argv[1], "w").write("\n".join(g.out))
