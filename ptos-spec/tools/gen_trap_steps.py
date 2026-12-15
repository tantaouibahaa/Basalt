"""Generate `ptos-spec/PtOs/TrapSteps.lean`: the one-step lemmas of the
EL0 exception paths of pt-os, segment by segment, on the extracted words.

Usage (from the repository root):

    python3 ptos-spec/tools/gen_trap_steps.py ptos-spec/PtOs/TrapSteps.lean [segment ...]

With segment names, only those segments are generated (for bisecting).
The words are read from `ptos-spec/PtOs/Generated/*.lean` and must be the
ones the instruction tables below describe. `gen_el1_steps.py` imports the
generator (`Seg`, `gen`, `emit`) for the EL1 paths.
"""
import re
import sys



def words(name):
    src = open(f"ptos-spec/PtOs/Generated/{name}.lean").read()
    return [int(m, 16) for m in re.findall(r"^  (0x[0-9a-f]{8}),?\s+--", src, re.M)]


def addr(name):
    src = open(f"ptos-spec/PtOs/Generated/{name}.lean").read()
    return int(re.search(r"Addr : BitVec 64 := (0x[0-9a-f]+)", src).group(1), 16)


VEC, RUN, ERET, LEAVE, SYNC, IRQ = (words(n) for n in ["PtVectors", "PtRunUser", "PtEretToUser", "PtLeaveUser", "PtEl0Sync", "PtEl0Irq"])
A_VEC, A_RUN, A_ERET, A_LEAVE, A_SYNC, A_IRQ = (addr(n) for n in ["PtVectors", "PtRunUser", "PtEretToUser", "PtLeaveUser", "PtEl0Sync", "PtEl0Irq"])
assert A_RUN + 4 * len(RUN) == A_ERET
assert SYNC[:40] == IRQ[:40]

SPSR, ELR, SPEL0, FPCR, FPSR, TPIDR1 = 0xc200, 0xc201, 0xc208, 0xda20, 0xda21, 0xc684
FIELD = {SPSR: "SPSR_EL1", ELR: "ELR_EL1", FPCR: "FPCR", FPSR: "FPSR"}


def lit(o):
    return f"(BitVec.ofNat 64 {o})"


def boff(src, dst):
    """The branch offset from `src` to `dst`, as the decoder produces it."""
    d = dst - src
    return f"(BitVec.ofNat 64 {d})" if d >= 0 else f"(BitVec.ofNat 64 (2 ^ 64 - {-d}))"


class Seg:
    """A straight-line segment: `n` steps from word `k0` of `code` at `base`.

    `pre`: the hypothesis (binder `h`); `params`: the section variables;
    `reg`: the bytes the segment writes (`None`: none);
    `bases`: base name -> (Nat expr, bound, alignment, `rd`/`wr` lemma, base proof)."""

    def __init__(self, p, pre, params, base, k0, code, ws, reg, fixed=True):
        self.p, self.pre, self.params, self.base, self.k0, self.code, self.ws = p, pre, params, base, k0, code, ws
        self.reg, self.fixed = reg, fixed
        self.lenfn, self.wordfn = "save_len", "save_word"
        self.ins = []

    def add(self, *a):
        self.ins.append(a)


out = []
w = out.append


def gen(sg):
    p = sg.p
    import os
    if os.environ.get("LIMIT"):
        sg.ins = sg.ins[:int(os.environ["LIMIT"])]
    n = len(sg.ins)
    args = " ".join(re.findall(r"(\w+(?: \w+)*) :", "(" + sg.params + ")"))
    S = lambda k: "y" if k == 0 else f"({p}{k} {args})"
    C = lambda k: f"{S(k)}.core"
    M = lambda j: "y.core.mem" if j == 0 else f"({p}M{j} {args})"
    w(f"/-! ## `{p}`: {n} steps -/\n")
    # states
    ver = [0]
    nver = 0
    writes = []  # per memory version: list of (A, n)
    defs = []
    for k, ins in enumerate(sg.ins):
        kind = ins[0]
        s, x = C(k), S(k)
        V = f"{x}.V"
        mem = None
        if kind == "subsp":
            core = f"{{ {s} with SP_EL1 := {s}.SP_EL1 - {lit(ins[1])}, PC := {s}.PC + 4 }}"
        elif kind == "addsp":
            core = f"{{ {s} with SP_EL1 := {s}.SP_EL1 + {lit(ins[1])}, PC := {s}.PC + 4 }}"
        elif kind == "mrs":
            core = f"{{ {s}.wX {ins[1]} ({ins[3]}) with PC := {s}.PC + 4 }}"
        elif kind == "msr":
            _, key, t, v = ins
            core = f"{{ {s} with sys := {{ {s}.sys with {FIELD[key]} := {v} }}, PC := {s}.PC + 4 }}"
        elif kind == "msrSpEl0":
            core = f"{{ {s} with SP_EL0 := {ins[2]}, PC := {s}.PC + 4 }}"
        elif kind in ("stpX", "stpD", "stpQ"):
            _, t, t2, b, o, v1, v2 = ins
            sz = 16 if kind == "stpQ" else 8
            B = sg.bases[b][0]
            mem = (f"writeLE (writeLE {{M}} (BitVec.ofNat 64 ({B} + {o})) ({v1}).toNat {sz}) "
                   f"(BitVec.ofNat 64 ({B} + ({o} + {sz}))) ({v2}).toNat {sz}", [(B, o, sz), (B, f"({o} + {sz})", sz)])
        elif kind == "stpPre":
            _, b, v1, v2 = ins
            B = sg.bases[b][0]
            mem = (f"writeLE (writeLE {{M}} (BitVec.ofNat 64 ({B} + 0)) ({v1}).toNat 8) "
                   f"(BitVec.ofNat 64 ({B} + (0 + 8))) ({v2}).toNat 8", [(B, 0, 8), (B, "(0 + 8)", 8)])
        elif kind == "ldpX":
            _, t, t2, b, o, v1, v2, r1, r2 = ins
            core = f"{{ ({s}.wX {t} ({v1})).wX {t2} ({v2}) with PC := {s}.PC + 4 }}"
        elif kind == "ldpPost":
            _, t, t2, imm, v1, v2, *_ = ins
            core = f"{{ ({s}.wX {t} ({v1})).wX {t2} ({v2}) with SP_EL1 := {s}.SP_EL1 + {lit(imm)}, PC := {s}.PC + 4 }}"
        elif kind == "ldpD":
            _, t, t2, b, o, v1, v2, r1, r2 = ins
            defs.append((k, f"{{ core := {s}.next, V := (({x}.wD {t} ({v1})).wD {t2} ({v2})).V }}"))
            ver.append(nver)
            continue
        elif kind == "ldpQ":
            _, t, t2, b, o, v1, v2, r1, r2 = ins
            defs.append((k, f"{{ core := {s}.next, V := (({x}.wQ {t} ({v1})).wQ {t2} ({v2})).V }}"))
            ver.append(nver)
            continue
        elif kind == "ldrX":
            _, t, b, o, v, r = ins
            core = f"{{ {s}.wX {t} ({v}) with PC := {s}.PC + 4 }}"
        elif kind == "movz":
            core = f"{{ {s}.wX {ins[1]} (BitVec.ofNat 64 (BitVec.ofNat 16 {ins[2]}).toNat) with PC := {s}.PC + 4 }}"
        elif kind == "movReg":
            core = f"{{ {s}.wX {ins[1]} ({s}.rX {ins[2]}) with PC := {s}.PC + 4 }}"
        elif kind == "movFromSP":
            core = f"{{ {s}.wX {ins[1]} {s}.SP_EL1 with PC := {s}.PC + 4 }}"
        elif kind == "movToSP":
            core = f"{{ {s} with SP_EL1 := {s}.rX {ins[1]}, PC := {s}.PC + 4 }}"
        elif kind == "strX":
            _, t, b, o, v = ins
            B = sg.bases[b][0]
            mem = (f"writeLE {{M}} (BitVec.ofNat 64 ({B} + {o})) ({v}).toNat 8", [(B, o, 8)])
        elif kind == "b":
            core = f"{{ {s} with PC := {s}.PC + {ins[1]} }}"
        elif kind == "bl":
            core = f"{{ {s}.wX 30 ({s}.PC + 4) with PC := {s}.PC + {ins[1]} }}"
        elif kind == "cbnzNot":
            core = f"{s}.next"
        elif kind == "cbnzTaken":
            core = f"{{ {s} with PC := {s}.PC + {ins[1]} }}"
        elif kind == "ret":
            core = f"{{ {s} with PC := {s}.rX 30 }}"
        elif kind == "eret":
            core = f"eret {s}"
        else:
            raise ValueError(kind)
        if mem is not None:
            mexpr, ws_ = mem
            w(f"def {p}M{nver + 1} ({sg.params}) : BitVec 64 → BitVec 8 :=\n  {mexpr.replace('{M}', M(nver))}\n")
            writes.append(ws_)
            nver += 1
            if kind == "stpPre":
                core = f"{{ {s} with mem := {M(nver)}, SP_EL1 := BitVec.ofNat 64 ({sg.bases[ins[1]][0]} + 0), PC := {s}.PC + 4 }}"
            elif kind in ("stpX", "strX"):
                core = f"{{ {s} with mem := {M(nver)}, PC := {s}.PC + 4 }}"
            else:
                defs.append((k, f"⟨{{ {s} with mem := {M(nver)}, PC := {s}.PC + 4 }}, {V}⟩"))
                ver.append(nver)
                continue
        defs.append((k, f"⟨{core}, {V}⟩"))
        ver.append(nver)
    for k, d in defs:
        w(f"def {p}{k + 1} ({sg.params}) : XState :=\n  {d}\n")
    w("section\n")
    w(f"variable {sg.vars}\n")
    H = f"(h : {sg.pre})"
    # agreement
    if sg.reg is not None:
        R = sg.reg
        for j, ws_ in enumerate(writes):
            prev = "agree_refl _ _" if j == 0 else f"{p}A{j} h"
            pr = prev
            for (B, o, sz) in ws_:
                bd = sg.bound[B]
                pr = (f"agree_write ({pr}) ({B} + {o}) _ {sz} (off_le ({B}) {bd[1]} {o} {sz} _ {bd[0]} (by decide)) "
                      f"(in_off ({B}) {bd[1]} {o} {sz} (by decide))")
            w(f"theorem {p}A{j + 1} {H} : Agree {M(j + 1)} y.core.mem {R} :=\n  {pr}\n")
    # contexts
    for k in range(n + 1):
        if k == n and sg.ins[-1][0] == "eret":
            break
        if sg.reg is None or ver[k] == 0:
            ag, sub = "(agree_refl _ W)", "(fun _ hv => hv)"
            if sg.reg is not None:
                ag, sub = f"(agree_refl _ {sg.reg})", "h.wsub"
        else:
            ag, sub = f"({p}A{ver[k]} h)", "h.wsub"
        w(f"theorem {p}C{k} {H} : Ctx r W {C(k)} :=\n  ctx_step h.ctx rfl rfl rfl rfl rfl {ag} {sub}\n")
    # PCs
    idx = sg.k0
    pcs = [(sg.base, idx)]
    w(f"theorem {p}P0 {H} : {C(0)}.PC = BitVec.ofNat 64 ({sg.base} + 4 * {idx}) := h.pc\n")
    for k, ins in enumerate(sg.ins):
        kind = ins[0]
        base, i = pcs[k]
        if kind in ("b", "bl", "cbnzTaken"):
            tb, ti = ins[2], ins[3]
            pr = f"pc_jump {C(k)}.PC {ins[1]} {base} {i} {tb} {ti} ({p}P{k} h) (by decide)"
            pcs.append((tb, ti))
        elif kind in ("ret", "eret"):
            pcs.append(None)
            continue
        else:
            pr = f"pc_add4 {C(k)}.PC {base} {i} {i + 1} rfl ({p}P{k} h)"
            pcs.append((base, i + 1))
        tb, ti = pcs[k + 1]
        w(f"theorem {p}P{k + 1} {H} : {C(k + 1)}.PC = BitVec.ofNat 64 ({tb} + 4 * {ti}) :=\n  {pr}\n")
    # steps
    for k, ins in enumerate(sg.ins):
        kind = ins[0]
        s, x = C(k), S(k)
        T = f"(translate {s}) {s}"
        TX = f"(translate {s}) {x}"
        base, i = pcs[k]
        W_ = sg.ws[i]
        Wh = f"{W_:#010x}"
        if sg.fixed:
            fe = f"code_fetch h.code ({p}C{k} h) {i} (by decide) {Wh} rfl ({p}P{k} h)"
        else:
            fe = f"code_fetch h.code ({p}C{k} h) {i} ({sg.lenfn} h {i} (by decide)) {Wh} ({sg.wordfn} h {i} (by decide) {Wh} rfl) ({p}P{k} h)"
        ctx = f"({p}C{k} h)"

        def ad(b, o, s=s):
            B, kind_, pf = sg.bases[b][0], sg.bases[b][1], sg.bases[b][2]
            if kind_ == "sp":
                return f"(addr_sp {s} ({B}) {o} {lit(o)} h.el h.spsel {pf} rfl)"
            return f"(addr_reg {s} 0 ({B}) {o} {lit(o)} (by decide) {pf} rfl)"

        def al(b, o, sz):
            B = sg.bases[b][0]
            bd = sg.bound[B]
            return f"(al_off {bd[0]} {bd[2]} {o} {sz} (by decide) (by decide) ({'Or.inl rfl' if sz == 8 else 'Or.inr rfl'}))"

        def tr(b, o):
            return f"({sg.bases[b][3]} h {o} (by decide) {ctx})"

        fp = False
        if kind == "subsp":
            I = f".ADD_SUB_IMM true true false 31 31 {lit(ins[1])}"
            he = f"exec_subSP {T} {lit(ins[1])} h.el h.spsel"
        elif kind == "addsp":
            I = f".ADD_SUB_IMM true false false 31 31 {lit(ins[1])}"
            he = f"exec_addSP {T} {lit(ins[1])} h.el h.spsel"
        elif kind == "mrs":
            _, t, key, v = ins
            I = f".MRS {t} {key:#x}"
            he = f"(exec_mrs {T} {t} {key:#x} ({v}) h.el rfl).trans (congrArg Res.ok (next_wX _ _ _))"
        elif kind == "msr":
            _, key, t, v = ins
            I = f".MSR_REG {key:#x} {t}"
            he = f"(exec_msr {T} {{ {s} with sys := {{ {s}.sys with {FIELD[key]} := {v} }} }} {t} {key:#x} h.el rfl).trans (congrArg Res.ok (next_sys _ _))"
        elif kind == "msrSpEl0":
            _, t, v = ins
            I = f".MSR_REG {SPEL0:#x} {t}"
            he = f"(exec_msr {T} {{ {s} with SP_EL0 := {v} }} {t} {SPEL0:#x} h.el (sysWrite_spEl0' {s} ({v}) h.spsel)).trans (congrArg Res.ok (next_spEl0 _ _))"
        elif kind in ("stpX", "stpD", "stpQ"):
            _, t, t2, b, o, v1, v2 = ins
            sz = 16 if kind == "stpQ" else 8
            nreg = 31 if sg.bases[b][1] == "sp" else 0
            B = sg.bases[b][0]
            A1, A2 = f"(BitVec.ofNat 64 ({B} + {o}))", f"(BitVec.ofNat 64 ({B} + ({o} + {sz})))"
            common = f"{ad(b, o)} (addr_add ({B}) {o} {sz}) {al(b, o, sz)} {al(b, f'({o} + {sz})', sz)} {tr(b, o)} {tr(b, f'({o} + {sz})')}"
            if kind == "stpX":
                I = f".LDST_PAIR .STORE 3 false {t} {t2} {nreg} {lit(o)} false false"
                he = f"exec_stpX {T} {t} {t2} {nreg} {lit(o)} {A1} {A2} ({v1}) ({v2}) {common} rfl rfl"
            else:
                fp = True
                I = f"{{ load := false, q := {'true' if sz == 16 else 'false'}, t := {t}, t2 := {t2}, n := {nreg}, off := {lit(o)} }}"
                he = f"{'execFp_stpQ' if sz == 16 else 'execFp_stp'} {TX} {t} {t2} {nreg} {lit(o)} {A1} {A2} {common}"
        elif kind == "strX":
            _, t, b, o, v = ins
            nreg = 31 if sg.bases[b][1] == "sp" else 0
            B = sg.bases[b][0]
            I = f".LDST .STORE 3 false 64 {t} {nreg} (.imm {lit(o)} false false) false"
            he = f"exec_strX {T} {t} {nreg} {lit(o)} (BitVec.ofNat 64 ({B} + {o})) ({v}) {ad(b, o)} {al(b, o, 8)} {tr(b, o)} rfl"
        elif kind == "stpPre":
            _, b, v1, v2 = ins
            B = sg.bases[b][0]
            I = f".LDST_PAIR .STORE 3 false 0 1 31 (BitVec.ofNat 64 (2 ^ 64 - 16)) true false"
            he = (f"exec_stp_pre {T} 0 1 (BitVec.ofNat 64 (2 ^ 64 - 16)) (BitVec.ofNat 64 ({B} + 0)) (BitVec.ofNat 64 ({B} + (0 + 8))) "
                  f"h.el h.spsel (vec_pre h) (addr_add ({B}) 0 8) (vec_al h 0 (Or.inl rfl)) (vec_al h (0 + 8) (Or.inr (Or.inl rfl))) "
                  f"{tr(b, 0)} {tr(b, '(0 + 8)')}")
        elif kind in ("ldpX", "ldpD", "ldpQ"):
            _, t, t2, b, o, v1, v2, r1, r2 = ins
            sz = 16 if kind == "ldpQ" else 8
            nreg = 31 if sg.bases[b][1] == "sp" else 0
            B = sg.bases[b][0]
            A1, A2 = f"(BitVec.ofNat 64 ({B} + {o}))", f"(BitVec.ofNat 64 ({B} + ({o} + {sz})))"
            common = (f"{ad(b, o)} (addr_add ({B}) {o} {sz}) {al(b, o, sz)} {al(b, f'({o} + {sz})', sz)} {tr(b, o)} {tr(b, f'({o} + {sz})')} "
                      f"({r1}) ({r2})")
            if kind == "ldpX":
                I = f".LDST_PAIR .LOAD 3 false {t} {t2} {nreg} {lit(o)} false false"
                he = f"(exec_ldpV {T} {t} {t2} {nreg} {lit(o)} {A1} {A2} ({v1}) ({v2}) {common}).trans (congrArg Res.ok (next_wX2 _ _ _ _ _))"
            else:
                fp = True
                I = f"{{ load := true, q := {'true' if sz == 16 else 'false'}, t := {t}, t2 := {t2}, n := {nreg}, off := {lit(o)} }}"
                he = f"{'execFp_ldpQV' if sz == 16 else 'execFp_ldpV'} {TX} {t} {t2} {nreg} {lit(o)} {A1} {A2} ({v1}) ({v2}) {common}"
        elif kind == "ldpPost":
            _, t, t2, imm, v1, v2, a1, a2, hsp, al1, al2, tr1, tr2, r1, r2 = ins
            I = f".LDST_PAIR .LOAD 3 false {t} {t2} 31 {lit(imm)} true true"
            he = (f"(exec_ldp_postV {T} {t} {t2} {lit(imm)} {a1} {a2} ({v1}) ({v2}) (by decide) (by decide) h.el h.spsel {hsp} "
                  f"(addr_add _ 0 8) {al1} {al2} ({tr1} {ctx}) ({tr2} {ctx}) ({r1.replace('AGCUR', f'{p}A{ver[k]}')}) ({r2.replace('AGCUR', f'{p}A{ver[k]}')})).trans (congrArg Res.ok (next_post _ _ _ _ _ _))")
        elif kind == "ldrX":
            _, t, b, o, v, r = ins
            nreg = 31 if sg.bases[b][1] == "sp" else 0
            B = sg.bases[b][0]
            I = f".LDST .LOAD 3 false 64 {t} {nreg} (.imm {lit(o)} false false) false"
            alx = sg.bases[b][4](o) if len(sg.bases[b]) > 4 else al(b, o, 8)
            he = f"(exec_ldrV {T} {t} {nreg} {lit(o)} (BitVec.ofNat 64 ({B} + {o})) ({v}) rfl {ad(b, o)} {alx} {tr(b, o)} ({r})).trans (congrArg Res.ok (next_wX _ _ _))"
        elif kind == "movz":
            I = f".MOVE_WIDE true .Z {ins[1]} (BitVec.ofNat 16 {ins[2]}) 0"
            he = f"(exec_movz {T} {ins[1]} (BitVec.ofNat 16 {ins[2]})).trans (congrArg Res.ok (next_wX _ _ _))"
        elif kind == "movReg":
            I = f".LOGICAL_SHIFT true .ORR false false {ins[1]} 31 {ins[2]} .LSL 0"
            he = f"(exec_movReg {T} {ins[1]} {ins[2]}).trans (congrArg Res.ok (next_wX _ _ _))"
        elif kind == "movFromSP":
            I = f".ADD_SUB_IMM true false false {ins[1]} 31 0"
            he = f"(exec_movFromSP {T} {ins[1]} (by decide) h.el h.spsel).trans (congrArg Res.ok (next_wX _ _ _))"
        elif kind == "movToSP":
            I = f".ADD_SUB_IMM true false false 31 {ins[1]} 0"
            he = f"exec_movToSP {T} {ins[1]} (by decide) h.el h.spsel"
        elif kind == "b":
            I = f".B false {ins[1]}"
            he = f"exec_b {T} {ins[1]}"
        elif kind == "bl":
            I = f".B true {ins[1]}"
            he = f"exec_bl {T} {ins[1]}"
        elif kind == "cbnzNot":
            I = f".CBZ false true 0 (BitVec.ofNat 64 12)"
            he = f"exec_cbnzW_zero {T} 0 (BitVec.ofNat 64 12) hz"
        elif kind == "cbnzTaken":
            I = f".CBZ false true 0 {ins[1]}"
            he = f"exec_cbnzW_ne {T} 0 {ins[1]} hz"
        elif kind == "ret":
            I = ".BRANCH_REG .RET 30"
            he = f"exec_ret {T}"
        elif kind == "eret":
            I = ".ERET"
            he = f"exec_eret {T} h.el"
        extra = " (hz : (trunc false (y.core.rX 0)).toNat = 0)" if kind == "cbnzNot" else \
            " (hz : (trunc false (y.core.rX 0)).toNat ≠ 0)" if kind == "cbnzTaken" else ""
        if fp:
            w(f"theorem {p}S{k} {H}{extra} : xstep {x} = .normal {S(k + 1)} :=\n  xstep_fp {x} {Wh} {I} {S(k + 1)}\n"
              f"    ({fe})\n    h.il rfl\n    ({he})\n")
        else:
            hd = "rfl"
            if kind in ("stpPre", "b", "bl", "cbnzNot", "cbnzTaken"):
                hd = f"{p}D{k}"
                w(f"theorem {hd} : decode {Wh} = {I} := rfl\n")
            w(f"theorem {p}S{k} {H}{extra} : xstep {x} = .normal {S(k + 1)} :=\n  xstep_exec {x} {Wh} ({I}) {S(k + 1)}.core\n"
              f"    ({fe})\n    h.il rfl {hd}\n    ({he})\n")
    # the run
    hz = " hz" if sg.ins[0][0].startswith("cbnz") else ""
    extra = (" (hz : (trunc false (y.core.rX 0)).toNat = 0)" if sg.ins[0][0] == "cbnzNot" else
             " (hz : (trunc false (y.core.rX 0)).toNat ≠ 0)" if sg.ins[0][0] == "cbnzTaken" else "")
    chain = "(xrun_zero _)"
    for k in reversed(range(n)):
        hzk = hz if k == 0 else ""
        chain = f"((xrun_succ_of_step {n - 1 - k} ({p}S{k} h{hzk})).trans\n    {chain})"
    w(f"/-- The {n} steps of `{p}`. -/\ntheorem {p}_run {H}{extra} : xrun {n} y = .normal {S(n)} :=\n  {chain}\n")
    if hasattr(sg, "extra"):
        sg.extra(sg, M, H, writes)
    w("end\n")


def emit(header, segs, path, only=()):
    """Write `header`, the segments (those named in `only`, if any) and the
    namespace end to `path`."""
    w(header)
    for sg in segs:
        if not only or sg.p in only:
            gen(sg)
    w("end PtOs\n")
    open(path, "w").write("\n".join(out))


def main():
    global SEGS
    SEGS = []
    build_trap_segments()
    emit(HEADER, SEGS, sys.argv[1], set(sys.argv[2:]))


HEADER = """/-!
# The EL0 exception paths on the extracted bytes: the steps

Generated by `ptos-spec/tools/gen_trap_steps.py`; do not edit.

For each segment `p` of `PtOs.TrapSpec` (entered in `y`): `p1 … pn` are
the states after each instruction, written with the values in terms of
`y` and the segment's parameters; `pMj` the memory after the `j`-th
store, `pAj` that it agrees with `y`'s outside the segment's bytes; `pCk`
the translation context of state `k`, `pPk` its PC; `pSk` one step of
the (SIMD&FP-extended) model and `p_run` the whole segment.
-/

import PtOs.TrapSpec

namespace PtOs

open Arm64
"""


def build_trap_segments():
      # push: __pt_run_user
    sg = Seg("pu", "PushPre r W y", "y : XState", "runLo", 0, "ptRunUserCode", RUN, "(kcW (puK y))")
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
    sg.bases = {"K": ("puK y", "sp", "(push_sub y h)", "push_wr")}
    sg.bound = {"puK y": ("(push_K y h).1", 176, "(push_K y h).2")}
    sg.add("subsp", 176)
    sg.add("mrs", 9, FPCR, "y.core.sys.FPCR")
    sg.add("stpX", 0, 9, "K", 0, "y.core.rX 0", "y.core.sys.FPCR")
    for i in range(6):
        a = 19 + 2 * i
        sg.add("stpX", a, a + 1, "K", 16 + 16 * i, f"y.core.rX {a}", f"y.core.rX {a + 1}")
    for i in range(4):
        a = 8 + 2 * i
        sg.add("stpD", a, a + 1, "K", 112 + 16 * i, f"y.rD {a}", f"y.rD {a + 1}")


    def push_extra(sg, M, H, writes):
        E = "(frameByte (kctxOf y).slot)"
        hF = lambda i: f"(off_le (puK y) 176 (8 * {i}) 8 _ (push_K y h).1 (by decide))"
        w(f"theorem puF0 {H} : Prefix y.core.mem (puK y) 0 {E} := prefix_zero _ _ _\n")
        for j, ins in enumerate([i for i in sg.ins if i[0] in ("stpX", "stpD")]):
            v1, v2 = ins[5], ins[6]
            pr = f"prefix_slot {2 * j + 1} (prefix_slot {2 * j} (puF{j} h) ({v1}) rfl {hF(2 * j)}) ({v2}) rfl {hF(2 * j + 1)}"
            w(f"theorem puF{j + 1} {H} : Prefix {M(j + 1)} (puK y) {16 * (j + 1)} {E} :=\n  {pr}\n")


    sg.extra = push_extra
    SEGS.append(sg)

    # restore: __pt_eret_to_user
    sg = Seg("re", "RestorePre r W y f", "y : XState) (f : TrapFrame", "eretLo", 0, "ptEretToUserCode", ERET, None)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState} {f : TrapFrame}"
    sg.bases = {"F": ("reF y", "x0", "(re_x0 (y := y) h)", "restore_rd")}
    sg.bound = {"reF y": ("h.fr_lt", 800, "h.fr_al")}


    def rd8(i, o):
        return f"trap_rd8 h.frame h.fr_lt {i} {o} (by decide) rfl"


    def rd16(k, o):
        return f"trap_rd16 h.frame h.fr_lt {k} {o} (by decide) rfl"


    for i in range(16):
        a, o = 2 * i, 288 + 32 * i
        sg.add("ldpQ", a, a + 1, "F", o, f"f.q {a}", f"f.q {a + 1}", rd16(a, o), rd16(a + 1, f"({o} + 16)"))
    sg.add("ldpX", 2, 3, "F", 256, "f.spsr", "f.fpcr", rd8(32, 256), rd8(33, "(256 + 8)"))
    sg.add("msr", SPSR, 2, "f.spsr")
    sg.add("msr", FPCR, 3, "f.fpcr")
    sg.add("ldpX", 2, 3, "F", 272, "f.fpsr", "f.spEl0", rd8(34, 272), rd8(35, "(272 + 8)"))
    sg.add("msr", FPSR, 2, "f.fpsr")
    sg.add("msrSpEl0", 3, "f.spEl0")
    sg.add("ldpX", 30, 2, "F", 240, "f.x 30", "f.elr", rd8(30, 240), rd8(31, "(240 + 8)"))
    sg.add("msr", ELR, 2, "f.elr")
    for i in range(14):
        a = 2 + 2 * i
        sg.add("ldpX", a, a + 1, "F", 8 * a, f"f.x {a}", f"f.x {a + 1}", rd8(a, 8 * a), rd8(a + 1, f"({8 * a} + 8)"))
    sg.add("ldpX", 0, 1, "F", 0, "f.x 0", "f.x 1", rd8(0, 0), rd8(1, "(0 + 8)"))
    sg.add("eret")
    SEGS.append(sg)


    def vecseg(p, idx, target, tname):
        sg = Seg(p, f"VecPre r W y {idx} fp", "y : XState) (fp : BitVec 64", "vecLo", idx, "ptVectorsCode", VEC, "(scW (veC y - 16))")
        sg.vars = "{r : State} {W : Nat → Prop} {y : XState} {fp : BitVec 64}"
        sg.bases = {"S": ("veC y - 16", "sp", "rfl", "vec_wr"),
                    "R": ("veC y - 16", "sp", "(congrArg (BitVec.ofNat 64) (Nat.add_zero _))", "vec_rd_o", lambda o: "(vec_al h 16 (Or.inr (Or.inr rfl)))")}
        sg.bound = {"veC y - 16": ("(vec_sc_lt h)", 16, None)}
        sg.add("stpPre", "S", "y.core.rX 0", "y.core.rX 1")
        sg.add("ldrX", 0, "R", 16, "fp", f"vec_kc0 h ({p}A1 h)")
        pc = A_VEC + 4 * (idx + 2)
        sg.add("b", boff(pc, target), tname, 0)
        return sg


    SEGS.append(vecseg("vs", 256, A_SYNC, "syncLo"))
    SEGS.append(vecseg("vi", 288, A_IRQ, "irqLo"))

    # save: PT_SAVE_USER, generic base
    sg = Seg("sa", "SavePre r W y B ws u0 u1", "y : XState) (B : Nat) (ws : List (BitVec 32)) (u0 u1 : BitVec 64",
             "B", 0, "ws", SYNC, "(frW (saF y))", fixed=False)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64}"
    sg.bases = {"F": ("saF y", "x0", "(sa_x0 (y := y) h)", "save_wr")}
    sg.bound = {"saF y": ("h.fr_lt", 800, "h.fr_al")}
    for i in range(14):
        a = 2 + 2 * i
        sg.add("stpX", a, a + 1, "F", 8 * a, f"y.core.rX {a}", f"y.core.rX {a + 1}")
    sg.add("mrs", 2, ELR, "y.core.sys.ELR_EL1")
    sg.add("stpX", 30, 2, "F", 240, "y.core.rX 30", "y.core.sys.ELR_EL1")
    sg.add("mrs", 2, SPSR, "y.core.sys.SPSR_EL1")
    sg.add("mrs", 3, FPCR, "y.core.sys.FPCR")
    sg.add("stpX", 2, 3, "F", 256, "y.core.sys.SPSR_EL1", "y.core.sys.FPCR")
    sg.add("mrs", 2, FPSR, "y.core.sys.FPSR")
    sg.add("mrs", 3, SPEL0, "y.core.SP_EL0")
    sg.add("stpX", 2, 3, "F", 272, "y.core.sys.FPSR", "y.core.SP_EL0")
    for i in range(16):
        a = 2 * i
        sg.add("stpQ", a, a + 1, "F", 288 + 32 * i, f"y.rQ {a}", f"y.rQ {a + 1}")
    sg.add("ldpPost", 2, 3, 16, "u0", "u1", "(BitVec.ofNat 64 (saS y + 0))", "(BitVec.ofNat 64 (saS y + (0 + 8)))", "(sa_sp (y := y) h)",
           "(sa_al h 0 (Or.inl rfl))", "(sa_al h (0 + 8) (Or.inr rfl))", "save_rd h 0 (by decide)", "save_rd h (0 + 8) (by decide)",
           "sa_sc h (AGCUR h) 0 (Or.inl rfl) u0 h.sc0", "sa_sc h (AGCUR h) (0 + 8) (Or.inr rfl) u1 h.sc1")
    sg.add("stpX", 2, 3, "F", 0, "u0", "u1")


    def save_extra(sg, M, H, writes):
        E = "(trapByte (userFrame y u0 u1))"
        hF = lambda c, n: f"(off_le (saF y) 800 {c} {n} _ h.fr_lt (by decide))"
        w(f"theorem saF0 {H} : Span y.core.mem (saF y) 16 16 {E} := span_empty _ _ _ _\n")
        c = 16
        stores = [i for i in sg.ins if i[0] in ("stpX", "stpQ")]
        for j, ins in enumerate(stores[:-1]):
            if ins[0] == "stpX":
                a = ins[4] // 8
                assert ins[4] == c
                hv = lambda i, cc, v: f"(trap_hv8 _ {i} {cc} (by decide) rfl ({v}) rfl)"
                pr = (f"span_write (span_write (saF{j} h) _ 8 {hF(c, 8)} {hv(a, c, ins[5])}) _ 8 {hF(c + 8, 8)} "
                      f"{hv(a + 1, c + 8, ins[6])}")
                c += 16
            else:
                q = (ins[4] - 288) // 16
                assert ins[4] == c
                hv = lambda i, cc, v: f"(trap_hv16 _ {i} {cc} (by decide) rfl ({v}) rfl)"
                pr = (f"span_write (span_write (saF{j} h) _ 16 {hF(c, 16)} {hv(q, c, ins[5])}) _ 16 {hF(c + 16, 16)} "
                      f"{hv(q + 1, c + 16, ins[6])}")
                c += 32
            w(f"theorem saF{j + 1} {H} : Span {M(j + 1)} (saF y) 16 {c} {E} :=\n  {pr}\n")
        assert c == 800
        j = len(stores) - 1
        hv = lambda i, cc, v: f"(trap_hv8 _ {i} {cc} (by decide) rfl ({v}) rfl)"
        w(f"theorem saF{j + 1} {H} : TrapAt {M(j + 1)} (saF y) (userFrame y u0 u1) :=\n"
          f"  span_concat (span_write (span_write (span_empty {M(j)} (saF y) 0 {E}) _ 8 {hF(0, 8)} {hv(0, 0, 'u0')}) _ 8 {hF(8, 8)} {hv(1, 8, 'u1')})\n"
          f"    (span_out (span_out (saF{j} h) _ _ 8 h.fr_lt {hF(0, 8)} (Or.inl (by omega))) _ _ 8 h.fr_lt {hF(8, 8)}\n"
          f"      (Or.inl (by omega)))\n")


    sg.extra = save_extra
    SEGS.append(sg)

    # stail: __pt_el0_sync words 40, 41
    sg = Seg("st", "TailPre r W y", "y : XState", "syncLo", 40, "ptEl0SyncCode", SYNC, None)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
    sg.bases, sg.bound = {}, {}
    sg.add("movz", 1, 0)
    sg.add("b", boff(A_SYNC + 4 * 41, A_LEAVE), "leaveLo", 0)
    SEGS.append(sg)

    # leave: __pt_leave_user
    sg = Seg("le", "LeavePre r W y k", "y : XState) (k : Kctx", "leaveLo", 0, "ptLeaveUserCode", LEAVE, None)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState} {k : Kctx}"
    sg.bases = {"K": ("leC y", "sp", "(le_sp (y := y) h)", "leave_rd")}
    sg.bound = {"leC y": ("h.kc_lt", 176, "h.kc_al")}


    def kr(i, o):
        return f"kctx_rd h.kctx {i} {o} (by decide) rfl"


    sg.add("ldrX", 9, "K", 8, "k.fpcr", kr(1, 8))
    sg.add("msr", FPCR, 9, "k.fpcr")
    for i in range(6):
        a = 19 + 2 * i
        o = 16 + 16 * i
        sg.add("ldpX", a, a + 1, "K", o, f"k.x {a}", f"k.x {a + 1}", kr(2 + 2 * i, o), kr(3 + 2 * i, f"({o} + 8)"))
    for i in range(4):
        a = 8 + 2 * i
        o = 112 + 16 * i
        sg.add("ldpD", a, a + 1, "K", o, f"k.d {a}", f"k.d {a + 1}", kr(14 + 2 * i, o), kr(15 + 2 * i, f"({o} + 8)"))
    sg.add("addsp", 176)
    sg.add("movReg", 0, 1)
    sg.add("ret")
    SEGS.append(sg)

    # icall: __pt_el0_irq words 40-43
    sg = Seg("ic", "ICallPre r W y", "y : XState", "irqLo", 40, "ptEl0IrqCode", IRQ, None)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
    sg.bases, sg.bound = {}, {}
    sg.add("movReg", 20, 0)
    sg.add("movFromSP", 19)
    sg.add("mrs", 0, TPIDR1, "y.core.sys.TPIDR_EL1")
    IRQ_STACK_TOP = A_IRQ + 4 * 43 + 4 * (IRQ[43] & 0x3ffffff)
    assert IRQ_STACK_TOP == 0x4008bb50
    sg.add("bl", boff(A_IRQ + 4 * 43, IRQ_STACK_TOP), "irqStackTop", 0)
    SEGS.append(sg)

    # res0 / res1: __pt_el0_irq from word 49
    sg = Seg("rz", "ResPre r W y", "y : XState", "irqLo", 49, "ptEl0IrqCode", IRQ, None)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
    sg.bases, sg.bound = {}, {}
    sg.add("cbnzNot")
    sg.add("movReg", 0, 20)
    sg.add("b", boff(A_IRQ + 4 * 51, A_ERET), "eretLo", 0)
    SEGS.append(sg)

    sg = Seg("rn", "ResPre r W y", "y : XState", "irqLo", 49, "ptEl0IrqCode", IRQ, None)
    sg.vars = "{r : State} {W : Nat → Prop} {y : XState}"
    sg.bases, sg.bound = {}, {}
    sg.add("cbnzTaken", "(BitVec.ofNat 64 12)", "irqLo", 52)
    sg.add("movz", 1, 1)
    sg.add("b", boff(A_IRQ + 4 * 53, A_LEAVE), "leaveLo", 0)
    SEGS.append(sg)



if __name__ == "__main__":
    main()
