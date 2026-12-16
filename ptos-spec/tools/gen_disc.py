"""Generate the discipline certificates of the functions of a call closure
(`ptos-spec/PtOs/Disc.lean`): for each function, the abstract state at every
instruction reachable from its entry, as the transfer `Disc.tfW` computes
it, joined at merge points; and the obligations that compose them
(`PtOs/DiscCompose.lean`).

Usage (from the repository root):

    python3 ptos-spec/tools/gen_disc.py CLOSURE.cfg BINDIR OUTDIR

`CLOSURE.cfg` is the closure `arm64-oracle closure` writes (its functions,
their blocks and calls, the sinks: the calls that do not return; the context
switch); `BINDIR` holds each function's extracted words (`<Module>.lean`).
The functions are processed callees first, so that each one's stack bound
covers the frames of the calls it makes. For each function `f` the output
`OUTDIR/<Module>.lean` defines `fFn : Disc.Fn` (its code, stack bound,
certificate, which calls return, the context switch, its callees' stack
bounds, the out-parameters of its calls, the stores A1 is assumed of) and
proves `f_check : checkList fFn fFn.cert = true` by evaluation, one theorem
per chunk; `OUTDIR/Closure.lean` defines the obligations of a call of each
function and proves, for each call edge, that they discharge its contract.

The decoder below mirrors `arm64/model/Arm64/Decode.lean` and the two
SIMD&FP extensions of `FpExt.lean` (`decodeFpPair`, `decodeSimd`) for what
the transfer looks at (the class of an instruction, its registers, and for
data processing the registers it reads); the transfer mirrors `Disc.tfW`
(`fact`, `frameTF`, `tpStore`, `cellLoad`, `tfO`), including
`PerCpu::current` (`cur`), the provenance check (`taint_ok`, `taint_next`:
`Disc.taintOk`, `Disc.taintNext`) and the list of stores A1 is assumed of
(`fA1`). A mismatch cannot make a wrong theorem: the Lean check would fail.
"""
import re
import sys


def fld(w, lo, n):
    return (w >> lo) & ((1 << n) - 1)


def bit(w, i):
    return (w >> i) & 1 == 1


def sext64(bits, v):
    v &= (1 << bits) - 1
    if v >> (bits - 1):
        v -= 1 << bits
    return v % (1 << 64)


def ones(n):
    return (1 << n) - 1


def decode_bit_masks(immN, imms, immr, immediate, M):
    v = immN * 64 + (63 - imms)
    if v == 0:
        return None
    ln = v.bit_length() - 1
    if ln < 1:
        return None
    if M < (1 << ln):
        return None
    levels = ones(ln)
    if immediate and (imms & levels) == levels:
        return None
    return True


def dsz(sf):
    return 64 if sf else 32


# Instructions are tuples (KIND, dict).
def I(kind, **kw):
    return (kind, kw)


UNDEF = I("UNDEFINED")


def decode_dpimm(w):
    sf = bit(w, 31)
    op = fld(w, 23, 3)
    d = fld(w, 0, 5)
    n = fld(w, 5, 5)
    if op < 2:
        return I("ADR", d=d)
    if op == 2:
        return I("ADD_SUB_IMM", sf=sf, sub=bit(w, 30), S=bit(w, 29), d=d, n=n,
                 imm=fld(w, 10, 12) * (4096 if bit(w, 22) else 1), src=[n])
    if op == 4:
        N = fld(w, 22, 1)
        if not sf and N == 1:
            return UNDEF
        if decode_bit_masks(N, fld(w, 10, 6), fld(w, 16, 6), True, dsz(sf)) is None:
            return UNDEF
        opc = fld(w, 29, 2)
        return I("LOGICAL_IMM", sf=sf, S=(opc == 3), d=d, n=n, src=[n])
    if op == 5:
        opc = fld(w, 29, 2)
        hw = fld(w, 21, 2)
        if opc == 1:
            return UNDEF
        if not sf and 2 <= hw:
            return UNDEF
        return I("MOVE_WIDE", d=d, src=[d] if opc == 3 else [])
    if op == 6:
        opc = fld(w, 29, 2)
        N = fld(w, 22, 1)
        immr = fld(w, 16, 6)
        imms = fld(w, 10, 6)
        if opc == 3:
            return UNDEF
        if sf and N == 0:
            return UNDEF
        if not sf and (N == 1 or 32 <= immr or 32 <= imms):
            return UNDEF
        if decode_bit_masks(N, imms, immr, False, dsz(sf)) is None:
            return UNDEF
        return I("BITFIELD", d=d, src=[n, d] if opc == 1 else [n])
    if op == 7:
        imms = fld(w, 10, 6)
        if fld(w, 29, 2) != 0 or bit(w, 21):
            return UNDEF
        if bit(w, 22) != sf:
            return UNDEF
        if not sf and 32 <= imms:
            return UNDEF
        return I("EXTR", d=d, src=[n, fld(w, 16, 5)])
    return UNDEF


def sreg(op0, op1, crn, crm, op2):
    return op0 * 16384 + op1 * 2048 + crn * 128 + crm * 8 + op2


def decode_system(w):
    L = bit(w, 21)
    op0 = fld(w, 19, 2)
    op1 = fld(w, 16, 3)
    crn = fld(w, 12, 4)
    crm = fld(w, 8, 4)
    op2 = fld(w, 5, 3)
    t = fld(w, 0, 5)
    if op0 == 0:
        if L:
            return UNDEF
        if crn == 2 and op1 == 3 and t == 31:
            return I("WFX") if (crm == 0 and op2 in (2, 3)) else I("NOP")
        if crn == 3 and op1 == 3 and t == 31:
            if op2 == 2:
                return I("CLREX")
            if op2 in (4, 5, 6):
                return I("NOP")
            return UNDEF
        if crn == 4 and t == 31:
            if op1 == 3 and op2 == 6:
                return I("MSR_IMM", field="DAIFSet")
            if op1 == 3 and op2 == 7:
                return I("MSR_IMM", field="DAIFClr")
            if op1 == 0 and op2 == 5:
                return I("MSR_IMM", field="SPSel")
            return UNDEF
        return UNDEF
    if op0 == 1:
        if L:
            return UNDEF
        if crn == 8 and op1 == 0 and crm in (3, 7):
            return I("TLBI") if op2 in (0, 1, 2, 3, 5, 7) else UNDEF
        if crn == 7:
            if op1 == 0 and crm in (1, 5) and op2 == 0:
                return I("NOP")
            if op1 == 3 and crm == 5 and op2 == 1:
                return I("NOP")
            if op1 == 0 and crm == 6 and op2 in (1, 2):
                return I("NOP")
            if op1 == 0 and crm in (10, 14) and op2 == 2:
                return I("NOP")
            if op1 == 3 and crm in (10, 11, 14) and op2 == 1:
                return I("NOP")
            return UNDEF
        return UNDEF
    if L:
        return I("MRS", t=t, key=fld(w, 5, 16))
    return I("MSR_REG", key=fld(w, 5, 16), t=t)


def decode_branchsys(w, pc):
    if fld(w, 26, 5) == 5:
        return I("B", link=bit(w, 31), off=sext64(28, fld(w, 0, 26) * 4))
    if fld(w, 25, 6) == 0x1a:
        return I("CBZ", off=sext64(21, fld(w, 5, 19) * 4))
    if fld(w, 25, 6) == 0x1b:
        return I("TBZ", off=sext64(16, fld(w, 5, 14) * 4))
    if fld(w, 24, 8) == 0x54:
        if bit(w, 4):
            return UNDEF
        return I("B_COND", off=sext64(21, fld(w, 5, 19) * 4))
    if fld(w, 24, 8) == 0xd4:
        opc = fld(w, 21, 3)
        LL = fld(w, 0, 2)
        if fld(w, 2, 3) != 0:
            return UNDEF
        if opc == 0 and LL == 1:
            return I("SVC")
        if opc == 1 and LL == 0:
            return I("BRK")
        return UNDEF
    if fld(w, 22, 10) == 0x354:
        return decode_system(w)
    if fld(w, 25, 7) == 0x6b:
        opc = fld(w, 21, 4)
        n = fld(w, 5, 5)
        if fld(w, 16, 5) != 31 or fld(w, 10, 6) != 0 or fld(w, 0, 5) != 0:
            return UNDEF
        if opc == 0:
            return I("BRANCH_REG", bk="BR", n=n)
        if opc == 1:
            return I("BRANCH_REG", bk="BLR", n=n)
        if opc == 2:
            return I("BRANCH_REG", bk="RET", n=n)
        if opc == 4 and n == 31:
            return I("ERET")
        return UNDEF
    return UNDEF


def decode_ldstreg(w):
    size = fld(w, 30, 2)
    opc = fld(w, 22, 2)
    t = fld(w, 0, 5)
    n = fld(w, 5, 5)
    if bit(w, 24):
        mode = ("imm", fld(w, 10, 12) * (1 << size), False, False)
        pf = True
    elif not bit(w, 21):
        imm9 = sext64(9, fld(w, 12, 9))
        idx = fld(w, 10, 2)
        if idx == 0:
            mode, pf = ("imm", imm9, False, False), True
        elif idx == 1:
            mode, pf = ("imm", imm9, True, True), False
        elif idx == 3:
            mode, pf = ("imm", imm9, True, False), False
        else:
            return UNDEF
    elif fld(w, 10, 2) == 2:
        option = fld(w, 13, 3)
        if option % 4 < 2:
            return UNDEF
        mode, pf = ("reg",), True
    else:
        return UNDEF
    rs = 64 if size == 3 else 32
    if opc == 0:
        return I("LDST", op="STORE", size=size, sg=False, rs=rs, t=t, n=n, am=mode, ord=False)
    if opc == 1:
        return I("LDST", op="LOAD", size=size, sg=False, rs=rs, t=t, n=n, am=mode, ord=False)
    if opc == 2:
        if size == 3:
            return I("NOP") if pf else UNDEF
        return I("LDST", op="LOAD", size=size, sg=True, rs=64, t=t, n=n, am=mode, ord=False)
    if size < 2:
        return I("LDST", op="LOAD", size=size, sg=True, rs=32, t=t, n=n, am=mode, ord=False)
    return UNDEF


def decode_ldst(w):
    size = fld(w, 30, 2)
    t = fld(w, 0, 5)
    n = fld(w, 5, 5)
    if bit(w, 26):
        return UNDEF
    if fld(w, 24, 6) == 8:
        L = bit(w, 22)
        if bit(w, 21):
            return UNDEF
        if not bit(w, 23):
            return I("LDXR", t=t, n=n) if L else I("STXR", st=fld(w, 16, 5), t=t, n=n)
        if not bit(w, 15):
            return UNDEF
        return I("LDST", op="LOAD" if L else "STORE", size=size, sg=False, rs=64 if size == 3 else 32, t=t, n=n,
                 am=("imm", 0, False, False), ord=True)
    if fld(w, 27, 3) == 3 and fld(w, 24, 2) == 0:
        return I("NOP") if size == 3 else I("LDR_LIT", t=t)
    if fld(w, 27, 3) == 5:
        L = bit(w, 22)
        mode = fld(w, 23, 3)
        if size == 3 or 4 <= mode:
            return UNDEF
        if size == 1 and (not L or mode == 0):
            return UNDEF
        scale = 3 if size == 2 else 2
        off = (sext64(7, fld(w, 15, 7)) * (1 << scale)) % (1 << 64)
        return I("LDST_PAIR", op="LOAD" if L else "STORE", size=scale, sg=(size == 1), t=t, t2=fld(w, 10, 5), n=n,
                 off=off, wb=(mode in (1, 3)), post=(mode == 1))
    if fld(w, 27, 3) == 7:
        return decode_ldstreg(w)
    return UNDEF


def decode_dpreg(w):
    sf = bit(w, 31)
    op = bit(w, 30)
    S = bit(w, 29)
    d = fld(w, 0, 5)
    m = fld(w, 16, 5)
    if not bit(w, 28):
        shift = fld(w, 22, 2)
        imm6 = fld(w, 10, 6)
        if not bit(w, 24):
            if not sf and 32 <= imm6:
                return UNDEF
            return I("LOGICAL_SHIFT", d=d, n=fld(w, 5, 5), m=m, sf=sf, opc=fld(w, 29, 2), inv=bit(w, 21), shift=shift, imm6=imm6, src=[fld(w, 5, 5), m])
        if not bit(w, 21):
            if shift == 3:
                return UNDEF
            if not sf and 32 <= imm6:
                return UNDEF
            return I("ADD_SUB_SHIFT", d=d, src=[fld(w, 5, 5), m])
        imm3 = fld(w, 10, 3)
        if shift != 0 or 4 < imm3:
            return UNDEF
        return I("ADD_SUB_EXT", sf=sf, S=S, d=d, n=fld(w, 5, 5), src=[fld(w, 5, 5), m])
    op2 = fld(w, 21, 4)
    if op2 == 0:
        return I("ADC_SBC", d=d, src=[fld(w, 5, 5), m]) if fld(w, 10, 6) == 0 else UNDEF
    if op2 == 2:
        if not S or bit(w, 10) or bit(w, 4):
            return UNDEF
        return I("CCMP")
    if op2 == 4:
        if S or bit(w, 11):
            return UNDEF
        return I("CSEL", d=d, src=[fld(w, 5, 5), m])
    if op2 == 6:
        opcode = fld(w, 10, 6)
        if S:
            return UNDEF
        if op:
            if m != 0:
                return UNDEF
            if opcode in (0, 1, 2, 4, 5):
                return I("RBIT", d=d, src=[fld(w, 5, 5)])
            if opcode == 3:
                return I("RBIT", d=d, src=[fld(w, 5, 5)]) if sf else UNDEF
            return UNDEF
        if opcode in (2, 3, 8, 9, 10, 11):
            return I("SHIFTV", d=d, src=[fld(w, 5, 5), m])
        return UNDEF
    if 8 <= op2:
        op31 = fld(w, 21, 3)
        o0 = bit(w, 15)
        if fld(w, 29, 2) != 0:
            return UNDEF
        if op31 == 0:
            return I("MADD_MSUB", d=d, src=[fld(w, 5, 5), m, fld(w, 10, 5)])
        if not sf:
            return UNDEF
        if op31 in (1, 5):
            return I("MADDL", d=d, src=[fld(w, 5, 5), m, fld(w, 10, 5)])
        if op31 in (2, 6) and not o0:
            return I("MULH", d=d, src=[fld(w, 5, 5), m])
        return UNDEF
    return UNDEF


def decode(w, pc=0):
    op0 = fld(w, 25, 4)
    if op0 // 2 == 4:
        return decode_dpimm(w)
    if op0 // 2 == 5:
        return decode_branchsys(w, pc)
    if op0 % 2 == 0 and (op0 // 4) % 2 == 1:
        return decode_ldst(w)
    if op0 % 8 == 5:
        return decode_dpreg(w)
    return UNDEF


def is_fp_pair(w):
    return fld(w, 23, 9) in (0xda, 0x15a)


def fp_pair(w):
    """`Arm64.decodeFpPair`: (load, n) or None."""
    if is_fp_pair(w):
        return (bit(w, 22), fld(w, 5, 5))
    return None


def decode_simd(w):
    """`Arm64.decodeSimd`: ('ldstQ', load, n) | ('dupD',) | ('dpairWb', load, n) | None."""
    if fld(w, 22, 10) in (0xf6, 0xf7):
        return ("ldstQ", bit(w, 22), fld(w, 5, 5))
    if fld(w, 21, 11) == 0x2f0 and fld(w, 10, 6) == 1 and fld(w, 16, 4) == 8:
        return ("dupD",)
    if fld(w, 23, 9) in (0xd9, 0xdb):
        return ("dpairWb", bit(w, 22), fld(w, 5, 5))
    return None


def tf_simd(j, a, a1):
    """`Disc.tfS`."""
    if j[0] == "ldstQ":
        return ("next", a) if (j[1] or (a1 and j[2] < 31)) else ("bad",)
    if j[0] == "dupD":
        return ("next", a)
    n = j[2]
    if n < 31 and (j[1] or a1):
        return ("next", a.w(regs={k: v for k, v in a.regs.items() if k != n}))
    return ("bad",)


PLAIN_KEYS = {sreg(3, 3, 4, 2, 0), sreg(3, 3, 4, 2, 1), sreg(3, 3, 14, 2, 0), sreg(3, 3, 14, 2, 1), sreg(3, 3, 14, 2, 2),
              sreg(3, 3, 14, 3, 0), sreg(3, 3, 14, 3, 1), sreg(3, 3, 14, 3, 2)}


def simple_dst(i):
    k, f = i
    if k in ("ADD_SUB_IMM", "ADD_SUB_EXT", "LOGICAL_IMM"):
        return f["d"] if (f["d"] < 31 or f["S"]) else None
    if k in ("ADD_SUB_SHIFT", "ADC_SBC", "LOGICAL_SHIFT", "MOVE_WIDE", "BITFIELD", "EXTR", "SHIFTV", "RBIT", "MADD_MSUB",
             "MADDL", "MULH", "CSEL", "ADR"):
        return f["d"]
    if k in ("CCMP", "NOP", "WFX", "CLREX"):
        return 31
    if k == "LDR_LIT":
        return f["t"]
    if k == "MRS":
        return f["t"]
    if k == "MSR_REG":
        return 31 if f["key"] in PLAIN_KEYS else None
    if k == "MSR_IMM":
        return 31 if f["field"] in ("DAIFSet", "DAIFClr") else None
    return None


def mem_dst(i):
    k, f = i
    if k == "LDST":
        if f["n"] >= 31:
            return None
        am = f["am"]
        wb = [f["n"]] if (am[0] == "imm" and am[2]) else []
        return ([f["t"]] + wb) if f["op"] == "LOAD" else wb
    if k == "LDST_PAIR":
        if f["n"] >= 31:
            return None
        wb = [f["n"]] if f["wb"] else []
        return ([f["t"], f["t2"]] + wb) if f["op"] == "LOAD" else wb
    if k == "LDXR":
        return [f["t"]] if f["n"] < 31 else None
    if k == "STXR":
        return [f["st"]] if f["n"] < 31 else None
    return None


class AS:
    def __init__(self, d, regs, slots, cur=True, sp=()):
        self.d, self.regs, self.slots = d, dict(regs), dict(slots)
        self.cur, self.sp = cur, frozenset(sp)

    def key(self):
        return (self.d, tuple(sorted(self.regs.items())), tuple(sorted(self.slots.items())), self.cur,
                tuple(sorted(self.sp)))

    def w(self, d=None, regs=None, slots=None, cur=None, sp=None):
        return AS(self.d if d is None else d, self.regs if regs is None else regs,
                  self.slots if slots is None else slots, self.cur if cur is None else cur,
                  self.sp if sp is None else sp)

    def __eq__(self, o):
        return self.key() == o.key()


def kill(slots, q, n):
    return {o: k for o, k in slots.items() if not (q < o + n and o < q + 8)}


# The pseudo-registers of `Disc.Env.x`: the entry value of `PerCpu::current`
# and `TPIDR_EL1`; `K_FP + q` is the value `SP₀ - q` (a pointer into the
# function's own frame).
K_CUR = 32
K_TP = 33
K_FP = 64
TP_KEY = sreg(3, 0, 13, 0, 4)
PCPU_SIZE = 0xf8
M64 = 1 << 64


def fp_of(a, n):
    """The offset `q` below `SP₀` of the pointer `x_n` holds, if it is one (`Disc.fpOf`)."""
    k = a.regs.get(n)
    return k - K_FP if (n < 31 and k is not None and k >= K_FP) else None


def sp_store(a, q, t):
    s = kill(a.slots, q, 8)
    if t < 31 and t in a.regs:
        s[q] = a.regs[t]
    return a.w(slots=s)


def sp_load(a, q, t):
    r = {j: k for j, k in a.regs.items() if j != t}
    if q in a.slots and t < 31:
        r[t] = a.slots[q]
    return a.w(regs=r)


def is_store(i):
    k, f = i
    return (k in ("LDST", "LDST_PAIR") and f["op"] == "STORE") or k == "STXR"


def tp_store(i, a):
    """Disc.tpStore: a store at `TPIDR_EL1 + off` inside the `PerCpu`."""
    k, f = i
    if k != "LDST" or f["op"] != "STORE":
        return None
    am = f["am"]
    if am[0] != "imm" or am[2] or am[3] or f["ord"] or f["n"] >= 31 or a.regs.get(f["n"]) != K_TP:
        return None
    size, off = f["size"], am[1]
    ln = 1 << size
    if off % ln != 0 or off + ln > PCPU_SIZE:
        return None
    if off + ln <= 8 or 16 <= off:
        cur = a.cur
    else:
        cur = size == 3 and off == 8 and f["t"] < 31 and a.regs.get(f["t"]) == K_CUR
    return a.w(cur=cur)


def cell_load(i, a, regs):
    k, f = i
    if k == "LDST" and f["op"] == "LOAD":
        am = f["am"]
        if f["size"] == 3 and not f["sg"] and f["rs"] == 64 and not f["ord"] and am[0] == "imm" and not am[2] \
                and not am[3] and f["n"] < 31 and a.regs.get(f["n"]) == K_TP and am[1] == 8 and a.cur \
                and f["t"] < 31 and f["n"] != f["t"]:
            regs = dict(regs)
            regs[f["t"]] = K_CUR
    return regs


def new_fact(D, i, a):
    """`Disc.newFact`: the fact an instruction of the simple class establishes
    about its destination: `MRS Xt, TPIDR_EL1`, `MOV Xd, Xm` (a copy), and
    `ADD`/`SUB Xd, SP|Xn, #imm` of a pointer into the frame."""
    k, f = i
    if k == "MRS":
        return (f["t"], K_TP) if (f["key"] == TP_KEY and f["t"] < 31) else None
    if k == "LOGICAL_SHIFT":
        if f["sf"] and f["opc"] == 1 and not f["inv"] and f["n"] == 31 and f["shift"] == 0 and f["imm6"] == 0 \
                and f["d"] < 31 and f["m"] < 31 and f["m"] in a.regs:
            return (f["d"], a.regs[f["m"]])
        return None
    if k == "ADD_SUB_IMM":
        if not f["sf"] or f["S"] or f["d"] >= 31:
            return None
        n, imm = f["n"], f["imm"]
        q = a.d if n == 31 else fp_of(a, n)
        if q is None or q > D:
            return None
        if f["sub"]:
            return (f["d"], K_FP + q + imm) if q + imm <= D else None
        return (f["d"], K_FP + q - imm) if imm <= q else None
    return None


def base_q(a, n):
    """`Disc.baseQ`."""
    return a.d if n == 31 else fp_of(a, n)


def pop_as(b, d2, slots):
    """`Disc.popAS`."""
    return b.w(d=d2, slots={o: k for o, k in slots.items() if o <= d2})


def frame(D, i, a):
    """`Disc.frameTF`: a load or store through `SP` or through a register
    holding a pointer into the frame. None: not one; ('bad',); ('next', a')."""
    k, f = i
    if k == "LDST":
        qb = base_q(a, f["n"])
        if qb is None:
            return None
        am = f["am"]
        if am[0] != "imm":
            return ("bad",)
        off, wb, post = am[1], am[2], am[3]
        n, t, size = f["n"], f["t"], f["size"]
        if f["ord"] or D < qb:
            return ("bad",)
        q = max(qb - off, 0)
        if f["op"] == "STORE":
            if not wb and not post:
                if size < 4 and off <= qb and (1 << size) <= q <= a.d and q % (1 << size) == 0:
                    if size == 3:
                        return ("next", sp_store(a, q, t))
                    return ("next", a.w(slots=kill(a.slots, q, 1 << size)))
                return ("bad",)
            d2 = a.d + (M64 - off)
            if n == 31 and size == 3 and wb and not post and 0 < off and d2 <= D and d2 % 8 == 0:
                return ("next", sp_store(a.w(d=d2), d2, t))
            return ("bad",)
        if not wb and not post:
            if size == 3 and not f["sg"] and f["rs"] == 64 and off <= qb and 8 <= q <= a.d and q % 8 == 0:
                return ("next", sp_load(a, q, t))
            return ("next", a.w(regs={j: kk for j, kk in a.regs.items() if j != t}))
        if n == 31 and size == 3 and not f["sg"] and f["rs"] == 64 and wb and post and off <= a.d and 8 <= a.d \
                and a.d % 8 == 0:
            return ("next", pop_as(sp_load(a, a.d, t), a.d - off, a.slots))
        return ("bad",)
    if k == "LDST_PAIR":
        qb = base_q(a, f["n"])
        if qb is None:
            return None
        n, t, t2, off, wb, post = f["n"], f["t"], f["t2"], f["off"], f["wb"], f["post"]
        if not (f["size"] == 3 and not f["sg"] and qb <= D):
            return ("bad",)
        if not wb and not post:
            q = max(qb - off, 0)
            if off <= qb and 16 <= q <= a.d and q % 8 == 0:
                if f["op"] == "STORE":
                    return ("next", sp_store(sp_store(a, q, t), q - 8, t2))
                return ("next", sp_load(sp_load(a, q, t), q - 8, t2))
            return ("bad",)
        if f["op"] == "STORE":
            d2 = a.d + (M64 - off)
            if n == 31 and wb and not post and 0 < off and d2 <= D and d2 % 8 == 0 and 16 <= d2:
                return ("next", sp_store(sp_store(a.w(d=d2), d2, t), d2 - 8, t2))
            return ("bad",)
        if n == 31 and wb and post and off <= a.d and 16 <= a.d and a.d % 8 == 0:
            return ("next", pop_as(sp_load(sp_load(a, a.d, t), a.d - 8, t2), a.d - off, a.slots))
        return ("bad",)
    return None


def tf(D, pc, w, a, a1):
    """Disc.tfW: ('next', a') | ('br', t) | ('cbr', t) | ('call', t or None) | ('ret',) | ('stop',) | ('bad',)."""
    p = fp_pair(w)
    if p is not None:
        return ("next", a) if (p[0] or (a1 and p[1] < 31)) else ("bad",)
    j = decode_simd(w)
    if j is not None:
        return tf_simd(j, a, a1)
    i = decode(w, pc)
    d = simple_dst(i)
    if d is not None:
        r = {j: k for j, k in a.regs.items() if j != d}
        nf = new_fact(D, i, a)
        if nf is not None:
            r[nf[0]] = nf[1]
        return ("next", a.w(regs=r))
    fr = frame(D, i, a)
    if fr is not None:
        return fr
    ws = mem_dst(i)
    if ws is not None:
        r = {j: k for j, k in a.regs.items() if j not in ws}
        if is_store(i):
            if a1:
                return ("next", a.w(regs=r))
            b = tp_store(i, a)
            return ("next", b) if b is not None else ("bad",)
        return ("next", a.w(regs=cell_load(i, a, r)))
    k, f = i
    if k == "ADD_SUB_IMM":
        if f["sf"] and not f["S"] and f["d"] == 31 and f["n"] == 31:
            imm = f["imm"]
            if f["sub"]:
                return ("next", a.w(d=a.d + imm)) if a.d + imm <= D else ("bad",)
            if imm <= a.d:
                nd = a.d - imm
                return ("next", a.w(d=nd, slots={o: v for o, v in a.slots.items() if o <= nd}))
        return ("bad",)
    if k == "B":
        t = (pc + f["off"]) % (1 << 64)
        return ("call", t) if f["link"] else ("br", t)
    if k in ("B_COND", "CBZ", "TBZ"):
        return ("cbr", (pc + f["off"]) % (1 << 64))
    if k == "BRANCH_REG":
        if f["bk"] == "RET":
            return ("ret",) if f["n"] == 30 else ("bad",)
        if f["bk"] == "BLR":
            return ("call", None)
        return ("bad",)
    if k == "MSR_REG" and f["key"] == sreg(3, 0, 2, 0, 0):
        return ("next", a)
    if k in ("SVC", "BRK", "UNDEFINED"):
        return ("stop",)
    return ("bad",)


def is_frame(D, i, a):
    return frame(D, i, a) is not None


def wants_a1(D, w, pc, a):
    """The stores A1 is assumed of: those through a register that is neither
    `SP` nor a pointer into the frame, and are not `TPIDR_EL1 + imm` stores
    inside the `PerCpu`."""
    p = fp_pair(w)
    if p is not None:
        return not p[0]
    j = decode_simd(w)
    if j is not None:
        return j[0] != "dupD" and not j[1]
    i = decode(w, pc)
    if simple_dst(i) is not None or is_frame(D, i, a) or mem_dst(i) is None or not is_store(i):
        return False
    return tp_store(i, a) is None


# Provenance: the registers that may hold a value derived from `SP` other
# than the exactly known pointers into the frame, and (`TS + o`) the 8-byte
# blocks of the frame (`[SP₀ - o, SP₀ - o + 8)`) that may hold one
# (`Disc.taintNext`, `Disc.taintOk`).
TS = 64


def reads_sp(i):
    k, f = i
    return k in ("ADD_SUB_IMM", "ADD_SUB_EXT") and f["n"] == 31


def src_regs(i):
    k, f = i
    return f.get("src", [])


def loaded(i):
    k, f = i
    if k == "LDST" and f["op"] == "LOAD":
        return [f["t"]]
    if k == "LDST_PAIR" and f["op"] == "LOAD":
        return [f["t"], f["t2"]]
    if k in ("LDXR", "LDR_LIT"):
        return [f["t"]]
    return []


def stored(i):
    k, f = i
    if k == "LDST" and f["op"] == "STORE":
        return [f["t"]]
    if k == "LDST_PAIR" and f["op"] == "STORE":
        return [f["t"], f["t2"]]
    if k == "STXR":
        return [f["t"]]
    return []


def base_of(i):
    k, f = i
    if k in ("LDST", "LDST_PAIR", "LDXR", "STXR"):
        return f["n"]
    return None


def fp_regs(a):
    return {j for j, k in a.regs.items() if k >= K_FP}


def up8(q):
    return q + (8 - q % 8) % 8


def accesses(i, a):
    """`Disc.frameAcc`: (register, offset below SP₀, bytes, is a store)."""
    k, f = i
    st = f.get("op") == "STORE"
    qb = base_q(a, f["n"])
    if k == "LDST":
        am = f["am"]
        if am[0] != "imm":
            return []
        off, wb, post = am[1], am[2], am[3]
        if not wb:
            q = max(qb - off, 0) if qb is not None else 0
        elif post:
            q = a.d
        else:
            q = a.d + (M64 - off)
        return [(f["t"], q, 1 << f["size"], st)]
    ln = 1 << f["size"]
    if not f["wb"]:
        q = max(qb - f["off"], 0) if qb is not None else 0
    elif f["post"]:
        q = a.d
    else:
        q = a.d + (M64 - f["off"])
    return [(f["t"], q, ln, st), (f["t2"], max(q - ln, 0), ln, st)]


def spish(a, j):
    return j < 31 and (j in a.sp or fp_of(a, j) is not None)


def any_slot(sp):
    return any(j >= TS for j in sp)


def taint_next(D, w, pc, a, a2):
    """`Disc.taintNext` (`a2`: the abstract state after the word)."""
    if is_fp_pair(w) or decode_simd(w) is not None:
        return a.sp
    i = decode(w, pc)
    d = simple_dst(i)
    if d is not None:
        s = {j for j in a.sp if j != d}
        if d < 31 and fp_of(a2, d) is None and (reads_sp(i) or any(spish(a, r) for r in src_regs(i))):
            s.add(d)
        return frozenset(s)
    s = {j for j in a.sp if j not in loaded(i)}
    if is_frame(D, i, a):
        for (t, q, ln, st) in accesses(i, a):
            o = TS + up8(q)
            if st:
                if spish(a, t):
                    s.add(o)
                elif ln == 8 and q % 8 == 0:
                    s.discard(o)
            elif t < 31 and fp_of(a2, t) is None and (o in a.sp or (any_slot(a.sp) and not (ln <= q <= a.d))):
                s.add(t)
        return frozenset(s)
    n = base_of(i)
    if n is not None and spish(a, n) and any_slot(a.sp):
        s |= {t for t in loaded(i) if t < 31}
    return frozenset(s)


def taint_ok(D, w, pc, a):
    """`Disc.taintOk`."""
    p = fp_pair(w)
    if p is not None:
        return p[0] or not spish(a, p[1])
    j = decode_simd(w)
    if j is not None:
        return j[0] == "dupD" or j[1] or not spish(a, j[2])
    i = decode(w, pc)
    if simple_dst(i) is not None or is_frame(D, i, a):
        return True
    if any(t in a.sp for t in stored(i)):
        return False
    n = base_of(i)
    if is_store(i) and n is not None and spish(a, n):
        return False
    return not any(fp_of(a, t) is not None for t in stored(i))


def meet(a, b):
    if a.d != b.d:
        raise SystemExit(f"stack depth differs at a join: {a.d} vs {b.d}")
    return AS(a.d, {j: k for j, k in a.regs.items() if b.regs.get(j) == k},
              {o: k for o, k in a.slots.items() if b.slots.get(o) == k}, a.cur and b.cur, a.sp | b.sp)


CS = list(range(19, 31))


def exit_ok(a):
    return a.d == 0 and all(a.regs.get(j) == j for j in CS) and a.cur and all(j >= 8 for j in a.sp) and \
        all(a.regs.get(j, 0) < K_FP for j in range(8))


def windows_ok(a, outs):
    """The out-parameters of a call: each register holds a pointer into the
    live frame with room for the bytes the callee may write."""
    for (j, n) in outs:
        q = fp_of(a, j)
        if q is None or not (j < 30 and n <= q <= a.d):
            return False
    return True


def after_call(a, sw, outs):
    s = dict(a.slots)
    for (j, n) in outs:
        q = fp_of(a, j)
        if q is not None:
            s = kill(s, q, n)
    return a.w(regs={j: k for j, k in a.regs.items() if 19 <= j <= 29}, slots=s, cur=a.cur or sw)


def analyze(base, words, sinks, D, switches, dcs, outs):
    entry = AS(0, {j: j for j in CS}, {})
    tails = set()
    calls = set()
    a1 = set()
    st = {base: entry}
    todo = [base]
    end = base + 4 * len(words)
    need = 0
    while todo:
        pc = todo.pop()
        a = st[pc]
        if not (base <= pc < end):
            raise SystemExit(f"{pc:#x} outside the function")
        w = words[(pc - base) // 4]
        if wants_a1(D, w, pc, a):
            a1.add(pc)
        if not taint_ok(D, w, pc, a):
            raise SystemExit(f"{pc:#x}: an access through, or a store of, a value derived from SP: {a.key()}")
        r = tf(D, pc, w, a, pc in a1)
        succ = []
        if r[0] == "next":
            succ = [(pc + 4, r[1].w(sp=taint_next(D, w, pc, a, r[1])))]
        elif r[0] == "br":
            if base <= r[1] < end:
                succ = [(r[1], a)]
            else:
                # A tail call: the function returns when the callee does.
                if not exit_ok(a) or r[1] in sinks:
                    raise SystemExit(f"{pc:#x}: tail call of {r[1]:#x} without the entry state: {a.key()}")
                tails.add(r[1])
                need = max(need, dcs.get(r[1], 0))
        elif r[0] == "cbr":
            succ = [(r[1], a), (pc + 4, a)]
        elif r[0] == "call":
            if r[1] is None or r[1] not in sinks:
                if any(j < 9 for j in a.sp):
                    raise SystemExit(f"{pc:#x}: a call that returns with a value derived from SP: {a.key()}")
                o = outs.get(pc, [])
                if not windows_ok(a, o):
                    raise SystemExit(f"{pc:#x}: an out-parameter not in the frame: {a.key()}")
                if a.d % 8:
                    raise SystemExit(f"{pc:#x}: a call with SP not 8-aligned")
                calls.add(r[1])
                need = max(need, a.d + dcs.get(r[1], 0))
                succ = [(pc + 4, after_call(a, r[1] in switches, o))]
        elif r[0] == "ret":
            if not exit_ok(a):
                raise SystemExit(f"{pc:#x}: return without the entry state: {a.key()}")
        elif r[0] == "stop":
            pass
        else:
            raise SystemExit(f"{pc:#x}: {w:#010x} not handled ({decode(w, pc)[0]}) in {a.key()}")
        for q, b in succ:
            if q in st:
                m = meet(st[q], b)
                if m != st[q]:
                    st[q] = m
                    todo.append(q)
            else:
                st[q] = b
                todo.append(q)
    return st, tails, a1, calls, need
def lean_as(a):
    regs = ", ".join(f"({j}, {k})" for j, k in sorted(a.regs.items()))
    slots = ", ".join(f"({o}, {k})" for o, k in sorted(a.slots.items()))
    sp = ", ".join(str(j) for j in sorted(a.sp))
    return f"⟨{a.d}, [{regs}], [{slots}], {'true' if a.cur else 'false'}, [{sp}]⟩"


def words_of(path):
    src = open(path).read()
    ws = [int(m, 16) for m in re.findall(r"^  (0x[0-9a-f]{8}),?\s+--", src, re.M)]
    base = int(re.search(r"Addr : BitVec 64 := (0x[0-9a-f]+)", src).group(1), 16)
    code = re.search(r"def (\w+)Code : List", src).group(1)
    ns = re.search(r"^namespace (\S+)", src, re.M).group(1)
    module = re.search(r"([A-Za-z0-9]+)\.lean$", path).group(1)
    return base, ws, code, ns, module


def sinks_of(cfg):
    return {int(m.group(1), 16) for m in re.finditer(r"^sink \S+ ([0-9a-f]+)$", open(cfg).read(), re.M)}


def switches_of(cfg):
    """The context switch (`__pt_switch`): a call of it returns with `PerCpu::current` back at its entry value."""
    return {int(m.group(1), 16) for m in re.finditer(r"^extern __pt_switch ([0-9a-f]+)$", open(cfg).read(), re.M)}




# The out-parameters of the calls that pass a pointer into the caller's
# frame for the callee to write (`Disc.Fn.outs`): `(j, n)`, the `n` bytes
# at the pointer in `x_j`. The callee's composed contract then allows it to
# write those bytes of the caller's frame and no other (`PtOs/DiscCompose.lean`);
# a wrong entry here cannot make a wrong theorem, only an unsatisfiable
# assumption (the callee's narrowed A1). Read off the code:
OUTS = {
    # `RawVec::grow_one` (both instances) → `finish_grow(&mut result, …)`:
    # `add x0, sp, #0x8`; `finish_grow` writes its 24-byte `Result` there
    # (`str x8, [x20]`, `str x10|x22, [x20, #0x8]`, `str x19, [x20, x9]` with
    # `x9` 8 or 16).
    0x4008e6e4: [(0, 24)],
    0x4008e620: [(0, 24)],
    # `make_ready` → `memcpy(dst, src, 7)` with `dst` the 7-byte field of a
    # candidate in its frame (`x0` from `add x0, x26, #0x11` or the spill
    # at `[sp, #0x10]`; `mov w2, #0x7`): `memcpy` writes `x2` bytes at `x0`.
    0x4008a6dc: [(0, 7)],
    0x4008a798: [(0, 7)],
    0x4008a854: [(0, 7)],
    0x4008a910: [(0, 7)],
    0x4008a9ec: [(0, 7)],
    0x4008aac8: [(0, 7)],
    0x4008aba0: [(0, 7)],
}


def funcs_of(cfg):
    """(base name, symbol, address, words) of each function of the closure."""
    return [(m.group(1), m.group(2), int(m.group(3), 16), int(m.group(4)))
            for m in re.finditer(r"^func (\S+) (\S+) ([0-9a-f]+) (\d+)$", open(cfg).read(), re.M)]


def callees_of(cfg, funcs):
    """The functions of the closure each one calls or tail-calls (from its blocks)."""
    addr = {a: n for (n, _, a, _) in funcs}
    out = {n: set() for (n, _, _, _) in funcs}
    cur = None
    for line in open(cfg).read().splitlines():
        m = re.match(r"^func (\S+) ", line)
        if m:
            cur = m.group(1)
            continue
        if line.startswith("block ") and cur is not None:
            for succ in line.split()[3:]:
                m2 = re.match(r"^(?:call|out):([0-9a-f]+)", succ)
                if m2 and int(m2.group(1), 16) in addr:
                    out[cur].add(addr[int(m2.group(1), 16)])
    return out


def lean_name(base):
    return base


def module_of(base):
    return base[0].upper() + base[1:]


def emit(cfg, func, sym, base, words, code, ns, module, D, st, a1, dcs, outs, sinks, switches, out_path, names):
    pcs = sorted(st)
    chunks = [pcs[i:i + 40] for i in range(0, len(pcs), 40)]
    name = func
    o = []
    w = o.append
    w("/-!\n# The discipline certificate of `" + sym + "`\n")
    w(f"Generated by `ptos-spec/tools/gen_disc.py` from `{cfg.split('/')[-1]}`; do not edit.")
    w(f"The abstract state (`PtOs.Disc.AS`) at each of the {len(pcs)} instructions reachable from the")
    w(f"entry of `{func}` (at `{base:#x}`, {len(words)} words), its stack bound {D} (its own frames and")
    w("those of the calls it makes), and the check of each chunk of the certificate by evaluation")
    w("(`decide`).\n-/\n")
    w("import PtOs.Disc")
    w(f"import {ns.split('.')[0]}.Generated.Bin.{module}\n")
    w("namespace PtOs.Disc\n")
    w(f"/-- The calls of `{func}` that return: all but those of the sinks (functions that do not return). -/")
    sinks_txt = " || ".join(f"t == {s:#x}" for s in sorted(sinks)) or "false"
    w(f"def {name}Rets : Option Nat → Bool\n  | .some t => !({sinks_txt})\n  | .none => true\n")
    w(f"/-- The context switch (`__pt_switch`), among the calls of `{func}`. -/")
    sw_txt = " || ".join(f"t == {s:#x}" for s in sorted(switches)) or "false"
    w(f"def {name}Sw : Option Nat → Bool\n  | .some t => {sw_txt}\n  | .none => false\n")
    w(f"/-- The stack bound of each function of the closure `{func}` calls or tail-calls (0 for the")
    w("others: their stack is their contract's). -/")
    body = "".join(f"if t == {t:#x} then {dcs[t]} else " for t in sorted(dcs) if t in names and dcs[t] > 0)
    w(f"def {name}Dc : Option Nat → Nat\n  | .some t => {body}0\n  | .none => 0\n")
    w(f"/-- The out-parameters of the calls of `{func}`: `(j, n)`, the `n` bytes of its frame at the")
    w("pointer `x_j` holds, which the callee may write. -/")
    mine = {pc: outs[pc] for pc in outs if base <= pc < base + 4 * len(words)}
    body = "".join(f"if pc == {pc:#x} then [{', '.join(f'({j}, {n})' for j, n in mine[pc])}] else " for pc in sorted(mine))
    w(f"def {name}Outs (pc : Nat) : List (Nat × Nat) := {body}[]\n")
    w(f"/-- The {len(a1)} stores of `{func}` A1 is assumed of: those through a register that is")
    w("neither `SP` nor a known pointer into the frame and are not `TPIDR_EL1 + imm` stores into the")
    w("`PerCpu` (SIMD&FP stores included). -/")
    a1_txt = ", ".join(f"{p:#x}" for p in sorted(a1))
    w(f"def {name}A1 : List Nat := [{a1_txt}]\n")
    for ci, ch in enumerate(chunks):
        w(f"def {name}Cert{ci} : List (Nat × AS) := [")
        for k, pc in enumerate(ch):
            sep = "," if k + 1 < len(ch) else ""
            w(f"  ({pc:#x}, {lean_as(st[pc])}){sep}")
        w("]\n")
    cat = " ++ ".join(f"{name}Cert{ci}" for ci in range(len(chunks)))
    w(f"/-- The certificate: the abstract state at each reachable instruction. -/")
    w(f"def {name}Cert : List (Nat × AS) := {cat}\n")
    w(f"/-- `{func}`, its certificate and its parameters. -/")
    w(f"def {name}Fn : Fn := ⟨{base:#x}, {D}, {ns}.{code}Code, {name}Cert, {name}Rets, {name}Sw, {name}Dc, {name}Outs,")
    w(f"  {name}A1⟩\n")
    for ci in range(len(chunks)):
        w(f"theorem {name}_check{ci} : checkList {name}Fn {name}Cert{ci} = true := by decide\n")
    w(f"/-- **The certificate checks.** -/")
    w(f"theorem {name}_check : checkList {name}Fn {name}Fn.cert = true :=")
    proof = f"{name}_check{len(chunks) - 1}"
    for ci in range(len(chunks) - 2, -1, -1):
        proof = f"allL_append _ _ _ {name}_check{ci} ({proof})"
    w(f"  {proof}\n")
    w("end PtOs.Disc")
    open(out_path, "w").write("\n".join(o) + "\n")


def emit_closure(cfg, order, info, nwords, callees, out_path):
    """`Closure.lean`: the code of the closure (`CodeAll`), each function's
    descendant ranges, the obligations of a call of each (`Obl`, with its
    checked callees), and for each call edge the theorems that the callee's
    obligations discharge its contract (`kidCall_of_obl`, `kidTail_of_obl`)."""
    rng = {n: (info[n][1], info[n][1] + 4 * nwords[n]) for n in order}
    desc = {}
    for n in order:
        d = {n}
        for k in callees[n]:
            d |= desc[k]
        desc[n] = d
    o = []
    w = o.append
    w("/-!\n# The obligations of the closure of `irq_dispatch` and `schedule_impl`\n")
    w(f"Generated by `ptos-spec/tools/gen_disc.py` from `{cfg.split('/')[-1]}`; do not edit. For each")
    w("function of the closure: its descendant ranges (its code and that of every function it calls,")
    w("transitively), the obligations of a call of it (`Obl`: A1 and A2 on its own steps, and those of")
    w("its calls, recursively for the checked ones), and the theorems that these obligations")
    w("discharge its contract in every caller (`kidCall_of_obl`, `kidTail_of_obl`), the facts about")
    w("each call edge checked by evaluation.\n-/\n")
    w("import PtOs.DiscCompose")
    for n in order:
        w(f"import PtOs.Generated.Disc.{module_of(n)}")
    w("\nnamespace PtOs\n\nopen Arm64\nopen PtOs.Disc\n")
    w("/-- The code of every function of the closure is fetched through the identity map. -/")
    w("def CodeAll (r : State) (W : Nat → Prop) : Prop :=")
    w("  " + " ∧\n    ".join(f"CodeOk r W {n}Fn.B {n}Fn.ws" for n in order))
    w("")
    proj = {}
    for i, n in enumerate(order):
        proj[n] = "hk" + ".2" * i + (".1" if i + 1 < len(order) else "")
    for n in order:
        kids = sorted(callees[n], key=lambda k: info[k][1])
        rs = sorted(rng[k] for k in desc[n])
        w(f"/-- The code of `{n}` and of every function it calls, transitively. -/")
        w(f"def {n}Desc : List (Nat × Nat) := [{', '.join(f'({a:#x}, {b:#x})' for a, b in rs)}]\n")
        w(f"/-- The checked functions `{n}` calls or tail-calls, with their obligations. -/")
        w(f"def {n}Kids : List (Nat × ObT) := [{', '.join(f'({info[k][1]:#x}, {k}Ob)' for k in kids)}]\n")
        w(f"/-- **The obligations of a call of `{n}`.** -/")
        w(f"def {n}Ob : ObT := Obl {n}Fn (kidOf {n}Kids)\n")
        def edge(k, kind):
            if kind == "call":
                return (f"kidCall_of_obl (h := {k}Fn) (Pf := {n}Fn) (kid := kidOf {k}Kids) {k}_check rfl {n}_check rfl rfl rfl\n"
                        f"      (fun r W hk => {proj[k]}) (by decide) (by decide) (by decide) (by decide) (by decide)\n"
                        f"      {k}_kc {k}_kt")
            return (f"kidTail_of_obl (h := {k}Fn) (Pf := {n}Fn) (kid := kidOf {k}Kids) {k}_check rfl {n}_check rfl rfl\n"
                    f"      (fun r W hk => {proj[k]}) (by decide) (by decide) (by decide) (by decide)\n"
                    f"      {k}_kc {k}_kt")
        for kind, nm, th, cls in (("call", "kc", "kc_of_list", "KidCall"), ("tail", "kt", "kt_of_list", "KidTail")):
            body = "".join(f"⟨{edge(k, kind)},\n    " for k in kids) + "True.intro" + "⟩" * len(kids)
            if kind == "call":
                stmt = f"∀ t ob, kidOf {n}Kids t = .some ob → KidCall {n}Fn CodeAll {n}Desc t ob"
            else:
                stmt = f"∀ t ob, kidOf {n}Kids (.some t) = .some ob → KidTail {n}Fn CodeAll {n}Desc t ob"
            w(f"theorem {n}_{nm} : {stmt} :=\n  {th} ({body})\n")
    w("end PtOs")
    open(out_path, "w").write("\n".join(o) + "\n")


def main():
    cfg, bindir, outdir = sys.argv[1:4]
    sinks = sinks_of(cfg)
    switches = switches_of(cfg)
    funcs = funcs_of(cfg)
    callees = callees_of(cfg, funcs)
    names = {a for (_, _, a, _) in funcs}
    done = []
    while len(done) < len(funcs):
        progress = False
        for (n, sym, a, nw) in funcs:
            if n in done or not callees[n] <= set(done):
                continue
            done.append(n)
            progress = True
        if not progress:
            raise SystemExit("a cycle among the functions of the closure")
    dcs = {}
    nwords = {}
    info = {(n): (sym, a) for (n, sym, a, _) in funcs}
    for n in done:
        sym, a = info[n]
        module = module_of(n)
        base, words, code, ns, _ = words_of(f"{bindir}/{module}.lean")
        assert base == a, (n, hex(base), hex(a))
        st, _, _, _, need = analyze(base, words, sinks, 1 << 20, switches, dcs, OUTS)
        D = max(max(x.d for x in st.values()), need)
        st, tails, a1, calls, need2 = analyze(base, words, sinks, D, switches, dcs, OUTS)
        if max(max(x.d for x in st.values()), need2) != D:
            raise SystemExit(f"{n}: the stack bound does not settle")
        dcs[base] = D
        emit(cfg, n, sym, base, words, code, ns, module, D, st, a1, dcs, OUTS, sinks, switches,
             f"{outdir}/{module}.lean", names)
        nwords[n] = len(words)
        print(f"{n}: {len(st)} of {len(words)} instructions, D = {D}, A1 at {len(a1)}, calls "
              f"{sorted(hex(c) if c else 'blr' for c in calls)}, tail calls {[hex(t) for t in sorted(tails)]}",
              file=sys.stderr)
    emit_closure(cfg, done, info, nwords, callees, f"{outdir}/Closure.lean")


if __name__ == "__main__":
    main()
