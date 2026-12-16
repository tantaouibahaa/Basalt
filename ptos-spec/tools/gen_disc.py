"""Generate the discipline certificate of a compiled function
(`ptos-spec/PtOs/Disc.lean`): the abstract state at every instruction of
the function reachable from its entry, as the transfer `Disc.tfW` computes
it, joined at merge points.

Usage (from the repository root):

    python3 ptos-spec/tools/gen_disc.py CLOSURE.cfg FUNC_BASE CODE.lean OUT.lean NAME [--sink ADDR]...

`CLOSURE.cfg` is the closure `arm64-oracle closure` writes (its sinks are
the calls that do not return); `FUNC_BASE` the function's base name in it;
`CODE.lean` the function's extracted words. The output defines
`<NAME>Cert : List (Nat × Disc.AS)` and `<NAME>D` (the stack bound), and
proves `<NAME>_check : checkList … = true` by evaluation, one theorem per
chunk of the certificate.

The decoder below mirrors `arm64/model/Arm64/Decode.lean` and the two
SIMD&FP extensions of `FpExt.lean` (`decodeFpPair`, `decodeSimd`) for what
the transfer looks at (the class of an instruction and its registers); the
transfer mirrors `Disc.tfW`, including `PerCpu::current` (`cur`), the
provenance check (`taint_ok`, `Disc.taintOk`) and the list of stores A1 is
assumed of (`<NAME>A1`). A mismatch cannot make a wrong theorem: the
Lean check would fail.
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
                 imm=fld(w, 10, 12) * (4096 if bit(w, 22) else 1))
    if op == 4:
        N = fld(w, 22, 1)
        if not sf and N == 1:
            return UNDEF
        if decode_bit_masks(N, fld(w, 10, 6), fld(w, 16, 6), True, dsz(sf)) is None:
            return UNDEF
        opc = fld(w, 29, 2)
        return I("LOGICAL_IMM", sf=sf, S=(opc == 3), d=d, n=n)
    if op == 5:
        opc = fld(w, 29, 2)
        hw = fld(w, 21, 2)
        if opc == 1:
            return UNDEF
        if not sf and 2 <= hw:
            return UNDEF
        return I("MOVE_WIDE", d=d)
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
        return I("BITFIELD", d=d)
    if op == 7:
        imms = fld(w, 10, 6)
        if fld(w, 29, 2) != 0 or bit(w, 21):
            return UNDEF
        if bit(w, 22) != sf:
            return UNDEF
        if not sf and 32 <= imms:
            return UNDEF
        return I("EXTR", d=d)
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
            return I("LOGICAL_SHIFT", d=d)
        if not bit(w, 21):
            if shift == 3:
                return UNDEF
            if not sf and 32 <= imm6:
                return UNDEF
            return I("ADD_SUB_SHIFT", d=d)
        imm3 = fld(w, 10, 3)
        if shift != 0 or 4 < imm3:
            return UNDEF
        return I("ADD_SUB_EXT", sf=sf, S=S, d=d, n=fld(w, 5, 5))
    op2 = fld(w, 21, 4)
    if op2 == 0:
        return I("ADC_SBC", d=d) if fld(w, 10, 6) == 0 else UNDEF
    if op2 == 2:
        if not S or bit(w, 10) or bit(w, 4):
            return UNDEF
        return I("CCMP")
    if op2 == 4:
        if S or bit(w, 11):
            return UNDEF
        return I("CSEL", d=d)
    if op2 == 6:
        opcode = fld(w, 10, 6)
        if S:
            return UNDEF
        if op:
            if m != 0:
                return UNDEF
            if opcode in (0, 1, 2, 4, 5):
                return I("RBIT", d=d)
            if opcode == 3:
                return I("RBIT", d=d) if sf else UNDEF
            return UNDEF
        if opcode in (2, 3, 8, 9, 10, 11):
            return I("SHIFTV", d=d)
        return UNDEF
    if 8 <= op2:
        op31 = fld(w, 21, 3)
        o0 = bit(w, 15)
        if fld(w, 29, 2) != 0:
            return UNDEF
        if op31 == 0:
            return I("MADD_MSUB", d=d)
        if not sf:
            return UNDEF
        if op31 in (1, 5):
            return I("MADDL", d=d)
        if op31 in (2, 6) and not o0:
            return I("MULH", d=d)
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
# and `TPIDR_EL1`.
K_CUR = 32
K_TP = 33
TP_KEY = sreg(3, 0, 13, 0, 4)
PCPU_SIZE = 0xf8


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


def sp_off(a, off, n):
    if a.d % 8 == 0 and off % 8 == 0 and off + n <= a.d:
        return a.d - off
    return None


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
        if i[0] == "MRS" and i[1]["key"] == TP_KEY and i[1]["t"] < 31:
            r[i[1]["t"]] = K_TP
        return ("next", a.w(regs=r))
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
    if k == "LDST":
        am = f["am"]
        if f["size"] == 3 and not f["sg"] and f["rs"] == 64 and f["n"] == 31 and not f["ord"] and am[0] == "imm" \
                and not am[2] and not am[3]:
            q = sp_off(a, am[1], 8)
            if q is None:
                return ("bad",)
            return ("next", sp_store(a, q, f["t"]) if f["op"] == "STORE" else sp_load(a, q, f["t"]))
        return ("bad",)
    if k == "LDST_PAIR":
        if f["size"] == 3 and not f["sg"] and f["n"] == 31 and not f["wb"] and not f["post"]:
            q = sp_off(a, f["off"], 16)
            if q is None:
                return ("bad",)
            if f["op"] == "STORE":
                return ("next", sp_store(sp_store(a, q, f["t"]), q - 8, f["t2"]))
            return ("next", sp_load(sp_load(a, q, f["t"]), q - 8, f["t2"]))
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


def wants_a1(w, pc, a):
    """The stores A1 is assumed of: those through a register other than `SP`
    that are not `TPIDR_EL1 + imm` stores inside the `PerCpu`."""
    p = fp_pair(w)
    if p is not None:
        return not p[0]
    j = decode_simd(w)
    if j is not None:
        return j[0] != "dupD" and not j[1]
    i = decode(w, pc)
    if simple_dst(i) is not None or mem_dst(i) is None or not is_store(i):
        return False
    return tp_store(i, a) is None


# Provenance: the registers that may hold a value derived from `SP`
# (`Disc.taintNext`, `Disc.taintOk`).
def reads_sp(i):
    k, f = i
    return k in ("ADD_SUB_IMM", "ADD_SUB_EXT") and f["n"] == 31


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


def taint_next(w, pc, a):
    if is_fp_pair(w):
        return a.sp
    i = decode(w, pc)
    d = simple_dst(i)
    if d is not None:
        s = {j for j in a.sp if j != d}
        if d < 31 and (reads_sp(i) or a.sp):
            s.add(d)
        return frozenset(s)
    return frozenset(j for j in a.sp if j not in loaded(i))


def taint_ok(w, pc, a):
    """No access through, and no store of, a possibly SP-derived register."""
    p = fp_pair(w)
    if p is not None:
        return not (p[1] < 31 and p[1] in a.sp)
    j = decode_simd(w)
    if j is not None:
        return j[0] == "dupD" or not (j[2] < 31 and j[2] in a.sp)
    i = decode(w, pc)
    if simple_dst(i) is not None:
        return True
    n = base_of(i)
    if n is not None and n < 31 and n in a.sp:
        return False
    return all(t not in a.sp for t in stored(i))


def meet(a, b):
    if a.d != b.d:
        raise SystemExit(f"stack depth differs at a join: {a.d} vs {b.d}")
    return AS(a.d, {j: k for j, k in a.regs.items() if b.regs.get(j) == k},
              {o: k for o, k in a.slots.items() if b.slots.get(o) == k}, a.cur and b.cur, a.sp | b.sp)


CS = list(range(19, 31))


def exit_ok(a):
    return a.d == 0 and all(a.regs.get(j) == j for j in CS) and a.cur and not a.sp


def analyze(base, words, sinks, D, switches):
    entry = AS(0, {j: j for j in CS}, {})
    tails = set()
    a1 = set()
    st = {base: entry}
    todo = [base]
    end = base + 4 * len(words)
    while todo:
        pc = todo.pop()
        a = st[pc]
        if not (base <= pc < end):
            raise SystemExit(f"{pc:#x} outside the function")
        w = words[(pc - base) // 4]
        if wants_a1(w, pc, a):
            a1.add(pc)
        if not taint_ok(w, pc, a):
            raise SystemExit(f"{pc:#x}: an access through, or a store of, a value derived from SP: {a.key()}")
        r = tf(D, pc, w, a, pc in a1)
        succ = []
        if r[0] == "next":
            succ = [(pc + 4, r[1].w(sp=taint_next(w, pc, a)))]
        elif r[0] == "br":
            if base <= r[1] < end:
                succ = [(r[1], a)]
            else:
                # A tail call: the function returns when the callee does.
                if not exit_ok(a) or r[1] in sinks:
                    raise SystemExit(f"{pc:#x}: tail call of {r[1]:#x} without the entry state: {a.key()}")
                tails.add(r[1])
        elif r[0] == "cbr":
            succ = [(r[1], a), (pc + 4, a)]
        elif r[0] == "call":
            if r[1] is None or r[1] not in sinks:
                if a.sp:
                    raise SystemExit(f"{pc:#x}: a call that returns with a value derived from SP: {a.key()}")
                succ = [(pc + 4, a.w(regs={j: k for j, k in a.regs.items() if 19 <= j <= 29},
                                     cur=a.cur or r[1] in switches))]
        elif r[0] == "ret":
            if not exit_ok(a):
                raise SystemExit(f"{pc:#x}: return without the entry state: {a.key()}")
        elif r[0] == "stop":
            pass
        else:
            raise SystemExit(f"{pc:#x}: {w:#010x} not handled ({decode(w, pc)[0]})")
        for q, b in succ:
            if q in st:
                m = meet(st[q], b)
                if m != st[q]:
                    st[q] = m
                    todo.append(q)
            else:
                st[q] = b
                todo.append(q)
    return st, tails, a1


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


def main():
    cfg, func, code_path, out, name = sys.argv[1:6]
    base, words, code, ns, module = words_of(code_path)
    sinks = sinks_of(cfg)
    switches = switches_of(cfg)
    # The stack bound: the largest depth reached (first pass with a large bound).
    st, _, _ = analyze(base, words, sinks, 1 << 20, switches)
    D = max(a.d for a in st.values())
    st, tails, a1 = analyze(base, words, sinks, D, switches)
    pcs = sorted(st)
    chunks = [pcs[i:i + 40] for i in range(0, len(pcs), 40)]
    o = []
    w = o.append
    w("/-!\n# The discipline certificate of `" + func + "`\n")
    w(f"Generated by `ptos-spec/tools/gen_disc.py` from `{cfg.split('/')[-1]}`; do not edit.")
    w(f"The abstract state (`PtOs.Disc.AS`) at each of the {len(pcs)} instructions reachable from the")
    w(f"entry of `{func}` (at `{base:#x}`, {len(words)} words), the stack bound {D}, and the check of each")
    w("chunk of the certificate by evaluation (`decide`).\n-/\n")
    w("import PtOs.Disc")
    w(f"import {ns.split('.')[0]}.Generated.Bin.{module}\n")
    w("namespace PtOs.Disc\n")
    w(f"/-- The stack bound of `{func}`: `SP` never goes below `SP₀ - {D}`. -/")
    w(f"def {name}D : Nat := {D}\n")
    w(f"/-- The calls of `{func}` that return: all but those of the sinks (functions that do not return). -/")
    sinks_txt = " || ".join(f"t == {s:#x}" for s in sorted(sinks)) or "false"
    w(f"def {name}Rets : Option Nat → Bool\n  | .some t => !({sinks_txt})\n  | .none => true\n")
    w(f"/-- The context switch (`__pt_switch`), among the calls of `{func}`. -/")
    sw_txt = " || ".join(f"t == {s:#x}" for s in sorted(switches)) or "false"
    w(f"def {name}Sw : Option Nat → Bool\n  | .some t => {sw_txt}\n  | .none => false\n")
    w(f"/-- The {len(a1)} stores of `{func}` A1 is assumed of: those through a register other than `SP`")
    w("that are not `TPIDR_EL1 + imm` stores into the `PerCpu` (SIMD&FP stores included). -/")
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
    for ci in range(len(chunks)):
        w(f"theorem {name}_check{ci} : checkList {name}D {base:#x} {ns}.{code}Code {name}Cert {name}Rets {name}Sw {name}A1\n"
          f"    {name}Cert{ci} = true := by decide\n")
    w(f"/-- **The certificate checks.** -/")
    w(f"theorem {name}_check : checkList {name}D {base:#x} {ns}.{code}Code {name}Cert {name}Rets {name}Sw {name}A1\n"
      f"    {name}Cert = true :=")
    proof = f"{name}_check{len(chunks) - 1}"
    for ci in range(len(chunks) - 2, -1, -1):
        proof = f"allL_append _ _ _ {name}_check{ci} ({proof})"
    w(f"  {proof}\n")
    w("end PtOs.Disc")
    open(out, "w").write("\n".join(o) + "\n")
    print(f"{func}: {len(pcs)} instructions, D = {D}, {len(chunks)} chunks, tail calls {[hex(t) for t in sorted(tails)]}",
          file=sys.stderr)


if __name__ == "__main__":
    main()
