/-!
# ARM64 architectural state

The state of one Armv8.0-A PE restricted to AArch64 at EL0 and EL1 (no
EL2/EL3, no AArch32, no SIMD/FP registers), as PHASE2.md describes:

* `R : Fin 31 → BitVec 64`, the general registers X0–X30. A function
  computes well (`decide` evaluates a read through the chain of updates)
  and gives the read-over-write lemmas directly;
* `SP_EL0`, `SP_EL1`, `PC`;
* `PSTATE` (`N Z C V`, `D A I F`, `EL`, `SPSel`, `IL`);
* the system registers pt-os touches (`SysRegs`), each a 64-bit value;
* `mem : BitVec 64 → BitVec 8`, physical memory, byte-addressed;
* `excl`, the local exclusive monitor (single core: no global monitor);
* `tlb`, the cached stage-1 translations, which may be stale.

Register-operand conventions follow the Arm ARM: register number 31 is
the zero register (`X[]`) or the current stack pointer (`SP[]`) depending
on the operand; `rX`/`wX` are `X[]`, `rXSP`/`wXSP` are the "Xn|SP" forms.
-/

import Arm64.Bits

namespace Arm64

/-- The exception level. Only EL0 and EL1 exist in this model. -/
inductive EL where
  | EL0
  | EL1
  deriving DecidableEq, BEq, Inhabited

/-- `PSTATE` (Arm ARM `ProcState`), restricted to the fields modelled. -/
structure PState where
  N : Bool
  Z : Bool
  C : Bool
  V : Bool
  D : Bool
  A : Bool
  I : Bool
  F : Bool
  EL : EL
  /-- `PSTATE.SP`: `true` selects `SP_ELx`, `false` selects `SP_EL0`. -/
  SPSel : Bool
  /-- `PSTATE.IL`, the illegal execution state bit. -/
  IL : Bool

/-- The system registers of the model (all 64-bit; RES0/RES1 bits are
stored as written, a documented simplification). -/
structure SysRegs where
  SCTLR_EL1 : BitVec 64
  TCR_EL1 : BitVec 64
  MAIR_EL1 : BitVec 64
  TTBR0_EL1 : BitVec 64
  TTBR1_EL1 : BitVec 64
  VBAR_EL1 : BitVec 64
  ELR_EL1 : BitVec 64
  SPSR_EL1 : BitVec 64
  ESR_EL1 : BitVec 64
  FAR_EL1 : BitVec 64
  TPIDR_EL1 : BitVec 64
  TPIDR_EL0 : BitVec 64
  TPIDRRO_EL0 : BitVec 64
  CONTEXTIDR_EL1 : BitVec 64
  CPACR_EL1 : BitVec 64
  MDSCR_EL1 : BitVec 64
  CNTKCTL_EL1 : BitVec 64
  CNTFRQ_EL0 : BitVec 64
  /-- The physical count. The model does not advance it: it is an oracle
  value fixed by the initial state (see ASSUMPTIONS in the README). -/
  CNTPCT_EL0 : BitVec 64
  CNTP_CTL_EL0 : BitVec 64
  CNTP_CVAL_EL0 : BitVec 64
  CNTV_CTL_EL0 : BitVec 64
  CNTV_CVAL_EL0 : BitVec 64
  FPCR : BitVec 64
  FPSR : BitVec 64
  MIDR_EL1 : BitVec 64
  MPIDR_EL1 : BitVec 64
  CTR_EL0 : BitVec 64
  PMUSERENR_EL0 : BitVec 64
  PMCR_EL0 : BitVec 64

/-- A cached stage-1 translation: the final descriptor of a successful walk
(entries that fault are never cached, as the Arm ARM requires). -/
structure TlbEntry where
  /-- `nG`: a non-global entry is tagged with `asid`; a global one matches
  every ASID. -/
  nG : Bool
  asid : BitVec 16
  /-- The level of the final descriptor: 1 (1 GiB block), 2 (2 MiB block)
  or 3 (4 KiB page). -/
  level : Nat
  /-- The input address (only the bits above the block size matter). -/
  va : BitVec 64
  /-- The output address of the block or page. -/
  pa : BitVec 64
  /-- The effective `AP[2:1]` (after hierarchical `APTable`), 0–3. -/
  AP : Nat
  UXN : Bool
  PXN : Bool
  /-- `AttrIndx[2:0]`, an index into `MAIR_EL1`. -/
  attrIndx : Nat

/-- log2 of the size of the region a level-`l` descriptor maps
(4 KiB granule). -/
def blockBits (level : Nat) : Nat := 12 + 9 * (3 - level)

/-- `e` translates `va` (ignoring the ASID). -/
def TlbEntry.coversVA (e : TlbEntry) (va : BitVec 64) : Bool :=
  va.toNat >>> blockBits e.level == e.va.toNat >>> blockBits e.level

/-- `e` may be used for `va` under `asid`: same block and either global
or tagged with `asid`. -/
def TlbEntry.matches (e : TlbEntry) (asid : BitVec 16) (va : BitVec 64) : Bool :=
  (!e.nG || e.asid == asid) && e.coversVA va

structure State where
  R : Fin 31 → BitVec 64
  SP_EL0 : BitVec 64
  SP_EL1 : BitVec 64
  PC : BitVec 64
  PSTATE : PState
  sys : SysRegs
  mem : BitVec 64 → BitVec 8
  /-- The local exclusive monitor: `some (pa, size)` in the Exclusive
  Access state for the `size`-byte block at physical address `pa`,
  `none` in the Open Access state. -/
  excl : Option (BitVec 64 × Nat)
  tlb : List TlbEntry

namespace State

/-! ## General registers -/

/-- `X[n]` for reading: `n = 31` is the zero register. -/
def rX (s : State) (n : Nat) : BitVec 64 := if h : n < 31 then s.R ⟨n, h⟩ else 0

/-- `SP[]`: the stack pointer selected by `PSTATE.EL` and `PSTATE.SP`. -/
def rSP (s : State) : BitVec 64 :=
  match s.PSTATE.EL with
  | .EL0 => s.SP_EL0
  | .EL1 => if s.PSTATE.SPSel then s.SP_EL1 else s.SP_EL0

/-- An "Xn|SP" operand: `n = 31` is the current stack pointer. -/
def rXSP (s : State) (n : Nat) : BitVec 64 := if h : n < 31 then s.R ⟨n, h⟩ else s.rSP

/-- `X[n] = v`: a write to register 31 (the zero register) is discarded. -/
def wX (s : State) (n : Nat) (v : BitVec 64) : State :=
  if h : n < 31 then { s with R := fun j => if j = ⟨n, h⟩ then v else s.R j } else s

/-- `SP[] = v`. -/
def wSP (s : State) (v : BitVec 64) : State :=
  match s.PSTATE.EL with
  | .EL0 => { s with SP_EL0 := v }
  | .EL1 => if s.PSTATE.SPSel then { s with SP_EL1 := v } else { s with SP_EL0 := v }

/-- An "Xd|SP" destination: register 31 is the current stack pointer. -/
def wXSP (s : State) (n : Nat) (v : BitVec 64) : State := if n < 31 then s.wX n v else s.wSP v

/-- `W[n]` (the low 32 bits of `X[n]`). -/
def rW (s : State) (n : Nat) : BitVec 32 := BitVec.setWidth 32 (s.rX n)

/-- `W[n] = v`: writes zero-extend to 64 bits. -/
def wW (s : State) (n : Nat) (v : BitVec 32) : State := s.wX n (BitVec.setWidth 64 v)

/-- `X[n]` read at datasize `dsz sf`, zero-extended into 64 bits. -/
def rXs (s : State) (sf : Bool) (n : Nat) : BitVec 64 :=
  if sf then s.rX n else BitVec.setWidth 64 (s.rW n)

/-! ## PSTATE -/

def setNZCV (s : State) (f : BitVec.Nzcv) : State :=
  { s with PSTATE := { s.PSTATE with N := f.n, Z := f.z, C := f.c, V := f.v } }

def nzcv (s : State) : BitVec.Nzcv := ⟨s.PSTATE.N, s.PSTATE.Z, s.PSTATE.C, s.PSTATE.V⟩

/-- `NZCV` as a 4-bit value (N = 8, Z = 4, C = 2, V = 1). -/
def nzcvBits (s : State) : Nat :=
  8 * b2n s.PSTATE.N + 4 * b2n s.PSTATE.Z + 2 * b2n s.PSTATE.C + b2n s.PSTATE.V

/-- `DAIF` as a 4-bit value (D = 8, A = 4, I = 2, F = 1). -/
def daifBits (s : State) : Nat :=
  8 * b2n s.PSTATE.D + 4 * b2n s.PSTATE.A + 2 * b2n s.PSTATE.I + b2n s.PSTATE.F

def setDAIF (s : State) (v : Nat) : State :=
  { s with PSTATE := { s.PSTATE with D := nbit v 3, A := nbit v 2, I := nbit v 1, F := nbit v 0 } }

def setNZCVBits (s : State) (v : Nat) : State :=
  { s with PSTATE := { s.PSTATE with N := nbit v 3, Z := nbit v 2, C := nbit v 1, V := nbit v 0 } }

def elNat (s : State) : Nat := match s.PSTATE.EL with
  | .EL0 => 0
  | .EL1 => 1

/-! ## The ASID and translation controls -/

/-- The current ASID: `TTBR0_EL1[63:48]` (`TCR_EL1.A1 = 0` is assumed:
pt-os takes the ASID from TTBR0), truncated to 8 bits when
`TCR_EL1.AS = 0`. -/
def asid (s : State) : BitVec 16 :=
  let a := fld s.sys.TTBR0_EL1 48 16
  if bit s.sys.TCR_EL1 36 then BitVec.ofNat 16 a else BitVec.ofNat 16 (a % 256)

end State

end Arm64
