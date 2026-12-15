/-!
# Execution: `step : State → StepResult`

`step` fetches the word at `PC` (through translation), decodes it,
executes it and returns the new state, or the exception it took together
with the state after exception entry (`AArch64.TakeException`).

* Flags come from `BitVec.adc` (ARM's `AddWithCarry`).
* Exceptions are taken to EL1: vector offset by type and source EL
  (`VBAR_EL1` + 0x000 / 0x200 / 0x400), `ELR_EL1`, `SPSR_EL1`, `ESR_EL1`
  (EC, IL = 1, ISS), `FAR_EL1` for aborts, `DAIF` masked, `EL := 1`,
  `SPSel := 1`. NZCV is unchanged (the architecture; QEMU differs).
* `ERET` restores `PSTATE` from `SPSR_EL1` and branches to `ELR_EL1`; an
  illegal return sets `PSTATE.IL`, and the next instruction takes an
  Illegal Execution State exception.
* Exclusives: a single-core local monitor. `LDXR` marks the physical
  address; `STXR` succeeds iff the monitor holds that address, unless the
  oracle argument `fail` asks for the architecturally permitted spurious
  failure. `step` uses `fail = false` (always succeed when the monitor
  matches). Every store-exclusive and `CLREX` and `ERET` clear the monitor.
* Barriers, hints and cache maintenance are no-ops, except that WFI at
  EL0 traps to EL1 (EC 0x01) when `SCTLR_EL1.nTWI` is 0. WFE completes
  as when the (unmodelled) event register is set, so it never traps.
* An exception discards the partial effects of the instruction (e.g. the
  first write of an `STP` whose second write faults: the Arm ARM leaves
  that memory UNKNOWN, and "unchanged" is one allowed value).

The translation used by every access of a step is a parameter (`stepWith
fail tr`); `step` uses the fresh walk `translate s`, and `StepSpec` allows
any `AllowedTranslator` (fresh walk or any matching, possibly stale, TLB
entry).
-/

import Arm64.MMU

namespace Arm64

/-- The synchronous exceptions of the model. -/
inductive Exception where
  /-- Unknown reason (EC 0x00): UNDEFINED instructions, UDF, HVC/SMC. -/
  | UNDEFINED
  | SVC (imm : BitVec 16)
  | BRK (imm : BitVec 16)
  /-- A trapped MSR/MRS/system instruction (EC 0x18) with its ISS. -/
  | SYSTRAP (iss : Nat)
  | INSTR_ABORT (f : Fault)
  | DATA_ABORT (f : Fault)
  | PC_ALIGN (va : BitVec 64)
  | ILLEGAL_STATE
  /-- A trapped WFE (`wfe`) or WFI (EC 0x01). -/
  | WFX (wfe : Bool)

/-- Partial results inside one instruction. -/
inductive Res (α : Type) where
  | ok (a : α)
  | exc (e : Exception)

def Res.bind {α β : Type} (r : Res α) (f : α → Res β) : Res β :=
  match r with
  | .ok a => f a
  | .exc e => .exc e

inductive StepResult where
  | normal (s : State)
  /-- The exception taken and the state at the first instruction of the
  handler. -/
  | exception (e : Exception) (s : State)

def StepResult.state : StepResult → State
  | .normal s => s
  | .exception _ s => s

/-! ## Exception entry and return -/

/-- The exception class, by the EL the exception is taken from. -/
def Exception.ec (e : Exception) (fromEL0 : Bool) : Nat :=
  match e with
  | .UNDEFINED => 0x00
  | .SVC _ => 0x15
  | .BRK _ => 0x3c
  | .SYSTRAP _ => 0x18
  | .INSTR_ABORT _ => if fromEL0 then 0x20 else 0x21
  | .DATA_ABORT _ => if fromEL0 then 0x24 else 0x25
  | .PC_ALIGN _ => 0x22
  | .ILLEGAL_STATE => 0x0e
  | .WFX _ => 0x01

/-- The instruction-specific syndrome. Data aborts report ISV = 0 (as for
every stage-1 abort taken to EL1), WnR and the DFSC. -/
def Exception.iss : Exception → Nat
  | .SVC imm => imm.toNat
  | .BRK imm => imm.toNat
  | .SYSTRAP iss => iss
  | .INSTR_ABORT f => f.fsc
  | .DATA_ABORT f => (if f.acc == .WRITE then 64 else 0) + f.fsc
  -- CV = 1, COND = 0b1110, TI = 1 for WFE
  | .WFX wfe => 0x1e00000 + b2n wfe
  | _ => 0

/-- `ESR_ELx`: EC, IL = 1 (32-bit instructions), ISS. -/
def Exception.esr (e : Exception) (fromEL0 : Bool) : BitVec 64 :=
  BitVec.ofNat 64 (e.ec fromEL0 * 2 ^ 26 + 2 ^ 25 + e.iss)

/-- The faulting address for `FAR_EL1` (`none`: FAR is UNKNOWN, left
unchanged). -/
def Exception.far : Exception → Option (BitVec 64)
  | .INSTR_ABORT f => .some f.va
  | .DATA_ABORT f => .some f.va
  | .PC_ALIGN va => .some va
  | _ => .none

/-- `PSTATE` saved into an SPSR (Armv8.0 bits only):
N Z C V (31:28), IL (20), D A I F (9:6), M[3:0] = EL:SPSel. -/
def spsrOf (p : PState) : BitVec 64 :=
  BitVec.ofNat 64 (b2n p.N * 2 ^ 31 + b2n p.Z * 2 ^ 30 + b2n p.C * 2 ^ 29 + b2n p.V * 2 ^ 28 +
    b2n p.IL * 2 ^ 20 + b2n p.D * 2 ^ 9 + b2n p.A * 2 ^ 8 + b2n p.I * 2 ^ 7 + b2n p.F * 2 ^ 6 +
    (match p.EL with
     | .EL0 => 0
     | .EL1 => 4) + b2n p.SPSel)

/-- `AArch64.TakeException` to EL1 for a synchronous exception taken while
executing the instruction at `s.PC`. -/
def takeException (s : State) (e : Exception) : State :=
  let fromEL0 := s.PSTATE.EL == .EL0
  let off : Nat := if fromEL0 then 0x400 else if s.PSTATE.SPSel then 0x200 else 0
  let elr := match e with
    | .SVC _ => s.PC + 4
    | _ => s.PC
  let far := match e.far with
    | .some a => a
    | .none => s.sys.FAR_EL1
  { s with
    PC := BitVec.ofNat 64 (fld s.sys.VBAR_EL1 11 53 * 2048 + off)
    PSTATE := { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true, IL := false }
    sys := { s.sys with ELR_EL1 := elr, SPSR_EL1 := spsrOf s.PSTATE, ESR_EL1 := e.esr fromEL0, FAR_EL1 := far } }

/-- An asynchronous IRQ (`fiq = false`) or FIQ, taken before the
instruction at `s.PC` if it is not masked. Interrupt arrival is an oracle:
the model never takes one by itself. -/
def takeInterrupt (s : State) (fiq : Bool) : Option State :=
  let masked := if fiq then s.PSTATE.F else s.PSTATE.I
  if masked then .none else
  let fromEL0 := s.PSTATE.EL == .EL0
  let off : Nat := (if fromEL0 then 0x400 else if s.PSTATE.SPSel then 0x200 else 0) + (if fiq then 0x100 else 0x80)
  .some { s with
    PC := BitVec.ofNat 64 (fld s.sys.VBAR_EL1 11 53 * 2048 + off)
    PSTATE := { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true, IL := false }
    sys := { s.sys with ELR_EL1 := s.PC, SPSR_EL1 := spsrOf s.PSTATE } }

/-- `AArch64.ExceptionReturn` from EL1 (AArch64 targets only: EL0t, EL1t,
EL1h; any other `SPSR_EL1.M` is an illegal return). Clears the local
exclusive monitor. -/
def eret (s : State) : State :=
  let spsr := s.sys.SPSR_EL1
  let m := fld spsr 0 5
  let legal := m == 0 || m == 4 || m == 5
  { s with
    PC := s.sys.ELR_EL1
    PSTATE := { N := bit spsr 31, Z := bit spsr 30, C := bit spsr 29, V := bit spsr 28,
                D := bit spsr 9, A := bit spsr 8, I := bit spsr 7, F := bit spsr 6,
                EL := if legal then (if m == 0 then .EL0 else .EL1) else s.PSTATE.EL,
                SPSel := if legal then m % 2 == 1 else s.PSTATE.SPSel,
                IL := bit spsr 20 || !legal }
    excl := .none }

/-! ## Operands -/

/-- `ConditionHolds(cond)`. -/
def condHolds (c : Nat) (s : State) : Bool :=
  let p := s.PSTATE
  let r := match c / 2 with
    | 0 => p.Z
    | 1 => p.C
    | 2 => p.N
    | 3 => p.V
    | 4 => p.C && !p.Z
    | 5 => p.N == p.V
    | 6 => p.N == p.V && !p.Z
    | _ => true
  if c % 2 == 1 && c != 15 then !r else r

/-- `AddWithCarry` at datasize `dsz sf`, the result zero-extended. -/
def addWithCarry (sf : Bool) (x y : BitVec 64) (c : Bool) : BitVec 64 × BitVec.Nzcv :=
  if sf then BitVec.adc x y c
  else
    let r := BitVec.adc (BitVec.setWidth 32 x) (BitVec.setWidth 32 y) c
    (BitVec.setWidth 64 r.1, r.2)

/-- Truncate to datasize `dsz sf` (zero-extended into 64 bits). -/
def trunc (sf : Bool) (x : BitVec 64) : BitVec 64 := if sf then x else BitVec.setWidth 64 (BitVec.setWidth 32 x)

/-- `ShiftReg` at width `w` on a value below `2 ^ w`. -/
def shiftW (w x : Nat) (t : ShiftType) (a : Nat) : Nat :=
  let v := BitVec.ofNat w x
  let r : BitVec w := match t with
    | .LSL => v <<< a
    | .LSR => v >>> a
    | .ASR => BitVec.sshiftRight v a
    | .ROR => BitVec.rotateRight v a
  r.toNat

/-- Extend the low `len` bits of `x` to `w` bits (signed or not). -/
def extN (len w x : Nat) (signed : Bool) : Nat :=
  let l := if len ≤ w then len else w
  let v := x % 2 ^ l
  if signed && 2 ^ l ≤ 2 * v then v + 2 ^ w - 2 ^ l else v

/-- `ExtendReg` at datasize `dsz sf`. -/
def extendReg (sf : Bool) (v : BitVec 64) (ext : ExtendType) (shift : Nat) : BitVec 64 :=
  let w := dsz sf
  let e := match ext with
    | .UXTB => extN 8 w v.toNat false
    | .UXTH => extN 16 w v.toNat false
    | .UXTW => extN 32 w v.toNat false
    | .UXTX => extN 64 w v.toNat false
    | .SXTB => extN 8 w v.toNat true
    | .SXTH => extN 16 w v.toNat true
    | .SXTW => extN 32 w v.toNat true
    | .SXTX => extN 64 w v.toNat true
  BitVec.ofNat 64 ((e * 2 ^ shift) % 2 ^ w)

/-- NZCV of a logical result at datasize: N, Z, C = V = 0. -/
def logicFlags (sf : Bool) (r : BitVec 64) : BitVec.Nzcv :=
  ⟨nbit r.toNat (dsz sf - 1), r.toNat == 0, false, false⟩

/-- The instruction completed without branching: advance the PC. -/
def State.next (s : State) : State := { s with PC := s.PC + 4 }

/-! ## Memory accesses -/

/-- The byte address of each access is translated; an unaligned access is
split into bytes (`Mem[]` in the Arm ARM), each of which must not be
Device memory. `force` requires alignment (exclusives, acquire/release);
`SCTLR_EL1.A` requires it for all accesses. -/
def alignFault (s : State) (va : BitVec 64) (bytes : Nat) (force : Bool) (acc : AccType) : Option Exception :=
  if (force || bit s.sys.SCTLR_EL1 1) && va.toNat % bytes != 0 then .some (.DATA_ABORT ⟨.ALIGNMENT, 0, va, acc⟩)
  else .none

def readBytesSplit (tr : Translator) (mem : BitVec 64 → BitVec 8) (va : BitVec 64) : Nat → Res Nat
  | 0 => .ok 0
  | n + 1 =>
    match tr .READ va with
    | .fault f => .exc (.DATA_ABORT f)
    | .ok pa dev =>
      if dev then .exc (.DATA_ABORT ⟨.ALIGNMENT, 0, va, .READ⟩)
      else (readBytesSplit tr mem (va + 1) n).bind fun v => .ok ((mem pa).toNat + 256 * v)

def writeBytesSplit (tr : Translator) (mem : BitVec 64 → BitVec 8) (va : BitVec 64) (v : Nat) :
    Nat → Res (BitVec 64 → BitVec 8)
  | 0 => .ok mem
  | n + 1 =>
    match tr .WRITE va with
    | .fault f => .exc (.DATA_ABORT f)
    | .ok pa dev =>
      if dev then .exc (.DATA_ABORT ⟨.ALIGNMENT, 0, va, .WRITE⟩)
      else writeBytesSplit tr (write8 mem pa (BitVec.ofNat 8 v)) (va + 1) (v / 256) n

/-- Read `bytes` bytes at `va`, little-endian. -/
def memRead (tr : Translator) (s : State) (va : BitVec 64) (bytes : Nat) (force : Bool) : Res Nat :=
  match alignFault s va bytes force .READ with
  | .some e => .exc e
  | .none =>
    if va.toNat % bytes == 0 then
      match tr .READ va with
      | .fault f => .exc (.DATA_ABORT f)
      | .ok pa _ => .ok (readLE s.mem pa bytes)
    else readBytesSplit tr s.mem va bytes

/-- Write the low `bytes` bytes of `v` at `va`, little-endian. -/
def memWrite (tr : Translator) (s : State) (va : BitVec 64) (bytes : Nat) (v : Nat) (force : Bool) : Res State :=
  match alignFault s va bytes force .WRITE with
  | .some e => .exc e
  | .none =>
    if va.toNat % bytes == 0 then
      match tr .WRITE va with
      | .fault f => .exc (.DATA_ABORT f)
      | .ok pa _ => .ok { s with mem := writeLE s.mem pa v bytes }
    else (writeBytesSplit tr s.mem va v bytes).bind fun m => .ok { s with mem := m }

/-- Sign- or zero-extend a loaded `bytes`-byte value into a `regsize`-bit
register (zero-extended to 64 bits). -/
def loadExt (bytes : Nat) (signed : Bool) (regsize : Nat) (v : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (extN (8 * bytes) regsize v signed)

/-! ## System registers -/

/-- `op0:op1:CRn:CRm:op2` as the MRS/MSR bits 20:5. -/
def sreg (op0 op1 crn crm op2 : Nat) : Nat := op0 * 16384 + op1 * 2048 + crn * 128 + crm * 8 + op2

/-- The ISS of an EC 0x18 trap. -/
def sysTrapIss (key t : Nat) (read : Bool) : Nat :=
  (key / 16384) * 2 ^ 20 + (key % 8) * 2 ^ 17 + ((key / 2048) % 8) * 2 ^ 14 + ((key / 128) % 16) * 2 ^ 10 +
    t * 32 + ((key / 8) % 16) * 2 + b2n read

/-- How an access from EL0 to a register is treated. -/
inductive SysAccess where
  | ok
  | undef
  | trap

/-- EL0 access rules (EL1 may access every modelled register). -/
def el0Access (s : State) (key : Nat) (write : Bool) : SysAccess :=
  let k := s.sys.CNTKCTL_EL1
  let en (b : Bool) : SysAccess := if b then .ok else .trap
  if key == sreg 3 3 4 2 0 || key == sreg 3 3 4 4 0 || key == sreg 3 3 4 4 1 || key == sreg 3 3 13 0 2 then .ok
  else if key == sreg 3 3 4 2 1 then en (bit s.sys.SCTLR_EL1 9)
  else if key == sreg 3 3 13 0 3 then (if write then .undef else .ok)
  else if key == sreg 3 3 14 0 0 then (if write then .undef else en (bit k 0 || bit k 1))
  else if key == sreg 3 3 14 0 1 then (if write then .undef else en (bit k 0))
  else if key == sreg 3 3 14 0 2 then (if write then .undef else en (bit k 1))
  else if key == sreg 3 3 14 2 0 || key == sreg 3 3 14 2 1 || key == sreg 3 3 14 2 2 then en (bit k 9)
  else if key == sreg 3 3 14 3 0 || key == sreg 3 3 14 3 1 || key == sreg 3 3 14 3 2 then en (bit k 8)
  else if key == sreg 3 3 0 0 1 then (if write then .undef else en (bit s.sys.SCTLR_EL1 15))
  else if key == sreg 3 3 9 14 0 then (if write then .undef else .ok)
  else if key == sreg 3 3 9 12 0 then en (bit s.sys.PMUSERENR_EL0 0)
  else .undef

/-- The timer `CTL` value read back: ENABLE, IMASK, and ISTATUS computed
from the count. -/
def timerCtl (ctl cval cnt : BitVec 64) : BitVec 64 :=
  let en := bit ctl 0
  BitVec.ofNat 64 (fld ctl 0 2 + (if en && cval.toNat ≤ cnt.toNat then 4 else 0))

/-- `MRS`: the value of a modelled register, `none` if the key is not
one. -/
def sysRead (s : State) (key : Nat) : Option (BitVec 64) :=
  let r := s.sys
  if key == sreg 3 3 4 2 0 then .some (BitVec.ofNat 64 (s.nzcvBits * 2 ^ 28))
  else if key == sreg 3 3 4 2 1 then .some (BitVec.ofNat 64 (s.daifBits * 2 ^ 6))
  else if key == sreg 3 0 4 2 0 then .some (BitVec.ofNat 64 (b2n s.PSTATE.SPSel))
  else if key == sreg 3 0 4 2 2 then .some (BitVec.ofNat 64 (s.elNat * 4))
  else if key == sreg 3 0 4 1 0 then .some s.SP_EL0
  else if key == sreg 3 0 4 0 0 then .some r.SPSR_EL1
  else if key == sreg 3 0 4 0 1 then .some r.ELR_EL1
  else if key == sreg 3 0 1 0 0 then .some r.SCTLR_EL1
  else if key == sreg 3 0 1 0 2 then .some r.CPACR_EL1
  else if key == sreg 3 0 2 0 0 then .some r.TTBR0_EL1
  else if key == sreg 3 0 2 0 1 then .some r.TTBR1_EL1
  else if key == sreg 3 0 2 0 2 then .some r.TCR_EL1
  else if key == sreg 3 0 5 2 0 then .some r.ESR_EL1
  else if key == sreg 3 0 6 0 0 then .some r.FAR_EL1
  else if key == sreg 3 0 10 2 0 then .some r.MAIR_EL1
  else if key == sreg 3 0 12 0 0 then .some r.VBAR_EL1
  else if key == sreg 3 0 13 0 1 then .some r.CONTEXTIDR_EL1
  else if key == sreg 3 0 13 0 4 then .some r.TPIDR_EL1
  else if key == sreg 3 3 13 0 2 then .some r.TPIDR_EL0
  else if key == sreg 3 3 13 0 3 then .some r.TPIDRRO_EL0
  else if key == sreg 3 0 0 0 0 then .some r.MIDR_EL1
  else if key == sreg 3 0 0 0 5 then .some r.MPIDR_EL1
  else if key == sreg 2 0 0 2 2 then .some r.MDSCR_EL1
  else if key == sreg 3 3 4 4 0 then .some r.FPCR
  else if key == sreg 3 3 4 4 1 then .some r.FPSR
  else if key == sreg 3 0 14 1 0 then .some r.CNTKCTL_EL1
  else if key == sreg 3 3 14 0 0 then .some r.CNTFRQ_EL0
  else if key == sreg 3 3 14 0 1 || key == sreg 3 3 14 0 2 then .some r.CNTPCT_EL0
  else if key == sreg 3 3 14 2 0 then .some (BitVec.ofNat 64 ((r.CNTP_CVAL_EL0 - r.CNTPCT_EL0).toNat % 2 ^ 32))
  else if key == sreg 3 3 14 2 1 then .some (timerCtl r.CNTP_CTL_EL0 r.CNTP_CVAL_EL0 r.CNTPCT_EL0)
  else if key == sreg 3 3 14 2 2 then .some r.CNTP_CVAL_EL0
  else if key == sreg 3 3 14 3 0 then .some (BitVec.ofNat 64 ((r.CNTV_CVAL_EL0 - r.CNTPCT_EL0).toNat % 2 ^ 32))
  else if key == sreg 3 3 14 3 1 then .some (timerCtl r.CNTV_CTL_EL0 r.CNTV_CVAL_EL0 r.CNTPCT_EL0)
  else if key == sreg 3 3 14 3 2 then .some r.CNTV_CVAL_EL0
  else if key == sreg 3 3 0 0 1 then .some r.CTR_EL0
  else if key == sreg 3 3 9 14 0 then .some r.PMUSERENR_EL0
  else if key == sreg 3 3 9 12 0 then .some r.PMCR_EL0
  else .none

/-- `MSR` (register): the new state, `none` if the key is not a writable
modelled register. -/
def sysWrite (s : State) (key : Nat) (v : BitVec 64) : Option State :=
  let r := s.sys
  let set (r' : SysRegs) : Option State := .some { s with sys := r' }
  let tval := BitVec.ofNat 64 (r.CNTPCT_EL0.toNat + (sext64 32 (v.toNat % 2 ^ 32)).toNat)
  if key == sreg 3 3 4 2 0 then .some (s.setNZCVBits (fld v 28 4))
  else if key == sreg 3 3 4 2 1 then .some (s.setDAIF (fld v 6 4))
  else if key == sreg 3 0 4 2 0 then .some { s with PSTATE := { s.PSTATE with SPSel := bit v 0 } }
  else if key == sreg 3 0 4 1 0 then
    (if s.PSTATE.SPSel then .some { s with SP_EL0 := v } else .none)
  else if key == sreg 3 0 4 0 0 then set { r with SPSR_EL1 := v }
  else if key == sreg 3 0 4 0 1 then set { r with ELR_EL1 := v }
  else if key == sreg 3 0 1 0 0 then set { r with SCTLR_EL1 := v }
  else if key == sreg 3 0 1 0 2 then set { r with CPACR_EL1 := v }
  else if key == sreg 3 0 2 0 0 then set { r with TTBR0_EL1 := v }
  else if key == sreg 3 0 2 0 1 then set { r with TTBR1_EL1 := v }
  else if key == sreg 3 0 2 0 2 then set { r with TCR_EL1 := v }
  else if key == sreg 3 0 5 2 0 then set { r with ESR_EL1 := v }
  else if key == sreg 3 0 6 0 0 then set { r with FAR_EL1 := v }
  else if key == sreg 3 0 10 2 0 then set { r with MAIR_EL1 := v }
  else if key == sreg 3 0 12 0 0 then set { r with VBAR_EL1 := v }
  else if key == sreg 3 0 13 0 1 then set { r with CONTEXTIDR_EL1 := v }
  else if key == sreg 3 0 13 0 4 then set { r with TPIDR_EL1 := v }
  else if key == sreg 3 3 13 0 2 then set { r with TPIDR_EL0 := v }
  else if key == sreg 3 3 13 0 3 then set { r with TPIDRRO_EL0 := v }
  else if key == sreg 2 0 0 2 2 then set { r with MDSCR_EL1 := v }
  else if key == sreg 3 3 4 4 0 then set { r with FPCR := v }
  else if key == sreg 3 3 4 4 1 then set { r with FPSR := v }
  else if key == sreg 3 0 14 1 0 then set { r with CNTKCTL_EL1 := v }
  else if key == sreg 3 3 14 0 0 then set { r with CNTFRQ_EL0 := v }
  else if key == sreg 3 3 14 2 0 then set { r with CNTP_CVAL_EL0 := tval }
  else if key == sreg 3 3 14 2 1 then set { r with CNTP_CTL_EL0 := BitVec.ofNat 64 (fld v 0 2) }
  else if key == sreg 3 3 14 2 2 then set { r with CNTP_CVAL_EL0 := v }
  else if key == sreg 3 3 14 3 0 then set { r with CNTV_CVAL_EL0 := tval }
  else if key == sreg 3 3 14 3 1 then set { r with CNTV_CTL_EL0 := BitVec.ofNat 64 (fld v 0 2) }
  else if key == sreg 3 3 14 3 2 then set { r with CNTV_CVAL_EL0 := v }
  else if key == sreg 3 3 9 14 0 then set { r with PMUSERENR_EL0 := v }
  else if key == sreg 3 3 9 12 0 then set { r with PMCR_EL0 := v }
  else .none

/-- Gate a system-register access by the current EL. -/
def sysGate (s : State) (key t : Nat) (write : Bool) (k : Unit → Res State) : Res State :=
  match s.PSTATE.EL with
  | .EL1 => k ()
  | .EL0 =>
    match el0Access s key write with
    | .ok => k ()
    | .undef => .exc .UNDEFINED
    | .trap => .exc (.SYSTRAP (sysTrapIss key t (!write)))

/-! ## Instruction semantics -/

/-- The value to store for a register operand of a store. -/
def storeVal (s : State) (t bytes : Nat) : Nat := (s.rX t).toNat % 2 ^ (8 * bytes)

/-- Execute one decoded instruction at `s.PC`. -/
def exec (fail : Bool) (tr : Translator) (i : Instr) (s : State) : Res State :=
  match i with
  | .ADD_SUB_IMM sf sub S d n imm =>
    let x := trunc sf (s.rXSP n)
    let r := addWithCarry sf x (if sub then ~~~imm else imm) sub
    .ok (if S then (s.setNZCV r.2).wX d r.1 else s.wXSP d r.1).next
  | .ADD_SUB_SHIFT sf sub S d n m sh amt =>
    let y := BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf (s.rX m)).toNat sh amt)
    let r := addWithCarry sf (trunc sf (s.rX n)) (if sub then ~~~y else y) sub
    .ok (if S then (s.setNZCV r.2).wX d r.1 else s.wX d r.1).next
  | .ADD_SUB_EXT sf sub S d n m ext sh =>
    let y := extendReg sf (s.rX m) ext sh
    let r := addWithCarry sf (trunc sf (s.rXSP n)) (if sub then ~~~y else y) sub
    .ok (if S then (s.setNZCV r.2).wX d r.1 else s.wXSP d r.1).next
  | .ADC_SBC sf sub S d n m =>
    let y := s.rX m
    let r := addWithCarry sf (trunc sf (s.rX n)) (if sub then ~~~y else y) s.PSTATE.C
    .ok (if S then (s.setNZCV r.2).wX d r.1 else s.wX d r.1).next
  | .LOGICAL_IMM sf op S d n imm =>
    (let x := s.rX n
    let r := trunc sf (match op with
      | .AND => x &&& imm
      | .ORR => x ||| imm
      | .EOR => x ^^^ imm)
    .ok (if S then (s.setNZCV (logicFlags sf r)).wX d r else s.wXSP d r).next)
  | .LOGICAL_SHIFT sf op S inv d n m sh amt =>
    (let y0 := BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf (s.rX m)).toNat sh amt)
    let y := if inv then ~~~y0 else y0
    let x := s.rX n
    let r := trunc sf (match op with
      | .AND => x &&& y
      | .ORR => x ||| y
      | .EOR => x ^^^ y)
    .ok (if S then (s.setNZCV (logicFlags sf r)).wX d r else s.wX d r).next)
  | .MOVE_WIDE sf op d imm pos =>
    (let v := imm.toNat * 2 ^ pos
    let r := match op with
      | .Z => BitVec.ofNat 64 v
      | .N => trunc sf (BitVec.ofNat 64 (ones 64 - v))
      | .K =>
        let old := (trunc sf (s.rX d)).toNat
        BitVec.ofNat 64 (old - (old / 2 ^ pos % 65536) * 2 ^ pos + v)
    .ok (s.wX d r).next)
  | .BITFIELD sf inzero extend d n R S wmask tmask =>
    let w := dsz sf
    let dst := if inzero then 0 else (trunc sf (s.rX d)).toNat
    let src := (trunc sf (s.rX n)).toNat
    let bot := (dst &&& (ones w - wmask)) ||| (rorN w src R &&& wmask)
    let top := if extend then (if nbit src S then ones w else 0) else dst
    .ok (s.wX d (BitVec.ofNat 64 ((top &&& (ones w - tmask)) ||| (bot &&& tmask)))).next
  | .EXTR sf d n m lsb =>
    let w := dsz sf
    let cat := (trunc sf (s.rX n)).toNat * 2 ^ w + (trunc sf (s.rX m)).toNat
    .ok (s.wX d (BitVec.ofNat 64 ((cat >>> lsb) % 2 ^ w))).next
  | .SHIFTV sf sh d n m =>
    let w := dsz sf
    .ok (s.wX d (BitVec.ofNat 64 (shiftW w (trunc sf (s.rX n)).toNat sh ((s.rX m).toNat % w)))).next
  | .RBIT sf d n => .ok (s.wX d (BitVec.ofNat 64 (rbitN (trunc sf (s.rX n)).toNat (dsz sf)))).next
  | .REV sf c d n =>
    .ok (s.wX d (BitVec.ofNat 64 (revContainersN (trunc sf (s.rX n)).toNat c (dsz sf / (8 * c))))).next
  | .CLZ sf d n => .ok (s.wX d (BitVec.ofNat 64 (clzN (dsz sf) (trunc sf (s.rX n)).toNat))).next
  | .CLS sf d n => .ok (s.wX d (BitVec.ofNat 64 (clsN (dsz sf) (trunc sf (s.rX n)).toNat))).next
  | .DIV sf unsigned d n m =>
    let x := trunc sf (s.rX n)
    let y := trunc sf (s.rX m)
    let r := if unsigned then BitVec.ofNat 64 (x.toNat / y.toNat)
      else if sf then BitVec.sdiv x y
      else BitVec.setWidth 64 (BitVec.sdiv (BitVec.setWidth 32 x) (BitVec.setWidth 32 y))
    .ok (s.wX d r).next
  | .MADD_MSUB sf sub d n m a =>
    let p := s.rX n * s.rX m
    .ok (s.wX d (trunc sf (if sub then s.rX a - p else s.rX a + p))).next
  | .MADDL unsigned sub d n m a =>
    let ex (v : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (extN 32 64 v.toNat (!unsigned))
    let p := ex (s.rX n) * ex (s.rX m)
    .ok (s.wX d (if sub then s.rX a - p else s.rX a + p)).next
  | .MULH unsigned d n m =>
    let x := (s.rX n).toNat
    let y := (s.rX m).toNat
    let hi := (x * y) >>> 64
    let r := if unsigned then hi
      else (hi + 2 * 2 ^ 64 - (if 0x8000000000000000 ≤ x then y else 0) - (if 0x8000000000000000 ≤ y then x else 0)) % 2 ^ 64
    .ok (s.wX d (BitVec.ofNat 64 r)).next
  | .CSEL sf inv inc d n m cond =>
    let r := if condHolds cond s then s.rX n
      else
        let y := s.rX m
        let y1 := if inv then ~~~y else y
        if inc then y1 + 1 else y1
    .ok (s.wX d (trunc sf r)).next
  | .CCMP sf sub n useImm m cond nzcv =>
    if condHolds cond s then
      let y := if useImm then BitVec.ofNat 64 m else s.rX m
      let r := addWithCarry sf (trunc sf (s.rX n)) (if sub then ~~~y else y) sub
      .ok (s.setNZCV r.2).next
    else .ok (s.setNZCVBits nzcv).next
  | .LDST op size signed regsize t n am ordered =>
    (let bytes := 2 ^ size
    let base := s.rXSP n
    let aw : BitVec 64 × Option (BitVec 64) := match am with
      | .imm off wback post => (if post then base else base + off, if wback then .some (base + off) else .none)
      | .reg m ext sh => (base + extendReg true (s.rX m) ext sh, .none)
    let addr := aw.1
    let wb := aw.2
    let writeback (s' : State) : State := match wb with
      | .some nb => s'.wXSP n nb
      | .none => s'
    match op with
    | .LOAD =>
      (memRead tr s addr bytes ordered).bind fun v =>
        let s1 := s.wX t (loadExt bytes signed regsize v)
        .ok (if n == t && n != 31 then s1 else writeback s1).next
    | .STORE =>
      (memWrite tr s addr bytes (storeVal s t bytes) ordered).bind fun s1 => .ok (writeback s1).next)
  | .LDST_PAIR op size signed t t2 n off wback post =>
    (let bytes := 2 ^ size
    let base := s.rXSP n
    let addr := if post then base else base + off
    let writeback (s' : State) : State := if wback then s'.wXSP n (base + off) else s'
    match op with
    | .LOAD =>
      let rs := if size == 3 || signed then 64 else 32
      (memRead tr s addr bytes false).bind fun v1 =>
      (memRead tr s (addr + BitVec.ofNat 64 bytes) bytes false).bind fun v2 =>
        let s1 := (s.wX t (loadExt bytes signed rs v1)).wX t2 (loadExt bytes signed rs v2)
        .ok (if wback && (n == t || n == t2) && n != 31 then s1 else writeback s1).next
    | .STORE =>
      (memWrite tr s addr bytes (storeVal s t bytes) false).bind fun s1 =>
      (memWrite tr s1 (addr + BitVec.ofNat 64 bytes) bytes (storeVal s t2 bytes) false).bind fun s2 =>
        .ok (writeback s2).next)
  | .LDR_LIT size signed t off =>
    let bytes := 2 ^ size
    (memRead tr s (s.PC + off) bytes false).bind fun v => .ok (s.wX t (loadExt bytes signed 64 v)).next
  | .LDXR size t n =>
    (let bytes := 2 ^ size
    let addr := s.rXSP n
    match alignFault s addr bytes true .READ with
    | .some e => .exc e
    | .none =>
      match tr .READ addr with
      | .fault f => .exc (.DATA_ABORT f)
      | .ok pa _ => .ok ({ s.wX t (BitVec.ofNat 64 (readLE s.mem pa bytes)) with excl := .some (pa, bytes) }).next)
  | .STXR size st t n =>
    (let bytes := 2 ^ size
    let addr := s.rXSP n
    let data := storeVal s t bytes
    let status (s' : State) (failed : Bool) : State := ({ s'.wX st (BitVec.ofNat 64 (b2n failed)) with excl := .none }).next
    match alignFault s addr bytes true .WRITE with
    | .some e => .exc e
    | .none =>
      match s.excl with
      | .none => .ok (status s true)
      | .some (mpa, _) =>
        match tr .WRITE addr with
        | .fault f => .exc (.DATA_ABORT f)
        | .ok pa _ =>
          if pa == mpa && !fail then .ok (status { s with mem := writeLE s.mem pa data bytes } false)
          else .ok (status s true))
  | .B link off => .ok { (if link then s.wX 30 (s.PC + 4) else s) with PC := s.PC + off }
  | .B_COND cond off => .ok (if condHolds cond s then { s with PC := s.PC + off } else s.next)
  | .BRANCH_REG kind n =>
    (let target := s.rX n
    match kind with
    | .BLR => .ok { s.wX 30 (s.PC + 4) with PC := target }
    | _ => .ok { s with PC := target })
  | .CBZ sf nonzero t off =>
    let z := (trunc sf (s.rX t)).toNat == 0
    .ok (if z != nonzero then { s with PC := s.PC + off } else s.next)
  | .TBZ b nonzero t off =>
    .ok (if bit (s.rX t) b == nonzero then { s with PC := s.PC + off } else s.next)
  | .ADR page d imm =>
    let base := if page then BitVec.ofNat 64 (fld s.PC 12 52 * 4096) else s.PC
    .ok (s.wX d (base + imm)).next
  | .NOP => .ok s.next
  | .WFX wfe =>
    -- WFI: AArch64.CheckForWFxTrap, EL0 traps when SCTLR_EL1.nTWI (bit 16)
    -- is 0. WFE: the event register is not modelled; WFE behaves as when
    -- it is set (it is cleared and WFE completes, without a trap check).
    if !wfe && s.PSTATE.EL == .EL0 && !bit s.sys.SCTLR_EL1 16 then .exc (.WFX false)
    else .ok s.next
  | .CLREX => .ok { s with excl := .none }.next
  | .MRS t key =>
    (sysGate s key t false fun _ =>
      match sysRead s key with
      | .some v => .ok (s.wX t v).next
      | .none => .exc .UNDEFINED)
  | .MSR_REG key t =>
    (sysGate s key t true fun _ =>
      match sysWrite s key (s.rX t) with
      | .some s' => .ok s'.next
      | .none => .exc .UNDEFINED)
  | .MSR_IMM field imm =>
    (match field with
    | .SPSel =>
      (match s.PSTATE.EL with
       | .EL0 => .exc .UNDEFINED
       | .EL1 => .ok { s with PSTATE := { s.PSTATE with SPSel := nbit imm 0 } }.next)
    | .DAIFSet =>
      sysGate s (sreg 3 3 4 2 1) 31 true fun _ => .ok (s.setDAIF (s.daifBits ||| imm)).next
    | .DAIFClr =>
      sysGate s (sreg 3 3 4 2 1) 31 true fun _ => .ok (s.setDAIF (s.daifBits &&& (15 - imm))).next)
  | .SVC imm => .exc (.SVC imm)
  | .BRK imm => .exc (.BRK imm)
  | .ERET =>
    (match s.PSTATE.EL with
    | .EL0 => .exc .UNDEFINED
    | .EL1 => .ok (eret s))
  | .TLBI op t =>
    (match s.PSTATE.EL with
    | .EL0 => .exc .UNDEFINED
    | .EL1 => .ok (tlbi op (s.rX t) s).next)
  | .UNDEFINED => .exc .UNDEFINED

/-! ## The step -/

/-- Execute the word `w` as the instruction at `s.PC` (after the fetch).
An illegal execution state (`PSTATE.IL`) takes its exception first. -/
def execWord (fail : Bool) (tr : Translator) (w : BitVec 32) (s : State) : StepResult :=
  if s.PSTATE.IL then .exception .ILLEGAL_STATE (takeException s .ILLEGAL_STATE)
  else match exec fail tr (decode w) s with
    | .ok s' => .normal s'
    | .exc e => .exception e (takeException s e)

/-- The instruction fetch: PC alignment, then translation for execution. -/
def fetch (tr : Translator) (s : State) : Res (BitVec 32) :=
  if s.PC.toNat % 4 != 0 then .exc (.PC_ALIGN s.PC)
  else match tr .FETCH s.PC with
    | .fault f => .exc (.INSTR_ABORT f)
    | .ok pa _ => .ok (BitVec.ofNat 32 (readLE s.mem pa 4))

/-- One step with the exclusive-monitor oracle `fail` and translator `tr`. -/
def stepWith (fail : Bool) (tr : Translator) (s : State) : StepResult :=
  match fetch tr s with
  | .exc e => .exception e (takeException s e)
  | .ok w => execWord fail tr w s

/-- The deterministic step: fresh translation walks, store-exclusives
succeed whenever the monitor matches. -/
def step (s : State) : StepResult := stepWith false (translate s) s

/-- The specification: every outcome the architecture allows (as far as
the model goes): any translator that uses a fresh walk or a matching TLB
entry for each address, and either monitor outcome. -/
def StepSpec (s : State) (r : StepResult) : Prop :=
  ∃ fail tr, AllowedTranslator s tr ∧ r = stepWith fail tr s

theorem step_spec (s : State) : StepSpec s (step s) := ⟨false, translate s, translate_allowed s, rfl⟩

end Arm64
