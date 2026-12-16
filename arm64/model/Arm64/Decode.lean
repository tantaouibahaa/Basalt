/-!
# The A64 decoder (integer subset)

`decode : BitVec 32 → Instr` is total: every word decodes to an
instruction of the subset or to `UNDEFINED`. Field extraction is
`fld w lo len` (= `extractLsb'`) and `bit w i` (= `getLsbD`); there is no
well-founded recursion, so `decode` computes by `decide`/`rfl`.

The AST follows the Arm ARM's decode-time variables: each constructor
carries what the instruction's "decode" pseudocode computes (`d`, `n`,
`m`, `datasize` as `sf`, `sub_op`, `setflags`, the decoded immediates and
bit masks), so the execution semantics in `Exec.lean` reads like the
"operation" pseudocode. Register numbers are `Nat`s in `0..31`; whether 31
means the zero register or SP is decided by the execution of each class,
as in the Arm ARM.

Words outside the subset (SIMD and FP, SVE, pointer authentication,
atomics, LDTR/STTR, exclusive pairs, Armv8.1+ instructions, HVC/SMC which
are UNDEFINED without EL2/EL3, `DC ZVA`, `AT`, PSTATE fields other than
DAIFSet/DAIFClr/SPSel) decode to `UNDEFINED`.
-/

import Arm64.State

namespace Arm64

inductive ShiftType where
  | LSL
  | LSR
  | ASR
  | ROR

/-- `DecodeShift(op)`. -/
def ShiftType.ofNat : Nat → ShiftType
  | 0 => .LSL
  | 1 => .LSR
  | 2 => .ASR
  | _ => .ROR

inductive ExtendType where
  | UXTB
  | UXTH
  | UXTW
  | UXTX
  | SXTB
  | SXTH
  | SXTW
  | SXTX

/-- `DecodeRegExtend(op)`. -/
def ExtendType.ofNat : Nat → ExtendType
  | 0 => .UXTB
  | 1 => .UXTH
  | 2 => .UXTW
  | 3 => .UXTX
  | 4 => .SXTB
  | 5 => .SXTH
  | 6 => .SXTW
  | _ => .SXTX

inductive LogicalOp where
  | AND
  | ORR
  | EOR

def LogicalOp.ofOpc : Nat → LogicalOp
  | 1 => .ORR
  | 2 => .EOR
  | _ => .AND

inductive MoveWideOp where
  | N
  | Z
  | K

inductive BranchType where
  | BR
  | BLR
  | RET

inductive MemOp where
  | LOAD
  | STORE

/-- TLB maintenance operations. The inner-shareable (`…IS`) and
last-level (`…LE1`) variants have the same effect in a single-core model
that does not distinguish walk caches: they are folded into these four,
keeping `IS`/last-level as informative flags. -/
inductive TlbiOp where
  | VMALLE1
  | ASIDE1
  | VAE1
  | VAAE1

inductive PStateField where
  | DAIFSet
  | DAIFClr
  | SPSel

/-- Addressing modes of single-register loads and stores. -/
inductive AddrMode where
  /-- Base plus a decoded immediate offset (unsigned offset, unscaled,
  pre-index with `wback`, post-index with `wback` and `postindex`). -/
  | imm (offset : BitVec 64) (wback postindex : Bool)
  /-- Base plus an extended and shifted register. -/
  | reg (m : Nat) (ext : ExtendType) (shift : Nat)

inductive Instr where
  /-- ADD/ADDS/SUB/SUBS (immediate). `imm` is `imm12` already shifted. -/
  | ADD_SUB_IMM (sf sub S : Bool) (d n : Nat) (imm : BitVec 64)
  /-- ADD/ADDS/SUB/SUBS (shifted register). -/
  | ADD_SUB_SHIFT (sf sub S : Bool) (d n m : Nat) (shift : ShiftType) (amount : Nat)
  /-- ADD/ADDS/SUB/SUBS (extended register). -/
  | ADD_SUB_EXT (sf sub S : Bool) (d n m : Nat) (ext : ExtendType) (shift : Nat)
  /-- ADC/ADCS/SBC/SBCS. -/
  | ADC_SBC (sf sub S : Bool) (d n m : Nat)
  /-- AND/ORR/EOR/ANDS (immediate); `imm` is the decoded bit mask. -/
  | LOGICAL_IMM (sf : Bool) (op : LogicalOp) (S : Bool) (d n : Nat) (imm : BitVec 64)
  /-- AND/BIC/ORR/ORN/EOR/EON/ANDS/BICS (shifted register). -/
  | LOGICAL_SHIFT (sf : Bool) (op : LogicalOp) (S invert : Bool) (d n m : Nat) (shift : ShiftType) (amount : Nat)
  /-- MOVN/MOVZ/MOVK; `pos` is `hw * 16`. -/
  | MOVE_WIDE (sf : Bool) (op : MoveWideOp) (d : Nat) (imm : BitVec 16) (pos : Nat)
  /-- SBFM/BFM/UBFM with `R`, `S` and the masks of `DecodeBitMasks`. -/
  | BITFIELD (sf inzero extend : Bool) (d n : Nat) (R S : Nat) (wmask tmask : Nat)
  /-- EXTR. -/
  | EXTR (sf : Bool) (d n m : Nat) (lsb : Nat)
  /-- LSLV/LSRV/ASRV/RORV. -/
  | SHIFTV (sf : Bool) (shift : ShiftType) (d n m : Nat)
  | RBIT (sf : Bool) (d n : Nat)
  /-- REV16/REV32/REV; `container` is the container size in bytes. -/
  | REV (sf : Bool) (container : Nat) (d n : Nat)
  | CLZ (sf : Bool) (d n : Nat)
  | CLS (sf : Bool) (d n : Nat)
  /-- UDIV/SDIV. -/
  | DIV (sf unsigned : Bool) (d n m : Nat)
  /-- MADD/MSUB. -/
  | MADD_MSUB (sf sub : Bool) (d n m a : Nat)
  /-- SMADDL/SMSUBL/UMADDL/UMSUBL. -/
  | MADDL (unsigned sub : Bool) (d n m a : Nat)
  /-- SMULH/UMULH. -/
  | MULH (unsigned : Bool) (d n m : Nat)
  /-- CSEL/CSINC/CSINV/CSNEG (`else_inv`, `else_inc`). -/
  | CSEL (sf elseInv elseInc : Bool) (d n m : Nat) (cond : Nat)
  /-- CCMN/CCMP (register or immediate `m`). -/
  | CCMP (sf sub : Bool) (n : Nat) (useImm : Bool) (m : Nat) (cond : Nat) (nzcv : Nat)
  /-- Single-register loads and stores. `size` is log2 of the access size
  in bytes; `signed` loads sign-extend to `regsize` (32 or 64) bits;
  `ordered` marks LDAR/STLR (acquire/release, which require alignment). -/
  | LDST (op : MemOp) (size : Nat) (signed : Bool) (regsize : Nat) (t n : Nat) (addr : AddrMode) (ordered : Bool)
  /-- LDP/STP/LDPSW/LDNP/STNP; `size` is log2 of the element size. -/
  | LDST_PAIR (op : MemOp) (size : Nat) (signed : Bool) (t t2 n : Nat) (offset : BitVec 64) (wback postindex : Bool)
  /-- LDR/LDRSW (literal). -/
  | LDR_LIT (size : Nat) (signed : Bool) (t : Nat) (offset : BitVec 64)
  /-- LDXR/LDAXR (B/H/W/X). -/
  | LDXR (size : Nat) (t n : Nat)
  /-- STXR/STLXR (B/H/W/X), status register `s`. -/
  | STXR (size : Nat) (s t n : Nat)
  /-- B/BL. -/
  | B (link : Bool) (offset : BitVec 64)
  | B_COND (cond : Nat) (offset : BitVec 64)
  /-- BR/BLR/RET. -/
  | BRANCH_REG (kind : BranchType) (n : Nat)
  /-- CBZ/CBNZ. -/
  | CBZ (sf nonzero : Bool) (t : Nat) (offset : BitVec 64)
  /-- TBZ/TBNZ. -/
  | TBZ (bitPos : Nat) (nonzero : Bool) (t : Nat) (offset : BitVec 64)
  /-- ADR/ADRP. -/
  | ADR (page : Bool) (d : Nat) (imm : BitVec 64)
  /-- Hints other than WFE/WFI (NOP, YIELD, SEV, ...), DSB/DMB/ISB,
  prefetches and the cache maintenance operations `IC`/`DC` (other than
  `ZVA`): no-ops in the sequential model. -/
  | NOP
  /-- WFE (`wfe`) or WFI: a no-op, except that WFI at EL0 traps to EL1
  when `SCTLR_EL1.nTWI` is 0. -/
  | WFX (wfe : Bool)
  | CLREX
  /-- MRS; `key` is `op0:op1:CRn:CRm:op2` (instruction bits 20:5). -/
  | MRS (t : Nat) (key : Nat)
  /-- MSR (register). -/
  | MSR_REG (key : Nat) (t : Nat)
  /-- MSR (immediate) to DAIFSet/DAIFClr/SPSel; `imm` is CRm. -/
  | MSR_IMM (field : PStateField) (imm : Nat)
  | SVC (imm : BitVec 16)
  | BRK (imm : BitVec 16)
  | ERET
  /-- TLBI; `t` is the register operand. -/
  | TLBI (op : TlbiOp) (t : Nat)
  | UNDEFINED

/-! ## Data processing (immediate) -/

def decodeDPImm (w : BitVec 32) : Instr :=
  let sf := bit w 31
  let op := fld w 23 3
  let d := fld w 0 5
  let n := fld w 5 5
  if op < 2 then
    -- PC-relative addressing
    let imm := fld w 5 19 * 4 + fld w 29 2
    if bit w 31 then .ADR true d (sext64 33 (imm * 4096)) else .ADR false d (sext64 21 imm)
  else if op == 2 then
    let imm12 := fld w 10 12
    .ADD_SUB_IMM sf (bit w 30) (bit w 29) d n (BitVec.ofNat 64 (if bit w 22 then imm12 * 4096 else imm12))
  else if op == 4 then
    let N := fld w 22 1
    if !sf && N == 1 then .UNDEFINED else
    match decodeBitMasks N (fld w 10 6) (fld w 16 6) true (dsz sf) with
    | .none => .UNDEFINED
    | .some (wm, _) =>
      let opc := fld w 29 2
      .LOGICAL_IMM sf (LogicalOp.ofOpc opc) (opc == 3) d n (BitVec.ofNat 64 wm)
  else if op == 5 then
    let opc := fld w 29 2
    let hw := fld w 21 2
    if opc == 1 then .UNDEFINED
    else if !sf && 2 ≤ hw then .UNDEFINED
    else .MOVE_WIDE sf (if opc == 0 then .N else if opc == 2 then .Z else .K) d (BitVec.ofNat 16 (fld w 5 16)) (hw * 16)
  else if op == 6 then
    let opc := fld w 29 2
    let N := fld w 22 1
    let immr := fld w 16 6
    let imms := fld w 10 6
    if opc == 3 then .UNDEFINED
    else if sf && N == 0 then .UNDEFINED
    else if !sf && (N == 1 || 32 ≤ immr || 32 ≤ imms) then .UNDEFINED
    else match decodeBitMasks N imms immr false (dsz sf) with
      | .none => .UNDEFINED
      | .some (wm, tm) => .BITFIELD sf (opc != 1) (opc == 0) d n immr imms wm tm
  else if op == 7 then
    let imms := fld w 10 6
    if fld w 29 2 != 0 || bit w 21 then .UNDEFINED
    else if bit w 22 != sf then .UNDEFINED
    else if !sf && 32 ≤ imms then .UNDEFINED
    else .EXTR sf d n (fld w 16 5) imms
  else .UNDEFINED

/-! ## Branches, exception generation and system instructions -/

/-- The system instruction space (bits 31:22 = 1101010100). -/
def decodeSystem (w : BitVec 32) : Instr :=
  let L := bit w 21
  let op0 := fld w 19 2
  let op1 := fld w 16 3
  let crn := fld w 12 4
  let crm := fld w 8 4
  let op2 := fld w 5 3
  let t := fld w 0 5
  if op0 == 0 then
    if L then .UNDEFINED
    else if crn == 2 && op1 == 3 && t == 31 then
      (if crm == 0 && (op2 == 2 || op2 == 3) then .WFX (op2 == 2) else .NOP)
    else if crn == 3 && op1 == 3 && t == 31 then
      if op2 == 2 then .CLREX
      else if op2 == 4 || op2 == 5 || op2 == 6 then .NOP
      else .UNDEFINED
    else if crn == 4 && t == 31 then
      if op1 == 3 && op2 == 6 then .MSR_IMM .DAIFSet crm
      else if op1 == 3 && op2 == 7 then .MSR_IMM .DAIFClr crm
      else if op1 == 0 && op2 == 5 then .MSR_IMM .SPSel crm
      else .UNDEFINED
    else .UNDEFINED
  else if op0 == 1 then
    if L then .UNDEFINED
    else if crn == 8 && op1 == 0 && (crm == 3 || crm == 7) then
      if op2 == 0 then .TLBI .VMALLE1 t
      else if op2 == 2 then .TLBI .ASIDE1 t
      else if op2 == 1 || op2 == 5 then .TLBI .VAE1 t
      else if op2 == 3 || op2 == 7 then .TLBI .VAAE1 t
      else .UNDEFINED
    else if crn == 7 then
      -- IC IALLUIS, IC IALLU, IC IVAU
      if op1 == 0 && (crm == 1 || crm == 5) && op2 == 0 then .NOP
      else if op1 == 3 && crm == 5 && op2 == 1 then .NOP
      -- DC IVAC, ISW, CSW, CISW
      else if op1 == 0 && crm == 6 && (op2 == 1 || op2 == 2) then .NOP
      else if op1 == 0 && (crm == 10 || crm == 14) && op2 == 2 then .NOP
      -- DC CVAC, CVAU, CIVAC (DC CVAP, CRm = 12, is Armv8.2: UNDEFINED here)
      else if op1 == 3 && (crm == 10 || crm == 11 || crm == 14) && op2 == 1 then .NOP
      else .UNDEFINED
    else .UNDEFINED
  else if L then .MRS t (fld w 5 16)
  else .MSR_REG (fld w 5 16) t

def decodeBranchSys (w : BitVec 32) : Instr :=
  if fld w 26 5 == 5 then
    .B (bit w 31) (sext64 28 (fld w 0 26 * 4))
  else if fld w 25 6 == 0x1a then
    .CBZ (bit w 31) (bit w 24) (fld w 0 5) (sext64 21 (fld w 5 19 * 4))
  else if fld w 25 6 == 0x1b then
    .TBZ (fld w 31 1 * 32 + fld w 19 5) (bit w 24) (fld w 0 5) (sext64 16 (fld w 5 14 * 4))
  else if fld w 24 8 == 0x54 then
    if bit w 4 then .UNDEFINED else .B_COND (fld w 0 4) (sext64 21 (fld w 5 19 * 4))
  else if fld w 24 8 == 0xd4 then
    let opc := fld w 21 3
    let LL := fld w 0 2
    let imm := BitVec.ofNat 16 (fld w 5 16)
    if fld w 2 3 != 0 then .UNDEFINED
    else if opc == 0 && LL == 1 then .SVC imm
    else if opc == 1 && LL == 0 then .BRK imm
    else .UNDEFINED
  else if fld w 22 10 == 0x354 then decodeSystem w
  else if fld w 25 7 == 0x6b then
    let opc := fld w 21 4
    let n := fld w 5 5
    if fld w 16 5 != 31 || fld w 10 6 != 0 || fld w 0 5 != 0 then .UNDEFINED
    else if opc == 0 then .BRANCH_REG .BR n
    else if opc == 1 then .BRANCH_REG .BLR n
    else if opc == 2 then .BRANCH_REG .RET n
    else if opc == 4 && n == 31 then .ERET
    else .UNDEFINED
  else .UNDEFINED

/-! ## Loads and stores -/

/-- The single-register load/store classes (bits 29:27 = 111): the
addressing mode, then the memory operation from `size` and `opc`. -/
def decodeLdStReg (w : BitVec 32) : Instr :=
  let size := fld w 30 2
  let opc := fld w 22 2
  let t := fld w 0 5
  let n := fld w 5 5
  -- `some (mode, prefetchAllowed)`
  let mode : Option (AddrMode × Bool) :=
    if bit w 24 then .some (.imm (BitVec.ofNat 64 (fld w 10 12 * 2 ^ size)) false false, true)
    else if !bit w 21 then
      let imm9 := sext64 9 (fld w 12 9)
      let idx := fld w 10 2
      if idx == 0 then .some (.imm imm9 false false, true)
      else if idx == 1 then .some (.imm imm9 true true, false)
      else if idx == 3 then .some (.imm imm9 true false, false)
      else .none
    else if fld w 10 2 == 2 then
      let option := fld w 13 3
      if option % 4 < 2 then .none
      else .some (.reg (fld w 16 5) (ExtendType.ofNat option) (if bit w 12 then size else 0), true)
    else .none
  match mode with
  | .none => .UNDEFINED
  | .some (am, pf) =>
    let rs := if size == 3 then 64 else 32
    if opc == 0 then .LDST .STORE size false rs t n am false
    else if opc == 1 then .LDST .LOAD size false rs t n am false
    else if opc == 2 then
      if size == 3 then (if pf then .NOP else .UNDEFINED)
      else .LDST .LOAD size true 64 t n am false
    else if size < 2 then .LDST .LOAD size true 32 t n am false
    else .UNDEFINED

def decodeLdSt (w : BitVec 32) : Instr :=
  let size := fld w 30 2
  let t := fld w 0 5
  let n := fld w 5 5
  if bit w 26 then .UNDEFINED
  else if fld w 24 6 == 8 then
    -- load/store exclusive and ordered
    let L := bit w 22
    if bit w 21 then .UNDEFINED
    else if !bit w 23 then (if L then .LDXR size t n else .STXR size (fld w 16 5) t n)
    else if !bit w 15 then .UNDEFINED
    else .LDST (if L then .LOAD else .STORE) size false (if size == 3 then 64 else 32) t n (.imm 0 false false) true
  else if fld w 27 3 == 3 && fld w 24 2 == 0 then
    let off := sext64 21 (fld w 5 19 * 4)
    if size == 0 then .LDR_LIT 2 false t off
    else if size == 1 then .LDR_LIT 3 false t off
    else if size == 2 then .LDR_LIT 2 true t off
    else .NOP
  else if fld w 27 3 == 5 then
    let L := bit w 22
    let mode := fld w 23 3
    if size == 3 || 4 ≤ mode then .UNDEFINED
    else if size == 1 && (!L || mode == 0) then .UNDEFINED
    else
      let scale := if size == 2 then 3 else 2
      let off := BitVec.ofNat 64 ((sext64 7 (fld w 15 7)).toNat * 2 ^ scale)
      .LDST_PAIR (if L then .LOAD else .STORE) scale (size == 1) t (fld w 10 5) n off
        (mode == 1 || mode == 3) (mode == 1)
  else if fld w 27 3 == 7 then decodeLdStReg w
  else .UNDEFINED

/-! ## Data processing (register) -/

def decodeDPReg (w : BitVec 32) : Instr :=
  let sf := bit w 31
  let op := bit w 30
  let S := bit w 29
  let d := fld w 0 5
  let n := fld w 5 5
  let m := fld w 16 5
  if !bit w 28 then
    let shift := fld w 22 2
    let imm6 := fld w 10 6
    if !bit w 24 then
      let opc := fld w 29 2
      if !sf && 32 ≤ imm6 then .UNDEFINED
      else .LOGICAL_SHIFT sf (LogicalOp.ofOpc opc) (opc == 3) (bit w 21) d n m (ShiftType.ofNat shift) imm6
    else if !bit w 21 then
      if shift == 3 then .UNDEFINED
      else if !sf && 32 ≤ imm6 then .UNDEFINED
      else .ADD_SUB_SHIFT sf op S d n m (ShiftType.ofNat shift) imm6
    else
      let imm3 := fld w 10 3
      if shift != 0 || 4 < imm3 then .UNDEFINED
      else .ADD_SUB_EXT sf op S d n m (ExtendType.ofNat (fld w 13 3)) imm3
  else
    let op2 := fld w 21 4
    let cond := fld w 12 4
    if op2 == 0 then
      if fld w 10 6 == 0 then .ADC_SBC sf op S d n m else .UNDEFINED
    else if op2 == 2 then
      if !S || bit w 10 || bit w 4 then .UNDEFINED
      else .CCMP sf op n (bit w 11) m cond (fld w 0 4)
    else if op2 == 4 then
      if S || bit w 11 then .UNDEFINED
      else .CSEL sf op (bit w 10) d n m cond
    else if op2 == 6 then
      let opcode := fld w 10 6
      if S then .UNDEFINED
      else if op then
        if m != 0 then .UNDEFINED
        else if opcode == 0 then .RBIT sf d n
        else if opcode == 1 then .REV sf 2 d n
        else if opcode == 2 then .REV sf 4 d n
        else if opcode == 3 then (if sf then .REV sf 8 d n else .UNDEFINED)
        else if opcode == 4 then .CLZ sf d n
        else if opcode == 5 then .CLS sf d n
        else .UNDEFINED
      else if opcode == 2 then .DIV sf true d n m
      else if opcode == 3 then .DIV sf false d n m
      else if opcode == 8 then .SHIFTV sf .LSL d n m
      else if opcode == 9 then .SHIFTV sf .LSR d n m
      else if opcode == 10 then .SHIFTV sf .ASR d n m
      else if opcode == 11 then .SHIFTV sf .ROR d n m
      else .UNDEFINED
    else if 8 ≤ op2 then
      let op31 := fld w 21 3
      let o0 := bit w 15
      let a := fld w 10 5
      if fld w 29 2 != 0 then .UNDEFINED
      else if op31 == 0 then .MADD_MSUB sf o0 d n m a
      else if !sf then .UNDEFINED
      else if op31 == 1 then .MADDL false o0 d n m a
      else if op31 == 5 then .MADDL true o0 d n m a
      else if op31 == 2 && !o0 then .MULH false d n m
      else if op31 == 6 && !o0 then .MULH true d n m
      else .UNDEFINED
    else .UNDEFINED

/-! ## Top level -/

/-- Decode an A64 instruction word by its `op0` field (bits 28:25). -/
def decode (w : BitVec 32) : Instr :=
  let op0 := fld w 25 4
  if op0 / 2 == 4 then decodeDPImm w
  else if op0 / 2 == 5 then decodeBranchSys w
  else if op0 % 2 == 0 && (op0 / 4) % 2 == 1 then decodeLdSt w
  else if op0 % 8 == 5 then decodeDPReg w
  else .UNDEFINED

end Arm64
