/-!
# Validation examples

Concrete executions checked by `decide` (or `rfl` where the statement is
an equation of ASTs). Encodings are `llvm-mc -triple=aarch64
-show-encoding` output; expected values are computed by hand from the Arm
ARM pseudocode (`AddWithCarry`, `DecodeBitMasks`, `ShiftReg`,
`ExtendReg`, `AArch64.TakeException`, the stage-1 descriptor formats),
including the classic edge cases (signed overflow at `INT_MAX + 1`,
`INT_MIN / -1`, division by zero, 32-bit results zero-extended).

Every `step` example starts from `prog w regs`: EL1h, MMU off, the
instruction word `w` at `PC = 0x80000`, the listed registers set and the
rest 0, `SP_EL1 = 0x90000`, `SP_EL0 = 0xa0000`, `VBAR_EL1 = 0x10000`.
With the MMU off data accesses are Device memory, so they are aligned.
-/

import Arm64.Vector

namespace Arm64.Examples

open Arm64

def base : State :=
  { R := fun _ => 0, SP_EL0 := 0xa0000, SP_EL1 := 0x90000, PC := 0x80000,
    PSTATE := ⟨false, false, false, false, true, true, true, true, .EL1, true, false⟩,
    sys := { zeroSys with VBAR_EL1 := 0x10000 },
    mem := fun _ => 0, excl := .none, tlb := [] }

def setRegs : List (Nat × BitVec 64) → State → State
  | [], s => s
  | (n, v) :: l, s => setRegs l (if n == 31 then s.wSP v else s.wX n v)

/-- `w` at the PC of `base` (as code bytes), with registers set. -/
def prog (w : BitVec 32) (regs : List (Nat × BitVec 64)) : State :=
  setRegs regs { base with mem := writeLE base.mem base.PC w.toNat 4 }

/-- The state after one step. -/
def run (w : BitVec 32) (regs : List (Nat × BitVec 64)) : State := (step (prog w regs)).state

def runFrom (s : State) : State := (step s).state

/-! ## Decoding -/

example : decode 0x91000400 = .ADD_SUB_IMM true false false 0 0 1 := rfl
example : decode 0xab020020 = .ADD_SUB_SHIFT true false true 0 1 2 .LSL 0 := rfl
example : decode 0xd10083ff = .ADD_SUB_IMM true true false 31 31 32 := rfl
example : decode 0x8b22c820 = .ADD_SUB_EXT true false false 0 1 2 .SXTW 2 := rfl
example : decode 0x92401c20 = .LOGICAL_IMM true .AND false 0 1 0xff := rfl
example : decode 0xd2103c20 = .LOGICAL_IMM true .EOR false 0 1 0xffff0000ffff0000 := rfl
example : decode 0xd3442c20 = .BITFIELD true true false 0 1 4 11 0xf0000000000000ff 0xff := rfl
example : decode 0x9ac22020 = .SHIFTV true .LSL 0 1 2 := rfl
example : decode 0xdac00c20 = .REV true 8 0 1 := rfl
example : decode 0x9bc27c20 = .MULH true 0 1 2 := rfl
example : decode 0xfa421024 = .CCMP true true 1 false 2 1 4 := rfl
example : decode 0xf8008c20 = .LDST .STORE 3 false 64 0 1 (.imm 8 true false) false := rfl
example : decode 0xa9bf7bfd = .LDST_PAIR .STORE 3 false 29 30 31 0xfffffffffffffff0 true false := rfl
example : decode 0xc8027c23 = .STXR 3 2 3 1 := rfl
example : decode 0x889ffc20 = .LDST .STORE 2 false 32 0 1 (.imm 0 false false) true := rfl
example : decode 0x97ffffff = .B true 0xfffffffffffffffc := rfl
example : decode 0xb6f80040 = .TBZ 63 false 0 8 := rfl
example : decode 0xd53b4200 = .MRS 0 (sreg 3 3 4 2 0) := rfl
example : decode 0xd50342df = .MSR_IMM .DAIFSet 2 := rfl
example : decode 0xd4000841 = .SVC 0x42 := rfl
example : decode 0xd5088340 = .TLBI .ASIDE1 0 := rfl
example : decode 0xd5088320 = .TLBI .VAE1 0 := rfl
example : decode 0xd508871f = .TLBI .VMALLE1 31 := rfl
example : decode 0xd69f03e0 = .ERET := rfl
-- barriers, hints and cache maintenance are no-ops
example : decode 0xd5033f9f = .NOP := rfl
example : decode 0xd5033fdf = .NOP := rfl
example : decode 0xd503207f = .WFX false := rfl
example : decode 0xd503205f = .WFX true := rfl
example : decode 0xd508751f = .NOP := rfl
example : decode 0xd50b7b20 = .NOP := rfl
-- UDF, HVC (no EL2), SIMD (`fadd d0, d1, d2`) are UNDEFINED
example : decode 0x00000000 = .UNDEFINED := rfl
example : decode 0xd4000002 = .UNDEFINED := rfl
example : decode 0x1e622820 = .UNDEFINED := rfl

/-! ## Arithmetic and flags -/

-- add x0, x0, #1: decode then execute.
example : (run 0x91000400 [(0, 41)]).rX 0 = 42 := by decide
example : (run 0x91000400 [(0, 41)]).PC = 0x80004 := by decide
-- add x0, sp, #16 reads SP_EL1 (EL1h); sub sp, sp, #32 writes it.
example : (run 0x910043e0 []).rX 0 = 0x90010 := by decide
example : (run 0xd10083ff []).SP_EL1 = 0x8ffe0 := by decide
-- adds x0, x1, x2: INT64_MAX + 1 overflows: N = 1, V = 1 (NZCV = 0b1001).
example : (run 0xab020020 [(1, 0x7fffffffffffffff), (2, 1)]).nzcvBits = 9 := by decide
example : (run 0xab020020 [(1, 0x7fffffffffffffff), (2, 1)]).rX 0 = 0x8000000000000000 := by decide
-- adds x0, x1, x2: 2^64 - 1 + 1 = 0 with carry: Z = 1, C = 1.
example : (run 0xab020020 [(1, 0xffffffffffffffff), (2, 1)]).nzcvBits = 6 := by decide
-- subs x0, x1, x2 (cmp): 1 - 2: N = 1, C = 0 (borrow).
example : (run 0xeb020020 [(1, 1), (2, 2)]).nzcvBits = 8 := by decide
-- subs: x - x: Z = 1, C = 1.
example : (run 0xeb020020 [(1, 5), (2, 5)]).nzcvBits = 6 := by decide
-- subs: INT64_MIN - 1 overflows: C = 1, V = 1.
example : (run 0xeb020020 [(1, 0x8000000000000000), (2, 1)]).nzcvBits = 3 := by decide
-- adds w0, w1, w2: 32-bit: 0xffffffff + 1 = 0 (Z, C), the upper half is cleared.
example : (run 0x2b020020 [(1, 0xabcdef01ffffffff), (2, 1)]).nzcvBits = 6 := by decide
example : (run 0x2b020020 [(0, 0xffffffffffffffff), (1, 0xffffffff), (2, 1)]).rX 0 = 0 := by decide
-- adds x3, x1, x2, lsl #4
example : (run 0xab021023 [(1, 1), (2, 2)]).rX 3 = 33 := by decide
-- add x0, x1, w2, sxtw #2: w2 = -1
example : (run 0x8b22c820 [(1, 100), (2, 0xffffffff)]).rX 0 = 96 := by decide
-- adcs x0, x1, x2 with C = 1 (set by a previous cmp): 1 + 2 + 1
example : (runFrom (State.setNZCVBits (prog 0xba020020 [(1, 1), (2, 2)]) 2)).rX 0 = 4 := by decide
-- sbc w0, w1, w2 with C = 0: 5 - 3 - 1
example : (run 0x5a020020 [(1, 5), (2, 3)]).rX 0 = 1 := by decide

/-! ## Logical, move wide, bitfield, shifts -/

example : (run 0x92401c20 [(1, 0x1234)]).rX 0 = 0x34 := by decide
-- mov w0, #0x55555555 (orr w0, wzr, #imm): DecodeBitMasks with esize 2
example : (run 0x3200f3e0 []).rX 0 = 0x55555555 := by decide
example : (run 0xd2103c20 [(1, 0xffffffffffffffff)]).rX 0 = 0x0000ffff0000ffff := by decide
-- ands x0, x1, #0x8000000000000000: N = 1, C = V = 0
example : (run 0xf2410020 [(1, 0x8000000000000001)]).nzcvBits = 8 := by decide
-- bic x0, x1, x2, lsr #4
example : (run 0x8a621020 [(1, 0xff), (2, 0xf0)]).rX 0 = 0xf0 := by decide
-- orn w0, w1, w2
example : (run 0x2a220020 [(1, 0), (2, 0xffff0000)]).rX 0 = 0xffff := by decide
example : (run 0xd2a24680 []).rX 0 = 0x12340000 := by decide
-- movn w0, #0 is 0xffffffff, zero-extended
example : (run 0x12800000 [(0, 0xffffffffffffffff)]).rX 0 = 0xffffffff := by decide
example : (run 0xf2f7dde0 [(0, 0x1111222233334444)]).rX 0 = 0xbeef222233334444 := by decide
example : (run 0xd3442c20 [(1, 0xabcd)]).rX 0 = 0xbc := by decide
example : (run 0x93442c20 [(1, 0xf80)]).rX 0 = 0xfffffffffffffff8 := by decide
example : (run 0xb3780c20 [(0, 0xffff), (1, 0x5)]).rX 0 = 0xf5ff := by decide
example : (run 0x93c24020 [(1, 0x1111), (2, 0x2222333344445555)]).rX 0 = 0x1111222233334444 := by decide
-- the register shift amount is taken modulo the datasize
example : (run 0x9ac22020 [(1, 1), (2, 65)]).rX 0 = 2 := by decide
example : (run 0x1ac22820 [(1, 0x80000000), (2, 4)]).rX 0 = 0xf8000000 := by decide
example : (run 0x9ac22c20 [(1, 1), (2, 1)]).rX 0 = 0x8000000000000000 := by decide
example : (run 0xdac01020 [(1, 1)]).rX 0 = 63 := by decide
example : (run 0xdac01020 [(1, 0)]).rX 0 = 64 := by decide
example : (run 0x5ac01420 [(1, 0xffffffff)]).rX 0 = 31 := by decide
example : (run 0xdac00020 [(1, 1)]).rX 0 = 0x8000000000000000 := by decide
example : (run 0xdac00c20 [(1, 0x0102030405060708)]).rX 0 = 0x0807060504030201 := by decide
example : (run 0x5ac00420 [(1, 0x11223344)]).rX 0 = 0x22114433 := by decide

/-! ## Multiply and divide -/

example : (run 0x9ac20820 [(1, 7), (2, 0)]).rX 0 = 0 := by decide
example : (run 0x9ac20c20 [(1, 0x8000000000000000), (2, 0xffffffffffffffff)]).rX 0 = 0x8000000000000000 := by decide
example : (run 0x9ac20c20 [(1, 0xfffffffffffffff9), (2, 2)]).rX 0 = 0xfffffffffffffffd := by decide
example : (run 0x9b020c20 [(1, 3), (2, 4), (3, 5)]).rX 0 = 17 := by decide
example : (run 0x1b028c20 [(1, 3), (2, 4), (3, 5)]).rX 0 = 0xfffffff9 := by decide
example : (run 0x9bc27c20 [(1, 0xffffffffffffffff), (2, 0xffffffffffffffff)]).rX 0 = 0xfffffffffffffffe := by decide
-- smulh(-1, 1) = -1 (the high half of a negative product)
example : (run 0x9b427c20 [(1, 0xffffffffffffffff), (2, 1)]).rX 0 = 0xffffffffffffffff := by decide
example : (run 0x9b427c20 [(1, 0x8000000000000000), (2, 0x8000000000000000)]).rX 0 = 0x4000000000000000 := by decide
example : (run 0x9b220c20 [(1, 0xffffffff), (2, 2), (3, 10)]).rX 0 = 8 := by decide
example : (run 0x9ba28c20 [(1, 0xffffffff), (2, 1), (3, 0x100000000)]).rX 0 = 1 := by decide

/-! ## Conditional select and compare -/

example : (run 0x9a820020 [(1, 1), (2, 2)]).rX 0 = 2 := by decide
example : (runFrom (State.setNZCVBits (prog 0x9a820020 [(1, 1), (2, 2)]) 4)).rX 0 = 1 := by decide
-- cset w0, ne (csinc w0, wzr, wzr, eq)
example : (run 0x1a9f07e0 []).rX 0 = 1 := by decide
-- csinv x0, x1, x2, lt with N = V: not taken, ~x2
example : (run 0xda82b020 [(2, 0)]).rX 0 = 0xffffffffffffffff := by decide
-- csneg x0, x1, x2, ge: taken
example : (run 0xda82a420 [(1, 9), (2, 3)]).rX 0 = 9 := by decide
-- ccmp x1, x2, #4, ne: Z = 0 so compare 5 with 5: NZCV = 0b0110
example : (run 0xfa421024 [(1, 5), (2, 5)]).nzcvBits = 6 := by decide
-- ccmp with the condition false: NZCV := #4
example : (runFrom (State.setNZCVBits (prog 0xfa421024 [(1, 5), (2, 6)]) 4)).nzcvBits = 4 := by decide
-- ccmn w1, #5, #2, eq with Z = 0: NZCV := #2
example : (run 0x3a450822 [(1, 0xfffffffb)]).nzcvBits = 2 := by decide

/-! ## Loads and stores (MMU off: Device memory, physical addresses) -/

def withMem (s : State) (a : BitVec 64) (v n : Nat) : State := { s with mem := writeLE s.mem a v n }

example : (runFrom (withMem (prog 0xf9400020 [(1, 0x1000)]) 0x1000 0x1122334455667788 8)).rX 0 = 0x1122334455667788 := by decide
example : readLE (run 0xb9000422 [(1, 0x1000), (2, 0xdeadbeefcafe)]).mem 0x1004 4 = 0xbeefcafe := by decide
example : (runFrom (withMem (prog 0x39800420 [(1, 0x1000)]) 0x1001 0x80 1)).rX 0 = 0xffffffffffffff80 := by decide
-- ldrh w0, [x1], #2: post-index writeback
example : (runFrom (withMem (prog 0x78402420 [(1, 0x1000)]) 0x1000 0xbeef 2)).rX 1 = 0x1002 := by decide
-- str x0, [x1, #8]!: pre-index
example : (run 0xf8008c20 [(0, 7), (1, 0x1000)]).rX 1 = 0x1008 := by decide
example : readLE (run 0xf8008c20 [(0, 7), (1, 0x1000)]).mem 0x1008 8 = 7 := by decide
example : (runFrom (withMem (prog 0xf85f8020 [(1, 0x1008)]) 0x1000 42 8)).rX 0 = 42 := by decide
example : (runFrom (withMem (prog 0xf8627820 [(1, 0x1000), (2, 3)]) 0x1018 99 8)).rX 0 = 99 := by decide
example : (runFrom (withMem (prog 0xb8a2d820 [(1, 0x1010), (2, 0xfffffffc)]) 0x1000 0x80000000 4)).rX 0 =
    0xffffffff80000000 := by decide
-- stp x29, x30, [sp, #-16]! then the frame is in memory and SP moved
example : (run 0xa9bf7bfd [(29, 1), (30, 2)]).SP_EL1 = 0x8fff0 := by decide
example : readLE (run 0xa9bf7bfd [(29, 1), (30, 2)]).mem 0x8fff8 8 = 2 := by decide
example : (runFrom (withMem (prog 0xa8c17bfd []) 0x90000 0x0000000700000005 8)).rX 29 = 0x0000000700000005 := by decide
example : (runFrom (withMem (prog 0x69400440 [(2, 0x1000)]) 0x1000 0x00000001ffffffff 8)).rX 0 = 0xffffffffffffffff := by decide
-- ldr x0, #8 (literal)
example : (runFrom (withMem (prog 0x58000040 []) 0x80008 0x55 8)).rX 0 = 0x55 := by decide
-- An unaligned access to Device memory (MMU off) is an alignment fault:
-- data abort, same EL (EC 0x25), DFSC 0b100001, FAR = the address.
example : (run 0xf9400020 [(1, 0x1001)]).sys.ESR_EL1 = 0x96000021 := by decide
example : (run 0xf9400020 [(1, 0x1001)]).sys.FAR_EL1 = 0x1001 := by decide
example : (run 0xf9400020 [(1, 0x1001)]).PC = 0x10200 := by decide

/-! ## Exclusives -/

-- ldxr x0, [x1]; stxr w2, x3, [x1]: the store succeeds (w2 = 0).
example : (runFrom { (runFrom (withMem (prog 0xc85f7c20 [(1, 0x1000), (3, 9)]) 0x1000 5 8)) with
    mem := writeLE (writeLE base.mem 0x1000 5 8) 0x80004 0xc8027c23 4 }).rX 2 = 0 := by decide
example : readLE (runFrom { (runFrom (withMem (prog 0xc85f7c20 [(1, 0x1000), (3, 9)]) 0x1000 5 8)) with
    mem := writeLE (writeLE base.mem 0x1000 5 8) 0x80004 0xc8027c23 4 }).mem 0x1000 8 = 9 := by decide
-- Without a reservation, stxr fails (w2 = 1) and memory is unchanged.
example : (run 0xc8027c23 [(1, 0x1000), (2, 7), (3, 9)]).rX 2 = 1 := by decide
example : readLE (run 0xc8027c23 [(1, 0x1000), (3, 9)]).mem 0x1000 8 = 0 := by decide
-- The oracle: a spurious failure with a matching reservation.
example : (match stepWith true (translate (prog 0xc8027c23 [(1, 0x1000), (3, 9)]))
    { prog 0xc8027c23 [(1, 0x1000), (3, 9)] with excl := .some (0x1000, 8) } with
    | .normal s => s.rX 2 == 1
    | .exception _ _ => false) = true := by decide
-- A misaligned exclusive is an alignment fault.
example : (run 0xc85f7c20 [(1, 0x1004)]).sys.ESR_EL1 = 0x96000021 := by decide

/-! ## Branches -/

example : (run 0x14000002 []).PC = 0x80008 := by decide
example : (run 0x97ffffff []).PC = 0x7fffc := by decide
example : (run 0x97ffffff []).rX 30 = 0x80004 := by decide
example : (run 0xd61f0020 [(1, 0x4000)]).PC = 0x4000 := by decide
example : (run 0xd63f0020 [(1, 0x4000)]).rX 30 = 0x80004 := by decide
example : (run 0xd65f03c0 [(30, 0x5000)]).PC = 0x5000 := by decide
example : (run 0x54000060 []).PC = 0x80004 := by decide
example : (runFrom (State.setNZCVBits (prog 0x54000060 []) 4)).PC = 0x8000c := by decide
example : (run 0xb4000080 []).PC = 0x80010 := by decide
example : (run 0x35000080 [(0, 0x100000000)]).PC = 0x80004 := by decide
example : (run 0xb6f80040 [(0, 0x8000000000000000)]).PC = 0x80004 := by decide
example : (run 0x37180040 [(0, 8)]).PC = 0x80008 := by decide
example : (run 0x10000060 []).rX 0 = 0x8000c := by decide
example : (run 0xb0000000 []).rX 0 = 0x81000 := by decide

/-! ## System registers and PSTATE -/

example : (runFrom (State.setNZCVBits (prog 0xd53b4200 []) 9)).rX 0 = 0x90000000 := by decide
example : (run 0xd51b4200 [(0, 0x60000000)]).nzcvBits = 6 := by decide
example : (run 0xd53b4220 []).rX 0 = 0x3c0 := by decide
example : (runFrom (State.setDAIF (prog 0xd50342df []) 0)).daifBits = 2 := by decide
example : (run 0xd5034fff []).daifBits = 0 := by decide
example : (run 0xd50040bf []).PSTATE.SPSel = false := by decide
example : (run 0xd5384240 []).rX 0 = 4 := by decide
example : (run 0xd518d080 [(0, 0x1234)]).sys.TPIDR_EL1 = 0x1234 := by decide
example : (run 0xd5184100 [(0, 0x777)]).SP_EL0 = 0x777 := by decide
-- mrs x0, ctr_el0 (read-only identification register)
example : (runFrom { prog 0xd53b0020 [] with sys := { base.sys with CTR_EL0 := 0x8444c004 } }).rX 0 = 0x8444c004 :=
  by decide

/-! ## Exceptions -/

def atEL0 (s : State) : State := { s with PSTATE := { s.PSTATE with EL := .EL0, SPSel := false, D := false,
  A := false, I := false, F := false } }

-- svc #0x42 from EL0: lower-EL vector (VBAR + 0x400), ELR = PC + 4,
-- ESR = EC 0x15 | IL | imm16, SPSR = EL0t with DAIF clear, DAIF masked.
example : (runFrom (atEL0 (prog 0xd4000841 []))).PC = 0x10400 := by decide
example : (runFrom (atEL0 (prog 0xd4000841 []))).sys.ELR_EL1 = 0x80004 := by decide
example : (runFrom (atEL0 (prog 0xd4000841 []))).sys.ESR_EL1 = 0x56000042 := by decide
example : (runFrom (State.setNZCVBits (atEL0 (prog 0xd4000841 [])) 4)).sys.SPSR_EL1 = 0x40000000 := by decide
example : (runFrom (atEL0 (prog 0xd4000841 []))).daifBits = 15 := by decide
example : (runFrom (atEL0 (prog 0xd4000841 []))).PSTATE.EL = .EL1 := by decide
-- NZCV is unchanged by exception entry
example : (runFrom (State.setNZCVBits (atEL0 (prog 0xd4000841 [])) 4)).nzcvBits = 4 := by decide
-- svc from EL1h: current-EL SP_ELx vector (VBAR + 0x200)
example : (run 0xd4000841 []).PC = 0x10200 := by decide
-- udf #0 from EL1h: EC 0, ELR = PC
example : (run 0x00000000 []).sys.ESR_EL1 = 0x02000000 := by decide
example : (run 0x00000000 []).sys.ELR_EL1 = 0x80000 := by decide
-- brk #1: EC 0x3c
example : (run 0xd4200020 []).sys.ESR_EL1 = 0xf2000001 := by decide
-- An EL1 register read from EL0 is UNDEFINED.
example : (runFrom (atEL0 (prog 0xd538d080 []))).sys.ESR_EL1 = 0x02000000 := by decide
-- mrs daif at EL0 with SCTLR_EL1.UMA = 0 traps (EC 0x18, ISS with direction = read).
example : (runFrom (atEL0 (prog 0xd53b4220 []))).sys.ESR_EL1 = 0x6232d005 := by decide
-- eret to EL0t: PSTATE from SPSR_EL1, PC from ELR_EL1.
def eretState : State :=
  let s := prog 0xd69f03e0 []
  { s with sys := { s.sys with ELR_EL1 := 0x400000, SPSR_EL1 := 0x20000000 } }
example : (runFrom eretState).PC = 0x400000 := by decide
example : (runFrom eretState).PSTATE.EL = .EL0 := by decide
example : (runFrom eretState).nzcvBits = 2 := by decide
example : (runFrom eretState).daifBits = 0 := by decide
-- an illegal return (SPSR.M = EL2h) sets PSTATE.IL; the next instruction
-- takes an Illegal Execution State exception (EC 0x0e)
def illegalState : State :=
  let s := prog 0xd69f03e0 []
  { s with sys := { s.sys with ELR_EL1 := 0x80000, SPSR_EL1 := 0x9 } }
example : (runFrom illegalState).PSTATE.IL = true := by decide
example : (runFrom (runFrom illegalState)).sys.ESR_EL1 = 0x3a000000 := by decide
-- a branch to a misaligned address: PC alignment fault on the next fetch
example : (runFrom (run 0xd61f0020 [(1, 0x4002)])).sys.ESR_EL1 = 0x8a000000 := by decide
-- interrupts: an unmasked IRQ at EL0 goes to VBAR + 0x480
example : ((takeInterrupt (atEL0 base) false).map State.PC) = .some 0x10480 := rfl
example : ((takeInterrupt base false).map State.PC) = .none := rfl

/-! ## Translation (SCTLR_EL1.M = 1) -/

/-- A page descriptor: output address, AP[2:1], AF, UXN, PXN, AttrIndx 1
(Normal memory in `mair`). -/
def pageDesc (pa ap : Nat) (af uxn pxn : Bool) : Nat :=
  pa + 3 + 4 + ap * 64 + 3 * 256 + b2n af * 1024 + b2n pxn * 2 ^ 53 + b2n uxn * 2 ^ 54

/-- Page tables at 0x40000 (L1), 0x41000 (L2), 0x42000 (L3) for VAs
0x0000–0x4fff:
* 0x0000 → 0x80000, code: AP = 11 (read-only at EL0 and EL1), executable;
* 0x1000 → 0x90000, kernel data: AP = 00 (EL1 only), UXN, PXN;
* 0x2000 → 0x91000, user data: AP = 01 (read/write at EL0 and EL1), UXN, PXN;
* 0x3000 → 0x92000 with AF = 0;
* 0x4000: invalid. -/
def mmuMem : BitVec 64 → BitVec 8 :=
  let m := writeLE (fun _ => 0) 0x40000 (0x41000 + 3) 8
  let m := writeLE m 0x41000 (0x42000 + 3) 8
  let m := writeLE m 0x42000 (pageDesc 0x80000 3 true false false) 8
  let m := writeLE m 0x42008 (pageDesc 0x90000 0 true true true) 8
  let m := writeLE m 0x42010 (pageDesc 0x91000 1 true true true) 8
  let m := writeLE m 0x42018 (pageDesc 0x92000 1 false true true) 8
  let m := writeLE m 0x90000 0x4b45524e454c 8
  writeLE m 0x91000 0x55534552 8

/-- MMU on: T0SZ = 25, 4 KiB granule, TTBR0 = 0x40000 with ASID 5,
MAIR attr1 = Normal; the instruction `w` at VA 0 (PA 0x80000). -/
def mmuProg (w : BitVec 32) (regs : List (Nat × BitVec 64)) : State :=
  setRegs regs { base with
    PC := 0
    mem := writeLE mmuMem 0x80000 w.toNat 4
    sys := { base.sys with SCTLR_EL1 := 1, TCR_EL1 := 25, MAIR_EL1 := 0xff00, TTBR0_EL1 := 0x0005000000040000 } }

-- The walk: VA 0x1000 is the level-3 page at 0x90000.
example : (match walk (mmuProg 0 []) 0x1008 with
    | .ok e => e.outAddr 0x1008 == 0x90008 && e.level == 3 && e.AP == 0
    | .fault _ _ => false) = true := by decide
-- EL1 reads kernel data through the MMU.
example : (runFrom (mmuProg 0xf9400020 [(1, 0x1000)])).rX 0 = 0x4b45524e454c := by decide
-- EL0 reads user data.
example : (runFrom (atEL0 (mmuProg 0xf9400020 [(1, 0x2000)]))).rX 0 = 0x55534552 := by decide
-- EL0 reading kernel data (AP = 00): permission fault, level 3:
-- EC 0x24 (lower EL), DFSC 0b001111, FAR = VA.
example : (runFrom (atEL0 (mmuProg 0xf9400020 [(1, 0x1000)]))).sys.ESR_EL1 = 0x9200000f := by decide
example : (runFrom (atEL0 (mmuProg 0xf9400020 [(1, 0x1000)]))).sys.FAR_EL1 = 0x1000 := by decide
-- EL1 writing read-only code: permission fault with WnR.
example : (runFrom (mmuProg 0xf9000020 [(1, 0x0)])).sys.ESR_EL1 = 0x9600004f := by decide
-- Access flag fault, level 3.
example : (runFrom (mmuProg 0xf9400020 [(1, 0x3000)])).sys.ESR_EL1 = 0x9600000b := by decide
-- Invalid level-3 descriptor: translation fault, level 3.
example : (runFrom (mmuProg 0xf9400020 [(1, 0x4000)])).sys.ESR_EL1 = 0x96000007 := by decide
-- Beyond the 39-bit VA range (T0SZ = 25): translation fault, level 0.
example : (runFrom (mmuProg 0xf9400020 [(1, 0x8000000000)])).sys.ESR_EL1 = 0x96000004 := by decide
-- Instruction fetch from a UXN page at EL0: instruction abort (EC 0x20), permission, level 3.
example : (runFrom { atEL0 (mmuProg 0xd503201f []) with PC := 0x2000 }).sys.ESR_EL1 = 0x8200000f := by decide

/-! ## The TLB -/

/-- A state whose TLB holds a stale entry for VA 0x1000 (ASID 5,
non-global) granting EL0 read/write, as left by an earlier mapping. -/
def staleEntry : TlbEntry :=
  { nG := true, asid := 5, level := 3, va := 0x1000, pa := 0x91000, AP := 1, UXN := true, PXN := true, attrIndx := 1 }

-- With the stale entry, an EL0 read may succeed (the spec allows it) ...
example : translateUsing (atEL0 (mmuProg 0 [])) (.ok staleEntry) .READ 0x1000 = .ok 0x91000 false := rfl
-- ... while the fresh walk faults.
example : (match translate (atEL0 (mmuProg 0 [])) .READ 0x1000 with
    | .fault f => f.fsc == 0x0f
    | .ok _ _ => false) = true := by decide
-- `tlbi aside1is, x0` with ASID 5 removes it; a global entry survives.
example : (runFrom { mmuProg 0xd5088340 [(0, 0x0005000000000000)] with
    tlb := [staleEntry, { staleEntry with nG := false }] }).tlb.length = 1 := by decide
-- `tlbi vae1is` for page 1 (any ASID-5 or global entry for it) and `tlbi vmalle1`.
example : (runFrom { mmuProg 0xd5088320 [(0, 0x0005000000000001)] with
    tlb := [staleEntry, { staleEntry with nG := false }, { staleEntry with va := 0x2000 }] }).tlb.length = 1 := by decide
example : (runFrom { mmuProg 0xd508871f [] with tlb := [staleEntry, staleEntry] }).tlb.length = 0 := by decide
-- tlbFill caches a fresh walk.
example : (tlbFill (mmuProg 0 []) 0x2000).tlb.length = 1 := by decide

end Arm64.Examples
