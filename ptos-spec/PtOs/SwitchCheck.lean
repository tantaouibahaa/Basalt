/-!
# `__pt_switch`: concrete sanity checks

A concrete entry state `cState` (MMU off, the extracted words at their
link address, a hand-made incoming frame `cFrame` at `next_sp`):

* `cPre` proves it satisfies `SwitchPre`, so `pt_switch` predicts the
  final state; `cRun_ok0`…`cRun_ok12` check by evaluation (`decide`) that 43 steps of
  the model really end there: the PC, every restored register, SP, `x0`,
  DAIF, the pushed frame and `*prev_sp` are the predicted values.
* `cBad_differs`: with the `ldp x19, x20` word changed to `ldp x20, x19`
  (registers swapped) the same check fails, so the check is sensitive to
  the bytes.
* `core_undefined`: the core model alone (without the SIMD&FP extension)
  takes an UNDEFINED exception at `stp d8, d9` (step 8).
-/

import PtOs.Switch

namespace PtOs.Check

open Arm64 PtOs

/-- `prev_sp`, `next_sp` and the stack pointer of the outgoing thread. -/
def cP : Nat := 0x80000
def cN : Nat := 0xa0000
def cSP : Nat := 0x90000

/-- The incoming frame: distinct values in every slot, a return address,
DAIF = D, A, I (not F), FPCR = 0x03000000, FPSR = 0x10. -/
def cFrame : SwitchFrame :=
  { x19 := 0x1919, x20 := 0x2020, x21 := 0x2121, x22 := 0x2222, x23 := 0x2323, x24 := 0x2424,
    x25 := 0x2525, x26 := 0x2626, x27 := 0x2727, x28 := 0x2828, x29 := 0x2929, x30 := 0x400a0000,
    d8 := 0xd8d8, d9 := 0xd9d9, d10 := 0xd1d1, d11 := 0xd111, d12 := 0xd121, d13 := 0xd131,
    d14 := 0xd141, d15 := 0xd151, daif := 0x380, fpCtl := 0x0000001003000000, spEl0 := 0x7000,
    tpidrEl0 := 0x7171 }

def nthWord : List (BitVec 32) → Nat → BitVec 32
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: ws, n + 1 => nthWord ws n

/-- Memory: the code (`code`, normally `ptSwitchCode`) at its address, the
incoming frame at `cN`, zero elsewhere. -/
def cMem (code : List (BitVec 32)) (a : BitVec 64) : BitVec 8 :=
  if codeLo ≤ a.toNat ∧ a.toNat < codeHi then
    BitVec.ofNat 8 ((nthWord code ((a.toNat - codeLo) / 4)).toNat >>> (8 * ((a.toNat - codeLo) % 4)))
  else if cN ≤ a.toNat ∧ a.toNat < cN + 192 then frameByte cFrame.slot (a.toNat - cN)
  else 0

/-- All system registers 0 (in particular `SCTLR_EL1`: MMU off). -/
def zeroSys : SysRegs :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def cCore (code : List (BitVec 32)) : State :=
  { R := fun j => if j.val = 0 then BitVec.ofNat 64 cP else if j.val = 1 then BitVec.ofNat 64 cN
      else if j.val = 2 then 0x4242 else BitVec.ofNat 64 (0x1000 + j.val),
    SP_EL0 := 0x5000, SP_EL1 := BitVec.ofNat 64 cSP, PC := ptSwitchAddr,
    PSTATE := ⟨false, false, false, false, false, true, false, false, .EL1, true, false⟩,
    sys := { zeroSys with FPCR := 0x02000000, FPSR := 0x1, TPIDR_EL0 := 0x5151 },
    mem := cMem code, excl := .none, tlb := [] }

def cStateOf (code : List (BitVec 32)) : XState :=
  ⟨cCore code, fun j => BitVec.ofNat 128 (0xd000 + j.val)⟩

def cState : XState := cStateOf ptSwitchCode

/-! ## The hypotheses hold -/

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

theorem and_split (a b : Bool) : (a && b) = true → a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem allBelow_spec (p : Nat → Bool) : ∀ n, allBelow p n = true → ∀ i, i < n → p i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_succ_le_zero i)
  | succ n ih =>
    intro h i hi
    obtain ⟨ha, hp⟩ := and_split _ _ h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | he
    · exact ih ha i hl
    · rw [he]; exact hp

theorem cFrameAt : FrameAt cState.core.mem (swN cState) cFrame := by
  intro i hi
  have h := allBelow_spec (fun i => decide (readLE (cMem ptSwitchCode) (BitVec.ofNat 64 (cN + 8 * i)) 8 = (cFrame.slot i).toNat))
    24 (by decide) i hi
  exact of_decide_eq_true h

theorem cF : swF cState = cSP - 192 := rfl
theorem cNv : swN cState = cN := rfl
theorem cPv : swP cState = cP := rfl
theorem cMMU : bit cState.core.sys.SCTLR_EL1 0 = false := by decide

-- Large numerals stay out of `omega` (slow for `checker2`): the layout facts
-- are closed comparisons, checked by `decide`.
theorem below (L S y : Nat) (h : S ≤ L) (h1 : L ≤ y) (h2 : y < S) : False := by omega

theorem in_frames (F P y : Nat) (hy : (F - 192 ≤ y ∧ y < F - 192 + 192) ∨ (P ≤ y ∧ y < P + 8)) (h1 : 192 ≤ F)
    (h2 : P ≤ F) : y < F + 8 := by omega

theorem cW (y : Nat) (hy : swW cState y) : y < cSP + 8 := by
  unfold swW at hy
  rw [cF, cPv] at hy
  exact in_frames cSP cP y hy (by decide) (by decide)

theorem c48 (va : BitVec 64) (X : Nat) (h : va.toNat < X) (hX : X ≤ 2 ^ 48) : va.toNat < 2 ^ 48 :=
  Nat.lt_of_lt_of_le h hX

theorem cCode : codeAt cState.core.mem ptSwitchAddr ptSwitchCode := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩

theorem cNextDisj : ∀ y, swN cState ≤ y → y < swN cState + 192 → ¬ swW cState y :=
  fun y h1 _ hw => below cN (cSP + 8) y (by decide) h1 (cW y hw)

theorem cCodeDisj : ∀ y, codeLo ≤ y → y < codeHi → ¬ swW cState y :=
  fun y h1 _ hw => below codeLo (cSP + 8) y (by decide) h1 (cW y hw)

theorem cFetch : ∀ va : BitVec 64, codeLo ≤ va.toNat → va.toNat < codeHi → IdAt cState.core (swW cState) .FETCH va :=
  fun va _ h2 => idAt_mmu_off _ _ _ va cMMU (c48 va _ h2 (by decide))

theorem cWrite : ∀ va : BitVec 64, swW cState va.toNat → IdAt cState.core (swW cState) .WRITE va :=
  fun va hw => idAt_mmu_off _ _ _ va cMMU (c48 va _ (cW _ hw) (by decide))

theorem cRead : ∀ va : BitVec 64, swN cState ≤ va.toNat → va.toNat < swN cState + 192 →
    IdAt cState.core (swW cState) .READ va := by
  intro va _ h2
  rw [cNv] at h2
  exact idAt_mmu_off _ _ _ va cMMU (c48 va _ h2 (by decide))

theorem cPre : SwitchPre cState := by
  have t1 : 192 ≤ cState.core.SP_EL1.toNat := by decide
  have t2 : cState.core.SP_EL1.toNat % 16 = 0 := by decide
  have t3 : swP cState % 8 = 0 := by decide
  have t4 : swP cState + 8 ≤ 2 ^ 64 := by decide
  have t5 : swN cState % 16 = 0 := by decide
  have t6 : swN cState + 192 ≤ 2 ^ 64 := by decide
  have t7 : swP cState + 8 ≤ swF cState ∨ swF cState + 192 ≤ swP cState := by decide
  have t8 : cState.core.PC = ptSwitchAddr := rfl
  have t9 : cState.core.PSTATE.IL = false := rfl
  have t10 : cState.core.PSTATE.EL = .EL1 := rfl
  have t11 : cState.core.PSTATE.SPSel = true := rfl
  exact ⟨t8, cCode, t9, t10, t11, t1, t2, t3, t4, t5, t6, t7, cNextDisj, cCodeDisj, cFetch, cWrite, cRead⟩

/-- What the theorem predicts for `cState`. -/
theorem cPredicted : ∃ x, xrun ptSwitchLen cState = .normal x ∧ SwitchPost cState cFrame x :=
  pt_switch cState cFrame cPre cFrameAt

/-! ## The run, by evaluation -/

/-- `f` on the result of running 43 steps from `cStateOf code` (`false` on an
exception). -/
def onRun (code : List (BitVec 32)) (f : XState → Bool) : Bool :=
  match xrun 43 (cStateOf code) with
  | .normal x => f x
  | .exception _ _ => false

/-! The predicted values (`SwitchPost` with `cFrame`), checked on the result
of actually running 43 steps, a few per theorem (each `decide` re-runs
the 43 steps; `checker2` has a work budget per declaration). The pushed
frame holds `x19 = 0x1013`, `x30 = 0x101e`, `d8 = 0xd008`, DAIF = A
(`4 << 6`), `fp_ctl` = FPCR | FPSR << 32, `SP_EL0`, `TPIDR_EL0` of `cState`. -/

theorem cRun_ok0 : onRun ptSwitchCode (fun x =>
    x.core.PC == cFrame.x30 &&
    x.core.SP_EL1 == BitVec.ofNat 64 (cN + 192) &&
    x.core.rX 0 == 0x4242) = true := by decide

theorem cRun_ok1 : onRun ptSwitchCode (fun x =>
    x.core.rX 19 == cFrame.x19 &&
    x.core.rX 20 == cFrame.x20 &&
    x.core.rX 21 == cFrame.x21) = true := by decide

theorem cRun_ok2 : onRun ptSwitchCode (fun x =>
    x.core.rX 22 == cFrame.x22 &&
    x.core.rX 23 == cFrame.x23 &&
    x.core.rX 24 == cFrame.x24) = true := by decide

theorem cRun_ok3 : onRun ptSwitchCode (fun x =>
    x.core.rX 25 == cFrame.x25 &&
    x.core.rX 26 == cFrame.x26 &&
    x.core.rX 27 == cFrame.x27) = true := by decide

theorem cRun_ok4 : onRun ptSwitchCode (fun x =>
    x.core.rX 28 == cFrame.x28 &&
    x.core.rX 29 == cFrame.x29 &&
    x.core.rX 30 == cFrame.x30) = true := by decide

theorem cRun_ok5 : onRun ptSwitchCode (fun x =>
    x.rD 8 == cFrame.d8 &&
    x.rD 9 == cFrame.d9 &&
    x.rD 10 == cFrame.d10) = true := by decide

theorem cRun_ok6 : onRun ptSwitchCode (fun x =>
    x.rD 11 == cFrame.d11 &&
    x.rD 12 == cFrame.d12 &&
    x.rD 13 == cFrame.d13) = true := by decide

theorem cRun_ok7 : onRun ptSwitchCode (fun x =>
    x.rD 14 == cFrame.d14 &&
    x.rD 15 == cFrame.d15 &&
    x.core.sys.FPCR == 0x03000000) = true := by decide

theorem cRun_ok8 : onRun ptSwitchCode (fun x =>
    x.core.sys.FPSR == 0x10 &&
    x.core.SP_EL0 == cFrame.spEl0 &&
    x.core.sys.TPIDR_EL0 == cFrame.tpidrEl0) = true := by decide

theorem cRun_ok9 : onRun ptSwitchCode (fun x =>
    x.core.PSTATE.D == true &&
    x.core.PSTATE.A == true &&
    x.core.PSTATE.I == true) = true := by decide

theorem cRun_ok10 : onRun ptSwitchCode (fun x =>
    x.core.PSTATE.F == false &&
    readLE x.core.mem (BitVec.ofNat 64 cP) 8 == cSP - 192 &&
    readLE x.core.mem (BitVec.ofNat 64 (cSP - 192)) 8 == 0x1013) = true := by decide

theorem cRun_ok11 : onRun ptSwitchCode (fun x =>
    readLE x.core.mem (BitVec.ofNat 64 (cSP - 192 + 88)) 8 == 0x101e &&
    readLE x.core.mem (BitVec.ofNat 64 (cSP - 192 + 96)) 8 == 0xd008 &&
    readLE x.core.mem (BitVec.ofNat 64 (cSP - 192 + 160)) 8 == 0x100) = true := by decide

theorem cRun_ok12 : onRun ptSwitchCode (fun x =>
    readLE x.core.mem (BitVec.ofNat 64 (cSP - 192 + 168)) 8 == 0x0000000102000000 &&
    readLE x.core.mem (BitVec.ofNat 64 (cSP - 192 + 176)) 8 == 0x5000 &&
    readLE x.core.mem (BitVec.ofNat 64 (cSP - 192 + 184)) 8 == 0x5151) = true := by decide

/-- `ldp x19, x20, [sp]` (`0xa94053f3`) changed to `ldp x20, x19, [sp]`. -/
def badCode : List (BitVec 32) := ptSwitchCode.map fun w => if w == 0xa94053f3 then 0xa9404ff4 else w

theorem cBad_differs : onRun badCode (fun x => x.core.rX 19 == cFrame.x19) = false := by decide

/-- …because it loads `x19` and `x20` the other way round. -/
theorem cBad_swapped :
    onRun badCode (fun x => x.core.rX 19 == cFrame.x20 && x.core.rX 20 == cFrame.x19) = true := by decide

/-- Without the SIMD&FP extension the core model faults on `stp d8, d9`. -/
theorem core_undefined :
    (match run 8 cState.core with
     | .exception .UNDEFINED s => s.sys.ELR_EL1 == BitVec.ofNat 64 (codeLo + 4 * 7)
     | _ => false) = true := by decide

end PtOs.Check
