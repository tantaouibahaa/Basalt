/-!
# The calling-convention discipline of compiled code, checked on the bytes

A small abstract interpreter for AArch64 code, proved sound against the
model (`Arm64.exec`, `Arm64.xstep`), whose results are checked by
evaluation: it shows that a compiled function, run from its entry, comes
back to `x30` with `SP` and the callee-saved registers restored, without
having written a given set of protected bytes, under stated contracts for
the functions it calls and a stated assumption on the stores it makes
through pointers it did not derive from `SP`.

The abstract state at an instruction (`AS`) records the stack depth `d`
(`SP = SP₀ - d`, `SP₀` the entry `SP`), which registers hold which entry
register's value (`regs`), and which 8-byte stack slots (`SP₀ - o`) hold
which entry register's value (`slots`: the saved callee-saved registers),
whether `PerCpu::current` (8 bytes at `TPIDR_EL1 + 8`) still holds its entry
value (`cur`; registers may also hold `TPIDR_EL1` or that value, the
pseudo-registers `kTp` and `kCur`, or a pointer into the frame, `SP₀ - q`,
the pseudo-register `kFp q`), and which registers and frame blocks may hold
another value derived from `SP` (`sp`, checked by `taintOk`, not used by
the soundness proof). Loads and stores in the frame (through `SP`, pushes
and pops included, or through a frame pointer: `frameTF`) and stores at
`TPIDR_EL1 + imm` into the `PerCpu` are proved exactly; A1 is assumed only
of the other stores the certificate lists. The SIMD&FP instructions of the
model's two extensions are handled too (`tfP`, `tfS`). A call may pass a
frame pointer as an out-parameter (`Fn.outs`): the callee's contract lets
it write that window of the caller's frame and no other byte of it.
`tfW` is the transfer of one word; `tf_sound` says that every normal step
of the model from a state the abstract state describes (`Gam`) reaches a
state the successor's abstract state describes, and `disc_returns` that a
run of a function whose certificate checks returns as `RootPost` says.
-/

import Arm64.StepLemmas
import Arm64.SymTrap

namespace PtOs.Disc

open Arm64
open Arm64.Proofs

/-! ## The effect of an instruction that writes at most one register -/

/-- `a` is `s` with at most the registers `wr` written, memory satisfying
`M`, and only state the discipline does not track otherwise changed
(flags, `DAIF`, the exclusive monitor, the timer registers); `PC`
unchanged. -/
structure Pre (wr : Nat → Prop) (M : (BitVec 64 → BitVec 8) → Prop) (s a : State) : Prop where
  pc : a.PC = s.PC
  x : ∀ j, ¬ wr j → a.rX j = s.rX j
  sp : a.SP_EL1 = s.SP_EL1
  mem : M a.mem
  el : a.PSTATE.EL = s.PSTATE.EL
  spsel : a.PSTATE.SPSel = s.PSTATE.SPSel
  il : a.PSTATE.IL = s.PSTATE.IL
  sctlr : a.sys.SCTLR_EL1 = s.sys.SCTLR_EL1
  tcr : a.sys.TCR_EL1 = s.sys.TCR_EL1
  ttbr0 : a.sys.TTBR0_EL1 = s.sys.TTBR0_EL1
  mair : a.sys.MAIR_EL1 = s.sys.MAIR_EL1
  tpidr : a.sys.TPIDR_EL1 = s.sys.TPIDR_EL1

/-- The same after the `PC` moved to the next word. -/
structure RegEff (wr : Nat → Prop) (M : (BitVec 64 → BitVec 8) → Prop) (s s' : State) : Prop where
  pre : Pre wr M s { s' with PC := s.PC }
  pc : s'.PC = s.PC + 4

/-- Memory unchanged. -/
def Same (s : State) : (BitVec 64 → BitVec 8) → Prop := fun m => m = s.mem

theorem pre_refl {wr : Nat → Prop} (s : State) : Pre wr (Same s) s s :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pre_any {wr : Nat → Prop} (s : State) : Pre wr (fun _ => True) s s :=
  ⟨rfl, fun _ _ => rfl, rfl, True.intro, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pre_mem {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {m : BitVec 64 → BitVec 8}
    (h : Pre wr M s a) (hm : M m) : Pre wr M s { a with mem := m } :=
  ⟨h.pc, h.x, h.sp, hm, h.el, h.spsel, h.il, h.sctlr, h.tcr, h.ttbr0, h.mair, h.tpidr⟩

theorem wX_rX_ne' (s : State) (n j : Nat) (v : BitVec 64) (h : j ≠ n) : (s.wX n v).rX j = s.rX j := by
  unfold State.wX
  by_cases hn : n < 31
  · rw [dif_pos hn]
    unfold State.rX
    by_cases hj : j < 31
    · rw [dif_pos hj, dif_pos hj]
      exact if_neg (fun e => h (congrArg (fun (f : Fin 31) => f.val) e))
    · rw [dif_neg hj, dif_neg hj]
  · rw [dif_neg hn]

theorem wX_fields (s : State) (n : Nat) (v : BitVec 64) :
    (s.wX n v).PC = s.PC ∧ (s.wX n v).SP_EL1 = s.SP_EL1 ∧ (s.wX n v).mem = s.mem ∧ (s.wX n v).PSTATE = s.PSTATE ∧
      (s.wX n v).sys = s.sys := by
  unfold State.wX
  by_cases hn : n < 31
  · rw [dif_pos hn]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [dif_neg hn]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pre_wX {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {d : Nat} {v : BitVec 64} (h : Pre wr M s a) (hd : wr d) :
    Pre wr M s (a.wX d v) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields a d v
  refine ⟨f1.trans h.pc, fun j hj => ?_, f2.trans h.sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : j ≠ d := fun e => hj (e ▸ hd)
    rw [wX_rX_ne' a d j v hne]
    exact h.x j hj
  · rw [f3]; exact h.mem
  · rw [f4]; exact h.el
  · rw [f4]; exact h.spsel
  · rw [f4]; exact h.il
  · rw [f5]; exact h.sctlr
  · rw [f5]; exact h.tcr
  · rw [f5]; exact h.ttbr0
  · rw [f5]; exact h.mair
  · rw [f5]; exact h.tpidr

theorem pre_wXSP {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {d : Nat} {v : BitVec 64} (h : Pre wr M s a) (hd : wr d)
    (hlt : d < 31) : Pre wr M s (a.wXSP d v) := by
  rw [wXSP_lt a d v hlt]
  exact pre_wX h hd

theorem pre_nzcv {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {f : BitVec.Nzcv} (h : Pre wr M s a) : Pre wr M s (a.setNZCV f) :=
  ⟨h.pc, h.x, h.sp, h.mem, h.el, h.spsel, h.il, h.sctlr, h.tcr, h.ttbr0, h.mair, h.tpidr⟩

theorem pre_nzcvBits {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {v : Nat} (h : Pre wr M s a) : Pre wr M s (a.setNZCVBits v) :=
  ⟨h.pc, h.x, h.sp, h.mem, h.el, h.spsel, h.il, h.sctlr, h.tcr, h.ttbr0, h.mair, h.tpidr⟩

theorem pre_daif {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {v : Nat} (h : Pre wr M s a) : Pre wr M s (a.setDAIF v) :=
  ⟨h.pc, h.x, h.sp, h.mem, h.el, h.spsel, h.il, h.sctlr, h.tcr, h.ttbr0, h.mair, h.tpidr⟩

theorem pre_excl {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {e : Option (BitVec 64 × Nat)} (h : Pre wr M s a) :
    Pre wr M s { a with excl := e } :=
  ⟨h.pc, h.x, h.sp, h.mem, h.el, h.spsel, h.il, h.sctlr, h.tcr, h.ttbr0, h.mair, h.tpidr⟩

theorem pre_ite {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a b : State} {c : Prop} {inst : Decidable c} (ha : Pre wr M s a) (hb : Pre wr M s b) :
    Pre wr M s (@ite State c inst a b) := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha
  · rw [if_neg hc]; exact hb

theorem regEff_next {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} (h : Pre wr M s a) : RegEff wr M s a.next := by
  refine ⟨?_, ?_⟩
  · have e : ({ a.next with PC := s.PC } : State) = a := by
      show ({ a with PC := s.PC } : State) = a
      rw [← h.pc]
    rw [e]
    exact h
  · show a.PC + 4 = s.PC + 4
    rw [h.pc]

/-! ## The instructions that write at most one register -/

/-- The system registers an `MSR` of the code may write: `NZCV`, `DAIF`
and the physical and virtual timers (`CNTP_*`, `CNTV_*`); nothing the
translation reads, not `SP_EL0`, not `TPIDR_EL1`. -/
def plainKey (key : Nat) : Bool :=
  key == sreg 3 3 4 2 0 || key == sreg 3 3 4 2 1 || key == sreg 3 3 14 2 0 || key == sreg 3 3 14 2 1 ||
    key == sreg 3 3 14 2 2 || key == sreg 3 3 14 3 0 || key == sreg 3 3 14 3 1 || key == sreg 3 3 14 3 2

/-- The register an instruction of this class writes (31: none), if the
instruction is of the class: data processing that does not write `SP`,
`MRS`, `ADR`, literal loads, `MSR` of a `plainKey`, `MSR DAIFSet/DAIFClr`,
hints, barriers and `CLREX`. -/
def simpleDst : Instr → Option Nat
  | .ADD_SUB_IMM _ _ S d _ _ => if d < 31 || S then .some d else .none
  | .ADD_SUB_SHIFT _ _ _ d _ _ _ _ => .some d
  | .ADD_SUB_EXT _ _ S d _ _ _ _ => if d < 31 || S then .some d else .none
  | .ADC_SBC _ _ _ d _ _ => .some d
  | .LOGICAL_IMM _ _ S d _ _ => if d < 31 || S then .some d else .none
  | .LOGICAL_SHIFT _ _ _ _ d _ _ _ _ => .some d
  | .MOVE_WIDE _ _ d _ _ => .some d
  | .BITFIELD _ _ _ d _ _ _ _ _ => .some d
  | .EXTR _ d _ _ _ => .some d
  | .SHIFTV _ _ d _ _ => .some d
  | .RBIT _ d _ => .some d
  | .REV _ _ d _ => .some d
  | .CLZ _ d _ => .some d
  | .CLS _ d _ => .some d
  | .DIV _ _ d _ _ => .some d
  | .MADD_MSUB _ _ d _ _ _ => .some d
  | .MADDL _ _ d _ _ _ => .some d
  | .MULH _ d _ _ => .some d
  | .CSEL _ _ _ d _ _ _ => .some d
  | .CCMP _ _ _ _ _ _ _ => .some 31
  | .ADR _ d _ => .some d
  | .LDR_LIT _ _ t _ => .some t
  | .NOP => .some 31
  | .WFX _ => .some 31
  | .CLREX => .some 31
  | .MRS t _ => .some t
  | .MSR_REG key _ => if plainKey key then .some 31 else .none
  | .MSR_IMM .DAIFSet _ => .some 31
  | .MSR_IMM .DAIFClr _ => .some 31
  | _ => .none

theorem pre_iteD {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a b : State} {c : Prop} {inst : Decidable c} (ha : c → Pre wr M s a)
    (hb : ¬ c → Pre wr M s b) : Pre wr M s (@ite State c inst a b) := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha hc
  · rw [if_neg hc]; exact hb hc

theorem bor_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem lt31_of {d : Nat} {S : Bool} (h : (decide (d < 31) || S) = true) (hS : ¬ S = true) : d < 31 := by
  rcases bor_true h with h1 | h1
  · exact of_decide_eq_true h1
  · exact absurd h1 hS

/-- What `MSR` of a `plainKey` changes. -/
theorem sysWrite_plain {s s' : State} {key : Nat} {v : BitVec 64} (hk : plainKey key = true)
    (h : sysWrite s key v = .some s') : Pre (fun j => j = 31) (Same s) s s' := by
  unfold plainKey at hk
  have hr : ∀ (k : Nat), key = k → sysWrite s k v = .some s' := fun k e => e ▸ h
  rcases bor_true hk with hk | hk
  · rcases bor_true hk with hk | hk
    · rcases bor_true hk with hk | hk
      · rcases bor_true hk with hk | hk
        · rcases bor_true hk with hk | hk
          · rcases bor_true hk with hk | hk
            · rcases bor_true hk with hk | hk
              · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
                have e : sysWrite s (sreg 3 3 4 2 0) v = .some (s.setNZCVBits (fld v 28 4)) := rfl
                rw [e] at h1
                cases h1
                exact pre_nzcvBits (pre_refl _)
              · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
                have e : sysWrite s (sreg 3 3 4 2 1) v = .some (s.setDAIF (fld v 6 4)) := rfl
                rw [e] at h1
                cases h1
                exact pre_daif (pre_refl _)
            · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
              have e : sysWrite s (sreg 3 3 14 2 0) v = .some { s with sys := { s.sys with
                  CNTP_CVAL_EL0 := BitVec.ofNat 64 (s.sys.CNTPCT_EL0.toNat + (sext64 32 (v.toNat % 2 ^ 32)).toNat) } } := rfl
              rw [e] at h1
              cases h1
              exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
            have e : sysWrite s (sreg 3 3 14 2 1) v = .some { s with sys := { s.sys with
                CNTP_CTL_EL0 := BitVec.ofNat 64 (fld v 0 2) } } := rfl
            rw [e] at h1
            cases h1
            exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
          have e : sysWrite s (sreg 3 3 14 2 2) v = .some { s with sys := { s.sys with CNTP_CVAL_EL0 := v } } := rfl
          rw [e] at h1
          cases h1
          exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
        have e : sysWrite s (sreg 3 3 14 3 0) v = .some { s with sys := { s.sys with
            CNTV_CVAL_EL0 := BitVec.ofNat 64 (s.sys.CNTPCT_EL0.toNat + (sext64 32 (v.toNat % 2 ^ 32)).toNat) } } := rfl
        rw [e] at h1
        cases h1
        exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
      have e : sysWrite s (sreg 3 3 14 3 1) v = .some { s with sys := { s.sys with
          CNTV_CTL_EL0 := BitVec.ofNat 64 (fld v 0 2) } } := rfl
      rw [e] at h1
      cases h1
      exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h1 := hr _ (Nat.eq_of_beq_eq_true _ _ hk)
    have e : sysWrite s (sreg 3 3 14 3 2) v = .some { s with sys := { s.sys with CNTV_CVAL_EL0 := v } } := rfl
    rw [e] at h1
    cases h1
    exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **An instruction of the simple class** writes at most its register `d`
and advances the `PC` (at EL1, with any translator). -/
theorem exec_simple {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL1) (i : Instr) (d : Nat)
    (h : simpleDst i = .some d) : ResOk (RegEff (fun j => j = d) (Same s) s) (exec false tr i s) := by
  have r := pre_refl (wr := fun j => j = d) s
  cases i with
  | ADD_SUB_IMM sf sub S d0 n imm =>
    have h' : (if (decide (d0 < 31) || S) = true then Option.some d0 else Option.none) = Option.some d := h
    by_cases hc : (decide (d0 < 31) || S) = true
    · rw [if_pos hc] at h'
      cases h'
      exact regEff_next (pre_iteD (fun _ => pre_wX (pre_nzcv r) rfl) (fun hS => pre_wXSP r rfl (lt31_of hc hS)))
    · rw [if_neg hc] at h'
      cases h'
  | ADD_SUB_SHIFT sf sub S d0 n m sh amt =>
    cases h
    exact regEff_next (pre_ite (pre_wX (pre_nzcv r) rfl) (pre_wX r rfl))
  | ADD_SUB_EXT sf sub S d0 n m ext sh =>
    have h' : (if (decide (d0 < 31) || S) = true then Option.some d0 else Option.none) = Option.some d := h
    by_cases hc : (decide (d0 < 31) || S) = true
    · rw [if_pos hc] at h'
      cases h'
      exact regEff_next (pre_iteD (fun _ => pre_wX (pre_nzcv r) rfl) (fun hS => pre_wXSP r rfl (lt31_of hc hS)))
    · rw [if_neg hc] at h'
      cases h'
  | ADC_SBC sf sub S d0 n m =>
    cases h
    exact regEff_next (pre_ite (pre_wX (pre_nzcv r) rfl) (pre_wX r rfl))
  | LOGICAL_IMM sf op S d0 n imm =>
    have h' : (if (decide (d0 < 31) || S) = true then Option.some d0 else Option.none) = Option.some d := h
    by_cases hc : (decide (d0 < 31) || S) = true
    · rw [if_pos hc] at h'
      cases h'
      exact regEff_next (pre_iteD (fun _ => pre_wX (pre_nzcv r) rfl) (fun hS => pre_wXSP r rfl (lt31_of hc hS)))
    · rw [if_neg hc] at h'
      cases h'
  | LOGICAL_SHIFT sf op S inv d0 n m sh amt =>
    cases h
    exact regEff_next (pre_ite (pre_wX (pre_nzcv r) rfl) (pre_wX r rfl))
  | MOVE_WIDE sf op d0 imm pos => cases h; exact regEff_next (pre_wX r rfl)
  | BITFIELD sf inz ext d0 n R S wm tm => cases h; exact regEff_next (pre_wX r rfl)
  | EXTR sf d0 n m lsb => cases h; exact regEff_next (pre_wX r rfl)
  | SHIFTV sf sh d0 n m => cases h; exact regEff_next (pre_wX r rfl)
  | RBIT sf d0 n => cases h; exact regEff_next (pre_wX r rfl)
  | REV sf c d0 n => cases h; exact regEff_next (pre_wX r rfl)
  | CLZ sf d0 n => cases h; exact regEff_next (pre_wX r rfl)
  | CLS sf d0 n => cases h; exact regEff_next (pre_wX r rfl)
  | DIV sf u d0 n m => cases h; exact regEff_next (pre_wX r rfl)
  | MADD_MSUB sf sub d0 n m a => cases h; exact regEff_next (pre_wX r rfl)
  | MADDL u sub d0 n m a => cases h; exact regEff_next (pre_wX r rfl)
  | MULH u d0 n m => cases h; exact regEff_next (pre_wX r rfl)
  | CSEL sf inv inc d0 n m c => cases h; exact regEff_next (pre_wX r rfl)
  | CCMP sf sub n ui m c nz =>
    cases h
    exact resOk_ite (regEff_next (pre_nzcv r)) (regEff_next (pre_nzcvBits r))
  | ADR pg d0 imm => cases h; exact regEff_next (pre_wX r rfl)
  | LDR_LIT sz sg t off =>
    cases h
    exact resOk_bind (fun _ => regEff_next (pre_wX r rfl))
  | NOP => cases h; exact regEff_next r
  | WFX wfe => cases h; exact resOk_ite (resOk_exc _) (regEff_next r)
  | CLREX => cases h; exact regEff_next (pre_excl r)
  | MRS t key =>
    cases h
    show ResOk _ (sysGate s key t false _)
    unfold sysGate
    rw [hel]
    exact resOk_opt (fun _ => True.intro) (fun _ _ => regEff_next (pre_wX r rfl))
  | MSR_REG key t =>
    have h' : (if plainKey key = true then Option.some 31 else Option.none) = Option.some d := h
    by_cases hk : plainKey key = true
    · rw [if_pos hk] at h'
      cases h'
      show ResOk _ (sysGate s key t true _)
      unfold sysGate
      rw [hel]
      exact resOk_opt (fun _ => True.intro) (fun s' hs => regEff_next (sysWrite_plain hk hs))
    · rw [if_neg hk] at h'
      cases h'
  | MSR_IMM field imm =>
    cases field with
    | DAIFSet =>
      cases h
      show ResOk _ (sysGate s (sreg 3 3 4 2 1) 31 true _)
      unfold sysGate
      rw [hel]
      exact regEff_next (pre_daif r)
    | DAIFClr =>
      cases h
      show ResOk _ (sysGate s (sreg 3 3 4 2 1) 31 true _)
      unfold sysGate
      rw [hel]
      exact regEff_next (pre_daif r)
    | SPSel => cases h
  | LDST op sz sg rs t n am o => cases h
  | LDST_PAIR op sz sg t t2 n off wb po => cases h
  | LDXR sz t n => cases h
  | STXR sz st t n => cases h
  | B l off => cases h
  | B_COND c off => cases h
  | BRANCH_REG k n => cases h
  | CBZ sf nz t off => cases h
  | TBZ b nz t off => cases h
  | SVC imm => cases h
  | BRK imm => cases h
  | ERET => cases h
  | TLBI op t => cases h
  | UNDEFINED => cases h

/-! ## Loads and stores through a register other than `SP` -/

/-- `j` is in the list. -/
def inl : List Nat → Nat → Bool
  | [], _ => false
  | k :: l, j => k == j || inl l j

theorem nat_beq_refl : ∀ (k : Nat), (k == k) = true
  | 0 => rfl
  | k + 1 => nat_beq_refl k

theorem inl_head (k : Nat) (l : List Nat) : inl (k :: l) k = true := by
  show (k == k || inl l k) = true
  rw [nat_beq_refl k]
  rfl

theorem inl_tail {k j : Nat} {l : List Nat} (h : inl l j = true) : inl (k :: l) j = true := by
  show (k == j || inl l j) = true
  rw [h]
  cases (k == j) <;> rfl

theorem inl_app_l {l l' : List Nat} {j : Nat} (h : inl l j = true) : inl (l ++ l') j = true := by
  induction l with
  | nil => cases h
  | cons k l ih =>
    show (k == j || inl (l ++ l') j) = true
    rcases bor_true h with h1 | h1
    · rw [h1]; rfl
    · rw [ih h1]; cases (k == j) <;> rfl

theorem inl_app_r (l : List Nat) {l' : List Nat} {j : Nat} (h : inl l' j = true) : inl (l ++ l') j = true := by
  induction l with
  | nil => exact h
  | cons k l ih => exact inl_tail ih

/-- The base register written back by an addressing mode. -/
def wbReg (n : Nat) : AddrMode → List Nat
  | .imm _ wb _ => if wb then [n] else []
  | .reg _ _ _ => []

/-- The registers a load or store through `Xn` (`n < 31`) writes: the
target of a load (both of a pair), the base on write-back, the status of
a store-exclusive. -/
def memDst : Instr → Option (List Nat)
  | .LDST .LOAD _ _ _ t n am _ => if n < 31 then .some (t :: wbReg n am) else .none
  | .LDST .STORE _ _ _ _ n am _ => if n < 31 then .some (wbReg n am) else .none
  | .LDST_PAIR .LOAD _ _ t t2 n _ wb _ => if n < 31 then .some (t :: t2 :: (if wb then [n] else [])) else .none
  | .LDST_PAIR .STORE _ _ _ _ n _ wb _ => if n < 31 then .some (if wb then [n] else []) else .none
  | .LDXR _ t n => if n < 31 then .some [t] else .none
  | .STXR _ st _ n => if n < 31 then .some [st] else .none
  | _ => .none

/-- The instruction may write memory. -/
def isStore : Instr → Bool
  | .LDST .STORE _ _ _ _ _ _ _ => true
  | .LDST_PAIR .STORE _ _ _ _ _ _ _ _ => true
  | .STXR _ _ _ _ => true
  | _ => false

/-- What memory may be after the instruction: anything for a store, as
before otherwise. -/
def MemOf (i : Instr) (s : State) : (BitVec 64 → BitVec 8) → Prop := if isStore i then fun _ => True else Same s

theorem pre_weak {wr : Nat → Prop} {s a : State} (h : Pre wr (Same s) s a) : Pre wr (fun _ => True) s a :=
  ⟨h.pc, h.x, h.sp, True.intro, h.el, h.spsel, h.il, h.sctlr, h.tcr, h.ttbr0, h.mair, h.tpidr⟩

theorem pre_wb {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {n : Nat} (hn : n < 31)
    (o : Option (BitVec 64)) (h : Pre wr M s a) (hw : ∀ v, o = .some v → wr n) :
    Pre wr M s (@Option.rec (BitVec 64) (fun _ => State) a (fun nb => a.wXSP n nb) o) := by
  cases o with
  | none => exact h
  | some v => exact pre_wXSP h (hw v rfl) hn

theorem pre_wbIf {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} {s a : State} {n : Nat} (hn : n < 31)
    (wb : Bool) (v : BitVec 64) (h : Pre wr M s a) (hw : wb = true → wr n) :
    Pre wr M s (if wb = true then a.wXSP n v else a) := by
  by_cases hb : wb = true
  · rw [if_pos hb]; exact pre_wXSP h (hw hb) hn
  · rw [if_neg hb]; exact h

/-- **A load or store through `Xn` (`n < 31`)** writes at most the
registers `memDst` lists, and memory only if it is a store. -/
theorem exec_mem {tr : Translator} {s : State} (i : Instr) (ws : List Nat) (h : memDst i = .some ws) :
    ResOk (RegEff (fun j => inl ws j = true) (MemOf i s) s) (exec false tr i s) := by
  cases i with
  | LDST op size sg rs t n am ord =>
    cases op with
    | LOAD =>
      have h' : (if n < 31 then Option.some (t :: wbReg n am) else Option.none) = Option.some ws := h
      by_cases hn : n < 31
      · rw [if_pos hn] at h'
        cases h'
        have r := pre_refl (wr := fun j => inl (t :: wbReg n am) j = true) s
        apply resOk_bind
        intro v
        refine regEff_next (pre_ite (pre_wX r (inl_head t _)) ?_)
        cases am with
        | imm off wb post =>
          exact pre_wb hn _ (pre_wX r (inl_head t _)) (fun _ e => by
            cases wb
            · cases e
            · exact inl_tail (inl_head n []))
        | reg m ext sh => exact pre_wX r (inl_head t _)
      · rw [if_neg hn] at h'
        cases h'
    | STORE =>
      have h' : (if n < 31 then Option.some (wbReg n am) else Option.none) = Option.some ws := h
      by_cases hn : n < 31
      · rw [if_pos hn] at h'
        cases h'
        apply resOk_bind' (memWrite_shape tr s _ (2 ^ size) _ ord)
        intro s1 hs1
        have r : Pre (fun j => inl (wbReg n am) j = true) (fun _ => True) s s1 := by
          rw [hs1]
          exact pre_mem (pre_any s) True.intro
        refine regEff_next ?_
        cases am with
        | imm off wb post =>
          exact pre_wb hn _ r (fun _ e => by
            cases wb
            · cases e
            · exact inl_head n [])
        | reg m ext sh => exact r
      · rw [if_neg hn] at h'
        cases h'
  | LDST_PAIR op size sg t t2 n off wb post =>
    cases op with
    | LOAD =>
      have h' : (if n < 31 then Option.some (t :: t2 :: (if wb then [n] else [])) else Option.none) = Option.some ws := h
      by_cases hn : n < 31
      · rw [if_pos hn] at h'
        cases h'
        have r := pre_refl (wr := fun j => inl (t :: t2 :: (if wb then [n] else [])) j = true) s
        apply resOk_bind
        intro v1
        apply resOk_bind
        intro v2
        refine regEff_next (pre_ite (pre_wX (pre_wX r (inl_head t _)) (inl_tail (inl_head t2 _)))
          (pre_wbIf hn wb (s.rXSP n + off) (pre_wX (pre_wX r (inl_head t _)) (inl_tail (inl_head t2 _))) (fun hb => ?_)))
        rw [hb]
        exact inl_tail (inl_tail (inl_head n []))
      · rw [if_neg hn] at h'
        cases h'
    | STORE =>
      have h' : (if n < 31 then Option.some (if wb then [n] else []) else Option.none) = Option.some ws := h
      by_cases hn : n < 31
      · rw [if_pos hn] at h'
        cases h'
        apply resOk_bind' (memWrite_shape tr s _ (2 ^ size) _ false)
        intro s1 hs1
        apply resOk_bind' (memWrite_shape tr s1 _ (2 ^ size) _ false)
        intro s2 hs2
        have r : Pre (fun j => inl (if wb then [n] else []) j = true) (fun _ => True) s s2 := by
          rw [hs2, hs1]
          exact pre_mem (pre_mem (pre_any s) True.intro) True.intro
        refine regEff_next (pre_wbIf hn wb (s.rXSP n + off) r (fun hb => ?_))
        rw [hb]
        exact inl_head n []
      · rw [if_neg hn] at h'
        cases h'
  | LDXR size t n =>
    have h' : (if n < 31 then Option.some [t] else Option.none) = Option.some ws := h
    by_cases hn : n < 31
    · rw [if_pos hn] at h'
      cases h'
      have r := pre_refl (wr := fun j => inl [t] j = true) s
      exact resOk_opt (fun _ => resOk_tr (fun _ _ _ => regEff_next (pre_excl (pre_wX r (inl_head t []))))
        (fun _ _ => True.intro)) (fun _ _ => True.intro)
    · rw [if_neg hn] at h'
      cases h'
  | STXR size st t n =>
    have h' : (if n < 31 then Option.some [st] else Option.none) = Option.some ws := h
    by_cases hn : n < 31
    · rw [if_pos hn] at h'
      cases h'
      have r := pre_any (wr := fun j => inl [st] j = true) s
      apply resOk_opt
      · intro _
        apply resOk_opt
        · intro _
          exact regEff_next (pre_excl (pre_wX r (inl_head st [])))
        · intro p _
          cases p with
          | mk mpa sz =>
            apply resOk_tr
            · intro pa dev _
              exact resOk_ite (regEff_next (pre_excl (pre_wX (pre_mem r True.intro) (inl_head st []))))
                (regEff_next (pre_excl (pre_wX r (inl_head st []))))
            · intro _ _
              exact True.intro
      · intro _ _
        exact True.intro
    · rw [if_neg hn] at h'
      cases h'
  | ADD_SUB_IMM => cases h
  | ADD_SUB_SHIFT => cases h
  | ADD_SUB_EXT => cases h
  | ADC_SBC => cases h
  | LOGICAL_IMM => cases h
  | LOGICAL_SHIFT => cases h
  | MOVE_WIDE => cases h
  | BITFIELD => cases h
  | EXTR => cases h
  | SHIFTV => cases h
  | RBIT => cases h
  | REV => cases h
  | CLZ => cases h
  | CLS => cases h
  | DIV => cases h
  | MADD_MSUB => cases h
  | MADDL => cases h
  | MULH => cases h
  | CSEL => cases h
  | CCMP => cases h
  | LDR_LIT => cases h
  | B => cases h
  | B_COND => cases h
  | BRANCH_REG => cases h
  | CBZ => cases h
  | TBZ => cases h
  | ADR => cases h
  | NOP => cases h
  | WFX => cases h
  | CLREX => cases h
  | MRS => cases h
  | MSR_REG => cases h
  | MSR_IMM => cases h
  | SVC => cases h
  | BRK => cases h
  | ERET => cases h
  | TLBI => cases h
  | UNDEFINED => cases h

/-! ## Abstract states -/

/-- The value of key `j` in an association list. -/
def look : List (Nat × Nat) → Nat → Option Nat
  | [], _ => .none
  | p :: l, j => if p.1 == j then .some p.2 else look l j

/-- The list without key `j`. -/
def del : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: l, j => if p.1 == j then del l j else p :: del l j

/-- The list without the keys in `js`. -/
def delAll : List (Nat × Nat) → List Nat → List (Nat × Nat)
  | m, [] => m
  | m, j :: js => delAll (del m j) js

/-- The facts about the callee-saved registers `x19`–`x29` (what a call
keeps). -/
def keepCS : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: l => if 19 ≤ p.1 && p.1 ≤ 29 then p :: keepCS l else keepCS l

/-- The slots (8 bytes at offset `o` below `SP₀`) a store of `n` bytes at
offset `q` does not touch. -/
def killSlots : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | p :: l, q, n => if q < p.1 + n && p.1 < q + 8 then killSlots l q n else p :: killSlots l q n

/-- The slots still above `SP = SP₀ - d`. -/
def slotsAbove : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: l, d => if Nat.ble p.1 d then p :: slotsAbove l d else slotsAbove l d

/-- The abstract state at an instruction: `SP = SP₀ - d`; register `j`
holds the entry value of `x_k` for `(j, k) ∈ regs` (`k = kCur`: the entry
value of `PerCpu::current`; `k = kTp`: `TPIDR_EL1`); the 8 bytes at
`SP₀ - o` hold the entry value of `x_k` for `(o, k) ∈ slots`; `cur`:
`PerCpu::current` (8 bytes at `TPIDR_EL1 + 8`) holds its entry value;
`sp`: the registers that may hold a value derived from `SP` (checked by
`taintOk`, not used by the soundness proof). -/
structure AS where
  d : Nat
  regs : List (Nat × Nat)
  slots : List (Nat × Nat)
  cur : Bool
  sp : List Nat

theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

theorem look_cons (p : Nat × Nat) (l : List (Nat × Nat)) (j : Nat) :
    look (p :: l) j = if p.1 == j then .some p.2 else look l j := rfl

theorem beq_ne {a b : Nat} (h : (a == b) = false) : a ≠ b := Nat.ne_of_beq_eq_false a b h

theorem look_del {m : List (Nat × Nat)} {d j k : Nat} (h : look (del m d) j = .some k) : j ≠ d ∧ look m j = .some k := by
  induction m with
  | nil => cases h
  | cons p l ih =>
    by_cases hp : (p.1 == d) = true
    · have e : del (p :: l) d = del l d := by show (if p.1 == d then del l d else p :: del l d) = _; rw [if_pos hp]
      rw [e] at h
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨h1, ?_⟩
      have hpd : p.1 = d := Nat.eq_of_beq_eq_true _ _ hp
      have hpj : (p.1 == j) = false := by
        cases e2 : (p.1 == j)
        · rfl
        · exact absurd ((Nat.eq_of_beq_eq_true _ _ e2).symm.trans hpd) h1
      rw [look_cons, if_neg (by rw [hpj]; exact Bool.false_ne_true)]
      exact h2
    · have e : del (p :: l) d = p :: del l d := by
        show (if p.1 == d then del l d else p :: del l d) = _; rw [if_neg hp]
      rw [e, look_cons] at h
      by_cases hj : (p.1 == j) = true
      · rw [if_pos hj] at h
        have hpj : p.1 = j := Nat.eq_of_beq_eq_true _ _ hj
        refine ⟨fun e2 => hp ?_, ?_⟩
        · rw [hpj, e2]; exact nat_beq_refl d
        · rw [look_cons, if_pos hj]; exact h
      · rw [if_neg hj] at h
        obtain ⟨h1, h2⟩ := ih h
        refine ⟨h1, ?_⟩
        rw [look_cons, if_neg hj]
        exact h2

theorem look_delAll {js : List Nat} {m : List (Nat × Nat)} {j k : Nat} (h : look (delAll m js) j = .some k) :
    inl js j = false ∧ look m j = .some k := by
  induction js generalizing m with
  | nil => exact ⟨rfl, h⟩
  | cons i js ih =>
    obtain ⟨h1, h2⟩ := ih h
    obtain ⟨h3, h4⟩ := look_del h2
    refine ⟨?_, h4⟩
    show (i == j || inl js j) = false
    rw [h1]
    have : (i == j) = false := by
      cases e : (i == j)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true _ _ e).symm h3
    rw [this]
    rfl

theorem look_keepCS {m : List (Nat × Nat)} {j k : Nat} (h : look (keepCS m) j = .some k) :
    19 ≤ j ∧ j ≤ 29 ∧ look m j = .some k := by
  induction m with
  | nil => cases h
  | cons p l ih =>
    by_cases hp : (19 ≤ p.1 && p.1 ≤ 29) = true
    · have e : keepCS (p :: l) = p :: keepCS l := by
        show (if 19 ≤ p.1 && p.1 ≤ 29 then p :: keepCS l else keepCS l) = _; rw [if_pos hp]
      rw [e, look_cons] at h
      by_cases hj : (p.1 == j) = true
      · rw [if_pos hj] at h
        have hpj : p.1 = j := Nat.eq_of_beq_eq_true _ _ hj
        obtain ⟨h1, h2⟩ := band_true hp
        refine ⟨hpj ▸ of_decide_eq_true h1, hpj ▸ of_decide_eq_true h2, ?_⟩
        rw [look_cons, if_pos hj]
        exact h
      · rw [if_neg hj] at h
        obtain ⟨h1, h2, h3⟩ := ih h
        exact ⟨h1, h2, by rw [look_cons, if_neg hj]; exact h3⟩
    · have e : keepCS (p :: l) = keepCS l := by
        show (if 19 ≤ p.1 && p.1 ≤ 29 then p :: keepCS l else keepCS l) = _; rw [if_neg hp]
      rw [e] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨h1, h2, ?_⟩
      have hpj : (p.1 == j) = false := by
        cases e2 : (p.1 == j)
        · rfl
        · have hpj := Nat.eq_of_beq_eq_true _ _ e2
          rw [hpj] at hp
          exact absurd (by rw [decide_eq_true h1, decide_eq_true h2]; rfl) hp
      rw [look_cons, if_neg (by rw [hpj]; exact Bool.false_ne_true)]
      exact h3

/-- A filter keeps what it finds. -/
theorem look_filter {m : List (Nat × Nat)} {P : Nat → Bool} {f : List (Nat × Nat) → List (Nat × Nat)}
    (hf : ∀ p l, f (p :: l) = if P p.1 then p :: f l else f l) (hn : f [] = []) {j k : Nat}
    (h : look (f m) j = .some k) : P j = true ∧ look m j = .some k := by
  induction m with
  | nil => rw [hn] at h; cases h
  | cons p l ih =>
    rw [hf] at h
    by_cases hp : P p.1 = true
    · rw [if_pos hp, look_cons] at h
      by_cases hj : (p.1 == j) = true
      · rw [if_pos hj] at h
        have hpj : p.1 = j := Nat.eq_of_beq_eq_true _ _ hj
        refine ⟨hpj ▸ hp, ?_⟩
        rw [look_cons, if_pos hj]
        exact h
      · rw [if_neg hj] at h
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1, by rw [look_cons, if_neg hj]; exact h2⟩
    · rw [if_neg hp] at h
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨h1, ?_⟩
      have hpj : (p.1 == j) = false := by
        cases e2 : (p.1 == j)
        · rfl
        · have hpj := Nat.eq_of_beq_eq_true _ _ e2
          rw [hpj] at hp
          exact absurd h1 hp
      rw [look_cons, if_neg (by rw [hpj]; exact Bool.false_ne_true)]
      exact h2

theorem look_kill {sl : List (Nat × Nat)} {q n o k : Nat} (h : look (killSlots sl q n) o = .some k) :
    ¬ (q < o + n ∧ o < q + 8) ∧ look sl o = .some k := by
  have e := look_filter (m := sl) (P := fun o => !(q < o + n && o < q + 8)) (f := fun l => killSlots l q n)
    (fun p l => by
      show (if (q < p.1 + n && p.1 < q + 8) = true then killSlots l q n else p :: killSlots l q n) =
        (if (!(q < p.1 + n && p.1 < q + 8)) = true then p :: killSlots l q n else killSlots l q n)
      cases (q < p.1 + n && p.1 < q + 8) <;> rfl) rfl h
  refine ⟨fun ⟨h1, h2⟩ => ?_, e.2⟩
  have e1 : (!(decide (q < o + n) && decide (o < q + 8))) = true := e.1
  rw [decide_eq_true h1, decide_eq_true h2] at e1
  cases e1

theorem look_above {sl : List (Nat × Nat)} {d o k : Nat} (h : look (slotsAbove sl d) o = .some k) :
    o ≤ d ∧ look sl o = .some k := by
  have e := look_filter (m := sl) (P := fun o => Nat.ble o d) (f := fun l => slotsAbove l d)
    (fun p l => rfl) rfl h
  exact ⟨Nat.le_of_ble_eq_true _ _ e.1, e.2⟩

/-! ## What an abstract state says of a machine state -/

/-- The pseudo-register of `Env.x` holding the entry value of
`PerCpu::current`. -/
def kCur : Nat := 32

/-- The pseudo-register of `Env.x` holding `TPIDR_EL1` (this core's
`PerCpu`). -/
def kTp : Nat := 33

/-- The `MRS`/`MSR` key of `TPIDR_EL1`. -/
def tpKey : Nat := sreg 3 0 13 0 4

/-- The size of `PerCpu` (rustc's layout: `PERCPU`, 4 of them, is `0x3e0`
bytes). -/
def pcpuSize : Nat := 0xf8

/-- The pseudo-register of `Env.x` holding `SP₀ - q`: a pointer into the
function's own frame (`q` bytes below its entry `SP`). -/
def kFp (q : Nat) : Nat := 64 + q

/-- The offset below `SP₀` of the pointer `x_n` holds, if the abstract
state says it holds one. -/
def fpOf (a : AS) (n : Nat) : Option Nat :=
  if n < 31 then
    (match look a.regs n with
    | .some k => if 64 ≤ k then .some (k - 64) else .none
    | .none => .none)
  else .none

theorem fpOf_some {a : AS} {n q : Nat} (h : fpOf a n = .some q) : n < 31 ∧ look a.regs n = .some (kFp q) := by
  unfold fpOf at h
  by_cases hn : n < 31
  · rw [if_pos hn] at h
    refine ⟨hn, ?_⟩
    cases hl : look a.regs n with
    | none => rw [hl] at h; cases h
    | some k =>
      rw [hl] at h
      have h' : (if 64 ≤ k then Option.some (k - 64) else Option.none) = Option.some q := h
      by_cases hk : 64 ≤ k
      · rw [if_pos hk] at h'
        cases h'
        show Option.some k = Option.some (64 + (k - 64))
        exact congrArg Option.some (by omega)
      · rw [if_neg hk] at h'
        cases h'
  · rw [if_neg hn] at h
    cases h

/-- The parameters of a run: the entry `SP` (`S0`), the stack bound (`SP`
stays above `S0 - D`), the entry registers (and, at `kCur` and `kTp`, the
entry value of `PerCpu::current` and `TPIDR_EL1`). -/
structure Env where
  S0 : Nat
  D : Nat
  x : Nat → BitVec 64

/-- This core's `PerCpu` (`TPIDR_EL1` at the entry). -/
def Env.P (e : Env) : Nat := (e.x kTp).toNat

/-- `PerCpu::current`: 8 bytes at offset 8 of the `PerCpu`. -/
def InCell (e : Env) (a : Nat) : Prop := e.P + 8 ≤ a ∧ a < e.P + 16

/-- `acc` at `va` translates to itself in every context `G` allows. -/
def IdAtAll (G : State → (Nat → Prop) → Prop) (acc : AccType) (va : Nat) : Prop :=
  ∀ r W, G r W → IdAt r W acc (BitVec.ofNat 64 va)

/-- The translation context the code needs (`G r W`, as `Ctx r W s`
says of the current state): its code fetched through the identity map,
the stack `[S0 - D, S0)` read and written through it and in the written
set `W`, every byte outside the protected set in `W`. -/
structure GOk (e : Env) (prot : Nat → Prop) (G : State → (Nat → Prop) → Prop) (B : Nat) (ws : List (BitVec 32)) :
    Prop where
  code : ∀ r W, G r W → CodeOk r W B ws
  rd : ∀ r W, G r W → ∀ a, e.S0 - e.D ≤ a → a < e.S0 → IdAt r W .READ (BitVec.ofNat 64 a)
  wr : ∀ r W, G r W → ∀ a, e.S0 - e.D ≤ a → a < e.S0 → IdAt r W .WRITE (BitVec.ofNat 64 a)
  wst : ∀ r W, G r W → ∀ a, e.S0 - e.D ≤ a → a < e.S0 → W a
  wnp : ∀ r W, G r W → ∀ a, ¬ prot a → W a
  cw : ∀ r W, G r W → ∀ a, InCell e a → W a
  crd : IdAtAll G .READ (e.P + 8)
  pwr : ∀ r W, G r W → ∀ a, e.P ≤ a → a < e.P + pcpuSize → IdAt r W .WRITE (BitVec.ofNat 64 a)

/-- **The abstract state `a` describes `s`**, relative to the entry: `SP`,
the registers and slots `a` records, EL1h and no illegal state, the
translation context (`G`), and the bytes `keep` as in `m0`. -/
structure Gam (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8) (a : AS)
    (s : State) : Prop where
  sp : s.SP_EL1 = BitVec.ofNat 64 (e.S0 - a.d)
  dle : a.d ≤ e.D
  regs : ∀ j k, look a.regs j = .some k → s.rX j = e.x k
  slots : ∀ o k, look a.slots o = .some k → 8 ≤ o ∧ o ≤ a.d ∧ readLE s.mem (BitVec.ofNat 64 (e.S0 - o)) 8 = (e.x k).toNat
  el : s.PSTATE.EL = .EL1
  spsel : s.PSTATE.SPSel = true
  il : s.PSTATE.IL = false
  good : ∃ r W, Ctx r W s ∧ G r W
  keep : ∀ v : BitVec 64, keep v.toNat → s.mem v = m0 v
  tp : s.sys.TPIDR_EL1 = e.x kTp
  cur : a.cur = true → readLE s.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat

/-- The facts about the protected set a run relies on: the stack, the
kept bytes and `PerCpu::current` are protected (the stores A1 is assumed
of avoid them); the rest of the `PerCpu` is not, and `PerCpu::current` is
neither on the stack nor kept. -/
structure Prot (e : Env) (prot keep : Nat → Prop) : Prop where
  stk : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → prot a
  kp : ∀ a, keep a → prot a
  ks : ∀ a, keep a → ¬ (e.S0 - e.D ≤ a ∧ a < e.S0)
  dle : e.D ≤ e.S0
  lt : e.S0 < 2 ^ 64
  al : e.S0 % 8 = 0
  cell : ∀ a, InCell e a → prot a
  pout : ∀ a, e.P ≤ a → a < e.P + pcpuSize → ¬ InCell e a → ¬ prot a
  cstk : ∀ a, InCell e a → ¬ (e.S0 - e.D ≤ a ∧ a < e.S0)
  ckp : ∀ a, InCell e a → ¬ keep a
  pal : e.P % 8 = 0
  plt : e.P + pcpuSize ≤ 2 ^ 64
  fpx : ∀ q, e.x (kFp q) = BitVec.ofNat 64 (e.S0 - q)

theorem readLE_same_on {m m' : BitVec 64 → BitVec 8} (A n : Nat) (hA : A + n ≤ 2 ^ 64)
    (h : ∀ v : BitVec 64, A ≤ v.toNat → v.toNat < A + n → m' v = m v) :
    readLE m' (BitVec.ofNat 64 A) n = readLE m (BitVec.ofNat 64 A) n :=
  readLE_agree m m' A n (fun v h1 h2 => h v h1 h2) hA

/-- **A step that writes only registers (`wr`) and memory outside the
protected set** keeps every fact of the abstract state but those about
`wr`. -/
theorem gam_regEff {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
    {B : Nat} {ws : List (BitVec 32)} (hG : GOk e prot G B ws) (hp : Prot e prot keep) {a a' : AS} {s s' : State}
    {wr : Nat → Prop} {M : (BitVec 64 → BitVec 8) → Prop} (hg : Gam e G keep m0 a s) (h : RegEff wr M s s')
    (hm : ∀ v : BitVec 64, ¬ s'.mem v = s.mem v → ¬ prot v.toNat) (hd : a'.d = a.d)
    (hr : ∀ j k, look a'.regs j = .some k → ¬ wr j ∧ look a.regs j = .some k) (hs : a'.slots = a.slots)
    (hcu : a'.cur = true → a.cur = true) :
    Gam e G keep m0 a' s' := by
  have hsame : ∀ v : BitVec 64, prot v.toNat → s'.mem v = s.mem v := by
    intro v hv
    by_cases hc : s'.mem v = s.mem v
    · exact hc
    · exact absurd hv (hm v hc)
  have hP := h.pre
  have hcur : a'.cur = true → readLE s'.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat := by
    intro hc
    have hpl := hp.plt
    rw [readLE_same_on (e.P + 8) 8 (by unfold pcpuSize at hpl; omega) (fun v hv1 hv2 =>
      hsame v (hp.cell _ ⟨hv1, by omega⟩))]
    exact hg.cur (hcu hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP.tpidr.trans hg.tp, hcur⟩
  · show s'.SP_EL1 = _
    rw [hd]
    exact hP.sp.trans hg.sp
  · rw [hd]; exact hg.dle
  · intro j k hk
    obtain ⟨h1, h2⟩ := hr j k hk
    exact (hP.x j h1).trans (hg.regs j k h2)
  · intro o k hk
    rw [hs] at hk
    obtain ⟨h1, h2, h3⟩ := hg.slots o k hk
    refine ⟨h1, by rw [hd]; exact h2, ?_⟩
    have hdD := hg.dle
    have hDS := hp.dle
    rw [readLE_same_on (e.S0 - o) 8 (by have := hp.lt; omega) (fun v hv1 hv2 =>
      hsame v (hp.stk _ (by omega) (by omega)))]
    exact h3
  · exact hP.el.trans hg.el
  · exact hP.spsel.trans hg.spsel
  · exact hP.il.trans hg.il
  · obtain ⟨r, W, hc, hgw⟩ := hg.good
    refine ⟨r, W, ctx_step hc hP.sctlr hP.tcr hP.ttbr0 hP.mair hP.el (fun v hv => ?_) (fun _ hv => hv), hgw⟩
    by_cases hc2 : s'.mem v = s.mem v
    · exact hc2
    · exact absurd (hG.wnp r W hgw _ (hm v hc2)) hv
  · intro v hv
    exact (hsame v (hp.kp _ hv)).trans (hg.keep v hv)

/-! ## The transfer -/

/-- The outcome of the transfer of one instruction. -/
inductive TF where
  /-- To the next word, with this abstract state. -/
  | next (a : AS)
  /-- To `t`, state unchanged. -/
  | br (t : Nat)
  /-- To `t` or the next word, state unchanged. -/
  | cbr (t : Nat)
  /-- A call of `t` (`BL`; `none`: `BLR`, an indirect call), returning to
  the next word. -/
  | call (t : Option Nat)
  /-- `RET` (to `x30`), state unchanged. -/
  | ret
  /-- No normal step (the instruction always takes an exception). -/
  | stop
  /-- Not handled: the checker rejects it. -/
  | bad

/-- The slot a register's value goes to, if the register holds a known
entry value. -/
def newSlot (a : AS) (q t : Nat) : List (Nat × Nat) :=
  match look a.regs t with
  | .some k => if t < 31 then [(q, k)] else []
  | .none => []

/-- `STR Xt, [SP, #off]`: the 8 bytes at `SP₀ - q`. -/
def spStore (a : AS) (q t : Nat) : AS := { a with slots := newSlot a q t ++ killSlots a.slots q 8 }

/-- `LDR Xt, [SP, #off]` from `SP₀ - q`. -/
def spLoad (a : AS) (q t : Nat) : AS :=
  { a with regs := (match look a.slots q with
      | .some k => if t < 31 then [(t, k)] else []
      | .none => []) ++ del a.regs t }

/-- The offset `q` below `SP₀` of `SP + off`, if it is an 8-aligned slot of
`n` bytes within the frame. -/
def spOff (a : AS) (off : BitVec 64) (n : Nat) : Option Nat :=
  if a.d % 8 == 0 && off.toNat % 8 == 0 && off.toNat + n ≤ a.d then .some (a.d - off.toNat) else .none

/-- The transfer of the instructions that are neither simple nor loads
and stores (those in the frame are `frameTF`'s): `SP` adjustments,
branches, calls and `RET`. -/
def tfO (D pc : Nat) (i : Instr) (a : AS) : TF :=
  match i with
  | .ADD_SUB_IMM sf sub S d n imm =>
    if sf = true ∧ S = false ∧ d = 31 ∧ n = 31 then
      if sub = true then
        (if a.d + imm.toNat ≤ D then .next { a with d := a.d + imm.toNat } else .bad)
      else
        (if imm.toNat ≤ a.d then
          .next { a with d := a.d - imm.toNat, slots := slotsAbove a.slots (a.d - imm.toNat) }
         else .bad)
    else .bad
  | .B link off => if link = true then .call (.some ((pc + off.toNat) % 2 ^ 64)) else .br ((pc + off.toNat) % 2 ^ 64)
  | .B_COND _ off => .cbr ((pc + off.toNat) % 2 ^ 64)
  | .CBZ _ _ _ off => .cbr ((pc + off.toNat) % 2 ^ 64)
  | .TBZ _ _ _ off => .cbr ((pc + off.toNat) % 2 ^ 64)
  | .BRANCH_REG k n => (match k with
    | .RET => if n = 30 then .ret else .bad
    | .BLR => .call .none
    | .BR => .bad)
  | .MSR_REG key _ => if key = sreg 3 0 2 0 0 then .next a else .bad
  | .SVC _ => .stop
  | .BRK _ => .stop
  | .UNDEFINED => .stop
  | _ => .bad

def isOrr : LogicalOp → Bool
  | .ORR => true
  | _ => false

def isLsl : ShiftType → Bool
  | .LSL => true
  | _ => false

/-- The fact an instruction of the simple class establishes about the
register it writes: `MRS Xt, TPIDR_EL1` (`x_t` holds `TPIDR_EL1`), `MOV Xd,
Xm` (`x_d` holds what `x_m` holds), and `ADD`/`SUB Xd, SP|Xn, #imm` of a
pointer into the frame (`x_d` holds `SP₀ - q`). -/
def fact (D : Nat) (i : Instr) (a : AS) : Option (Nat × Nat) :=
  match i with
  | .MRS t key => if key = tpKey ∧ t < 31 then .some (t, kTp) else .none
  | .LOGICAL_SHIFT sf op S inv d n m sh amt =>
    if sf = true ∧ isOrr op = true ∧ S = false ∧ inv = false ∧ n = 31 ∧ isLsl sh = true ∧ amt = 0 ∧ d < 31 ∧ m < 31 then
      (match look a.regs m with
      | .some k => .some (d, k)
      | .none => .none)
    else .none
  | .ADD_SUB_IMM sf sub S d n imm =>
    if sf = true ∧ S = false ∧ d < 31 then
      (match (if n = 31 then Option.some a.d else fpOf a n) with
      | .some q =>
        if q ≤ D then
          (if sub = true then (if q + imm.toNat ≤ D then .some (d, kFp (q + imm.toNat)) else .none)
           else (if imm.toNat ≤ q then .some (d, kFp (q - imm.toNat)) else .none))
        else .none
      | .none => .none)
    else .none
  | _ => .none

/-- One more fact. -/
def addFact : Option (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | .some p, r => p :: r
  | .none, r => r

/-- `LDR Xt, [Xn, #8]` with `x_n` holding `TPIDR_EL1` and
`PerCpu::current` its entry value: `x_t` holds that value. -/
def cellLoad (a : AS) (i : Instr) (r : List (Nat × Nat)) : List (Nat × Nat) :=
  match i with
  | .LDST op size sg rs t n am ord =>
    (match op, am with
    | .LOAD, .imm off wb post =>
      if size = 3 ∧ sg = false ∧ rs = 64 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ t < 31 ∧ n ≠ t ∧
          look a.regs n = .some kTp ∧ off.toNat = 8 ∧ a.cur = true then (t, kCur) :: r
      else r
    | _, _ => r)
  | _ => r

/-- `cur` after a store of `len` bytes at offset `o` of the `PerCpu`:
unchanged if the store misses `PerCpu::current` (offsets 8 to 15), its
entry value again if `exact` (8 bytes at offset 8 of a register holding
that value), unknown otherwise. -/
def curAfter (a : AS) (o len : Nat) (exact : Bool) : Bool :=
  if o + len ≤ 8 ∨ 16 ≤ o then a.cur else exact

/-- The abstract state after a store of `x_t` (`2 ^ size` bytes) at
`TPIDR_EL1 + o`. -/
def tpNext (a : AS) (size o t : Nat) : AS :=
  { a with cur := curAfter a o (2 ^ size) (decide (size = 3 ∧ o = 8 ∧ t < 31 ∧ look a.regs t = .some kCur)) }

/-- **A store at `TPIDR_EL1 + off`** (`STR`/`STRH`/`STRB Rt, [Xn, #off]`,
`x_n` holding `TPIDR_EL1`), aligned and inside the `PerCpu`: handled
exactly, without A1. -/
def tpStore (i : Instr) (a : AS) : TF :=
  match i with
  | .LDST op size _ _ t n am ord =>
    (match op, am with
    | .STORE, .imm off wb post =>
      if size < 4 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ look a.regs n = .some kTp ∧
          off.toNat % 2 ^ size = 0 ∧ off.toNat + 2 ^ size ≤ pcpuSize then
        .next (tpNext a size off.toNat t)
      else .bad
    | _, _ => .bad)
  | _ => .bad

/-! ## Loads and stores in the frame

Through `SP` (with an offset, or pre-indexed for a push, post-indexed for a
pop) or through a register holding a pointer into the frame (`fpOf`):
handled exactly, without A1. -/

/-- The offset below `SP₀` of a base that is `SP` or a pointer into the
frame. -/
def baseQ (a : AS) (n : Nat) : Option Nat := if n = 31 then .some a.d else fpOf a n

/-- The transfer of `STR` (any size) with base offset `qb`. -/
def frameSt (D size t n : Nat) (off : BitVec 64) (wb post ord : Bool) (qb : Nat) (a : AS) : TF :=
  if ord = true ∨ D < qb then .bad
  else if wb = false ∧ post = false then
    (if size < 4 ∧ off.toNat ≤ qb ∧ 2 ^ size ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧
        (qb - off.toNat) % 2 ^ size = 0 then
      (if size = 3 then .next (spStore a (qb - off.toNat) t)
       else .next { a with slots := killSlots a.slots (qb - off.toNat) (2 ^ size) })
    else .bad)
  else if n = 31 ∧ size = 3 ∧ wb = true ∧ post = false ∧ 0 < off.toNat ∧ a.d + (2 ^ 64 - off.toNat) ≤ D ∧
      (a.d + (2 ^ 64 - off.toNat)) % 8 = 0 then
    .next (spStore { a with d := a.d + (2 ^ 64 - off.toNat) } (a.d + (2 ^ 64 - off.toNat)) t)
  else .bad

/-- The abstract state after a pop to `SP₀ - d'`. -/
def popAS (b : AS) (d' : Nat) (sl : List (Nat × Nat)) : AS := { b with d := d', slots := slotsAbove sl d' }

/-- The transfer of `LDR` (any size) with base offset `qb`. -/
def frameLoad (D size : Nat) (sg : Bool) (rs t n : Nat) (off : BitVec 64) (wb post ord : Bool) (qb : Nat) (a : AS) :
    TF :=
  if ord = true ∨ D < qb then .bad
  else if wb = false ∧ post = false then
    (if size = 3 ∧ sg = false ∧ rs = 64 ∧ off.toNat ≤ qb ∧ 8 ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧
        (qb - off.toNat) % 8 = 0 then
      .next (spLoad a (qb - off.toNat) t)
    else .next { a with regs := del a.regs t })
  else if n = 31 ∧ size = 3 ∧ sg = false ∧ rs = 64 ∧ wb = true ∧ post = true ∧ off.toNat ≤ a.d ∧ 8 ≤ a.d ∧
      a.d % 8 = 0 then
    .next (popAS (spLoad a a.d t) (a.d - off.toNat) a.slots)
  else .bad

/-- The transfer of `LDR`/`STR` with base offset `qb`. -/
def frameLd (D : Nat) (op : MemOp) (size : Nat) (sg : Bool) (rs t n : Nat) (am : AddrMode) (ord : Bool) (qb : Nat)
    (a : AS) : TF :=
  match am with
  | .reg _ _ _ => .bad
  | .imm off wb post =>
    (match op with
    | .STORE => frameSt D size t n off wb post ord qb a
    | .LOAD => frameLoad D size sg rs t n off wb post ord qb a)

/-- The transfer of `STP` (64-bit) with base offset `qb`. -/
def framePrSt (D size : Nat) (sg : Bool) (t t2 n : Nat) (off : BitVec 64) (wb post : Bool) (qb : Nat) (a : AS) : TF :=
  if size = 3 ∧ sg = false ∧ qb ≤ D then
    (if wb = false ∧ post = false then
      (if off.toNat ≤ qb ∧ 16 ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧ (qb - off.toNat) % 8 = 0 then
        .next (spStore (spStore a (qb - off.toNat) t) (qb - off.toNat - 8) t2)
      else .bad)
    else if n = 31 ∧ wb = true ∧ post = false ∧ 0 < off.toNat ∧ a.d + (2 ^ 64 - off.toNat) ≤ D ∧
        (a.d + (2 ^ 64 - off.toNat)) % 8 = 0 ∧ 16 ≤ a.d + (2 ^ 64 - off.toNat) then
      .next (spStore (spStore { a with d := a.d + (2 ^ 64 - off.toNat) } (a.d + (2 ^ 64 - off.toNat)) t)
        (a.d + (2 ^ 64 - off.toNat) - 8) t2)
    else .bad)
  else .bad

/-- The transfer of `LDP` (64-bit) with base offset `qb`. -/
def framePrLd (D size : Nat) (sg : Bool) (t t2 n : Nat) (off : BitVec 64) (wb post : Bool) (qb : Nat) (a : AS) : TF :=
  if size = 3 ∧ sg = false ∧ qb ≤ D then
    (if wb = false ∧ post = false then
      (if off.toNat ≤ qb ∧ 16 ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧ (qb - off.toNat) % 8 = 0 then
        .next (spLoad (spLoad a (qb - off.toNat) t) (qb - off.toNat - 8) t2)
      else .bad)
    else if n = 31 ∧ wb = true ∧ post = true ∧ off.toNat ≤ a.d ∧ 16 ≤ a.d ∧ a.d % 8 = 0 then
      .next (popAS (spLoad (spLoad a a.d t) (a.d - 8) t2) (a.d - off.toNat) a.slots)
    else .bad)
  else .bad

/-- The transfer of `LDP`/`STP` with base offset `qb`. -/
def framePr (D : Nat) (op : MemOp) (size : Nat) (sg : Bool) (t t2 n : Nat) (off : BitVec 64) (wb post : Bool) (qb : Nat)
    (a : AS) : TF :=
  match op with
  | .STORE => framePrSt D size sg t t2 n off wb post qb a
  | .LOAD => framePrLd D size sg t t2 n off wb post qb a

/-- **A load or store in the frame** (`none`: not one). -/
def frameTF (D : Nat) (i : Instr) (a : AS) : Option TF :=
  match i with
  | .LDST op size sg rs t n am ord =>
    (match baseQ a n with
    | .some qb => .some (frameLd D op size sg rs t n am ord qb a)
    | .none => .none)
  | .LDST_PAIR op size sg t t2 n off wb post =>
    (match baseQ a n with
    | .some qb => .some (framePr D op size sg t t2 n off wb post qb a)
    | .none => .none)
  | _ => .none

/-- The transfer of one instruction (`a1`: A1 is assumed of the store at
this instruction, if it is one; otherwise a store not through `SP` must
be a `tpStore`). -/
def tfI (D pc : Nat) (a1 : Bool) (i : Instr) (a : AS) : TF :=
  match simpleDst i with
  | .some d => .next { a with regs := addFact (fact D i a) (del a.regs d) }
  | .none =>
    match frameTF D i a with
    | .some r => r
    | .none =>
      match memDst i with
      | .some ws =>
        if isStore i then (if a1 then .next { a with regs := delAll a.regs ws } else tpStore i a)
        else .next { a with regs := cellLoad a i (delAll a.regs ws) }
      | .none => tfO D pc i a

/-- The transfer of an instruction of the second SIMD&FP extension
(`decodeSimd`): a load or `DUP` changes only vector registers (and, for a
pair, the base on write-back); a store is one A1 covers. -/
def tfS (a1 : Bool) (j : SimdOp) (a : AS) : TF :=
  match j with
  | .ldstQ load _ n _ => if load = true then .next a else if a1 = true ∧ n < 31 then .next a else .bad
  | .dupD _ _ _ => .next a
  | .dpairWb load _ _ n _ _ =>
    if n < 31 ∧ (load = true ∨ a1 = true) then .next { a with regs := del a.regs n } else .bad

/-- The transfer of a SIMD&FP pair of the first extension (`decodeFpPair`):
a load changes only vector registers; a store is one A1 covers. -/
def tfP (a1 : Bool) (i : FpPair) (a : AS) : TF :=
  if i.load = true then .next a else if a1 = true ∧ i.n < 31 then .next a else .bad

/-- The transfer of a word. -/
def tfW (D pc : Nat) (a1 : Bool) (w : BitVec 32) (a : AS) : TF :=
  match decodeFpPair w with
  | .some i => tfP a1 i a
  | .none =>
    match decodeSimd w with
    | .some j => tfS a1 j a
    | .none => tfI D pc a1 (decode w) a

/-! ## Soundness of the transfer -/

/-- A normal step of a core word is the model's `exec` of it. -/
theorem xstep_core_ok {x x' : XState} {w : BitVec 32} (hf : fetch (translate x.core) x.core = .ok w)
    (hfp : coreWord w = true) (hil : x.core.PSTATE.IL = false) (h : xstep x = .normal x') :
    exec false (translate x.core) (decode w) x.core = .ok x'.core := by
  rw [xstep_core_word x w hf hfp] at h
  unfold execWord at h
  rw [hil] at h
  cases he : exec false (translate x.core) (decode w) x.core with
  | ok s1 =>
    rw [he] at h
    injection h with h1
    rw [← h1]
  | exc e =>
    rw [he] at h
    cases h

/-- **Assumption A1** on one step (of the stores the certificate lists):
it changes no protected byte. -/
def StoreSafe (prot : Nat → Prop) (s s' : State) : Prop :=
  ∀ v : BitVec 64, ¬ s'.mem v = s.mem v → ¬ prot v.toNat

/-- **Assumption A2** on one step: an `MSR TTBR0_EL1` keeps the
translation context the code needs (the new table maps the kernel as the
old one did). -/
def TtbrSafe (G : State → (Nat → Prop) → Prop) (i : Instr) (s' : State) : Prop :=
  ∀ t, i = .MSR_REG (sreg 3 0 2 0 0) t → ∃ r W, Ctx r W s' ∧ G r W

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)}

/-- A fact about one more register. -/
theorem gam_addReg {a : AS} {s : State} (hg : Gam e G keep m0 a s) {t k : Nat} (h : s.rX t = e.x k) :
    Gam e G keep m0 { a with regs := (t, k) :: a.regs } s := by
  refine ⟨hg.sp, hg.dle, fun j k' hk => ?_, hg.slots, hg.el, hg.spsel, hg.il, hg.good, hg.keep, hg.tp, hg.cur⟩
  have hk' : (if t == j then Option.some k else look a.regs j) = Option.some k' := hk
  by_cases htj : (t == j) = true
  · rw [if_pos htj] at hk'
    cases hk'
    rw [← Nat.eq_of_beq_eq_true _ _ htj]
    exact h
  · rw [if_neg htj] at hk'
    exact hg.regs j k' hk'

/-- `SP₀ - q + x = SP₀ - (q - x)`, without wrap-around. -/
theorem ofNat_add_k {S q k : Nat} (x : BitVec 64) (hx : x.toNat = k) (hk : k ≤ q) (hq : q ≤ S) :
    BitVec.ofNat 64 (S - q) + x = BitVec.ofNat 64 (S - (q - k)) := by
  rw [← BitVec.ofNat_toNat x, hx, ofNat_add_ofNat]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- `SP₀ - q - x = SP₀ - (q + x)`, without wrap-around. -/
theorem ofNat_sub_k {S q k : Nat} (x : BitVec 64) (hx : x.toNat = k) (hk : q + k ≤ S) (hS : S < 2 ^ 64) :
    BitVec.ofNat 64 (S - q) - x = BitVec.ofNat 64 (S - (q + k)) := by
  rw [← BitVec.ofNat_toNat x, hx, sub_ofNat_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- `ADD`/`SUB Xd, Xn|SP, #imm` (64-bit, flags not set, `d < 31`). -/
theorem exec_addImm (tr : Translator) (s : State) (sub : Bool) (d n : Nat) (imm : BitVec 64) (hd : d < 31) :
    exec false tr (.ADD_SUB_IMM true sub false d n imm) s =
      .ok (s.wX d (if sub = true then s.rXSP n - imm else s.rXSP n + imm)).next := by
  cases sub
  · show Res.ok (State.next (s.wXSP d (BitVec.adc (s.rXSP n) imm false).1)) = _
    rw [wXSP_lt s d _ hd, BitVec.adc_false_fst]
    rfl
  · show Res.ok (State.next (s.wXSP d (BitVec.adc (s.rXSP n) (~~~imm) true).1)) = _
    rw [wXSP_lt s d _ hd, BitVec.adc_sub_fst]
    rfl

/-- The value of a base that is `SP` or a pointer into the frame. -/
theorem base_val (hp : Prot e prot keep) {a : AS} {s : State} (hg : Gam e G keep m0 a s) {n q : Nat}
    (h : (if n = 31 then Option.some a.d else fpOf a n) = .some q) : s.rXSP n = BitVec.ofNat 64 (e.S0 - q) := by
  by_cases hn : n = 31
  · rw [if_pos hn] at h
    cases h
    subst hn
    rw [rXSP_31 s hg.el hg.spsel, hg.sp]
  · rw [if_neg hn] at h
    obtain ⟨hn', hl⟩ := fpOf_some h
    rw [rXSP_lt s n hn', hg.regs n _ hl, hp.fpx]

/-- **The fact of a simple instruction holds** after it. -/
theorem fact_sound (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State} {i : Instr} {t k : Nat}
    (hf : fact e.D i a = .some (t, k)) (hx : exec false tr i s = .ok s') (hg : Gam e G keep m0 a s) :
    s'.rX t = e.x k := by
  have hDS := hp.dle
  have hlt := hp.lt
  cases i with
  | MRS t0 key =>
    have hf' : (if key = tpKey ∧ t0 < 31 then Option.some (t0, kTp) else Option.none) = Option.some (t, k) := hf
    by_cases hc : key = tpKey ∧ t0 < 31
    · rw [if_pos hc] at hf'
      cases hf'
      rw [hc.1, Arm64.exec_mrs tr s t0 tpKey s.sys.TPIDR_EL1 hg.el rfl] at hx
      cases hx
      show (s.wX t0 s.sys.TPIDR_EL1).rX t0 = _
      rw [rX_wX_same _ _ _ hc.2]
      exact hg.tp
    · rw [if_neg hc] at hf'
      cases hf'
  | LOGICAL_SHIFT sf op S inv d n m sh amt =>
    have hf' : (if sf = true ∧ isOrr op = true ∧ S = false ∧ inv = false ∧ n = 31 ∧ isLsl sh = true ∧ amt = 0 ∧ d < 31 ∧
        m < 31 then (match look a.regs m with
          | .some k => Option.some (d, k)
          | .none => Option.none) else Option.none) = Option.some (t, k) := hf
    by_cases hc : sf = true ∧ isOrr op = true ∧ S = false ∧ inv = false ∧ n = 31 ∧ isLsl sh = true ∧ amt = 0 ∧ d < 31 ∧
        m < 31
    · rw [if_pos hc] at hf'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hc
      subst h1 h3 h4 h5 h7
      cases hl : look a.regs m with
      | none => rw [hl] at hf'; cases hf'
      | some k0 =>
        rw [hl] at hf'
        cases hf'
        cases op with
        | AND => cases h2
        | EOR => cases h2
        | ORR =>
          cases sh with
          | LSR => cases h6
          | ASR => cases h6
          | ROR => cases h6
          | LSL =>
            rw [exec_movReg tr s d m] at hx
            cases hx
            show (s.wX d (s.rX m)).rX d = _
            rw [rX_wX_same _ _ _ h8]
            exact hg.regs m k0 hl
    · rw [if_neg hc] at hf'
      cases hf'
  | ADD_SUB_IMM sf sub S d n imm =>
    have hf' : (if sf = true ∧ S = false ∧ d < 31 then
      (match (if n = 31 then Option.some a.d else fpOf a n) with
      | .some q =>
        if q ≤ e.D then
          (if sub = true then (if q + imm.toNat ≤ e.D then Option.some (d, kFp (q + imm.toNat)) else Option.none)
           else (if imm.toNat ≤ q then Option.some (d, kFp (q - imm.toNat)) else Option.none))
        else Option.none
      | .none => Option.none)
      else Option.none) = Option.some (t, k) := hf
    by_cases hc : sf = true ∧ S = false ∧ d < 31
    · rw [if_pos hc] at hf'
      obtain ⟨h1, h2, h3⟩ := hc
      subst h1 h2
      rw [exec_addImm tr s sub d n imm h3] at hx
      cases hx
      cases hb : (if n = 31 then Option.some a.d else fpOf a n) with
      | none => rw [hb] at hf'; cases hf'
      | some q =>
        rw [hb] at hf'
        have hf2 : (if q ≤ e.D then
            (if sub = true then (if q + imm.toNat ≤ e.D then Option.some (d, kFp (q + imm.toNat)) else Option.none)
             else (if imm.toNat ≤ q then Option.some (d, kFp (q - imm.toNat)) else Option.none))
          else Option.none) = Option.some (t, k) := hf'
        clear hf'
        have hv := base_val hp hg hb
        by_cases hqD : q ≤ e.D
        · rw [if_pos hqD] at hf2
          cases sub with
          | true =>
            rw [if_pos rfl] at hf2
            by_cases hq2 : q + imm.toNat ≤ e.D
            · rw [if_pos hq2] at hf2
              cases hf2
              show (s.wX d (if true = true then s.rXSP n - imm else s.rXSP n + imm)).rX d = _
              rw [rX_wX_same _ _ _ h3, if_pos rfl, hv, hp.fpx]
              exact ofNat_sub_k imm rfl (by omega) hlt
            · rw [if_neg hq2] at hf2
              cases hf2
          | false =>
            rw [if_neg Bool.false_ne_true] at hf2
            by_cases hq2 : imm.toNat ≤ q
            · rw [if_pos hq2] at hf2
              cases hf2
              show (s.wX d (if false = true then s.rXSP n - imm else s.rXSP n + imm)).rX d = _
              rw [rX_wX_same _ _ _ h3, if_neg Bool.false_ne_true, hv, hp.fpx]
              exact ofNat_add_k imm rfl hq2 (by omega)
            · rw [if_neg hq2] at hf2
              cases hf2
        · rw [if_neg hqD] at hf2
          cases hf2
    · rw [if_neg hc] at hf'
      cases hf'
  | _ => cases hf

theorem sound_simple (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {i : Instr} {d : Nat} (hd : simpleDst i = .some d) (hx : exec false tr i s = .ok s') (hg : Gam e G keep m0 a s) :
    Gam e G keep m0 { a with regs := addFact (fact e.D i a) (del a.regs d) } s' ∧ s'.PC = s.PC + 4 := by
  have h := exec_simple (tr := tr) hg.el i d hd
  rw [hx] at h
  have hP := h.pre
  have g := gam_regEff (a' := { a with regs := del a.regs d }) hG hp hg h (fun v hv => absurd (congrFun hP.mem v) hv)
    rfl (fun j k hk => look_del hk) rfl (fun h => h)
  refine ⟨?_, h.pc⟩
  cases hf : fact e.D i a with
  | none => exact g
  | some p =>
    cases p with
    | mk t k =>
      exact gam_addReg g (fact_sound hp hf hx hg)

theorem cellLoad_cases (a : AS) (i : Instr) (r : List (Nat × Nat)) :
    cellLoad a i r = r ∨ ∃ t n off, i = .LDST .LOAD 3 false 64 t n (.imm off false false) false ∧ n < 31 ∧ t < 31 ∧
      n ≠ t ∧ look a.regs n = .some kTp ∧ off.toNat = 8 ∧ a.cur = true ∧ cellLoad a i r = (t, kCur) :: r := by
  cases i with
  | LDST op size sg rs t n am ord =>
    cases op with
    | STORE => exact Or.inl rfl
    | LOAD =>
      cases am with
      | reg m ex sh => exact Or.inl rfl
      | imm off wb post =>
        have ecl : cellLoad a (.LDST .LOAD size sg rs t n (.imm off wb post) ord) r =
            if size = 3 ∧ sg = false ∧ rs = 64 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ t < 31 ∧ n ≠ t ∧
              look a.regs n = .some kTp ∧ off.toNat = 8 ∧ a.cur = true then (t, kCur) :: r else r := rfl
        rw [ecl]
        by_cases hc : size = 3 ∧ sg = false ∧ rs = 64 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ t < 31 ∧
            n ≠ t ∧ look a.regs n = .some kTp ∧ off.toNat = 8 ∧ a.cur = true
        · rw [if_pos hc]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
          subst h1 h2 h3 h4 h5 h6
          exact Or.inr ⟨t, n, off, rfl, h7, h8, h9, h10, h11, h12, rfl⟩
        · rw [if_neg hc]
          exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- `TPIDR_EL1 + off` as an address. -/
theorem tp_addr {a : AS} {s : State} (hg : Gam e G keep m0 a s) {n : Nat} (hn : n < 31)
    (hl : look a.regs n = .some kTp) (off : BitVec 64) (hlt : e.P + off.toNat < 2 ^ 64) :
    s.rXSP n + off = BitVec.ofNat 64 (e.P + off.toNat) := by
  rw [rXSP_lt s n hn, hg.regs n kTp hl]
  show e.x kTp + off = BitVec.ofNat 64 ((e.x kTp).toNat + off.toNat)
  rw [← ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.ofNat_toNat]

theorem sound_cellLoad (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State} {t n : Nat} {off : BitVec 64}
    (hx : exec false tr (.LDST .LOAD 3 false 64 t n (.imm off false false) false) s = .ok s') (hg : Gam e G keep m0 a s)
    (hn : n < 31) (ht : t < 31) (hnt : n ≠ t) (hl : look a.regs n = .some kTp) (ho : off.toNat = 8) (hc : a.cur = true)
    (htr : ∃ d, tr .READ (BitVec.ofNat 64 (e.P + 8)) = .ok (BitVec.ofNat 64 (e.P + 8)) d) : s'.rX t = e.x kCur := by
  have hpl := hp.plt
  have hpa := hp.pal
  unfold pcpuSize at hpl
  have ha := tp_addr hg hn hl off (by omega)
  rw [ho] at ha
  have hb : (n == t && n != 31) = false := by
    have : (n == t) = false := by
      cases e1 : (n == t)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true _ _ e1) hnt
    rw [this]
    rfl
  rw [exec_ldr tr s t n off _ hb ha (by rw [toNat_ofNat_lt (by omega)]; omega) htr] at hx
  cases hx
  show (s.wX t _).rX t = _
  rw [rX_wX_same _ _ _ ht, loadExt_8', hg.cur hc, BitVec.ofNat_toNat]

/-- `STR`/`STRH`/`STRB Rt, [Xn|SP, #off]` (no write-back). -/
theorem exec_strN (tr : Translator) (s : State) (size : Nat) (sg : Bool) (rs t n : Nat) (off A : BitVec 64) (ha : s.rXSP n + off = A)
    (hal : A.toNat % 2 ^ size = 0) (ht : ∃ d, tr .WRITE A = .ok A d) :
    exec false tr (.LDST .STORE size sg rs t n (.imm off false false) false) s =
      .ok { s with mem := writeLE s.mem A (storeVal s t (2 ^ size)) (2 ^ size), PC := s.PC + 4 } := by
  show ((memWrite tr s (s.rXSP n + off) (2 ^ size) (storeVal s t (2 ^ size)) false).bind fun s1 =>
    Res.ok (State.next s1)) = _
  rw [ha, memWrite_id tr s A _ _ hal ht]
  rfl

theorem pow_le8 {size : Nat} (h : size < 4) : 2 ^ size ≤ 8 ∧ 8 % 2 ^ size = 0 ∧ 1 ≤ 2 ^ size := by
  have e : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3 := by omega
  rcases e with e | e | e | e <;> subst e <;> exact ⟨by decide, by decide, by decide⟩

/-- **A store at `TPIDR_EL1 + off`** inside the `PerCpu`: only its bytes
change; `PerCpu::current` as `curAfter` says. -/
theorem sound_tp (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a a' : AS} {s s' : State}
    {i : Instr} (ht : tpStore i a = .next a') (hx : exec false tr i s = .ok s') (hg : Gam e G keep m0 a s)
    (htr : ∀ x, e.P ≤ x → x < e.P + pcpuSize → ∃ d, tr .WRITE (BitVec.ofNat 64 x) = .ok (BitVec.ofNat 64 x) d) :
    Gam e G keep m0 a' s' ∧ s'.PC = s.PC + 4 := by
  cases i with
  | LDST op size sg rs t n am ord =>
    cases op with
    | LOAD => cases ht
    | STORE =>
      cases am with
      | reg m ex sh => cases ht
      | imm off wb post =>
        have etp : tpStore (.LDST .STORE size sg rs t n (.imm off wb post) ord) a =
            if size < 4 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ look a.regs n = .some kTp ∧
              off.toNat % 2 ^ size = 0 ∧ off.toNat + 2 ^ size ≤ pcpuSize then .next (tpNext a size off.toNat t)
            else .bad := rfl
        rw [etp] at ht
        by_cases hc : size < 4 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ look a.regs n = .some kTp ∧
            off.toNat % 2 ^ size = 0 ∧ off.toNat + 2 ^ size ≤ pcpuSize
        · rw [if_pos hc] at ht
          cases ht
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
          subst h2 h3 h4
          have hpl := hp.plt
          have hpa := hp.pal
          have hdS := hp.dle
          have hSl := hp.lt
          have hdD := hg.dle
          obtain ⟨hp8, hp8m, hpw⟩ := pow_le8 h1
          unfold pcpuSize at hpl h8
          have ha := tp_addr hg h5 h6 off (by omega)
          have hA : (BitVec.ofNat 64 (e.P + off.toNat)).toNat = e.P + off.toNat := toNat_ofNat_lt (by omega)
          have hal : (BitVec.ofNat 64 (e.P + off.toNat)).toNat % 2 ^ size = 0 := by
            rw [hA, Nat.add_mod, h7, Nat.add_zero]
            have : e.P % 2 ^ size = 0 := by
              have e8 : e.P = 8 * (e.P / 8) := by omega
              rw [e8, Nat.mul_mod, hp8m, Nat.zero_mul, Nat.zero_mod]
            rw [this]
            exact Nat.zero_mod _
          rw [exec_strN tr s size sg rs t n off _ ha hal (htr _ (by omega) (by unfold pcpuSize; omega))] at hx
          cases hx
          -- The bytes the store changes: `[P + off, P + off + 2 ^ size)`, in the `PerCpu`.
          have hout : ∀ v : BitVec 64, ¬ (e.P + off.toNat ≤ v.toNat ∧ v.toNat < e.P + off.toNat + 2 ^ size) →
              writeLE s.mem (BitVec.ofNat 64 (e.P + off.toNat)) (storeVal s t (2 ^ size)) (2 ^ size) v = s.mem v := by
            intro v hv
            apply writeLE_out _ _ _ _ v (by omega)
            by_cases h9 : v.toNat < e.P + off.toNat
            · exact Or.inl h9
            · exact Or.inr (by omega)
          have hin : ∀ v : BitVec 64, ¬ writeLE s.mem (BitVec.ofNat 64 (e.P + off.toNat)) (storeVal s t (2 ^ size))
              (2 ^ size) v = s.mem v → e.P ≤ v.toNat ∧ v.toNat < e.P + pcpuSize := by
            intro v hv
            by_cases hr : e.P + off.toNat ≤ v.toNat ∧ v.toNat < e.P + off.toNat + 2 ^ size
            · unfold pcpuSize
              omega
            · exact absurd (hout v hr) hv
          have hnot : ∀ v : BitVec 64, ¬ writeLE s.mem (BitVec.ofNat 64 (e.P + off.toNat)) (storeVal s t (2 ^ size))
              (2 ^ size) v = s.mem v → (¬ (e.S0 - e.D ≤ v.toNat ∧ v.toNat < e.S0)) ∧ ¬ keep v.toNat := by
            intro v hv
            obtain ⟨g1, g2⟩ := hin v hv
            by_cases hcl : InCell e v.toNat
            · exact ⟨hp.cstk _ hcl, hp.ckp _ hcl⟩
            · have hnp := hp.pout _ g1 g2 hcl
              exact ⟨fun h => hnp (hp.stk _ h.1 h.2), fun h => hnp (hp.kp _ h)⟩
          refine ⟨⟨hg.sp, hg.dle, hg.regs, fun o k hk => ?_, hg.el, hg.spsel, hg.il, ?_, fun v hv => ?_, hg.tp, ?_⟩, rfl⟩
          · obtain ⟨g1, g2, g3⟩ := hg.slots o k hk
            refine ⟨g1, g2, ?_⟩
            show readLE (writeLE s.mem _ _ _) _ 8 = _
            rw [readLE_same_on (m := s.mem) (e.S0 - o) 8 (by omega) (fun v hv1 hv2 => by
              by_cases hc : writeLE s.mem (BitVec.ofNat 64 (e.P + off.toNat)) (storeVal s t (2 ^ size)) (2 ^ size) v =
                  s.mem v
              · exact hc
              · exact absurd ⟨by omega, by omega⟩ (hnot v hc).1)]
            exact g3
          · obtain ⟨r, W, hc, hgw⟩ := hg.good
            refine ⟨r, W, ctx_step hc rfl rfl rfl rfl rfl (V := fun x => e.P ≤ x ∧ x < e.P + pcpuSize ∧
              (InCell e x ∨ ¬ prot x)) (fun v hv => ?_) (fun x hx => ?_), hgw⟩
            · by_cases hc2 : writeLE s.mem (BitVec.ofNat 64 (e.P + off.toNat)) (storeVal s t (2 ^ size)) (2 ^ size) v =
                  s.mem v
              · exact hc2
              · obtain ⟨g1, g2⟩ := hin v hc2
                by_cases hcl : InCell e v.toNat
                · exact absurd ⟨g1, g2, Or.inl hcl⟩ hv
                · exact absurd ⟨g1, g2, Or.inr (hp.pout _ g1 g2 hcl)⟩ hv
            · rcases hx.2.2 with h9 | h9
              · exact hG.cw r W hgw x h9
              · exact hG.wnp r W hgw x h9
          · by_cases hc2 : writeLE s.mem (BitVec.ofNat 64 (e.P + off.toNat)) (storeVal s t (2 ^ size)) (2 ^ size) v =
                s.mem v
            · exact hc2.trans (hg.keep v hv)
            · exact absurd hv (hnot v hc2).2
          · intro hcu
            show readLE (writeLE s.mem _ _ _) _ 8 = _
            have hca : (tpNext a size off.toNat t).cur = curAfter a off.toNat (2 ^ size)
                (decide (size = 3 ∧ off.toNat = 8 ∧ t < 31 ∧ look a.regs t = .some kCur)) := rfl
            rw [hca] at hcu
            unfold curAfter at hcu
            by_cases hmiss : off.toNat + 2 ^ size ≤ 8 ∨ 16 ≤ off.toNat
            · rw [if_pos hmiss] at hcu
              rw [readLE_writeLE_disj _ _ _ _ _ _ (by omega) (by omega) (by omega)]
              exact hg.cur hcu
            · rw [if_neg hmiss] at hcu
              obtain ⟨g1, g2, g3, g4⟩ := of_decide_eq_true hcu
              subst g1
              rw [g2, readLE_writeLE_same _ _ _ _ (by decide)]
              show (s.rX t).toNat % 2 ^ (8 * 8) % 2 ^ (8 * 8) = _
              rw [Nat.mod_mod, BitVec.toNat_mod, hg.regs t kCur g4]
        · rw [if_neg hc] at ht
          cases ht
  | _ => cases ht

theorem tpStore_cases (i : Instr) (a : AS) : (∃ a', tpStore i a = .next a') ∨ tpStore i a = .bad := by
  cases i with
  | LDST op size sg rs t n am ord =>
    cases op with
    | LOAD => exact Or.inr rfl
    | STORE =>
      cases am with
      | reg m ex sh => exact Or.inr rfl
      | imm off wb post =>
        have etp : tpStore (.LDST .STORE size sg rs t n (.imm off wb post) ord) a =
            if size < 4 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ look a.regs n = .some kTp ∧
              off.toNat % 2 ^ size = 0 ∧ off.toNat + 2 ^ size ≤ pcpuSize then .next (tpNext a size off.toNat t)
            else .bad := rfl
        rw [etp]
        by_cases hc : size < 4 ∧ ord = false ∧ wb = false ∧ post = false ∧ n < 31 ∧ look a.regs n = .some kTp ∧
            off.toNat % 2 ^ size = 0 ∧ off.toNat + 2 ^ size ≤ pcpuSize
        · rw [if_pos hc]
          exact Or.inl ⟨_, rfl⟩
        · rw [if_neg hc]
          exact Or.inr rfl
  | _ => exact Or.inr rfl

theorem sound_mem (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {i : Instr} {l : List Nat} (hd : memDst i = .some l) (hx : exec false tr i s = .ok s') (hg : Gam e G keep m0 a s)
    (hsafe : isStore i = true → StoreSafe prot s s') :
    Gam e G keep m0 { a with regs := delAll a.regs l } s' ∧ s'.PC = s.PC + 4 := by
  have h := exec_mem (tr := tr) (s := s) i l hd
  rw [hx] at h
  have hP := h.pre
  have hm : ∀ v : BitVec 64, ¬ s'.mem v = s.mem v → ¬ prot v.toNat := by
    intro v hv
    by_cases hst : isStore i = true
    · exact hsafe hst v hv
    · have hM : MemOf i s s'.mem := hP.mem
      unfold MemOf at hM
      rw [if_neg hst] at hM
      exact absurd (congrFun hM v) hv
  refine ⟨gam_regEff (a' := { a with regs := delAll a.regs l }) hG hp hg h hm rfl (fun j k hk => ?_) rfl (fun h => h),
    h.pc⟩
  obtain ⟨h1, h2⟩ := look_delAll hk
  exact ⟨fun h3 => by rw [h1] at h3; cases h3, h2⟩

end

/-! ## Stack slots -/

theorem look_app (l1 l2 : List (Nat × Nat)) (j : Nat) :
    look (l1 ++ l2) j = (match look l1 j with | .some k => .some k | .none => look l2 j) := by
  induction l1 with
  | nil => rfl
  | cons p l ih =>
    show (if p.1 == j then .some p.2 else look (l ++ l2) j) =
      (match (if p.1 == j then .some p.2 else look l j) with | .some k => .some k | .none => look l2 j)
    by_cases h : (p.1 == j) = true
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, ih]

theorem look_single {t k2 j k : Nat} {r : List (Nat × Nat)}
    (h : (match look [(t, k2)] j with | .some k => Option.some k | .none => look r j) = Option.some k) :
    (t = j ∧ k = k2) ∨ (t ≠ j ∧ look r j = Option.some k) := by
  by_cases htj : t = j
  · subst htj
    have e : look [(t, k2)] t = Option.some k2 := by
      show (if t == t then Option.some k2 else look [] t) = _
      rw [nat_beq_refl]
      rfl
    rw [e] at h
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  · have e : look [(t, k2)] j = Option.none := by
      show (if t == j then Option.some k2 else look [] j) = _
      have hb : (t == j) = false := by
        cases e2 : (t == j)
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true _ _ e2) htj
      rw [hb]
      rfl
    rw [e] at h
    exact Or.inr ⟨htj, h⟩

theorem spOff_some {a : AS} {off : BitVec 64} {n q : Nat} (h : spOff a off n = .some q) :
    q = a.d - off.toNat ∧ off.toNat + n ≤ a.d ∧ a.d % 8 = 0 ∧ off.toNat % 8 = 0 := by
  unfold spOff at h
  by_cases hc : (a.d % 8 == 0 && off.toNat % 8 == 0 && decide (off.toNat + n ≤ a.d)) = true
  · rw [if_pos hc] at h
    cases h
    obtain ⟨h12, h3⟩ := band_true hc
    obtain ⟨h1, h2⟩ := band_true h12
    exact ⟨rfl, of_decide_eq_true h3, Nat.eq_of_beq_eq_true _ _ h1, Nat.eq_of_beq_eq_true _ _ h2⟩
  · rw [if_neg hc] at h
    cases h

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)}

/-- `SP + off` is the slot `spOff` says. -/
theorem sp_addr (hp : Prot e prot keep) {a : AS} {s : State} (hg : Gam e G keep m0 a s) {off : BitVec 64} {n q : Nat}
    (h : spOff a off n = .some q) :
    s.rXSP 31 + off = BitVec.ofNat 64 (e.S0 - q) ∧ n ≤ q ∧ q ≤ a.d ∧ (e.S0 - q) % 8 = 0 := by
  obtain ⟨hq, h1, h2, h3⟩ := spOff_some h
  have hdD := hg.dle
  have hDS := hp.dle
  have hal := hp.al
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [rXSP_31 s hg.el hg.spsel, hg.sp, ← BitVec.ofNat_toNat off, ofNat_add_ofNat, hq]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem stack_in (hp : Prot e prot keep) {a : AS} {s : State} (hg : Gam e G keep m0 a s) {q n : Nat} (hq : n ≤ q)
    (hqd : q ≤ a.d) : ∀ v, e.S0 - q ≤ v → v < e.S0 - q + n → e.S0 - e.D ≤ v ∧ v < e.S0 := by
  have hdD := hg.dle
  have hDS := hp.dle
  intro v h1 h2
  exact ⟨by omega, by omega⟩

/-- The abstract state after `STR Xt, [SP, #off]` describes the state. -/
theorem gam_spStore (hG : GOk e prot G B ws) (hp : Prot e prot keep) {a : AS} {s s' : State}
    (hg : Gam e G keep m0 a s) {q : Nat} (hq : 8 ≤ q) (hqd : q ≤ a.d) (t : Nat)
    (hsp : s'.SP_EL1 = s.SP_EL1) (hx : ∀ j, s'.rX j = s.rX j)
    (hm : s'.mem = writeLE s.mem (BitVec.ofNat 64 (e.S0 - q)) (s.rX t).toNat 8) (hps : s'.PSTATE = s.PSTATE)
    (hsys : s'.sys = s.sys) :
    Gam e G keep m0 (spStore a q t) s' := by
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hin := stack_in hp hg (n := 8) hq hqd
  have hout : ∀ v : BitVec 64, ¬ (e.S0 - e.D ≤ v.toNat ∧ v.toNat < e.S0) → s'.mem v = s.mem v := by
    intro v hv
    rw [hm]
    apply writeLE_out s.mem (e.S0 - q) _ 8 v (by omega)
    by_cases h1 : v.toNat < e.S0 - q
    · exact Or.inl h1
    · by_cases h2 : e.S0 - q + 8 ≤ v.toNat
      · exact Or.inr h2
      · exact absurd (hin v.toNat (by omega) (by omega)) hv
  have hcur : (spStore a q t).cur = true → readLE s'.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat := by
    intro hc
    have hpl := hp.plt
    unfold pcpuSize at hpl
    rw [readLE_same_on (m := s.mem) (e.P + 8) 8 (by omega) (fun v hv1 hv2 => hout v (hp.cstk _ ⟨hv1, by omega⟩))]
    exact hg.cur hc
  refine ⟨hsp.trans hg.sp, hg.dle, fun j k hk => (hx j).trans (hg.regs j k hk), fun o k hk => ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hsys]; exact hg.tp, hcur⟩
  · rw [hm]
    have hk' : look (newSlot a q t ++ killSlots a.slots q 8) o = .some k := hk
    rw [look_app] at hk'
    cases hn : look (newSlot a q t) o with
    | some k1 =>
      rw [hn] at hk'
      cases hk'
      unfold newSlot at hn
      cases ht : look a.regs t with
      | none => rw [ht] at hn; cases hn
      | some k2 =>
        rw [ht] at hn
        have hn0 : look (if t < 31 then [(q, k2)] else []) o = Option.some k1 := hn
        by_cases ht31 : t < 31
        · rw [if_pos ht31] at hn0
          have hn' : (if q == o then Option.some k2 else look [] o) = Option.some k1 := hn0
          by_cases hqo : (q == o) = true
          · rw [if_pos hqo] at hn'
            cases hn'
            have e1 : q = o := Nat.eq_of_beq_eq_true _ _ hqo
            subst e1
            refine ⟨hq, hqd, ?_⟩
            rw [readLE_writeLE_same _ _ _ _ (by decide), Nat.mod_eq_of_lt (s.rX t).isLt, hg.regs t _ ht]
          · rw [if_neg hqo] at hn'
            cases hn'
        · rw [if_neg ht31] at hn0
          cases hn0
    | none =>
      rw [hn] at hk'
      obtain ⟨hdisj, hk2⟩ := look_kill hk'
      obtain ⟨h1, h2, h3⟩ := hg.slots o k hk2
      refine ⟨h1, h2, ?_⟩
      rw [readLE_writeLE_disj _ _ _ _ _ _ (by omega) (by omega) (by omega)]
      exact h3
  · rw [hps]; exact hg.el
  · rw [hps]; exact hg.spsel
  · rw [hps]; exact hg.il
  · obtain ⟨r, W, hc, hgw⟩ := hg.good
    refine ⟨r, W, ctx_step hc (by rw [hsys]) (by rw [hsys]) (by rw [hsys]) (by rw [hsys]) (by rw [hps])
      (fun v hv => ?_) (fun _ hv => hv), hgw⟩
    exact hout v (fun h => hv (hG.wst r W hgw _ h.1 h.2))
  · intro v hv
    exact (hout v (hp.ks _ hv)).trans (hg.keep v hv)

/-- The abstract state after `LDR Xt, [SP, #off]` describes the state. -/
theorem gam_spLoad (hp : Prot e prot keep) {a : AS} {s s' : State} (hg : Gam e G keep m0 a s) {q : Nat}
    (hq : 8 ≤ q) (hqd : q ≤ a.d) (t : Nat) (hsp : s'.SP_EL1 = s.SP_EL1) (hm : s'.mem = s.mem)
    (hps : s'.PSTATE = s.PSTATE) (hsys : s'.sys = s.sys)
    (ht : t < 31 → s'.rX t = BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - q)) 8))
    (hx : ∀ j, j ≠ t → s'.rX j = s.rX j) :
    Gam e G keep m0 (spLoad a q t) s' := by
  refine ⟨hsp.trans hg.sp, hg.dle, fun j k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hsys]; exact hg.tp,
    fun hc => by rw [hm]; exact hg.cur hc⟩
  · have hk' : look ((match look a.slots q with
        | .some k => if t < 31 then [(t, k)] else []
        | .none => []) ++ del a.regs t) j = .some k := hk
    rw [look_app] at hk'
    cases hn : look a.slots q with
    | some k2 =>
      rw [hn] at hk'
      have hk0 : (match look (if t < 31 then [(t, k2)] else []) j with
          | .some k => Option.some k
          | .none => look (del a.regs t) j) = Option.some k := hk'
      clear hk'
      by_cases ht31 : t < 31
      · rw [if_pos ht31] at hk0
        rcases look_single hk0 with ⟨htj, hkk⟩ | ⟨htj, hk2⟩
        · subst htj
          subst hkk
          rw [ht ht31]
          obtain ⟨_, _, h3⟩ := hg.slots q _ hn
          rw [h3, BitVec.ofNat_toNat]
        · obtain ⟨h1, h2⟩ := look_del hk2
          rw [hx j h1]
          exact hg.regs j k h2
      · rw [if_neg ht31] at hk0
        obtain ⟨h1, h2⟩ := look_del hk0
        rw [hx j h1]
        exact hg.regs j k h2
    | none =>
      rw [hn] at hk'
      obtain ⟨h1, h2⟩ := look_del hk'
      rw [hx j h1]
      exact hg.regs j k h2
  · intro o k hk
    rw [hm]
    exact hg.slots o k hk
  · rw [hps]; exact hg.el
  · rw [hps]; exact hg.spsel
  · rw [hps]; exact hg.il
  · obtain ⟨r, W, hc, hgw⟩ := hg.good
    exact ⟨r, W, ctx_step hc (by rw [hsys]) (by rw [hsys]) (by rw [hsys]) (by rw [hsys]) (by rw [hps])
      (by rw [hm]; exact agree_refl _ _) (fun _ hv => hv), hgw⟩
  · intro v hv
    rw [hm]
    exact hg.keep v hv

end

/-! ## The other instructions -/

/-- What a step from `s` (abstract state `a`, at `pc`) to `s'` satisfies,
for each outcome of the transfer. -/
def NextS (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8) (pc : Nat)
    (a : AS) (s s' : State) : TF → Prop
  | .next a' => s'.PC = BitVec.ofNat 64 (pc + 4) ∧ Gam e G keep m0 a' s'
  | .br t => s'.PC = BitVec.ofNat 64 t ∧ Gam e G keep m0 a s'
  | .cbr t => (s'.PC = BitVec.ofNat 64 t ∨ s'.PC = BitVec.ofNat 64 (pc + 4)) ∧ Gam e G keep m0 a s'
  | .call t => (match t with | .some t => s'.PC = BitVec.ofNat 64 t | .none => True) ∧
      s'.rX 30 = BitVec.ofNat 64 (pc + 4) ∧ s'.SP_EL1 = s.SP_EL1 ∧
      (∀ j, j ≠ 30 → s'.rX j = s.rX j) ∧ s'.mem = s.mem ∧ s'.PSTATE = s.PSTATE ∧ s'.sys = s.sys
  | .ret => s'.PC = s.rX 30 ∧ Gam e G keep m0 a s'
  | .stop => False
  | .bad => True

theorem ofNat_mod64 (n : Nat) : BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem pc_off (p : BitVec 64) (pc : Nat) (off : BitVec 64) (h : p = BitVec.ofNat 64 pc) :
    p + off = BitVec.ofNat 64 ((pc + off.toNat) % 2 ^ 64) := by
  rw [h, ofNat_mod64, ← ofNat_add_ofNat, BitVec.ofNat_toNat]

theorem pc_four (p : BitVec 64) (pc : Nat) (h : p = BitVec.ofNat 64 pc) : p + 4 = BitVec.ofNat 64 (pc + 4) := by
  rw [h]
  exact ofNat_add_ofNat pc 4

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)}

theorem gam_pc {a : AS} {s : State} (hg : Gam e G keep m0 a s) (p : BitVec 64) : Gam e G keep m0 a { s with PC := p } := by
  obtain ⟨r, W, hc, hgw⟩ := hg.good
  exact ⟨hg.sp, hg.dle, hg.regs, hg.slots, hg.el, hg.spsel, hg.il, ⟨r, W, ⟨hc.sctlr, hc.tcr, hc.ttbr0, hc.mair, hc.el, hc.mem⟩, hgw⟩,
    hg.keep, hg.tp, hg.cur⟩

/-- `SP` moved to `SP₀ - d'`. -/
theorem gam_sp {a : AS} {s : State} (hg : Gam e G keep m0 a s) (d' : Nat) (sl : List (Nat × Nat)) (hd : d' ≤ e.D)
    (hsl : ∀ o k, look sl o = .some k → o ≤ d' ∧ look a.slots o = .some k) (p : BitVec 64) :
    Gam e G keep m0 { a with d := d', slots := sl } { s with SP_EL1 := BitVec.ofNat 64 (e.S0 - d'), PC := p } := by
  obtain ⟨r, W, hc, hgw⟩ := hg.good
  refine ⟨rfl, hd, hg.regs, fun o k hk => ?_, hg.el, hg.spsel, hg.il,
    ⟨r, W, ⟨hc.sctlr, hc.tcr, hc.ttbr0, hc.mair, hc.el, hc.mem⟩, hgw⟩, hg.keep, hg.tp, hg.cur⟩
  obtain ⟨h1, h2⟩ := hsl o k hk
  obtain ⟨h3, _, h5⟩ := hg.slots o k h2
  exact ⟨h3, h1, h5⟩

end

/-- `SP₀ - d + off` for `off = 2 ^ 64 - neg` (a push of `neg` bytes), stated
for any `P` so that `omega` never sees `2 ^ 64` as a numeral. -/
theorem pushed_mod {P S d o : Nat} (ho : o ≤ P) (h1 : d + (P - o) ≤ S) (h2 : S < P) :
    (S - d + o) % P = S - (d + (P - o)) := by
  have e : S - d + o = (S - (d + (P - o))) + 1 * P := by omega
  rw [e, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- `SP₀ - d + off = SP₀ - (d + neg)` for `off = 2 ^ 64 - neg` (a push). -/
theorem ofNat_push {S d k : Nat} (x : BitVec 64) (hx : x.toNat = k) (hS : S < 2 ^ 64) (h : d + (2 ^ 64 - k) ≤ S) :
    BitVec.ofNat 64 (S - d) + x = BitVec.ofNat 64 (S - (d + (2 ^ 64 - k))) := by
  have hk : k < 2 ^ 64 := hx ▸ x.isLt
  rw [← BitVec.ofNat_toNat x, hx, ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, pushed_mod (Nat.le_of_lt hk) h hS, Nat.mod_eq_of_lt (by omega)]

/-- An access of `2 ^ size` bytes at `SP₀ - Q` is aligned. -/
theorem frame_al {S Q size : Nat} (hs : size < 4) (hS : S % 8 = 0) (hQ : Q % 2 ^ size = 0) (hQS : Q ≤ S) :
    (S - Q) % 2 ^ size = 0 := by
  have e : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3 := by omega
  rcases e with e | e | e | e <;> subst e
  · exact Nat.mod_one _
  · have h : Q % 2 = 0 := hQ
    show (S - Q) % 2 = 0
    omega
  · have h : Q % 4 = 0 := hQ
    show (S - Q) % 4 = 0
    omega
  · have h : Q % 8 = 0 := hQ
    show (S - Q) % 8 = 0
    omega

/-- `LDR Xt, [Xn|SP, #off]` (any `n`, `t`). -/
theorem exec_ldr' (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64)
    (ha : s.rXSP n + off = a) (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDST .LOAD 3 false 64 t n (.imm off false false) false) s =
      .ok (s.wX t (loadExt 8 false 64 (readLE s.mem a 8))).next := by
  show ((memRead tr s (s.rXSP n + off) 8 false).bind fun v =>
    Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 8 false 64 v) else s.wX t (loadExt 8 false 64 v)))) = _
  rw [ha, memRead_id tr s a _ hal ht]
  cases (n == t && n != 31) <;> rfl

/-- A load without write-back writes only its target. -/
theorem exec_load_nowb {tr : Translator} {s s' : State} {size : Nat} {sg : Bool} {rs t n : Nat} {off : BitVec 64}
    {post ord : Bool} (hx : exec false tr (.LDST .LOAD size sg rs t n (.imm off false post) ord) s = .ok s') :
    ∃ v, s' = (s.wX t v).next := by
  have h : ((memRead tr s (if post = true then s.rXSP n else s.rXSP n + off) (2 ^ size) ord).bind fun v =>
      Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt (2 ^ size) sg rs v)
        else s.wX t (loadExt (2 ^ size) sg rs v)))) = .ok s' := hx
  cases e1 : memRead tr s (if post = true then s.rXSP n else s.rXSP n + off) (2 ^ size) ord with
  | exc e => rw [e1] at h; cases h
  | ok v =>
    rw [e1] at h
    refine ⟨loadExt (2 ^ size) sg rs v, ?_⟩
    have h2 : Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt (2 ^ size) sg rs v)
        else s.wX t (loadExt (2 ^ size) sg rs v))) = .ok s' := h
    by_cases hb : (n == t && n != 31) = true
    · rw [if_pos hb] at h2
      injection h2 with h3
      exact h3.symm
    · rw [if_neg hb] at h2
      injection h2 with h3
      exact h3.symm

/-- `STR Xt, [SP, #off]!` (a push). -/
theorem exec_strPre (tr : Translator) (s : State) (sg : Bool) (rs t : Nat) (off A : BitVec 64)
    (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true) (ha : s.rXSP 31 + off = A)
    (hal : A.toNat % 8 = 0) (ht : ∃ d, tr .WRITE A = .ok A d) :
    exec false tr (.LDST .STORE 3 sg rs t 31 (.imm off true false) false) s =
      .ok { s with mem := writeLE s.mem A (storeVal s t 8) 8, SP_EL1 := A, PC := s.PC + 4 } := by
  show ((memWrite tr s (s.rXSP 31 + off) 8 (storeVal s t 8) false).bind fun s1 =>
    Res.ok (State.next (s1.wXSP 31 (s.rXSP 31 + off)))) = _
  rw [ha, memWrite_id tr s A _ _ hal ht]
  show Res.ok (State.next ({ s with mem := writeLE s.mem A (storeVal s t 8) 8 }.wXSP 31 A)) = _
  rw [wXSP_31 { s with mem := writeLE s.mem A (storeVal s t 8) 8 } A hEL hSP]
  rfl

/-- `LDR Xt, [SP], #off` (a pop). -/
theorem exec_ldrPost (tr : Translator) (s : State) (t : Nat) (off A : BitVec 64) (ha : s.rXSP 31 = A)
    (hal : A.toNat % 8 = 0) (ht : ∃ d, tr .READ A = .ok A d) :
    exec false tr (.LDST .LOAD 3 false 64 t 31 (.imm off true true) false) s =
      .ok ((s.wX t (loadExt 8 false 64 (readLE s.mem A 8))).wXSP 31 (A + off)).next := by
  show ((memRead tr s (s.rXSP 31) 8 false).bind fun v =>
    Res.ok (State.next (if (31 == t && 31 != 31) = true then s.wX t (loadExt 8 false 64 v)
      else (s.wX t (loadExt 8 false 64 v)).wXSP 31 (s.rXSP 31 + off)))) = _
  rw [ha, memRead_id tr s A _ hal ht]
  cases (31 == t) <;> rfl

/-- `STP Xt, Xt2, [SP, #off]!` (a push). -/
theorem exec_stpPre (tr : Translator) (s : State) (t t2 : Nat) (off A A2 : BitVec 64)
    (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true) (ha : s.rXSP 31 + off = A)
    (ha2 : A + BitVec.ofNat 64 8 = A2) (hal : A.toNat % 8 = 0) (hal2 : A2.toNat % 8 = 0)
    (ht : ∃ d, tr .WRITE A = .ok A d) (ht2 : ∃ d, tr .WRITE A2 = .ok A2 d) :
    exec false tr (.LDST_PAIR .STORE 3 false t t2 31 off true false) s =
      .ok { s with mem := writeLE (writeLE s.mem A (storeVal s t 8) 8) A2 (storeVal s t2 8) 8, SP_EL1 := A,
        PC := s.PC + 4 } := by
  show ((memWrite tr s (s.rXSP 31 + off) 8 (storeVal s t 8) false).bind fun s1 =>
    (memWrite tr s1 (s.rXSP 31 + off + BitVec.ofNat 64 8) 8 (storeVal s t2 8) false).bind
      fun s2 => Res.ok (State.next (if true = true then s2.wXSP 31 (s.rXSP 31 + off) else s2))) = _
  rw [ha, ha2, memWrite_id tr s A _ _ hal ht]
  show ((memWrite tr { s with mem := writeLE s.mem A (storeVal s t 8) 8 } A2 8 (storeVal s t2 8) false).bind
    fun s2 => Res.ok (State.next (if true = true then s2.wXSP 31 A else s2))) = _
  rw [memWrite_id tr _ A2 _ _ hal2 ht2]
  show Res.ok (State.next (if true = true then ({ s with mem := writeLE (writeLE s.mem A (storeVal s t 8) 8) A2 (storeVal s t2 8) 8 } : State).wXSP 31 A else ({ s with mem := writeLE (writeLE s.mem A (storeVal s t 8) 8) A2 (storeVal s t2 8) 8 } : State))) = _
  rw [if_pos rfl, wXSP_31 { s with mem := writeLE (writeLE s.mem A (storeVal s t 8) 8) A2 (storeVal s t2 8) 8 } A hEL hSP]
  rfl

/-- `LDP Xt, Xt2, [SP], #off` (a pop). -/
theorem exec_ldpPost (tr : Translator) (s : State) (t t2 : Nat) (off A A2 : BitVec 64) (ha : s.rXSP 31 = A)
    (ha2 : A + BitVec.ofNat 64 8 = A2) (hal : A.toNat % 8 = 0) (hal2 : A2.toNat % 8 = 0)
    (ht : ∃ d, tr .READ A = .ok A d) (ht2 : ∃ d, tr .READ A2 = .ok A2 d) :
    exec false tr (.LDST_PAIR .LOAD 3 false t t2 31 off true true) s =
      .ok (((s.wX t (loadExt 8 false 64 (readLE s.mem A 8))).wX t2 (loadExt 8 false 64 (readLE s.mem A2 8))).wXSP 31
        (A + off)).next := by
  show ((memRead tr s (s.rXSP 31) 8 false).bind fun v1 =>
    (memRead tr s (s.rXSP 31 + BitVec.ofNat 64 8) 8 false).bind fun v2 =>
      Res.ok (State.next (if (true && (31 == t || 31 == t2) && 31 != 31) = true then
        (s.wX t (loadExt 8 false 64 v1)).wX t2 (loadExt 8 false 64 v2)
        else (if true = true then ((s.wX t (loadExt 8 false 64 v1)).wX t2 (loadExt 8 false 64 v2)).wXSP 31 (s.rXSP 31 + off)
          else (s.wX t (loadExt 8 false 64 v1)).wX t2 (loadExt 8 false 64 v2))))) = _
  rw [ha, ha2, memRead_id tr s A _ hal ht, memRead_id tr s A2 _ hal2 ht2]
  cases (31 == t || 31 == t2) <;> rfl

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)}

/-- `SP₀ - qb + off` with `off ≤ qb`. -/
theorem frame_addr (hp : Prot e prot keep) {a : AS} {s : State} (hg : Gam e G keep m0 a s) {n qb : Nat}
    (hb : baseQ a n = .some qb) (hqb : qb ≤ e.D) {off : BitVec 64} (hoff : off.toNat ≤ qb) :
    s.rXSP n + off = BitVec.ofNat 64 (e.S0 - (qb - off.toNat)) := by
  have hDS := hp.dle
  rw [base_val hp hg hb]
  exact ofNat_add_k off rfl hoff (by omega)

/-- `SP₀ - d - neg` for a push of `neg = 2 ^ 64 - off` bytes. -/
theorem push_addr (hp : Prot e prot keep) {a : AS} {s : State} (hg : Gam e G keep m0 a s) {off : BitVec 64}
    (hD : a.d + (2 ^ 64 - off.toNat) ≤ e.D) :
    s.rXSP 31 + off = BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat))) := by
  have hDS := hp.dle
  have hlt := hp.lt
  rw [rXSP_31 s hg.el hg.spsel, hg.sp]
  exact ofNat_push off rfl hlt (by omega)

/-- A write of `len ≤ 8` bytes in the frame kills the slots it overlaps. -/
theorem gam_frameKill (hG : GOk e prot G B ws) (hp : Prot e prot keep) {a : AS} {s s' : State}
    (hg : Gam e G keep m0 a s) {q len v : Nat} (hlen : len ≤ 8) (hq : len ≤ q) (hqd : q ≤ a.d)
    (hsp : s'.SP_EL1 = s.SP_EL1) (hx : ∀ j, s'.rX j = s.rX j)
    (hm : s'.mem = writeLE s.mem (BitVec.ofNat 64 (e.S0 - q)) v len) (hps : s'.PSTATE = s.PSTATE)
    (hsys : s'.sys = s.sys) :
    Gam e G keep m0 { a with slots := killSlots a.slots q len } s' := by
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hin := stack_in hp hg (n := len) hq hqd
  have hout : ∀ v' : BitVec 64, ¬ (e.S0 - e.D ≤ v'.toNat ∧ v'.toNat < e.S0) → s'.mem v' = s.mem v' := by
    intro v' hv
    rw [hm]
    apply writeLE_out s.mem (e.S0 - q) _ len v' (by omega)
    by_cases h1 : v'.toNat < e.S0 - q
    · exact Or.inl h1
    · by_cases h2 : e.S0 - q + len ≤ v'.toNat
      · exact Or.inr h2
      · exact absurd (hin v'.toNat (by omega) (by omega)) hv
  have hcur : ({ a with slots := killSlots a.slots q len } : AS).cur = true →
      readLE s'.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat := by
    intro hc
    have hpl := hp.plt
    unfold pcpuSize at hpl
    rw [readLE_same_on (m := s.mem) (e.P + 8) 8 (by omega) (fun v' hv1 hv2 => hout v' (hp.cstk _ ⟨hv1, by omega⟩))]
    exact hg.cur hc
  refine ⟨hsp.trans hg.sp, hg.dle, fun j k hk => (hx j).trans (hg.regs j k hk), fun o k hk => ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hsys]; exact hg.tp, hcur⟩
  · obtain ⟨hdisj, hk2⟩ := look_kill hk
    obtain ⟨h1, h2, h3⟩ := hg.slots o k hk2
    refine ⟨h1, h2, ?_⟩
    rw [hm, readLE_writeLE_disj _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    exact h3
  · rw [hps]; exact hg.el
  · rw [hps]; exact hg.spsel
  · rw [hps]; exact hg.il
  · obtain ⟨r, W, hc, hgw⟩ := hg.good
    refine ⟨r, W, ctx_step hc (by rw [hsys]) (by rw [hsys]) (by rw [hsys]) (by rw [hsys]) (by rw [hps])
      (fun v' hv => ?_) (fun _ hv => hv), hgw⟩
    exact hout v' (fun h => hv (hG.wst r W hgw _ h.1 h.2))
  · intro v' hv
    exact (hout v' (hp.ks _ hv)).trans (hg.keep v' hv)

/-- `SP` moved down to `SP₀ - d'` (a push), the slots kept. -/
theorem gam_push {a : AS} {s : State} (hg : Gam e G keep m0 a s) {d' : Nat} (hd : a.d ≤ d') (hdD : d' ≤ e.D)
    (p : BitVec 64) :
    Gam e G keep m0 { a with d := d' } { s with SP_EL1 := BitVec.ofNat 64 (e.S0 - d'), PC := p } :=
  gam_sp hg d' a.slots hdD (fun o k hk => ⟨by have := (hg.slots o k hk).2.1; omega, hk⟩) p

/-- **Soundness of the frame transfer**: `STR`. -/
theorem sound_frameSt (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {pc size t n qb : Nat} {sg : Bool} {rs : Nat} {off : BitVec 64} {wb post ord : Bool}
    (hb : baseQ a n = .some qb)
    (hx : exec false tr (.LDST .STORE size sg rs t n (.imm off wb post) ord) s = .ok s')
    (hg : Gam e G keep m0 a s) (hpc : s.PC = BitVec.ofNat 64 pc)
    (hgwr : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .WRITE (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d) :
    NextS e G keep m0 pc a s s' (frameSt e.D size t n off wb post ord qb a) := by
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hal0 := hp.al
  unfold frameSt
  by_cases h0 : ord = true ∨ e.D < qb
  · rw [if_pos h0]
    exact True.intro
  rw [if_neg h0]
  have hord : ord = false := by
    cases ho : ord
    · rfl
    · exact absurd (Or.inl ho) h0
  have hqb : qb ≤ e.D := by
    by_cases hq : e.D < qb
    · exact absurd (Or.inr hq) h0
    · omega
  subst hord
  by_cases hw : wb = false ∧ post = false
  · rw [if_pos hw]
    obtain ⟨h6, h7⟩ := hw
    subst h6 h7
    by_cases hc : size < 4 ∧ off.toNat ≤ qb ∧ 2 ^ size ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧
        (qb - off.toNat) % 2 ^ size = 0
    · rw [if_pos hc]
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      obtain ⟨hp8, hp8m, hpw⟩ := pow_le8 c1
      have ha := frame_addr hp hg hb hqb c2
      have hA : (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))).toNat = e.S0 - (qb - off.toNat) :=
        toNat_ofNat_lt (by omega)
      have hal : (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))).toNat % 2 ^ size = 0 := by
        rw [hA]
        exact frame_al c1 hal0 c5 (by omega)
      rw [exec_strN tr s size sg rs t n off _ ha hal (hgwr _ (by omega) (by omega))] at hx
      cases hx
      by_cases h3 : size = 3
      · rw [if_pos h3]
        subst h3
        refine ⟨pc_four _ pc hpc, gam_spStore (s' := { s with mem := writeLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) (storeVal s t (2 ^ 3)) (2 ^ 3), PC := s.PC + 4 }) hG hp hg (by omega) c4 t rfl (fun _ => rfl) ?_ rfl rfl⟩
        show writeLE s.mem _ (storeVal s t 8) 8 = _
        rw [storeVal_8]
      · rw [if_neg h3]
        exact ⟨pc_four _ pc hpc, gam_frameKill (s' := { s with mem := writeLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) (storeVal s t (2 ^ size)) (2 ^ size), PC := s.PC + 4 }) hG hp hg hp8 c3 c4 rfl (fun _ => rfl) rfl rfl rfl⟩
    · rw [if_neg hc]
      exact True.intro
  · rw [if_neg hw]
    by_cases hc : n = 31 ∧ size = 3 ∧ wb = true ∧ post = false ∧ 0 < off.toNat ∧ a.d + (2 ^ 64 - off.toNat) ≤ e.D ∧
        (a.d + (2 ^ 64 - off.toNat)) % 8 = 0
    · rw [if_pos hc]
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
      subst c1 c2 c3 c4
      have hoff := off.isLt
      have ha := push_addr hp hg c6
      have hA : (BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat)))).toNat =
          e.S0 - (a.d + (2 ^ 64 - off.toNat)) := toNat_ofNat_lt (by omega)
      rw [exec_strPre tr s sg rs t off _ hg.el hg.spsel ha (by rw [hA]; omega) (hgwr _ (by omega) (by omega))] at hx
      cases hx
      have g1 := gam_push hg (d' := a.d + (2 ^ 64 - off.toNat)) (by omega) c6 (s.PC + 4)
      refine ⟨pc_four _ pc hpc, gam_spStore (q := a.d + (2 ^ 64 - off.toNat)) (s' := { s with mem := writeLE s.mem (BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat)))) (storeVal s t 8) 8, SP_EL1 := BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat))), PC := s.PC + 4 }) hG hp g1 (by omega) (Nat.le_refl _) t rfl (fun _ => rfl) ?_ rfl rfl⟩
      show writeLE s.mem _ (storeVal s t 8) 8 = _
      rw [storeVal_8]
      rfl
    · rw [if_neg hc]
      exact True.intro

/-- **Soundness of the frame transfer**: `LDR`. -/
theorem sound_frameLoad (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {pc size t n qb : Nat} {sg : Bool} {rs : Nat} {off : BitVec 64} {wb post ord : Bool}
    (hb : baseQ a n = .some qb)
    (hx : exec false tr (.LDST .LOAD size sg rs t n (.imm off wb post) ord) s = .ok s')
    (hg : Gam e G keep m0 a s) (hpc : s.PC = BitVec.ofNat 64 pc)
    (hgrd : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .READ (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d) :
    NextS e G keep m0 pc a s s' (frameLoad e.D size sg rs t n off wb post ord qb a) := by
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hal0 := hp.al
  unfold frameLoad
  by_cases h0 : ord = true ∨ e.D < qb
  · rw [if_pos h0]
    exact True.intro
  rw [if_neg h0]
  have hord : ord = false := by
    cases ho : ord
    · rfl
    · exact absurd (Or.inl ho) h0
  have hqb : qb ≤ e.D := by
    by_cases hq : e.D < qb
    · exact absurd (Or.inr hq) h0
    · omega
  subst hord
  by_cases hw : wb = false ∧ post = false
  · rw [if_pos hw]
    obtain ⟨h6, h7⟩ := hw
    subst h6 h7
    by_cases hc : size = 3 ∧ sg = false ∧ rs = 64 ∧ off.toNat ≤ qb ∧ 8 ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧
        (qb - off.toNat) % 8 = 0
    · rw [if_pos hc]
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
      subst c1 c2 c3
      have ha := frame_addr hp hg hb hqb c4
      have hA : (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))).toNat = e.S0 - (qb - off.toNat) :=
        toNat_ofNat_lt (by omega)
      rw [exec_ldr' tr s t n off _ ha (by rw [hA]; omega) (hgrd _ (by omega) (by omega))] at hx
      cases hx
      obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s t (loadExt 8 false 64 (readLE s.mem
        (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) 8))
      refine ⟨?_, gam_pc (gam_spLoad hp hg c5 c6 t f2 f3 f4 f5 (fun ht => ?_) (fun j hj => wX_rX_ne' s t j _ hj)) _⟩
      · show (s.wX t _).PC + 4 = _
        rw [f1]
        exact pc_four _ pc hpc
      · show (s.wX t _).rX t = _
        rw [rX_wX_same _ _ _ ht, loadExt_8']
    · rw [if_neg hc]
      obtain ⟨v, hv⟩ := exec_load_nowb hx
      have hre : RegEff (fun j => j = t) (Same s) s s' := by
        rw [hv]
        exact regEff_next (pre_wX (pre_refl s) rfl)
      exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff (a' := { a with regs := del a.regs t }) hG hp hg hre
        (fun v' hv' => absurd (congrFun hre.pre.mem v') hv') rfl (fun j k hk => look_del hk) rfl (fun h => h)⟩
  · rw [if_neg hw]
    by_cases hc : n = 31 ∧ size = 3 ∧ sg = false ∧ rs = 64 ∧ wb = true ∧ post = true ∧ off.toNat ≤ a.d ∧ 8 ≤ a.d ∧
        a.d % 8 = 0
    · rw [if_pos hc]
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hc
      subst c1 c2 c3 c4 c5 c6
      have hbase : s.rXSP 31 = BitVec.ofNat 64 (e.S0 - a.d) := by rw [rXSP_31 s hg.el hg.spsel, hg.sp]
      have hA : (BitVec.ofNat 64 (e.S0 - a.d)).toNat = e.S0 - a.d := toNat_ofNat_lt (by omega)
      rw [exec_ldrPost tr s t off _ hbase (by rw [hA]; omega) (hgrd _ (by omega) (by omega)), loadExt_8'] at hx
      cases hx
      obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - a.d)) 8))
      have g1 := gam_spLoad hp hg (q := a.d) c8 (Nat.le_refl _) t f2 f3 f4 f5
        (fun ht => rX_wX_same _ _ _ ht) (fun j hj => wX_rX_ne' s t j _ hj)
      have hsp2 : BitVec.ofNat 64 (e.S0 - a.d) + off = BitVec.ofNat 64 (e.S0 - (a.d - off.toNat)) :=
        ofNat_add_k off rfl c7 (by omega)
      rw [wXSP_31 (s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - a.d)) 8)))
        (BitVec.ofNat 64 (e.S0 - a.d) + off) (by rw [f4]; exact hg.el) (by rw [f4]; exact hg.spsel), hsp2]
      refine ⟨?_, gam_sp g1 (a.d - off.toNat) (slotsAbove a.slots (a.d - off.toNat)) (by omega)
        (fun o k hk => look_above hk) _⟩
      show (s.wX t _).PC + 4 = _
      rw [f1]
      exact pc_four _ pc hpc
    · rw [if_neg hc]
      exact True.intro

/-- **Soundness of the frame transfer**: `STP`. -/
theorem sound_framePrSt (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {pc size t t2 n qb : Nat} {sg : Bool} {off : BitVec 64} {wb post : Bool}
    (hb : baseQ a n = .some qb) (hx : exec false tr (.LDST_PAIR .STORE size sg t t2 n off wb post) s = .ok s')
    (hg : Gam e G keep m0 a s) (hpc : s.PC = BitVec.ofNat 64 pc)
    (hgwr : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .WRITE (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d) :
    NextS e G keep m0 pc a s s' (framePrSt e.D size sg t t2 n off wb post qb a) := by
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hal0 := hp.al
  unfold framePrSt
  by_cases hc0 : size = 3 ∧ sg = false ∧ qb ≤ e.D
  · rw [if_pos hc0]
    obtain ⟨c1, c2, hqb⟩ := hc0
    subst c1 c2
    by_cases hw : wb = false ∧ post = false
    · rw [if_pos hw]
      obtain ⟨h6, h7⟩ := hw
      subst h6 h7
      by_cases hc : off.toNat ≤ qb ∧ 16 ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧ (qb - off.toNat) % 8 = 0
      · rw [if_pos hc]
        obtain ⟨c1, c2, c3, c4⟩ := hc
        have ha := frame_addr hp hg hb hqb c1
        have hA : (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))).toNat = e.S0 - (qb - off.toNat) :=
          toNat_ofNat_lt (by omega)
        have hA2 : (BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8))).toNat = e.S0 - (qb - off.toNat - 8) :=
          toNat_ofNat_lt (by omega)
        have ha2 : BitVec.ofNat 64 (e.S0 - (qb - off.toNat)) + BitVec.ofNat 64 (2 ^ 3) =
            BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8)) := by
          rw [ofNat_add_ofNat]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [exec_stp tr s 3 t t2 n off _ _ ha ha2 (by rw [hA]; omega) (by rw [hA2]; omega)
          (hgwr _ (by omega) (by omega)) (hgwr _ (by omega) (by omega))] at hx
        cases hx
        refine ⟨pc_four _ pc hpc, ?_⟩
        have g1 := gam_spStore (s' := { s with mem := writeLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) (s.rX t).toNat 8 }) hG hp hg (by omega) c3 t rfl (fun _ => rfl) rfl rfl rfl
        refine gam_spStore (q := qb - off.toNat - 8) (s' := { s with mem := writeLE (writeLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) (storeVal s t (2 ^ 3)) (2 ^ 3)) (BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8))) (storeVal s t2 (2 ^ 3)) (2 ^ 3), PC := s.PC + 4 }) hG hp g1 (by omega) (by show qb - off.toNat - 8 ≤ a.d; omega) t2 rfl (fun _ => rfl) ?_ rfl rfl
        show writeLE (writeLE s.mem _ (storeVal s t (2 ^ 3)) (2 ^ 3)) _ (storeVal s t2 (2 ^ 3)) (2 ^ 3) = _
        rw [storeVal_8, storeVal_8]
        rfl
      · rw [if_neg hc]
        exact True.intro
    · rw [if_neg hw]
      by_cases hc : n = 31 ∧ wb = true ∧ post = false ∧ 0 < off.toNat ∧ a.d + (2 ^ 64 - off.toNat) ≤ e.D ∧
          (a.d + (2 ^ 64 - off.toNat)) % 8 = 0 ∧ 16 ≤ a.d + (2 ^ 64 - off.toNat)
      · rw [if_pos hc]
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
        subst c1 c2 c3
        have hoff := off.isLt
        have ha := push_addr hp hg c5
        have hA : (BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat)))).toNat =
            e.S0 - (a.d + (2 ^ 64 - off.toNat)) := toNat_ofNat_lt (by omega)
        have hA2 : (BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat) - 8))).toNat =
            e.S0 - (a.d + (2 ^ 64 - off.toNat) - 8) := toNat_ofNat_lt (by omega)
        have ha2 : BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat))) + BitVec.ofNat 64 8 =
            BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat) - 8)) := by
          rw [ofNat_add_ofNat]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [exec_stpPre tr s t t2 off _ _ hg.el hg.spsel ha ha2 (by rw [hA]; omega) (by rw [hA2]; omega)
          (hgwr _ (by omega) (by omega)) (hgwr _ (by omega) (by omega))] at hx
        cases hx
        have g1 := gam_push hg (d' := a.d + (2 ^ 64 - off.toNat)) (by omega) c5 (s.PC + 4)
        have g2 := gam_spStore (q := a.d + (2 ^ 64 - off.toNat)) (s' := { s with SP_EL1 := BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat))), PC := s.PC + 4, mem := writeLE s.mem (BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat)))) (s.rX t).toNat 8 }) hG hp g1 (by omega) (Nat.le_refl _) t rfl (fun _ => rfl) rfl rfl rfl
        refine ⟨pc_four _ pc hpc, gam_spStore (q := a.d + (2 ^ 64 - off.toNat) - 8) (s' := { s with mem := writeLE (writeLE s.mem (BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat)))) (storeVal s t 8) 8) (BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat) - 8))) (storeVal s t2 8) 8, SP_EL1 := BitVec.ofNat 64 (e.S0 - (a.d + (2 ^ 64 - off.toNat))), PC := s.PC + 4 }) hG hp g2 (by omega) (by show a.d + (2 ^ 64 - off.toNat) - 8 ≤ a.d + (2 ^ 64 - off.toNat); omega)
          t2 rfl (fun _ => rfl) ?_ rfl rfl⟩
        show writeLE (writeLE s.mem _ (storeVal s t 8) 8) _ (storeVal s t2 8) 8 = _
        rw [storeVal_8, storeVal_8]
        rfl
      · rw [if_neg hc]
        exact True.intro
  · rw [if_neg hc0]
    exact True.intro

/-- **Soundness of the frame transfer**: `LDP`. -/
theorem sound_framePrLd (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {pc size t t2 n qb : Nat} {sg : Bool} {off : BitVec 64} {wb post : Bool}
    (hb : baseQ a n = .some qb) (hx : exec false tr (.LDST_PAIR .LOAD size sg t t2 n off wb post) s = .ok s')
    (hg : Gam e G keep m0 a s) (hpc : s.PC = BitVec.ofNat 64 pc)
    (hgrd : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .READ (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d) :
    NextS e G keep m0 pc a s s' (framePrLd e.D size sg t t2 n off wb post qb a) := by
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hal0 := hp.al
  unfold framePrLd
  by_cases hc0 : size = 3 ∧ sg = false ∧ qb ≤ e.D
  · rw [if_pos hc0]
    obtain ⟨c1, c2, hqb⟩ := hc0
    subst c1 c2
    by_cases hw : wb = false ∧ post = false
    · rw [if_pos hw]
      obtain ⟨h6, h7⟩ := hw
      subst h6 h7
      by_cases hc : off.toNat ≤ qb ∧ 16 ≤ qb - off.toNat ∧ qb - off.toNat ≤ a.d ∧ (qb - off.toNat) % 8 = 0
      · rw [if_pos hc]
        obtain ⟨c1, c2, c3, c4⟩ := hc
        have ha := frame_addr hp hg hb hqb c1
        have hA : (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))).toNat = e.S0 - (qb - off.toNat) :=
          toNat_ofNat_lt (by omega)
        have hA2 : (BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8))).toNat = e.S0 - (qb - off.toNat - 8) :=
          toNat_ofNat_lt (by omega)
        have ha2 : BitVec.ofNat 64 (e.S0 - (qb - off.toNat)) + BitVec.ofNat 64 (2 ^ 3) =
            BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8)) := by
          rw [ofNat_add_ofNat]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [exec_ldp tr s 3 t t2 n off _ _ ha ha2 (by rw [hA]; omega) (by rw [hA2]; omega)
          (hgrd _ (by omega) (by omega)) (hgrd _ (by omega) (by omega))] at hx
        cases hx
        have v1e : loadExt (2 ^ 3) false (if 3 == 3 then 64 else 32)
            (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) (2 ^ 3)) =
            BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) 8) := loadExt_8' _
        have v2e : loadExt (2 ^ 3) false (if 3 == 3 then 64 else 32)
            (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8))) (2 ^ 3)) =
            BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8))) 8) := loadExt_8' _
        rw [v1e, v2e]
        obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s t
          (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) 8))
        have g1 := gam_spLoad (s' := s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) 8))) hp hg (by omega) c3 t f2 f3 f4 f5 (fun ht => rX_wX_same _ _ _ ht) (fun j hj => wX_rX_ne' s t j _ hj)
        obtain ⟨g1', g2', g3', g4', g5'⟩ := wX_fields
          (s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat))) 8)))
          t2 (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (qb - off.toNat - 8))) 8))
        refine ⟨?_, ?_⟩
        · show ((s.wX t _).wX t2 _).PC + 4 = _
          rw [g1', f1]
          exact pc_four _ pc hpc
        · refine gam_pc (gam_spLoad hp g1 (by omega) (by show qb - off.toNat - 8 ≤ a.d; omega) t2 g2' g3' g4' g5'
            (fun ht => ?_) (fun j hj => wX_rX_ne' _ t2 j _ hj)) _
          show ((s.wX t _).wX t2 _).rX t2 = _
          rw [rX_wX_same _ _ _ ht, f3]
      · rw [if_neg hc]
        exact True.intro
    · rw [if_neg hw]
      by_cases hc : n = 31 ∧ wb = true ∧ post = true ∧ off.toNat ≤ a.d ∧ 16 ≤ a.d ∧ a.d % 8 = 0
      · rw [if_pos hc]
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
        subst c1 c2 c3
        have hbase : s.rXSP 31 = BitVec.ofNat 64 (e.S0 - a.d) := by rw [rXSP_31 s hg.el hg.spsel, hg.sp]
        have hA : (BitVec.ofNat 64 (e.S0 - a.d)).toNat = e.S0 - a.d := toNat_ofNat_lt (by omega)
        have hA2 : (BitVec.ofNat 64 (e.S0 - (a.d - 8))).toNat = e.S0 - (a.d - 8) := toNat_ofNat_lt (by omega)
        have ha2 : BitVec.ofNat 64 (e.S0 - a.d) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (e.S0 - (a.d - 8)) := by
          rw [ofNat_add_ofNat]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [exec_ldpPost tr s t t2 off _ _ hbase ha2 (by rw [hA]; omega) (by rw [hA2]; omega)
          (hgrd _ (by omega) (by omega)) (hgrd _ (by omega) (by omega)), loadExt_8', loadExt_8'] at hx
        cases hx
        obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - a.d)) 8))
        have g1 := gam_spLoad (s' := s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - a.d)) 8))) hp hg (q := a.d) (by omega) (Nat.le_refl _) t f2 f3 f4 f5 (fun ht => rX_wX_same _ _ _ ht) (fun j hj => wX_rX_ne' s t j _ hj)
        obtain ⟨g1', g2', g3', g4', g5'⟩ := wX_fields
          (s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - a.d)) 8)))
          t2 (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (a.d - 8))) 8))
        have g2 := gam_spLoad hp g1 (q := a.d - 8) (by omega) (by show a.d - 8 ≤ a.d; omega) t2 g2' g3' g4' g5'
          (fun ht => by rw [rX_wX_same _ _ _ ht, f3]) (fun j hj => wX_rX_ne' _ t2 j _ hj)
        have hsp2 : BitVec.ofNat 64 (e.S0 - a.d) + off = BitVec.ofNat 64 (e.S0 - (a.d - off.toNat)) :=
          ofNat_add_k off rfl c4 (by omega)
        rw [wXSP_31 ((s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - a.d)) 8))).wX t2 (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (a.d - 8))) 8))) (BitVec.ofNat 64 (e.S0 - a.d) + off) (by rw [g4', f4]; exact hg.el) (by rw [g4', f4]; exact hg.spsel), hsp2]
        refine ⟨?_, gam_sp g2 (a.d - off.toNat) (slotsAbove a.slots (a.d - off.toNat)) (by omega)
          (fun o k hk => look_above hk) _⟩
        show ((s.wX t _).wX t2 _).PC + 4 = _
        rw [g1', f1]
        exact pc_four _ pc hpc
      · rw [if_neg hc]
        exact True.intro
  · rw [if_neg hc0]
    exact True.intro

/-- **Soundness of the frame transfer.** -/
theorem sound_frame (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {pc : Nat} {i : Instr} {r : TF} (hfr : frameTF e.D i a = .some r) (hx : exec false tr i s = .ok s')
    (hg : Gam e G keep m0 a s) (hpc : s.PC = BitVec.ofNat 64 pc)
    (hgrd : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .READ (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d)
    (hgwr : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .WRITE (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d) :
    NextS e G keep m0 pc a s s' r := by
  cases i with
  | LDST op size sg rs t n am ord =>
    have hfr' : (match baseQ a n with
      | .some qb => Option.some (frameLd e.D op size sg rs t n am ord qb a)
      | .none => Option.none) = Option.some r := hfr
    cases hb : baseQ a n with
    | none => rw [hb] at hfr'; cases hfr'
    | some qb =>
      rw [hb] at hfr'
      have hr : frameLd e.D op size sg rs t n am ord qb a = r := Option.some.inj hfr'
      subst hr
      cases am with
      | reg m ex sh => exact True.intro
      | imm off wb post =>
        cases op with
        | STORE => exact sound_frameSt hG hp hb hx hg hpc hgwr
        | LOAD => exact sound_frameLoad hG hp hb hx hg hpc hgrd
  | LDST_PAIR op size sg t t2 n off wb post =>
    have hfr' : (match baseQ a n with
      | .some qb => Option.some (framePr e.D op size sg t t2 n off wb post qb a)
      | .none => Option.none) = Option.some r := hfr
    cases hb : baseQ a n with
    | none => rw [hb] at hfr'; cases hfr'
    | some qb =>
      rw [hb] at hfr'
      have hr : framePr e.D op size sg t t2 n off wb post qb a = r := Option.some.inj hfr'
      subst hr
      cases op with
      | STORE => exact sound_framePrSt hG hp hb hx hg hpc hgwr
      | LOAD => exact sound_framePrLd hG hp hb hx hg hpc hgrd
  | _ => cases hfr

end

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)}

/-- **The other instructions**: `SP` adjustments, branches, calls, `RET`
and the instructions that always raise an exception. -/
theorem sound_O (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {pc : Nat} (i : Instr) (hx : exec false tr i s = .ok s') (hg : Gam e G keep m0 a s)
    (hpc : s.PC = BitVec.ofNat 64 pc) (hA2 : TtbrSafe G i s')
    (hgrd : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .READ (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d)
    (hgwr : ∀ a, e.S0 - e.D ≤ a → a < e.S0 → ∃ d, tr .WRITE (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d) :
    NextS e G keep m0 pc a s s' (tfO e.D pc i a) := by
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  cases i with
  | ADD_SUB_IMM sf sub S d n imm =>
    show NextS e G keep m0 pc a s s' (if sf = true ∧ S = false ∧ d = 31 ∧ n = 31 then
      (if sub = true then (if a.d + imm.toNat ≤ e.D then .next { a with d := a.d + imm.toNat } else .bad)
       else (if imm.toNat ≤ a.d then
          .next { a with d := a.d - imm.toNat, slots := slotsAbove a.slots (a.d - imm.toNat) } else .bad))
      else .bad)
    by_cases hc : sf = true ∧ S = false ∧ d = 31 ∧ n = 31
    · rw [if_pos hc]
      obtain ⟨h1, h2, h3, h4⟩ := hc
      subst h1 h2 h3 h4
      cases sub with
      | true =>
        rw [if_pos rfl]
        by_cases hD : a.d + imm.toNat ≤ e.D
        · rw [if_pos hD]
          rw [exec_subSP tr s imm hg.el hg.spsel] at hx
          cases hx
          refine ⟨pc_four _ pc hpc, ?_⟩
          have e1 : s.SP_EL1 - imm = BitVec.ofNat 64 (e.S0 - (a.d + imm.toNat)) := by
            rw [hg.sp, ← BitVec.ofNat_toNat imm, sub_ofNat_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega),
              toNat_ofNat_lt (by omega), BitVec.ofNat_toNat]
            exact congrArg (BitVec.ofNat 64) (by omega)
          have hgam := gam_sp hg (a.d + imm.toNat) a.slots hD (fun o k hk => ⟨by have := (hg.slots o k hk).2.1; omega, hk⟩)
            (s.PC + 4)
          rw [← e1] at hgam
          exact hgam
        · rw [if_neg hD]
          exact True.intro
      | false =>
        rw [if_neg Bool.false_ne_true]
        by_cases hD : imm.toNat ≤ a.d
        · rw [if_pos hD]
          rw [exec_addSP tr s imm hg.el hg.spsel] at hx
          cases hx
          refine ⟨pc_four _ pc hpc, ?_⟩
          have e1 : s.SP_EL1 + imm = BitVec.ofNat 64 (e.S0 - (a.d - imm.toNat)) := by
            rw [hg.sp, ← BitVec.ofNat_toNat imm, ofNat_add_ofNat, BitVec.ofNat_toNat]
            exact congrArg (BitVec.ofNat 64) (by omega)
          have hgam := gam_sp hg (a.d - imm.toNat) (slotsAbove a.slots (a.d - imm.toNat)) (by omega)
            (fun o k hk => look_above hk) (s.PC + 4)
          rw [← e1] at hgam
          exact hgam
        · rw [if_neg hD]
          exact True.intro
    · rw [if_neg hc]
      exact True.intro
  | LDST => exact True.intro
  | LDST_PAIR => exact True.intro
  | B link off =>
    show NextS e G keep m0 pc a s s' (if link = true then .call (.some ((pc + off.toNat) % 2 ^ 64))
      else .br ((pc + off.toNat) % 2 ^ 64))
    cases link with
    | true =>
      rw [if_pos rfl]
      have hx' : exec false tr (.B true off) s = .ok { s.wX 30 (s.PC + 4) with PC := s.PC + off } := rfl
      rw [hx'] at hx
      cases hx
      obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s 30 (s.PC + 4)
      refine ⟨pc_off _ pc off hpc, ?_, f2, fun j hj => wX_rX_ne' s 30 j _ hj, f3, f4, f5⟩
      show (s.wX 30 (s.PC + 4)).rX 30 = _
      rw [rX_wX_same _ _ _ (by decide)]
      exact pc_four _ pc hpc
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hx' : exec false tr (.B false off) s = .ok { s with PC := s.PC + off } := rfl
      rw [hx'] at hx
      cases hx
      exact ⟨pc_off _ pc off hpc, gam_pc hg _⟩
  | B_COND c off =>
    show NextS e G keep m0 pc a s s' (.cbr ((pc + off.toNat) % 2 ^ 64))
    have hx' : exec false tr (.B_COND c off) s = .ok (if condHolds c s then { s with PC := s.PC + off } else s.next) := rfl
    rw [hx'] at hx
    cases hx
    by_cases hc : condHolds c s = true
    · rw [if_pos hc]
      exact ⟨Or.inl (pc_off _ pc off hpc), gam_pc hg _⟩
    · rw [if_neg hc]
      exact ⟨Or.inr (pc_four _ pc hpc), gam_pc hg _⟩
  | CBZ sf nz t off =>
    show NextS e G keep m0 pc a s s' (.cbr ((pc + off.toNat) % 2 ^ 64))
    have hx' : exec false tr (.CBZ sf nz t off) s =
        .ok (if (((trunc sf (s.rX t)).toNat == 0) != nz) = true then { s with PC := s.PC + off } else s.next) := rfl
    rw [hx'] at hx
    cases hx
    by_cases hc : (((trunc sf (s.rX t)).toNat == 0) != nz) = true
    · rw [if_pos hc]
      exact ⟨Or.inl (pc_off _ pc off hpc), gam_pc hg _⟩
    · rw [if_neg hc]
      exact ⟨Or.inr (pc_four _ pc hpc), gam_pc hg _⟩
  | TBZ b nz t off =>
    show NextS e G keep m0 pc a s s' (.cbr ((pc + off.toNat) % 2 ^ 64))
    have hx' : exec false tr (.TBZ b nz t off) s =
        .ok (if (bit (s.rX t) b == nz) = true then { s with PC := s.PC + off } else s.next) := rfl
    rw [hx'] at hx
    cases hx
    by_cases hc : (bit (s.rX t) b == nz) = true
    · rw [if_pos hc]
      exact ⟨Or.inl (pc_off _ pc off hpc), gam_pc hg _⟩
    · rw [if_neg hc]
      exact ⟨Or.inr (pc_four _ pc hpc), gam_pc hg _⟩
  | BRANCH_REG k n =>
    cases k with
    | RET =>
      show NextS e G keep m0 pc a s s' (if n = 30 then .ret else .bad)
      by_cases hn : n = 30
      · rw [if_pos hn]
        subst hn
        rw [exec_ret tr s] at hx
        cases hx
        exact ⟨rfl, gam_pc hg _⟩
      · rw [if_neg hn]
        exact True.intro
    | BR => exact True.intro
    | BLR =>
      have hx' : exec false tr (.BRANCH_REG .BLR n) s = .ok { s.wX 30 (s.PC + 4) with PC := s.rX n } := rfl
      rw [hx'] at hx
      cases hx
      obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s 30 (s.PC + 4)
      refine ⟨True.intro, ?_, f2, fun j hj => wX_rX_ne' s 30 j _ hj, f3, f4, f5⟩
      show (s.wX 30 (s.PC + 4)).rX 30 = _
      rw [rX_wX_same _ _ _ (by decide)]
      exact pc_four _ pc hpc
  | SVC imm => cases hx
  | BRK imm => cases hx
  | UNDEFINED => cases hx
  | ADD_SUB_SHIFT => exact True.intro
  | ADD_SUB_EXT => exact True.intro
  | ADC_SBC => exact True.intro
  | LOGICAL_IMM => exact True.intro
  | LOGICAL_SHIFT => exact True.intro
  | MOVE_WIDE => exact True.intro
  | BITFIELD => exact True.intro
  | EXTR => exact True.intro
  | SHIFTV => exact True.intro
  | RBIT => exact True.intro
  | REV => exact True.intro
  | CLZ => exact True.intro
  | CLS => exact True.intro
  | DIV => exact True.intro
  | MADD_MSUB => exact True.intro
  | MADDL => exact True.intro
  | MULH => exact True.intro
  | CSEL => exact True.intro
  | CCMP => exact True.intro
  | LDR_LIT => exact True.intro
  | LDXR => exact True.intro
  | STXR => exact True.intro
  | ADR => exact True.intro
  | NOP => exact True.intro
  | WFX => exact True.intro
  | CLREX => exact True.intro
  | MRS => exact True.intro
  | MSR_REG key t =>
    show NextS e G keep m0 pc a s s' (if key = sreg 3 0 2 0 0 then .next a else .bad)
    by_cases hk : key = sreg 3 0 2 0 0
    · rw [if_pos hk]
      subst hk
      have hx' : exec false tr (.MSR_REG (sreg 3 0 2 0 0) t) s =
          .ok ({ s with sys := { s.sys with TTBR0_EL1 := s.rX t } } : State).next := by
        unfold exec sysGate
        rw [hg.el]
      rw [hx'] at hx
      cases hx
      exact ⟨pc_four _ pc hpc, ⟨hg.sp, hg.dle, hg.regs, hg.slots, hg.el, hg.spsel, hg.il, hA2 t rfl, hg.keep, hg.tp, hg.cur⟩⟩
    · rw [if_neg hk]
      exact True.intro
  | MSR_IMM => exact True.intro
  | ERET => exact True.intro
  | TLBI => exact True.intro

end

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)}

theorem execSimd_ok {tr : Translator} {j : SimdOp} {x x' : XState} (h : execSimd tr j x = .ok x') :
    match j with
    | .ldstQ load _ _ _ => if load = true then x'.core = x.core.next else ∃ s1 : State, s1 = { x.core with mem := s1.mem } ∧
        x'.core = s1.next
    | .dupD _ _ _ => x'.core = x.core.next
    | .dpairWb load _ _ n off _ => if load = true then x'.core = (x.core.wXSP n (x.core.rXSP n + off)).next else
        ∃ s2 : State, s2 = { x.core with mem := s2.mem } ∧ x'.core = (s2.wXSP n (x.core.rXSP n + off)).next := by
  cases j with
  | ldstQ load t n off =>
    cases load
    · have h2 : ((memWrite tr x.core (x.core.rXSP n + off) 16 (x.rQ t).toNat false).bind fun s1 =>
          Res.ok ({ core := s1.next, V := x.V } : XState)) = .ok x' := h
      cases e1 : memWrite tr x.core (x.core.rXSP n + off) 16 (x.rQ t).toNat false with
      | exc e => rw [e1] at h2; cases h2
      | ok s1 =>
        rw [e1] at h2
        injection h2 with h3
        have hs := memWrite_shape tr x.core (x.core.rXSP n + off) 16 (x.rQ t).toNat false
        rw [e1] at hs
        exact ⟨s1, hs, by rw [← h3]⟩
    · have h2 : ((memRead tr x.core (x.core.rXSP n + off) 16 false).bind fun v =>
          Res.ok ({ core := x.core.next, V := (x.wQ t (BitVec.ofNat 128 v)).V } : XState)) = .ok x' := h
      cases e1 : memRead tr x.core (x.core.rXSP n + off) 16 false with
      | exc e => rw [e1] at h2; cases h2
      | ok v =>
        rw [e1] at h2
        injection h2 with h3
        show x'.core = x.core.next
        rw [← h3]
  | dupD d n idx =>
    injection h with h3
    show x'.core = x.core.next
    rw [← h3]
  | dpairWb load t t2 n off post =>
    cases load
    · have h2 : ((memWrite tr x.core (if post then x.core.rXSP n else x.core.rXSP n + off) 8 (x.rD t).toNat false).bind
          fun s1 => (memWrite tr s1 ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8
            (x.rD t2).toNat false).bind fun s2 =>
              Res.ok ({ core := (s2.wXSP n (x.core.rXSP n + off)).next, V := x.V } : XState)) = .ok x' := h
      cases e1 : memWrite tr x.core (if post then x.core.rXSP n else x.core.rXSP n + off) 8 (x.rD t).toNat false with
      | exc e => rw [e1] at h2; cases h2
      | ok s1 =>
        rw [e1] at h2
        have h2b : (memWrite tr s1 ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8
            (x.rD t2).toNat false).bind (fun s2 =>
              Res.ok ({ core := (s2.wXSP n (x.core.rXSP n + off)).next, V := x.V } : XState)) = .ok x' := h2
        have hs1 := memWrite_shape tr x.core (if post then x.core.rXSP n else x.core.rXSP n + off) 8 (x.rD t).toNat false
        rw [e1] at hs1
        cases e2 : memWrite tr s1 ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8
            (x.rD t2).toNat false with
        | exc e => rw [e2] at h2b; cases h2b
        | ok s2 =>
          rw [e2] at h2b
          injection h2b with h3
          have hs2 := memWrite_shape tr s1 ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8)
            8 (x.rD t2).toNat false
          rw [e2] at hs2
          have hs1' : s1 = { x.core with mem := s1.mem } := hs1
          have hs2' : s2 = { s1 with mem := s2.mem } := hs2
          refine ⟨s2, ?_, by rw [← h3]⟩
          rw [hs2', hs1']
    · have h2 : ((memRead tr x.core (if post then x.core.rXSP n else x.core.rXSP n + off) 8 false).bind fun v1 =>
          (memRead tr x.core ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8 false).bind
            fun v2 => Res.ok ({ core := (x.core.wXSP n (x.core.rXSP n + off)).next,
              V := ((x.wD t (BitVec.ofNat 64 v1)).wD t2 (BitVec.ofNat 64 v2)).V } : XState)) = .ok x' := h
      cases e1 : memRead tr x.core (if post then x.core.rXSP n else x.core.rXSP n + off) 8 false with
      | exc e => rw [e1] at h2; cases h2
      | ok v1 =>
        rw [e1] at h2
        have h2b : (memRead tr x.core ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8
            false).bind (fun v2 => Res.ok ({ core := (x.core.wXSP n (x.core.rXSP n + off)).next,
              V := ((x.wD t (BitVec.ofNat 64 v1)).wD t2 (BitVec.ofNat 64 v2)).V } : XState)) = .ok x' := h2
        cases e2 : memRead tr x.core ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8
            false with
        | exc e => rw [e2] at h2b; cases h2b
        | ok v2 =>
          rw [e2] at h2b
          injection h2b with h3
          show x'.core = (x.core.wXSP n (x.core.rXSP n + off)).next
          rw [← h3]

/-- **An instruction of the second SIMD&FP extension** keeps every fact
of the abstract state but those about the written-back base, given A1 for
a store. -/
theorem sound_simd (hG : GOk e prot G B ws) (hp : Prot e prot keep) {a : AS} {x x' : XState} {pc : Nat}
    {a1 : Bool} {w : BitVec 32} {j : SimdOp} (hg : Gam e G keep m0 a x.core) (hpc : x.core.PC = BitVec.ofNat 64 pc)
    (hf : fetch (translate x.core) x.core = .ok w) (hfp : decodeFpPair w = .none) (hsd : decodeSimd w = .some j)
    (hx : xstep x = .normal x') (hsafe : a1 = true → StoreSafe prot x.core x'.core) :
    NextS e G keep m0 pc a x.core x'.core (tfS a1 j a) := by
  rw [xstep_simd_word x w j hf hfp hsd, hg.il] at hx
  have hx' : (match execSimd (translate x.core) j x with
    | .ok x' => XStepResult.normal x'
    | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = .normal x' := hx
  cases he : execSimd (translate x.core) j x with
  | exc e1 => rw [he] at hx'; cases hx'
  | ok x1 =>
    rw [he] at hx'
    injection hx' with hx1
    subst hx1
    have hok := execSimd_ok he
    have r0 := pre_refl (wr := fun _ => False) x.core
    cases j with
    | ldstQ load t n off =>
      cases load
      · show NextS e G keep m0 pc a x.core x1.core (if false = true then .next a else
          if a1 = true ∧ n < 31 then .next a else .bad)
        rw [if_neg Bool.false_ne_true]
        by_cases hc : a1 = true ∧ n < 31
        · rw [if_pos hc]
          have hok' : ∃ s1 : State, s1 = { x.core with mem := s1.mem } ∧ x1.core = s1.next := hok
          obtain ⟨s1, hs1, hc1⟩ := hok'
          have hre : RegEff (fun _ => False) (fun _ => True) x.core x1.core := by
            rw [hc1]
            refine regEff_next ?_
            rw [hs1]
            exact pre_mem (pre_any x.core) True.intro
          exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff hG hp hg hre (hsafe hc.1) rfl
            (fun _ _ hk => ⟨fun h => h, hk⟩) rfl (fun h => h)⟩
        · rw [if_neg hc]
          exact True.intro
      · show NextS e G keep m0 pc a x.core x1.core (if true = true then .next a else _)
        rw [if_pos rfl]
        have hok' : x1.core = x.core.next := hok
        have hre : RegEff (fun _ => False) (Same x.core) x.core x1.core := by
          rw [hok']
          exact regEff_next r0
        exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff hG hp hg hre
          (fun v hv => absurd (congrFun hre.pre.mem v) hv) rfl (fun _ _ hk => ⟨fun h => h, hk⟩) rfl (fun h => h)⟩
    | dupD d n idx =>
      show NextS e G keep m0 pc a x.core x1.core (.next a)
      have hok' : x1.core = x.core.next := hok
      have hre : RegEff (fun _ => False) (Same x.core) x.core x1.core := by
        rw [hok']
        exact regEff_next r0
      exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff hG hp hg hre
        (fun v hv => absurd (congrFun hre.pre.mem v) hv) rfl (fun _ _ hk => ⟨fun h => h, hk⟩) rfl (fun h => h)⟩
    | dpairWb load t t2 n off post =>
      show NextS e G keep m0 pc a x.core x1.core
        (if n < 31 ∧ (load = true ∨ a1 = true) then .next { a with regs := del a.regs n } else .bad)
      by_cases hc : n < 31 ∧ (load = true ∨ a1 = true)
      · rw [if_pos hc]
        have hreg : ∀ j k, look (del a.regs n) j = .some k → ¬ (j = n) ∧ look a.regs j = .some k :=
          fun j k hk => look_del hk
        cases load
        · have hok' : ∃ s2 : State, s2 = { x.core with mem := s2.mem } ∧
              x1.core = (s2.wXSP n (x.core.rXSP n + off)).next := hok
          obtain ⟨s2, hs2, hc2⟩ := hok'
          have ha1 : a1 = true := by
            rcases hc.2 with h | h
            · cases h
            · exact h
          have hre : RegEff (fun j => j = n) (fun _ => True) x.core x1.core := by
            rw [hc2]
            refine regEff_next (pre_wXSP ?_ rfl hc.1)
            rw [hs2]
            exact pre_mem (pre_any x.core) True.intro
          exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff (a' := { a with regs := del a.regs n }) hG hp hg hre
            (hsafe ha1) rfl hreg rfl (fun h => h)⟩
        · have hok' : x1.core = (x.core.wXSP n (x.core.rXSP n + off)).next := hok
          have hre : RegEff (fun j => j = n) (Same x.core) x.core x1.core := by
            rw [hok']
            exact regEff_next (pre_wXSP (pre_refl _) rfl hc.1)
          exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff (a' := { a with regs := del a.regs n }) hG hp hg hre
            (fun v hv => absurd (congrFun hre.pre.mem v) hv) rfl hreg rfl (fun h => h)⟩
      · rw [if_neg hc]
        exact True.intro

theorem execFpPair_ok {tr : Translator} {i : FpPair} {x x' : XState} (h : execFpPair tr i x = .ok x') :
    if i.load = true then x'.core = x.core.next else
      ∃ s2 : State, s2 = { x.core with mem := s2.mem } ∧ x'.core = s2.next := by
  have gen : ∀ (b : Nat) (v1 v2 : Nat) (f : Nat → Nat → XState),
      (if i.load = true then
        (memRead tr x.core (x.core.rXSP i.n + i.off) b false).bind fun u1 =>
        (memRead tr x.core (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b false).bind fun u2 =>
          Res.ok ({ core := x.core.next, V := (f u1 u2).V } : XState)
      else
        (memWrite tr x.core (x.core.rXSP i.n + i.off) b v1 false).bind fun s1 =>
        (memWrite tr s1 (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b v2 false).bind fun s2 =>
          Res.ok ({ core := s2.next, V := x.V } : XState)) = .ok x' →
      if i.load = true then x'.core = x.core.next else
        ∃ s2 : State, s2 = { x.core with mem := s2.mem } ∧ x'.core = s2.next := by
    intro b v1 v2 f hh
    cases hl : i.load
    · rw [hl] at hh
      have hh' : ((memWrite tr x.core (x.core.rXSP i.n + i.off) b v1 false).bind fun s1 =>
          (memWrite tr s1 (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b v2 false).bind fun s2 =>
            Res.ok ({ core := s2.next, V := x.V } : XState)) = .ok x' := hh
      cases e1 : memWrite tr x.core (x.core.rXSP i.n + i.off) b v1 false with
      | exc e => rw [e1] at hh'; cases hh'
      | ok s1 =>
        rw [e1] at hh'
        have h2b : (memWrite tr s1 (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b v2 false).bind (fun s2 =>
            Res.ok ({ core := s2.next, V := x.V } : XState)) = .ok x' := hh'
        have hs1 := memWrite_shape tr x.core (x.core.rXSP i.n + i.off) b v1 false
        rw [e1] at hs1
        cases e2 : memWrite tr s1 (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b v2 false with
        | exc e => rw [e2] at h2b; cases h2b
        | ok s2 =>
          rw [e2] at h2b
          injection h2b with h3
          have hs2 := memWrite_shape tr s1 (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b v2 false
          rw [e2] at hs2
          have hs1' : s1 = { x.core with mem := s1.mem } := hs1
          have hs2' : s2 = { s1 with mem := s2.mem } := hs2
          show ∃ s2 : State, s2 = { x.core with mem := s2.mem } ∧ x'.core = s2.next
          refine ⟨s2, ?_, by rw [← h3]⟩
          rw [hs2', hs1']
    · rw [hl] at hh
      have hh' : ((memRead tr x.core (x.core.rXSP i.n + i.off) b false).bind fun u1 =>
          (memRead tr x.core (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b false).bind fun u2 =>
            Res.ok ({ core := x.core.next, V := (f u1 u2).V } : XState)) = .ok x' := hh
      cases e1 : memRead tr x.core (x.core.rXSP i.n + i.off) b false with
      | exc e => rw [e1] at hh'; cases hh'
      | ok u1 =>
        rw [e1] at hh'
        have h2b : (memRead tr x.core (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b false).bind (fun u2 =>
            Res.ok ({ core := x.core.next, V := (f u1 u2).V } : XState)) = .ok x' := hh'
        cases e2 : memRead tr x.core (x.core.rXSP i.n + i.off + BitVec.ofNat 64 b) b false with
        | exc e => rw [e2] at h2b; cases h2b
        | ok u2 =>
          rw [e2] at h2b
          injection h2b with h3
          show x'.core = x.core.next
          rw [← h3]
  unfold execFpPair at h
  cases hq : i.q
  · rw [hq] at h
    have h1 : execDPair tr i x = .ok x' := h
    unfold execDPair at h1
    exact gen 8 (x.rD i.t).toNat (x.rD i.t2).toNat
      (fun u1 u2 => (x.wD i.t (BitVec.ofNat 64 u1)).wD i.t2 (BitVec.ofNat 64 u2)) h1
  · rw [hq] at h
    have h1 : execQPair tr i x = .ok x' := h
    unfold execQPair at h1
    exact gen 16 (x.rQ i.t).toNat (x.rQ i.t2).toNat
      (fun u1 u2 => (x.wQ i.t (BitVec.ofNat 128 u1)).wQ i.t2 (BitVec.ofNat 128 u2)) h1

/-- **A SIMD&FP pair of the first extension** keeps every fact of the
abstract state, given A1 for a store. -/
theorem sound_fp (hG : GOk e prot G B ws) (hp : Prot e prot keep) {a : AS} {x x' : XState} {pc : Nat}
    {a1 : Bool} {w : BitVec 32} {i : FpPair} (hg : Gam e G keep m0 a x.core) (hpc : x.core.PC = BitVec.ofNat 64 pc)
    (hf : fetch (translate x.core) x.core = .ok w) (hfp : decodeFpPair w = .some i)
    (hx : xstep x = .normal x') (hsafe : a1 = true → StoreSafe prot x.core x'.core) :
    NextS e G keep m0 pc a x.core x'.core (tfP a1 i a) := by
  rw [xstep_fp_word x w i hf hfp, hg.il] at hx
  have hx' : (match execFpPair (translate x.core) i x with
    | .ok x' => XStepResult.normal x'
    | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = .normal x' := hx
  cases he : execFpPair (translate x.core) i x with
  | exc e1 => rw [he] at hx'; cases hx'
  | ok x1 =>
    rw [he] at hx'
    injection hx' with hx1
    subst hx1
    have hok := execFpPair_ok he
    unfold tfP
    cases hl : i.load
    · rw [hl] at hok
      rw [if_neg Bool.false_ne_true]
      by_cases hc : a1 = true ∧ i.n < 31
      · rw [if_pos hc]
        have hok' : ∃ s2 : State, s2 = { x.core with mem := s2.mem } ∧ x1.core = s2.next := hok
        obtain ⟨s2, hs2, hc2⟩ := hok'
        have hre : RegEff (fun _ => False) (fun _ => True) x.core x1.core := by
          rw [hc2]
          refine regEff_next ?_
          rw [hs2]
          exact pre_mem (pre_any x.core) True.intro
        exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff hG hp hg hre (hsafe hc.1) rfl
          (fun _ _ hk => ⟨fun h => h, hk⟩) rfl (fun h => h)⟩
      · rw [if_neg hc]
        exact True.intro
    · rw [hl] at hok
      rw [if_pos rfl]
      have hok' : x1.core = x.core.next := hok
      have hre : RegEff (fun _ => False) (Same x.core) x.core x1.core := by
        rw [hok']
        exact regEff_next (pre_refl _)
      exact ⟨by rw [hre.pc]; exact pc_four _ pc hpc, gam_regEff hG hp hg hre
        (fun v hv => absurd (congrFun hre.pre.mem v) hv) rfl (fun _ _ hk => ⟨fun h => h, hk⟩) rfl (fun h => h)⟩

/-- **Soundness of the transfer**: a normal step of the model from a state
the abstract state `a` describes, at `pc`, executing the word `w`,
satisfies what `tfW` says (given A1 for the step). -/
theorem tf_sound (hG : GOk e prot G B ws) (hp : Prot e prot keep) {a : AS} {x x' : XState} {pc : Nat}
    {a1 : Bool} {w : BitVec 32} (hg : Gam e G keep m0 a x.core) (hpc : x.core.PC = BitVec.ofNat 64 pc)
    (hf : fetch (translate x.core) x.core = .ok w) (hx : xstep x = .normal x')
    (hsafe : a1 = true → StoreSafe prot x.core x'.core) (hA2 : TtbrSafe G (decode w) x'.core) :
    NextS e G keep m0 pc a x.core x'.core (tfW e.D pc a1 w a) := by
  unfold tfW
  cases hfp : decodeFpPair w with
  | some i =>
    show NextS e G keep m0 pc a x.core x'.core (tfP a1 i a)
    exact sound_fp hG hp hg hpc hf hfp hx hsafe
  | none =>
    cases hsd : decodeSimd w with
    | some j =>
      show NextS e G keep m0 pc a x.core x'.core (tfS a1 j a)
      exact sound_simd hG hp hg hpc hf hfp hsd hx hsafe
    | none =>
      have hcw : coreWord w = true := by
        unfold coreWord
        rw [hfp, hsd]
      have hex := xstep_core_ok hf hcw hg.il hx
      obtain ⟨r, W, hc, hgw⟩ := hg.good
      have hgrd : ∀ a, e.S0 - e.D ≤ a → a < e.S0 →
          ∃ d, translate x.core .READ (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d :=
        fun a h1 h2 => ctx_tr hc (hG.rd r W hgw a h1 h2)
      have hgwr : ∀ a, e.S0 - e.D ≤ a → a < e.S0 →
          ∃ d, translate x.core .WRITE (BitVec.ofNat 64 a) = .ok (BitVec.ofNat 64 a) d :=
        fun a h1 h2 => ctx_tr hc (hG.wr r W hgw a h1 h2)
      have hpwr : ∀ v, e.P ≤ v → v < e.P + pcpuSize →
          ∃ d, translate x.core .WRITE (BitVec.ofNat 64 v) = .ok (BitVec.ofNat 64 v) d :=
        fun v h1 h2 => ctx_tr hc (hG.pwr r W hgw v h1 h2)
      show NextS e G keep m0 pc a x.core x'.core (tfI e.D pc a1 (decode w) a)
      unfold tfI
      cases hs : simpleDst (decode w) with
      | some d =>
        obtain ⟨h1, h2⟩ := sound_simple hG hp hs hex hg
        exact ⟨by rw [h2]; exact pc_four _ pc hpc, h1⟩
      | none =>
        cases hfr : frameTF e.D (decode w) a with
        | some r =>
          show NextS e G keep m0 pc a x.core x'.core r
          exact sound_frame hG hp hfr hex hg hpc hgrd hgwr
        | none =>
          cases hm : memDst (decode w) with
          | some l =>
            show NextS e G keep m0 pc a x.core x'.core (if isStore (decode w) = true then
              (if a1 = true then .next { a with regs := delAll a.regs l } else tpStore (decode w) a)
              else .next { a with regs := cellLoad a (decode w) (delAll a.regs l) })
            by_cases hst : isStore (decode w) = true
            · rw [if_pos hst]
              cases ha1 : a1 with
              | true =>
                obtain ⟨h1, h2⟩ := sound_mem hG hp hm hex hg (fun _ => hsafe ha1)
                exact ⟨by rw [h2]; exact pc_four _ pc hpc, h1⟩
              | false =>
                show NextS e G keep m0 pc a x.core x'.core (tpStore (decode w) a)
                rcases tpStore_cases (decode w) a with ⟨a', ht⟩ | ht
                · rw [ht]
                  obtain ⟨h1, h2⟩ := sound_tp hG hp ht hex hg hpwr
                  exact ⟨by rw [h2]; exact pc_four _ pc hpc, h1⟩
                · rw [ht]
                  exact True.intro
            · rw [if_neg hst]
              obtain ⟨h1, h2⟩ := sound_mem hG hp hm hex hg (fun h => absurd h hst)
              refine ⟨by rw [h2]; exact pc_four _ pc hpc, ?_⟩
              rcases cellLoad_cases a (decode w) (delAll a.regs l) with e1 | ⟨t, n, off, ei, hn, ht, hnt, hl, ho, hcu, e2⟩
              · rw [e1]
                exact h1
              · rw [e2]
                apply gam_addReg h1
                rw [ei] at hex
                exact sound_cellLoad hp hex hg hn ht hnt hl ho hcu (ctx_tr hc (hG.crd r W hgw))
          | none => exact sound_O hG hp (decode w) hex hg hpc hA2 hgrd hgwr

end

/-! ## The checker -/

/-- Every element satisfies `p`. -/
def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: l => p x && allL p l

/-- Every fact of `l1` is one of `l2`. -/
def subL (l1 l2 : List (Nat × Nat)) : Bool :=
  allL (fun (p : Nat × Nat) => match look l2 p.1 with | .some k => k == p.2 | .none => false) l1

/-- Every element of `l1` is one of `l2`. -/
def subN (l1 l2 : List Nat) : Bool := allL (fun j => inl l2 j) l1

/-- The list is empty. -/
def emptyL : List Nat → Bool
  | [] => true
  | _ :: _ => false

/-- `l` without `j`. -/
def rmL : List Nat → Nat → List Nat
  | [], _ => []
  | k :: l, j => if k == j then rmL l j else k :: rmL l j

/-- `l` without the elements of `js`. -/
def rmAll (l : List Nat) : List Nat → List Nat
  | [] => l
  | j :: js => rmAll (rmL l j) js

/-- `b` says less than `a`. -/
def weaker (b a : AS) : Bool :=
  b.d == a.d && subL b.regs a.regs && subL b.slots a.slots && (!b.cur || a.cur) && subN a.sp b.sp

/-- The abstract state of a certificate at `pc`. -/
def lookAS : List (Nat × AS) → Nat → Option AS
  | [], _ => .none
  | p :: l, j => if p.1 == j then .some p.2 else lookAS l j

/-- The certificate has a state at `pc` weaker than `a`. -/
def leIn (cert : List (Nat × AS)) (pc : Nat) (a : AS) : Bool :=
  match lookAS cert pc with
  | .some b => weaker b a
  | .none => false

/-- The slots a call keeps when it may write the windows `ws` (the
out-parameters: `(j, n)`, the `n` bytes at the pointer `x_j` holds). -/
def killWins (a : AS) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], sl => sl
  | p :: l, sl => killWins a l (match fpOf a p.1 with
    | .some q => killSlots sl q p.2
    | .none => sl)

/-- Each out-parameter is a pointer into the live frame with room for the
bytes the callee may write. -/
def winOk (a : AS) : List (Nat × Nat) → Bool
  | [] => true
  | p :: l => (match fpOf a p.1 with
    | .some q => decide (p.1 < 30) && decide (p.2 ≤ q) && decide (q ≤ a.d)
    | .none => false) && winOk a l

/-- What a call keeps: `SP`, the slots outside the out-parameters `ws`,
`x19`–`x29`, and `PerCpu::current` (`sw`: a call of the context switch,
which returns with `PerCpu::current` back at its entry value). -/
def afterCall (a : AS) (sw : Bool) (ws : List (Nat × Nat)) : AS :=
  { a with regs := keepCS a.regs, slots := killWins a ws a.slots, cur := a.cur || sw }

/-- The registers that must hold their entry values at the return: `x19`–`x30`. -/
def csRegs : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

/-- The result registers `x0`–`x7`. -/
def resRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The state at `RET` (or a tail call): `SP` back at `SP₀`, `x19`–`x30`
as at the entry, `PerCpu::current` at its entry value; and (provenance) no
result register `x0`–`x7` holding a value derived from `SP` or a pointer
into the frame. -/
def exitOK (a : AS) : Bool :=
  a.d == 0 && allL (fun (j : Nat) => match look a.regs j with | .some k => k == j | .none => false) csRegs && a.cur &&
    allL (fun j => decide (8 ≤ j)) a.sp &&
    allL (fun (j : Nat) => match look a.regs j with | .some k => decide (k < 64) | .none => true) resRegs

/-! ### Provenance: values derived from `SP`

The pointers into the function's own frame that the abstract state knows
exactly (`fpOf`: `x_j` holds `SP₀ - q`) are part of the proved domain:
loads and stores through them are frame accesses, proved exactly
(`sound_frame`). `AS.sp` over-approximates the rest: the registers that may
hold a value derived from `SP` that is not so known (data processing that
reads `SP`, a known pointer or such a register, other than `MOV` and
`ADD`/`SUB #imm` of a known pointer; a load from frame bytes that may hold
one), and (`64 + o`) the 8-byte blocks of the frame (`[SP₀ - o, SP₀ - o +
8)`) that may hold such a value or a known pointer. The check requires that
no store goes through such a register, that neither such a register nor a
known pointer is stored outside the frame, that no argument register
`x0`–`x8` holds such a value at a call that returns (a known pointer may be
passed: an in-parameter, or an out-parameter whose window the call's
contract allows it to write), and that no result register holds either at
`RET` or a tail call. This is a property of the code that the check
establishes; the model has no provenance, so it is not used by the
soundness proof (`Gam` says nothing about `sp`). -/

/-- The instruction reads `SP`. -/
def readsSP : Instr → Bool
  | .ADD_SUB_IMM _ _ _ _ n _ => n == 31
  | .ADD_SUB_EXT _ _ _ _ n _ _ _ => n == 31
  | _ => false

/-- The registers an instruction of the simple class reads (31: the zero
register, or `SP` as `readsSP` says). -/
def srcRegs : Instr → List Nat
  | .ADD_SUB_IMM _ _ _ _ n _ => [n]
  | .ADD_SUB_SHIFT _ _ _ _ n m _ _ => [n, m]
  | .ADD_SUB_EXT _ _ _ _ n m _ _ => [n, m]
  | .ADC_SBC _ _ _ _ n m => [n, m]
  | .LOGICAL_IMM _ _ _ _ n _ => [n]
  | .LOGICAL_SHIFT _ _ _ _ _ n m _ _ => [n, m]
  | .MOVE_WIDE _ op d _ _ => (match op with | .K => [d] | _ => [])
  | .BITFIELD _ inz _ d n _ _ _ _ => if inz = true then [n] else [n, d]
  | .EXTR _ _ n m _ => [n, m]
  | .SHIFTV _ _ _ n m => [n, m]
  | .RBIT _ _ n => [n]
  | .REV _ _ _ n => [n]
  | .CLZ _ _ n => [n]
  | .CLS _ _ n => [n]
  | .DIV _ _ _ n m => [n, m]
  | .MADD_MSUB _ _ _ n m a => [n, m, a]
  | .MADDL _ _ _ n m a => [n, m, a]
  | .MULH _ _ n m => [n, m]
  | .CSEL _ _ _ _ n m _ => [n, m]
  | _ => []

/-- The registers a load writes with a loaded value. -/
def loadedRegs : Instr → List Nat
  | .LDST .LOAD _ _ _ t _ _ _ => [t]
  | .LDST_PAIR .LOAD _ _ t t2 _ _ _ _ => [t, t2]
  | .LDXR _ t _ => [t]
  | _ => []

/-- The registers a store stores. -/
def storedRegs : Instr → List Nat
  | .LDST .STORE _ _ _ t _ _ _ => [t]
  | .LDST_PAIR .STORE _ _ t t2 _ _ _ _ => [t, t2]
  | .STXR _ _ t _ => [t]
  | _ => []

/-- The base register of a load or store. -/
def baseReg : Instr → Option Nat
  | .LDST _ _ _ _ _ n _ _ => .some n
  | .LDST_PAIR _ _ _ _ _ n _ _ _ => .some n
  | .LDXR _ _ n => .some n
  | .STXR _ _ _ n => .some n
  | _ => .none

/-- `x_j` holds a known pointer into the frame. -/
def isFp (a : AS) (j : Nat) : Bool := (fpOf a j).isSome

/-- `x_j` may hold a value derived from `SP`, known or not. -/
def spish (a : AS) (j : Nat) : Bool := decide (j < 31) && (inl a.sp j || isFp a j)

/-- The 8-byte block of the frame holding the byte at `SP₀ - q`. -/
def up8 (q : Nat) : Nat := q + (8 - q % 8) % 8

/-- The frame accesses of a load or store `frameTF` handles: the register,
the offset below `SP₀`, the size, and whether it is a store. -/
def frameAcc (a : AS) : Instr → List (Nat × Nat × Nat × Bool)
  | .LDST op size _ _ t n am _ =>
    (match am with
    | .imm off wb post =>
      [(t, (if wb = false then (match baseQ a n with | .some qb => qb - off.toNat | .none => 0)
        else if post = true then a.d else a.d + (2 ^ 64 - off.toNat)), 2 ^ size,
        (match op with | .STORE => true | .LOAD => false))]
    | .reg _ _ _ => [])
  | .LDST_PAIR op size _ t t2 n off wb post =>
    (if wb = false then [(t, (match baseQ a n with | .some qb => qb - off.toNat | .none => 0), 2 ^ size,
        (match op with | .STORE => true | .LOAD => false)),
      (t2, (match baseQ a n with | .some qb => qb - off.toNat | .none => 0) - 2 ^ size, 2 ^ size,
        (match op with | .STORE => true | .LOAD => false))]
    else
      [(t, (if post = true then a.d else a.d + (2 ^ 64 - off.toNat)), 2 ^ size,
        (match op with | .STORE => true | .LOAD => false)),
      (t2, (if post = true then a.d else a.d + (2 ^ 64 - off.toNat)) - 2 ^ size, 2 ^ size,
        (match op with | .STORE => true | .LOAD => false))])
  | _ => []

/-- Some block of the frame may hold a value derived from `SP`. -/
def anySlot (sp : List Nat) : Bool := !(allL (fun j => decide (j < 64)) sp)

/-- The taint after one frame access (`a`: before the instruction, `a2`:
after it). -/
def taintAcc (a a2 : AS) (s : List Nat) (x : Nat × Nat × Nat × Bool) : List Nat :=
  match x with
  | (t, q, len, st) =>
    if st = true then
      (if spish a t = true then (64 + up8 q) :: s
       else if len = 8 ∧ q % 8 = 0 then rmL s (64 + up8 q) else s)
    else if decide (t < 31) && !(isFp a2 t) &&
        (inl a.sp (64 + up8 q) || (anySlot a.sp && !(decide (len ≤ q) && decide (q ≤ a.d)))) then t :: s
    else s

/-- The registers (and frame blocks) that may hold a value derived from
`SP` after the word (`a2`: the abstract state after it). -/
def taintNext (w : BitVec 32) (a a2 : AS) : List Nat :=
  match decodeFpPair w with
  | .some _ => a.sp
  | .none =>
    match decodeSimd w with
    | .some _ => a.sp
    | .none =>
      match simpleDst (decode w) with
      | .some d =>
        if decide (d < 31) && !(isFp a2 d) && (readsSP (decode w) || !(allL (fun r => !(spish a r)) (srcRegs (decode w))))
        then d :: rmL a.sp d else rmL a.sp d
      | .none =>
        match frameTF 0 (decode w) a with
        | .some _ => List.foldl (taintAcc a a2) (rmAll a.sp (loadedRegs (decode w))) (frameAcc a (decode w))
        | .none =>
          (match baseReg (decode w) with
          | .some n =>
            if spish a n && anySlot a.sp then
              List.foldl (fun s t => if decide (t < 31) then t :: s else s) (rmAll a.sp (loadedRegs (decode w)))
                (loadedRegs (decode w))
            else rmAll a.sp (loadedRegs (decode w))
          | .none => rmAll a.sp (loadedRegs (decode w)))

/-- The load or store goes through `SP` or a register holding a known
pointer into the frame. -/
def isFrame (i : Instr) (a : AS) : Bool := (frameTF 0 i a).isSome

/-- The base and the operand of an SIMD&FP load or store. -/
def simdBase : SimdOp → Nat
  | .ldstQ _ _ n _ => n
  | .dupD _ _ _ => 31
  | .dpairWb _ _ _ n _ _ => n

def simdLoad : SimdOp → Bool
  | .ldstQ load _ _ _ => load
  | .dupD _ _ _ => true
  | .dpairWb load _ _ _ _ _ => load

/-- No store through a register that may hold a value derived from `SP`
(other than a frame access), no store of one, and no known pointer into
the frame stored outside the frame. -/
def taintOk (w : BitVec 32) (a : AS) : Bool :=
  match decodeFpPair w with
  | .some i => i.load || !(spish a i.n)
  | .none =>
    match decodeSimd w with
    | .some j => simdLoad j || !(spish a (simdBase j))
    | .none =>
      match simpleDst (decode w) with
      | .some _ => true
      | .none =>
        isFrame (decode w) a ||
          ((allL (fun t => !(inl a.sp t)) (storedRegs (decode w))) &&
          (!(isStore (decode w)) || (match baseReg (decode w) with
            | .some n => !(spish a n)
            | .none => true)) &&
          allL (fun t => !(isFp a t)) (storedRegs (decode w)))

/-- The word of `ws` (at `B`) at `pc`, if `pc` is one of its words. -/
def wordIn (B : Nat) (ws : List (BitVec 32)) (pc : Nat) : Option (BitVec 32) :=
  if B ≤ pc && pc < B + 4 * ws.length && (pc - B) % 4 == 0 then .some (wordAt ws ((pc - B) / 4)) else .none

/-- **A function to check**: its code `ws` at `B`, its stack bound `D`
(its own frames and those of the calls it makes), its certificate, which
calls return (`rets`), which is the context switch (`sw`), the stack bound
of each callee (`dc`), the out-parameters of the call at each `pc`
(`outs`), and the stores A1 is assumed of (`a1`). -/
structure Fn where
  B : Nat
  D : Nat
  ws : List (BitVec 32)
  cert : List (Nat × AS)
  rets : Option Nat → Bool
  sw : Option Nat → Bool
  dc : Option Nat → Nat
  outs : Nat → List (Nat × Nat)
  a1 : List Nat

/-- No argument register `x0`–`x8` may hold a value derived from `SP` that
is not a known pointer. -/
def argsOk (a : AS) : Bool := allL (fun j => decide (9 ≤ j)) a.sp

/-- The outcome of the transfer, checked against the certificate. -/
def checkTF (F : Fn) (pc : Nat) (w : BitVec 32) (a : AS) : TF → Bool
  | .next a' => leIn F.cert (pc + 4) { a' with sp := taintNext w a a' }
  | .br t => leIn F.cert t a ||
      (exitOK a && F.rets (.some t) && !(wordIn F.B F.ws t).isSome && decide (F.dc (.some t) ≤ F.D))
  | .cbr t => leIn F.cert t a && leIn F.cert (pc + 4) a
  | .call t => if F.rets t then argsOk a && winOk a (F.outs pc) && decide (a.d + F.dc t ≤ F.D) && decide (a.d % 8 = 0) &&
      leIn F.cert (pc + 4) (afterCall a (F.sw t) (F.outs pc)) else true
  | .ret => exitOK a
  | .stop => true
  | .bad => false

/-- **The check of one instruction**: its transfer leads to states the
certificate covers. -/
def checkOne (F : Fn) (pc : Nat) (a : AS) : Bool :=
  match wordIn F.B F.ws pc with
  | .none => false
  | .some w => taintOk w a && checkTF F pc w a (tfW F.D pc (inl F.a1 pc) w a)

/-- The check of a list of certificate entries. -/
def checkList (F : Fn) (l : List (Nat × AS)) : Bool :=
  allL (fun (p : Nat × AS) => checkOne F p.1 p.2) l

theorem allL_append {α : Type} (p : α → Bool) (l1 l2 : List α) (h1 : allL p l1 = true) (h2 : allL p l2 = true) :
    allL p (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := band_true h1
    show (p x && allL p (l ++ l2)) = true
    rw [hx, ih hl]
    rfl

theorem lookAS_allL {p : Nat × AS → Bool} {cert : List (Nat × AS)} {pc : Nat} {a : AS}
    (h : allL p cert = true) (hl : lookAS cert pc = .some a) : p (pc, a) = true := by
  induction cert with
  | nil => cases hl
  | cons q l ih =>
    obtain ⟨hq, hrest⟩ := band_true h
    by_cases e : (q.1 == pc) = true
    · have hl' : (if q.1 == pc then Option.some q.2 else lookAS l pc) = Option.some a := hl
      rw [if_pos e] at hl'
      cases hl'
      have e1 : q.1 = pc := Nat.eq_of_beq_eq_true _ _ e
      rw [← e1]
      exact hq
    · have hl' : (if q.1 == pc then Option.some q.2 else lookAS l pc) = Option.some a := hl
      rw [if_neg e] at hl'
      exact ih hrest hl'

theorem look_subL {l1 l2 : List (Nat × Nat)} (h : subL l1 l2 = true) {j k : Nat} (hl : look l1 j = .some k) :
    look l2 j = .some k := by
  induction l1 with
  | nil => cases hl
  | cons q l ih =>
    obtain ⟨hq, hrest⟩ := band_true h
    by_cases e : (q.1 == j) = true
    · rw [look_cons, if_pos e] at hl
      cases hl
      have e1 : q.1 = j := Nat.eq_of_beq_eq_true _ _ e
      have hq' : (match look l2 q.1 with | .some k => k == q.2 | .none => false) = true := hq
      rw [e1] at hq'
      cases h2 : look l2 j with
      | none => rw [h2] at hq'; cases hq'
      | some k2 =>
        rw [h2] at hq'
        rw [Nat.eq_of_beq_eq_true _ _ hq']
    · rw [look_cons, if_neg e] at hl
      exact ih hrest hl

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}

/-- A weaker abstract state still describes the state. -/
theorem gam_weaker {a b : AS} {s : State} (hg : Gam e G keep m0 a s) (h : weaker b a = true) : Gam e G keep m0 b s := by
  obtain ⟨h1234, _⟩ := band_true h
  obtain ⟨h123, h4⟩ := band_true h1234
  obtain ⟨h12, h3⟩ := band_true h123
  obtain ⟨h1, h2⟩ := band_true h12
  have hd : b.d = a.d := Nat.eq_of_beq_eq_true _ _ h1
  refine ⟨by rw [hd]; exact hg.sp, by rw [hd]; exact hg.dle, fun j k hk => hg.regs j k (look_subL h2 hk),
    fun o k hk => ?_, hg.el, hg.spsel, hg.il, hg.good, hg.keep, hg.tp, fun hc => hg.cur ?_⟩
  · obtain ⟨g1, g2, g3⟩ := hg.slots o k (look_subL h3 hk)
    exact ⟨g1, by rw [hd]; exact g2, g3⟩
  · rw [hc] at h4
    exact h4

/-- `Gam` says nothing about `sp`. -/
theorem gam_sp' {a : AS} {s : State} (hg : Gam e G keep m0 a s) (l : List Nat) : Gam e G keep m0 { a with sp := l } s :=
  ⟨hg.sp, hg.dle, hg.regs, hg.slots, hg.el, hg.spsel, hg.il, hg.good, hg.keep, hg.tp, hg.cur⟩

theorem gam_leIn {cert : List (Nat × AS)} {pc : Nat} {a : AS} {s : State} (hg : Gam e G keep m0 a s)
    (h : leIn cert pc a = true) : ∃ b, lookAS cert pc = .some b ∧ Gam e G keep m0 b s := by
  unfold leIn at h
  cases hb : lookAS cert pc with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    exact ⟨b, rfl, gam_weaker hg h⟩

end

/-! ## Runs, with the calls under contracts -/

/-- The bytes of the windows `ws` (`(j, n)`: the `n` bytes at the pointer
`x_j` holds in `c`). -/
def InWin : List (Nat × Nat) → State → Nat → Prop
  | [], _, _ => False
  | p :: l, c, v => ((c.rX p.1).toNat ≤ v ∧ v < (c.rX p.1).toNat + p.2) ∨ InWin l c v

/-- The state `y` where a call entered in `c` returns: AAPCS64 (`PC = x30`,
`SP` and `x19`–`x29` as at the entry), EL1h, the translation context, the
kept bytes, the caller's frame (`[SP, SP₀)`) outside the out-parameters
`win`, and `TPIDR_EL1` unchanged, and `PerCpu::current` unchanged, or
(`sw`: the context switch, which returns when this thread runs again) back
at the root's entry value. -/
structure PostC (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (sw : Bool) (win : List (Nat × Nat))
    (c y : State) : Prop where
  pc : y.PC = c.rX 30
  sp : y.SP_EL1 = c.SP_EL1
  cs : ∀ j, 19 ≤ j → j ≤ 29 → y.rX j = c.rX j
  el : y.PSTATE.EL = .EL1
  spsel : y.PSTATE.SPSel = true
  il : y.PSTATE.IL = false
  good : ∃ r W, Ctx r W y ∧ G r W
  keep : ∀ v : BitVec 64, keep v.toNat → y.mem v = c.mem v
  stk : ∀ v : BitVec 64, c.SP_EL1.toNat ≤ v.toNat → v.toNat < e.S0 → ¬ InWin win c v.toNat → y.mem v = c.mem v
  tp : y.sys.TPIDR_EL1 = c.sys.TPIDR_EL1
  cellk : sw = false → readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = readLE c.mem (BitVec.ofNat 64 (e.P + 8)) 8
  cells : sw = true → readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat

/-- **The contract of a call** entered in `c`, as an invariant `I` of the
states it runs through until it returns: if it returns (`PC = x30`) it
returns as `PostC` says (writing in the caller's frame only the windows
`win`), and only if `rets` (a sink never returns); before that it never
reaches an address of `Av` (the return addresses of the calls it runs in). -/
structure CalleeI (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (Av : BitVec 64 → Prop)
    (rets sw : Bool) (win : List (Nat × Nat)) (c : XState) (I : XState → Prop) : Prop where
  start : I c
  step : ∀ y y', I y → y.core.PC ≠ c.core.rX 30 → xstep y = .normal y' → I y'
  done : ∀ y, I y → y.core.PC = c.core.rX 30 → rets = true ∧ PostC e G keep sw win c.core y.core
  away : ∀ y, I y → y.core.PC ≠ c.core.rX 30 → ¬ Av y.core.PC

/-- Where the checked function returns: at `R` with `SP` and `x19`–`x29`
restored, `TPIDR_EL1` and `PerCpu::current` as at the entry. -/
structure RootPost (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8)
    (R : BitVec 64) (y : State) : Prop where
  pc : y.PC = R
  sp : y.SP_EL1 = BitVec.ofNat 64 e.S0
  cs : ∀ j, 19 ≤ j → j ≤ 29 → y.rX j = e.x j
  el : y.PSTATE.EL = .EL1
  spsel : y.PSTATE.SPSel = true
  il : y.PSTATE.IL = false
  good : ∃ r W, Ctx r W y ∧ G r W
  keep : ∀ v : BitVec 64, keep v.toNat → y.mem v = m0 v
  tp : y.sys.TPIDR_EL1 = e.x kTp
  cell : readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat

/-- The call made from `c0` (at `pc`, abstract state `a`) entered `c`. -/
structure CallAt (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8)
    (F : Fn) (pc : Nat) (a : AS) (t : Option Nat) (c0 c : XState) : Prop where
  look : lookAS F.cert pc = .some a
  gam : Gam e G keep m0 a c0.core
  pc0 : c0.core.PC = BitVec.ofNat 64 pc
  word : ∃ w, wordIn F.B F.ws pc = .some w ∧ tfW F.D pc (inl F.a1 pc) w a = .call t
  nxt : NextS e G keep m0 pc a c0.core c.core (.call t)

/-- The tail call made from `c0` (at `pc`, abstract state `a`, `SP` and the
callee-saved registers as at the entry) entered `c`, at `t`. -/
structure TailAt (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8)
    (F : Fn) (pc : Nat) (a : AS) (t : Nat) (c0 c : XState) : Prop where
  look : lookAS F.cert pc = .some a
  gam : Gam e G keep m0 a c0.core
  pc0 : c0.core.PC = BitVec.ofNat 64 pc
  word : ∃ w, wordIn F.B F.ws pc = .some w ∧ tfW F.D pc (inl F.a1 pc) w a = .br t
  ex : exitOK a = true
  pc1 : c.core.PC = BitVec.ofNat 64 t
  gam1 : Gam e G keep m0 a c.core

/-- The avoid set of the calls a function returning to `R` makes: `R`
and the outer avoid set. -/
def avIn (R : BitVec 64) (Av : BitVec 64 → Prop) (p : BitVec 64) : Prop := p = R ∨ Av p

/-- The invariant of a run of the function from its entry (returning to
`R`, never at an address of `Av` before): at one of its instructions with
the certificate's abstract state, inside a call it made (under the
callee's invariant), inside a function it tail-called, or returned. -/
def Inv (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8) (F : Fn)
    (Av : BitVec 64 → Prop) (R : BitVec 64) (x : XState) : Prop :=
  (∃ pc a, lookAS F.cert pc = .some a ∧ x.core.PC = BitVec.ofNat 64 pc ∧ Gam e G keep m0 a x.core) ∨
  (∃ pc a t c0 c I, CallAt e G keep m0 F pc a t c0 c ∧ CalleeI e G keep (avIn R Av) (F.rets t) (F.sw t) (F.outs pc) c I ∧
    I x ∧ x.core.PC ≠ c.core.rX 30) ∨
  (∃ pc a t c0 c I, TailAt e G keep m0 F pc a t c0 c ∧ CalleeI e G keep Av (F.rets (.some t)) (F.sw (.some t)) [] c I ∧
    I x ∧ x.core.PC ≠ c.core.rX 30) ∨
  RootPost e G keep m0 R x.core

/-- **Assumption: the calls and tail calls the function makes satisfy
their contracts.** -/
def Contracts (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8) (F : Fn)
    (Av : BitVec 64 → Prop) (R : BitVec 64) : Prop :=
  (∀ pc a t c0 c, CallAt e G keep m0 F pc a t c0 c → ∃ I, CalleeI e G keep (avIn R Av) (F.rets t) (F.sw t) (F.outs pc) c I) ∧
  (∀ pc a t c0 c, TailAt e G keep m0 F pc a t c0 c →
    ∃ I, CalleeI e G keep Av (F.rets (.some t)) (F.sw (.some t)) [] c I)

/-- **Assumptions A1 and A2 on a step of the function itself**: a store it
makes at one of the instructions `F.a1` (the stores through a register
that is neither `SP` nor a known pointer into the frame and are not
`TPIDR_EL1 + imm` stores into the `PerCpu`) changes no protected byte, and
a `TTBR0_EL1` it writes keeps the translation context. -/
def BodySafe (G : State → (Nat → Prop) → Prop) (prot : Nat → Prop) (F : Fn) (x x' : XState) : Prop :=
  ∀ pc w, x.core.PC = BitVec.ofNat 64 pc → wordIn F.B F.ws pc = .some w →
    (inl F.a1 pc = true → StoreSafe prot x.core x'.core) ∧ TtbrSafe G (decode w) x'.core

/-- The predicate along every step of a run of `n` steps. -/
def Along (P : XState → XState → Prop) : Nat → XState → Prop
  | 0, _ => True
  | n + 1, x => ∀ x', xstep x = .normal x' → P x x' ∧ Along P n x'

/-- The predicate along every step of a run of `n` steps until it reaches
`R`. -/
def AlongTo (R : BitVec 64) (P : XState → XState → Prop) : Nat → XState → Prop
  | 0, _ => True
  | n + 1, x => x.core.PC ≠ R → ∀ x', xstep x = .normal x' → P x x' ∧ AlongTo R P n x'

theorem wordIn_some {B : Nat} {ws : List (BitVec 32)} {pc : Nat} {w : BitVec 32} (h : wordIn B ws pc = .some w) :
    ∃ k, k < ws.length ∧ pc = B + 4 * k ∧ wordAt ws k = w := by
  unfold wordIn at h
  by_cases hc : (decide (B ≤ pc) && decide (pc < B + 4 * ws.length) && (pc - B) % 4 == 0) = true
  · rw [if_pos hc] at h
    cases h
    obtain ⟨h12, h3⟩ := band_true hc
    obtain ⟨h1, h2⟩ := band_true h12
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    have e3 : (pc - B) % 4 = 0 := Nat.eq_of_beq_eq_true _ _ h3
    refine ⟨(pc - B) / 4, by omega, by omega, rfl⟩
  · rw [if_neg hc] at h
    cases h

/-- A slot that survives the windows lies outside every window. -/
theorem killWins_out {a : AS} {ws : List (Nat × Nat)} {sl : List (Nat × Nat)} {o k : Nat}
    (h : look (killWins a ws sl) o = .some k) (hw : winOk a ws = true) {c : State} {S0 : Nat}
    (hreg : ∀ j q, j < 30 → fpOf a j = .some q → q ≤ S0 → (c.rX j).toNat = S0 - q) (hdS : a.d ≤ S0) :
    look sl o = .some k ∧ ∀ v, S0 - o ≤ v → v < S0 - o + 8 → o ≤ S0 → ¬ InWin ws c v := by
  induction ws generalizing sl with
  | nil => exact ⟨h, fun _ _ _ _ hv => hv⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := band_true hw
    obtain ⟨h1, h2⟩ := ih h hl
    cases hq : fpOf a p.1 with
    | none => rw [hq] at hp; cases hp
    | some q =>
      have hp' : (decide (p.1 < 30) && decide (p.2 ≤ q) && decide (q ≤ a.d)) = true := by rw [hq] at hp; exact hp
      have hqd : q ≤ a.d := of_decide_eq_true (band_true hp').2
      have hj30 : p.1 < 30 := of_decide_eq_true (band_true (band_true hp').1).1
      have h1' : look (match fpOf a p.1 with | .some q => killSlots sl q p.2 | .none => sl) o = .some k := h1
      rw [hq] at h1'
      obtain ⟨hdisj, hsl⟩ := look_kill h1'
      refine ⟨hsl, fun v hv1 hv2 ho hin => ?_⟩
      rcases hin with hin | hin
      · rw [hreg p.1 q hj30 hq (by omega)] at hin
        exact hdisj ⟨by omega, by omega⟩
      · exact h2 v hv1 hv2 ho hin

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {F : Fn} {Av : BitVec 64 → Prop} {R : BitVec 64}

theorem fetch_body (hG : GOk e prot G F.B F.ws) {a : AS} {s : State} (hg : Gam e G keep m0 a s) {pc : Nat}
    {w : BitVec 32} (hpc : s.PC = BitVec.ofNat 64 pc) (hw : wordIn F.B F.ws pc = .some w) :
    fetch (translate s) s = .ok w := by
  obtain ⟨k, hk, hpk, hwk⟩ := wordIn_some hw
  obtain ⟨r, W, hc, hgw⟩ := hg.good
  rw [hpk] at hpc
  exact code_fetch (hG.code r W hgw) hc k hk w hwk hpc

/-- The check of the instruction at `pc`, by its outcome. -/
theorem check_at (hchk : checkList F F.cert = true) {pc : Nat} {a : AS} {w : BitVec 32}
    (hl : lookAS F.cert pc = .some a) (hw : wordIn F.B F.ws pc = .some w) :
    checkTF F pc w a (tfW F.D pc (inl F.a1 pc) w a) = true := by
  have h1 : checkOne F pc a = true := lookAS_allL hchk hl
  unfold checkOne at h1
  rw [hw] at h1
  exact (band_true h1).2

/-- What the check says of a call that returns. -/
theorem check_call (hchk : checkList F F.cert = true) {pc : Nat} {t : Option Nat} {a : AS}
    {w : BitVec 32} (hl : lookAS F.cert pc = .some a) (hw : wordIn F.B F.ws pc = .some w)
    (ht : tfW F.D pc (inl F.a1 pc) w a = .call t) (hr : F.rets t = true) :
    leIn F.cert (pc + 4) (afterCall a (F.sw t) (F.outs pc)) = true ∧ winOk a (F.outs pc) = true ∧
      a.d + F.dc t ≤ F.D ∧ a.d % 8 = 0 := by
  have h2 := check_at hchk hl hw
  rw [ht] at h2
  have h3 : (if F.rets t = true then argsOk a && winOk a (F.outs pc) && decide (a.d + F.dc t ≤ F.D) &&
      decide (a.d % 8 = 0) && leIn F.cert (pc + 4) (afterCall a (F.sw t) (F.outs pc)) else true) = true := h2
  rw [if_pos hr] at h3
  obtain ⟨h4, h5⟩ := band_true h3
  obtain ⟨h6, h7⟩ := band_true h4
  obtain ⟨h8, h9⟩ := band_true h6
  obtain ⟨_, h11⟩ := band_true h8
  exact ⟨h5, h11, of_decide_eq_true h9, of_decide_eq_true h7⟩

/-- What the check says of a tail call. -/
theorem check_tail (hchk : checkList F F.cert = true) {pc t : Nat} {a : AS} {w : BitVec 32}
    (hl : lookAS F.cert pc = .some a) (hw : wordIn F.B F.ws pc = .some w)
    (ht : tfW F.D pc (inl F.a1 pc) w a = .br t) (hlo : leIn F.cert t a = false) :
    exitOK a = true ∧ F.rets (.some t) = true ∧ (wordIn F.B F.ws t).isSome = false ∧ F.dc (.some t) ≤ F.D := by
  have h2 := check_at hchk hl hw
  rw [ht] at h2
  have h3 : (leIn F.cert t a || (exitOK a && F.rets (.some t) && !(wordIn F.B F.ws t).isSome &&
      decide (F.dc (.some t) ≤ F.D))) = true := h2
  rw [hlo] at h3
  have h4 : (exitOK a && F.rets (.some t) && !(wordIn F.B F.ws t).isSome && decide (F.dc (.some t) ≤ F.D)) = true := h3
  obtain ⟨h5, h6⟩ := band_true h4
  obtain ⟨h7, h8⟩ := band_true h5
  obtain ⟨h9, h10⟩ := band_true h7
  refine ⟨h9, h10, ?_, of_decide_eq_true h6⟩
  cases hs : (wordIn F.B F.ws t).isSome
  · rfl
  · rw [hs] at h8; cases h8

/-- The state where a call returned, in the caller's terms. -/
theorem gam_after {pc : Nat} {t : Option Nat} {a : AS} {c0 c : XState} {y : State} (hp : Prot e prot keep)
    (hc : CallAt e G keep m0 F pc a t c0 c) (hy : PostC e G keep (F.sw t) (F.outs pc) c.core y)
    (hw : winOk a (F.outs pc) = true) :
    Gam e G keep m0 (afterCall a (F.sw t) (F.outs pc)) y := by
  have hg := hc.gam
  obtain ⟨_, _, hsp, hx, hm, hps, hsys⟩ := hc.nxt
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hcur : (afterCall a (F.sw t) (F.outs pc)).cur = true →
      readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat := by
    intro hcu
    cases hs : F.sw t with
    | true => exact hy.cells hs
    | false =>
      have hcu' : (a.cur || F.sw t) = true := hcu
      rw [hs] at hcu'
      have hac : a.cur = true := by cases ha : a.cur; rw [ha] at hcu'; cases hcu'; rfl
      rw [hy.cellk hs, hm]
      exact hg.cur hac
  have hreg : ∀ j q, j < 30 → fpOf a j = .some q → q ≤ e.S0 → (c.core.rX j).toNat = e.S0 - q := by
    intro j q hj30 hq _
    obtain ⟨hj, hl⟩ := fpOf_some hq
    rw [hx j (by omega), hg.regs j _ hl, hp.fpx]
    exact toNat_ofNat_lt (by omega)
  refine ⟨?_, hg.dle, fun j k hk => ?_, fun o k hk => ?_, hy.el, hy.spsel, hy.il, hy.good, fun v hv => ?_,
    by rw [hy.tp, hsys]; exact hg.tp, hcur⟩
  · exact hy.sp.trans (hsp.trans hg.sp)
  · obtain ⟨h1, h2, h3⟩ := look_keepCS hk
    rw [hy.cs j h1 h2, hx j (by omega)]
    exact hg.regs j k h3
  · have hk' : look (killWins a (F.outs pc) a.slots) o = .some k := hk
    obtain ⟨hsl, hout⟩ := killWins_out hk' hw (c := c.core) (S0 := e.S0) hreg (by omega)
    obtain ⟨h1, h2, h3⟩ := hg.slots o k hsl
    refine ⟨h1, h2, ?_⟩
    have hst : ∀ v : BitVec 64, e.S0 - o ≤ v.toNat → v.toNat < e.S0 - o + 8 → y.mem v = c.core.mem v := by
      intro v hv1 hv2
      apply hy.stk v
      · rw [hsp, hg.sp, toNat_ofNat_lt (by omega)]
        omega
      · omega
      · exact hout v.toNat hv1 hv2 (by omega)
    rw [readLE_same_on (m := c.core.mem) (e.S0 - o) 8 (by omega) hst, hm]
    exact h3
  · rw [hy.keep v hv, hm]
    exact hg.keep v hv

end

theorem allL_cs {p : Nat → Bool} (h : allL p csRegs = true) : ∀ j, 19 ≤ j → j ≤ 30 → p j = true := by
  intro j h1 h2
  have hl : ∀ k, k < 12 → p (19 + k) = true := by
    intro k hk
    have g : allL p [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] = true := h
    obtain ⟨g0, g⟩ := band_true g
    obtain ⟨g1, g⟩ := band_true g
    obtain ⟨g2, g⟩ := band_true g
    obtain ⟨g3, g⟩ := band_true g
    obtain ⟨g4, g⟩ := band_true g
    obtain ⟨g5, g⟩ := band_true g
    obtain ⟨g6, g⟩ := band_true g
    obtain ⟨g7, g⟩ := band_true g
    obtain ⟨g8, g⟩ := band_true g
    obtain ⟨g9, g⟩ := band_true g
    obtain ⟨g10, g⟩ := band_true g
    obtain ⟨g11, _⟩ := band_true g
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
      omega
    rcases hk' with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
    · exact g6
    · exact g7
    · exact g8
    · exact g9
    · exact g10
    · exact g11
  have e : j = 19 + (j - 19) := by omega
  rw [e]
  exact hl (j - 19) (by omega)

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {F : Fn} {Av : BitVec 64 → Prop} {R : BitVec 64}

theorem exit_regs {a : AS} {s : State} (hg : Gam e G keep m0 a s) (h : exitOK a = true) :
    s.SP_EL1 = BitVec.ofNat 64 e.S0 ∧ ∀ j, 19 ≤ j → j ≤ 30 → s.rX j = e.x j := by
  obtain ⟨h0, _⟩ := band_true h
  obtain ⟨h0, _⟩ := band_true h0
  obtain ⟨h0, _⟩ := band_true h0
  obtain ⟨h1, h2⟩ := band_true h0
  have hd : a.d = 0 := Nat.eq_of_beq_eq_true _ _ h1
  refine ⟨by rw [hg.sp, hd, Nat.sub_zero], fun j hj1 hj2 => ?_⟩
  have hj : (match look a.regs j with | .some k => k == j | .none => false) = true := allL_cs h2 j hj1 hj2
  cases hl : look a.regs j with
  | none => rw [hl] at hj; cases hj
  | some k =>
    rw [hl] at hj
    have hk : k = j := Nat.eq_of_beq_eq_true _ _ hj
    rw [hg.regs j k hl, hk]

theorem exit_cur {a : AS} (h : exitOK a = true) : a.cur = true := by
  obtain ⟨h0, _⟩ := band_true h
  obtain ⟨h0, _⟩ := band_true h0
  exact (band_true h0).2

theorem exit_d {a : AS} (h : exitOK a = true) : a.d = 0 := by
  obtain ⟨h0, _⟩ := band_true h
  obtain ⟨h0, _⟩ := band_true h0
  obtain ⟨h0, _⟩ := band_true h0
  exact Nat.eq_of_beq_eq_true _ _ (band_true h0).1

/-- A tail call that returned: the function returned. -/
theorem root_of_tail {pc t : Nat} {a : AS} {c0 c : XState} {y : State} {swt : Bool} {win : List (Nat × Nat)}
    (hR : R = e.x 30) (ht : TailAt e G keep m0 F pc a t c0 c) (hy : PostC e G keep swt win c.core y) :
    RootPost e G keep m0 R y := by
  obtain ⟨hsp, hcs⟩ := exit_regs ht.gam1 ht.ex
  have hcell : readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat := by
    cases hs : swt with
    | true => exact hy.cells hs
    | false =>
      rw [hy.cellk hs]
      exact ht.gam1.cur (exit_cur ht.ex)
  refine ⟨?_, hy.sp.trans hsp, fun j h1 h2 => (hy.cs j h1 h2).trans (hcs j h1 (by omega)), hy.el, hy.spsel, hy.il,
    hy.good, fun v hv => (hy.keep v hv).trans (ht.gam1.keep v hv), hy.tp.trans ht.gam1.tp, hcell⟩
  rw [hy.pc, hcs 30 (by decide) (by decide), hR]

/-- **One step keeps the invariant.** -/
theorem inv_step (hD : e.D = F.D) (hG : GOk e prot G F.B F.ws) (hp : Prot e prot keep)
    (hchk : checkList F F.cert = true) (hcon : Contracts e G keep m0 F Av R)
    (hR : R = e.x 30) {x x' : XState}
    (hi : Inv e G keep m0 F Av R x) (hxR : x.core.PC ≠ R) (hx : xstep x = .normal x')
    (hs : BodySafe G prot F x x') : Inv e G keep m0 F Av R x' := by
  rcases hi with ⟨pc, a, hl, hpc, hg⟩ | ⟨pc, a, t, c0, c, I, hc, hI, hIx, hne⟩ |
    ⟨pc, a, t, c0, c, I, hc, hI, hIx, hne⟩ | hr
  · have h1 : checkOne F pc a = true := lookAS_allL hchk hl
    unfold checkOne at h1
    cases hw : wordIn F.B F.ws pc with
    | none => rw [hw] at h1; cases h1
    | some w =>
      have hf := fetch_body hG hg hpc hw
      have hn := tf_sound (a1 := inl F.a1 pc) hG hp hg hpc hf hx (hs pc w hpc hw).1 (hs pc w hpc hw).2
      rw [hD] at hn
      have h2 := check_at hchk hl hw
      cases ht : tfW F.D pc (inl F.a1 pc) w a with
      | next a' =>
        rw [ht] at h2 hn
        obtain ⟨hpc', hg'⟩ := hn
        obtain ⟨b, hb, hgb⟩ := gam_leIn (gam_sp' hg' (taintNext w a a')) h2
        exact Or.inl ⟨pc + 4, b, hb, hpc', hgb⟩
      | br t =>
        rw [ht] at h2 hn
        obtain ⟨hpc', hg'⟩ := hn
        cases hlo : leIn F.cert t a with
        | true =>
          obtain ⟨b, hb, hgb⟩ := gam_leIn hg' hlo
          exact Or.inl ⟨t, b, hb, hpc', hgb⟩
        | false =>
          obtain ⟨h4, _, _, _⟩ := check_tail hchk hl hw ht hlo
          have htl : TailAt e G keep m0 F pc a t x x' := ⟨hl, hg, hpc, ⟨w, hw, ht⟩, h4, hpc', hg'⟩
          obtain ⟨I, hI⟩ := hcon.2 pc a t x x' htl
          by_cases hret : x'.core.PC = x'.core.rX 30
          · exact Or.inr (Or.inr (Or.inr (root_of_tail hR htl (hI.done x' hI.start hret).2)))
          · exact Or.inr (Or.inr (Or.inl ⟨pc, a, t, x, x', I, htl, hI, hI.start, hret⟩))
      | cbr t =>
        rw [ht] at h2 hn
        obtain ⟨hpc', hg'⟩ := hn
        obtain ⟨h3, h4⟩ := band_true h2
        rcases hpc' with hp1 | hp2
        · obtain ⟨b, hb, hgb⟩ := gam_leIn hg' h3
          exact Or.inl ⟨t, b, hb, hp1, hgb⟩
        · obtain ⟨b, hb, hgb⟩ := gam_leIn hg' h4
          exact Or.inl ⟨pc + 4, b, hb, hp2, hgb⟩
      | call t =>
        rw [ht] at hn
        have hcall : CallAt e G keep m0 F pc a t x x' := ⟨hl, hg, hpc, ⟨w, hw, ht⟩, hn⟩
        obtain ⟨I, hI⟩ := hcon.1 pc a t x x' hcall
        by_cases hret : x'.core.PC = x'.core.rX 30
        · obtain ⟨hrt, hpost⟩ := hI.done x' hI.start hret
          obtain ⟨hle, hwin, _, _⟩ := check_call hchk hl hw ht hrt
          obtain ⟨b, hb, hgb⟩ := gam_leIn (gam_after hp hcall hpost hwin) hle
          exact Or.inl ⟨pc + 4, b, hb, hpost.pc.trans hn.2.1, hgb⟩
        · exact Or.inr (Or.inl ⟨pc, a, t, x, x', I, hcall, hI, hI.start, hret⟩)
      | ret =>
        rw [ht] at h2 hn
        obtain ⟨hpc', hg'⟩ := hn
        obtain ⟨hsp, hcs⟩ := exit_regs hg' h2
        obtain ⟨_, hcs0⟩ := exit_regs hg h2
        refine Or.inr (Or.inr (Or.inr ⟨?_, hsp, fun j h1 h2 => hcs j h1 (by omega), hg'.el, hg'.spsel, hg'.il, hg'.good,
          hg'.keep, hg'.tp, hg'.cur (exit_cur h2)⟩))
        rw [hpc', hcs0 30 (by decide) (by decide), hR]
      | stop =>
        rw [ht] at hn
        exact hn.elim
      | bad =>
        rw [ht] at h2
        cases h2
  · have hIx' := hI.step x x' hIx hne hx
    by_cases hret : x'.core.PC = c.core.rX 30
    · obtain ⟨hrt, hpost⟩ := hI.done x' hIx' hret
      obtain ⟨w, hw, ht⟩ := hc.word
      obtain ⟨hle, hwin, _, _⟩ := check_call hchk hc.look hw ht hrt
      obtain ⟨b, hb, hgb⟩ := gam_leIn (gam_after hp hc hpost hwin) hle
      exact Or.inl ⟨pc + 4, b, hb, hpost.pc.trans hc.nxt.2.1, hgb⟩
    · exact Or.inr (Or.inl ⟨pc, a, t, c0, c, I, hc, hI, hIx', hret⟩)
  · have hIx' := hI.step x x' hIx hne hx
    by_cases hret : x'.core.PC = c.core.rX 30
    · exact Or.inr (Or.inr (Or.inr (root_of_tail hR hc (hI.done x' hIx' hret).2)))
    · exact Or.inr (Or.inr (Or.inl ⟨pc, a, t, c0, c, I, hc, hI, hIx', hret⟩))
  · exact absurd hr.pc hxR

/-- **The invariant holds along every run** that has not returned yet and
whose steps of the function itself satisfy A1. -/
theorem inv_run (hD : e.D = F.D) (hG : GOk e prot G F.B F.ws) (hp : Prot e prot keep)
    (hchk : checkList F F.cert = true) (hcon : Contracts e G keep m0 F Av R) (hR : R = e.x 30) :
    ∀ (n : Nat) (x y : XState), Inv e G keep m0 F Av R x → xrun n x = .normal y →
      Along (fun x x' => x.core.PC ≠ R ∧ BodySafe G prot F x x') n x →
      Inv e G keep m0 F Av R y := by
  intro n
  induction n with
  | zero =>
    intro x y hi hr _
    have e1 : XStepResult.normal x = .normal y := hr
    cases e1
    exact hi
  | succ n ih =>
    intro x y hi hr hal
    cases hs : xstep x with
    | normal x' =>
      rw [xrun_succ_of_step n hs] at hr
      obtain ⟨⟨h1, h2⟩, h3⟩ := hal x' hs
      exact ih x' y (inv_step hD hG hp hchk hcon hR hi h1 hs h2) hr h3
    | exception ex x' =>
      have e1 : xrun (n + 1) x = .exception ex x' := by
        show (match xstep x with
          | .normal x' => xrun n x'
          | .exception e x' => .exception e x') = _
        rw [hs]
      rw [e1] at hr
      cases hr

/-- Where the invariant meets the return address, the function returned. -/
theorem inv_done (hR : R = e.x 30) (hRB : ∀ pc a, lookAS F.cert pc = .some a → BitVec.ofNat 64 pc ≠ R) {y : XState}
    (hi : Inv e G keep m0 F Av R y) (hyR : y.core.PC = R) : RootPost e G keep m0 R y.core := by
  rcases hi with ⟨pc, a, hl, hpc, _⟩ | ⟨_, _, _, _, c, I, _, hI, hIy, hne⟩ | ⟨_, _, _, _, c, I, hc, hI, hIy, hne⟩ | hr'
  · exact absurd (hpc.symm.trans hyR) (hRB pc a hl)
  · exact absurd (Or.inl hyR) (hI.away y hIy hne)
  · obtain ⟨_, hcs⟩ := exit_regs hc.gam1 hc.ex
    exact absurd (hyR.trans (hR.trans (hcs 30 (by decide) (by decide)).symm)) hne
  · exact hr'

/-- Before it returns, the function (and every call it makes) stays away
from the addresses of `Av`. -/
theorem inv_away (hAv : ∀ pc a, lookAS F.cert pc = .some a → ¬ Av (BitVec.ofNat 64 pc)) {y : XState}
    (hi : Inv e G keep m0 F Av R y) (hyR : y.core.PC ≠ R) : ¬ Av y.core.PC := by
  rcases hi with ⟨pc, a, hl, hpc, _⟩ | ⟨_, _, _, _, c, I, _, hI, hIy, hne⟩ | ⟨_, _, _, _, c, I, _, hI, hIy, hne⟩ | hr'
  · rw [hpc]
    exact hAv pc a hl
  · exact fun h => hI.away y hIy hne (Or.inr h)
  · exact hI.away y hIy hne
  · exact absurd hr'.pc hyR

/-- **The discipline of a function on its bytes.** Its code and a
certificate that checks (`checkList`, by evaluation): from its entry `z`
(`PC = B`, `x30 = R`, the entry abstract state), every run that reaches
`R` — the first time, with A1 for the function's own stores and its calls
under their contracts — comes back with `SP`, `x19`–`x29` as at the
entry, EL1h, the translation context, and the kept bytes unchanged. -/
theorem disc_returns (hD : e.D = F.D) (hG : GOk e prot G F.B F.ws) (hp : Prot e prot keep)
    (hchk : checkList F F.cert = true) (hcon : Contracts e G keep m0 F Av R)
    (hR : R = e.x 30) (hRB : ∀ pc a, lookAS F.cert pc = .some a → BitVec.ofNat 64 pc ≠ R) {z : XState} {a0 : AS}
    (h0 : lookAS F.cert F.B = .some a0) (hz : z.core.PC = BitVec.ofNat 64 F.B) (hg0 : Gam e G keep m0 a0 z.core) :
    ∀ (n : Nat) (y : XState), xrun n z = .normal y →
      Along (fun x x' => x.core.PC ≠ R ∧ BodySafe G prot F x x') n z → y.core.PC = R →
      RootPost e G keep m0 R y.core := by
  intro n y hr hal hyR
  exact inv_done hR hRB (inv_run hD hG hp hchk hcon hR n z y (Or.inl ⟨F.B, a0, h0, hz, hg0⟩) hr hal) hyR

end

end PtOs.Disc
