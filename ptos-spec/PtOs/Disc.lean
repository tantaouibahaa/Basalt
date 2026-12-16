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
pseudo-registers `kTp` and `kCur`), and which registers may hold a value
derived from `SP` (`sp`, checked by `taintOk`, not used by the soundness
proof). Stores at `SP + imm` and at `TPIDR_EL1 + imm` into the `PerCpu`
are proved exactly; A1 is assumed only of the other stores the
certificate lists. The SIMD&FP instructions of the model's two extensions
are handled too (`tfP`, `tfS`).
`tf` is the transfer of one decoded instruction; `Sound` (this file) says
that every normal step of the model from a state the abstract state
describes (`Gam`) reaches a state the successor's abstract state
describes.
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

/-- The transfer of the instructions that are neither simple nor
through a register other than `SP`: `SP` adjustments, 64-bit loads and
stores at `SP + imm`, branches, calls and `RET`. -/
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
  | .LDST op size sg rs t n am ord =>
    if size = 3 ∧ sg = false ∧ rs = 64 ∧ n = 31 ∧ ord = false then
      (match am with
      | .imm off wb post =>
        if wb = false ∧ post = false then
          (match spOff a off 8 with
          | .some q =>
            (match op with
            | .STORE => .next (spStore a q t)
            | .LOAD => .next (spLoad a q t))
          | .none => .bad)
        else .bad
      | .reg _ _ _ => .bad)
    else .bad
  | .LDST_PAIR op size sg t t2 n off wb post =>
    if size = 3 ∧ sg = false ∧ n = 31 ∧ wb = false ∧ post = false then
      (match spOff a off 16 with
      | .some q =>
        (match op with
        | .STORE => .next (spStore (spStore a q t) (q - 8) t2)
        | .LOAD => .next (spLoad (spLoad a q t) (q - 8) t2))
      | .none => .bad)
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

/-- `MRS Xt, TPIDR_EL1`: `x_t` holds `TPIDR_EL1`. -/
def mrsTp (i : Instr) (r : List (Nat × Nat)) : List (Nat × Nat) :=
  match i with
  | .MRS t key => if key = tpKey ∧ t < 31 then (t, kTp) :: r else r
  | _ => r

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

/-- The transfer of one instruction (`a1`: A1 is assumed of the store at
this instruction, if it is one; otherwise a store not through `SP` must
be a `tpStore`). -/
def tfI (D pc : Nat) (a1 : Bool) (i : Instr) (a : AS) : TF :=
  match simpleDst i with
  | .some d => .next { a with regs := mrsTp i (del a.regs d) }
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

theorem mrsTp_cases (i : Instr) (r : List (Nat × Nat)) :
    mrsTp i r = r ∨ ∃ t, i = .MRS t tpKey ∧ t < 31 ∧ mrsTp i r = (t, kTp) :: r := by
  cases i with
  | MRS t key =>
    by_cases hk : key = tpKey ∧ t < 31
    · refine Or.inr ⟨t, by rw [hk.1], hk.2, ?_⟩
      show (if key = tpKey ∧ t < 31 then (t, kTp) :: r else r) = _
      rw [if_pos hk]
    · refine Or.inl ?_
      show (if key = tpKey ∧ t < 31 then (t, kTp) :: r else r) = _
      rw [if_neg hk]
  | _ => exact Or.inl rfl

theorem sound_simple (hG : GOk e prot G B ws) (hp : Prot e prot keep) {tr : Translator} {a : AS} {s s' : State}
    {i : Instr} {d : Nat} (hd : simpleDst i = .some d) (hx : exec false tr i s = .ok s') (hg : Gam e G keep m0 a s) :
    Gam e G keep m0 { a with regs := mrsTp i (del a.regs d) } s' ∧ s'.PC = s.PC + 4 := by
  have h := exec_simple (tr := tr) hg.el i d hd
  rw [hx] at h
  have hP := h.pre
  have g := gam_regEff (a' := { a with regs := del a.regs d }) hG hp hg h (fun v hv => absurd (congrFun hP.mem v) hv)
    rfl (fun j k hk => look_del hk) rfl (fun h => h)
  refine ⟨?_, h.pc⟩
  rcases mrsTp_cases i (del a.regs d) with e1 | ⟨t, e1, ht, e2⟩
  · rw [e1]
    exact g
  · rw [e2]
    apply gam_addReg g
    rw [e1, Arm64.exec_mrs tr s t tpKey s.sys.TPIDR_EL1 hg.el rfl] at hx
    cases hx
    show (s.wX t s.sys.TPIDR_EL1).rX t = _
    rw [rX_wX_same _ _ _ ht]
    exact hg.tp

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

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)}

/-- **The other instructions**: `SP` adjustments, `LDR`/`STR`/`LDP`/`STP`
of X registers at `SP + imm`, branches, calls, `RET` and the instructions
that always raise an exception. -/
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
  | LDST op size sg rs t n am ord =>
    by_cases hc : size = 3 ∧ sg = false ∧ rs = 64 ∧ n = 31 ∧ ord = false
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      subst h1 h2 h3 h4 h5
      cases am with
      | reg m ext sh => exact True.intro
      | imm off wb post =>
        by_cases hw : wb = false ∧ post = false
        · obtain ⟨h6, h7⟩ := hw
          subst h6 h7
          cases op with
          | STORE =>
            show NextS e G keep m0 pc a s s' (match spOff a off 8 with
              | .some q => .next (spStore a q t)
              | .none => .bad)
            cases hq : spOff a off 8 with
            | none => exact True.intro
            | some q =>
              obtain ⟨ha, hq8, hqd, hal⟩ := sp_addr hp hg hq
              have hA : (BitVec.ofNat 64 (e.S0 - q)).toNat = e.S0 - q := toNat_ofNat_lt (by omega)
              rw [exec_str tr s t 31 off _ ha (by rw [hA]; exact hal) (hgwr _ (by omega) (by omega))] at hx
              cases hx
              refine ⟨pc_four _ pc hpc, gam_spStore
                (s' := { s with mem := writeLE s.mem (BitVec.ofNat 64 (e.S0 - q)) (storeVal s t 8) 8, PC := s.PC + 4 })
                hG hp hg hq8 hqd t rfl (fun _ => rfl) ?_ rfl rfl⟩
              show writeLE s.mem _ (storeVal s t 8) 8 = _
              rw [storeVal_8]
          | LOAD =>
            show NextS e G keep m0 pc a s s' (match spOff a off 8 with
              | .some q => .next (spLoad a q t)
              | .none => .bad)
            cases hq : spOff a off 8 with
            | none => exact True.intro
            | some q =>
              obtain ⟨ha, hq8, hqd, hal⟩ := sp_addr hp hg hq
              have hA : (BitVec.ofNat 64 (e.S0 - q)).toNat = e.S0 - q := toNat_ofNat_lt (by omega)
              rw [exec_ldr tr s t 31 off _ (by cases (31 == t) <;> rfl) ha (by rw [hA]; exact hal)
                (hgrd _ (by omega) (by omega))] at hx
              cases hx
              obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s t (loadExt 8 false 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - q)) 8))
              refine ⟨?_, gam_pc (gam_spLoad hp hg hq8 hqd t f2 f3 f4 f5 (fun ht => ?_) (fun j hj => wX_rX_ne' s t j _ hj)) _⟩
              · show (s.wX t _).PC + 4 = _
                rw [f1]
                exact pc_four _ pc hpc
              · show (s.wX t _).rX t = _
                rw [rX_wX_same _ _ _ ht, loadExt_8']
        · show NextS e G keep m0 pc a s s' (if wb = false ∧ post = false then _ else .bad)
          rw [if_neg hw]
          exact True.intro
    · show NextS e G keep m0 pc a s s' (if size = 3 ∧ sg = false ∧ rs = 64 ∧ n = 31 ∧ ord = false then _ else .bad)
      rw [if_neg hc]
      exact True.intro
  | LDST_PAIR op size sg t t2 n off wb post =>
    by_cases hc : size = 3 ∧ sg = false ∧ n = 31 ∧ wb = false ∧ post = false
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      subst h1 h2 h3 h4 h5
      cases op with
      | STORE =>
        show NextS e G keep m0 pc a s s' (match spOff a off 16 with
          | .some q => .next (spStore (spStore a q t) (q - 8) t2)
          | .none => .bad)
        cases hq : spOff a off 16 with
        | none => exact True.intro
        | some q =>
          obtain ⟨ha, hq16, hqd, hal⟩ := sp_addr hp hg hq
          have hA : (BitVec.ofNat 64 (e.S0 - q)).toNat = e.S0 - q := toNat_ofNat_lt (by omega)
          have hA2 : (BitVec.ofNat 64 (e.S0 - (q - 8))).toNat = e.S0 - (q - 8) := toNat_ofNat_lt (by omega)
          have ha2 : BitVec.ofNat 64 (e.S0 - q) + BitVec.ofNat 64 (2 ^ 3) = BitVec.ofNat 64 (e.S0 - (q - 8)) := by
            rw [ofNat_add_ofNat]
            exact congrArg (BitVec.ofNat 64) (by omega)
          rw [exec_stp tr s 3 t t2 31 off _ _ ha ha2 (by rw [hA]; exact hal) (by rw [hA2]; omega)
            (hgwr _ (by omega) (by omega)) (hgwr _ (by omega) (by omega))] at hx
          cases hx
          refine ⟨pc_four _ pc hpc, ?_⟩
          have g1 := gam_spStore (s' := { s with mem := writeLE s.mem (BitVec.ofNat 64 (e.S0 - q)) (s.rX t).toNat 8 })
            hG hp hg (by omega) hqd t rfl (fun _ => rfl) rfl rfl rfl
          refine gam_spStore (s' := { s with mem := writeLE (writeLE s.mem (BitVec.ofNat 64 (e.S0 - q)) (storeVal s t (2 ^ 3))
              (2 ^ 3)) (BitVec.ofNat 64 (e.S0 - (q - 8))) (storeVal s t2 (2 ^ 3)) (2 ^ 3), PC := s.PC + 4 })
            hG hp g1 (by omega) (by show q - 8 ≤ a.d; omega) t2 rfl (fun _ => rfl) ?_ rfl rfl
          show writeLE (writeLE s.mem _ (storeVal s t (2 ^ 3)) (2 ^ 3)) _ (storeVal s t2 (2 ^ 3)) (2 ^ 3) = _
          rw [storeVal_8, storeVal_8]
          rfl
      | LOAD =>
        show NextS e G keep m0 pc a s s' (match spOff a off 16 with
          | .some q => .next (spLoad (spLoad a q t) (q - 8) t2)
          | .none => .bad)
        cases hq : spOff a off 16 with
        | none => exact True.intro
        | some q =>
          obtain ⟨ha, hq16, hqd, hal⟩ := sp_addr hp hg hq
          have hA : (BitVec.ofNat 64 (e.S0 - q)).toNat = e.S0 - q := toNat_ofNat_lt (by omega)
          have hA2 : (BitVec.ofNat 64 (e.S0 - (q - 8))).toNat = e.S0 - (q - 8) := toNat_ofNat_lt (by omega)
          have ha2 : BitVec.ofNat 64 (e.S0 - q) + BitVec.ofNat 64 (2 ^ 3) = BitVec.ofNat 64 (e.S0 - (q - 8)) := by
            rw [ofNat_add_ofNat]
            exact congrArg (BitVec.ofNat 64) (by omega)
          rw [exec_ldp tr s 3 t t2 31 off _ _ ha ha2 (by rw [hA]; exact hal) (by rw [hA2]; omega)
            (hgrd _ (by omega) (by omega)) (hgrd _ (by omega) (by omega))] at hx
          cases hx
          have v1e : loadExt (2 ^ 3) false (if 3 == 3 then 64 else 32) (readLE s.mem (BitVec.ofNat 64 (e.S0 - q)) (2 ^ 3)) =
              BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - q)) 8) := loadExt_8' _
          have v2e : loadExt (2 ^ 3) false (if 3 == 3 then 64 else 32)
              (readLE s.mem (BitVec.ofNat 64 (e.S0 - (q - 8))) (2 ^ 3)) =
              BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (q - 8))) 8) := loadExt_8' _
          rw [v1e, v2e]
          obtain ⟨f1, f2, f3, f4, f5⟩ := wX_fields s t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - q)) 8))
          have g1 := gam_spLoad (s' := s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - q)) 8)))
            hp hg (by omega) hqd t f2 f3 f4 f5 (fun ht => rX_wX_same _ _ _ ht) (fun j hj => wX_rX_ne' s t j _ hj)
          obtain ⟨g1', g2', g3', g4', g5'⟩ := wX_fields (s.wX t (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - q)) 8)))
            t2 (BitVec.ofNat 64 (readLE s.mem (BitVec.ofNat 64 (e.S0 - (q - 8))) 8))
          refine ⟨?_, ?_⟩
          · show ((s.wX t _).wX t2 _).PC + 4 = _
            rw [g1', f1]
            exact pc_four _ pc hpc
          · refine gam_pc (gam_spLoad hp g1 (by omega) (by show q - 8 ≤ a.d; omega) t2 g2' g3' g4' g5' (fun ht => ?_)
              (fun j hj => wX_rX_ne' _ t2 j _ hj)) _
            show ((s.wX t _).wX t2 _).rX t2 = _
            rw [rX_wX_same _ _ _ ht, f3]
    · show NextS e G keep m0 pc a s s' (if size = 3 ∧ sg = false ∧ n = 31 ∧ wb = false ∧ post = false then _ else .bad)
      rw [if_neg hc]
      exact True.intro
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

/-- What a call keeps: `SP`, the slots, `x19`–`x29`, and
`PerCpu::current` (`sw`: a call of the context switch, which returns with
`PerCpu::current` back at its entry value). -/
def afterCall (a : AS) (sw : Bool) : AS := { a with regs := keepCS a.regs, cur := a.cur || sw }

/-- The registers that must hold their entry values at the return: `x19`–`x30`. -/
def csRegs : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

/-- The state at `RET`: `SP` back at `SP₀`, `x19`–`x30` as at the entry,
`PerCpu::current` at its entry value, no register derived from `SP`. -/
def exitOK (a : AS) : Bool :=
  a.d == 0 && allL (fun (j : Nat) => match look a.regs j with | .some k => k == j | .none => false) csRegs && a.cur &&
    emptyL a.sp

/-! ### Provenance: values derived from `SP`

`AS.sp` over-approximates the registers that may hold a value computed
from `SP` (`ADD Xd, SP, …`, `MOV Xd, SP`, and conservatively every
register written by data processing while some register is so derived).
The check requires that no load or store goes through such a register
(other than `SP` itself), that no such register is stored, and that none
is live at a call that returns, at a tail call or at `RET`: a pointer into
the function's own frame never escapes it, and every store through a
register is through a pointer the function did not derive from its `SP`.
This is a property of the code that the check establishes; the model has
no provenance, so it is not used by the soundness proof (`Gam` says
nothing about `sp`). -/

/-- The instruction reads `SP`. -/
def readsSP : Instr → Bool
  | .ADD_SUB_IMM _ _ _ _ n _ => n == 31
  | .ADD_SUB_EXT _ _ _ _ n _ _ _ => n == 31
  | _ => false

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

/-- The registers that may hold a value derived from `SP` after the word. -/
def taintNext (w : BitVec 32) (a : AS) : List Nat :=
  match decodeFpPair w with
  | .some _ => a.sp
  | .none =>
    match simpleDst (decode w) with
    | .some d => if d < 31 && (readsSP (decode w) || !emptyL a.sp) then d :: rmL a.sp d else rmL a.sp d
    | .none => rmAll a.sp (loadedRegs (decode w))

/-- The base register of a load or store of the second extension. -/
def simdBase : SimdOp → Nat
  | .ldstQ _ _ n _ => n
  | .dupD _ _ _ => 31
  | .dpairWb _ _ _ n _ _ => n

/-- No access through, and no store of, a register that may hold a value
derived from `SP`. -/
def taintOk (w : BitVec 32) (a : AS) : Bool :=
  match decodeFpPair w with
  | .some i => !(i.n < 31 && inl a.sp i.n)
  | .none =>
    match decodeSimd w with
    | .some j => !(simdBase j < 31 && inl a.sp (simdBase j))
    | .none =>
      match simpleDst (decode w) with
      | .some _ => true
      | .none =>
        (match baseReg (decode w) with
          | .some n => !(n < 31 && inl a.sp n)
          | .none => true) && allL (fun t => !inl a.sp t) (storedRegs (decode w))

/-- The word of `ws` (at `B`) at `pc`, if `pc` is one of its words. -/
def wordIn (B : Nat) (ws : List (BitVec 32)) (pc : Nat) : Option (BitVec 32) :=
  if B ≤ pc && pc < B + 4 * ws.length && (pc - B) % 4 == 0 then .some (wordAt ws ((pc - B) / 4)) else .none

/-- The outcome of the transfer, checked against the certificate. -/
def checkTF (D B : Nat) (ws : List (BitVec 32)) (cert : List (Nat × AS)) (rets sw : Option Nat → Bool) (pc : Nat)
    (w : BitVec 32) (a : AS) : TF → Bool
  | .next a' => leIn cert (pc + 4) { a' with sp := taintNext w a }
  | .br t => leIn cert t a || (exitOK a && rets (.some t) && !(wordIn B ws t).isSome)
  | .cbr t => leIn cert t a && leIn cert (pc + 4) a
  | .call t => if rets t then emptyL a.sp && leIn cert (pc + 4) (afterCall a (sw t)) else true
  | .ret => exitOK a
  | .stop => true
  | .bad => false

/-- **The check of one instruction**: its transfer leads to states the
certificate covers (`rets t`: the call of `t` returns; `sw t`: `t` is the
context switch; `a1`: the stores A1 is assumed of). -/
def checkOne (D B : Nat) (ws : List (BitVec 32)) (cert : List (Nat × AS)) (rets sw : Option Nat → Bool) (a1 : List Nat)
    (pc : Nat) (a : AS) : Bool :=
  match wordIn B ws pc with
  | .none => false
  | .some w => taintOk w a && checkTF D B ws cert rets sw pc w a (tfW D pc (inl a1 pc) w a)

/-- The check of a list of certificate entries. -/
def checkList (D B : Nat) (ws : List (BitVec 32)) (cert : List (Nat × AS)) (rets sw : Option Nat → Bool) (a1 : List Nat)
    (l : List (Nat × AS)) : Bool :=
  allL (fun (p : Nat × AS) => checkOne D B ws cert rets sw a1 p.1 p.2) l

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

/-- The state `y` where a call entered in `c` returns: AAPCS64 (`PC = x30`,
`SP` and `x19`–`x29` as at the entry), EL1h, the translation context, the
kept bytes, the caller's frame (`[SP, SP₀)`) and `TPIDR_EL1` unchanged,
and `PerCpu::current` unchanged, or (`sw`: the context switch, which
returns when this thread runs again) back at the root's entry value. -/
structure PostC (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (sw : Bool) (c y : State) : Prop where
  pc : y.PC = c.rX 30
  sp : y.SP_EL1 = c.SP_EL1
  cs : ∀ j, 19 ≤ j → j ≤ 29 → y.rX j = c.rX j
  el : y.PSTATE.EL = .EL1
  spsel : y.PSTATE.SPSel = true
  il : y.PSTATE.IL = false
  good : ∃ r W, Ctx r W y ∧ G r W
  keep : ∀ v : BitVec 64, keep v.toNat → y.mem v = c.mem v
  stk : ∀ v : BitVec 64, c.SP_EL1.toNat ≤ v.toNat → v.toNat < e.S0 → y.mem v = c.mem v
  tp : y.sys.TPIDR_EL1 = c.sys.TPIDR_EL1
  cellk : sw = false → readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = readLE c.mem (BitVec.ofNat 64 (e.P + 8)) 8
  cells : sw = true → readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat

/-- **The contract of a call** entered in `c`, as an invariant `I` of the
states it runs through until it returns: if it returns (`PC = x30`) it
returns as `PostC` says, and only if `rets` (a sink never returns); before
that it never reaches `R` (the root's return address). -/
structure CalleeI (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (R : BitVec 64) (rets sw : Bool)
    (c : XState) (I : XState → Prop) : Prop where
  start : I c
  step : ∀ y y', I y → y.core.PC ≠ c.core.rX 30 → xstep y = .normal y' → I y'
  done : ∀ y, I y → y.core.PC = c.core.rX 30 → rets = true ∧ PostC e G keep sw c.core y.core
  away : ∀ y, I y → y.core.PC ≠ c.core.rX 30 → y.core.PC ≠ R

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
    (B : Nat) (ws : List (BitVec 32)) (cert : List (Nat × AS)) (a1 : List Nat) (pc : Nat) (a : AS) (t : Option Nat)
    (c0 c : XState) : Prop where
  look : lookAS cert pc = .some a
  gam : Gam e G keep m0 a c0.core
  pc0 : c0.core.PC = BitVec.ofNat 64 pc
  word : ∃ w, wordIn B ws pc = .some w ∧ tfW e.D pc (inl a1 pc) w a = .call t
  nxt : NextS e G keep m0 pc a c0.core c.core (.call t)

/-- The tail call made from `c0` (at `pc`, abstract state `a`, `SP` and the
callee-saved registers as at the entry) entered `c`, at `t`. -/
structure TailAt (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8)
    (B : Nat) (ws : List (BitVec 32)) (cert : List (Nat × AS)) (a1 : List Nat) (pc : Nat) (a : AS) (t : Nat)
    (c0 c : XState) : Prop where
  look : lookAS cert pc = .some a
  gam : Gam e G keep m0 a c0.core
  pc0 : c0.core.PC = BitVec.ofNat 64 pc
  word : ∃ w, wordIn B ws pc = .some w ∧ tfW e.D pc (inl a1 pc) w a = .br t
  ex : exitOK a = true
  pc1 : c.core.PC = BitVec.ofNat 64 t
  gam1 : Gam e G keep m0 a c.core

/-- The invariant of a run of the function from its entry: at one of its
instructions with the certificate's abstract state, inside a call it made
(under the callee's invariant), inside a function it tail-called, or
returned. -/
def Inv (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8) (B : Nat)
    (ws : List (BitVec 32)) (cert : List (Nat × AS)) (rets sw : Option Nat → Bool) (a1 : List Nat) (R : BitVec 64)
    (x : XState) : Prop :=
  (∃ pc a, lookAS cert pc = .some a ∧ x.core.PC = BitVec.ofNat 64 pc ∧ Gam e G keep m0 a x.core) ∨
  (∃ pc a t c0 c I, CallAt e G keep m0 B ws cert a1 pc a t c0 c ∧ CalleeI e G keep R (rets t) (sw t) c I ∧ I x ∧
    x.core.PC ≠ c.core.rX 30) ∨
  (∃ pc a t c0 c I, TailAt e G keep m0 B ws cert a1 pc a t c0 c ∧ CalleeI e G keep R (rets (.some t)) (sw (.some t)) c I ∧
    I x ∧ x.core.PC ≠ c.core.rX 30) ∨
  RootPost e G keep m0 R x.core

/-- **Assumption: the calls and tail calls the function makes satisfy
their contracts.** -/
def Contracts (e : Env) (G : State → (Nat → Prop) → Prop) (keep : Nat → Prop) (m0 : BitVec 64 → BitVec 8) (B : Nat)
    (ws : List (BitVec 32)) (cert : List (Nat × AS)) (rets sw : Option Nat → Bool) (a1 : List Nat) (R : BitVec 64) :
    Prop :=
  (∀ pc a t c0 c, CallAt e G keep m0 B ws cert a1 pc a t c0 c → ∃ I, CalleeI e G keep R (rets t) (sw t) c I) ∧
  (∀ pc a t c0 c, TailAt e G keep m0 B ws cert a1 pc a t c0 c →
    ∃ I, CalleeI e G keep R (rets (.some t)) (sw (.some t)) c I)

/-- **Assumptions A1 and A2 on a step of the function itself**: a store it
makes at one of the instructions `a1` (the stores through a register
other than `SP` that are not `TPIDR_EL1 + imm` stores into the `PerCpu`)
changes no protected byte, and a `TTBR0_EL1` it writes keeps the
translation context. -/
def BodySafe (G : State → (Nat → Prop) → Prop) (prot : Nat → Prop) (B : Nat) (ws : List (BitVec 32)) (a1 : List Nat)
    (x x' : XState) : Prop :=
  ∀ pc w, x.core.PC = BitVec.ofNat 64 pc → wordIn B ws pc = .some w →
    (inl a1 pc = true → StoreSafe prot x.core x'.core) ∧ TtbrSafe G (decode w) x'.core

/-- The predicate along every step of a run of `n` steps. -/
def Along (P : XState → XState → Prop) : Nat → XState → Prop
  | 0, _ => True
  | n + 1, x => ∀ x', xstep x = .normal x' → P x x' ∧ Along P n x'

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

section
variable {e : Env} {G : State → (Nat → Prop) → Prop} {keep prot : Nat → Prop} {m0 : BitVec 64 → BitVec 8}
  {B : Nat} {ws : List (BitVec 32)} {cert : List (Nat × AS)} {rets sw : Option Nat → Bool} {a1 : List Nat}
  {R : BitVec 64}

theorem fetch_body (hG : GOk e prot G B ws) {a : AS} {s : State} (hg : Gam e G keep m0 a s) {pc : Nat} {w : BitVec 32}
    (hpc : s.PC = BitVec.ofNat 64 pc) (hw : wordIn B ws pc = .some w) : fetch (translate s) s = .ok w := by
  obtain ⟨k, hk, hpk, hwk⟩ := wordIn_some hw
  obtain ⟨r, W, hc, hgw⟩ := hg.good
  rw [hpk] at hpc
  exact code_fetch (hG.code r W hgw) hc k hk w hwk hpc

/-- The state where a call returned, in the caller's terms. -/
theorem gam_after {pc : Nat} {t : Option Nat} {a : AS} {c0 c : XState} {y : State} (hp : Prot e prot keep)
    (hc : CallAt e G keep m0 B ws cert a1 pc a t c0 c) (hy : PostC e G keep (sw t) c.core y) :
    Gam e G keep m0 (afterCall a (sw t)) y := by
  have hg := hc.gam
  obtain ⟨_, _, hsp, hx, hm, hps, hsys⟩ := hc.nxt
  have hdD := hg.dle
  have hDS := hp.dle
  have hlt := hp.lt
  have hcur : (afterCall a (sw t)).cur = true → readLE y.mem (BitVec.ofNat 64 (e.P + 8)) 8 = (e.x kCur).toNat := by
    intro hcu
    cases hs : sw t with
    | true => exact hy.cells hs
    | false =>
      have hcu' : (a.cur || sw t) = true := hcu
      rw [hs] at hcu'
      have hac : a.cur = true := by cases ha : a.cur; rw [ha] at hcu'; cases hcu'; rfl
      rw [hy.cellk hs, hm]
      exact hg.cur hac
  refine ⟨?_, hg.dle, fun j k hk => ?_, fun o k hk => ?_, hy.el, hy.spsel, hy.il, hy.good, fun v hv => ?_,
    by rw [hy.tp, hsys]; exact hg.tp, hcur⟩
  · exact hy.sp.trans (hsp.trans hg.sp)
  · obtain ⟨h1, h2, h3⟩ := look_keepCS hk
    rw [hy.cs j h1 h2, hx j (by omega)]
    exact hg.regs j k h3
  · obtain ⟨h1, h2, h3⟩ := hg.slots o k hk
    refine ⟨h1, h2, ?_⟩
    have hst : ∀ v : BitVec 64, e.S0 - o ≤ v.toNat → v.toNat < e.S0 - o + 8 → y.mem v = c.core.mem v := by
      intro v hv1 hv2
      apply hy.stk v
      · rw [hsp, hg.sp, toNat_ofNat_lt (by omega)]
        omega
      · omega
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
  {B : Nat} {ws : List (BitVec 32)} {cert : List (Nat × AS)} {rets sw : Option Nat → Bool} {a1 : List Nat}
  {R : BitVec 64}

theorem exit_regs {a : AS} {s : State} (hg : Gam e G keep m0 a s) (h : exitOK a = true) :
    s.SP_EL1 = BitVec.ofNat 64 e.S0 ∧ ∀ j, 19 ≤ j → j ≤ 30 → s.rX j = e.x j := by
  obtain ⟨h0, _⟩ := band_true h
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
  exact (band_true h0).2

/-- The check of the instruction at `pc`, by its outcome. -/
theorem check_at (hchk : checkList e.D B ws cert rets sw a1 cert = true) {pc : Nat} {a : AS} {w : BitVec 32}
    (hl : lookAS cert pc = .some a) (hw : wordIn B ws pc = .some w) :
    checkTF e.D B ws cert rets sw pc w a (tfW e.D pc (inl a1 pc) w a) = true := by
  have h1 : checkOne e.D B ws cert rets sw a1 pc a = true := lookAS_allL hchk hl
  unfold checkOne at h1
  rw [hw] at h1
  exact (band_true h1).2

/-- What the check says of the call at `pc` when it returns. -/
theorem check_call (hchk : checkList e.D B ws cert rets sw a1 cert = true) {pc : Nat} {t : Option Nat} {a : AS}
    {w : BitVec 32} (hl : lookAS cert pc = .some a) (hw : wordIn B ws pc = .some w)
    (ht : tfW e.D pc (inl a1 pc) w a = .call t) (hr : rets t = true) :
    leIn cert (pc + 4) (afterCall a (sw t)) = true := by
  have h2 := check_at hchk hl hw
  rw [ht] at h2
  have h3 : (if rets t = true then emptyL a.sp && leIn cert (pc + 4) (afterCall a (sw t)) else true) = true := h2
  rw [if_pos hr] at h3
  exact (band_true h3).2

/-- A tail call that returned: the function returned. -/
theorem root_of_tail {pc t : Nat} {a : AS} {c0 c : XState} {y : State} {swt : Bool} (hR : R = e.x 30)
    (ht : TailAt e G keep m0 B ws cert a1 pc a t c0 c) (hy : PostC e G keep swt c.core y) : RootPost e G keep m0 R y := by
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
theorem inv_step (hG : GOk e prot G B ws) (hp : Prot e prot keep)
    (hchk : checkList e.D B ws cert rets sw a1 cert = true) (hcon : Contracts e G keep m0 B ws cert rets sw a1 R)
    (hR : R = e.x 30) {x x' : XState}
    (hi : Inv e G keep m0 B ws cert rets sw a1 R x) (hxR : x.core.PC ≠ R) (hx : xstep x = .normal x')
    (hs : BodySafe G prot B ws a1 x x') : Inv e G keep m0 B ws cert rets sw a1 R x' := by
  rcases hi with ⟨pc, a, hl, hpc, hg⟩ | ⟨pc, a, t, c0, c, I, hc, hI, hIx, hne⟩ |
    ⟨pc, a, t, c0, c, I, hc, hI, hIx, hne⟩ | hr
  · have h1 : checkOne e.D B ws cert rets sw a1 pc a = true := lookAS_allL hchk hl
    unfold checkOne at h1
    cases hw : wordIn B ws pc with
    | none => rw [hw] at h1; cases h1
    | some w =>
      have hf := fetch_body hG hg hpc hw
      have hn := tf_sound (a1 := inl a1 pc) hG hp hg hpc hf hx (hs pc w hpc hw).1 (hs pc w hpc hw).2
      have h2 := check_at hchk hl hw
      cases ht : tfW e.D pc (inl a1 pc) w a with
      | next a' =>
        rw [ht] at h2 hn
        obtain ⟨hpc', hg'⟩ := hn
        obtain ⟨b, hb, hgb⟩ := gam_leIn (gam_sp' hg' (taintNext w a)) h2
        exact Or.inl ⟨pc + 4, b, hb, hpc', hgb⟩
      | br t =>
        rw [ht] at h2 hn
        obtain ⟨hpc', hg'⟩ := hn
        rcases bor_true h2 with h3 | h3
        · obtain ⟨b, hb, hgb⟩ := gam_leIn hg' h3
          exact Or.inl ⟨t, b, hb, hpc', hgb⟩
        · obtain ⟨h45, _⟩ := band_true h3
          obtain ⟨h4, _⟩ := band_true h45
          have htl : TailAt e G keep m0 B ws cert a1 pc a t x x' := ⟨hl, hg, hpc, ⟨w, hw, ht⟩, h4, hpc', hg'⟩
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
        have hcall : CallAt e G keep m0 B ws cert a1 pc a t x x' := ⟨hl, hg, hpc, ⟨w, hw, ht⟩, hn⟩
        obtain ⟨I, hI⟩ := hcon.1 pc a t x x' hcall
        by_cases hret : x'.core.PC = x'.core.rX 30
        · obtain ⟨hrt, hpost⟩ := hI.done x' hI.start hret
          obtain ⟨b, hb, hgb⟩ := gam_leIn (gam_after hp hcall hpost) (check_call hchk hl hw ht hrt)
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
      obtain ⟨b, hb, hgb⟩ := gam_leIn (gam_after hp hc hpost) (check_call hchk hc.look hw ht hrt)
      exact Or.inl ⟨pc + 4, b, hb, hpost.pc.trans hc.nxt.2.1, hgb⟩
    · exact Or.inr (Or.inl ⟨pc, a, t, c0, c, I, hc, hI, hIx', hret⟩)
  · have hIx' := hI.step x x' hIx hne hx
    by_cases hret : x'.core.PC = c.core.rX 30
    · exact Or.inr (Or.inr (Or.inr (root_of_tail hR hc (hI.done x' hIx' hret).2)))
    · exact Or.inr (Or.inr (Or.inl ⟨pc, a, t, c0, c, I, hc, hI, hIx', hret⟩))
  · exact absurd hr.pc hxR

/-- **The invariant holds along every run** that has not returned yet and
whose steps of the function itself satisfy A1. -/
theorem inv_run (hG : GOk e prot G B ws) (hp : Prot e prot keep)
    (hchk : checkList e.D B ws cert rets sw a1 cert = true) (hcon : Contracts e G keep m0 B ws cert rets sw a1 R)
    (hR : R = e.x 30) :
    ∀ (n : Nat) (x y : XState), Inv e G keep m0 B ws cert rets sw a1 R x → xrun n x = .normal y →
      Along (fun x x' => x.core.PC ≠ R ∧ BodySafe G prot B ws a1 x x') n x →
      Inv e G keep m0 B ws cert rets sw a1 R y := by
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
      exact ih x' y (inv_step hG hp hchk hcon hR hi h1 hs h2) hr h3
    | exception ex x' =>
      have e1 : xrun (n + 1) x = .exception ex x' := by
        show (match xstep x with
          | .normal x' => xrun n x'
          | .exception e x' => .exception e x') = _
        rw [hs]
      rw [e1] at hr
      cases hr

/-- **The discipline of a function on its bytes.** Its code `ws` at `B`
and a certificate `cert` that checks (`checkList`, by evaluation): from its
entry `z` (`PC = B`, `x30 = R`, the entry abstract state), every run that
reaches `R` — the first time, with A1 for the function's own stores and its
calls under their contracts — comes back with `SP`, `x19`–`x29` as at the
entry, EL1h, the translation context, and the kept bytes unchanged. -/
theorem disc_returns (hG : GOk e prot G B ws) (hp : Prot e prot keep)
    (hchk : checkList e.D B ws cert rets sw a1 cert = true) (hcon : Contracts e G keep m0 B ws cert rets sw a1 R)
    (hR : R = e.x 30) (hRB : ∀ pc a, lookAS cert pc = .some a → BitVec.ofNat 64 pc ≠ R) {z : XState} {a0 : AS}
    (h0 : lookAS cert B = .some a0) (hz : z.core.PC = BitVec.ofNat 64 B) (hg0 : Gam e G keep m0 a0 z.core) :
    ∀ (n : Nat) (y : XState), xrun n z = .normal y →
      Along (fun x x' => x.core.PC ≠ R ∧ BodySafe G prot B ws a1 x x') n z → y.core.PC = R →
      RootPost e G keep m0 R y.core := by
  intro n y hr hal hyR
  rcases inv_run hG hp hchk hcon hR n z y (Or.inl ⟨B, a0, h0, hz, hg0⟩) hr hal with
    ⟨pc, a, hl, hpc, _⟩ | ⟨_, _, _, _, c, I, _, hI, hIy, hne⟩ | ⟨_, _, _, _, c, I, _, hI, hIy, hne⟩ | hr'
  · exact absurd (hpc.symm.trans hyR) (hRB pc a hl)
  · exact absurd hyR (hI.away y hIy hne)
  · exact absurd hyR (hI.away y hIy hne)
  · exact hr'

end

end PtOs.Disc
