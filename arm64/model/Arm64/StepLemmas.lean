/-!
# What one EL0 instruction can change

`stepWith_el0`: from a state at EL0, one step of the model (any
translator `tr`, either exclusive-monitor outcome) either completes with
`Frame0 W s s'`, or takes an exception and the new state is exactly
`takeException s e`: `execWord` discards the partial effects of a
faulting instruction and enters the handler from the state before it.

`Frame0 W s s'` says the instruction kept the exception level, `SP_EL1`,
every system register EL0 cannot write (`el0Sys`: only `TPIDR_EL0`,
`FPCR`, `FPSR`, the EL0 timer registers and `PMCR_EL0` may change, and
only when `el0Access` allows it) and the TLB, and changed memory only at
bytes satisfying `W`. The hypotheses `StoreIn tr W` and `ExclIn tr W` say
which bytes a store of 1, 2, 4 or 8 bytes through `tr` may change; the
pt-os proof discharges them from the isolation theorem.

`exec_el0` is the case analysis of `exec`, grouped by effect, each case
closed by a few combinators (`frame0_*`, `resOk_*`) rather than by
unfolding the instruction:

* data processing writes registers and NZCV (`frame0_wX`,
  `frame0_wXSP`, `frame0_setNZCV`);
* branches write the PC and X30;
* loads write registers (`LDXR` also the exclusive monitor);
* stores go through `memWrite` (`memWrite_frame`; pairs are two such
  stores), `STXR` through an aligned `writeLE` at the address `tr` gives
  for writing (`exec_stxr`);
* `MRS`/`MSR` pass `sysGate`: an `MSR` that `el0Access` allows names an
  EL0 register (`el0Access_write`, by evaluating the access check on each
  key) and `sysWrite` on those keys changes only EL0 state
  (`sysWrite_el0`); `MSR DAIFSet/DAIFClr` change PSTATE.DAIF;
  `MSR SPSel`, `ERET` and `TLBI` are UNDEFINED at EL0;
* `SVC`, `BRK` and `UNDEFINED` raise exceptions.

`decode_sizes`: every memory instruction the decoder produces has
`size < 4` (accesses of 1, 2, 4 or 8 bytes), by case analysis of the
decoder's branches.
-/

import Arm64.Proofs

namespace Arm64.Proofs

open Arm64

/-! ## The frame of an EL0 instruction -/

/-- The system registers with the EL0-writable ones (`TPIDR_EL0`, `FPCR`,
`FPSR`, the EL0 timer registers and `PMCR_EL0`) taken from `r'`, every
other one from `r`. `r' = el0Sys r r'` says that `r'` differs from `r`
only in EL0 registers. -/
def el0Sys (r r' : SysRegs) : SysRegs :=
  { r with TPIDR_EL0 := r'.TPIDR_EL0, FPCR := r'.FPCR, FPSR := r'.FPSR, CNTP_CTL_EL0 := r'.CNTP_CTL_EL0,
    CNTP_CVAL_EL0 := r'.CNTP_CVAL_EL0, CNTV_CTL_EL0 := r'.CNTV_CTL_EL0, CNTV_CVAL_EL0 := r'.CNTV_CVAL_EL0,
    PMCR_EL0 := r'.PMCR_EL0 }

/-- `s'` is `s` after EL0 work: same exception level, `SP_EL1`, EL1
system registers and TLB, and memory changed only at bytes satisfying
`W`. -/
structure Frame0 (W : BitVec 64 → Prop) (s s' : State) : Prop where
  el : s'.PSTATE.EL = s.PSTATE.EL
  sp1 : s'.SP_EL1 = s.SP_EL1
  sys : s'.sys = el0Sys s.sys s'.sys
  tlb : s'.tlb = s.tlb
  mem : ∀ x, ¬s'.mem x = s.mem x → W x

/-- `P` holds of the result, if there is one. -/
def ResOk {α : Type} (P : α → Prop) : Res α → Prop
  | .ok a => P a
  | .exc _ => True

theorem frame0_refl {W : BitVec 64 → Prop} (s : State) : Frame0 W s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => absurd rfl h⟩

theorem frame0_trans {W : BitVec 64 → Prop} {s s1 s2 : State} (h1 : Frame0 W s s1) (h2 : Frame0 W s1 s2) :
    Frame0 W s s2 := by
  refine ⟨h2.el.trans h1.el, h2.sp1.trans h1.sp1, ?_, h2.tlb.trans h1.tlb, ?_⟩
  · have e := h2.sys
    rw [h1.sys] at e
    exact e
  · intro x hx
    by_cases h : s2.mem x = s1.mem x
    · exact h1.mem x (fun h' => hx (h.trans h'))
    · exact h2.mem x h

theorem frame0_next {W : BitVec 64 → Prop} {s a : State} (h : Frame0 W s a) : Frame0 W s a.next :=
  ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩

theorem frame0_wX {W : BitVec 64 → Prop} {s a : State} {n : Nat} {v : BitVec 64} (h : Frame0 W s a) :
    Frame0 W s (a.wX n v) := by
  unfold State.wX
  split
  · exact ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩
  · exact h

theorem frame0_wXSP {W : BitVec 64 → Prop} {s a : State} {n : Nat} {v : BitVec 64} (hel : s.PSTATE.EL = .EL0)
    (h : Frame0 W s a) : Frame0 W s (a.wXSP n v) := by
  unfold State.wXSP
  split
  · exact frame0_wX h
  · unfold State.wSP
    rw [h.el, hel]
    exact ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩

theorem frame0_setNZCV {W : BitVec 64 → Prop} {s a : State} {f : BitVec.Nzcv} (h : Frame0 W s a) :
    Frame0 W s (a.setNZCV f) := ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩

theorem frame0_setNZCVBits {W : BitVec 64 → Prop} {s a : State} {v : Nat} (h : Frame0 W s a) :
    Frame0 W s (a.setNZCVBits v) := ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩

theorem frame0_setDAIF {W : BitVec 64 → Prop} {s a : State} {v : Nat} (h : Frame0 W s a) :
    Frame0 W s (a.setDAIF v) := ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩

theorem frame0_pc {W : BitVec 64 → Prop} {s a : State} {v : BitVec 64} (h : Frame0 W s a) :
    Frame0 W s { a with PC := v } := ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩

theorem frame0_excl {W : BitVec 64 → Prop} {s a : State} {v : Option (BitVec 64 × Nat)} (h : Frame0 W s a) :
    Frame0 W s { a with excl := v } := ⟨h.el, h.sp1, h.sys, h.tlb, h.mem⟩

theorem frame0_ite {W : BitVec 64 → Prop} {s a b : State} {c : Prop} {inst : Decidable c} (ha : Frame0 W s a)
    (hb : Frame0 W s b) : Frame0 W s (@ite State c inst a b) := by
  by_cases hc : c
  · rw [if_pos hc]
    exact ha
  · rw [if_neg hc]
    exact hb

/-- A `match` on an optional value (the write-back address). -/
theorem frame0_opt {W : BitVec 64 → Prop} {s a : State} {f : BitVec 64 → State} (o : Option (BitVec 64))
    (ha : Frame0 W s a) (hf : ∀ v, Frame0 W s (f v)) : Frame0 W s (@Option.rec (BitVec 64) (fun _ => State) a f o) := by
  cases o with
  | none => exact ha
  | some v => exact hf v

/-! ## Results -/

theorem resOk_exc {α : Type} {P : α → Prop} (e : Exception) : ResOk P (.exc e) := True.intro

theorem resOk_mono {α : Type} {P Q : α → Prop} {r : Res α} (h : ResOk P r) (hpq : ∀ a, P a → Q a) : ResOk Q r := by
  cases r with
  | ok a => exact hpq a h
  | exc e => exact True.intro

theorem resOk_and {α : Type} {P Q : α → Prop} {r : Res α} (hp : ResOk P r) (hq : ResOk Q r) :
    ResOk (fun a => P a ∧ Q a) r := by
  cases r with
  | ok a => exact ⟨hp, hq⟩
  | exc e => exact True.intro

/-- A bind whose continuation is good for every value (loads). -/
theorem resOk_bind {α β : Type} {P : β → Prop} {r : Res α} {f : α → Res β} (h : ∀ a, ResOk P (f a)) :
    ResOk P (r.bind f) := by
  cases r with
  | ok a => exact h a
  | exc e => exact True.intro

/-- A bind whose first part is known (stores). -/
theorem resOk_bind' {α β : Type} {P : β → Prop} {Q : α → Prop} {r : Res α} {f : α → Res β} (hr : ResOk Q r)
    (h : ∀ a, Q a → ResOk P (f a)) : ResOk P (r.bind f) := by
  cases r with
  | ok a => exact h a hr
  | exc e => exact True.intro

theorem resOk_opt {β γ : Type} {P : γ → Prop} {o : Option β} {a : Res γ} {f : β → Res γ} (hn : o = .none → ResOk P a)
    (hs : ∀ x, o = .some x → ResOk P (f x)) : ResOk P (@Option.rec β (fun _ => Res γ) a f o) := by
  cases o with
  | none => exact hn rfl
  | some x => exact hs x rfl

theorem resOk_tr {γ : Type} {P : γ → Prop} {r : TransResult} {a : BitVec 64 → Bool → Res γ} {b : Fault → Res γ}
    (ha : ∀ (pa : BitVec 64) (dev : Bool), r = .ok pa dev → ResOk P (a pa dev)) (hb : ∀ f, r = .fault f → ResOk P (b f)) :
    ResOk P (@TransResult.rec (fun _ => Res γ) a b r) := by
  cases r with
  | ok pa dev => exact ha pa dev rfl
  | fault f => exact hb f rfl

theorem resOk_ite {α : Type} {P : α → Prop} {a b : Res α} {c : Prop} {inst : Decidable c} (ha : ResOk P a)
    (hb : ResOk P b) : ResOk P (@ite (Res α) c inst a b) := by
  by_cases hc : c
  · rw [if_pos hc]
    exact ha
  · rw [if_neg hc]
    exact hb

/-! ## Stores -/

/-- Every byte a store of 1, 2, 4 or 8 bytes through `tr` changes
satisfies `W`. -/
def StoreIn (tr : Translator) (W : BitVec 64 → Prop) : Prop :=
  ∀ (s : State) (va : BitVec 64) (size v : Nat) (force : Bool), size < 4 →
    ResOk (fun s' : State => ∀ x, ¬s'.mem x = s.mem x → W x) (memWrite tr s va (2 ^ size) v force)

/-- Every byte an aligned write of 1, 2, 4 or 8 bytes at an address `tr`
gives for writing changes satisfies `W` (`STXR`). -/
def ExclIn (tr : Translator) (W : BitVec 64 → Prop) : Prop :=
  ∀ (mem : BitVec 64 → BitVec 8) (va pa : BitVec 64) (dev : Bool) (size v : Nat), size < 4 →
    va.toNat % 2 ^ size = 0 → tr .WRITE va = .ok pa dev → ∀ x, ¬writeLE mem pa v (2 ^ size) x = mem x → W x

/-- A successful `memWrite` changes only memory. -/
theorem memWrite_shape (tr : Translator) (s : State) (va : BitVec 64) (bytes v : Nat) (force : Bool) :
    ResOk (fun s' : State => s' = { s with mem := s'.mem }) (memWrite tr s va bytes v force) := by
  unfold memWrite
  apply resOk_opt
  · intro _
    by_cases hal : (va.toNat % bytes == 0) = true
    · rw [if_pos hal]
      apply resOk_tr
      · intro pa dev _
        exact rfl
      · intro f _
        exact True.intro
    · rw [if_neg hal]
      apply resOk_bind
      intro m
      exact rfl
  · intro e _
    exact True.intro

theorem memWrite_frame {W : BitVec 64 → Prop} {tr : Translator} (hw : StoreIn tr W) (s : State) (va : BitVec 64)
    {size : Nat} (v : Nat) (force : Bool) (hs : size < 4) : ResOk (Frame0 W s) (memWrite tr s va (2 ^ size) v force) := by
  apply resOk_mono (resOk_and (memWrite_shape tr s va (2 ^ size) v force) (hw s va size v force hs))
  intro s' h
  rw [h.1]
  exact ⟨rfl, rfl, rfl, rfl, h.2⟩

theorem resOk_prod {α β γ : Type} {P : γ → Prop} {p : α × β} {f : α → β → Res γ} (h : ∀ (a : α) (b : β), ResOk P (f a b)) :
    ResOk P (@Prod.rec α β (fun _ => Res γ) f p) := by
  cases p with
  | mk a b => exact h a b

theorem alignFault_force {s : State} {va : BitVec 64} {bytes : Nat} {acc : AccType}
    (h : alignFault s va bytes true acc = .none) : va.toNat % bytes = 0 := by
  unfold alignFault at h
  by_cases hb : (va.toNat % bytes == 0) = true
  · exact Nat.eq_of_beq_eq_true _ _ hb
  · have hc : ((true || bit s.sys.SCTLR_EL1 1) && va.toNat % bytes != 0) = true := by
      show (!(va.toNat % bytes == 0)) = true
      rw [bool_eq_false hb]
      rfl
    rw [if_pos hc] at h
    cases h

/-! ## Loads and stores -/

theorem exec_ldst {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL0)
    (hw : StoreIn tr W) (op : MemOp) (size : Nat) (signed : Bool) (regsize t n : Nat) (am : AddrMode) (ordered : Bool)
    (hs : size < 4) : ResOk (Frame0 W s) (exec fail tr (.LDST op size signed regsize t n am ordered) s) := by
  have r := frame0_refl (W := W) s
  cases op with
  | LOAD =>
    apply resOk_bind
    intro v
    refine frame0_next (frame0_ite (frame0_wX r) ?_)
    apply frame0_opt
    · exact frame0_wX r
    · intro nb
      exact frame0_wXSP hel (frame0_wX r)
  | STORE =>
    apply resOk_bind' (memWrite_frame hw s _ _ _ hs)
    intro s1 h1
    refine frame0_next ?_
    apply frame0_opt
    · exact h1
    · intro nb
      exact frame0_wXSP hel h1

theorem exec_ldst_pair {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL0)
    (hw : StoreIn tr W) (op : MemOp) (size : Nat) (signed : Bool) (t t2 n : Nat) (off : BitVec 64) (wback post : Bool)
    (hs : size < 4) : ResOk (Frame0 W s) (exec fail tr (.LDST_PAIR op size signed t t2 n off wback post) s) := by
  have r := frame0_refl (W := W) s
  cases op with
  | LOAD =>
    apply resOk_bind
    intro v1
    apply resOk_bind
    intro v2
    exact frame0_next (frame0_ite (frame0_wX (frame0_wX r))
      (frame0_ite (frame0_wXSP hel (frame0_wX (frame0_wX r))) (frame0_wX (frame0_wX r))))
  | STORE =>
    apply resOk_bind' (memWrite_frame hw s _ _ _ hs)
    intro s1 h1
    apply resOk_bind' (memWrite_frame hw s1 _ _ _ hs)
    intro s2 h2
    have h12 := frame0_trans h1 h2
    exact frame0_next (frame0_ite (frame0_wXSP hel h12) h12)

theorem exec_ldxr {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (size t n : Nat) :
    ResOk (Frame0 W s) (exec fail tr (.LDXR size t n) s) :=
  resOk_opt (fun _ => resOk_tr (fun _ _ _ => frame0_next (frame0_excl (frame0_wX (frame0_refl s)))) (fun _ _ => True.intro))
    (fun _ _ => True.intro)

theorem exec_stxr {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hex : ExclIn tr W)
    (size st t n : Nat) (hs : size < 4) : ResOk (Frame0 W s) (exec fail tr (.STXR size st t n) s) := by
  have r := frame0_refl (W := W) s
  apply resOk_opt
  · intro ha
    apply resOk_opt
    · intro _
      exact frame0_next (frame0_excl (frame0_wX r))
    · intro p _
      cases p with
      | mk mpa _ =>
        apply resOk_tr
        · intro pa dev hpa
          have hm : Frame0 W s { s with mem := writeLE s.mem pa (storeVal s t (2 ^ size)) (2 ^ size) } :=
            ⟨rfl, rfl, rfl, rfl, hex s.mem (s.rXSP n) pa dev size _ hs (alignFault_force ha) hpa⟩
          exact resOk_ite (frame0_next (frame0_excl (frame0_wX hm))) (frame0_next (frame0_excl (frame0_wX r)))
        · intro _ _
          exact True.intro
  · intro _ _
    exact True.intro

/-! ## System registers -/

/-- The registers `MSR` may write at EL0 when `el0Access` allows it:
NZCV, DAIF, FPCR, FPSR, TPIDR_EL0, the physical and virtual timers'
TVAL/CTL/CVAL, and PMCR_EL0. -/
def El0Key (key : Nat) : Prop :=
  key = sreg 3 3 4 2 0 ∨ key = sreg 3 3 4 4 0 ∨ key = sreg 3 3 4 4 1 ∨ key = sreg 3 3 13 0 2 ∨
  key = sreg 3 3 4 2 1 ∨ key = sreg 3 3 14 2 0 ∨ key = sreg 3 3 14 2 1 ∨ key = sreg 3 3 14 2 2 ∨
  key = sreg 3 3 14 3 0 ∨ key = sreg 3 3 14 3 1 ∨ key = sreg 3 3 14 3 2 ∨ key = sreg 3 3 9 12 0

theorem bor_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem key_of_beq {key c : Nat} (h : (key == c) = true) : key = c := Nat.eq_of_beq_eq_true _ _ h

theorem el0Access_write {s : State} {key : Nat} (h : el0Access s key true = .ok) : El0Key key := by
  unfold el0Access at h
  by_cases h1 : (key == sreg 3 3 4 2 0 || key == sreg 3 3 4 4 0 || key == sreg 3 3 4 4 1 || key == sreg 3 3 13 0 2) = true
  · rcases bor_cases h1 with h1 | h1
    · rcases bor_cases h1 with h1 | h1
      · rcases bor_cases h1 with h1 | h1
        · exact Or.inl (key_of_beq h1)
        · exact Or.inr (Or.inl (key_of_beq h1))
      · exact Or.inr (Or.inr (Or.inl (key_of_beq h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h1))))
  · rw [if_neg h1] at h
    by_cases h2 : (key == sreg 3 3 4 2 1) = true
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h2)))))
    · rw [if_neg h2] at h
      by_cases h3 : (key == sreg 3 3 13 0 3) = true
      · rw [if_pos h3] at h
        cases h
      · rw [if_neg h3] at h
        by_cases h4 : (key == sreg 3 3 14 0 0) = true
        · rw [if_pos h4] at h
          cases h
        · rw [if_neg h4] at h
          by_cases h5 : (key == sreg 3 3 14 0 1) = true
          · rw [if_pos h5] at h
            cases h
          · rw [if_neg h5] at h
            by_cases h6 : (key == sreg 3 3 14 0 2) = true
            · rw [if_pos h6] at h
              cases h
            · rw [if_neg h6] at h
              by_cases h7 : (key == sreg 3 3 14 2 0 || key == sreg 3 3 14 2 1 || key == sreg 3 3 14 2 2) = true
              · rcases bor_cases h7 with h7 | h7
                · rcases bor_cases h7 with h7 | h7
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h7))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h7)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h7))))))))
              · rw [if_neg h7] at h
                by_cases h8 : (key == sreg 3 3 14 3 0 || key == sreg 3 3 14 3 1 || key == sreg 3 3 14 3 2) = true
                · rcases bor_cases h8 with h8 | h8
                  · rcases bor_cases h8 with h8 | h8
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h8)))))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h8))))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key_of_beq h8)))))))))))
                · rw [if_neg h8] at h
                  by_cases h9 : (key == sreg 3 3 0 0 1) = true
                  · rw [if_pos h9] at h
                    cases h
                  · rw [if_neg h9] at h
                    by_cases h10 : (key == sreg 3 3 9 14 0) = true
                    · rw [if_pos h10] at h
                      cases h
                    · rw [if_neg h10] at h
                      by_cases h11 : (key == sreg 3 3 9 12 0) = true
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (key_of_beq h11)))))))))))
                      · rw [if_neg h11] at h
                        cases h

theorem some_inj {α : Type} {a b : α} (h : Option.some a = Option.some b) : a = b := by
  injection h

/-- `MSR` to a register EL0 may write changes only PSTATE's NZCV/DAIF or
an EL0 system register. -/
theorem sysWrite_el0 {W : BitVec 64 → Prop} {s s' : State} {key : Nat} {v : BitVec 64} (hk : El0Key key)
    (h : sysWrite s key v = .some s') : Frame0 W s s' := by
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  all_goals (subst hk; have e := some_inj h; subst e; exact ⟨rfl, rfl, rfl, rfl, fun _ h => absurd rfl h⟩)


theorem resOk_access {γ : Type} {P : γ → Prop} {a : SysAccess} {x y z : Res γ} (h : a = .ok → ResOk P x)
    (hu : ResOk P y) (ht : ResOk P z) : ResOk P (@SysAccess.rec (fun _ => Res γ) x y z a) := by
  cases a with
  | ok => exact h rfl
  | undef => exact hu
  | trap => exact ht

/-- At EL0, `sysGate` runs the access only if `el0Access` allows it. -/
theorem resOk_sysGate {P : State → Prop} {s : State} (hel : s.PSTATE.EL = .EL0) {key t : Nat} {write : Bool}
    {k : Unit → Res State} (h : el0Access s key write = .ok → ResOk P (k ())) : ResOk P (sysGate s key t write k) := by
  unfold sysGate
  rw [hel]
  exact resOk_access h True.intro True.intro

/-- A `match` on the exception level, at EL0. -/
theorem resOk_el0 {γ : Type} {P : γ → Prop} {e : EL} {a b : Res γ} (he : e = .EL0) (h : ResOk P a) :
    ResOk P (@EL.rec (fun _ => Res γ) a b e) := by
  rw [he]
  exact h

theorem exec_mrs {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL0)
    (t key : Nat) : ResOk (Frame0 W s) (exec fail tr (.MRS t key) s) := by
  apply resOk_sysGate hel
  intro _
  apply resOk_opt
  · intro _
    exact True.intro
  · intro v _
    exact frame0_next (frame0_wX (frame0_refl s))

theorem exec_msr {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL0)
    (key t : Nat) : ResOk (Frame0 W s) (exec fail tr (.MSR_REG key t) s) := by
  apply resOk_sysGate hel
  intro hacc
  apply resOk_opt
  · intro _
    exact True.intro
  · intro s' hs'
    exact frame0_next (sysWrite_el0 (el0Access_write hacc) hs')

theorem exec_msr_imm {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL0)
    (field : PStateField) (imm : Nat) : ResOk (Frame0 W s) (exec fail tr (.MSR_IMM field imm) s) := by
  cases field with
  | SPSel => exact resOk_el0 hel True.intro
  | DAIFSet =>
    apply resOk_sysGate hel
    intro _
    exact frame0_next (frame0_setDAIF (frame0_refl s))
  | DAIFClr =>
    apply resOk_sysGate hel
    intro _
    exact frame0_next (frame0_setDAIF (frame0_refl s))

/-! ## Access sizes from the decoder -/

/-- The memory instructions access 1, 2, 4 or 8 bytes per element. -/
def SizesOk : Instr → Prop
  | .LDST _ size _ _ _ _ _ _ => size < 4
  | .LDST_PAIR _ size _ _ _ _ _ _ _ => size < 4
  | .LDR_LIT size _ _ _ => size < 4
  | .LDXR size _ _ => size < 4
  | .STXR size _ _ _ => size < 4
  | _ => True


theorem fld_lt {n : Nat} (w : BitVec n) (lo len : Nat) : fld w lo len < 2 ^ len := BitVec.isLt _

theorem decodeLdStReg_sizes (w : BitVec 32) : SizesOk (decodeLdStReg w) := by
  unfold decodeLdStReg
  repeat (first | split | exact fld_lt w 30 2 | exact True.intro)



theorem decodeLdSt_sizes (w : BitVec 32) : SizesOk (decodeLdSt w) := by
  unfold decodeLdSt
  repeat (first | split | exact fld_lt w 30 2 | exact decodeLdStReg_sizes w | exact True.intro | decide)

theorem decodeDPImm_sizes (w : BitVec 32) : SizesOk (decodeDPImm w) := by
  unfold decodeDPImm
  repeat (first | split | exact True.intro)

theorem decodeSystem_sizes (w : BitVec 32) : SizesOk (decodeSystem w) := by
  unfold decodeSystem
  repeat (first | split | exact True.intro)

theorem decodeBranchSys_sizes (w : BitVec 32) : SizesOk (decodeBranchSys w) := by
  unfold decodeBranchSys
  repeat (first | split | exact decodeSystem_sizes w | exact True.intro)

theorem decodeDPReg_sizes (w : BitVec 32) : SizesOk (decodeDPReg w) := by
  unfold decodeDPReg
  repeat (first | split | exact True.intro)

/-- **Access sizes.** Every memory instruction the decoder produces
accesses elements of 1, 2, 4 or 8 bytes. -/
theorem decode_sizes (w : BitVec 32) : SizesOk (decode w) := by
  unfold decode
  repeat (first | split | exact decodeDPImm_sizes w | exact decodeBranchSys_sizes w | exact decodeLdSt_sizes w | exact decodeDPReg_sizes w | exact True.intro)


/-! ## Every instruction -/

/-- **One EL0 instruction.** If it completes, it keeps the exception
level, `SP_EL1`, the EL1 system registers and the TLB, and writes memory
only where the step's stores can (`W`). The cases are grouped by effect. -/
theorem exec_el0 {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL0)
    (hw : StoreIn tr W) (hex : ExclIn tr W) (i : Instr) (hi : SizesOk i) : ResOk (Frame0 W s) (exec fail tr i s) := by
  have r := frame0_refl (W := W) s
  cases i with
  -- data processing: registers and NZCV
  | ADD_SUB_IMM => exact frame0_next (frame0_ite (frame0_wX (frame0_setNZCV r)) (frame0_wXSP hel r))
  | ADD_SUB_SHIFT => exact frame0_next (frame0_ite (frame0_wX (frame0_setNZCV r)) (frame0_wX r))
  | ADD_SUB_EXT => exact frame0_next (frame0_ite (frame0_wX (frame0_setNZCV r)) (frame0_wXSP hel r))
  | ADC_SBC => exact frame0_next (frame0_ite (frame0_wX (frame0_setNZCV r)) (frame0_wX r))
  | LOGICAL_IMM => exact frame0_next (frame0_ite (frame0_wX (frame0_setNZCV r)) (frame0_wXSP hel r))
  | LOGICAL_SHIFT => exact frame0_next (frame0_ite (frame0_wX (frame0_setNZCV r)) (frame0_wX r))
  | MOVE_WIDE => exact frame0_next (frame0_wX r)
  | BITFIELD => exact frame0_next (frame0_wX r)
  | EXTR => exact frame0_next (frame0_wX r)
  | SHIFTV => exact frame0_next (frame0_wX r)
  | RBIT => exact frame0_next (frame0_wX r)
  | REV => exact frame0_next (frame0_wX r)
  | CLZ => exact frame0_next (frame0_wX r)
  | CLS => exact frame0_next (frame0_wX r)
  | DIV => exact frame0_next (frame0_wX r)
  | MADD_MSUB => exact frame0_next (frame0_wX r)
  | MADDL => exact frame0_next (frame0_wX r)
  | MULH => exact frame0_next (frame0_wX r)
  | CSEL => exact frame0_next (frame0_wX r)
  | CCMP => exact resOk_ite (frame0_next (frame0_setNZCV r)) (frame0_next (frame0_setNZCVBits r))
  | ADR => exact frame0_next (frame0_wX r)
  -- branches: PC and X30
  | B => exact frame0_pc (frame0_ite (frame0_wX r) r)
  | B_COND => exact frame0_ite (frame0_pc r) (frame0_next r)
  | BRANCH_REG kind n =>
    cases kind with
    | BR => exact frame0_pc r
    | BLR => exact frame0_pc (frame0_wX r)
    | RET => exact frame0_pc r
  | CBZ => exact frame0_ite (frame0_pc r) (frame0_next r)
  | TBZ => exact frame0_ite (frame0_pc r) (frame0_next r)
  -- hints, barriers, cache maintenance; the exclusive monitor
  | NOP => exact frame0_next r
  | WFX => exact resOk_ite (resOk_exc _) (frame0_next r)
  | CLREX => exact frame0_next (frame0_excl r)
  -- loads and stores
  | LDST op size signed regsize t n am ordered => exact exec_ldst hel hw op size signed regsize t n am ordered hi
  | LDST_PAIR op size signed t t2 n off wback post => exact exec_ldst_pair hel hw op size signed t t2 n off wback post hi
  | LDR_LIT => exact resOk_bind (fun _ => frame0_next (frame0_wX r))
  | LDXR => exact exec_ldxr _ _ _
  | STXR size st t n => exact exec_stxr hex size st t n hi
  -- exceptions
  | SVC => exact resOk_exc _
  | BRK => exact resOk_exc _
  | UNDEFINED => exact resOk_exc _
  -- system instructions: MRS/MSR through `sysGate`; ERET and TLBI are UNDEFINED at EL0
  | MRS t key => exact exec_mrs hel t key
  | MSR_REG key t => exact exec_msr hel key t
  | MSR_IMM field imm => exact exec_msr_imm hel field imm
  | ERET => exact resOk_el0 hel True.intro
  | TLBI => exact resOk_el0 hel True.intro

/-! ## The step -/

theorem res_cases' {α : Type} (r : Res α) : (∃ a, r = .ok a) ∨ ∃ e, r = .exc e := by
  cases r with
  | ok a => exact Or.inl ⟨a, rfl⟩
  | exc e => exact Or.inr ⟨e, rfl⟩

/-- **One EL0 step.** Either the instruction completes and `Frame0`
holds (in particular the CPU stays at EL0), or the step takes an
exception: the fetch faults, the state is illegal, or the instruction
traps, and the new state is the model's exception entry from the state
before the instruction (`takeException`), whatever the instruction did
before it faulted. -/
theorem stepWith_el0 {W : BitVec 64 → Prop} {fail : Bool} {tr : Translator} {s : State} (hel : s.PSTATE.EL = .EL0)
    (hw : StoreIn tr W) (hex : ExclIn tr W) :
    (∃ s', stepWith fail tr s = .normal s' ∧ Frame0 W s s') ∨
      ∃ e, stepWith fail tr s = .exception e (takeException s e) := by
  unfold stepWith
  rcases res_cases' (fetch tr s) with ⟨w, hf⟩ | ⟨e, hf⟩
  · rw [hf]
    unfold execWord
    by_cases hIL : s.PSTATE.IL = true
    · rw [if_pos hIL]
      exact Or.inr ⟨_, rfl⟩
    · rw [if_neg hIL]
      have hx := exec_el0 (fail := fail) hel hw hex (decode w) (decode_sizes w)
      rcases res_cases' (exec fail tr (decode w) s) with ⟨s', he⟩ | ⟨e, he⟩
      · rw [he]
        rw [he] at hx
        exact Or.inl ⟨s', rfl, hx⟩
      · rw [he]
        exact Or.inr ⟨e, rfl⟩
  · rw [hf]
    exact Or.inr ⟨e, rfl⟩

/-- Exception entry keeps memory, the TLB, `SP_EL1` and the translation
registers, and enters EL1. -/
theorem takeException_frame (s : State) (e : Exception) :
    (takeException s e).mem = s.mem ∧ (takeException s e).tlb = s.tlb ∧ (takeException s e).SP_EL1 = s.SP_EL1 ∧
      (takeException s e).sys.TTBR0_EL1 = s.sys.TTBR0_EL1 ∧ (takeException s e).sys.TCR_EL1 = s.sys.TCR_EL1 ∧
      (takeException s e).sys.SCTLR_EL1 = s.sys.SCTLR_EL1 ∧ (takeException s e).PSTATE.EL = .EL1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Arm64.Proofs
