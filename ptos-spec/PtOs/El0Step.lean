/-!
# Every EL0 instruction is a step of the system

`el0_step_confined`: in a good state at EL0 with address space `p`
loaded, one step of the ARM64 model (`stepWith`, any allowed translator,
either exclusive-monitor outcome) either

* completes at EL0, changing memory only in frames `p` owns, no system
  register EL0 cannot write (`el0Sys`), not `SP_EL1` and not the TLB, or
* takes an exception to EL1, and the new state is exactly the model's
  exception entry (`takeException`) from the state before the step.

Either way it is a `KStep.other` (`el0_step_kstep`, which also covers
EL0 with the kernel's tables loaded, where every access faults). Taking
an interrupt is one too (`irq_kstep`). Hence `Run`, which interleaves the
kernel's steps with EL0 instructions and interrupts, keeps `Good`, and
isolation holds in every state it reaches (`run_isolation`).

The instruction case analysis is `Arm64.Proofs.stepWith_el0`
(`arm64/model/Arm64/StepLemmas.lean`); this file supplies its two
hypotheses about stores from the isolation theorem (`writesTo_el0`).
-/

import PtOs.Step
import Arm64.StepLemmas

namespace PtOs

open Arm64
open Arm64.Proofs

/-! ## Stores of 1, 2, 4 and 8 bytes -/

theorem size_split {size : Nat} (h : size < 4) : 2 ^ size * 2 ^ (12 - size) = 4096 := by
  have e : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3 := by omega
  rcases e with e | e | e | e
  · rw [e]
  · rw [e]
  · rw [e]
  · rw [e]

theorem storeIn_of {tr : Translator} {F : Nat → Prop} (htr : WritesTo tr F) : StoreIn tr (fun x => F (x.toNat / 4096)) := by
  intro s va size v force hs
  rcases res_cases (memWrite tr s va (2 ^ size) v force) with ⟨s', h⟩ | ⟨e, h⟩
  · rw [h]
    exact (memWrite_in htr (size_split hs) (Nat.two_pow_pos size) h).2.2.2
  · rw [h]
    exact True.intro

theorem exclIn_of {tr : Translator} {F : Nat → Prop} (htr : WritesTo tr F) : ExclIn tr (fun x => F (x.toNat / 4096)) :=
  fun _ _ _ _ size _ hs hal hw => writeLE_in htr hw (size_split hs) (Nat.two_pow_pos size) hal

/-! ## From the frame to `KStep.other` -/

/-- The bytes an EL0 step of `p` may change: those of frames `p` owns. -/
def InP (σ : Sys) (p : Nat) (x : BitVec 64) : Prop := σ.owner (x.toNat / 4096) = .user p

theorem user_not_protected {σ : Sys} {t p : Nat} (hi : Inv σ) (h : σ.owner t = .user p) : ¬Protected σ t := by
  intro hpr
  rcases hpr with h1 | h1 | h1 | h1
  · rw [h1, hi.kl1_own] at h
    cases h
  · rw [h1, hi.kl2_own] at h
    cases h
  · rw [h1, hi.kl3_own] at h
    cases h
  · rw [h] at h1
    cases h1

theorem frame0_kstep {σ : Sys} {s s' : State} {W : BitVec 64 → Prop} (hW : ∀ x, W x → ¬Protected σ (x.toNat / 4096))
    (hf : Frame0 W s s') : KStep σ s σ s' := by
  refine KStep.other (congrArg SysRegs.TTBR0_EL1 hf.sys) (congrArg SysRegs.TCR_EL1 hf.sys)
    (congrArg SysRegs.SCTLR_EL1 hf.sys) hf.tlb ?_
  intro x hx
  by_cases h : s'.mem x = s.mem x
  · exact h
  · exact absurd hx (hW x (hf.mem x h))

/-- Exception entry is a step that changes no translation state. -/
theorem exception_kstep (σ : Sys) (s : State) (e : Exception) : KStep σ s σ (takeException s e) :=
  KStep.other rfl rfl rfl rfl (fun _ _ => rfl)

/-! ## One EL0 step -/

/-- **One EL0 instruction is confined.** With `p` loaded at EL0 and any
allowed translator, a step either completes at EL0, changing memory only
in `p`'s frames and no EL1 system register, `SP_EL1` or the TLB, or
enters the exception handler at EL1 by the model's exception entry from
the state before the instruction. Both are `KStep`s. -/
theorem el0_step_confined {σ : Sys} {s : State} {p : Nat} {P : Proc} {tr : Translator} {fail : Bool}
    (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P) (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid)
    (htr : AllowedTranslator s tr) :
    (∃ s', stepWith fail tr s = .normal s' ∧ s'.PSTATE.EL = .EL0 ∧ Frame0 (InP σ p) s s' ∧ KStep σ s σ s') ∨
      ∃ e, stepWith fail tr s = .exception e (takeException s e) ∧ (takeException s e).PSTATE.EL = .EL1 ∧
        KStep σ s σ (takeException s e) := by
  have hw := writesTo_el0 hg hel hp ht htr
  rcases stepWith_el0 (fail := fail) hel (storeIn_of hw) (exclIn_of hw) with ⟨s', h, hf⟩ | ⟨e, h⟩
  · exact Or.inl ⟨s', h, hf.el.trans hel, hf, frame0_kstep (fun _ hx => user_not_protected hg.inv hx) hf⟩
  · exact Or.inr ⟨e, h, rfl, exception_kstep σ s e⟩

/-- With the kernel's tables loaded, EL0 can write nothing. -/
theorem writesTo_kernel {σ : Sys} {s : State} {tr : Translator} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0)
    (ht : s.sys.TTBR0_EL1 = kernelTtbr σ.K) (htr : AllowedTranslator s tr) : WritesTo tr (fun _ => False) :=
  fun _ _ _ hw => absurd (el0_kernel_tables hg hel ht htr hw) (fun h => h)

/-- **Every EL0 step is a `KStep`**, whichever tables `TTBR0_EL1` holds. -/
theorem el0_step_kstep {σ : Sys} {s : State} {tr : Translator} {fail : Bool} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0)
    (htr : AllowedTranslator s tr) : KStep σ s σ (stepWith fail tr s).state := by
  rcases hg.ttbr with ht | ⟨p, P, hp, ht⟩
  · have hw := writesTo_kernel hg hel ht htr
    rcases stepWith_el0 (fail := fail) hel (storeIn_of hw) (exclIn_of hw) with ⟨s', h, hf⟩ | ⟨e, h⟩
    · rw [h]
      exact frame0_kstep (fun _ hx => False.elim hx) hf
    · rw [h]
      exact exception_kstep σ s e
  · rcases el0_step_confined (fail := fail) hg hel hp ht htr with ⟨s', h, _, _, hk⟩ | ⟨e, h, _, hk⟩
    · rw [h]
      exact hk
    · rw [h]
      exact hk

/-- Taking an interrupt changes no translation state. -/
theorem irq_kstep {σ : Sys} {s s' : State} {fiq : Bool} (h : takeInterrupt s fiq = .some s') : KStep σ s σ s' := by
  unfold takeInterrupt at h
  by_cases hm : (if fiq = true then s.PSTATE.F else s.PSTATE.I) = true
  · rw [if_pos hm] at h
    cases h
  · rw [if_neg hm] at h
    have e := some_inj h
    subst e
    exact KStep.other rfl rfl rfl rfl (fun _ _ => rfl)

/-! ## Runs with EL0 instructions -/

/-- Runs of the whole system: the kernel's steps (`KStep`), instructions
executed at EL0 (any allowed translator, either monitor outcome) and
interrupts, in any order. -/
inductive Run : Sys → State → Sys → State → Prop where
  | refl (σ : Sys) (s : State) : Run σ s σ s
  | kernel {σ σ' σ'' : Sys} {s s' s'' : State} : KStep σ s σ' s' → Run σ' s' σ'' s'' → Run σ s σ'' s''
  | el0 {σ σ'' : Sys} {s s'' : State} {tr : Translator} {fail : Bool} (hel : s.PSTATE.EL = .EL0)
      (htr : AllowedTranslator s tr) : Run σ (stepWith fail tr s).state σ'' s'' → Run σ s σ'' s''
  | irq {σ σ'' : Sys} {s s' s'' : State} {fiq : Bool} (h : takeInterrupt s fiq = .some s') :
      Run σ s' σ'' s'' → Run σ s σ'' s''

theorem run_steps' {σ σ' : Sys} {s s' : State} (h : Run σ s σ' s') : Good σ s → Steps σ s σ' s' := by
  induction h with
  | refl σ s => exact fun _ => Steps.refl σ s
  | kernel hk _ ih => exact fun hg => Steps.step hk (ih (kstep_good hg hk))
  | el0 hel htr _ ih => exact fun hg => Steps.step (el0_step_kstep hg hel htr) (ih (kstep_good hg (el0_step_kstep hg hel htr)))
  | irq h _ ih => exact fun hg => Steps.step (irq_kstep h) (ih (kstep_good hg (irq_kstep h)))

/-- From a good state, every run is a run of `KStep`s. -/
theorem run_steps {σ σ' : Sys} {s s' : State} (hg : Good σ s) (h : Run σ s σ' s') : Steps σ s σ' s' :=
  run_steps' h hg

theorem run_good {σ σ' : Sys} {s s' : State} (hg : Good σ s) (h : Run σ s σ' s') : Good σ' s' :=
  steps_good hg (run_steps hg h)

/-- **Isolation in every reachable state**, with user code running: in
any state reached from a good one by kernel steps, EL0 instructions and
interrupts, with `p` loaded at EL0, every access any allowed translator
translates reaches a frame of `p`. -/
theorem run_isolation {σ0 σ : Sys} {s0 s : State} {p : Nat} {P : Proc} {tr : Translator} {acc : AccType}
    {va pa : BitVec 64} {dev : Bool} (h0 : Good σ0 s0) (hrun : Run σ0 s0 σ s) (hel : s.PSTATE.EL = .EL0)
    (hp : σ.procs p = .some P) (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr)
    (h : tr acc va = .ok pa dev) : σ.owner (pa.toNat / 4096) = .user p :=
  el0_isolation (run_good h0 hrun) hel hp ht htr h

/-- **The kernel never executes a user frame**, in every state a run with
user code reaches: at EL1, every instruction fetch any allowed translator
translates (fresh walk or TLB entry, identity map or user window) reaches
one of the kernel's code frames, never a frame owned by a user process. -/
theorem run_el1_no_user_frame_exec {σ0 σ : Sys} {s0 s : State} {p : Nat} {tr : Translator} {va pa : BitVec 64}
    {dev : Bool} (h0 : Good σ0 s0) (hrun : Run σ0 s0 σ s) (hel : s.PSTATE.EL = .EL1) (htr : AllowedTranslator s tr)
    (h : tr .FETCH va = .ok pa dev) : σ.owner (pa.toNat / 4096) ≠ .user p :=
  el1_no_user_frame_exec (run_good h0 hrun) hel htr h

/-- And every EL0 step in such a state is confined to `p`'s frames. -/
theorem run_step_confined {σ0 σ : Sys} {s0 s : State} {p : Nat} {P : Proc} {tr : Translator} {fail : Bool}
    (h0 : Good σ0 s0) (hrun : Run σ0 s0 σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P)
    (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr) :
    (∃ s', stepWith fail tr s = .normal s' ∧ s'.PSTATE.EL = .EL0 ∧ Frame0 (InP σ p) s s' ∧ KStep σ s σ s') ∨
      ∃ e, stepWith fail tr s = .exception e (takeException s e) ∧ (takeException s e).PSTATE.EL = .EL1 ∧
        KStep σ s σ (takeException s e) :=
  el0_step_confined (run_good h0 hrun) hel hp ht htr

end PtOs
