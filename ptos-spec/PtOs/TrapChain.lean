/-!
# From `__pt_run_user`'s `eret` to the vector, formally

`PtOs.Trap` proves the EL0 paths from the first instruction of a vector
entry with `SP_EL1` at the `KCTX` block (`Trapped`). Here `Trapped` is
proved: user code runs from the state `__pt_run_user`'s `eret` lands in,
any number of instructions of the SIMD&FP-extended model (`xrun`), each one
an EL0 step of the loaded process (`El0Step`), and none of them can move
`SP_EL1` or write the `KCTX` block or the trap frame, which the process
does not own. The exception (or interrupt) that ends the run enters the
vector table with everything `Trapped` asks for.

* `xstep_el0`: one step of the extended model at EL0 is confined
  (`el0_step_confined` for the core instructions; the SIMD&FP pairs store
  through the same translation, so only into the process's frames).
* `el0_run`: so is any run; it keeps `Good`, and an exception ending it
  is the model's exception entry from a state it reached.
* `user_run_trapped`: `run_user_enter`, then the run, then the exception:
  `Trapped` at vector entry 8; `user_irq_trapped`: an IRQ taken at any
  point of the run: `Trapped` at entry 9.
* `user_trap_exit`: **end to end**: `__pt_run_user` called, the user
  code run, an exception taken, and `__pt_run_user` returns to its caller
  with the trap frame holding the user state at the exception.
* `user_irq_enter`: the same up to the Rust IRQ code (`el0_irq_enter`).
* `user_syscall_round_trip`: `syscall_round_trip` with its `SP_EL1` and
  `KCTX` hypotheses discharged by the run.

The hypotheses are those of `run_user_enter` (the call), `UserRun` (the
kernel's identity map of the code, the frame and the stack), `Good`, the
process's tables in `TTBR0_EL1`, `VBAR_EL1` at `__pt_vectors` and
`UserLayout`: the `KCTX` block and the trap frame are not in a frame the
process owns, and the translation context `W` includes the process's
frames (they change while it runs).
-/

import PtOs.Trap

namespace PtOs

open Arm64
open Arm64.Proofs

/-! ## One step of the extended model at EL0 -/

theorem bind_ok_inv {α β : Type} {r : Res α} {f : α → Res β} {b : β} (h : r.bind f = .ok b) :
    ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | exc e => cases h

/-- A store through a translator that writes only frames in `F`. -/
theorem memWrite_frame0 {tr : Translator} {F : Nat → Prop} (htr : WritesTo tr F) {s s' : State} {va : BitVec 64}
    {bytes k v : Nat} {force : Bool} (hk : bytes * k = 4096) (hb : 0 < bytes)
    (h : memWrite tr s va bytes v force = .ok s') : Frame0 (fun x => F (x.toNat / 4096)) s s' := by
  obtain ⟨hsys, htlb, hps, hmem⟩ := memWrite_in htr hk hb h
  have hsh : s' = { s with mem := s'.mem } := by
    have e := memWrite_shape tr s va bytes v force
    rw [h] at e
    exact e
  have hel : s'.PSTATE.EL = s.PSTATE.EL := by rw [hps]
  have hsys' : s'.sys = el0Sys s.sys s'.sys := by
    rw [hsys] <;> rfl
  exact ⟨hel, congrArg State.SP_EL1 hsh, hsys', htlb, hmem⟩

/-- The SIMD&FP pairs: loads change no memory, stores only bytes in `F`. -/
theorem execFpPair_frame0 {tr : Translator} {F : Nat → Prop} (htr : WritesTo tr F) {i : FpPair} {x x' : XState}
    (h : execFpPair tr i x = .ok x') : Frame0 (fun v => F (v.toNat / 4096)) x.core x'.core := by
  unfold execFpPair at h
  cases hq : i.q
  · rw [hq] at h
    have h1 : execDPair tr i x = .ok x' := h
    unfold execDPair at h1
    cases hl : i.load
    · rw [hl] at h1
      have h2 : ((memWrite tr x.core (x.core.rXSP i.n + i.off) 8 (x.rD i.t).toNat false).bind fun s1 =>
          (memWrite tr s1 (x.core.rXSP i.n + i.off + BitVec.ofNat 64 8) 8 (x.rD i.t2).toNat false).bind fun s2 =>
            Res.ok ({ core := s2.next, V := x.V } : XState)) = .ok x' := h1
      obtain ⟨s1, e1, h3⟩ := bind_ok_inv h2
      obtain ⟨s2, e2, h4⟩ := bind_ok_inv h3
      injection h4 with h5
      rw [← h5]
      exact frame0_next (frame0_trans (memWrite_frame0 htr (k := 512) (by decide) (by decide) e1)
        (memWrite_frame0 htr (k := 512) (by decide) (by decide) e2))
    · rw [hl] at h1
      have h2 : ((memRead tr x.core (x.core.rXSP i.n + i.off) 8 false).bind fun v1 =>
          (memRead tr x.core (x.core.rXSP i.n + i.off + BitVec.ofNat 64 8) 8 false).bind fun v2 =>
            Res.ok ({ core := x.core.next,
              V := ((x.wD i.t (BitVec.ofNat 64 v1)).wD i.t2 (BitVec.ofNat 64 v2)).V } : XState)) = .ok x' := h1
      obtain ⟨v1, _, h3⟩ := bind_ok_inv h2
      obtain ⟨v2, _, h4⟩ := bind_ok_inv h3
      injection h4 with h5
      rw [← h5]
      exact frame0_next (frame0_refl _)
  · rw [hq] at h
    have h1 : execQPair tr i x = .ok x' := h
    unfold execQPair at h1
    cases hl : i.load
    · rw [hl] at h1
      have h2 : ((memWrite tr x.core (x.core.rXSP i.n + i.off) 16 (x.rQ i.t).toNat false).bind fun s1 =>
          (memWrite tr s1 (x.core.rXSP i.n + i.off + BitVec.ofNat 64 16) 16 (x.rQ i.t2).toNat false).bind fun s2 =>
            Res.ok ({ core := s2.next, V := x.V } : XState)) = .ok x' := h1
      obtain ⟨s1, e1, h3⟩ := bind_ok_inv h2
      obtain ⟨s2, e2, h4⟩ := bind_ok_inv h3
      injection h4 with h5
      rw [← h5]
      exact frame0_next (frame0_trans (memWrite_frame0 htr (k := 256) (by decide) (by decide) e1)
        (memWrite_frame0 htr (k := 256) (by decide) (by decide) e2))
    · rw [hl] at h1
      have h2 : ((memRead tr x.core (x.core.rXSP i.n + i.off) 16 false).bind fun v1 =>
          (memRead tr x.core (x.core.rXSP i.n + i.off + BitVec.ofNat 64 16) 16 false).bind fun v2 =>
            Res.ok ({ core := x.core.next,
              V := ((x.wQ i.t (BitVec.ofNat 128 v1)).wQ i.t2 (BitVec.ofNat 128 v2)).V } : XState)) = .ok x' := h1
      obtain ⟨v1, _, h3⟩ := bind_ok_inv h2
      obtain ⟨v2, _, h4⟩ := bind_ok_inv h3
      injection h4 with h5
      rw [← h5]
      exact frame0_next (frame0_refl _)

/-- The second extension: loads change no memory, stores only bytes in
`F`; the write-back of a pair's base writes `Xn` or, at EL0, `SP_EL0`. -/
theorem execSimd_frame0 {tr : Translator} {F : Nat → Prop} (htr : WritesTo tr F) {j : SimdOp} {x x' : XState}
    (hel : x.core.PSTATE.EL = .EL0) (h : execSimd tr j x = .ok x') : Frame0 (fun v => F (v.toNat / 4096)) x.core x'.core := by
  cases j with
  | ldstQ load t n off =>
    cases load
    · have h2 : ((memWrite tr x.core (x.core.rXSP n + off) 16 (x.rQ t).toNat false).bind fun s1 =>
          Res.ok ({ core := s1.next, V := x.V } : XState)) = .ok x' := h
      obtain ⟨s1, e1, h3⟩ := bind_ok_inv h2
      injection h3 with h5
      rw [← h5]
      exact frame0_next (memWrite_frame0 htr (k := 256) (by decide) (by decide) e1)
    · have h2 : ((memRead tr x.core (x.core.rXSP n + off) 16 false).bind fun v =>
          Res.ok ({ core := x.core.next, V := (x.wQ t (BitVec.ofNat 128 v)).V } : XState)) = .ok x' := h
      obtain ⟨v, _, h3⟩ := bind_ok_inv h2
      injection h3 with h5
      rw [← h5]
      exact frame0_next (frame0_refl _)
  | dupD d n idx =>
    injection h with h5
    rw [← h5]
    exact frame0_next (frame0_refl _)
  | dpairWb load t t2 n off post =>
    cases load
    · have h2 : ((memWrite tr x.core (if post then x.core.rXSP n else x.core.rXSP n + off) 8 (x.rD t).toNat false).bind
          fun s1 => (memWrite tr s1 ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8
            (x.rD t2).toNat false).bind fun s2 =>
              Res.ok ({ core := (s2.wXSP n (x.core.rXSP n + off)).next, V := x.V } : XState)) = .ok x' := h
      obtain ⟨s1, e1, h3⟩ := bind_ok_inv h2
      obtain ⟨s2, e2, h4⟩ := bind_ok_inv h3
      injection h4 with h5
      rw [← h5]
      exact frame0_next (frame0_wXSP hel (frame0_trans (memWrite_frame0 htr (k := 512) (by decide) (by decide) e1)
        (memWrite_frame0 htr (k := 512) (by decide) (by decide) e2)))
    · have h2 : ((memRead tr x.core (if post then x.core.rXSP n else x.core.rXSP n + off) 8 false).bind fun v1 =>
          (memRead tr x.core ((if post then x.core.rXSP n else x.core.rXSP n + off) + BitVec.ofNat 64 8) 8 false).bind
            fun v2 => Res.ok ({ core := (x.core.wXSP n (x.core.rXSP n + off)).next,
              V := ((x.wD t (BitVec.ofNat 64 v1)).wD t2 (BitVec.ofNat 64 v2)).V } : XState)) = .ok x' := h
      obtain ⟨v1, _, h3⟩ := bind_ok_inv h2
      obtain ⟨v2, _, h4⟩ := bind_ok_inv h3
      injection h4 with h5
      rw [← h5]
      exact frame0_next (frame0_wXSP hel (frame0_refl _))

theorem xstep_fp_eq (x : XState) (w : BitVec 32) (i : FpPair) (hf : fetch (translate x.core) x.core = .ok w)
    (hd : decodeFpPair w = .some i) :
    xstep x = if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩ := by
  unfold xstep
  rw [hf]
  show (match decodeFpPair w with
    | .none => xstepSimd x w
    | .some i =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hd]

/-- **One step of the extended model at EL0 is confined.** With process
`p`'s tables loaded, a step of `xstep` either completes, changing memory
only in `p`'s frames and no EL1 system register, `SP_EL1`, the exception
level or the TLB (`Frame0`), or is the model's exception entry from the
state before it. -/
theorem xstep_el0 {σ : Sys} {p : Nat} {P : Proc} (x : XState) (hg : Good σ x.core) (hel : x.core.PSTATE.EL = .EL0)
    (hp : σ.procs p = .some P) (ht : x.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) :
    (∃ x', xstep x = .normal x' ∧ Frame0 (InP σ p) x.core x'.core) ∨
      ∃ e, xstep x = .exception e ⟨takeException x.core e, x.V⟩ := by
  have hw := writesTo_el0 hg hel hp ht (translate_allowed x.core)
  rcases res_cases' (fetch (translate x.core) x.core) with ⟨w, hf⟩ | ⟨e, hf⟩
  · cases hd : decodeFpPair w with
    | none =>
      cases hs : decodeSimd w with
      | some j =>
        rw [xstep_simd_word x w j hf hd hs]
        by_cases hil : x.core.PSTATE.IL = true
        · rw [if_pos hil]
          exact Or.inr ⟨.ILLEGAL_STATE, rfl⟩
        · rw [if_neg hil]
          rcases res_cases' (execSimd (translate x.core) j x) with ⟨x', hx⟩ | ⟨e, hx⟩
          · rw [hx]
            exact Or.inl ⟨x', rfl, execSimd_frame0 hw hel hx⟩
          · rw [hx]
            exact Or.inr ⟨e, rfl⟩
      | none =>
        have hcw : coreWord w = true := by
          unfold coreWord
          rw [hd, hs]
        rw [xstep_of_core x w hf hcw]
        rcases el0_step_confined (fail := false) hg hel hp ht (translate_allowed x.core) with
          ⟨s', h1, _, hF, _⟩ | ⟨e, h1, _, _⟩
        · have h2 : XStepResult.ofCore (step x.core) x.V = .normal ⟨s', x.V⟩ := by
            unfold step
            rw [h1] <;> rfl
          exact Or.inl ⟨⟨s', x.V⟩, h2, hF⟩
        · have h2 : XStepResult.ofCore (step x.core) x.V = .exception e ⟨takeException x.core e, x.V⟩ := by
            unfold step
            rw [h1] <;> rfl
          exact Or.inr ⟨e, h2⟩
    | some i =>
      rw [xstep_fp_eq x w i hf hd]
      by_cases hil : x.core.PSTATE.IL = true
      · rw [if_pos hil]
        exact Or.inr ⟨.ILLEGAL_STATE, rfl⟩
      · rw [if_neg hil]
        rcases res_cases' (execFpPair (translate x.core) i x) with ⟨x', hx⟩ | ⟨e, hx⟩
        · rw [hx]
          exact Or.inl ⟨x', rfl, execFpPair_frame0 hw hx⟩
        · rw [hx]
          exact Or.inr ⟨e, rfl⟩
  · exact Or.inr ⟨e, xstep_fetch_exc x e hf⟩

/-! ## A run at EL0 -/

/-- `u` is reached from `z` by EL0 steps of `p`: `Frame0`, `Good`, still
at EL0. -/
structure UserReach (σ : Sys) (p : Nat) (z u : XState) : Prop where
  frame : Frame0 (InP σ p) z.core u.core
  good : Good σ u.core
  el : u.core.PSTATE.EL = .EL0

theorem userReach_refl {σ : Sys} {p : Nat} {x : XState} (hg : Good σ x.core) (hel : x.core.PSTATE.EL = .EL0) :
    UserReach σ p x x :=
  ⟨frame0_refl _, hg, hel⟩

/-- **Any run at EL0 is confined.** From a `Good` state at EL0 with `p`'s
tables loaded, `n` steps of the extended model either end in a state
reached by EL0 steps, or end in an exception that is the model's
exception entry from such a state. -/
theorem el0_run {σ : Sys} {p : Nat} {P : Proc} (hp : σ.procs p = .some P) (n : Nat) :
    ∀ x : XState, Good σ x.core → x.core.PSTATE.EL = .EL0 → x.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid →
      (∀ x' : XState, xrun n x = .normal x' → UserReach σ p x x') ∧
      (∀ (e : Exception) (x' : XState), xrun n x = .exception e x' →
        ∃ u, UserReach σ p x u ∧ xstep u = .exception e x' ∧ x' = ⟨takeException u.core e, u.V⟩) := by
  induction n with
  | zero =>
    intro x hg hel _
    refine ⟨fun x' h => ?_, fun e x' h => ?_⟩
    · have h' : XStepResult.normal x = .normal x' := h
      injection h' with e1
      rw [← e1]
      exact userReach_refl hg hel
    · have h' : XStepResult.normal x = .exception e x' := h
      cases h'
  | succ n ih =>
    intro x hg hel ht
    rcases xstep_el0 (σ := σ) x hg hel hp ht with ⟨x1, h1, hF⟩ | ⟨e, h1⟩
    · have hg1 : Good σ x1.core := kstep_good hg (frame0_kstep (fun _ hx => user_not_protected hg.inv hx) hF)
      have hel1 : x1.core.PSTATE.EL = .EL0 := hF.el.trans hel
      have ht1 : x1.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid := (congrArg SysRegs.TTBR0_EL1 hF.sys).trans ht
      obtain ⟨ihn, ihe⟩ := ih x1 hg1 hel1 ht1
      have hr : xrun (n + 1) x = xrun n x1 := xrun_succ_of_step n h1
      refine ⟨fun x' h => ?_, fun e x' h => ?_⟩
      · rw [hr] at h
        obtain ⟨f2, g2, e2⟩ := ihn x' h
        exact ⟨frame0_trans hF f2, g2, e2⟩
      · rw [hr] at h
        obtain ⟨u, ⟨f2, g2, e2⟩, hu⟩ := ihe e x' h
        exact ⟨u, ⟨frame0_trans hF f2, g2, e2⟩, hu⟩
    · have hr : xrun (n + 1) x = .exception e ⟨takeException x.core e, x.V⟩ := by
        show (match xstep x with
          | .normal x' => xrun n x'
          | .exception e x' => .exception e x') = _
        rw [h1]
      refine ⟨fun x' h => ?_, fun e' x' h => ?_⟩
      · rw [hr] at h
        cases h
      · rw [hr] at h
        injection h with he hx
        rw [← he, ← hx]
        exact ⟨x, userReach_refl hg hel, h1, rfl⟩

theorem frame0_agree {σ : Sys} {p : Nat} {s s' : State} (h : Frame0 (InP σ p) s s') :
    Agree s'.mem s.mem (fun v => σ.owner (v / 4096) = .user p) :=
  fun x hx => by
    by_cases hne : s'.mem x = s.mem x
    · exact hne
    · exact absurd (h.mem x hne) hx

/-! ## The chain -/

/-- The layout assumptions on the process `p` and the thread entering it
with `__pt_run_user` in `y`: the `KCTX` block (on the thread's kernel
stack) and the trap frame (in the thread's control block) are not in a
frame `p` owns, the `KCTX` block not in a table frame; the translation
context `W` includes `p`'s frames. -/
structure UserLayout (σ : Sys) (p : Nat) (W : Nat → Prop) (y : XState) : Prop where
  w_user : ∀ v, σ.owner (v / 4096) = .user p → W v
  kc_user : ∀ v, kcW (puK y) v → σ.owner (v / 4096) ≠ .user p
  fr_user : ∀ v, frW (y.core.rX 0).toNat v → σ.owner (v / 4096) ≠ .user p
  kc_prot : ∀ v, kcW (puK y) v → ¬Protected σ (v / 4096)

/-- What the run from `__pt_run_user`'s `eret` keeps: in a state `u`
reached from it, the `KCTX` block, the trap frame and `SP_EL1` are as
`__pt_run_user` left them, and the translation context holds. -/
structure KeptAt (r : State) (W : Nat → Prop) (y : XState) (f : TrapFrame) (u : XState) : Prop where
  kctx : KctxAt u.core.mem (puK y) (kctxOf y)
  frame : TrapAt u.core.mem (y.core.rX 0).toNat f
  sp : u.core.SP_EL1 = BitVec.ofNat 64 (puK y)
  sctlr : u.core.sys.SCTLR_EL1 = r.sys.SCTLR_EL1
  tcr : u.core.sys.TCR_EL1 = r.sys.TCR_EL1
  ttbr0 : u.core.sys.TTBR0_EL1 = r.sys.TTBR0_EL1
  mair : u.core.sys.MAIR_EL1 = r.sys.MAIR_EL1
  vbar : u.core.sys.VBAR_EL1 = y.core.sys.VBAR_EL1
  mem : Agree u.core.mem r.mem W
  el1 : r.PSTATE.EL = .EL1

section
variable {σ : Sys} {p : Nat} {P : Proc} {r : State} {W : Nat → Prop} {y : XState} {f : TrapFrame} {ps : PState}

/-- **`__pt_run_user`, then user code.** After the 53 steps of
`run_user_enter`, the state `z0` is at EL0 with `Good`, and every state the
user code reaches keeps what the vector code relies on (`KeptAt`). -/
theorem run_user_reach (h : PushPre r W y) (ha : RunArg r W y f) (hp : f.spsr = spsrOf (userPState ps))
    (hg : Good σ y.core) (hP : σ.procs p = .some P) (ht : y.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid)
    (hL : UserLayout σ p W y) :
    ∃ z0, xrun 53 y = .normal z0 ∧ Restored z0 f ∧ z0.core.PSTATE = userPState ps ∧ Good σ z0.core ∧
      z0.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid ∧ ∀ u, UserReach σ p z0 u → KeptAt r W y f u := by
  obtain ⟨z0, hz0, hR, hps, hsp, hkc, hfr, hag, htlb, httbr, htcr, hsctlr, _, hmair, hvb⟩ := run_user_enter ps h ha hp
  have hg0 : Good σ z0.core := kstep_good hg (trap_path_kstep (fun v hv => hL.kc_prot v hv) hag httbr htcr hsctlr htlb)
  refine ⟨z0, hz0, hR, hps, hg0, httbr.trans ht, fun u hu => ?_⟩
  have hagu := frame0_agree hu.frame
  have hK : puK y + 176 ≤ 2 ^ 64 := by
    have := y.core.SP_EL1.isLt
    unfold puK
    omega
  have hs := hu.frame.sys
  refine ⟨kctx_agree hkc hagu (fun v h1 h2 hv => hL.kc_user v ⟨h1, h2⟩ hv) hK,
    trap_agree hfr hagu (fun v h1 h2 hv => hL.fr_user v ⟨h1, h2⟩ hv) ha.lt, hu.frame.sp1.trans hsp,
    ((congrArg SysRegs.SCTLR_EL1 hs).trans hsctlr).trans h.ctx.sctlr,
    ((congrArg SysRegs.TCR_EL1 hs).trans htcr).trans h.ctx.tcr,
    ((congrArg SysRegs.TTBR0_EL1 hs).trans httbr).trans h.ctx.ttbr0,
    ((congrArg SysRegs.MAIR_EL1 hs).trans hmair).trans h.ctx.mair,
    (congrArg SysRegs.VBAR_EL1 hs).trans hvb,
    agree_trans hagu (agree_trans hag h.ctx.mem h.wsub) hL.w_user, h.ctx.el.symm.trans h.el⟩

theorem kept_ctx {u : XState} (hk : KeptAt r W y f u) (s : State) (h1 : s.sys.SCTLR_EL1 = u.core.sys.SCTLR_EL1)
    (h2 : s.sys.TCR_EL1 = u.core.sys.TCR_EL1) (h3 : s.sys.TTBR0_EL1 = u.core.sys.TTBR0_EL1)
    (h4 : s.sys.MAIR_EL1 = u.core.sys.MAIR_EL1) (h5 : s.PSTATE.EL = .EL1) (hm : s.mem = u.core.mem) : Ctx r W s := by
  refine ⟨h1.trans hk.sctlr, h2.trans hk.tcr, h3.trans hk.ttbr0, h4.trans hk.mair, h5.trans hk.el1.symm, ?_⟩
  rw [hm]
  exact hk.mem

/-- **`Trapped` for a synchronous exception.** Every exception that ends
a run of user code started by `__pt_run_user` enters vector entry 8 with
`SP_EL1` at the `KCTX` block it pushed: `Trapped` holds. -/
theorem user_run_trapped (h : PushPre r W y) (ha : RunArg r W y f) (hp : f.spsr = spsrOf (userPState ps))
    (hvbar : y.core.sys.VBAR_EL1 = ptVectorsAddr) (hg : Good σ y.core) (hP : σ.procs p = .some P)
    (ht : y.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (hL : UserLayout σ p W y) :
    ∃ z0, xrun 53 y = .normal z0 ∧ Restored z0 f ∧ z0.core.PSTATE = userPState ps ∧
      ∀ (n : Nat) (e : Exception) (x' : XState), xrun (53 + n) y = .exception e x' →
        ∃ u, UserReach σ p z0 u ∧ KeptAt r W y f u ∧ xstep u = .exception e x' ∧
          x' = ⟨takeException u.core e, u.V⟩ ∧ Trapped r W x' (puK y) (kctxOf y) vecSyncIdx := by
  obtain ⟨z0, hz0, hR, hps, hg0, ht0, hk⟩ := run_user_reach h ha hp hg hP ht hL
  have hel0 : z0.core.PSTATE.EL = .EL0 := by rw [hps]; rfl
  refine ⟨z0, hz0, hR, hps, fun n e x' hx => ?_⟩
  rw [xrun_add, hz0] at hx
  have hx' : xrun n z0 = .exception e x' := hx
  obtain ⟨u, hu, hst, hxu⟩ := (el0_run hP n z0 hg0 hel0 ht0).2 e x' hx'
  have hku := hk u hu
  refine ⟨u, hu, hku, hst, hxu, ?_⟩
  rw [hxu]
  obtain ⟨e1, e2, _, _, _, _, _, e8, e9, _, _, _, _, _, _, _, _, _⟩ := takeException_el0 u.core e hu.el
  have hpc : (takeException u.core e).PC = BitVec.ofNat 64 (vecLo + 4 * vecSyncIdx) := by
    rw [e1, hku.vbar, hvbar, vecSync_pt]
  have hps' := e2
  refine ⟨kept_ctx hku (takeException u.core e) rfl rfl rfl rfl (by rw [hps']) e9, hpc, by rw [hps'], by rw [hps'], by rw [hps'], ?_, ?_⟩
  · rw [e8]
    exact hku.sp
  · show KctxAt u.core.mem _ _
    exact hku.kctx

/-- **`Trapped` for an IRQ.** An IRQ taken at any point of the run enters
vector entry 9 with `SP_EL1` at the `KCTX` block: `Trapped` holds. -/
theorem user_irq_trapped (h : PushPre r W y) (ha : RunArg r W y f) (hp : f.spsr = spsrOf (userPState ps))
    (hvbar : y.core.sys.VBAR_EL1 = ptVectorsAddr) (hg : Good σ y.core) (hP : σ.procs p = .some P)
    (ht : y.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (hL : UserLayout σ p W y) :
    ∃ z0, xrun 53 y = .normal z0 ∧ Restored z0 f ∧ z0.core.PSTATE = userPState ps ∧
      ∀ (n : Nat) (u : XState) (s' : State), xrun (53 + n) y = .normal u → takeInterrupt u.core false = .some s' →
        UserReach σ p z0 u ∧ KeptAt r W y f u ∧ Trapped r W ⟨s', u.V⟩ (puK y) (kctxOf y) vecIrqIdx := by
  obtain ⟨z0, hz0, hR, hps, hg0, ht0, hk⟩ := run_user_reach h ha hp hg hP ht hL
  have hel0 : z0.core.PSTATE.EL = .EL0 := by rw [hps]; rfl
  refine ⟨z0, hz0, hR, hps, fun n u s' hx hi => ?_⟩
  rw [xrun_add, hz0] at hx
  have hx' : xrun n z0 = .normal u := hx
  have hu := (el0_run hP n z0 hg0 hel0 ht0).1 u hx'
  have hku := hk u hu
  obtain ⟨i1, i2, _, _, _, i6, _, i8, i9, _, _, _, i13, i14, i15, i16⟩ := el0_irq_entry u.core s' u.V hu.el
    (hku.vbar.trans hvbar) hi
  refine ⟨hu, hku, kept_ctx hku _ i15 i14 i13 i16 (by rw [i2]) i9, i1, by rw [i2], by rw [i2], by rw [i2], ?_, ?_⟩
  · show s'.SP_EL1 = _
    rw [i8]
    exact hku.sp
  · show KctxAt s'.mem _ _
    rw [i9]
    exact hku.kctx

/-- The trap frame of an exception taken from the user state `u`. -/
theorem savedFrame_user (u : XState) (e : Exception) :
    savedFrame ⟨takeException u.core e, u.V⟩ =
      { x := fun i => u.core.rX i, elr := e.elr u.core.PC, spsr := spsrOf u.core.PSTATE, fpcr := u.core.sys.FPCR,
        fpsr := u.core.sys.FPSR, spEl0 := u.core.SP_EL0, q := fun k => u.rQ k } := by
  cases e <;> rfl

/-- **End to end: into user mode and back.** `__pt_run_user` is called
(`y`) with the trap frame holding `f` (an EL0t `SPSR`), `VBAR_EL1` at
`__pt_vectors` and process `p`'s tables loaded. Its `eret` (53 steps)
starts the user code with the frame's registers; the user code runs any
number of instructions; when one of them takes an exception (`xrun (53 +
n) y = .exception e x'`), it is taken from a user state `u` reached by EL0
steps of `p`, and 60 steps later `__pt_run_user` returns to its caller
(`PC = x30` of the call) with `x0 = LEAVE_SYNC = 0`, the callee-saved
`x19`–`x30`, `d8`–`d15`, `FPCR` and `SP` as at the call, and the trap frame
holding the user state at the exception: `x0`–`x30`, the return address,
`PSTATE`, `FPCR`, `FPSR`, `SP_EL0` and `q0`–`q31` of `u`. -/
theorem user_trap_exit (h : PushPre r W y) (ha : RunArg r W y f) (hp : f.spsr = spsrOf (userPState ps))
    (hvbar : y.core.sys.VBAR_EL1 = ptVectorsAddr) (hg : Good σ y.core) (hP : σ.procs p = .some P)
    (ht : y.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (hL : UserLayout σ p W y)
    (hu : UserRun r W (puK y) (kctxOf y)) :
    ∃ z0, xrun 53 y = .normal z0 ∧ Restored z0 f ∧ z0.core.PSTATE = userPState ps ∧
      ∀ (n : Nat) (e : Exception) (x' : XState), xrun (53 + n) y = .exception e x' →
        ∃ u, UserReach σ p z0 u ∧ x' = ⟨takeException u.core e, u.V⟩ ∧
        ∃ z, xrun 60 x' = .normal z ∧
          TrapAt z.core.mem (y.core.rX 0).toNat
            { x := fun i => u.core.rX i, elr := e.elr u.core.PC, spsr := spsrOf u.core.PSTATE,
              fpcr := u.core.sys.FPCR, fpsr := u.core.sys.FPSR, spEl0 := u.core.SP_EL0, q := fun k => u.rQ k } ∧
          z.core.PC = y.core.rX 30 ∧ z.core.rX 0 = 0 ∧ (∀ i, 19 ≤ i → i < 19 + 12 → z.core.rX i = y.core.rX i) ∧
          (∀ i, 8 ≤ i → i < 8 + 8 → z.rD i = y.rD i) ∧ z.core.SP_EL1 = y.core.SP_EL1 ∧
          z.core.sys.FPCR = y.core.sys.FPCR := by
  obtain ⟨z0, hz0, hR, hps, hrun⟩ := user_run_trapped h ha hp hvbar hg hP ht hL
  refine ⟨z0, hz0, hR, hps, fun n e x' hx => ?_⟩
  obtain ⟨u, hu', _, _, hxu, htr⟩ := hrun n e x' hx
  obtain ⟨z, hz, hf, hpc, h0, hcs, hd, hsp, hfpcr, _⟩ := el0_sync_exit hu htr
  refine ⟨u, hu', hxu, z, hz, ?_, hpc, h0, hcs, hd, ?_, hfpcr⟩
  · rw [← savedFrame_user u e, ← hxu]
    exact hf
  · rw [hsp]
    show BitVec.ofNat 64 (y.core.SP_EL1.toNat - 176 + 176) = _
    rw [Nat.sub_add_cancel h.sp_ge, BitVec.ofNat_toNat]

/-- **End to end, a system call.** As `user_trap_exit` for an exception
that is an `svc #imm`: `__pt_run_user` returns to its caller with the
frame holding the user state, and when the kernel calls it again with that
state and the result `v` in `x0` (the assumption on the Rust code), the
user code resumes after the `svc` with all its registers but `x0`
(`syscall_resume`), given that the user `PSTATE` at the `svc` is an EL0t
one with `DAIF` clear (`userPState`), as `run_user` started it. -/
theorem user_syscall_round_trip (h : PushPre r W y) (ha : RunArg r W y f) (hp : f.spsr = spsrOf (userPState ps))
    (hvbar : y.core.sys.VBAR_EL1 = ptVectorsAddr) (hg : Good σ y.core) (hP : σ.procs p = .some P)
    (ht : y.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (hL : UserLayout σ p W y)
    (hu : UserRun r W (puK y) (kctxOf y)) :
    ∃ z0, xrun 53 y = .normal z0 ∧ Restored z0 f ∧ z0.core.PSTATE = userPState ps ∧
      ∀ (n : Nat) (imm : BitVec 16) (x' : XState), xrun (53 + n) y = .exception (.SVC imm) x' →
        ∃ u, UserReach σ p z0 u ∧ xstep u = .exception (.SVC imm) x' ∧
        (∃ z, xrun 60 x' = .normal z ∧ TrapAt z.core.mem (y.core.rX 0).toNat (savedFrame x') ∧
          z.core.PC = y.core.rX 30 ∧ z.core.rX 0 = 0) ∧
        ∀ {W' : Nat → Prop} {r' : State} (y' : XState) (v : BitVec 64),
          u.core.PSTATE = userPState u.core.PSTATE → PushPre r' W' y' →
          RunArg r' W' y' (syscallFrame (savedFrame x') v) →
          ∃ z, xrun 53 y' = .normal z ∧ (∀ i, 1 ≤ i → i < 31 → z.core.rX i = u.core.rX i) ∧ z.core.rX 0 = v ∧
            z.core.PC = u.core.PC + 4 ∧ z.core.PSTATE = u.core.PSTATE ∧ z.core.SP_EL0 = u.core.SP_EL0 ∧
            (∀ i, i < 32 → z.rQ i = u.rQ i) ∧ z.core.sys.FPCR = u.core.sys.FPCR ∧
            z.core.sys.FPSR = u.core.sys.FPSR := by
  obtain ⟨z0, hz0, hR, hps, hrun⟩ := user_run_trapped h ha hp hvbar hg hP ht hL
  refine ⟨z0, hz0, hR, hps, fun n imm x' hx => ?_⟩
  obtain ⟨u, hu', hku, hst, _, htr⟩ := hrun n (.SVC imm) x' hx
  obtain ⟨z, hz, hf, hpc, h0, _⟩ := el0_sync_exit hu htr
  exact ⟨u, hu', hst, ⟨z, hz, hf, hpc, h0⟩, fun y' v hpu hy ha' =>
    syscall_resume u x' y' imm v hu'.el hpu (hku.vbar.trans hvbar) hst hy ha'⟩

/-- **End to end, IRQ**: an IRQ taken at any point of the user run enters
`__pt_el0_irq`, and 47 steps later the Rust IRQ code is called with the
trap frame holding the interrupted user state (`el0_irq_enter`). -/
theorem user_irq_enter (h : PushPre r W y) (ha : RunArg r W y f) (hp : f.spsr = spsrOf (userPState ps))
    (hvbar : y.core.sys.VBAR_EL1 = ptVectorsAddr) (hg : Good σ y.core) (hP : σ.procs p = .some P)
    (ht : y.core.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (hL : UserLayout σ p W y)
    (hu : UserRun r W (puK y) (kctxOf y)) :
    ∃ z0, xrun 53 y = .normal z0 ∧ Restored z0 f ∧
      ∀ (n : Nat) (u : XState) (s' : State), xrun (53 + n) y = .normal u → takeInterrupt u.core false = .some s' →
        UserReach σ p z0 u ∧ ∃ z, xrun 47 ⟨s', u.V⟩ = .normal z ∧
          TrapAt z.core.mem (y.core.rX 0).toNat (savedFrame ⟨s', u.V⟩) ∧ z.core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 0) := by
  obtain ⟨z0, hz0, hR, _, hrun⟩ := user_irq_trapped h ha hp hvbar hg hP ht hL
  refine ⟨z0, hz0, hR, fun n u s' hx hi => ?_⟩
  obtain ⟨hu', _, htr⟩ := hrun n u s' hx hi
  obtain ⟨z, hz, hf, _, hpc, _⟩ := el0_irq_enter hu htr
  exact ⟨hu', z, hz, hf, hpc⟩

end

end PtOs
