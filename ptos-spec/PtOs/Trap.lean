/-!
# The EL0 exception paths of pt-os, on the extracted bytes

The segments of `PtOs.TrapSteps`, composed into the paths the vector code
takes (all on the instruction words of the pinned pt-os ELF):

* `el0_exception_entry`, `el0_irq_entry`: an exception or IRQ taken at EL0
  lands at `__pt_vectors + 0x400` / `+ 0x480` (with `VBAR_EL1` at
  `__pt_vectors`) at EL1 on `SP_EL1`, `DAIF` masked, the return address in
  `ELR_EL1` (after the `svc` for a system call) and the interrupted `PSTATE`
  in `SPSR_EL1`, the registers untouched.
* `run_user_enter` (`__pt_run_user` falling into `__pt_eret_to_user`, 53
  steps): the kernel context is pushed and the `eret` lands at EL0 with
  every user register from the trap frame, `PC = ELR = frame.elr` and
  `PSTATE` from `frame.spsr`.
* `el0_sync_exit` (vector entry 8, `__pt_el0_sync`, `__pt_leave_user`, 60
  steps): the user state at the trap is stored in the trap frame and
  `__pt_run_user` returns to its caller with `x0 = 0` and the kernel context
  restored; `ESR_EL1`, `FAR_EL1` are untouched.
* `el0_irq_enter` (vector entry 9 and `__pt_el0_irq` up to the call of
  `irq_stack_top`, 47 steps), `el0_irq_resume` (back to EL0 through
  `__pt_eret_to_user`, 43 steps) and `el0_irq_leave` (out through
  `__pt_leave_user` with `x0 = 1`, 18 steps).
* `syscall_round_trip`: a system call at EL0 comes back to EL0 at the
  instruction after the `svc` with every register as it was except `x0`,
  given what is assumed of the Rust code between the two halves
  (`ptos-spec/ASSUMPTIONS.md`).
* `trap_path_kstep`: each path is a `KStep.other`, so `Good` (and with it
  isolation) is preserved.
-/

import PtOs.TrapSteps
import PtOs.El0Step

namespace PtOs

open Arm64

/-! ## Bounded quantifiers by cases -/

theorem forall_lt_zero {P : Nat → Prop} : ∀ i, i < 0 → P i := fun i hi => absurd hi (Nat.not_succ_le_zero i)

theorem forall_lt_succ {P : Nat → Prop} {n : Nat} (h1 : ∀ i, i < n → P i) (h2 : P n) : ∀ i, i < n + 1 → P i := by
  intro i hi
  by_cases e : i = n
  · rw [e]
    exact h2
  · exact h1 i (by omega)

theorem xrun_comp {m n : Nat} {x y z : XState} (h1 : xrun m x = .normal y) (h2 : xrun n y = .normal z) :
    xrun (m + n) x = .normal z := by
  rw [xrun_add, h1]
  exact h2

/-! ## The saved user state -/

/-- The user state an exception from EL0 hands to the vector code, in the
trap frame's layout: the registers at the first instruction of the handler
(where `ELR_EL1` and `SPSR_EL1` hold the return address and the
interrupted `PSTATE`). -/
def savedFrame (x : XState) : TrapFrame :=
  { x := fun i => x.core.rX i, elr := x.core.sys.ELR_EL1, spsr := x.core.sys.SPSR_EL1, fpcr := x.core.sys.FPCR,
    fpsr := x.core.sys.FPSR, spEl0 := x.core.SP_EL0, q := fun k => x.rQ k }

/-- The frame registers loaded into a state. -/
structure Restored (z : XState) (f : TrapFrame) : Prop where
  x : ∀ i, i < 31 → z.core.rX i = f.x i
  q : ∀ k, k < 32 → z.rQ k = f.q k
  spEl0 : z.core.SP_EL0 = f.spEl0
  fpcr : z.core.sys.FPCR = f.fpcr
  fpsr : z.core.sys.FPSR = f.fpsr
  elr : z.core.sys.ELR_EL1 = f.elr
  spsr : z.core.sys.SPSR_EL1 = f.spsr
  pc : z.core.PC = f.elr

/-! ## Exception entry from EL0 -/

theorem vecSync_pt : vecLowerSync ptVectorsAddr = BitVec.ofNat 64 (vecLo + 4 * vecSyncIdx) := by decide

theorem vecIrq_pt : vecLowerIrq ptVectorsAddr = BitVec.ofNat 64 (vecLo + 4 * vecIrqIdx) := by decide

/-- **Exception entry from EL0.** With `VBAR_EL1` at `__pt_vectors`, an
exception taken by an instruction at EL0 enters vector entry 8 (`+0x400`)
at EL1 on `SP_EL1` with `D`, `A`, `I`, `F` masked; `ELR_EL1` is the
return address (after the `svc` for a system call), `SPSR_EL1` the
interrupted `PSTATE`, `ESR_EL1` the syndrome; the registers, `SP_EL0`,
`SP_EL1`, the SIMD&FP registers, memory, the TLB and the translation
registers are unchanged. -/
theorem el0_exception_entry (x x' : XState) (e : Exception) (hel : x.core.PSTATE.EL = .EL0)
    (hv : x.core.sys.VBAR_EL1 = ptVectorsAddr) (h : xstep x = .exception e x') :
    x'.core.PC = BitVec.ofNat 64 (vecLo + 4 * vecSyncIdx) ∧
    x'.core.PSTATE = { x.core.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true,
      IL := false } ∧
    x'.core.sys.ELR_EL1 = e.elr x.core.PC ∧ x'.core.sys.SPSR_EL1 = spsrOf x.core.PSTATE ∧
    x'.core.sys.ESR_EL1 = e.esr true ∧
    x'.core.R = x.core.R ∧ x'.core.SP_EL0 = x.core.SP_EL0 ∧ x'.core.SP_EL1 = x.core.SP_EL1 ∧ x'.V = x.V ∧
    x'.core.mem = x.core.mem ∧ x'.core.tlb = x.core.tlb ∧ x'.core.sys.FPCR = x.core.sys.FPCR ∧
    x'.core.sys.FPSR = x.core.sys.FPSR ∧ x'.core.sys.TTBR0_EL1 = x.core.sys.TTBR0_EL1 ∧
    x'.core.sys.TCR_EL1 = x.core.sys.TCR_EL1 ∧ x'.core.sys.SCTLR_EL1 = x.core.sys.SCTLR_EL1 ∧
    x'.core.sys.MAIR_EL1 = x.core.sys.MAIR_EL1 := by
  rw [xstep_exception x e x' h]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h13, h14, h15, h16, _⟩ :=
    takeException_el0 x.core e hel
  rw [hv, vecSync_pt] at h1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- **IRQ entry from EL0**: as `el0_exception_entry`, at vector entry 9
(`+0x480`), with `ELR_EL1` the interrupted instruction. -/
theorem el0_irq_entry (s s' : State) (V : Fin 32 → BitVec 128) (hel : s.PSTATE.EL = .EL0)
    (hv : s.sys.VBAR_EL1 = ptVectorsAddr) (h : takeInterrupt s false = .some s') :
    s'.PC = BitVec.ofNat 64 (vecLo + 4 * vecIrqIdx) ∧
    s'.PSTATE = { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true, IL := false } ∧
    s'.sys.ELR_EL1 = s.PC ∧ s'.sys.SPSR_EL1 = spsrOf s.PSTATE ∧ s'.sys.ESR_EL1 = s.sys.ESR_EL1 ∧
    s'.R = s.R ∧ s'.SP_EL0 = s.SP_EL0 ∧ s'.SP_EL1 = s.SP_EL1 ∧ s'.mem = s.mem ∧ s'.tlb = s.tlb ∧
    s'.sys.FPCR = s.sys.FPCR ∧ s'.sys.FPSR = s.sys.FPSR ∧ s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1 ∧
    s'.sys.TCR_EL1 = s.sys.TCR_EL1 ∧ s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1 ∧ s'.sys.MAIR_EL1 = s.sys.MAIR_EL1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h13, h14, h15, h16, _⟩ := takeInterrupt_el0 s s' hel h
  rw [hv, vecIrq_pt] at h1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-! ## `__pt_eret_to_user` -/

section
variable {r : State} {W : Nat → Prop} {y : XState} {f : TrapFrame}

theorem re_restored (h : RestorePre r W y f) : Restored (re40 y f) f :=
  { x := (forall_lt_succ (n := 30) (forall_lt_succ (n := 29) (forall_lt_succ (n := 28) (forall_lt_succ (n := 27) (forall_lt_succ (n := 26) (forall_lt_succ (n := 25) (forall_lt_succ (n := 24) (forall_lt_succ (n := 23) (forall_lt_succ (n := 22) (forall_lt_succ (n := 21) (forall_lt_succ (n := 20) (forall_lt_succ (n := 19) (forall_lt_succ (n := 18) (forall_lt_succ (n := 17) (forall_lt_succ (n := 16) (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl),
    q := (forall_lt_succ (n := 31) (forall_lt_succ (n := 30) (forall_lt_succ (n := 29) (forall_lt_succ (n := 28) (forall_lt_succ (n := 27) (forall_lt_succ (n := 26) (forall_lt_succ (n := 25) (forall_lt_succ (n := 24) (forall_lt_succ (n := 23) (forall_lt_succ (n := 22) (forall_lt_succ (n := 21) (forall_lt_succ (n := 20) (forall_lt_succ (n := 19) (forall_lt_succ (n := 18) (forall_lt_succ (n := 17) (forall_lt_succ (n := 16) (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl),
    spEl0 := rfl, fpcr := rfl, fpsr := rfl, elr := rfl, spsr := rfl, pc := rfl }

theorem re_pstate (h : RestorePre r W y f) (p : PState) (hp : f.spsr = spsrOf (userPState p)) :
    (re40 y f).core.PSTATE = userPState p :=
  eret_userPState (re39 y f).core p hp

theorem re_same (h : RestorePre r W y f) :
    (re40 y f).core.SP_EL1 = y.core.SP_EL1 ∧ (re40 y f).core.mem = y.core.mem ∧ (re40 y f).core.tlb = y.core.tlb ∧
    (re40 y f).core.sys.TTBR0_EL1 = y.core.sys.TTBR0_EL1 ∧ (re40 y f).core.sys.TCR_EL1 = y.core.sys.TCR_EL1 ∧
    (re40 y f).core.sys.SCTLR_EL1 = y.core.sys.SCTLR_EL1 ∧ (re40 y f).core.sys.TPIDR_EL0 = y.core.sys.TPIDR_EL0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

theorem forall_rng_zero {P : Nat → Prop} {lo : Nat} : ∀ i, lo ≤ i → i < lo + 0 → P i :=
  fun i h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)

theorem forall_rng_succ {P : Nat → Prop} {lo n : Nat} (h1 : ∀ i, lo ≤ i → i < lo + n → P i) (h2 : P (lo + n)) :
    ∀ i, lo ≤ i → i < lo + (n + 1) → P i := by
  intro i ha hb
  by_cases e : i = lo + n
  · rw [e]
    exact h2
  · exact h1 i ha (by omega)

/-! ## `__pt_run_user` into `__pt_eret_to_user` -/

section
variable {r : State} {W : Nat → Prop} {y : XState}

theorem pu_x0 : (pu13 y).core.rX 0 = y.core.rX 0 := rfl

theorem pu_sp : (pu13 y).core.SP_EL1 = y.core.SP_EL1 - BitVec.ofNat 64 176 := rfl

theorem pu_mem : (pu13 y).core.mem = puM11 y := rfl

theorem pu_kctx (h : PushPre r W y) : KctxAt (pu13 y).core.mem (puK y) (kctxOf y) :=
  fun i hi => readLE_frame (puF11 h) i (by omega)

/-- What `__pt_run_user` needs of its argument besides `PushPre`: the
frame at `x0`, aligned, away from the `KCTX` block, readable through the
identity map. -/
structure RunArg (r : State) (W : Nat → Prop) (y : XState) (f : TrapFrame) : Prop where
  code : CodeOk r W eretLo ptEretToUserCode
  al : (y.core.rX 0).toNat % 16 = 0
  lt : (y.core.rX 0).toNat + 800 ≤ 2 ^ 64
  frame : TrapAt y.core.mem (y.core.rX 0).toNat f
  disj : (y.core.rX 0).toNat + 800 ≤ puK y ∨ puK y + 176 ≤ (y.core.rX 0).toNat
  read_id : ∀ va : BitVec 64, frW (y.core.rX 0).toNat va.toNat → IdAt r W .READ va

theorem pu_restore {f : TrapFrame} (h : PushPre r W y) (ha : RunArg r W y f) : RestorePre r W (pu13 y) f := by
  have e : reF (pu13 y) = (y.core.rX 0).toNat := congrArg BitVec.toNat pu_x0
  refine ⟨puC13 h, ?_, ha.code, h.il, h.el, h.spsel, ?_, ?_, ?_, ?_⟩
  · exact (puP13 h).trans (congrArg (BitVec.ofNat 64) (by decide))
  · rw [e]
    exact ha.al
  · rw [e]
    exact ha.lt
  · rw [e]
    have hd := ha.disj
    exact trap_agree ha.frame (puA11 h) (fun v h1 h2 hv => by
      have := hv.1
      have := hv.2
      omega) ha.lt
  · rw [e]
    exact ha.read_id

/-- **`__pt_run_user` enters user mode** (53 steps): from the call with
`x0` the trap frame holding `f` (whose `SPSR` is an EL0t `PSTATE`, as
`run_user` makes it), the kernel context is pushed below `SP` and the
`eret` lands at EL0 with every register from the frame, `PC = ELR =
frame.elr`; memory changed only in the `KCTX` block, the translation
registers and the TLB untouched. -/
theorem run_user_enter {f : TrapFrame} (p : PState) (h : PushPre r W y) (ha : RunArg r W y f)
    (hp : f.spsr = spsrOf (userPState p)) :
    ∃ z, xrun 53 y = .normal z ∧ Restored z f ∧ z.core.PSTATE = userPState p ∧
      z.core.SP_EL1 = BitVec.ofNat 64 (puK y) ∧ KctxAt z.core.mem (puK y) (kctxOf y) ∧
      TrapAt z.core.mem (y.core.rX 0).toNat f ∧ Agree z.core.mem y.core.mem (kcW (puK y)) ∧
      z.core.tlb = y.core.tlb ∧ z.core.sys.TTBR0_EL1 = y.core.sys.TTBR0_EL1 ∧
      z.core.sys.TCR_EL1 = y.core.sys.TCR_EL1 ∧ z.core.sys.SCTLR_EL1 = y.core.sys.SCTLR_EL1 ∧
      z.core.sys.TPIDR_EL0 = y.core.sys.TPIDR_EL0 := by
  have hr := pu_restore h ha
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := re_same hr
  have e : reF (pu13 y) = (y.core.rX 0).toNat := congrArg BitVec.toNat pu_x0
  refine ⟨re40 (pu13 y) f, xrun_comp (pu_run h) (re_run hr), re_restored hr, re_pstate hr p hp, ?_, ?_, ?_, ?_,
    s3, s4, s5, s6, s7⟩
  · rw [s1, pu_sp]
    exact push_sub y h
  · rw [s2]
    exact pu_kctx h
  · rw [s2, ← e]
    exact hr.frame
  · rw [s2, pu_mem]
    exact puA11 h

end

/-! ## The thread while it runs at EL0 -/

/-- The kernel side of a thread running user code: `__pt_run_user` left
the `KCTX` block `k` at `C` (`SP_EL1`), whose first slot is the trap frame
`F = k.frame`; the scratch slot `[C - 16, C)` below it, the frame and the
block are mapped by the kernel's identity map, the code by `CodeOk`; the
path may write the frame and the scratch slot (`W`). -/
structure UserRun (r : State) (W : Nat → Prop) (C : Nat) (k : Kctx) : Prop where
  vec : CodeOk r W vecLo ptVectorsCode
  sync : CodeOk r W syncLo ptEl0SyncCode
  irq : CodeOk r W irqLo ptEl0IrqCode
  leave : CodeOk r W leaveLo ptLeaveUserCode
  eret : CodeOk r W eretLo ptEretToUserCode
  c_ge : 16 ≤ C
  c_al : C % 16 = 0
  c_lt : C + 176 ≤ 2 ^ 64
  f_al : k.frame.toNat % 16 = 0
  f_lt : k.frame.toNat + 800 ≤ 2 ^ 64
  disj : k.frame.toNat + 800 ≤ C - 16 ∨ C + 176 ≤ k.frame.toNat
  w_sc : ∀ v, scW (C - 16) v → W v
  w_fr : ∀ v, frW k.frame.toNat v → W v
  wr_sc : ∀ va : BitVec 64, scW (C - 16) va.toNat → IdAt r W .WRITE va
  rd_sc : ∀ va : BitVec 64, scW (C - 16) va.toNat → IdAt r W .READ va
  wr_fr : ∀ va : BitVec 64, frW k.frame.toNat va.toNat → IdAt r W .WRITE va
  rd_fr : ∀ va : BitVec 64, frW k.frame.toNat va.toNat → IdAt r W .READ va
  rd_kc : ∀ va : BitVec 64, kcW C va.toNat → IdAt r W .READ va

/-- The first instruction of the vector entry `idx`, taken from EL0
(`el0_exception_entry`, `el0_irq_entry`), with `SP_EL1` at the `KCTX`
block. -/
structure Trapped (r : State) (W : Nat → Prop) (x : XState) (C : Nat) (k : Kctx) (idx : Nat) : Prop where
  ctx : Ctx r W x.core
  pc : x.core.PC = BitVec.ofNat 64 (vecLo + 4 * idx)
  il : x.core.PSTATE.IL = false
  el : x.core.PSTATE.EL = .EL1
  spsel : x.core.PSTATE.SPSel = true
  sp : x.core.SP_EL1 = BitVec.ofNat 64 C
  kctx : KctxAt x.core.mem C k

section
variable {r : State} {W : Nat → Prop} {C : Nat} {k : Kctx} {x : XState} {idx : Nat}

theorem veC_eq (hu : UserRun r W C k) (ht : Trapped r W x C k idx) : veC x = C := by
  unfold veC
  rw [ht.sp]
  exact toNat_ofNat_lt (by have := hu.c_lt; omega)

theorem trapped_vec (hu : UserRun r W C k) (ht : Trapped r W x C k idx) : VecPre r W x idx k.frame := by
  have e := veC_eq hu ht
  refine ⟨ht.ctx, ht.pc, hu.vec, ht.il, ht.el, ht.spsel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact hu.c_ge
  · rw [e]
    exact hu.c_al
  · rw [e]
    exact hu.c_lt
  · rw [e]
    exact hu.w_sc
  · rw [e]
    exact hu.wr_sc
  · rw [e]
    exact fun va h1 h2 => hu.rd_kc va ⟨h1, by omega⟩
  · rw [e]
    exact ht.kctx 0 (by decide)

/-- The scratch slot after the vector entry's `stp x0, x1, [sp, #-16]!`. -/
theorem vs_pf (hu : UserRun r W C k) (ht : Trapped r W x C k idx) (fp : BitVec 64) :
    Prefix (vsM1 x fp) (veC x - 16) 16 (frameByte (fun i => if i = 0 then x.core.rX 0 else x.core.rX 1)) := by
  have e := veC_eq hu ht
  have h1 := hu.c_ge
  have h2 := hu.c_lt
  exact prefix_slot 1 (prefix_slot 0 (prefix_zero _ _ _) (x.core.rX 0) rfl (by rw [e]; omega)) (x.core.rX 1) rfl
    (by rw [e]; omega)

theorem vs_S (hu : UserRun r W C k) (ht : Trapped r W x C k idx) (fp : BitVec 64) : saS (vs3 x fp) = C - 16 := by
  have e := veC_eq hu ht
  show (BitVec.ofNat 64 (veC x - 16 + 0)).toNat = _
  rw [e, toNat_ofNat_lt (by have := hu.c_lt; omega)]
  rfl

theorem vi_S (hu : UserRun r W C k) (ht : Trapped r W x C k idx) (fp : BitVec 64) : saS (vi3 x fp) = C - 16 := by
  have e := veC_eq hu ht
  show (BitVec.ofNat 64 (veC x - 16 + 0)).toNat = _
  rw [e, toNat_ofNat_lt (by have := hu.c_lt; omega)]
  rfl

theorem vs_sc (hu : UserRun r W C k) (ht : Trapped r W x C k idx) (fp : BitVec 64) (i : Nat) (hi : i < 2) :
    readLE (vsM1 x fp) (BitVec.ofNat 64 (C - 16 + 8 * i)) 8 = (if i = 0 then x.core.rX 0 else x.core.rX 1).toNat := by
  have e := veC_eq hu ht
  rw [← e]
  exact readLE_frame (vs_pf hu ht fp) i (by omega)

/-- After the vector entry: the save of `__pt_el0_sync` / `__pt_el0_irq`
(at `B`, whose first 40 words are `ptEl0SyncCode`'s). -/
theorem vec_save (hu : UserRun r W C k) (ht : Trapped r W x C k idx) {y : XState} {B : Nat} {ws : List (BitVec 32)}
    (hctx : Ctx r W y.core) (hpc : y.core.PC = BitVec.ofNat 64 (B + 4 * 0)) (hc : CodeOk r W B ws)
    (hlen : 40 ≤ ws.length) (hw : ∀ k, k < 40 → wordAt ws k = wordAt ptEl0SyncCode k)
    (hil : y.core.PSTATE.IL = false) (hel : y.core.PSTATE.EL = .EL1) (hsp : y.core.PSTATE.SPSel = true)
    (hS : saS y = C - 16) (hF : saF y = k.frame.toNat) (hm : y.core.mem = vsM1 x k.frame) :
    SavePre r W y B ws (x.core.rX 0) (x.core.rX 1) := by
  have h1 := hu.c_ge
  have h2 := hu.c_lt
  have h3 := hu.c_al
  have hd := hu.disj
  refine ⟨hctx, hpc, hc, hlen, hw, hil, hel, hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]
    omega
  · rw [hS]
    omega
  · rw [hS, hm]
    exact vs_sc hu ht k.frame 0 (by decide)
  · rw [hS, hm]
    exact vs_sc hu ht k.frame 1 (by decide)
  · rw [hF]
    exact hu.f_al
  · rw [hF]
    exact hu.f_lt
  · rw [hS, hF]
    omega
  · rw [hF]
    exact hu.w_fr
  · rw [hF]
    exact hu.wr_fr
  · rw [hS]
    exact hu.rd_sc

/-- The `KCTX` block survives the vector entry and the save. -/
theorem kctx_after (hu : UserRun r W C k) (ht : Trapped r W x C k idx) {m : BitVec 64 → BitVec 8}
    (hag : Agree m (vsM1 x k.frame) (frW k.frame.toNat)) (hag1 : Agree (vsM1 x k.frame) x.core.mem (scW (veC x - 16))) :
    KctxAt m C k := by
  have e := veC_eq hu ht
  have h1 := hu.c_ge
  have h2 := hu.c_lt
  have hd := hu.disj
  rw [e] at hag1
  exact kctx_agree (kctx_agree ht.kctx hag1 (fun v a b hv => by have := hv.2; omega) hu.c_lt) hag
    (fun v a b hv => by have := hv.1; have := hv.2; omega) hu.c_lt

/-- The frame the save writes is the saved user state. -/
theorem userFrame_saved (x : XState) (fp : BitVec 64) :
    ∀ i, i < 36 → (userFrame (vs3 x fp) (x.core.rX 0) (x.core.rX 1)).slot i = (savedFrame x).slot i :=
  (forall_lt_succ (n := 35) (forall_lt_succ (n := 34) (forall_lt_succ (n := 33) (forall_lt_succ (n := 32) (forall_lt_succ (n := 31) (forall_lt_succ (n := 30) (forall_lt_succ (n := 29) (forall_lt_succ (n := 28) (forall_lt_succ (n := 27) (forall_lt_succ (n := 26) (forall_lt_succ (n := 25) (forall_lt_succ (n := 24) (forall_lt_succ (n := 23) (forall_lt_succ (n := 22) (forall_lt_succ (n := 21) (forall_lt_succ (n := 20) (forall_lt_succ (n := 19) (forall_lt_succ (n := 18) (forall_lt_succ (n := 17) (forall_lt_succ (n := 16) (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)

theorem userFrame_saved_irq (x : XState) (fp : BitVec 64) :
    ∀ i, i < 36 → (userFrame (vi3 x fp) (x.core.rX 0) (x.core.rX 1)).slot i = (savedFrame x).slot i :=
  (forall_lt_succ (n := 35) (forall_lt_succ (n := 34) (forall_lt_succ (n := 33) (forall_lt_succ (n := 32) (forall_lt_succ (n := 31) (forall_lt_succ (n := 30) (forall_lt_succ (n := 29) (forall_lt_succ (n := 28) (forall_lt_succ (n := 27) (forall_lt_succ (n := 26) (forall_lt_succ (n := 25) (forall_lt_succ (n := 24) (forall_lt_succ (n := 23) (forall_lt_succ (n := 22) (forall_lt_succ (n := 21) (forall_lt_succ (n := 20) (forall_lt_succ (n := 19) (forall_lt_succ (n := 18) (forall_lt_succ (n := 17) (forall_lt_succ (n := 16) (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)

/-! ## The synchronous exit -/

theorem sync_save (hu : UserRun r W C k) (ht : Trapped r W x C k vecSyncIdx) :
    SavePre r W (vs3 x k.frame) syncLo ptEl0SyncCode (x.core.rX 0) (x.core.rX 1) :=
  vec_save hu ht (vsC3 (trapped_vec hu ht)) (vsP3 (trapped_vec hu ht)) hu.sync (by decide) (fun _ _ => rfl) ht.il ht.el
    ht.spsel (vs_S hu ht k.frame) rfl rfl

theorem sync_leave (hu : UserRun r W C k) (ht : Trapped r W x C k vecSyncIdx) :
    LeavePre r W (st2 (sa40 (vs3 x k.frame) syncLo ptEl0SyncCode (x.core.rX 0) (x.core.rX 1))) k := by
  have hs := sync_save hu ht
  have ht2 : TailPre r W (sa40 (vs3 x k.frame) syncLo ptEl0SyncCode (x.core.rX 0) (x.core.rX 1)) :=
    ⟨saC40 hs, saP40 hs, hu.sync, ht.il, ht.el⟩
  have e := veC_eq hu ht
  have hC : leC (st2 (sa40 (vs3 x k.frame) syncLo ptEl0SyncCode (x.core.rX 0) (x.core.rX 1))) = C := by
    show (BitVec.ofNat 64 (veC x - 16 + 0) + BitVec.ofNat 64 16).toNat = C
    rw [ofNat_add_ofNat, e, toNat_ofNat_lt (by have := hu.c_lt; omega)]
    have := hu.c_ge
    omega
  refine ⟨stC2 ht2, stP2 ht2, hu.leave, ht.il, ht.el, ht.spsel, ?_, ?_, ?_, ?_⟩
  · rw [hC]
    exact hu.c_al
  · rw [hC]
    exact hu.c_lt
  · rw [hC]
    exact kctx_after hu ht (saA34 hs) (vsA1 (trapped_vec hu ht))
  · rw [hC]
    exact hu.rd_kc

/-- **The synchronous exception path** (vector entry 8, `__pt_el0_sync`,
`__pt_leave_user`: 60 steps). From the first instruction of the vector
entry, with `SP_EL1` at the `KCTX` block `k` that `__pt_run_user` pushed:
the trap frame `k.frame` holds the user state at the trap
(`savedFrame x`: `x0`–`x30`, `ELR`, `SPSR`, `FPCR`, `FPSR`, `SP_EL0`,
`q0`–`q31`), and `__pt_run_user` returns to its caller (`PC = k.x 30`)
with `x0 = LEAVE_SYNC = 0`, `x19`–`x30`, `d8`–`d15`, `FPCR` and `SP` as the
caller had them; `PSTATE` (EL1, interrupts masked), `ESR_EL1`, `FAR_EL1`,
the translation registers and the TLB are untouched, and memory changed
only in the frame and the scratch slot. -/
theorem el0_sync_exit (hu : UserRun r W C k) (ht : Trapped r W x C k vecSyncIdx) :
    ∃ z, xrun 60 x = .normal z ∧ TrapAt z.core.mem k.frame.toNat (savedFrame x) ∧ z.core.PC = k.x 30 ∧
      z.core.rX 0 = 0 ∧ (∀ i, 19 ≤ i → i < 19 + 12 → z.core.rX i = k.x i) ∧
      (∀ i, 8 ≤ i → i < 8 + 8 → z.rD i = k.d i) ∧ z.core.SP_EL1 = BitVec.ofNat 64 (C + 176) ∧
      z.core.sys.FPCR = k.fpcr ∧ z.core.PSTATE = x.core.PSTATE ∧ z.core.sys.ESR_EL1 = x.core.sys.ESR_EL1 ∧
      z.core.sys.FAR_EL1 = x.core.sys.FAR_EL1 ∧ z.core.tlb = x.core.tlb ∧
      z.core.sys.TTBR0_EL1 = x.core.sys.TTBR0_EL1 ∧ z.core.sys.TCR_EL1 = x.core.sys.TCR_EL1 ∧
      z.core.sys.SCTLR_EL1 = x.core.sys.SCTLR_EL1 ∧
      Agree z.core.mem x.core.mem (fun v => frW k.frame.toNat v ∨ scW (C - 16) v) := by
  have hv := trapped_vec hu ht
  have hs := sync_save hu ht
  have ht2 : TailPre r W (sa40 (vs3 x k.frame) syncLo ptEl0SyncCode (x.core.rX 0) (x.core.rX 1)) :=
    ⟨saC40 hs, saP40 hs, hu.sync, ht.il, ht.el⟩
  have hl := sync_leave hu ht
  have e := veC_eq hu ht
  have hC : leC (st2 (sa40 (vs3 x k.frame) syncLo ptEl0SyncCode (x.core.rX 0) (x.core.rX 1))) = C := by
    show (BitVec.ofNat 64 (veC x - 16 + 0) + BitVec.ofNat 64 16).toNat = C
    rw [ofNat_add_ofNat, e, toNat_ofNat_lt (by have := hu.c_lt; omega)]
    have := hu.c_ge
    omega
  refine ⟨le15 (st2 (sa40 (vs3 x k.frame) syncLo ptEl0SyncCode (x.core.rX 0) (x.core.rX 1))) k,
    xrun_comp (xrun_comp (xrun_comp (vs_run hv) (sa_run hs)) (st_run ht2)) (le_run hl), ?_, rfl, rfl,
    (forall_rng_succ (n := 11) (forall_rng_succ (n := 10) (forall_rng_succ (n := 9) (forall_rng_succ (n := 8) (forall_rng_succ (n := 7) (forall_rng_succ (n := 6) (forall_rng_succ (n := 5) (forall_rng_succ (n := 4) (forall_rng_succ (n := 3) (forall_rng_succ (n := 2) (forall_rng_succ (n := 1) (forall_rng_succ (n := 0) forall_rng_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl),
    (forall_rng_succ (n := 7) (forall_rng_succ (n := 6) (forall_rng_succ (n := 5) (forall_rng_succ (n := 4) (forall_rng_succ (n := 3) (forall_rng_succ (n := 2) (forall_rng_succ (n := 1) (forall_rng_succ (n := 0) forall_rng_zero (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 8) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 9) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 10) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 11) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 12) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 13) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 14) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 15) (by decide))),
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact trapAt_congr (saF34 hs) (userFrame_saved x k.frame) (fun _ _ => rfl)
  · show (BitVec.ofNat 64 (veC x - 16 + 0) + BitVec.ofNat 64 16) + BitVec.ofNat 64 176 = _
    rw [ofNat_add_ofNat, ofNat_add_ofNat, e]
    have := hu.c_ge
    exact congrArg (BitVec.ofNat 64) (by omega)
  · have h1 := saA34 hs
    have h2 := vsA1 hv
    rw [e] at h2
    intro a ha
    exact (h1 a (fun hf => ha (Or.inl hf))).trans (h2 a (fun hs' => ha (Or.inr hs')))

end

/-! ## The IRQ path -/

section
variable {r : State} {W : Nat → Prop} {C : Nat} {k : Kctx} {x : XState}

theorem irq_save (hu : UserRun r W C k) (ht : Trapped r W x C k vecIrqIdx) :
    SavePre r W (vi3 x k.frame) irqLo ptEl0IrqCode (x.core.rX 0) (x.core.rX 1) :=
  vec_save hu ht (viC3 (trapped_vec hu ht)) (viP3 (trapped_vec hu ht)) hu.irq (by decide) save_words_same ht.il ht.el
    ht.spsel (vi_S hu ht k.frame) rfl rfl

/-- **IRQ entry from EL0 up to the Rust code** (vector entry 9 and
`__pt_el0_irq` up to the call of `irq_stack_top`: 47 steps). The trap frame
holds the user state at the interrupt, `x20` the frame, `x19` the `KCTX`
block (`SP`), `x0 = TPIDR_EL1` and the call goes to `irq_stack_top` with the
return address in `x30`; the `KCTX` block, `PSTATE` (interrupts masked),
the translation registers and the TLB are untouched, memory changed only
in the frame and the scratch slot. -/
theorem el0_irq_enter (hu : UserRun r W C k) (ht : Trapped r W x C k vecIrqIdx) :
    ∃ z, xrun 47 x = .normal z ∧ TrapAt z.core.mem k.frame.toNat (savedFrame x) ∧ KctxAt z.core.mem C k ∧
      z.core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 0) ∧ z.core.rX 30 = BitVec.ofNat 64 (irqLo + 4 * 44) ∧
      z.core.rX 20 = k.frame ∧ z.core.rX 19 = BitVec.ofNat 64 C ∧ z.core.rX 0 = x.core.sys.TPIDR_EL1 ∧
      z.core.SP_EL1 = BitVec.ofNat 64 C ∧ z.core.PSTATE = x.core.PSTATE ∧ z.core.tlb = x.core.tlb ∧
      z.core.sys.TTBR0_EL1 = x.core.sys.TTBR0_EL1 ∧ z.core.sys.TCR_EL1 = x.core.sys.TCR_EL1 ∧
      z.core.sys.SCTLR_EL1 = x.core.sys.SCTLR_EL1 ∧
      Agree z.core.mem x.core.mem (fun v => frW k.frame.toNat v ∨ scW (C - 16) v) := by
  have hv := trapped_vec hu ht
  have hs := irq_save hu ht
  have hi : ICallPre r W (sa40 (vi3 x k.frame) irqLo ptEl0IrqCode (x.core.rX 0) (x.core.rX 1)) :=
    ⟨saC40 hs, saP40 hs, hu.irq, ht.il, ht.el, ht.spsel⟩
  have e := veC_eq hu ht
  have hC : (sa40 (vi3 x k.frame) irqLo ptEl0IrqCode (x.core.rX 0) (x.core.rX 1)).core.SP_EL1 = BitVec.ofNat 64 C := by
    show BitVec.ofNat 64 (veC x - 16 + 0) + BitVec.ofNat 64 16 = _
    rw [ofNat_add_ofNat, e]
    have := hu.c_ge
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine ⟨ic4 (sa40 (vi3 x k.frame) irqLo ptEl0IrqCode (x.core.rX 0) (x.core.rX 1)),
    xrun_comp (xrun_comp (vi_run hv) (sa_run hs)) (ic_run hi), ?_, ?_, icP4 hi,
    pc_add4 _ irqLo 43 44 rfl (icP3 hi), rfl, hC, rfl, hC, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact trapAt_congr (saF34 hs) (userFrame_saved_irq x k.frame) (fun _ _ => rfl)
  · exact kctx_after hu ht (saA34 hs) (viA1 hv)
  · have h1 := saA34 hs
    have h2 := viA1 hv
    rw [e] at h2
    intro a ha
    exact (h1 a (fun hf => ha (Or.inl hf))).trans (h2 a (fun hs' => ha (Or.inr hs')))

end

section
variable {r : State} {W : Nat → Prop} {y : XState}

/-- The state after `el0_irq_leave` returned: the frame at `x20`. -/
structure ResumeArg (r : State) (W : Nat → Prop) (y : XState) (f : TrapFrame) : Prop where
  code : CodeOk r W eretLo ptEretToUserCode
  spsel : y.core.PSTATE.SPSel = true
  al : (y.core.rX 20).toNat % 16 = 0
  lt : (y.core.rX 20).toNat + 800 ≤ 2 ^ 64
  frame : TrapAt y.core.mem (y.core.rX 20).toNat f
  read_id : ∀ va : BitVec 64, frW (y.core.rX 20).toNat va.toNat → IdAt r W .READ va

/-- **Back to EL0 after an IRQ** (`el0_irq_leave` returned `false`:
`cbnz w0` not taken, `mov x0, x20`, `__pt_eret_to_user`: 43 steps): every
register from the frame at `x20`, `PC = frame.elr`, `PSTATE` from
`frame.spsr`; memory, `SP_EL1`, the translation registers and the TLB
untouched. -/
theorem el0_irq_resume {f : TrapFrame} (p : PState) (h : ResPre r W y) (ha : ResumeArg r W y f)
    (hz : (trunc false (y.core.rX 0)).toNat = 0) (hp : f.spsr = spsrOf (userPState p)) :
    ∃ z, xrun 43 y = .normal z ∧ Restored z f ∧ z.core.PSTATE = userPState p ∧ z.core.SP_EL1 = y.core.SP_EL1 ∧
      z.core.mem = y.core.mem ∧ z.core.tlb = y.core.tlb ∧ z.core.sys.TTBR0_EL1 = y.core.sys.TTBR0_EL1 ∧
      z.core.sys.TCR_EL1 = y.core.sys.TCR_EL1 ∧ z.core.sys.SCTLR_EL1 = y.core.sys.SCTLR_EL1 := by
  have e : reF (rz3 y) = (y.core.rX 20).toNat := rfl
  have hr : RestorePre r W (rz3 y) f := by
    refine ⟨rzC3 h, rzP3 h, ha.code, h.il, h.el, ha.spsel, ?_, ?_, ?_, ?_⟩
    · rw [e]
      exact ha.al
    · rw [e]
      exact ha.lt
    · rw [e]
      exact ha.frame
    · rw [e]
      exact ha.read_id
  obtain ⟨s1, s2, s3, s4, s5, s6, _⟩ := re_same hr
  exact ⟨re40 (rz3 y) f, xrun_comp (rz_run h hz) (re_run hr), re_restored hr, re_pstate hr p hp, s1, s2, s3, s4, s5,
    s6⟩

/-- The state after `el0_irq_leave` returned, with `SP` back at the `KCTX`
block. -/
structure LeaveArg (r : State) (W : Nat → Prop) (y : XState) (C : Nat) (k : Kctx) : Prop where
  code : CodeOk r W leaveLo ptLeaveUserCode
  spsel : y.core.PSTATE.SPSel = true
  sp : y.core.SP_EL1 = BitVec.ofNat 64 C
  c_al : C % 16 = 0
  c_lt : C + 176 ≤ 2 ^ 64
  kctx : KctxAt y.core.mem C k
  read_id : ∀ va : BitVec 64, kcW C va.toNat → IdAt r W .READ va

/-- **Out of `run_user` after an IRQ** (`el0_irq_leave` returned `true`:
`cbnz w0` taken, `mov x1, #1`, `__pt_leave_user`: 18 steps):
`__pt_run_user` returns to its caller with `x0 = LEAVE_IRQ = 1` and the
kernel context restored; memory, the translation registers and the TLB
untouched. -/
theorem el0_irq_leave {C : Nat} {k : Kctx} (h : ResPre r W y) (ha : LeaveArg r W y C k)
    (hz : (trunc false (y.core.rX 0)).toNat ≠ 0) :
    ∃ z, xrun 18 y = .normal z ∧ z.core.PC = k.x 30 ∧ z.core.rX 0 = 1 ∧
      (∀ i, 19 ≤ i → i < 19 + 12 → z.core.rX i = k.x i) ∧ (∀ i, 8 ≤ i → i < 8 + 8 → z.rD i = k.d i) ∧
      z.core.SP_EL1 = BitVec.ofNat 64 (C + 176) ∧ z.core.sys.FPCR = k.fpcr ∧ z.core.PSTATE = y.core.PSTATE ∧
      z.core.mem = y.core.mem ∧ z.core.tlb = y.core.tlb ∧ z.core.sys.TTBR0_EL1 = y.core.sys.TTBR0_EL1 ∧
      z.core.sys.TCR_EL1 = y.core.sys.TCR_EL1 ∧ z.core.sys.SCTLR_EL1 = y.core.sys.SCTLR_EL1 := by
  have hC : leC (rn3 y) = C := by
    show y.core.SP_EL1.toNat = C
    rw [ha.sp]
    exact toNat_ofNat_lt (by have := ha.c_lt; omega)
  have hl : LeavePre r W (rn3 y) k := by
    refine ⟨rnC3 h, rnP3 h, ha.code, h.il, h.el, ha.spsel, ?_, ?_, ?_, ?_⟩
    · rw [hC]
      exact ha.c_al
    · rw [hC]
      exact ha.c_lt
    · rw [hC]
      exact ha.kctx
    · rw [hC]
      exact ha.read_id
  refine ⟨le15 (rn3 y) k, xrun_comp (rn_run h hz) (le_run hl), rfl, rfl,
    (forall_rng_succ (n := 11) (forall_rng_succ (n := 10) (forall_rng_succ (n := 9) (forall_rng_succ (n := 8) (forall_rng_succ (n := 7) (forall_rng_succ (n := 6) (forall_rng_succ (n := 5) (forall_rng_succ (n := 4) (forall_rng_succ (n := 3) (forall_rng_succ (n := 2) (forall_rng_succ (n := 1) (forall_rng_succ (n := 0) forall_rng_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl),
    (forall_rng_succ (n := 7) (forall_rng_succ (n := 6) (forall_rng_succ (n := 5) (forall_rng_succ (n := 4) (forall_rng_succ (n := 3) (forall_rng_succ (n := 2) (forall_rng_succ (n := 1) (forall_rng_succ (n := 0) forall_rng_zero (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 8) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 9) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 10) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 11) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 12) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 13) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 14) (by decide))) (BitVec.setWidth_setWidth_of_le (v := 128) (k.d 15) (by decide))),
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show y.core.SP_EL1 + BitVec.ofNat 64 176 = _
  rw [ha.sp, ofNat_add_ofNat]

end

/-! ## A system call, there and back -/

/-- The trap frame after the system call handler: the saved one with the
result in `x0` (`syscall::dispatch` writes only `frame.x[0]`; the
`spsr &= 0xf000_0000` in `run_user` leaves an EL0t `SPSR` with `DAIF`
clear unchanged). -/
def syscallFrame (f : TrapFrame) (v : BitVec 64) : TrapFrame :=
  { f with x := fun i => if i = 0 then v else f.x i }

/-- **A system call round trip.** User code at EL0 (in an EL0t `PSTATE`
with `DAIF` clear, as `run_user` leaves it) executes `svc #imm` with
`VBAR_EL1` at `__pt_vectors` and `SP_EL1` at the `KCTX` block of its
thread. The vector code stores the user state in the trap frame and
returns from `__pt_run_user` with `LEAVE_SYNC` (`el0_sync_exit`, 60 steps
after the exception entry). When the kernel calls `__pt_run_user` again
with the frame holding the saved state with the result `v` in `x0`
(the assumption on the Rust code), the user code resumes at the
instruction after the `svc` (53 steps) with every general register, `SP`,
`PSTATE`, `FPCR`, `FPSR` and SIMD&FP register as it was, except `x0 = v`. -/
theorem syscall_round_trip {W W' : Nat → Prop} {r' : State} {C : Nat} {k : Kctx} (x x' y : XState)
    (imm : BitVec 16) (v : BitVec 64) (hel : x.core.PSTATE.EL = .EL0) (hp : x.core.PSTATE = userPState x.core.PSTATE)
    (hvbar : x.core.sys.VBAR_EL1 = ptVectorsAddr) (hx : xstep x = .exception (.SVC imm) x')
    (hu : UserRun x'.core W C k) (hsp : x.core.SP_EL1 = BitVec.ofNat 64 C) (hk : KctxAt x.core.mem C k)
    (hy : PushPre r' W' y) (ha : RunArg r' W' y (syscallFrame (savedFrame x') v)) :
    (∃ z, xrun 60 x' = .normal z ∧ TrapAt z.core.mem k.frame.toNat (savedFrame x') ∧ z.core.PC = k.x 30 ∧
      z.core.rX 0 = 0) ∧
    ∃ z, xrun 53 y = .normal z ∧ (∀ i, 1 ≤ i → i < 31 → z.core.rX i = x.core.rX i) ∧ z.core.rX 0 = v ∧
      z.core.PC = x.core.PC + 4 ∧ z.core.PSTATE = x.core.PSTATE ∧ z.core.SP_EL0 = x.core.SP_EL0 ∧
      (∀ i, i < 32 → z.rQ i = x.rQ i) ∧ z.core.sys.FPCR = x.core.sys.FPCR ∧ z.core.sys.FPSR = x.core.sys.FPSR := by
  obtain ⟨e1, e2, e3, e4, _, e6, e7, e8, e9, e10, _, e12, e13, _⟩ := el0_exception_entry x x' (.SVC imm) hel hvbar hx
  have ht : Trapped x'.core W x' C k vecSyncIdx := by
    refine ⟨ctx_refl _ _, e1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e2]
    · rw [e2]
    · rw [e2]
    · rw [e8]
      exact hsp
    · rw [e10]
      exact hk
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hf, hpc, h0, _⟩ := el0_sync_exit hu ht
    exact ⟨z, hz, hf, hpc, h0⟩
  · have hsp' : (syscallFrame (savedFrame x') v).spsr = spsrOf (userPState x.core.PSTATE) :=
      e4.trans (congrArg spsrOf hp)
    obtain ⟨z, hz, hR, hps, _⟩ := run_user_enter x.core.PSTATE hy ha hsp'
    have hrx : ∀ i, x'.core.rX i = x.core.rX i := fun i => by
      unfold State.rX
      rw [e6]
    have hrq : ∀ i, x'.rQ i = x.rQ i := fun i => by
      unfold XState.rQ
      rw [e9]
    refine ⟨z, hz, ?_, ?_, ?_, hps.trans hp.symm, ?_, ?_, ?_, ?_⟩
    · intro i h1 h2
      rw [hR.x i h2]
      show (if i = 0 then v else x'.core.rX i) = _
      rw [if_neg (by omega)]
      exact hrx i
    · rw [hR.x 0 (by decide)]
      rfl
    · rw [hR.pc]
      exact e3
    · rw [hR.spEl0]
      exact e7
    · intro i hi
      rw [hR.q i hi]
      exact hrq i
    · rw [hR.fpcr]
      exact e12
    · rw [hR.fpsr]
      exact e13

/-! ## The paths preserve `Good` -/

/-- A run that leaves the translation registers and the TLB alone and
writes only bytes outside the table frames is a `KStep`. -/
theorem trap_path_kstep {σ : Sys} {s s' : State} {W : Nat → Prop} (hW : ∀ v, W v → ¬Protected σ (v / 4096))
    (hag : Agree s'.mem s.mem W) (h1 : s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1) (h2 : s'.sys.TCR_EL1 = s.sys.TCR_EL1)
    (h3 : s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1) (h4 : s'.tlb = s.tlb) : KStep σ s σ s' :=
  KStep.other h1 h2 h3 h4 (fun a hp => hag a (fun hw => hW _ hw hp))

theorem agree_self (m : BitVec 64 → BitVec 8) : Agree m m (fun _ => False) := agree_refl m _

/-- **`Good` is preserved** by each EL0 path, when the trap frame, the
scratch slot and the `KCTX` block are not table frames (they live on the
thread's kernel stack). -/
theorem el0_paths_good {σ : Sys} {r : State} {W : Nat → Prop} {C : Nat} {k : Kctx} {x : XState}
    (hu : UserRun r W C k) (hW : ∀ v, (frW k.frame.toNat v ∨ scW (C - 16) v) → ¬Protected σ (v / 4096))
    (hg : Good σ x.core) :
    (Trapped r W x C k vecSyncIdx → ∃ z, xrun 60 x = .normal z ∧ Good σ z.core) ∧
    (Trapped r W x C k vecIrqIdx → ∃ z, xrun 47 x = .normal z ∧ Good σ z.core) := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨z, hz, _, _, _, _, _, _, _, _, _, _, h4, h1, h2, h3, hag⟩ := el0_sync_exit hu ht
    exact ⟨z, hz, kstep_good hg (trap_path_kstep hW hag h1 h2 h3 h4)⟩
  · obtain ⟨z, hz, _, _, _, _, _, _, _, _, _, h4, h1, h2, h3, hag⟩ := el0_irq_enter hu ht
    exact ⟨z, hz, kstep_good hg (trap_path_kstep hW hag h1 h2 h3 h4)⟩

theorem run_user_good {σ : Sys} {r : State} {W : Nat → Prop} {y : XState} {f : TrapFrame} (p : PState)
    (h : PushPre r W y) (ha : RunArg r W y f) (hp : f.spsr = spsrOf (userPState p))
    (hW : ∀ v, kcW (puK y) v → ¬Protected σ (v / 4096)) (hg : Good σ y.core) :
    ∃ z, xrun 53 y = .normal z ∧ Restored z f ∧ z.core.PSTATE = userPState p ∧ Good σ z.core := by
  obtain ⟨z, hz, hR, hps, _, _, _, hag, h4, h1, h2, h3, _⟩ := run_user_enter p h ha hp
  exact ⟨z, hz, hR, hps, kstep_good hg (trap_path_kstep hW hag h1 h2 h3 h4)⟩

theorem irq_resume_good {σ : Sys} {r : State} {W : Nat → Prop} {y : XState} {f : TrapFrame} (p : PState)
    (h : ResPre r W y) (ha : ResumeArg r W y f) (hz : (trunc false (y.core.rX 0)).toNat = 0)
    (hp : f.spsr = spsrOf (userPState p)) (hg : Good σ y.core) :
    ∃ z, xrun 43 y = .normal z ∧ Restored z f ∧ Good σ z.core := by
  obtain ⟨z, hz', hR, _, _, hm, h4, h1, h2, h3⟩ := el0_irq_resume p h ha hz hp
  have hag : Agree z.core.mem y.core.mem (fun _ => False) := by
    rw [hm]
    exact agree_self _
  exact ⟨z, hz', hR, kstep_good hg (trap_path_kstep (fun _ hv => False.elim hv) hag h1 h2 h3 h4)⟩

theorem irq_leave_good {σ : Sys} {r : State} {W : Nat → Prop} {y : XState} {C : Nat} {k : Kctx}
    (h : ResPre r W y) (ha : LeaveArg r W y C k) (hz : (trunc false (y.core.rX 0)).toNat ≠ 0) (hg : Good σ y.core) :
    ∃ z, xrun 18 y = .normal z ∧ Good σ z.core := by
  obtain ⟨z, hz', _, _, _, _, _, _, _, hm, h4, h1, h2, h3⟩ := el0_irq_leave h ha hz
  have hag : Agree z.core.mem y.core.mem (fun _ => False) := by
    rw [hm]
    exact agree_self _
  exact ⟨z, hz', kstep_good hg (trap_path_kstep (fun _ hv => False.elim hv) hag h1 h2 h3 h4)⟩

/-! ## The vector table -/

/-- `__pt_vectors` is 2 KiB aligned (what `VBAR_EL1` requires) and only its
entries 8 and 9 (lower EL, AArch64, synchronous and IRQ) take the user
path: every other entry starts with `PT_ENTRY`'s `sub sp, sp, #0x320;
stp x0, x1, [sp]` into a kernel handler (`__pt_fatal_*`, or the EL1
handlers for entries 4 and 5). -/
theorem vectors_layout :
    ptVectorsAddr.toNat % 2048 = 0 ∧
    (∀ e, e < 16 → e ≠ 8 → e ≠ 9 →
      wordAt ptVectorsCode (32 * e) = 0xd10c83ff ∧ wordAt ptVectorsCode (32 * e + 1) = 0xa90007e0) := by
  refine ⟨by decide, fun e he h8 h9 => ?_⟩
  have h : (e == 8 || e == 9 ||
      ((wordAt ptVectorsCode (32 * e)).toNat == 0xd10c83ff && (wordAt ptVectorsCode (32 * e + 1)).toNat == 0xa90007e0)) =
      true := forallBelow_spec (fun e => e == 8 || e == 9 ||
    ((wordAt ptVectorsCode (32 * e)).toNat == 0xd10c83ff && (wordAt ptVectorsCode (32 * e + 1)).toNat == 0xa90007e0))
    16 (by decide) e he
  have h8' : (e == 8) = false := by
    cases hb : (e == 8)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ hb) h8
  have h9' : (e == 9) = false := by
    cases hb : (e == 9)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ hb) h9
  rw [h8', h9'] at h
  cases ha : ((wordAt ptVectorsCode (32 * e)).toNat == 0xd10c83ff)
  · rw [ha] at h
    cases h
  · cases hb : ((wordAt ptVectorsCode (32 * e + 1)).toNat == 0xa90007e0)
    · rw [ha, hb] at h
      cases h
    · exact ⟨BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true _ _ ha), BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true _ _ hb)⟩

end PtOs
