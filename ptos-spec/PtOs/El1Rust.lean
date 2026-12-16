/-!
# The Rust functions of pt-os's exception paths, as `KStep`s

`ASSUMPTIONS.md` item 11 abstracts the EL1 Rust code by steps of the
model (`KStep`). This file proves it for the functions the exception
vectors call, as `basalt-rust` translates them
(`PtOs.Generated.{Arch,Percpu,Sched,User,Kernel}`):

* `InsOk σ i`: an instruction translated code may execute without leaving
  the steps: a barrier, a TLBI, a `DAIF` write, a cache maintenance
  instruction, or `msr ttbr0_el1` of the kernel's TTBR0 or of a live
  address space's (`TtbrOk`). `run_steps`: a list of them, run on any
  state, is a run of `Steps` with the same abstract state.
* `Accepted σ ins m m'`: a call that executed the instructions `ins`, all
  `InsOk`, and changed the Rust memory from `m` to `m'` only outside the
  protected frames (page tables, the kernel's tables).
  `accepted_steps`: from a machine state whose memory is `m`, the machine
  state after the call (`land ins s m'`: the instructions run, the memory
  `m'`) is reached by `Steps` with the same abstract state. What the call
  changes besides (its registers and stack, the fields of objects:
  `rust/README.md`) is outside the protected frames: that is the
  assumption `ASSUMPTIONS.md` item 11 keeps.

The functions:

* `irq_stack_top`: no effect; the top of the IRQ stack of the core whose
  `PerCpu` it is given, `IRQ_STACKS + 16 KiB * (id + 1)`, and a panic if
  `id ≥ MAX_CPUS` (`irq_stack_top_ok`, `irq_stack_top_panic`).
* `el0_irq_leave` (`take_user_interrupt`): the instructions
  `msr daifset, #2` and `msr daif, x` and the current thread's
  `user_interrupt` flag cleared; its old value returned
  (`take_user_interrupt_ok`, `el0_irq_leave_ok`).
* `load_ttbr0` and `set_address_space`: the only TTBR0 writes are of
  `kernel_ttbr0()` (`BOOT_L1`, the kernel's) or of the value given, so if
  the value is 0 or a live address space's TTBR0, the call is `Accepted`
  (`load_ttbr0_accepted`, `set_address_space_accepted`); and every
  thread's saved TTBR0 stays such a value (`set_address_space_tcb`), so
  the `load_ttbr0` of a switch is accepted too. `AddressSpace::ttbr0` of a
  live handle is such a value (`ttbr0_ok`).
* `irq_exit` (both): nothing, or one call of `schedule_impl`
  (`irq_exit_cases`), which is not translated.
-/

import PtOs.Generated.Kernel
import PtOs.Generated.User
import PtOs.MmuRefine

namespace PtOs.El1Rust

open Arm64
open PtOs.MmuBits

/-! ## Instructions -/

/-- An instruction the isolation theorem's steps accept. -/
def InsOk (σ : Sys) : Rust.Arm.Insn → Prop
  | .msrTtbr0 x => TtbrOk σ (Rust.Arm.bv x)
  | _ => True

/-- Every instruction of the list is `InsOk`. -/
def AllOk (σ : Sys) : List Rust.Arm.Insn → Prop
  | [] => True
  | i :: is => InsOk σ i ∧ AllOk σ is

theorem allOk_append (σ : Sys) : ∀ (a b : List Rust.Arm.Insn), AllOk σ a → AllOk σ b → AllOk σ (a ++ b)
  | [], _, _, hb => hb
  | _ :: is, b, ha, hb => ⟨ha.1, allOk_append σ is b ha.2 hb⟩

theorem steps_one {σ σ' : Sys} {s s' : State} (h : KStep σ s σ' s') : Steps σ s σ' s' :=
  Steps.step h (Steps.refl σ' s')

/-- A step that changes no translation register, TLB entry or memory. -/
theorem steps_other {σ : Sys} {s s' : State} (h1 : s'.sys = s.sys) (h2 : s'.tlb = s.tlb) (h3 : s'.mem = s.mem) :
    Steps σ s σ s' :=
  steps_one (KStep.other (congrArg SysRegs.TTBR0_EL1 h1) (congrArg SysRegs.TCR_EL1 h1) (congrArg SysRegs.SCTLR_EL1 h1) h2
    (fun x _ => congrFun h3 x))

theorem insn_steps {σ : Sys} (s : State) (i : Rust.Arm.Insn) (h : InsOk σ i) : Steps σ s σ (i.exec s) := by
  cases i with
  | dsbIshst => exact Steps.refl σ s
  | dsbIsh => exact Steps.refl σ s
  | isb => exact Steps.refl σ s
  | tlbiVae1is x => exact steps_one (KStep.tlbiAny .VAE1 (Rust.Arm.bv x))
  | tlbiAside1is x => exact steps_one (KStep.tlbiAny .ASIDE1 (Rust.Arm.bv x))
  | tlbiVmalle1is => exact steps_one (KStep.tlbiAny .VMALLE1 0)
  | msrTtbr0 x =>
    have h' : TtbrOk σ (Rust.Arm.bv x) := h
    show Steps σ s σ { s with sys := { s.sys with TTBR0_EL1 := Rust.Arm.bv x } }
    cases h' with
    | inl hk =>
      rw [hk]
      exact steps_one KStep.switchKernel
    | inr hp =>
      obtain ⟨p, P, hp, hv⟩ := hp
      rw [hv]
      exact steps_one (KStep.switchUser hp)
  | dcCvau x => exact Steps.refl σ s
  | icIalluis => exact Steps.refl σ s
  | daifSet imm => exact steps_other rfl rfl rfl
  | daifClr imm => exact steps_other rfl rfl rfl
  | msrDaif x => exact steps_other rfl rfl rfl
  | msrCntpCval x => exact steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))
  | msrCntpCtl x => exact steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))
  | msrTpidr x => exact steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))

/-- A list of accepted instructions is a run of `Steps`. -/
theorem run_steps {σ : Sys} : ∀ (ins : List Rust.Arm.Insn) (s : State), AllOk σ ins → Steps σ s σ (Rust.Arm.run ins s)
  | [], s, _ => Steps.refl σ s
  | i :: is, s, h => Mmu.steps_trans (insn_steps s i h.1) (run_steps is (i.exec s) h.2)

/-- The instructions leave memory alone. -/
theorem insn_mem (s : State) (i : Rust.Arm.Insn) : (i.exec s).mem = s.mem := by
  cases i <;> rfl

theorem run_mem : ∀ (ins : List Rust.Arm.Insn) (s : State), (Rust.Arm.run ins s).mem = s.mem
  | [], _ => rfl
  | i :: is, s => (run_mem is (i.exec s)).trans (insn_mem s i)

/-! ## Calls -/

/-- The machine state after a call that executed `ins` from `s`, with the
Rust memory `m`. -/
def land (ins : List Rust.Arm.Insn) (s : State) (m : Rust.Mem) : State :=
  { Rust.Arm.run ins s with mem := armMem m }

/-- A call that executed the instructions `ins` and changed the Rust
memory from `m` to `m'`, accepted by the isolation theorem's steps. -/
structure Accepted (σ : Sys) (ins : List Rust.Arm.Insn) (m m' : Rust.Mem) : Prop where
  ins : AllOk σ ins
  mem : ∀ x : Nat, Protected σ (x / 4096) → m' x = m x

theorem accepted_steps {σ : Sys} {ins : List Rust.Arm.Insn} {m m' : Rust.Mem} {s : State} (h : Accepted σ ins m m')
    (hm : s.mem = armMem m) : Steps σ s σ (land ins s m') := by
  refine Mmu.steps_trans (run_steps ins s h.ins) (steps_one (KStep.other rfl rfl rfl rfl ?_))
  intro x hx
  show armMem m' x = (Rust.Arm.run ins s).mem x
  rw [run_mem ins s, hm]
  show BitVec.ofNat 8 (m' x.toNat).toNat = BitVec.ofNat 8 (m x.toNat).toNat
  rw [h.mem x.toNat hx]

/-- Two accepted calls in a row. -/
theorem accepted_trans {σ : Sys} {a b : List Rust.Arm.Insn} {m1 m2 m3 : Rust.Mem} (h1 : Accepted σ a m1 m2)
    (h2 : Accepted σ b m2 m3) : Accepted σ (a ++ b) m1 m3 :=
  ⟨allOk_append σ a b h1.ins h2.ins, fun x hx => (h2.mem x hx).trans (h1.mem x hx)⟩

theorem accepted_nil (σ : Sys) (m : Rust.Mem) : Accepted σ [] m m := ⟨True.intro, fun _ _ => rfl⟩

/-! ## The core's `PerCpu` -/

theorem objRef_ok {p : UInt64} (h0 : p.toNat ≠ 0) (h8 : p.toNat % 8 = 0) : Rust.objRef p = .ok p := by
  unfold Rust.objRef
  rw [if_neg h0, if_pos h8]

theorem objRef_val {p q : UInt64} (h : Rust.objRef p = .ok q) : q = p := by
  unfold Rust.objRef at h
  by_cases h0 : p.toNat = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    by_cases h8 : p.toNat % 8 = 0
    · rw [if_pos h8] at h
      exact (Rust.ok_inj h).symm
    · rw [if_neg h8] at h
      cases h

theorem expect_val {α : Type} {o : Option α} {a : α} (h : Rust.expect o = .ok a) : o = .some a := by
  cases o with
  | none => cases h
  | some b => exact congrArg Option.some (Rust.ok_inj h)

/-- `this_cpu()` is the `PerCpu` at `TPIDR_EL1` (undefined if it is null or
misaligned). -/
theorem this_cpu_val {c : Percpu.Ctx} {p : UInt64} (h : Percpu.this_cpu c = .ok p) : p = c.TPIDR_EL1 := by
  unfold Percpu.this_cpu at h
  obtain ⟨q, hq, h1⟩ := Rust.bind_eq_ok h
  exact (Rust.ok_inj h1).symm.trans (objRef_val hq)

theorem this_cpu_ok {c : Percpu.Ctx} (h0 : c.TPIDR_EL1.toNat ≠ 0) (h8 : c.TPIDR_EL1.toNat % 8 = 0) :
    Percpu.this_cpu c = .ok c.TPIDR_EL1 := by
  unfold Percpu.this_cpu
  rw [objRef_ok h0 h8]
  rfl

/-- `irq_stack_top(pcpu)` (`percpu.rs:106-109`), when `pcpu.id < MAX_CPUS`:
the end of the `id`-th 16 KiB stack of `IRQ_STACKS`, and no change. -/
theorem irq_stack_top_ok (c : Percpu.Ctx) (st : Percpu.St) (pcpu : UInt64)
    (hid : (st.PerCpu_id pcpu).toNat < c.MAX_CPUS.toNat)
    (hfit : c.IRQ_STACKS.toNat + 16384 * ((st.PerCpu_id pcpu).toNat + 1) < 2 ^ 64) :
    ∃ r, Percpu.irq_stack_top c pcpu st = .ok (r, st) ∧
      r.toNat = c.IRQ_STACKS.toNat + 16384 * ((st.PerCpu_id pcpu).toNat + 1) := by
  have hsz : (Percpu.IRQ_STACK_SIZE c).toNat = 16384 := rfl
  have h1 : c.IRQ_STACKS.toNat + 16384 * (st.PerCpu_id pcpu).toNat < UInt64.size := by
    show _ < 2 ^ 64
    omega
  have he : Rust.elemAddr c.MAX_CPUS.toNat (Percpu.IRQ_STACK_SIZE c).toNat c.IRQ_STACKS (st.PerCpu_id pcpu) =
      .ok (UInt64.ofNat (c.IRQ_STACKS.toNat + 16384 * (st.PerCpu_id pcpu).toNat)) := by
    unfold Rust.elemAddr
    rw [hsz, if_pos hid, if_pos h1]
  have hx : (UInt64.ofNat (c.IRQ_STACKS.toNat + 16384 * (st.PerCpu_id pcpu).toNat)).toNat =
      c.IRQ_STACKS.toNat + 16384 * (st.PerCpu_id pcpu).toNat :=
    (UInt64.toNat_ofNat _).trans (Nat.mod_eq_of_lt h1)
  have h2 : (UInt64.ofNat (c.IRQ_STACKS.toNat + 16384 * (st.PerCpu_id pcpu).toNat)).toNat + (Percpu.IRQ_STACK_SIZE c).toNat
      < UInt64.size := by
    rw [hx, hsz]
    show _ < 2 ^ 64
    omega
  refine ⟨UInt64.ofNat (c.IRQ_STACKS.toNat + 16384 * (st.PerCpu_id pcpu).toNat) + Percpu.IRQ_STACK_SIZE c, ?_, ?_⟩
  · unfold Percpu.irq_stack_top
    rw [he, Rust.bind_ok, Rust.add_ok c.ov h2, Rust.bind_ok]
  · rw [UInt64.toNat_add, hx, hsz]
    have h3 : c.IRQ_STACKS.toNat + 16384 * (st.PerCpu_id pcpu).toNat + 16384 < UInt64.size := by
      show _ < 2 ^ 64
      omega
    rw [Nat.mod_eq_of_lt h3]
    omega

/-- `irq_stack_top(pcpu)` panics if `pcpu.id ≥ MAX_CPUS` (the bounds check
of `IRQ_STACKS.0[pcpu.id]`). -/
theorem irq_stack_top_panic (c : Percpu.Ctx) (st : Percpu.St) (pcpu : UInt64)
    (hid : c.MAX_CPUS.toNat ≤ (st.PerCpu_id pcpu).toNat) : Percpu.irq_stack_top c pcpu st = .panic := by
  have he : Rust.elemAddr c.MAX_CPUS.toNat (Percpu.IRQ_STACK_SIZE c).toNat c.IRQ_STACKS (st.PerCpu_id pcpu) = .panic := by
    unfold Rust.elemAddr
    rw [if_neg (by omega)]
  unfold Percpu.irq_stack_top
  rw [he, Rust.bind_panic]

/-! ## Taking the user-interrupt request: `el0_irq_leave` -/

/-- `take_user_interrupt()` (`sched/mod.rs:793-795`, through
`with_current`): IRQs masked (`msr daifset, #2`), the current thread's
`user_interrupt` read and cleared, `DAIF` restored (`msr daif`); nothing
else changes. -/
theorem take_user_interrupt_ok {c : Sched.Ctx} {st st' : Sched.St} {b : Bool}
    (h : Sched.take_user_interrupt c st = .ok (b, st')) :
    ∃ t, st.PerCpu_current c.percpu.TPIDR_EL1 = .some t ∧ b = st.Tcb_user_interrupt t ∧
      st' = { st with Tcb_user_interrupt := Rust.Field.set st.Tcb_user_interrupt t false,
                      asm := st.asm ++ [.daifSet 2] ++ [.msrDaif st.daif], daif := Rust.Arm.msrDaifVal st.daif } := by
  unfold Sched.take_user_interrupt Sched.with_current at h
  obtain ⟨x, hx, h1⟩ := Rust.bind_eq_ok h
  obtain ⟨y, hy, h2⟩ := Rust.bind_eq_ok hx
  cases hy
  obtain ⟨cpu, hcpu, h3⟩ := Rust.bind_eq_ok h2
  have hc := this_cpu_val hcpu
  subst hc
  obtain ⟨t, ht, h4⟩ := Rust.bind_eq_ok h3
  have ht' := expect_val ht
  obtain ⟨z, hz, h5⟩ := Rust.bind_eq_ok h4
  cases hz
  obtain ⟨w, hw, h6⟩ := Rust.bind_eq_ok h5
  cases hw
  cases h6
  cases h1
  exact ⟨t, ht', rfl, rfl⟩

/-- `el0_irq_leave()` (`user.rs:73-75`): `take_user_interrupt()`. -/
theorem el0_irq_leave_ok {c : User.Ctx} {st st' : User.St} {b : Bool} (h : User.el0_irq_leave c st = .ok (b, st')) :
    ∃ t, st.PerCpu_current c.sched.percpu.TPIDR_EL1 = .some t ∧ b = st.Tcb_user_interrupt t ∧
      st' = { st with Tcb_user_interrupt := Rust.Field.set st.Tcb_user_interrupt t false,
                      asm := st.asm ++ [.daifSet 2] ++ [.msrDaif st.daif], daif := Rust.Arm.msrDaifVal st.daif } := by
  unfold User.el0_irq_leave at h
  obtain ⟨x, hx, h1⟩ := Rust.bind_eq_ok h
  obtain ⟨b0, s0⟩ := x
  obtain ⟨t, ht, hb, hs⟩ := take_user_interrupt_ok hx
  subst hs
  cases h1
  exact ⟨t, ht, hb, rfl⟩

/-- So `el0_irq_leave` is accepted, and changes no memory. -/
theorem el0_irq_leave_accepted (σ : Sys) {c : User.Ctx} {st st' : User.St} {b : Bool}
    (h : User.el0_irq_leave c st = .ok (b, st')) :
    ∃ ins, st'.asm = st.asm ++ ins ∧ Accepted σ ins st.mem st'.mem ∧ st'.mem = st.mem := by
  obtain ⟨t, _, _, hs⟩ := el0_irq_leave_ok h
  subst hs
  exact ⟨[.daifSet 2, .msrDaif st.daif], List.append_assoc _ _ _,
    ⟨⟨True.intro, True.intro, True.intro⟩, fun _ _ => rfl⟩, rfl⟩

/-- The same at the level of the machine: from a state whose memory is
the Rust memory, the state after `el0_irq_leave` is reached by `Steps`
that keep the abstract state. -/
theorem el0_irq_leave_steps {σ : Sys} {c : User.Ctx} {st st' : User.St} {b : Bool} {s : State}
    (hm : s.mem = armMem st.mem) (h : User.el0_irq_leave c st = .ok (b, st')) :
    ∃ ins, st'.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s st'.mem) := by
  obtain ⟨ins, hi, ha, _⟩ := el0_irq_leave_accepted σ h
  exact ⟨ins, hi, accepted_steps ha hm⟩

/-! ## TTBR0: `load_ttbr0`, `set_address_space` -/

/-- A value `load_ttbr0` may be given: 0 (the kernel's tables) or a TTBR0
the isolation theorem accepts (a live address space's). -/
def TtbrArg (σ : Sys) (v : UInt64) : Prop := v = 0 ∨ TtbrOk σ (Rust.Arm.bv v)

/-- `kernel_ttbr0()` is the kernel's TTBR0 when `BOOT_L1` is the kernel's
L1 frame (`Mmu.Rel.boot`). -/
theorem kernel_ttbr0_ok {σ : Sys} {c : Mmu.Ctx} (hb : c.BOOT_L1.toNat = σ.K.l1f * 4096) :
    TtbrOk σ (Rust.Arm.bv c.BOOT_L1) := by
  left
  show BitVec.ofNat 64 c.BOOT_L1.toNat = BitVec.ofNat 64 (σ.K.l1f * 4096 + 2 ^ 48 * 0)
  rw [hb, Nat.mul_zero, Nat.add_zero]

/-- `load_ttbr0(cpu, v)` (`sched/mod.rs:695-705`): nothing if `cpu.ttbr0`
is already `v`; otherwise `set_ttbr0` of `kernel_ttbr0()` if `v = 0`, of
`v` if not, and `cpu.ttbr0 = v`. -/
theorem load_ttbr0_cases {c : Sched.Ctx} {cpu v : UInt64} {st st' : Sched.St} {u : Unit}
    (h : Sched.load_ttbr0 c cpu v st = .ok (u, st')) :
    (st.PerCpu_ttbr0 cpu = v ∧ st' = st) ∨
    (st.PerCpu_ttbr0 cpu ≠ v ∧ v = 0 ∧ st' = { st with asm := st.asm ++ [.dsbIshst, .msrTtbr0 c.mmu.BOOT_L1, .isb],
        PerCpu_ttbr0 := Rust.Field.set st.PerCpu_ttbr0 cpu v }) ∨
    (st.PerCpu_ttbr0 cpu ≠ v ∧ v ≠ 0 ∧ st' = { st with asm := st.asm ++ [.dsbIshst, .msrTtbr0 v, .isb],
        PerCpu_ttbr0 := Rust.Field.set st.PerCpu_ttbr0 cpu v }) := by
  unfold Sched.load_ttbr0 at h
  by_cases h1 : st.PerCpu_ttbr0 cpu ≠ v
  · rw [if_pos (decide_eq_true h1)] at h
    by_cases h2 : v = 0
    · rw [if_pos (decide_eq_true h2)] at h
      obtain ⟨k, hk, h3⟩ := Rust.bind_eq_ok h
      cases hk
      obtain ⟨x, hx, h4⟩ := Rust.bind_eq_ok h3
      cases hx
      cases h4
      exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
    · rw [if_neg (fun e => h2 (of_decide_eq_true e))] at h
      obtain ⟨x, hx, h4⟩ := Rust.bind_eq_ok h
      cases hx
      cases h4
      exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)
  · rw [if_neg (fun e => h1 (of_decide_eq_true e))] at h
    cases h
    exact Or.inl ⟨Decidable.by_contra h1, rfl⟩

/-- A call of translated scheduler code from `st` to `st'` that the
isolation theorem accepts: the instructions it executed, accepted, and the
Rust memory changed only outside the protected frames; the frame
allocator and the ASID allocator untouched. -/
structure SchedOk (σ : Sys) (st st' : Sched.St) : Prop where
  run : ∃ ins, st'.asm = st.asm ++ ins ∧ Accepted σ ins st.mem st'.mem
  pool : st'.POOL = st.POOL
  asids : st'.ASIDS = st.ASIDS

theorem schedOk_refl (σ : Sys) (st : Sched.St) : SchedOk σ st st :=
  ⟨⟨[], (List.append_nil _).symm, accepted_nil σ st.mem⟩, rfl, rfl⟩

theorem schedOk_trans {σ : Sys} {st1 st2 st3 : Sched.St} (h1 : SchedOk σ st1 st2) (h2 : SchedOk σ st2 st3) :
    SchedOk σ st1 st3 := by
  obtain ⟨a, ha, aa⟩ := h1.run
  obtain ⟨b, hb, ab⟩ := h2.run
  refine ⟨⟨a ++ b, ?_, accepted_trans aa ab⟩, h2.pool.trans h1.pool, h2.asids.trans h1.asids⟩
  rw [hb, ha, List.append_assoc]

/-- `load_ttbr0(cpu, v)` with `v` 0 or a live address space's TTBR0 is
accepted. -/
theorem load_ttbr0_ok {σ : Sys} {c : Sched.Ctx} {cpu v : UInt64} {st st' : Sched.St} {u : Unit}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hv : TtbrArg σ v) (h : Sched.load_ttbr0 c cpu v st = .ok (u, st')) :
    SchedOk σ st st' := by
  rcases load_ttbr0_cases h with ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, hv0, hs⟩
  · rw [hs]
    exact schedOk_refl σ st
  · subst hs
    exact ⟨⟨_, rfl, ⟨⟨True.intro, kernel_ttbr0_ok hb, True.intro, True.intro⟩, fun _ _ => rfl⟩⟩, rfl, rfl⟩
  · subst hs
    have hk : TtbrOk σ (Rust.Arm.bv v) := by
      cases hv with
      | inl h0 => exact absurd h0 hv0
      | inr h1 => exact h1
    exact ⟨⟨_, rfl, ⟨⟨True.intro, hk, True.intro, True.intro⟩, fun _ _ => rfl⟩⟩, rfl, rfl⟩

/-- `set_address_space(v)` (`sched/mod.rs:717-725`): IRQs masked, the
current thread's `ttbr0` set to `v`, `load_ttbr0(this_cpu(), v)`, `DAIF`
restored; nothing else. -/
theorem set_address_space_cases {c : Sched.Ctx} {v : UInt64} {st st' : Sched.St} {u : Unit}
    (h : Sched.set_address_space c v st = .ok (u, st')) :
    ∃ t st1 st2, st.PerCpu_current c.percpu.TPIDR_EL1 = .some t ∧
      st1 = { st with Tcb_ttbr0 := Rust.Field.set st.Tcb_ttbr0 t v, asm := st.asm ++ [.daifSet 2],
                      daif := Rust.Arm.daifSetVal st.daif 2 } ∧
      Sched.load_ttbr0 c c.percpu.TPIDR_EL1 v st1 = .ok ((), st2) ∧
      st' = { st2 with asm := st2.asm ++ [.msrDaif st.daif], daif := Rust.Arm.msrDaifVal st.daif } := by
  unfold Sched.set_address_space at h
  obtain ⟨y, hy, h2⟩ := Rust.bind_eq_ok h
  cases hy
  obtain ⟨cpu, hcpu, h3⟩ := Rust.bind_eq_ok h2
  have hc := this_cpu_val hcpu
  subst hc
  obtain ⟨t, ht, h4⟩ := Rust.bind_eq_ok h3
  have ht' := expect_val ht
  obtain ⟨z, hz, h5⟩ := Rust.bind_eq_ok h4
  obtain ⟨zu, z2⟩ := z
  obtain ⟨w, hw, h6⟩ := Rust.bind_eq_ok h5
  cases hw
  cases h6
  cases zu
  exact ⟨t, _, z2, ht', rfl, hz, rfl⟩

/-- `set_address_space(v)` with `v` 0 or a live address space's TTBR0 is
accepted. -/
theorem set_address_space_ok {σ : Sys} {c : Sched.Ctx} {v : UInt64} {st st' : Sched.St} {u : Unit}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hv : TtbrArg σ v) (h : Sched.set_address_space c v st = .ok (u, st')) :
    SchedOk σ st st' := by
  obtain ⟨t, st1, st2, _, h1, hl, hs⟩ := set_address_space_cases h
  have a : SchedOk σ st st1 := by
    subst h1
    exact ⟨⟨[.daifSet 2], rfl, ⟨⟨True.intro, True.intro⟩, fun _ _ => rfl⟩⟩, rfl, rfl⟩
  have b := load_ttbr0_ok hb hv hl
  have d : SchedOk σ st2 st' := by
    subst hs
    exact ⟨⟨[.msrDaif st.daif], rfl, ⟨⟨True.intro, True.intro⟩, fun _ _ => rfl⟩⟩, rfl, rfl⟩
  exact schedOk_trans (schedOk_trans a b) d

/-- Every thread's saved TTBR0 is 0 or a live address space's: what the
`load_ttbr0(cpu, next.ttbr0)` of a switch needs to be accepted. -/
def TcbTtbrOk (σ : Sys) (st : Sched.St) : Prop := ∀ t, TtbrArg σ (st.Tcb_ttbr0 t)

/-- `set_address_space(v)` keeps `TcbTtbrOk` when `v` is 0 or a live
address space's TTBR0 (it sets the current thread's to `v`, no other). -/
theorem set_address_space_tcb {σ : Sys} {c : Sched.Ctx} {v : UInt64} {st st' : Sched.St} {u : Unit}
    (hv : TtbrArg σ v) (hinv : TcbTtbrOk σ st) (h : Sched.set_address_space c v st = .ok (u, st')) :
    TcbTtbrOk σ st' := by
  obtain ⟨t, st1, st2, _, h1, hl, hs⟩ := set_address_space_cases h
  have e2 : st2.Tcb_ttbr0 = st1.Tcb_ttbr0 := by
    rcases load_ttbr0_cases hl with ⟨_, hs2⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ <;> (subst hs2; rfl)
  have e : st'.Tcb_ttbr0 = Rust.Field.set st.Tcb_ttbr0 t v := by
    subst hs
    subst h1
    exact e2
  intro t'
  rw [e]
  by_cases ht : t' = t
  · subst ht
    rw [Rust.Field.set_same]
    exact hv
  · rw [Rust.Field.set_other _ _ ht]
    exact hinv t'

/-- `AddressSpace::ttbr0()` of the handle of a live address space is a
TTBR0 the isolation theorem accepts. -/
theorem ttbr0_ok {σ : Sys} {c : Mmu.Ctx} {self : Mmu.AddressSpace} {p : Nat} {P : Proc} {v : UInt64}
    (hh : Mmu.Handle σ p P self) (hl1 : P.l1 < 2 ^ 36) (h : Mmu.AddressSpace.ttbr0 c self = .ok v) :
    TtbrArg σ v := by
  have hv := (Rust.ok_inj h).symm
  subst hv
  right
  right
  refine ⟨p, P, hh.live, ?_⟩
  show BitVec.ofNat 64 (self.l1 ||| (Rust.u8ToU64 self.asid <<< (48 : UInt64))).toNat = BitVec.ofNat 64 (P.l1 * 4096 + 2 ^ 48 * P.asid)
  have hlt8 : self.asid.toNat < 256 := self.asid.toNat_lt
  have ha : (Rust.u8ToU64 self.asid).toNat = P.asid := by
    show self.asid.toNat % UInt64.size = P.asid
    rw [Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega), hh.asid]
  have hlt : P.asid < 256 := by
    rw [← hh.asid]
    exact hlt8
  have e : (Rust.u8ToU64 self.asid <<< (48 : UInt64)).toNat = 2 ^ 48 * P.asid := by
    rw [UInt64.toNat_shiftLeft, ha, Nat.shiftLeft_eq]
    show P.asid * 2 ^ 48 % 2 ^ 64 = 2 ^ 48 * P.asid
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have k : 2 ^ 12 * P.l1 ||| (0 + 2 ^ 12 * (2 ^ 36 * P.asid)) = 0 + 2 ^ 12 * (P.l1 + 2 ^ 36 * P.asid) := or_desc hl1 (by decide)
  have e1 : self.l1.toNat = 2 ^ 12 * P.l1 := by
    rw [hh.l1]
    omega
  have e2 : 2 ^ 48 * P.asid = 0 + 2 ^ 12 * (2 ^ 36 * P.asid) := by omega
  have key : self.l1.toNat ||| (Rust.u8ToU64 self.asid <<< (48 : UInt64)).toNat = P.l1 * 4096 + 2 ^ 48 * P.asid := by
    rw [e, e1, e2, k]
    omega
  rw [UInt64.toNat_or, key]

/-! ## `irq_exit` -/

/-- `irq_exit()` (`sched/mod.rs:892-896`): nothing if the core's
`need_resched` is clear, one call of `schedule_impl(true)` (not
translated) if it is set. -/
theorem irq_exit_cases {c : Sched.Ctx} {sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)} {st st' : Sched.St}
    {u : Unit} (h : Sched.irq_exit c sched st = .ok (u, st')) :
    (st.PerCpu_need_resched c.percpu.TPIDR_EL1 = false ∧ st' = st) ∨
    (st.PerCpu_need_resched c.percpu.TPIDR_EL1 = true ∧ sched true st = .ok ((), st')) := by
  unfold Sched.irq_exit at h
  obtain ⟨cpu, hcpu, h1⟩ := Rust.bind_eq_ok h
  have hc := this_cpu_val hcpu
  subst hc
  cases hn : st.PerCpu_need_resched c.percpu.TPIDR_EL1 with
  | false =>
    rw [hn] at h1
    cases h1
    exact Or.inl ⟨rfl, rfl⟩
  | true =>
    rw [hn] at h1
    obtain ⟨x, hx, h2⟩ := Rust.bind_eq_ok h1
    obtain ⟨xu, x2⟩ := x
    cases h2
    cases xu
    exact Or.inr ⟨rfl, hx⟩

/-- `irq_exit()` (`kernel.rs:248-250`, called by the IRQ vectors):
`sched::irq_exit()`. -/
def kernelToSched (st : Kernel.St) : Sched.St :=
  { Tcb_user_interrupt := st.Tcb_user_interrupt, Tcb_ttbr0 := st.Tcb_ttbr0, PerCpu_id := st.PerCpu_id,
    PerCpu_current := st.PerCpu_current, PerCpu_need_resched := st.PerCpu_need_resched, PerCpu_ttbr0 := st.PerCpu_ttbr0,
    ASIDS := st.ASIDS, POOL := st.POOL, mem := st.mem, asm := st.asm, daif := st.daif }

def schedToKernel (st : Sched.St) : Kernel.St :=
  { Tcb_user_interrupt := st.Tcb_user_interrupt, Tcb_ttbr0 := st.Tcb_ttbr0, PerCpu_id := st.PerCpu_id,
    PerCpu_current := st.PerCpu_current, PerCpu_need_resched := st.PerCpu_need_resched, PerCpu_ttbr0 := st.PerCpu_ttbr0,
    ASIDS := st.ASIDS, POOL := st.POOL, mem := st.mem, asm := st.asm, daif := st.daif }

theorem kernel_irq_exit_cases {c : Kernel.Ctx} {sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)}
    {st st' : Kernel.St} {u : Unit} (h : Kernel.irq_exit c sched st = .ok (u, st')) :
    (st.PerCpu_need_resched c.sched.percpu.TPIDR_EL1 = false ∧ st' = st) ∨
    (st.PerCpu_need_resched c.sched.percpu.TPIDR_EL1 = true ∧
      ∃ r, sched true (kernelToSched st) = .ok ((), r) ∧ st' = schedToKernel r) := by
  unfold Kernel.irq_exit at h
  obtain ⟨x, hx, h1⟩ := Rust.bind_eq_ok h
  obtain ⟨xu, r⟩ := x
  cases h1
  rcases irq_exit_cases hx with ⟨hn, hr⟩ | ⟨hn, hs⟩
  · subst hr
    exact Or.inl ⟨hn, rfl⟩
  · exact Or.inr ⟨hn, r, hs, rfl⟩

/-! ## The machine, and the page-table refinement -/

/-- The page-table code's part of the scheduler's state. -/
def mmuSt (st : Sched.St) : Mmu.St := { ASIDS := st.ASIDS, POOL := st.POOL, mem := st.mem, asm := st.asm }

/-- An accepted call of scheduler code is a run of `Steps` that keeps the
abstract state, and keeps the refinement relation of the page-table code
(`Mmu.Rel`): its theorems (`map_refines`, `unmap_refines`, `new_refines`,
`drop_refines`) apply after it as before. -/
theorem schedOk_rel {c : Mmu.Ctx} {σ : Sys} {st st' : Sched.St} {s : State} (hr : Mmu.Rel c σ (mmuSt st) s)
    (h : SchedOk σ st st') :
    ∃ ins, st'.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s st'.mem) ∧ Mmu.Rel c σ (mmuSt st') (land ins s st'.mem) := by
  obtain ⟨ins, hi, ha⟩ := h.run
  have hs := accepted_steps ha hr.mem
  have ep : (mmuSt st').POOL = (mmuSt st).POOL := h.pool
  have ea : (mmuSt st').ASIDS = (mmuSt st).ASIDS := h.asids
  refine ⟨ins, hi, hs, ⟨steps_good hr.good hs, rfl, ?_, ?_, ?_, ?_, hr.boot⟩⟩
  · rw [ep]
    exact hr.pool
  · rw [ep]
    exact hr.coupled
  · rw [ep]
    exact hr.live
  · rw [ea]
    exact hr.asids

/-- `set_address_space(v)` on the machine: with `v` 0 or a live address
space's TTBR0, a run of `Steps` keeping the abstract state and `Mmu.Rel`. -/
theorem set_address_space_steps {c : Sched.Ctx} {σ : Sys} {v : UInt64} {st st' : Sched.St} {s : State} {u : Unit}
    (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hv : TtbrArg σ v) (h : Sched.set_address_space c v st = .ok (u, st')) :
    ∃ ins, st'.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s st'.mem) ∧ Mmu.Rel c.mmu σ (mmuSt st') (land ins s st'.mem) :=
  schedOk_rel hr (set_address_space_ok hr.boot hv h)

/-- `take_user_interrupt()` is accepted. -/
theorem take_user_interrupt_sched (σ : Sys) {c : Sched.Ctx} {st st' : Sched.St} {b : Bool}
    (h : Sched.take_user_interrupt c st = .ok (b, st')) : SchedOk σ st st' := by
  obtain ⟨t, _, _, hs⟩ := take_user_interrupt_ok h
  subst hs
  exact ⟨⟨[.daifSet 2, .msrDaif st.daif], List.append_assoc _ _ _, ⟨⟨True.intro, True.intro, True.intro⟩, fun _ _ => rfl⟩⟩,
    rfl, rfl⟩

/-- `irq_exit()` with `need_resched` clear: no effect. -/
theorem irq_exit_quiet {c : Sched.Ctx} {sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)} {st : Sched.St}
    (hn : st.PerCpu_need_resched c.percpu.TPIDR_EL1 = false) (h0 : c.percpu.TPIDR_EL1.toNat ≠ 0)
    (h8 : c.percpu.TPIDR_EL1.toNat % 8 = 0) : Sched.irq_exit c sched st = .ok ((), st) := by
  unfold Sched.irq_exit
  rw [this_cpu_ok h0 h8, Rust.bind_ok]
  show (if st.PerCpu_need_resched c.percpu.TPIDR_EL1 = true then _ else _) = _
  rw [hn]
  rfl

/-- **`irq_exit()` is accepted** if the `schedule_impl(true)` it may call
is: whatever `schedule_impl` does between this thread's switch out and
its switch back (other threads' kernel code, which is item 11's
assumption, and `set_address_space`, proved above), if that is an
accepted run, so is the whole call. -/
theorem irq_exit_sched {σ : Sys} {c : Sched.Ctx} {sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)}
    {st st' : Sched.St} {u : Unit}
    (hs : ∀ r, sched true st = .ok ((), r) → SchedOk σ st r) (h : Sched.irq_exit c sched st = .ok (u, st')) :
    SchedOk σ st st' := by
  rcases irq_exit_cases h with ⟨_, hr⟩ | ⟨_, hr⟩
  · rw [hr]
    exact schedOk_refl σ st
  · exact hs st' hr

/-- `irq_exit()` on the machine: a run of accepted `Steps` that keeps
`Mmu.Rel`, under the same hypothesis on `schedule_impl`. -/
theorem irq_exit_steps {c : Sched.Ctx} {σ : Sys} {sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)}
    {st st' : Sched.St} {s : State} {u : Unit} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (hs : ∀ r, sched true st = .ok ((), r) → SchedOk σ st r) (h : Sched.irq_exit c sched st = .ok (u, st')) :
    ∃ ins, st'.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s st'.mem) ∧ Mmu.Rel c.mmu σ (mmuSt st') (land ins s st'.mem) :=
  schedOk_rel hr (irq_exit_sched hs h)

end PtOs.El1Rust
