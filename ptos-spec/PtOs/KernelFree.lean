/-!
# The free list is intact in every reachable state

`Mmu.RelF` (`PtOs/MmuTotal.lean`) is `Mmu.Rel` with the frame
allocator's free list intact (`Frame.FreeList`) and the ASID allocator's
counters right (`Mmu.AsidCtr`). In a `RelF` state `alloc_frame`, `map`,
`unmap`, `AddressSpace::new` and `Drop` never panic. This file proves that
`RelF` holds from boot and is kept by the kernel code the isolation
theorem covers:

* **Boot**: `init_relF`, `reset_to_relF` (`reset_to_rel` with `RelF`):
  `frame::init` leaves an empty list with the pool's size as its counter,
  and the rest of the Rust boot path writes only the heap region.
* **The page-table operations**: `Mmu.map_relF`, `Mmu.unmap_relF`
  (`MmuTotal.lean`), `Mmu.new_relF`, `Mmu.drop_relF` (`MmuLife.lean`),
  `MmRust.map_region_total`, `MmRust.sbrk_total` (`MmTotal.lean`).
* **The user copies**: `write_unchecked_relF`, `copy_to_user_relF` (they
  write only frames the process owns, which are allocated),
  `copy_from_user_relF` (it writes only the kernel buffer; for a buffer in
  frames the kernel owns, `kernelOwned_relF` derives the condition).
* **The interrupt path**: `irq_dispatch_exit_relF`: `irq_dispatch()` (no
  memory written) and `irq_exit()` with the translated `schedule_impl`
  keep `RelF`, given the switch contract `SwitchOk` stated for
  `guardFree σ`: the model with every frame it has `free` counted as
  protected. That is the switch contract of `SchedRust`, strengthened by
  **no use after free** for the code the core runs while the calling
  thread is switched out: it writes no frame the model has free (which is
  where the free list's links are).

The general principle is `Mmu.relF_mem`: a step that leaves the two
allocators alone and writes no frame the model has `free` keeps `RelF`
(the free list's frames are `free` in the model, `Frame.Coupled`).
-/

import PtOs.MmTotal
import PtOs.ElfRust
import PtOs.MmuLife
import PtOs.IrqRust
import PtOs.InitMain

namespace PtOs.KernelFree

open Arm64
open PtOs.MmuBits
open PtOs.El1Rust

/-! ## Boot -/

/-- **`RelF` at `kernel_main`**: `init_rel`, with the free list. -/
theorem init_relF {s0 s : State} (hp : Boot.BootPost s0 s) {c : Init.Ctx} {cm : Mmu.Ctx} {kr kt : UInt64 × UInt64}
    {re : UInt64} (hl : InitRust.Link c kr kt re) (hcm : cm.frame = c.frame) (hb1 : cm.BOOT_L1.toNat = Boot.L1A)
    {pcb : UInt8 → Init.St → Rust.Out (Unit × Init.St)} {hi pbi : Init.St → Rust.Out (Unit × Init.St)}
    {iit : UInt64 → Init.St → Rust.Out (Unit × Init.St)}
    (hpcb : ∀ b, InitRust.Calls InitRust.NoMem (pcb b)) (hhi : InitRust.Calls InitRust.InHeap hi)
    (hpbi : InitRust.Calls InitRust.NoMem pbi) (hiit : ∀ p, InitRust.Calls InitRust.NoMem (iit p))
    (st : Init.St) (hm : st.mem = InitRust.memOf s.mem) (ha : st.asm = []) :
    ∃ st1, (∀ km, Init.boot_primary c pcb hi pbi iit km kr kt re (UInt64.ofNat (s.rX 0).toNat) st = km st1) ∧
      Steps Boot.σBoot s Boot.σBoot (Mmu.after st1.asm s (InitRust.mmuOf cm st1)) ∧
      Mmu.RelF cm Boot.σBoot (InitRust.mmuOf cm st1) (Mmu.after st1.asm s (InitRust.mmuOf cm st1)) := by
  obtain ⟨st1, heq, hs, hr, _, _⟩ := InitRust.init_rel hp hl hcm hb1 hpcb hhi hpbi hiit st hm ha
  obtain ⟨st1', heq', _, fs, fs', e, hpool⟩ :=
    InitRust.boot_primary_spec hl hpcb hhi hpbi hiit (UInt64.ofNat (s.rX 0).toNat) st
  have e1 := (heq (fun x => .ok ((), x))).symm.trans (heq' (fun x => .ok ((), x)))
  have est : st1 = st1' := congrArg Prod.snd (Rust.ok_inj e1)
  refine ⟨st1, heq, hs, hr, ?_, ?_⟩
  · show Frame.FreeList cm.frame st1.POOL st1.mem
    rw [est, hpool, hcm]
    exact Frame.freeList_empty (Frame.init_free_list e) (Frame.freeList_init e)
  · exact Mmu.asidCtr_init cm

/-- **From reset to `RelF`**: `reset_to_rel` with the free list intact
and the ASID counters right at `kernel_main`. -/
theorem reset_to_relF {s0 : State} (h : Boot.BootPre s0) {c : Init.Ctx} {cm : Mmu.Ctx} {kr kt : UInt64 × UInt64}
    {re : UInt64} (hl : InitRust.Link c kr kt re) (hcm : cm.frame = c.frame) (hb1 : cm.BOOT_L1.toNat = Boot.L1A)
    {pcb : UInt8 → Init.St → Rust.Out (Unit × Init.St)} {hi pbi : Init.St → Rust.Out (Unit × Init.St)}
    {iit : UInt64 → Init.St → Rust.Out (Unit × Init.St)}
    (hpcb : ∀ b, InitRust.Calls InitRust.NoMem (pcb b)) (hhi : InitRust.Calls InitRust.InHeap hi)
    (hpbi : InitRust.Calls InitRust.NoMem pbi) (hiit : ∀ p, InitRust.Calls InitRust.NoMem (iit p)) :
    ∃ n s, run n s0 = .normal s ∧ Boot.BootPost s0 s ∧
      ∀ st : Init.St, st.mem = InitRust.memOf s.mem → st.asm = [] →
        ∃ st1, (∀ km, Init.boot_primary c pcb hi pbi iit km kr kt re (UInt64.ofNat (s.rX 0).toNat) st = km st1) ∧
          Steps Boot.σBoot s Boot.σBoot (Mmu.after st1.asm s (InitRust.mmuOf cm st1)) ∧
          Mmu.RelF cm Boot.σBoot (InitRust.mmuOf cm st1) (Mmu.after st1.asm s (InitRust.mmuOf cm st1)) := by
  obtain ⟨n, s, r, hp⟩ := Boot.boot_correct h
  exact ⟨n, s, r, hp, fun st hm ha => init_relF hp hl hcm hb1 hpcb hhi hpbi hiit st hm ha⟩

/-! ## The user copies -/

theorem user_not_free {σ : Sys} {f p : Nat} (h : σ.owner f = .user p) : σ.owner f ≠ .free := by
  rw [h]
  exact fun e => by cases e

/-- `write_unchecked` writes only frames the process owns: `RelF` is
kept. -/
theorem write_unchecked_relF {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va : UInt64}
    {data : Rust.Slice} {st st' : Mm.St} {r : Rust.Result Unit Mm.Errno}
    (hr : Mmu.RelF c.mmu σ (MmRust.mmuSt st) s) (hh : Mmu.Handle σ p P m.space)
    (h : Mm.Mm.write_unchecked c m va data st = .ok (r, st')) :
    Mmu.RelF c.mmu σ (MmRust.mmuSt st') { s with mem := armMem st'.mem } := by
  obtain ⟨e, _, hr', hw, _⟩ := MmRust.write_unchecked_spec hr.rel hh h
  refine Mmu.relF_mem hr hr' (by rw [e]; rfl) (by rw [e]; rfl) (fun x hx => ?_)
  by_cases hne : st'.mem x = st.mem x
  · exact hne
  · exact absurd hx (user_not_free (hw x hne))

theorem copy_to_user_relF {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va : UInt64}
    {data : Rust.Slice} {st st' : Mm.St} {r : Rust.Result Unit Mm.Errno}
    (hr : Mmu.RelF c.mmu σ (MmRust.mmuSt st) s) (hh : Mmu.Handle σ p P m.space)
    (h : Mm.Mm.copy_to_user c m va data st = .ok (r, st')) :
    Mmu.RelF c.mmu σ (MmRust.mmuSt st') { s with mem := armMem st'.mem } := by
  obtain ⟨e, _, hr', hw, _⟩ := MmRust.copy_to_user_spec hr.rel hh h
  refine Mmu.relF_mem hr hr' (by rw [e]; rfl) (by rw [e]; rfl) (fun x hx => ?_)
  by_cases hne : st'.mem x = st.mem x
  · exact hne
  · exact absurd hx (user_not_free (hw x hne))

/-- `copy_from_user` writes only its kernel buffer: `RelF` is kept if the
buffer lies in no frame the model has `free` (no use after free). -/
theorem copy_from_user_relF {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va : UInt64}
    {buf : Rust.Slice} {st st' : Mm.St} {r : Rust.Result Unit Mm.Errno}
    (hr : Mmu.RelF c.mmu σ (MmRust.mmuSt st) s) (hh : Mmu.Handle σ p P m.space) (hb : MmRust.KernelBuf σ buf)
    (hbf : ∀ x, buf.ptr.toNat ≤ x → x < buf.ptr.toNat + buf.len.toNat → σ.owner (x / 4096) ≠ .free)
    (h : Mm.Mm.copy_from_user c m va buf st = .ok (r, st')) :
    Mmu.RelF c.mmu σ (MmRust.mmuSt st') { s with mem := armMem st'.mem } := by
  obtain ⟨e, _, hr', hw, _⟩ := MmRust.copy_from_user_spec hr.rel hh hb h
  refine Mmu.relF_mem hr hr' (by rw [e]; rfl) (by rw [e]; rfl) (fun x hx => ?_)
  by_cases hne : st'.mem x = st.mem x
  · exact hne
  · obtain ⟨h1, h2⟩ := hw x hne
    exact absurd hx (hbf x h1 h2)

/-- A buffer in frames the kernel owns in a state reached from boot is in
no `free` frame: no step takes a frame from the kernel. -/
theorem kernelOwned_relF {σ0 σ : Sys} {s0 s : State} (hg : Good σ0 s0) (h : Steps σ0 s0 σ s) {b : Rust.Slice}
    (hb : ∀ x, b.ptr.toNat ≤ x → x < b.ptr.toNat + b.len.toNat → σ0.owner (x / 4096) = .kernel) :
    ∀ x, b.ptr.toNat ≤ x → x < b.ptr.toNat + b.len.toNat → σ.owner (x / 4096) ≠ .free := by
  intro x h1 h2
  rw [(MmRust.steps_kernel_owner hg h).2 _ (hb x h1 h2)]
  exact fun e => by cases e

/-! ## Code that is not translated: no use after free -/

/-- The model with every frame it has `free` counted as a page-table
frame, so protected: a step accepted in `guardFree σ` writes no frame
that is free in `σ`. The live address spaces, the kernel's tables and the
ASIDs are `σ`'s. -/
def guardOwner : Owner → Owner
  | .free => .l3 0 0
  | o => o

def guardFree (σ : Sys) : Sys := { σ with owner := fun t => guardOwner (σ.owner t) }

theorem guardFree_owner (σ : Sys) (t : Nat) : (guardFree σ).owner t = guardOwner (σ.owner t) := rfl

theorem protected_guardFree {σ : Sys} {t : Nat} (h : Protected σ t) : Protected (guardFree σ) t := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ?_))
    show ((guardFree σ).owner t).isTable = true
    rw [guardFree_owner]
    cases e : σ.owner t with
    | free => rfl
    | kernel => rw [e] at h; cases h
    | l1 q => rfl
    | l2 q => rfl
    | l3 q j => rfl
    | user q => rw [e] at h; cases h

theorem free_guardFree {σ : Sys} {t : Nat} (h : σ.owner t = .free) : Protected (guardFree σ) t := by
  refine Or.inr (Or.inr (Or.inr ?_))
  show ((guardFree σ).owner t).isTable = true
  rw [guardFree_owner, h]
  rfl

theorem allOk_guardFree {σ : Sys} : ∀ (ins : List Rust.Arm.Insn), AllOk (guardFree σ) ins → AllOk σ ins
  | [], _ => True.intro
  | i :: is, h => ⟨by cases i <;> exact h.1, allOk_guardFree is h.2⟩

/-- A call accepted in `guardFree σ` is accepted in `σ` and writes no
frame `σ` has `free`. -/
theorem accepted_guardFree {σ : Sys} {ins : List Rust.Arm.Insn} {m m' : Rust.Mem} (h : Accepted (guardFree σ) ins m m') :
    Accepted σ ins m m' ∧ ∀ x, σ.owner (x / 4096) = .free → m' x = m x :=
  ⟨⟨allOk_guardFree ins h.ins, fun x hx => h.mem x (protected_guardFree hx)⟩, fun x hx => h.mem x (free_guardFree hx)⟩

theorem schedOk_guardFree {σ : Sys} {st st' : Sched.St} (h : SchedOk (guardFree σ) st st') :
    SchedOk σ st st' ∧ ∀ x, σ.owner (x / 4096) = .free → st'.mem x = st.mem x := by
  obtain ⟨ins, hi, ha⟩ := h.run
  obtain ⟨ha', hf⟩ := accepted_guardFree ha
  exact ⟨⟨⟨ins, hi, ha'⟩, h.pool, h.asids⟩, hf⟩

/-- A call of scheduler code accepted in `guardFree σ` keeps `RelF`. -/
theorem schedOk_relF {c : Mmu.Ctx} {σ : Sys} {st st' : Sched.St} {s : State} (hr : Mmu.RelF c σ (mmuSt st) s)
    (h : SchedOk (guardFree σ) st st') :
    ∃ ins, st'.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s st'.mem) ∧ Mmu.RelF c σ (mmuSt st') (land ins s st'.mem) := by
  obtain ⟨h', hf⟩ := schedOk_guardFree h
  obtain ⟨ins, hi, hs, hr'⟩ := schedOk_rel hr.rel h'
  exact ⟨ins, hi, hs, Mmu.relF_mem hr hr' h'.pool h'.asids hf⟩

/-- **The EL1 interrupt path keeps `RelF`**: `irq_dispatch(); irq_exit()`
with the translated `schedule_impl(true)` (`IrqRust.irq_dispatch_exit_steps`
with the free list), given the switch contract for `guardFree σ`: the
threads that run while the caller is switched out write no frame the
model has free. -/
theorem irq_dispatch_exit_relF {σ : Sys} {c : Irq.Ctx} {cs : Sched.Ctx} {csc : Schedule.Ctx}
    {sw : UInt64 → UInt64 → UInt64 → Schedule.St → Rust.Out (UInt64 × Schedule.St)} {y : Schedule.St}
    {uart : Irq.St → Rust.Out (Unit × Irq.St)} {st : Irq.St} {r : Unit × Irq.St} {x x' : Sched.St} {s : State} {u : Unit}
    (hu : IrqRust.UartOk uart) (hag : IrqRust.Agree st x) (hr : Mmu.RelF cs.mmu σ (mmuSt x) s) (hm : csc.mmu = cs.mmu)
    (hsw : SchedRust.SwitchOk (guardFree σ) sw) (ht : TcbTtbrOk σ x) (hd : Irq.irq_dispatch c uart st = .ok r)
    (he : Sched.irq_exit cs (SchedRust.schedOf csc sw y) (IrqRust.toSched r.2 x) = .ok (u, x')) :
    ∃ s', Steps σ s σ s' ∧ Mmu.RelF cs.mmu σ (mmuSt x') s' := by
  obtain ⟨hok, _, _, _, _, htt⟩ := IrqRust.irq_dispatch_sched (guardFree σ) hu hag hd
  obtain ⟨ins1, _, hs1, hr1⟩ := schedOk_relF hr hok
  have hb : csc.mmu.BOOT_L1.toNat = (guardFree σ).K.l1f * 4096 := by
    rw [hm]
    exact hr.rel.boot
  have hs := irq_exit_sched (σ := guardFree σ) (SchedRust.schedOf_true (σ := guardFree σ) hb hsw (htt ht)) he
  obtain ⟨ins2, _, hs2, hr2⟩ := schedOk_relF hr1 hs
  exact ⟨_, Mmu.steps_trans hs1 hs2, hr2⟩

/-- **The exit sequence keeps `RelF`**: `set_address_space(0)` then
`Drop for AddressSpace` (`MmRust.exit_mm_steps`), with the free list. -/
theorem exit_relF {c : Sched.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st st1 : Sched.St}
    {m2 : Mmu.St} {a a' : Mmu.AddressSpace} {p : Nat} {P : Proc} {u u' : Unit}
    (hr : Mmu.RelF c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P a)
    (hcache : st.PerCpu_ttbr0 c.percpu.TPIDR_EL1 = 0 → s.sys.TTBR0_EL1 = kernelTtbr σ.K)
    (hs : Sched.set_address_space c 0 st = .ok (u, st1))
    (hd : Mmu.AddressSpace.drop c.mmu a (mmuSt st1) = .ok (u', a', m2)) :
    ∃ ins, Steps σ s ((σ.destroy p).freeAsid P.asid) (Mmu.after ins s m2) ∧
      Mmu.RelF c.mmu ((σ.destroy p).freeAsid P.asid) m2 (Mmu.after ins s m2) := by
  obtain ⟨ins, _, hsteps, hrel, _⟩ := MmRust.exit_mm_steps hc hr.rel hh hcache hs hd
  have hb : c.mmu.BOOT_L1.toNat = (guardFree σ).K.l1f * 4096 := hr.rel.boot
  obtain ⟨_, _, _, hr1⟩ := schedOk_relF hr (set_address_space_ok hb (Or.inl rfl) hs)
  obtain ⟨hf, _, ha⟩ := Mmu.drop_keeps hc hr1 hh hd
  exact ⟨ins, hsteps, ⟨hrel, hf, ha⟩⟩

end PtOs.KernelFree
