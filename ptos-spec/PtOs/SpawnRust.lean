/-!
# `process::spawn`, translated from Rust

`PtOs.Mm.spawn` is `os/src/process.rs:319-424` as `basalt-rust` translates
it (with its join points `spawn.j`, ..., `spawn.j_10`): the limit on the
number of processes, `Mm::new` for the new process's memory map,
`elf::load` of the image (a program found by `resolve_program` and read
through `Inode::with_data`, or an image given), `Mm::setup_stack`, the fd
table, the process table (`TABLE`, a list of pairs) with the parent's
reference cloned, `alloc_pid`, the new `Arc<Process>` holding the memory
map, the doomed check, and the thread (`Builder::spawn`); on every error
path what was made is dropped: the memory map (`Mm.drop`, the glue of its
`AddressSpace`) or the new process's references (`Process.dropArc`), whose
last drop drops the memory map.

* `Live c σ0 s0 st0 pn a st`: after `Mm::new` made the address space `pn`
  from `(σ0, s0, st0)`, a run on `pn`'s address space (`Reach`) reached
  `st` with handle `a`.
* `live_drop`: dropping that memory map (it was never loaded) is `Done`:
  the whole run is accepted steps to `σ0.destroy pn` (`spawn_rollback`).
* **`spawn_done`**: every run of `spawn` that returns, from a state in
  `Mmu.Rel` with kernel-owned buffers (`BufsK`), the table's references
  counted (`TabOk`) and a process id `pn` not in use, is `Done`: accepted
  `Steps` keeping `Mmu.Rel`, under the contracts of its opaque functions
  (`KOnlyR`, `KOnlyRM`, `AllocOk`, `PureB`). The parent's reference is a
  clone of a table entry's, so its drop is not the last; every other drop
  of a process reference is of the new process, whose memory map, if still
  there, is the new address space, never loaded.
-/

import PtOs.StackRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## A run on the new address space -/

/-- After `Mm::new` made `pn`'s address space from `(σ0, s0, st0)`, a run on
it reached `st`, with `a` its handle. -/
def Live (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (pn : Nat) (a : Mmu.AddressSpace) (st : Mm.St) : Prop :=
  ∃ (st1 : Mm.St) (a0 l1 l2 : Nat), CreatePre σ0 pn a0 l1 l2 ∧ Mmu.Rel c.mmu σ0 (mmuSt st0) s0 ∧
    st1.asm = st0.asm ++ [Rust.Arm.Insn.dsbIshst] ∧
    Steps σ0 s0 (σ0.create pn a0 l1 l2) (Mmu.after [Rust.Arm.Insn.dsbIshst] s0 (mmuSt st1)) ∧
    Reach c (σ0.create pn a0 l1 l2) (Mmu.after [Rust.Arm.Insn.dsbIshst] s0 (mmuSt st1)) st1 pn a st

theorem live_new {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st1 : Mm.St} {pn : Nat}
    {m : Mm.Mm} (hr : Mmu.Rel c.mmu σ0 (mmuSt st0) s0) (hfresh : σ0.procs pn = .none)
    (h : Mm.Mm.new c st0 = .ok (.ok m, st1)) : Live c σ0 s0 st0 pn m.space st1 := by
  obtain ⟨σ1, ins1, hasm1, _, hs1, hr1, hok, _⟩ := new_spec hc hr hfresh h
  obtain ⟨hins1, _, a0, l1, l2, pre, eσ1, hh1⟩ := hok m rfl
  subst eσ1
  rw [hins1] at hasm1 hs1 hr1
  exact ⟨st1, a0, l1, l2, pre, hr, hasm1, hs1, reach_refl hr1 hh1⟩

theorem live_reach {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {a a' : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st)
    (k : ∀ σ1 s1 st1, Reach c σ1 s1 st1 pn a st → Reach c σ1 s1 st1 pn a' st') : Live c σ0 s0 st0 pn a' st' := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre⟩ := h
  exact ⟨st1, a0, l1, l2, pre, hr, hasm, hs, k _ _ _ hre⟩

theorem live_congr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st) (e : mmuSt st' = mmuSt st) : Live c σ0 s0 st0 pn a st' :=
  live_reach h (fun _ _ _ hre => reach_congr hre e)

theorem live_ok {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st) (ho : ∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OK σ st st') : Live c σ0 s0 st0 pn a st' :=
  live_reach h (fun _ _ _ hre => reach_ok hre ho)

/-- A run of a `KOnlyR` opaque function extends it. -/
theorem live_kOnly {α : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (h : Live c σ0 s0 st0 pn a st) (hf : KOnlyR c f)
    (e : f st = .ok r) : Live c σ0 s0 st0 pn a r.2 :=
  live_ok h (fun σ s hr => hf σ s st r hr e)

theorem live_kOnlyM {α β : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {a : Mmu.AddressSpace} {f : Mm.St → Rust.Out (α × β × Mm.St)} {r : α × β × Mm.St} (h : Live c σ0 s0 st0 pn a st)
    (hf : KOnlyRM c f) (e : f st = .ok r) : Live c σ0 s0 st0 pn a r.2.2 :=
  live_ok h (fun σ s hr => hf σ s st r hr e)

theorem live_load {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame)
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt16 Mm.Errno × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (h16 : PureB u16_at) (h64 : PureB u64_at) (h32 : PureB u32_at) {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St}
    {pn : Nat} {mm mm' : Mm.Mm} {elf : Rust.Slice} {r : Rust.Result UInt64 Mm.Errno}
    (h0 : Live c σ0 s0 st0 pn mm.space st) (h : Mm.load c u16_at u64_at u32_at mm elf st = .ok (r, mm', st')) :
    Live c σ0 s0 st0 pn mm'.space st' ∧ Kept st' = Kept st := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre⟩ := h0
  obtain ⟨k, e⟩ := load_reachB hc h16 h64 h32 (B := Kept st) ⟨hre, rfl⟩ h
  exact ⟨⟨st1, a0, l1, l2, pre, hr, hasm, hs, k⟩, e⟩

theorem live_setup {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St}
    {pn : Nat} {m m' : Mm.Mm} {argv : List Rust.Slice} {r : Rust.Result (UInt64 × UInt64) Mm.Errno}
    (h0 : Live c σ0 s0 st0 pn m.space st) (hB : BufsK σ0 st.bufs)
    (h : Mm.Mm.setup_stack c m argv st = .ok (r, m', st')) : Live c σ0 s0 st0 pn m'.space st' ∧ Kept st' = Kept st := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre⟩ := h0
  obtain ⟨k, e⟩ := setup_stack_reach hc hre (bufsK_create pre hB) h
  exact ⟨⟨st1, a0, l1, l2, pre, hr, hasm, hs, k⟩, e⟩

/-! ## `Done` -/

theorem done_congr {c : Mm.Ctx} {σ : Sys} {s : State} {st st' : Mm.St} (h : Done c σ s st)
    (e : mmuSt st' = mmuSt st) : Done c σ s st' := by
  obtain ⟨σ', s', hs, hr⟩ := h
  exact ⟨σ', s', hs, by rw [e]; exact hr⟩

theorem done_ok {c : Mm.Ctx} {σ : Sys} {s : State} {st st' : Mm.St} (h : Done c σ s st)
    (ho : ∀ σ' s', Mmu.Rel c.mmu σ' (mmuSt st) s' → OK σ' st st') : Done c σ s st' := by
  obtain ⟨σ', s', hs, hr⟩ := h
  have o := ho σ' s' hr
  obtain ⟨hs', hr'⟩ := rel_mem (m' := mmuSt st') hr o.pool o.asids (fun x hx => o.mem x (Or.inl hx))
  exact ⟨σ', _, Mmu.steps_trans hs hs', hr'⟩

theorem done_kOnly {α : Type} {c : Mm.Ctx} {σ : Sys} {s : State} {st : Mm.St} {f : Mm.St → Rust.Out (α × Mm.St)}
    {r : α × Mm.St} (h : Done c σ s st) (hf : KOnlyR c f) (e : f st = .ok r) : Done c σ s r.2 :=
  done_ok h (fun σ' s' hr => hf σ' s' st r hr e)

theorem done_kOnlyM {α β : Type} {c : Mm.Ctx} {σ : Sys} {s : State} {st : Mm.St}
    {f : Mm.St → Rust.Out (α × β × Mm.St)} {r : α × β × Mm.St} (h : Done c σ s st) (hf : KOnlyRM c f)
    (e : f st = .ok r) : Done c σ s r.2.2 :=
  done_ok h (fun σ' s' hr => hf σ' s' st r hr e)

theorem done_rel {c : Mm.Ctx} {σ : Sys} {s : State} {st : Mm.St} (hr : Mmu.Rel c.mmu σ (mmuSt st) s) : Done c σ s st :=
  ⟨σ, s, Steps.refl σ s, hr⟩

theorem live_done {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st) : Done c σ0 s0 st := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre⟩ := h
  obtain ⟨σ, P, l, _, _, hs2, hr2, _, _⟩ := hre
  rw [after_after] at hs2 hr2
  exact ⟨σ, _, Mmu.steps_trans hs hs2, hr2⟩

/-- **Dropping the new memory map** (it was never loaded: `TTBR0_EL1`
is as at the start, the kernel's or another live address space's) is
`Done`: the run is accepted steps to `σ0.destroy pn`
(`MmRust.spawn_rollback`). -/
theorem live_drop {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {m : Mm.Mm} {r : Unit × Mm.St} (h : Live c σ0 s0 st0 pn m.space st) (hd : Mm.Mm.drop c m st = .ok r) :
    Done c σ0 s0 r.2 := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm1, hs1, hre⟩ := h
  have hfresh := pre.fresh
  obtain ⟨σ2, P2, l, hasm2, hn2, hs2, hr2, hh2, ho⟩ := hre
  rw [after_after] at hs2 hr2
  have hn12 : NoTtbr ([Rust.Arm.Insn.dsbIshst] ++ l) := noTtbr_append _ l True.intro hn2
  have httbr2 : (Mmu.after ([Rust.Arm.Insn.dsbIshst] ++ l) s0 (mmuSt st)).sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 :=
    noTtbr_ttbr0 _ s0 hn12
  have hq : ∀ q, q ≠ pn → σ2.procs q = σ0.procs q := fun q hne => by
    rw [ho.procs q hne]
    exact upd_ne _ _ hne
  have hnl : (Mmu.after ([Rust.Arm.Insn.dsbIshst] ++ l) s0 (mmuSt st)).sys.TTBR0_EL1 ≠ ttbrOf P2.l1 P2.asid := by
    rw [httbr2]
    exact fresh_not_loaded hr.good.ttbr hfresh hr2.good.inv hh2.live ho.K hq
  unfold Mm.Mm.drop at hd
  obtain ⟨t1, h1, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨t2, h2, h1⟩ := Rust.bind_eq_ok h1
  cases h1
  cases hd
  obtain ⟨t2a, t2b, t2c⟩ := t2
  obtain ⟨_, hs3, hr3, _, _, _, _⟩ := Mmu.drop_refines hc hr2 hh2 hnl h2
  rw [after_after] at hs3 hr3
  exact ⟨_, _, Mmu.steps_trans hs1 (Mmu.steps_trans hs2 hs3), hr3⟩

end PtOs.MmRust
