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
  live_ok h (fun σ s hr => (hf σ s st r hr e).ok)

theorem live_kOnlyM {α β : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {a : Mmu.AddressSpace} {f : Mm.St → Rust.Out (α × β × Mm.St)} {r : α × β × Mm.St} (h : Live c σ0 s0 st0 pn a st)
    (hf : KOnlyRM c f) (e : f st = .ok r) : Live c σ0 s0 st0 pn a r.2.2 :=
  live_ok h (fun σ s hr => (hf σ s st r hr e).ok)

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
  done_ok h (fun σ' s' hr => (hf σ' s' st r hr e).ok)

theorem done_kOnlyM {α β : Type} {c : Mm.Ctx} {σ : Sys} {s : State} {st : Mm.St}
    {f : Mm.St → Rust.Out (α × β × Mm.St)} {r : α × β × Mm.St} (h : Done c σ s st) (hf : KOnlyRM c f)
    (e : f st = .ok r) : Done c σ s r.2.2 :=
  done_ok h (fun σ' s' hr => (hf σ' s' st r hr e).ok)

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

/-! ## The process table -/

theorem mapRemove_fst {ν : Type} (k : UInt32) : ∀ (l : List (UInt32 × ν)), (Rust.mapRemove k l).1 = Rust.mapGet k l
  | [] => rfl
  | q :: l => by
    show (if decide (q.1 = k) = true then (Option.some q.2, l) else ((Rust.mapRemove k l).1, q :: (Rust.mapRemove k l).2)).1 =
      (if decide (q.1 = k) = true then Option.some q.2 else Rust.mapGet k l)
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e]
      exact mapRemove_fst k l

theorem mapInsert_none {ν : Type} (lt : UInt32 → UInt32 → Bool) (k : UInt32) (v : ν) :
    ∀ (l : List (UInt32 × ν)), Rust.mapGet k l = .none → (Rust.mapInsert lt k v l).1 = .none
  | [], _ => rfl
  | q :: l, h => by
    have h' : (if decide (q.1 = k) = true then Option.some q.2 else Rust.mapGet k l) = .none := h
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e] at h'
      cases h'
    rw [if_neg e] at h'
    show (if decide (q.1 = k) = true then (Option.some q.2, (k, v) :: l)
      else if lt k q.1 = true then (Option.none, (k, v) :: q :: l)
      else ((Rust.mapInsert lt k v l).1, q :: (Rust.mapInsert lt k v l).2)).1 = .none
    rw [if_neg e]
    by_cases e2 : lt k q.1 = true
    · rw [if_pos e2]
    · rw [if_neg e2]
      exact mapInsert_none lt k v l h'

theorem mapGet_insert {ν : Type} (lt : UInt32 → UInt32 → Bool) (k : UInt32) (v : ν) :
    ∀ (l : List (UInt32 × ν)), Rust.mapGet k (Rust.mapInsert lt k v l).2 = .some v
  | [] => by
    show (if decide (k = k) = true then Option.some v else Rust.mapGet k []) = .some v
    rw [if_pos (decide_eq_true rfl)]
  | q :: l => by
    show Rust.mapGet k (if decide (q.1 = k) = true then (Option.some q.2, (k, v) :: l)
      else if lt k q.1 = true then (Option.none, (k, v) :: q :: l)
      else ((Rust.mapInsert lt k v l).1, q :: (Rust.mapInsert lt k v l).2)).2 = .some v
    have hk : Rust.mapGet k ((k, v) :: l) = .some v := by
      show (if decide (k = k) = true then Option.some v else Rust.mapGet k l) = .some v
      rw [if_pos (decide_eq_true rfl)]
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e]
      exact hk
    rw [if_neg e]
    by_cases e2 : lt k q.1 = true
    · rw [if_pos e2]
      have hk' : Rust.mapGet k ((k, v) :: q :: l) = .some v := by
        show (if decide (k = k) = true then Option.some v else Rust.mapGet k (q :: l)) = .some v
        rw [if_pos (decide_eq_true rfl)]
      exact hk'
    · rw [if_neg e2]
      show (if decide (q.1 = k) = true then Option.some q.2 else Rust.mapGet k (Rust.mapInsert lt k v l).2) = .some v
      rw [if_neg e]
      exact mapGet_insert lt k v l

theorem mapGet_occ (k : UInt32) (a : UInt64) :
    ∀ (l : List (UInt32 × UInt64)), Rust.mapGet k l = .some a → 1 ≤ occ a (Rust.mapValues l)
  | [], h => by cases h
  | q :: l, h => by
    have h' : (if decide (q.1 = k) = true then Option.some q.2 else Rust.mapGet k l) = .some a := h
    show 1 ≤ (if q.2 = a then 1 else 0) + occ a (Rust.mapValues l)
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e] at h'
      injection h' with e2
      rw [if_pos e2]
      omega
    · rw [if_neg e] at h'
      have := mapGet_occ k a l h'
      omega

/-! ## Dropping process references -/

/-- A reference that is not the last: only the count goes down. -/
theorem dropArc_big {c : Mm.Ctx} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {a : UInt64}
    {st : Mm.St} {r : Unit × Mm.St} (h2 : 2 ≤ st.Process_strong a) (h : Mm.Process.dropArc c drop_FdTable a st = .ok r) :
    r.2 = { st with Process_strong := Rust.Field.set st.Process_strong a (st.Process_strong a - 1) } := by
  unfold Mm.Process.dropArc at h
  have n0 : ¬st.Process_strong a = 0 := by omega
  have n1 : ¬st.Process_strong a = 1 := by omega
  rw [if_neg n0, if_neg n1] at h
  cases h
  rfl

/-- `Mm.drop` changes only the page-table code's state. -/
theorem mmDrop_state {c : Mm.Ctx} {m : Mm.Mm} {st : Mm.St} {r : Unit × Mm.St} (h : Mm.Mm.drop c m st = .ok r) :
    ∃ m3, r.2 = wb st m3 := by
  unfold Mm.Mm.drop at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, _, h1⟩ := Rust.bind_eq_ok h1
  cases h1
  cases h
  exact ⟨t2.2.2, rfl⟩

/-- After `Arc::new` of the new process `p`: the run is `Done`, and while
`p` holds the memory map it is still a run on the new address space. -/
def SI (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (pn : Nat) (p : UInt64) (st : Mm.St) : Prop :=
  Done c σ0 s0 st ∧ ∀ m, st.Process_mm p = .some m → Live c σ0 s0 st0 pn m.space st

theorem si_congr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {p : UInt64}
    (h : SI c σ0 s0 st0 pn p st) (e : mmuSt st' = mmuSt st) (em : st'.Process_mm p = st.Process_mm p) :
    SI c σ0 s0 st0 pn p st' :=
  ⟨done_congr h.1 e, fun m hm => live_congr (h.2 m (by rw [← em]; exact hm)) e⟩

theorem si_okr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {p : UInt64}
    (h : SI c σ0 s0 st0 pn p st) (ho : ∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OKR σ st st') :
    SI c σ0 s0 st0 pn p st' ∧ Kept st' = Kept st ∧ st'.Process_pid = st.Process_pid := by
  obtain ⟨σ, s, hs, hr⟩ := h.1
  have o := ho σ s hr
  refine ⟨⟨done_ok h.1 (fun σ' s' hr' => (ho σ' s' hr').ok), fun m hm => ?_⟩, ?_, o.pid⟩
  · rw [o.ok.mm] at hm
    exact live_ok (h.2 m hm) (fun σ' s' hr' => (ho σ' s' hr').ok)
  · show (st'.bufs.addr, st'.TABLE, st'.Process_strong) = (st.bufs.addr, st.TABLE, st.Process_strong)
    rw [o.ok.bufs, o.ok.table, o.ok.strong]

theorem si_kOnly {α : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {p : UInt64}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (h : SI c σ0 s0 st0 pn p st) (hf : KOnlyR c f)
    (e : f st = .ok r) : SI c σ0 s0 st0 pn p r.2 ∧ Kept r.2 = Kept st ∧ r.2.Process_pid = st.Process_pid :=
  si_okr h (fun σ s hr => hf σ s st r hr e)

theorem si_kOnlyM {α β : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {p : UInt64}
    {f : Mm.St → Rust.Out (α × β × Mm.St)} {r : α × β × Mm.St} (h : SI c σ0 s0 st0 pn p st) (hf : KOnlyRM c f)
    (e : f st = .ok r) : SI c σ0 s0 st0 pn p r.2.2 ∧ Kept r.2.2 = Kept st ∧ r.2.2.Process_pid = st.Process_pid :=
  si_okr h (fun σ s hr => hf σ s st r hr e)

/-- **Dropping a reference to the new process**: at the last one its memory
map, if it still holds it, is dropped (`live_drop`); the run stays `Done`,
the table, the pids and every other object's count are kept. -/
theorem si_dropArc {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {p : UInt64} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St}
    (h : SI c σ0 s0 st0 pn p st) (hfd : ∀ x, KOnlyR c (drop_FdTable x)) (hd : Mm.Process.dropArc c drop_FdTable p st = .ok r) :
    SI c σ0 s0 st0 pn p r.2 ∧ r.2.TABLE = st.TABLE ∧ (∀ y, y ≠ p → r.2.Process_strong y = st.Process_strong y) ∧
      r.2.Process_pid = st.Process_pid := by
  unfold Mm.Process.dropArc at hd
  by_cases h0 : st.Process_strong p = 0
  · rw [if_pos h0] at hd
    cases hd
  rw [if_neg h0] at hd
  by_cases h1 : st.Process_strong p = 1
  · rw [if_pos h1] at hd
    obtain ⟨r0, h0', hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨r1, h1', hd⟩ := Rust.bind_eq_ok hd
    cases hd
    -- After the memory map's drop: `Done`, no memory map at `p`, the rest kept.
    have k0 : Done c σ0 s0 r0.2 ∧ r0.2.Process_mm p = .none ∧ r0.2.TABLE = st.TABLE ∧
        r0.2.Process_strong = st.Process_strong ∧ r0.2.Process_pid = st.Process_pid ∧ r0.2.Process_files = st.Process_files := by
      have hn : Rust.Field.set st.Process_mm p .none p = .none := if_pos rfl
      cases hm : st.Process_mm p with
      | none =>
        rw [hm] at h0'
        cases h0'
        exact ⟨done_congr h.1 rfl, hn, rfl, rfl, rfl, rfl⟩
      | some m =>
        rw [hm] at h0'
        have hl := live_congr (st' := { st with Process_mm := Rust.Field.set st.Process_mm p .none }) (h.2 m hm) rfl
        obtain ⟨m3, e3⟩ := mmDrop_state h0'
        refine ⟨live_drop hc hl h0', ?_, ?_, ?_, ?_, ?_⟩
        · rw [e3]
          exact hn
        · rw [e3]
          rfl
        · rw [e3]
          rfl
        · rw [e3]
          rfl
        · rw [e3]
          rfl
    obtain ⟨kd, kn, kt, ks, kp, kf⟩ := k0
    have kd2 := kd
    obtain ⟨σ, s, hs, hr⟩ := kd2
    have o := hfd (st.Process_files p) σ s r0.2 r1 hr (by rw [← kf]; exact h1')
    refine ⟨⟨?_, fun m hm => ?_⟩, ?_, fun y hy => ?_, ?_⟩
    · exact done_congr (done_ok kd (fun σ' s' hr' => (hfd (st.Process_files p) σ' s' r0.2 r1 hr' (by rw [← kf]; exact h1')).ok)) rfl
    · have hm' : r1.2.Process_mm p = .some m := hm
      rw [o.ok.mm, kn] at hm'
      cases hm'
    · show r1.2.TABLE = st.TABLE
      rw [o.ok.table, kt]
    · show (if y = p then 0 else r1.2.Process_strong y) = st.Process_strong y
      rw [if_neg hy, o.ok.strong, ks]
    · show r1.2.Process_pid = st.Process_pid
      rw [o.pid, kp]
  · rw [if_neg h1] at hd
    cases hd
    refine ⟨si_congr h rfl rfl, rfl, fun y hy => ?_, rfl⟩
    show (if y = p then st.Process_strong p - 1 else st.Process_strong y) = st.Process_strong y
    rw [if_neg hy]

end PtOs.MmRust
