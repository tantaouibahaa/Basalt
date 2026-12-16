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
  `Mmu.Rel` with kernel-owned buffers (`BufsK`) and a process id `pn` not
  in use, is `Done`: accepted `Steps` keeping `Mmu.Rel`, under the
  contracts of its opaque functions (`KOnlyR`, `KOnlyRM`, `AllocOkR`,
  `PureB`). The parent's reference is a clone of a live one (a clone of a
  freed object is undefined), so with the clone the count is at least 2 and
  its drop is not the last; every other drop of a process reference is of
  the new process, whose memory map, if still there, is the new address
  space, never loaded (`live_drop`).
* `free_pn`: a system in `Inv` has a process id not in use (live processes
  have distinct ASIDs below 256).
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
    Reach c (σ0.create pn a0 l1 l2) (Mmu.after [Rust.Arm.Insn.dsbIshst] s0 (mmuSt st1)) st1 pn a st ∧
    (c.mmu.BOOT_L1.toNat ≠ 0 → FL c st0 → FL c st1)

/-- `Mm::new` keeps the free list (`Mmu.new_keeps`), given a nonzero
`BOOT_L1` (a link-time constant). -/
theorem new_fl {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) (hb : c.mmu.BOOT_L1.toNat ≠ 0) {σ : Sys} {s : State}
    {st st' : Mm.St} {r : Rust.Result Mm.Mm Mm.Errno} (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hf : FL c st)
    (h : Mm.Mm.new c st = .ok (r, st')) : FL c st' := by
  unfold Mm.Mm.new at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  obtain ⟨r1, m1⟩ := t
  obtain ⟨f1, _, a1⟩ := Mmu.new_keeps hc hb ⟨hr, hf.1, hf.2⟩ ht
  have est : st' = wb st m1 := by
    rcases res_ok h with ⟨x, _, h⟩ | ⟨e, _, h⟩
    · cases h
      rfl
    · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      cases h
      rfl
  rw [est]
  exact ⟨f1, a1⟩

theorem live_new {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st1 : Mm.St} {pn : Nat}
    {m : Mm.Mm} (hr : Mmu.Rel c.mmu σ0 (mmuSt st0) s0) (hfresh : σ0.procs pn = .none)
    (h : Mm.Mm.new c st0 = .ok (.ok m, st1)) : Live c σ0 s0 st0 pn m.space st1 := by
  obtain ⟨σ1, ins1, hasm1, _, hs1, hr1, hok, _⟩ := new_spec hc hr hfresh h
  obtain ⟨hins1, _, a0, l1, l2, pre, eσ1, hh1⟩ := hok m rfl
  subst eσ1
  rw [hins1] at hasm1 hs1 hr1
  exact ⟨st1, a0, l1, l2, pre, hr, hasm1, hs1, reach_refl hr1 hh1, fun hb f0 => new_fl hc hb hr f0 h⟩

theorem live_reach {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {a a' : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st)
    (k : ∀ σ1 s1 st1, Reach c σ1 s1 st1 pn a st → Reach c σ1 s1 st1 pn a' st') : Live c σ0 s0 st0 pn a' st' := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre, hf1⟩ := h
  exact ⟨st1, a0, l1, l2, pre, hr, hasm, hs, k _ _ _ hre, hf1⟩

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
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre, hf1⟩ := h0
  obtain ⟨k, e⟩ := load_reachB hc h16 h64 h32 (B := Kept st) ⟨hre, rfl⟩ h
  exact ⟨⟨st1, a0, l1, l2, pre, hr, hasm, hs, k, hf1⟩, e⟩

theorem live_setup {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St}
    {pn : Nat} {m m' : Mm.Mm} {argv : List Rust.Slice} {r : Rust.Result (UInt64 × UInt64) Mm.Errno}
    (h0 : Live c σ0 s0 st0 pn m.space st) (hB : BufsK σ0 st.bufs)
    (h : Mm.Mm.setup_stack c m argv st = .ok (r, m', st')) : Live c σ0 s0 st0 pn m'.space st' ∧ Kept st' = Kept st := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre, hf1⟩ := h0
  obtain ⟨k, e⟩ := setup_stack_reach hc hre (bufsK_create pre hB) h
  exact ⟨⟨st1, a0, l1, l2, pre, hr, hasm, hs, k, hf1⟩, e⟩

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
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre, _⟩ := h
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
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm1, hs1, hre, _⟩ := h
  have hfresh := pre.fresh
  obtain ⟨σ2, P2, l, hasm2, hn2, hs2, hr2, hh2, ho, _⟩ := hre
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


/-! ## What the run of `spawn` leaves of the model -/

/-- Only `pn`'s address space is new: the kernel's tables, every other
address space and every kernel frame are as in `σ0`. -/
structure Grow (σ0 σ : Sys) (pn : Nat) : Prop where
  K : σ.K = σ0.K
  procs : ∀ r, r ≠ pn → σ.procs r = σ0.procs r
  kernel : ∀ x, σ0.owner x = .kernel → σ.owner x = .kernel

theorem grow_refl (σ : Sys) (pn : Nat) : Grow σ σ pn := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩

theorem grow_create {σ : Sys} {pn a l1 l2 : Nat} (pre : CreatePre σ pn a l1 l2) : Grow σ (σ.create pn a l1 l2) pn := by
  refine ⟨rfl, fun r hr => upd_ne _ _ hr, fun x hk => ?_⟩
  have e2 : x ≠ l2 := fun e => by
    rw [e, pre.l2_free] at hk
    cases hk
  have e1 : x ≠ l1 := fun e => by
    rw [e, pre.l1_free] at hk
    cases hk
  show upd (upd σ.owner l1 (.l1 pn)) l2 (.l2 pn) x = .kernel
  rw [upd_ne _ _ e2, upd_ne _ _ e1]
  exact hk

theorem grow_others {σ0 σ1 σ2 : Sys} {pn : Nat} (hg : Grow σ0 σ1 pn) (ho : Others σ1 σ2 pn) : Grow σ0 σ2 pn := by
  refine ⟨ho.K.trans hg.K, fun r hr => (ho.procs r hr).trans (hg.procs r hr), fun x hk => ?_⟩
  have hk1 := hg.kernel x hk
  rcases ho.chg x with e | e | e
  · rw [← e]
    exact hk1
  · rw [hk1] at e
    cases e
  · rw [hk1] at e
    cases e

theorem grow_destroy {σ0 σ : Sys} {pn : Nat} (hg : Grow σ0 σ pn) (A : Nat) : Grow σ0 ((σ.destroy pn).freeAsid A) pn := by
  refine ⟨hg.K, fun r hr => ?_, fun x hk => ?_⟩
  · show upd σ.procs pn .none r = σ0.procs r
    rw [upd_ne _ _ hr]
    exact hg.procs r hr
  · show (if (σ.owner x).belongs pn = true then Owner.free else σ.owner x) = Owner.kernel
    rw [hg.kernel x hk]
    rfl

/-- A run of `spawn` so far: accepted steps keeping `Mmu.Rel`, `TTBR0_EL1`
as it was, only `pn`'s address space new, the free list kept. -/
def DoneG (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (pn : Nat) (st : Mm.St) : Prop :=
  ∃ σ' s', Steps σ0 s0 σ' s' ∧ Mmu.Rel c.mmu σ' (mmuSt st) s' ∧ s'.sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 ∧
    Grow σ0 σ' pn ∧ (c.mmu.BOOT_L1.toNat ≠ 0 → FL c st0 → FL c st)

theorem doneG_done {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} {st : Mm.St}
    (h : DoneG c σ0 s0 st0 pn st) : Done c σ0 s0 st := by
  obtain ⟨σ', s', hs, hr, _⟩ := h
  exact ⟨σ', s', hs, hr⟩

theorem doneG_rel {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} (hr : Mmu.Rel c.mmu σ0 (mmuSt st0) s0) :
    DoneG c σ0 s0 st0 pn st0 := by
  obtain ⟨hs, hr'⟩ := Mmu.rel_same hr
  exact ⟨σ0, _, hs, hr', rfl, grow_refl σ0 pn, fun _ f => f⟩

theorem doneG_congr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} {st st' : Mm.St}
    (h : DoneG c σ0 s0 st0 pn st) (e : mmuSt st' = mmuSt st) : DoneG c σ0 s0 st0 pn st' := by
  obtain ⟨σ', s', hs, hr, ht, hg, hf⟩ := h
  exact ⟨σ', s', hs, by rw [e]; exact hr, ht, hg, fun hb f0 => fl_congr (hf hb f0) e⟩

theorem doneG_ok {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} {st st' : Mm.St}
    (h : DoneG c σ0 s0 st0 pn st) (ho : ∀ σ' s', Mmu.Rel c.mmu σ' (mmuSt st) s' → OK σ' st st') :
    DoneG c σ0 s0 st0 pn st' := by
  obtain ⟨σ', s', hs, hr, ht, hg, hf⟩ := h
  have o := ho σ' s' hr
  obtain ⟨hs', hr'⟩ := rel_mem (m' := mmuSt st') hr o.pool o.asids (fun x hx => o.mem x (Or.inl hx))
  exact ⟨σ', _, Mmu.steps_trans hs hs', hr', ht, hg,
    fun hb f0 => fl_mem hr (hf hb f0) o.pool o.asids (fun x hx => o.mem x (Or.inr (Or.inr hx)))⟩

theorem doneG_kOnly {α : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} {st : Mm.St}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (h : DoneG c σ0 s0 st0 pn st) (hf : KOnlyR c f)
    (e : f st = .ok r) : DoneG c σ0 s0 st0 pn r.2 :=
  doneG_ok h (fun σ' s' hr => (hf σ' s' st r hr e).ok)

/-- A run on the new address space, with the handle there. -/
theorem live_doneH {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st) :
    ∃ σ' s' P, Steps σ0 s0 σ' s' ∧ Mmu.Rel c.mmu σ' (mmuSt st) s' ∧ s'.sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 ∧
      Grow σ0 σ' pn ∧ (c.mmu.BOOT_L1.toNat ≠ 0 → FL c st0 → FL c st) ∧ Mmu.Handle σ' pn P a := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm, hs, hre, hf1⟩ := h
  obtain ⟨σ, P, l, _, hn, hs2, hr2, hh2, ho, hfl⟩ := hre
  rw [after_after] at hs2 hr2
  have hn12 : NoTtbr ([Rust.Arm.Insn.dsbIshst] ++ l) := noTtbr_append _ l True.intro hn
  exact ⟨σ, _, P, Mmu.steps_trans hs hs2, hr2, noTtbr_ttbr0 _ s0 hn12, grow_others (grow_create pre) ho,
    fun hb f0 => hfl (hf1 hb f0), hh2⟩

theorem live_doneG {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st) : DoneG c σ0 s0 st0 pn st := by
  obtain ⟨σ', s', P, hs, hr, ht, hg, hf, _⟩ := live_doneH h
  exact ⟨σ', s', hs, hr, ht, hg, hf⟩

/-- **Dropping the new memory map**, with what `DoneG` tracks. -/
theorem live_dropG {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {m : Mm.Mm} {r : Unit × Mm.St} (h : Live c σ0 s0 st0 pn m.space st) (hd : Mm.Mm.drop c m st = .ok r) :
    DoneG c σ0 s0 st0 pn r.2 := by
  obtain ⟨st1, a0, l1, l2, pre, hr, hasm1, hs1, hre, hf1⟩ := h
  have hfresh := pre.fresh
  obtain ⟨σ2, P2, l, hasm2, hn2, hs2, hr2, hh2, ho, hfl⟩ := hre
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
  obtain ⟨hasm3, hs3, hr3, _, _, _, _⟩ := Mmu.drop_refines hc hr2 hh2 hnl h2
  rw [after_after] at hs3 hr3
  have hn3 : NoTtbr (([Rust.Arm.Insn.dsbIshst] ++ l) ++ (Mmu.flushAsidIns m.space.asid ++ Mmu.flushAsidIns m.space.asid)) :=
    noTtbr_append _ _ hn12 True.intro
  refine ⟨_, _, Mmu.steps_trans hs1 (Mmu.steps_trans hs2 hs3), hr3, noTtbr_ttbr0 _ s0 hn3,
    grow_destroy (grow_others (grow_create pre) ho) _, fun hb f0 => ?_⟩
  have f := hfl (hf1 hb f0)
  obtain ⟨hf, _, ha⟩ := Mmu.drop_keeps hc ⟨hr2, f.1, f.2⟩ hh2 h2
  exact ⟨hf, ha⟩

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


theorem dne {a b : UInt32} (h : a ≠ b) : ¬(decide (a = b) = true) := fun e => h (of_decide_eq_true e)

theorem mapGet_insert_ne {ν : Type} (lt : UInt32 → UInt32 → Bool) (k j : UInt32) (v : ν) (hj : j ≠ k) :
    ∀ (l : List (UInt32 × ν)), Rust.mapGet j (Rust.mapInsert lt k v l).2 = Rust.mapGet j l
  | [] => by
    show (if decide (k = j) = true then Option.some v else Rust.mapGet j []) = Rust.mapGet j []
    rw [if_neg (dne (Ne.symm hj))]
  | q :: l => by
    show Rust.mapGet j (if decide (q.1 = k) = true then (Option.some q.2, (k, v) :: l)
      else if lt k q.1 = true then (Option.none, (k, v) :: q :: l)
      else ((Rust.mapInsert lt k v l).1, q :: (Rust.mapInsert lt k v l).2)).2 = Rust.mapGet j (q :: l)
    have hkj : ∀ (t : List (UInt32 × ν)), Rust.mapGet j ((k, v) :: t) = Rust.mapGet j t := fun t => by
      show (if decide (k = j) = true then Option.some v else Rust.mapGet j t) = _
      rw [if_neg (dne (Ne.symm hj))]
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e, hkj]
      have eq : q.1 = k := of_decide_eq_true e
      show Rust.mapGet j l = (if decide (q.1 = j) = true then Option.some q.2 else Rust.mapGet j l)
      have hqj : q.1 ≠ j := fun e2 => hj (e2.symm.trans eq)
      rw [if_neg (dne hqj)]
    rw [if_neg e]
    by_cases e2 : lt k q.1 = true
    · rw [if_pos e2, hkj]
    · rw [if_neg e2]
      show (if decide (q.1 = j) = true then Option.some q.2 else Rust.mapGet j (Rust.mapInsert lt k v l).2) =
        (if decide (q.1 = j) = true then Option.some q.2 else Rust.mapGet j l)
      rw [mapGet_insert_ne lt k j v hj l]

theorem occ_insert {ν : Type} (b : UInt64) (lt : UInt32 → UInt32 → Bool) (k : UInt32) (v : UInt64) :
    ∀ (l : List (UInt32 × UInt64)), Rust.mapGet k l = .none →
      occ b (Rust.mapValues (Rust.mapInsert lt k v l).2) = occ b (Rust.mapValues l) + (if v = b then 1 else 0)
  | [], _ => by
    show (if v = b then 1 else 0) + 0 = 0 + (if v = b then 1 else 0)
    omega
  | q :: l, h => by
    have h' : (if decide (q.1 = k) = true then Option.some q.2 else Rust.mapGet k l) = .none := h
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e] at h'
      cases h'
    rw [if_neg e] at h'
    show occ b (Rust.mapValues (if decide (q.1 = k) = true then (Option.some q.2, (k, v) :: l)
      else if lt k q.1 = true then (Option.none, (k, v) :: q :: l)
      else ((Rust.mapInsert lt k v l).1, q :: (Rust.mapInsert lt k v l).2)).2) =
        (if q.2 = b then 1 else 0) + occ b (Rust.mapValues l) + (if v = b then 1 else 0)
    rw [if_neg e]
    by_cases e2 : lt k q.1 = true
    · rw [if_pos e2]
      show (if v = b then 1 else 0) + ((if q.2 = b then 1 else 0) + occ b (Rust.mapValues l)) = _
      omega
    · rw [if_neg e2]
      show (if q.2 = b then 1 else 0) + occ b (Rust.mapValues (Rust.mapInsert lt k v l).2) = _
      rw [occ_insert (ν := ν) b lt k v l h']
      omega

theorem keys_insert (lt : UInt32 → UInt32 → Bool) (k : UInt32) (v : UInt64) :
    ∀ (l : List (UInt32 × UInt64)), Rust.mapGet k l = .none → KeysNodup l → KeysNodup (Rust.mapInsert lt k v l).2
  | [], _, _ => ⟨rfl, True.intro⟩
  | q :: l, h, hk => by
    have h' : (if decide (q.1 = k) = true then Option.some q.2 else Rust.mapGet k l) = .none := h
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e] at h'
      cases h'
    rw [if_neg e] at h'
    show KeysNodup (if decide (q.1 = k) = true then (Option.some q.2, (k, v) :: l)
      else if lt k q.1 = true then (Option.none, (k, v) :: q :: l)
      else ((Rust.mapInsert lt k v l).1, q :: (Rust.mapInsert lt k v l).2)).2
    rw [if_neg e]
    by_cases e2 : lt k q.1 = true
    · rw [if_pos e2]
      exact ⟨h, hk⟩
    · rw [if_neg e2]
      refine ⟨?_, keys_insert lt k v l h' hk.2⟩
      rw [mapGet_insert_ne lt k q.1 v (fun e3 => e (decide_eq_true e3)) l]
      exact hk.1

theorem remove_insert (lt : UInt32 → UInt32 → Bool) (k : UInt32) (v : UInt64) :
    ∀ (l : List (UInt32 × UInt64)), Rust.mapGet k l = .none → (Rust.mapRemove k (Rust.mapInsert lt k v l).2).2 = l
  | [], _ => by
    show (if decide (k = k) = true then ((Option.some v, []) : Option UInt64 × List (UInt32 × UInt64))
      else ((Rust.mapRemove k []).1, (k, v) :: (Rust.mapRemove k []).2)).2 = []
    rw [if_pos (decide_eq_true rfl)]
  | q :: l, h => by
    have h' : (if decide (q.1 = k) = true then Option.some q.2 else Rust.mapGet k l) = .none := h
    by_cases e : decide (q.1 = k) = true
    · rw [if_pos e] at h'
      cases h'
    rw [if_neg e] at h'
    have hrm : ∀ t : List (UInt32 × UInt64), (Rust.mapRemove k ((k, v) :: t)).2 = t := fun t => by
      show (if decide (k = k) = true then ((Option.some v, t) : Option UInt64 × List (UInt32 × UInt64))
        else ((Rust.mapRemove k t).1, (k, v) :: (Rust.mapRemove k t).2)).2 = t
      rw [if_pos (decide_eq_true rfl)]
    show (Rust.mapRemove k (if decide (q.1 = k) = true then (Option.some q.2, (k, v) :: l)
      else if lt k q.1 = true then (Option.none, (k, v) :: q :: l)
      else ((Rust.mapInsert lt k v l).1, q :: (Rust.mapInsert lt k v l).2)).2).2 = q :: l
    rw [if_neg e]
    by_cases e2 : lt k q.1 = true
    · rw [if_pos e2, hrm]
    · rw [if_neg e2]
      show (if decide (q.1 = k) = true then ((Option.some q.2, (Rust.mapInsert lt k v l).2) : Option UInt64 × List (UInt32 × UInt64))
        else ((Rust.mapRemove k (Rust.mapInsert lt k v l).2).1, q :: (Rust.mapRemove k (Rust.mapInsert lt k v l).2).2)).2 = q :: l
      rw [if_neg e, remove_insert lt k v l h']

/-! ## What `spawn` does to the process objects -/

/-- The new process's table entry. -/
def Tins (st0 : Mm.St) (a : UInt64) (pid : UInt32) : List (UInt32 × UInt64) :=
  (Rust.mapInsert (fun (a b : UInt32) => decide (a < b)) pid a st0.TABLE).2

/-- What a run of `spawn` from `st0` did to the process objects (`new`: the
new process's object if its thread was made): the table's keys still
distinct, every count as its entries in the table (one more for `new`'s
thread), no entry gone, `new`'s object was free, every other memory map as
it was or dropped with its object's last reference. -/
def SpFr (st0 : Mm.St) (new : Option UInt64) (st : Mm.St) : Prop :=
  (KeysNodup st0.TABLE → KeysNodup st.TABLE) ∧
  (∀ b, st.Process_strong b + occ b (Rust.mapValues st0.TABLE) =
    st0.Process_strong b + occ b (Rust.mapValues st.TABLE) + (if new = .some b then 1 else 0)) ∧
  (∀ b, occ b (Rust.mapValues st0.TABLE) ≤ occ b (Rust.mapValues st.TABLE)) ∧
  (∀ a, new = .some a → st0.Process_strong a = 0) ∧
  (∀ b, new ≠ .some b → st.Process_mm b = st0.Process_mm b ∨ (st.Process_mm b = .none ∧ st.Process_strong b = 0)) ∧
  (∀ b, st0.Process_strong b ≠ 0 → st.Process_pid b = st0.Process_pid b) ∧
  (KeysNodup st0.TABLE → ∀ k b, Rust.mapGet k st.TABLE = .some b →
    Rust.mapGet k st0.TABLE = .some b ∨ (new = .some b ∧ st.Process_pid b = k)) ∧
  (∀ a, new = .some a → 1 ≤ occ a (Rust.mapValues st.TABLE))

/-- **The end of a run of `spawn`** from `st0`: `SpFr`, and the model's side:
`DoneG`, or the new process's memory map the handle of the new address
space (`Live`). -/
def SpEnd (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (pn : Nat) (st : Mm.St) : Prop :=
  ∃ new, SpFr st0 new st ∧ ((new = .none ∧ DoneG c σ0 s0 st0 pn st) ∨
    ∃ a m, new = .some a ∧ st.Process_mm a = .some m ∧ Live c σ0 s0 st0 pn m.space st)

theorem spEnd_done {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} {st : Mm.St}
    (h : SpEnd c σ0 s0 st0 pn st) : Done c σ0 s0 st := by
  obtain ⟨_, _, ⟨_, hd⟩ | ⟨_, _, _, _, hl⟩⟩ := h
  · exact doneG_done hd
  · exact live_done hl

theorem spFr_same {st0 st : Mm.St} (ht : st.TABLE = st0.TABLE) (hs : st.Process_strong = st0.Process_strong)
    (hm : st.Process_mm = st0.Process_mm) (hp : st.Process_pid = st0.Process_pid) : SpFr st0 .none st := by
  refine ⟨fun k => by rw [ht]; exact k, fun b => ?_, fun b => by rw [ht], fun a e => by cases e,
    fun b _ => Or.inl (by rw [hm]), fun b _ => by rw [hp], fun _ k b e => Or.inl (by rw [← ht]; exact e),
    fun a e => by cases e⟩
  rw [ht, hs]
  rfl

theorem spFr_drop {st0 st : Mm.St} {a : UInt64} {pv : UInt32} (ht : st.TABLE = st0.TABLE)
    (hs : st.Process_strong = st0.Process_strong) (hm : st.Process_mm = Rust.Field.set st0.Process_mm a .none)
    (hp : st.Process_pid = Rust.Field.set st0.Process_pid a pv) (h0 : st0.Process_strong a = 0) : SpFr st0 .none st := by
  refine ⟨fun k => by rw [ht]; exact k, fun b => ?_, fun b => by rw [ht], fun a e => by cases e,
    fun b _ => ?_, fun b hb => by
      have e : b ≠ a := fun e => hb (by rw [e]; exact h0)
      rw [hp, Rust.Field.set_other _ _ e], fun _ k b e => Or.inl (by rw [← ht]; exact e), fun a e => by cases e⟩
  · rw [ht, hs]
    rfl
  · rw [hm, hs]
    by_cases e : b = a
    · rw [e, Rust.Field.set_same]
      exact Or.inr ⟨rfl, h0⟩
    · rw [Rust.Field.set_other _ _ e]
      exact Or.inl rfl

theorem spFr_new {st0 st : Mm.St} {a : UInt64} {pid : UInt32} {m : Mm.Mm} (hf : Rust.mapGet pid st0.TABLE = .none)
    (ht : st.TABLE = Tins st0 a pid) (hs : st.Process_strong = Rust.Field.set st0.Process_strong a 2)
    (hm : st.Process_mm = Rust.Field.set st0.Process_mm a (.some m))
    (hp : st.Process_pid = Rust.Field.set st0.Process_pid a pid) (h0 : st0.Process_strong a = 0) :
    SpFr st0 (.some a) st := by
  have ho : ∀ b, occ b (Rust.mapValues (Tins st0 a pid)) = occ b (Rust.mapValues st0.TABLE) + (if a = b then 1 else 0) :=
    fun b => occ_insert (ν := UInt64) b (fun (a b : UInt32) => decide (a < b)) pid a st0.TABLE hf
  refine ⟨fun k => by rw [ht]; exact keys_insert _ pid a st0.TABLE hf k, fun b => ?_, fun b => ?_, fun a' e => ?_,
    fun b hb => ?_, fun b hb => by
      have e : b ≠ a := fun e => hb (by rw [e]; exact h0)
      rw [hp, Rust.Field.set_other _ _ e], fun _ k b e => by
      rw [ht] at e
      by_cases ek : k = pid
      · rw [ek] at e
        have e2 : Rust.mapGet pid (Tins st0 a pid) = .some a := mapGet_insert _ pid a _
        rw [e2] at e
        injection e with e3
        subst e3
        exact Or.inr ⟨rfl, by rw [hp, Rust.Field.set_same, ek]⟩
      · have e2 : Rust.mapGet k (Tins st0 a pid) = Rust.mapGet k st0.TABLE := mapGet_insert_ne _ pid k a ek _
        rw [e2] at e
        exact Or.inl e, fun a' e => by
      have e' : a = a' := Option.some.inj e
      rw [← e', ht]
      show 1 ≤ occ a (Rust.mapValues (Tins st0 a pid))
      rw [ho a, if_pos rfl]
      omega⟩
  · rw [ht, hs]
    show Rust.Field.set st0.Process_strong a 2 b + _ = _ + occ b (Rust.mapValues (Tins st0 a pid)) + _
    rw [ho b]
    by_cases e : b = a
    · rw [e, Rust.Field.set_same, if_pos rfl, if_pos rfl, h0]
      omega
    · have e1 : ¬(a = b) := fun h => e h.symm
      have e2 : ¬((Option.some a : Option UInt64) = Option.some b) := fun h => e1 (Option.some.inj h)
      rw [Rust.Field.set_other _ _ e, if_neg e1, if_neg e2]
      omega
  · rw [ht]
    show _ ≤ occ b (Rust.mapValues (Tins st0 a pid))
    rw [ho b]
    omega
  · injection e with e
    rw [← e]
    exact h0
  · have e : b ≠ a := fun e => hb (by rw [e])
    rw [hm, Rust.Field.set_other _ _ e]
    exact Or.inl rfl

theorem set_zero {f : Rust.Field Nat} {k : UInt64} (h0 : f k = 0) : Rust.Field.set f k 0 = f := by
  funext y
  show (if y = k then 0 else f y) = f y
  by_cases e : y = k
  · rw [if_pos e, e, h0]
  · rw [if_neg e]

theorem set_set {α : Type} (f : Rust.Field α) (k : UInt64) (x y : α) :
    Rust.Field.set (Rust.Field.set f k x) k y = Rust.Field.set f k y := by
  funext z
  show (if z = k then y else (if z = k then x else f z)) = (if z = k then y else f z)
  by_cases e : z = k
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e, if_neg e]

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

/-- After `Arc::new` of the new process `p`: the run is `DoneG`, and while
`p` holds the memory map it is still a run on the new address space. -/
def SI (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (pn : Nat) (p : UInt64) (st : Mm.St) : Prop :=
  DoneG c σ0 s0 st0 pn st ∧ ∀ m, st.Process_mm p = .some m → Live c σ0 s0 st0 pn m.space st

theorem si_congr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {p : UInt64}
    (h : SI c σ0 s0 st0 pn p st) (e : mmuSt st' = mmuSt st) (em : st'.Process_mm p = st.Process_mm p) :
    SI c σ0 s0 st0 pn p st' :=
  ⟨doneG_congr h.1 e, fun m hm => live_congr (h.2 m (by rw [← em]; exact hm)) e⟩

theorem si_okr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {p : UInt64}
    (h : SI c σ0 s0 st0 pn p st) (ho : ∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OKR σ st st') :
    SI c σ0 s0 st0 pn p st' ∧ Kept st' = Kept st ∧ st'.Process_pid = st.Process_pid := by
  obtain ⟨σ, s, _, hr, _⟩ := h.1
  have o := ho σ s hr
  refine ⟨⟨doneG_ok h.1 (fun σ' s' hr' => (ho σ' s' hr').ok), fun m hm => ?_⟩, ?_, o.pid⟩
  · rw [o.ok.mm] at hm
    exact live_ok (h.2 m hm) (fun σ' s' hr' => (ho σ' s' hr').ok)
  · show (st'.bufs.addr, st'.TABLE, st'.Process_strong, st'.Process_mm, st'.Process_pid) =
      (st.bufs.addr, st.TABLE, st.Process_strong, st.Process_mm, st.Process_pid)
    rw [o.ok.bufs, o.ok.table, o.ok.strong, o.ok.mm, o.ok.pid]

theorem si_kOnly {α : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {p : UInt64}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (h : SI c σ0 s0 st0 pn p st) (hf : KOnlyR c f)
    (e : f st = .ok r) : SI c σ0 s0 st0 pn p r.2 ∧ Kept r.2 = Kept st ∧ r.2.Process_pid = st.Process_pid :=
  si_okr h (fun σ s hr => hf σ s st r hr e)

theorem si_kOnlyM {α β : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {p : UInt64}
    {f : Mm.St → Rust.Out (α × β × Mm.St)} {r : α × β × Mm.St} (h : SI c σ0 s0 st0 pn p st) (hf : KOnlyRM c f)
    (e : f st = .ok r) : SI c σ0 s0 st0 pn p r.2.2 ∧ Kept r.2.2 = Kept st ∧ r.2.2.Process_pid = st.Process_pid :=
  si_okr h (fun σ s hr => hf σ s st r hr e)

/-- **Dropping a reference to the new process**: at the last one its memory
map, if it still holds it, is dropped (`live_dropG`); the run stays `SI`,
the table, the pids and every other object's count are kept, the
object's count goes down by one and its memory map goes at the last one. -/
theorem si_dropArc {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {p : UInt64} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St}
    (h : SI c σ0 s0 st0 pn p st) (hfd : ∀ x, KOnlyR c (drop_FdTable x)) (hd : Mm.Process.dropArc c drop_FdTable p st = .ok r) :
    SI c σ0 s0 st0 pn p r.2 ∧ r.2.TABLE = st.TABLE ∧ (∀ y, y ≠ p → r.2.Process_strong y = st.Process_strong y) ∧
      r.2.Process_pid = st.Process_pid ∧
      r.2.Process_strong = Rust.Field.set st.Process_strong p (st.Process_strong p - 1) ∧
      r.2.Process_mm = (if st.Process_strong p = 1 then Rust.Field.set st.Process_mm p .none else st.Process_mm) := by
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
    -- After the memory map's drop: `DoneG`, no memory map at `p`, the rest kept.
    have k0 : DoneG c σ0 s0 st0 pn r0.2 ∧ r0.2.Process_mm = Rust.Field.set st.Process_mm p .none ∧ r0.2.TABLE = st.TABLE ∧
        r0.2.Process_strong = st.Process_strong ∧ r0.2.Process_pid = st.Process_pid ∧ r0.2.Process_files = st.Process_files := by
      cases hm : st.Process_mm p with
      | none =>
        rw [hm] at h0'
        cases h0'
        exact ⟨doneG_congr h.1 rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some m =>
        rw [hm] at h0'
        have hl := live_congr (st' := { st with Process_mm := Rust.Field.set st.Process_mm p .none }) (h.2 m hm) rfl
        obtain ⟨m3, e3⟩ := mmDrop_state h0'
        refine ⟨live_dropG hc hl h0', ?_, ?_, ?_, ?_, ?_⟩
        · rw [e3]
          rfl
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
    obtain ⟨σ, s, hs, hr, _⟩ := kd2
    have o := hfd (st.Process_files p) σ s r0.2 r1 hr (by rw [← kf]; exact h1')
    have hmm : r1.2.Process_mm = Rust.Field.set st.Process_mm p .none := by rw [o.ok.mm, kn]
    refine ⟨⟨?_, fun m hm => ?_⟩, ?_, fun y hy => ?_, ?_, ?_, ?_⟩
    · exact doneG_congr (doneG_ok kd (fun σ' s' hr' => (hfd (st.Process_files p) σ' s' r0.2 r1 hr' (by rw [← kf]; exact h1')).ok)) rfl
    · have hm' : r1.2.Process_mm p = .some m := hm
      rw [hmm, Rust.Field.set_same] at hm'
      cases hm'
    · show r1.2.TABLE = st.TABLE
      rw [o.ok.table, kt]
    · show (if y = p then 0 else r1.2.Process_strong y) = st.Process_strong y
      rw [if_neg hy, o.ok.strong, ks]
    · show r1.2.Process_pid = st.Process_pid
      rw [o.pid, kp]
    · show Rust.Field.set r1.2.Process_strong p 0 = _
      rw [o.ok.strong, ks, h1]
    · show r1.2.Process_mm = _
      rw [if_pos h1, hmm]
  · rw [if_neg h1] at hd
    cases hd
    refine ⟨si_congr h rfl rfl, rfl, fun y hy => ?_, rfl, rfl, ?_⟩
    · show (if y = p then st.Process_strong p - 1 else st.Process_strong y) = st.Process_strong y
      rw [if_neg hy]
    · rw [if_neg h1]

/-! ## Combinators whose closures keep a property of the state -/

theorem sp_anyM_inv {α : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (Bool × Mm.St)}
    (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (l : List α) : ∀ (s : Mm.St) (r : Bool × Mm.St), P s →
      Rust.anyM f l s = .ok r → P r.2 := by
  induction l with
  | nil =>
    intro s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro s r hs h
    obtain ⟨q, hq, h⟩ := Rust.bind_eq_ok h
    have k := hf a s q hs hq
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact k
    · exact ih q.2 r k h

theorem sp_filterCountM_inv {α : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (Bool × Mm.St)}
    (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (l : List α) : ∀ (s : Mm.St) (r : UInt64 × Mm.St), P s →
      Rust.filterCountM f l s = .ok r → P r.2 := by
  induction l with
  | nil =>
    intro s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro s r hs h
    obtain ⟨q, hq, h⟩ := Rust.bind_eq_ok h
    obtain ⟨q2, hq2, h⟩ := Rust.bind_eq_ok h
    cases h
    exact ih q.2 q2 (hf a s q hs hq) hq2

theorem sp_mapOrM_inv {α β : Type} {P : Mm.St → Prop} {d : β} {f : α → Mm.St → Rust.Out (β × Mm.St)} {o : Option α}
    {s : Mm.St} {r : β × Mm.St} (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (hs : P s)
    (h : Rust.mapOrM d f o s = .ok r) : P r.2 := by
  cases o with
  | none =>
    cases h
    exact hs
  | some a => exact hf a s r hs h

theorem sp_mapOptM_inv {α β : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (β × Mm.St)} {o : Option α}
    {s : Mm.St} {r : Option β × Mm.St} (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (hs : P s)
    (h : Rust.mapOptM f o s = .ok r) : P r.2 := by
  cases o with
  | none =>
    cases h
    exact hs
  | some a =>
    obtain ⟨q, hq, h⟩ := Rust.bind_eq_ok h
    cases h
    exact hf a s q hs hq

theorem si_list_drop {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} {st : Mm.St} {p : UInt64} {l : List UInt64} {r : Unit × Mm.St} (h : SI c σ0 s0 st0 pn p st)
    (hd : Rust.dropListM drop_File l st = .ok r) (hf : ∀ a0, KOnlyR c (drop_File a0)) :
    SI c σ0 s0 st0 pn p r.2 ∧ Kept r.2 = Kept st ∧ r.2.Process_pid = st.Process_pid := by
  refine dropListM_inv (P := fun x => SI c σ0 s0 st0 pn p x ∧ Kept x = Kept st ∧ x.Process_pid = st.Process_pid)
    (fun a x q hx hq => ?_) l st r ⟨h, rfl, rfl⟩ hd
  obtain ⟨k1, k2, k3⟩ := si_kOnly (f := drop_File a) hx.1 (hf a) hq
  exact ⟨k1, k2.trans hx.2.1, k3.trans hx.2.2⟩

theorem kept_table {a b : Mm.St} (h : Kept a = Kept b) : a.TABLE = b.TABLE :=
  congrArg (fun k : KeptT => k.2.1) h
theorem kept_strong {a b : Mm.St} (h : Kept a = Kept b) : a.Process_strong = b.Process_strong :=
  congrArg (fun k : KeptT => k.2.2.1) h
theorem kept_mm {a b : Mm.St} (h : Kept a = Kept b) : a.Process_mm = b.Process_mm :=
  congrArg (fun k : KeptT => k.2.2.2.1) h
theorem kept_pid {a b : Mm.St} (h : Kept a = Kept b) : a.Process_pid = b.Process_pid :=
  congrArg (fun k : KeptT => k.2.2.2.2) h
theorem kept_bufs {a b : Mm.St} (h : Kept a = Kept b) : a.bufs.addr = b.bufs.addr :=
  congrArg (fun k : KeptT => k.1) h

theorem arc_new_spec {n : Rust.Field Nat} {o : Rust.Objs} {a : UInt64 × Rust.Field Nat × Rust.Objs}
    (h : Rust.Arc.new n o = .ok a) : n a.1 = 0 ∧ a.2.1 = Rust.Field.set n a.1 1 := by
  unfold Rust.Arc.new at h
  by_cases e : (o.addr o.n).toNat = 0 ∨ n (o.addr o.n) ≠ 0
  · rw [if_pos e] at h
    cases h
  · rw [if_neg e] at h
    cases h
    refine ⟨?_, rfl⟩
    by_cases e2 : n (o.addr o.n) = 0
    · exact e2
    · exact absurd (Or.inr e2) e

theorem arc_clone_spec {n n' : Rust.Field Nat} {p : UInt64} (h : Rust.Arc.clone n p = .ok n') :
    n' = Rust.Field.set n p (n p + 1) ∧ n p ≠ 0 := by
  unfold Rust.Arc.clone at h
  by_cases e : n p = 0
  · rw [if_pos e] at h
    cases h
  rw [if_neg e] at h
  by_cases e2 : 2 ^ 63 - 1 < n p
  · rw [if_pos e2] at h
    cases h
  rw [if_neg e2] at h
  cases h
  exact ⟨rfl, e⟩

/-- The new process `p`'s run, with the table, the counts and the pids fixed. -/
def Fx (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (pn : Nat) (p : UInt64) (T : List (UInt32 × UInt64))
    (S : Rust.Field Nat) (Q : Rust.Field UInt32) (M : Rust.Field (Option Mm.Mm)) (x : Mm.St) : Prop :=
  SI c σ0 s0 st0 pn p x ∧ x.TABLE = T ∧ x.Process_strong = S ∧ x.Process_pid = Q ∧ x.Process_mm = M

theorem fx_kOnly {α : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} {p : UInt64}
    {T : List (UInt32 × UInt64)} {S : Rust.Field Nat} {Q : Rust.Field UInt32} {M : Rust.Field (Option Mm.Mm)} {x : Mm.St}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (h : Fx c σ0 s0 st0 pn p T S Q M x) (hf : KOnlyR c f)
    (e : f x = .ok r) : Fx c σ0 s0 st0 pn p T S Q M r.2 := by
  obtain ⟨k, ek, ep⟩ := si_kOnly h.1 hf e
  exact ⟨k, (kept_table ek).trans h.2.1, (kept_strong ek).trans h.2.2.1, ep.trans h.2.2.2.1, (kept_mm ek).trans h.2.2.2.2⟩

theorem live_okr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    (h : Live c σ0 s0 st0 pn a st) (ho : ∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OKR σ st st') :
    Live c σ0 s0 st0 pn a st' ∧ Kept st' = Kept st ∧ st'.Process_pid = st.Process_pid := by
  obtain ⟨σ, s, _, hr⟩ := live_done h
  have o := ho σ s hr
  refine ⟨live_ok h (fun σ' s' hr' => (ho σ' s' hr').ok), ?_, o.pid⟩
  show (st'.bufs.addr, st'.TABLE, st'.Process_strong, st'.Process_mm, st'.Process_pid) =
    (st.bufs.addr, st.TABLE, st.Process_strong, st.Process_mm, st.Process_pid)
  rw [o.ok.bufs, o.ok.table, o.ok.strong, o.ok.mm, o.ok.pid]

theorem live_kOnly' {α : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat} {a : Mmu.AddressSpace}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (h : Live c σ0 s0 st0 pn a st) (hf : KOnlyR c f)
    (e : f st = .ok r) : Live c σ0 s0 st0 pn a r.2 ∧ Kept r.2 = Kept st ∧ r.2.Process_pid = st.Process_pid :=
  live_okr h (fun σ s hr => hf σ s st r hr e)

theorem live_kOnlyM' {α β : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {a : Mmu.AddressSpace} {f : Mm.St → Rust.Out (α × β × Mm.St)} {r : α × β × Mm.St} (h : Live c σ0 s0 st0 pn a st)
    (hf : KOnlyRM c f) (e : f st = .ok r) : Live c σ0 s0 st0 pn a r.2.2 ∧ Kept r.2.2 = Kept st ∧ r.2.2.Process_pid = st.Process_pid :=
  live_okr h (fun σ s hr => hf σ s st r hr e)

theorem new_kept {c : Mm.Ctx} {st st' : Mm.St} {r : Rust.Result Mm.Mm Mm.Errno} (h : Mm.Mm.new c st = .ok (r, st')) :
    Kept st' = Kept st := by
  unfold Mm.Mm.new at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  rcases res_ok h with ⟨x, _, h⟩ | ⟨e, _, h⟩
  · cases h
    rfl
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    cases h
    rfl

theorem bufsK_kept {σ : Sys} {x y : Mm.St} (e : Kept x = Kept y) (h : BufsK σ y.bufs) : BufsK σ x.bufs :=
  bufsK_addr (kept_bufs e) h

/-! ## A process id not in use -/

/-- A bounded search. -/
theorem bsearch {P : Nat → Prop} (d : ∀ i, P i ∨ ¬P i) : ∀ n, (∃ i, i ≤ n ∧ P i) ∨ (∀ i, i ≤ n → ¬P i) := by
  intro n
  induction n with
  | zero =>
    rcases d 0 with h | h
    · exact Or.inl ⟨0, Nat.le_refl 0, h⟩
    · exact Or.inr (fun i hi => by
        have e : i = 0 := by omega
        rw [e]
        exact h)
  | succ n ih =>
    rcases ih with ⟨i, hi, h⟩ | ih
    · exact Or.inl ⟨i, Nat.le_succ_of_le hi, h⟩
    · rcases d (n + 1) with h | h
      · exact Or.inl ⟨n + 1, Nat.le_refl _, h⟩
      · exact Or.inr (fun i hi => by
          by_cases e : i = n + 1
          · rw [e]
            exact h
          · exact ih i (by omega))

/-- Pigeonhole: `n + 1` numbers below `n` repeat. -/
theorem pigeon : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) → ∃ i j, i ≤ n ∧ j ≤ n ∧ i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ n ih =>
    intro f hf
    have d : ∀ i, f i = f (n + 1) ∨ ¬f i = f (n + 1) := fun i =>
      if e : f i = f (n + 1) then Or.inl e else Or.inr e
    rcases bsearch (P := fun i => f i = f (n + 1)) d n with ⟨i, hi, e⟩ | hk'
    · exact ⟨i, n + 1, Nat.le_succ_of_le hi, Nat.le_refl _, by omega, e⟩
    · have hkn : f (n + 1) < n + 1 := hf (n + 1) (Nat.le_refl _)
      obtain ⟨i, j, hi, hj, hij, e⟩ := ih (fun i => if f i = n then f (n + 1) else f i) (fun i hi => by
        have h1 : f i < n + 1 := hf i (Nat.le_succ_of_le hi)
        show (if f i = n then f (n + 1) else f i) < n
        by_cases e : f i = n
        · rw [if_pos e]
          have h2 : f (n + 1) ≠ n := fun e2 => hk' i hi (by rw [e, e2])
          omega
        · rw [if_neg e]
          omega)
      refine ⟨i, j, Nat.le_succ_of_le hi, Nat.le_succ_of_le hj, hij, ?_⟩
      have e' : (if f i = n then f (n + 1) else f i) = (if f j = n then f (n + 1) else f j) := e
      by_cases ei : f i = n
      · by_cases ej : f j = n
        · rw [ei, ej]
        · rw [if_pos ei, if_neg ej] at e'
          exact absurd e'.symm (hk' j hj)
      · by_cases ej : f j = n
        · rw [if_neg ei, if_pos ej] at e'
          exact absurd e' (hk' i hi)
        · rw [if_neg ei, if_neg ej] at e'
          exact e'

/-- A system in `Inv` has a process id not in use (live ones have distinct
ASIDs below 256). -/
theorem free_pn {σ : Sys} (hi : Inv σ) : ∃ pn, σ.procs pn = .none := by
  have d : ∀ i, σ.procs i = .none ∨ ¬σ.procs i = .none := by
    intro i
    cases σ.procs i with
    | none => exact Or.inl rfl
    | some P => exact Or.inr (fun h => by cases h)
  rcases bsearch (P := fun i => σ.procs i = .none) d 256 with ⟨i, _, h⟩ | h
  · exact ⟨i, h⟩
  · have hs : ∀ pn, pn ≤ 256 → ∃ P, σ.procs pn = .some P := fun pn hpn => by
      cases e : σ.procs pn with
      | none => exact absurd e (h pn hpn)
      | some P => exact ⟨P, rfl⟩
    let f : Nat → Nat := fun i => match σ.procs i with
      | .some P => P.asid
      | .none => 0
    have hf : ∀ (i : Nat) (P : Proc), σ.procs i = .some P → f i = P.asid := fun i P e => by
      show (match σ.procs i with | .some P => P.asid | .none => 0) = _
      rw [e]
    obtain ⟨i, j, hi', hj', hij, e⟩ := pigeon 256 f (fun i hi2 => by
      obtain ⟨P, hP⟩ := hs i hi2
      rw [hf i P hP]
      exact (hi.procs i P hP).asid_lt)
    obtain ⟨P, hP⟩ := hs i hi'
    obtain ⟨Q, hQ⟩ := hs j hj'
    rw [hf i P hP, hf j Q hQ] at e
    exact absurd (hi.asid_inj i j P Q hP hQ e) hij

/-! ## `spawn`, join point by join point -/

/-- `alloc_pid` (`process.rs:243-254`): a run is `OKR` in the related system,
and the pid it returns is not a key of the table it was given (its loop
ends on one that `!t.contains_key(&pid)`). -/
def AllocOkR (c : Mm.Ctx) (alloc_pid : List (UInt32 × UInt64) → Mm.St → Rust.Out (UInt32 × Mm.St)) : Prop :=
  ∀ σ s t st r, Mmu.Rel c.mmu σ (mmuSt st) s → alloc_pid t st = .ok r → OKR σ st r.2 ∧ Rust.mapGet r.1 t = .none

/-- After the new process `A` is in the table `T`: its count `k` and its
memory map `mm` over `st0`'s. -/
def FB (st0 : Mm.St) (A : UInt64) (k : Nat) (mm : Mm.Mm) (T : List (UInt32 × UInt64)) (pv : UInt32) (x : Mm.St) : Prop :=
  x.TABLE = T ∧ x.Process_strong = Rust.Field.set st0.Process_strong A k ∧
    x.Process_mm = Rust.Field.set st0.Process_mm A (.some mm) ∧ x.Process_pid = Rust.Field.set st0.Process_pid A pv

theorem fb_kept {st0 : Mm.St} {A : UInt64} {k : Nat} {mm : Mm.Mm} {T : List (UInt32 × UInt64)} {pv : UInt32} {x y : Mm.St}
    (h : FB st0 A k mm T pv x) (e : Kept y = Kept x) : FB st0 A k mm T pv y :=
  ⟨(kept_table e).trans h.1, (kept_strong e).trans h.2.1, (kept_mm e).trans h.2.2.1, (kept_pid e).trans h.2.2.2⟩

/-- Before `Arc::new`: the table and the memory maps as at the start, the
counts with the parent's clone. -/
def po : Option UInt64 → List UInt64
  | .some b => [b]
  | .none => []

def PA (st0 : Mm.St) (parent : Option UInt64) (x : Mm.St) : Prop :=
  x.TABLE = st0.TABLE ∧ x.Process_mm = st0.Process_mm ∧
    x.Process_strong = (fun y => st0.Process_strong y + occ y (po parent)) ∧ x.Process_pid = st0.Process_pid

theorem pa_kept {st0 : Mm.St} {parent : Option UInt64} {x y : Mm.St} (h : PA st0 parent x) (e : Kept y = Kept x) :
    PA st0 parent y :=
  ⟨(kept_table e).trans h.1, (kept_mm e).trans h.2.1, (kept_strong e).trans h.2.2.1, (kept_pid e).trans h.2.2.2⟩

theorem po_none (S : Rust.Field Nat) : (fun y => S y + occ y (po .none)) = S := by
  funext y
  rfl

/-- The parent's clone dropped (`drop(parent)`). -/
def dropPar (parent : Option UInt64) (f : Rust.Field Nat) : Rust.Field Nat :=
  match parent with
  | .some b => Rust.Field.set f b (f b - 1)
  | .none => f

theorem dropPar_new (S0 : Rust.Field Nat) (A : UInt64) (parent : Option UInt64) (v : Nat)
    (hp : ∀ b, parent = .some b → b ≠ A) :
    dropPar parent (Rust.Field.set (fun y => S0 y + occ y (po parent)) A v) = Rust.Field.set S0 A v := by
  funext y
  cases hpa : parent with
  | none =>
    show (if y = A then v else S0 y + 0) = (if y = A then v else S0 y)
    rfl
  | some b =>
    have hb := hp b hpa
    show (if y = b then (if b = A then v else S0 b + occ b [b]) - 1
      else (if y = A then v else S0 y + occ y [b])) = (if y = A then v else S0 y)
    by_cases e : y = b
    · rw [if_pos e, if_neg hb, e, if_neg hb]
      show S0 b + ((if b = b then 1 else 0) + 0) - 1 = S0 b
      rw [if_pos rfl]
      omega
    · rw [if_neg e]
      by_cases e2 : y = A
      · rw [if_pos e2, if_pos e2]
      · rw [if_neg e2, if_neg e2]
        show S0 y + ((if b = y then 1 else 0) + 0) = S0 y
        rw [if_neg (Ne.symm e)]
        omega

theorem dropPar_old (S0 : Rust.Field Nat) (parent : Option UInt64) :
    dropPar parent (fun y => S0 y + occ y (po parent)) = S0 := by
  funext y
  cases hpa : parent with
  | none => rfl
  | some b =>
    show (if y = b then S0 b + occ b [b] - 1 else S0 y + occ y [b]) = S0 y
    by_cases e : y = b
    · rw [if_pos e, e]
      show S0 b + ((if b = b then 1 else 0) + 0) - 1 = S0 b
      rw [if_pos rfl]
      omega
    · rw [if_neg e]
      show S0 y + ((if b = y then 1 else 0) + 0) = S0 y
      rw [if_neg (Ne.symm e)]
      omega

/-- Dropping the parent's clone (not its last reference). -/
theorem dropOpt_parent {c : Mm.Ctx} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {parent : Option UInt64}
    {x : Mm.St} {q : Unit × Mm.St} (hc2 : ∀ b, parent = .some b → 2 ≤ x.Process_strong b)
    (hq : Rust.dropOptM (Mm.Process.dropArc c drop_FdTable) parent x = .ok q) :
    q.2 = { x with Process_strong := dropPar parent x.Process_strong } := by
  cases hpa : parent with
  | none =>
    rw [hpa] at hq
    cases hq
    rfl
  | some b =>
    rw [hpa] at hq
    rw [dropArc_big (hc2 b hpa) hq]
    rfl

/-- An opaque function after a `DoneG` run: `DoneG`, and what `Kept` keeps. -/
theorem doneG_kOnlyK {α : Type} {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat} {st : Mm.St}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (h : DoneG c σ0 s0 st0 pn st) (hf : KOnlyR c f)
    (e : f st = .ok r) : DoneG c σ0 s0 st0 pn r.2 ∧ Kept r.2 = Kept st := by
  refine ⟨doneG_kOnly h hf e, ?_⟩
  obtain ⟨σ, s, _, hr, _⟩ := h
  have o := hf σ s st r hr e
  show (r.2.bufs.addr, r.2.TABLE, r.2.Process_strong, r.2.Process_mm, r.2.Process_pid) =
    (st.bufs.addr, st.TABLE, st.Process_strong, st.Process_mm, st.Process_pid)
  rw [o.ok.bufs, o.ok.table, o.ok.strong, o.ok.mm, o.ok.pid]

theorem live_dropG_kept {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {pn : Nat}
    {m : Mm.Mm} {r : Unit × Mm.St} (h : Live c σ0 s0 st0 pn m.space st) (hd : Mm.Mm.drop c m st = .ok r) :
    DoneG c σ0 s0 st0 pn r.2 ∧ Kept r.2 = Kept st := by
  refine ⟨live_dropG hc h hd, ?_⟩
  obtain ⟨m3, e3⟩ := mmDrop_state hd
  rw [e3]
  rfl

section

variable {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 : Mm.St} {pn : Nat}
  {drop_SpawnOptions : Mm.SpawnOptions → Mm.St → Rust.Out (Unit × Mm.St)}
  {clone_FdTable : Mm.FdTable → Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
  {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
  {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
  {alloc_pid : List (UInt32 × UInt64) → Mm.St → Rust.Out (UInt32 × Mm.St)}
  {Process_killed : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
  {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
  {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
  {FdTable_clear : Mm.FdTable → Mm.St → Rust.Out (List UInt64 × Mm.FdTable × Mm.St)}
  {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
  {builder_stack_size : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
  {builder_name : Nat → List UInt8 → Mm.St → Rust.Out (Nat × Mm.St)}
  {builder_new : Mm.St → Rust.Out (Nat × Mm.St)}
  {builder_cpu : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
  {Builder_spawn_process_main : Nat → UInt64 → Mm.TrapFrame → Mm.St → Rust.Out (Rust.Result Nat Unit × Mm.St)}
  {join_handle_thread : Nat → Mm.St → Rust.Out (Nat × Mm.St)}
  {set_session : UInt32 → Mm.St → Rust.Out (Unit × Mm.St)}
  {FdTable_new : Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
  {Output_file : Mm.Output → Mm.St → Rust.Out (UInt64 × Mm.St)}
  {FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St → Rust.Out (Rust.Result (Option UInt64) Mm.Errno × Mm.FdTable × Mm.St)}
  {File_console : Mm.St → Rust.Out (UInt64 × Mm.St)}
  {resolve_program : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8 × UInt64) Mm.Errno × Mm.St)}
  {Inode_with_data : UInt64 → Mm.St → Rust.Out (Rust.Result Rust.Slice Mm.Errno × Mm.St)}
  {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
  {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt16 Mm.Errno × Mm.St)}
  {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
  {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
  (hdrop_SpawnOptions : ∀ a0, KOnlyR c (drop_SpawnOptions a0))
  (hclone_FdTable : ∀ a0, KOnlyR c (clone_FdTable a0))
  (hdrop_FdTable : ∀ a0, KOnlyR c (drop_FdTable a0))
  (hProcess_parent : ∀ a0, KOnlyR c (Process_parent a0))
  (halloc_pid : AllocOkR c alloc_pid)
  (hProcess_killed : ∀ a0, KOnlyR c (Process_killed a0))
  (hProcess_pgid : ∀ a0, KOnlyR c (Process_pgid a0))
  (hProcess_status : ∀ a0, KOnlyR c (Process_status a0))
  (hFdTable_clear : ∀ a0, KOnlyRM c (FdTable_clear a0))
  (hdrop_File : ∀ a0, KOnlyR c (drop_File a0))
  (hbuilder_stack_size : ∀ a0 a1, KOnlyR c (builder_stack_size a0 a1))
  (hbuilder_name : ∀ a0 a1, KOnlyR c (builder_name a0 a1))
  (hbuilder_new : KOnlyR c builder_new)
  (hbuilder_cpu : ∀ a0 a1, KOnlyR c (builder_cpu a0 a1))
  (hBuilder_spawn_process_main : ∀ a0 a1 a2, KOnlyR c (Builder_spawn_process_main a0 a1 a2))
  (hjoin_handle_thread : ∀ a0, KOnlyR c (join_handle_thread a0))
  (hset_session : ∀ a0, KOnlyR c (set_session a0))
  (hFdTable_new : KOnlyR c FdTable_new)
  (hOutput_file : ∀ a0, KOnlyR c (Output_file a0))
  (hFdTable_set : ∀ a0 a1 a2, KOnlyRM c (FdTable_set a0 a1 a2))
  (hFile_console : KOnlyR c File_console)
  (hresolve_program : ∀ a0 a1, KOnlyR c (resolve_program a0 a1))
  (hInode_with_data : ∀ a0, KOnlyR c (Inode_with_data a0))
  (hdrop_Inode : ∀ a0, KOnlyR c (drop_Inode a0))
  (h16 : PureB u16_at) (h64 : PureB u64_at) (h32 : PureB u32_at)

include hc hdrop_SpawnOptions hdrop_FdTable

theorem spawn_j8 {opts : Mm.SpawnOptions} {p : UInt64} {x : Rust.Result UInt32 Mm.Errno} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} {pid : UInt32} {mm : Mm.Mm} {k : Nat} {T : List (UInt32 × UInt64)}
    (h : SI c σ0 s0 st0 pn p st) (h0 : st0.Process_strong p = 0) (hfr : Rust.mapGet pid st0.TABLE = .none)
    (hF : FB st0 p k mm T pid st) (hk : (k = 3 ∧ T = Tins st0 p pid) ∨ (k = 1 ∧ T = st0.TABLE))
    (hd : Mm.spawn.j_8 c drop_SpawnOptions drop_FdTable opts p x st = .ok r) : SpEnd c σ0 s0 st0 pn r.2 := by
  unfold Mm.spawn.j_8 at hd
  obtain ⟨r1, h1, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨r2, h2, hd⟩ := Rust.bind_eq_ok hd
  cases hd
  obtain ⟨k1, t1, _, p1, s1, m1⟩ := si_dropArc hc h hdrop_FdTable h1
  obtain ⟨k2, e2, _⟩ := si_kOnly (f := drop_SpawnOptions opts) k1 (hdrop_SpawnOptions opts) h2
  have ht : r2.2.TABLE = T := (kept_table e2).trans (t1.trans hF.1)
  have hp : r2.2.Process_pid = Rust.Field.set st0.Process_pid p pid := (kept_pid e2).trans (p1.trans hF.2.2.2)
  have hs := (kept_strong e2).trans s1
  have hm := (kept_mm e2).trans m1
  rw [hF.2.1, Rust.Field.set_same, set_set] at hs
  rw [hF.2.1, Rust.Field.set_same, hF.2.2.1] at hm
  rcases hk with ⟨ek, eT⟩ | ⟨ek, eT⟩
  · subst ek
    rw [if_neg (by decide : ¬((3 : Nat) = 1))] at hm
    have hmp : r2.2.Process_mm p = .some mm := by rw [hm, Rust.Field.set_same]
    exact ⟨.some p, spFr_new hfr (ht.trans eT) hs hm hp h0, Or.inr ⟨p, mm, rfl, hmp, k2.2 mm hmp⟩⟩
  · subst ek
    rw [if_pos rfl, set_set] at hm
    have hs' : r2.2.Process_strong = st0.Process_strong := by
      rw [hs]
      show Rust.Field.set st0.Process_strong p 0 = _
      rw [set_zero h0]
    exact ⟨.none, spFr_drop (ht.trans eT) hs' hm hp h0, Or.inl ⟨rfl, k2.1⟩⟩

theorem spawn_j10 {opts : Mm.SpawnOptions} {p : UInt64} {x : Rust.Result UInt32 Mm.Errno} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} {pid : UInt32} {mm : Mm.Mm} {k : Nat} {T : List (UInt32 × UInt64)}
    (h : SI c σ0 s0 st0 pn p st) (h0 : st0.Process_strong p = 0) (hfr : Rust.mapGet pid st0.TABLE = .none)
    (hF : FB st0 p k mm T pid st) (hk : (k = 3 ∧ T = Tins st0 p pid) ∨ (k = 1 ∧ T = st0.TABLE))
    (hd : Mm.spawn.j_10 c drop_SpawnOptions drop_FdTable opts p x st = .ok r) : SpEnd c σ0 s0 st0 pn r.2 :=
  spawn_j8 hc hdrop_SpawnOptions hdrop_FdTable h h0 hfr hF hk hd

include hFdTable_clear hdrop_File hjoin_handle_thread

/-- After `Builder::spawn`: its `Ok` makes the thread (count 3: the table,
the thread, `p`), its `Err` dropped the closure's (count 2). -/
theorem spawn_j7 {opts : Mm.SpawnOptions} {p : UInt64} {pid : UInt32} {x : Rust.Result Nat Unit} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} {mm : Mm.Mm} (h : SI c σ0 s0 st0 pn p st)
    (h0 : st0.Process_strong p = 0) (hfr : Rust.mapGet pid st0.TABLE = .none)
    (hF : FB st0 p (match x with | .ok _ => 3 | .err _ => 2) mm (Tins st0 p pid) pid st)
    (hd : Mm.spawn.j_7 c drop_SpawnOptions drop_FdTable FdTable_clear drop_File join_handle_thread opts p pid x st = .ok r) :
    SpEnd c σ0 s0 st0 pn r.2 := by
  have hT : Rust.mapGet pid st.TABLE = .some p := by rw [hF.1]; exact mapGet_insert _ pid p _
  unfold Mm.spawn.j_7 at hd
  rcases res_ok hd with ⟨h1, ex, hd⟩ | ⟨e, ex, hd⟩
  · subst ex
    rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · obtain ⟨t, ht, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k, ek, _⟩ := si_kOnly (f := join_handle_thread h1) h (hjoin_handle_thread h1) ht
      have k' : SI c σ0 s0 st0 pn p { t.2 with Process_thread := Rust.Field.set t.2.Process_thread p (Option.some t.1) } :=
        si_congr k rfl rfl
      exact spawn_j8 hc hdrop_SpawnOptions hdrop_FdTable k' h0 hfr (fb_kept hF ek) (Or.inl ⟨rfl, rfl⟩) hd
    · exact spawn_j8 hc hdrop_SpawnOptions hdrop_FdTable h h0 hfr hF (Or.inl ⟨rfl, rfl⟩) hd
  · subst ex
    have eg : (Rust.mapRemove pid st.TABLE).1 = .some p := (mapRemove_fst pid st.TABLE).trans hT
    have er : (Rust.mapRemove pid st.TABLE).2 = st0.TABLE := by
      rw [hF.1]
      exact remove_insert _ pid p st0.TABLE hfr
    have k0 : SI c σ0 s0 st0 pn p { st with TABLE := (Rust.mapRemove pid st.TABLE).2 } := si_congr h rfl rfl
    rcases opt_ok hd with ⟨p2, hp2, hd⟩ | ⟨hn, hd⟩
    · have e2 : p2 = p := by
        have : (Rust.mapRemove pid st.TABLE).1 = .some p2 := hp2
        rw [eg] at this
        injection this with e3
        exact e3.symm
      subst e2
      obtain ⟨t, ht, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k1, e1, _⟩ := si_kOnlyM (f := FdTable_clear _) k0 (hFdTable_clear _) ht
      obtain ⟨t2, ht2, hd⟩ := Rust.bind_eq_ok hd
      have k1' : SI c σ0 s0 st0 pn p2 { t.2.2 with Process_files := Rust.Field.set t.2.2.Process_files p2 t.2.1 } :=
        si_congr k1 rfl rfl
      obtain ⟨k2, e2', _⟩ := si_list_drop k1' ht2 hdrop_File
      obtain ⟨t3, ht3, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k3, t3e, _, p3, s3, m3⟩ := si_dropArc hc k2 hdrop_FdTable ht3
      have f0 : FB st0 p2 2 mm st0.TABLE pid { st with TABLE := (Rust.mapRemove pid st.TABLE).2 } :=
        ⟨er, hF.2.1, hF.2.2.1, hF.2.2.2⟩
      have f1 : FB st0 p2 2 mm st0.TABLE pid t.2.2 := fb_kept f0 e1
      have f2 : FB st0 p2 2 mm st0.TABLE pid t2.2 := fb_kept f1 e2'
      have hs3 := s3
      rw [f2.2.1, Rust.Field.set_same, set_set] at hs3
      have hm3 := m3
      rw [f2.2.1, Rust.Field.set_same, if_neg (by decide : ¬((2 : Nat) = 1)), f2.2.2.1] at hm3
      exact spawn_j8 hc hdrop_SpawnOptions hdrop_FdTable k3 h0 hfr ⟨t3e.trans f2.1, hs3, hm3, p3.trans f2.2.2.2⟩
        (Or.inr ⟨rfl, rfl⟩) hd
    · have : (Rust.mapRemove pid st.TABLE).1 = .none := hn
      rw [eg] at this
      cases this

theorem spawn_j9 {opts : Mm.SpawnOptions} {p : UInt64} {pid : UInt32} {x : Rust.Result Nat Unit} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} {mm : Mm.Mm} (h : SI c σ0 s0 st0 pn p st)
    (h0 : st0.Process_strong p = 0) (hfr : Rust.mapGet pid st0.TABLE = .none)
    (hF : FB st0 p (match x with | .ok _ => 3 | .err _ => 2) mm (Tins st0 p pid) pid st)
    (hd : Mm.spawn.j_9 c drop_SpawnOptions drop_FdTable FdTable_clear drop_File join_handle_thread opts p pid x st = .ok r) :
    SpEnd c σ0 s0 st0 pn r.2 := by
  have hT : Rust.mapGet pid st.TABLE = .some p := by rw [hF.1]; exact mapGet_insert _ pid p _
  unfold Mm.spawn.j_9 at hd
  rcases res_ok hd with ⟨h1, ex, hd⟩ | ⟨e, ex, hd⟩
  · subst ex
    rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · obtain ⟨t, ht, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k, ek, _⟩ := si_kOnly (f := join_handle_thread h1) h (hjoin_handle_thread h1) ht
      have k' : SI c σ0 s0 st0 pn p { t.2 with Process_thread := Rust.Field.set t.2.Process_thread p (Option.some t.1) } :=
        si_congr k rfl rfl
      exact spawn_j10 hc hdrop_SpawnOptions hdrop_FdTable k' h0 hfr (fb_kept hF ek) (Or.inl ⟨rfl, rfl⟩) hd
    · exact spawn_j10 hc hdrop_SpawnOptions hdrop_FdTable h h0 hfr hF (Or.inl ⟨rfl, rfl⟩) hd
  · subst ex
    have eg : (Rust.mapRemove pid st.TABLE).1 = .some p := (mapRemove_fst pid st.TABLE).trans hT
    have er : (Rust.mapRemove pid st.TABLE).2 = st0.TABLE := by
      rw [hF.1]
      exact remove_insert _ pid p st0.TABLE hfr
    have k0 : SI c σ0 s0 st0 pn p { st with TABLE := (Rust.mapRemove pid st.TABLE).2 } := si_congr h rfl rfl
    rcases opt_ok hd with ⟨p2, hp2, hd⟩ | ⟨hn, hd⟩
    · have e2 : p2 = p := by
        have : (Rust.mapRemove pid st.TABLE).1 = .some p2 := hp2
        rw [eg] at this
        injection this with e3
        exact e3.symm
      subst e2
      obtain ⟨t, ht, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k1, e1, _⟩ := si_kOnlyM (f := FdTable_clear _) k0 (hFdTable_clear _) ht
      obtain ⟨t2, ht2, hd⟩ := Rust.bind_eq_ok hd
      have k1' : SI c σ0 s0 st0 pn p2 { t.2.2 with Process_files := Rust.Field.set t.2.2.Process_files p2 t.2.1 } :=
        si_congr k1 rfl rfl
      obtain ⟨k2, e2', _⟩ := si_list_drop k1' ht2 hdrop_File
      obtain ⟨t3, ht3, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k3, t3e, _, p3, s3, m3⟩ := si_dropArc hc k2 hdrop_FdTable ht3
      have f0 : FB st0 p2 2 mm st0.TABLE pid { st with TABLE := (Rust.mapRemove pid st.TABLE).2 } :=
        ⟨er, hF.2.1, hF.2.2.1, hF.2.2.2⟩
      have f1 : FB st0 p2 2 mm st0.TABLE pid t.2.2 := fb_kept f0 e1
      have f2 : FB st0 p2 2 mm st0.TABLE pid t2.2 := fb_kept f1 e2'
      have hs3 := s3
      rw [f2.2.1, Rust.Field.set_same, set_set] at hs3
      have hm3 := m3
      rw [f2.2.1, Rust.Field.set_same, if_neg (by decide : ¬((2 : Nat) = 1)), f2.2.2.1] at hm3
      exact spawn_j10 hc hdrop_SpawnOptions hdrop_FdTable k3 h0 hfr ⟨t3e.trans f2.1, hs3, hm3, p3.trans f2.2.2.2⟩
        (Or.inr ⟨rfl, rfl⟩) hd
    · have : (Rust.mapRemove pid st.TABLE).1 = .none := hn
      rw [eg] at this
      cases this

include hbuilder_stack_size hbuilder_name hbuilder_new hbuilder_cpu hBuilder_spawn_process_main

theorem spawn_j6 {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {entry sp argv_ptr : UInt64} {p : UInt64}
    {pid : UInt32} {st : Mm.St} {r : Rust.Result UInt32 Mm.Errno × Mm.St} {mm : Mm.Mm} (h : SI c σ0 s0 st0 pn p st)
    (h0 : st0.Process_strong p = 0) (hfr : Rust.mapGet pid st0.TABLE = .none) (hF : FB st0 p 2 mm (Tins st0 p pid) pid st)
    (hd : Mm.spawn.j_6 c drop_SpawnOptions drop_FdTable FdTable_clear drop_File builder_stack_size builder_name builder_new
      builder_cpu Builder_spawn_process_main join_handle_thread argv opts entry sp argv_ptr p pid st = .ok r) :
    SpEnd c σ0 s0 st0 pn r.2 := by
  unfold Mm.spawn.j_6 at hd
  obtain ⟨a1, _, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨a2, _, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨n1, hn1, hd⟩ := Rust.bind_eq_ok hd
  have en1 := (arc_clone_spec hn1).1
  have k0 : SI c σ0 s0 st0 pn p { st with Process_strong := n1 } := si_congr h rfl rfl
  have f0 : FB st0 p 3 mm (Tins st0 p pid) pid { st with Process_strong := n1 } := by
    refine ⟨hF.1, ?_, hF.2.2.1, hF.2.2.2⟩
    show n1 = _
    rw [en1, hF.2.1, Rust.Field.set_same, set_set]
  obtain ⟨t18, h18, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨k18, e18, _⟩ := si_kOnly (f := builder_new) k0 hbuilder_new h18
  obtain ⟨t19, h19, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨k19, e19, _⟩ := si_kOnly (f := builder_name _ _) k18 (hbuilder_name _ _) h19
  obtain ⟨t20, h20, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨k20, e20, _⟩ := si_kOnly (f := builder_stack_size _ _) k19 (hbuilder_stack_size _ _) h20
  have f20 := fb_kept (fb_kept (fb_kept f0 e18) e19) e20
  -- `Builder::spawn`, then on `Err` the drop of the closure's reference.
  have spw : ∀ (b : Nat) (fr : Mm.TrapFrame) (x : Mm.St) (q : Rust.Result Nat Unit × Mm.St), SI c σ0 s0 st0 pn p x →
      FB st0 p 3 mm (Tins st0 p pid) pid x → Builder_spawn_process_main b p fr x = .ok q →
      SI c σ0 s0 st0 pn p q.2 ∧ FB st0 p 3 mm (Tins st0 p pid) pid q.2 := by
    intro b fr x q hx hfx hq
    obtain ⟨kq, eq, _⟩ := si_kOnly (f := Builder_spawn_process_main _ _ _) hx (hBuilder_spawn_process_main _ _ _) hq
    exact ⟨kq, fb_kept hfx eq⟩
  have drp : ∀ (x : Mm.St) (q : Unit × Mm.St), SI c σ0 s0 st0 pn p x → FB st0 p 3 mm (Tins st0 p pid) pid x →
      Mm.Process.dropArc c drop_FdTable p x = .ok q → SI c σ0 s0 st0 pn p q.2 ∧ FB st0 p 2 mm (Tins st0 p pid) pid q.2 := by
    intro x q hx hfx hq
    obtain ⟨kq, tq, _, pq, sq, mq⟩ := si_dropArc hc hx hdrop_FdTable hq
    refine ⟨kq, tq.trans hfx.1, ?_, ?_, pq.trans hfx.2.2.2⟩
    · rw [sq, hfx.2.1, Rust.Field.set_same, set_set]
    · rw [mq, hfx.2.1, Rust.Field.set_same, if_neg (by decide : ¬((3 : Nat) = 1)), hfx.2.2.1]
  rcases opt_ok hd with ⟨cpu, _, hd⟩ | ⟨_, hd⟩
  · obtain ⟨t21, h21, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k21, e21, _⟩ := si_kOnly (f := builder_cpu _ _) k20 (hbuilder_cpu _ _) h21
    obtain ⟨t22, h22, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k22, f22⟩ := spw _ _ _ _ k21 (fb_kept f20 e21) h22
    rcases res_ok hd with ⟨h2, ex, hd⟩ | ⟨e, ex, hd⟩
    · exact spawn_j7 hc hdrop_SpawnOptions hdrop_FdTable hFdTable_clear hdrop_File hjoin_handle_thread k22 h0 hfr
        f22 hd
    · obtain ⟨r20, h20', hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k23, f23⟩ := drp _ _ k22 f22 h20'
      exact spawn_j7 hc hdrop_SpawnOptions hdrop_FdTable hFdTable_clear hdrop_File hjoin_handle_thread k23 h0 hfr
        f23 hd
  · obtain ⟨t25, h25, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k25, f25⟩ := spw _ _ _ _ k20 f20 h25
    rcases res_ok hd with ⟨h2, ex, hd⟩ | ⟨e, ex, hd⟩
    · exact spawn_j9 hc hdrop_SpawnOptions hdrop_FdTable hFdTable_clear hdrop_File hjoin_handle_thread k25 h0 hfr
        f25 hd
    · obtain ⟨r25, h25', hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k26, f26⟩ := drp _ _ k25 f25 h25'
      exact spawn_j9 hc hdrop_SpawnOptions hdrop_FdTable hFdTable_clear hdrop_File hjoin_handle_thread k26 h0 hfr
        f26 hd

include hProcess_killed hProcess_pgid hProcess_status hset_session

theorem spawn_j5 {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {cwd : List UInt8} {mm : Mm.Mm}
    {entry sp argv_ptr : UInt64} {files : Mm.FdTable} {parent : Option UInt64} {pid pgid : UInt32} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} (h : Live c σ0 s0 st0 pn mm.space st)
    (hP : ∀ b, parent = .some b → 2 ≤ st.Process_strong b) (hT : Rust.mapGet pid st.TABLE = .none)
    (hA : PA st0 parent st)
    (hd : Mm.spawn.j_5 c drop_SpawnOptions drop_FdTable Process_killed Process_pgid Process_status FdTable_clear drop_File
      builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main join_handle_thread set_session argv
      opts cwd mm entry sp argv_ptr files parent pid pgid st = .ok r) :
    SpEnd c σ0 s0 st0 pn r.2 := by
  unfold Mm.spawn.j_5 at hd
  obtain ⟨t8, h8, hd⟩ := Rust.bind_eq_ok hd
  have e8 : t8.2 = st := sp_mapOrM_inv (P := fun x => x = st) (fun a x q hx hq => by cases hq; exact hx) rfl h8
  obtain ⟨g, _, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨a, ha, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨a0, a1⟩ := arc_new_spec ha
  rw [e8] at a0 a1
  -- The new object `p` is none of the parent's (whose count is at least 2).
  have hpar : ∀ b, parent = .some b → b ≠ a.1 := fun b hb e => by
    have := hP b hb
    rw [e, a0] at this
    exact absurd this (by decide)
  have h0 : st0.Process_strong a.1 = 0 := by
    have e := a0
    rw [hA.2.2.1] at e
    show st0.Process_strong a.1 = 0
    have : st0.Process_strong a.1 + occ a.1 (po parent) = 0 := e
    omega
  have hfr : Rust.mapGet pid st0.TABLE = .none := by rw [← hA.1]; exact hT
  obtain ⟨n, hn, hd⟩ := Rust.bind_eq_ok hd
  have en := (arc_clone_spec hn).1
  -- After `Arc::new`, `clone` and `insert`.
  let st29 : Mm.St := { { { t8.2 with Process_strong := a.2.1, objs := a.2.2, heap := g,
      Process_pid := Rust.Field.set t8.2.Process_pid a.1 pid, Process_parent := Rust.Field.set t8.2.Process_parent a.1 opts.parent,
      Process_sid := Rust.Field.set t8.2.Process_sid a.1 t8.1,
      Process_mm := Rust.Field.set t8.2.Process_mm a.1 (Option.some mm),
      Process_files := Rust.Field.set t8.2.Process_files a.1 files, Process_cwd := Rust.Field.set t8.2.Process_cwd a.1 cwd,
      Process_status := Rust.Field.set t8.2.Process_status a.1 Option.none,
      Process_kill_status := Rust.Field.set t8.2.Process_kill_status a.1 (0 : UInt32),
      Process_group_killed := Rust.Field.set t8.2.Process_group_killed a.1 false,
      Process_detached := Rust.Field.set t8.2.Process_detached a.1 false,
      Process_in_syscall := Rust.Field.set t8.2.Process_in_syscall a.1 (Mm.NO_SYSCALL c),
      Process_thread := Rust.Field.set t8.2.Process_thread a.1 Option.none,
      Process_fault := Rust.Field.set t8.2.Process_fault a.1 Option.none } with Process_strong := n } with
      TABLE := (Rust.mapInsert (fun (a b : UInt32) => decide (a < b)) pid a.1 t8.2.TABLE).2 }
  have m1 : (Rust.mapInsert (fun (a b : UInt32) => decide (a < b)) pid a.1 t8.2.TABLE).1 = .none :=
    mapInsert_none _ pid a.1 _ (by rw [e8]; exact hT)
  have k29 : SI c σ0 s0 st0 pn a.1 st29 := by
    refine ⟨doneG_congr (live_doneG h) (by rw [← e8]; rfl), fun m hm => ?_⟩
    have hm' : Rust.Field.set t8.2.Process_mm a.1 (Option.some mm) a.1 = .some m := hm
    rw [Rust.Field.set_same] at hm'
    injection hm' with em
    subst em
    exact live_congr h (by rw [← e8]; rfl)
  obtain ⟨r9, h9, hd⟩ := Rust.bind_eq_ok hd
  have e9 : r9.2 = st29 := by
    rw [show (Rust.mapInsert (fun (a b : UInt32) => decide (a < b)) pid a.1 t8.2.TABLE).1 = .none from m1] at h9
    cases h9
    rfl
  let T := st29.TABLE
  let S := st29.Process_strong
  let Q := st29.Process_pid
  let M := st29.Process_mm
  have eT : T = Tins st0 a.1 pid := by
    show (Rust.mapInsert (fun (a b : UInt32) => decide (a < b)) pid a.1 t8.2.TABLE).2 = _
    rw [e8, hA.1]
    rfl
  have eS : S = Rust.Field.set (fun y => st0.Process_strong y + occ y (po parent)) a.1 2 := by
    show n = _
    rw [en, a1, Rust.Field.set_same, set_set, hA.2.2.1]
  have eM : M = Rust.Field.set st0.Process_mm a.1 (.some mm) := by
    show Rust.Field.set t8.2.Process_mm a.1 (Option.some mm) = _
    rw [e8, hA.2.1]
  have eQ : Q = Rust.Field.set st0.Process_pid a.1 pid := by
    show Rust.Field.set t8.2.Process_pid a.1 pid = _
    rw [e8, hA.2.2.2]
  have f9 : Fx c σ0 s0 st0 pn a.1 T S Q M r9.2 := by rw [e9]; exact ⟨k29, rfl, rfl, rfl, rfl⟩
  obtain ⟨t10, h10, hd⟩ := Rust.bind_eq_ok hd
  have f10 : Fx c σ0 s0 st0 pn a.1 T S Q M t10.2 := isSomeAndM_inv (P := Fx c σ0 s0 st0 pn a.1 T S Q M)
    (fun b x q hx hq => by
      obtain ⟨u, hu, hq⟩ := Rust.bind_eq_ok hq
      cases hq
      exact fx_kOnly (f := Process_killed b) hx (hProcess_killed b) hu) f9 h10
  obtain ⟨t16, h16, hd⟩ := Rust.bind_eq_ok hd
  have f16 : Fx c σ0 s0 st0 pn a.1 T S Q M t16.2 := by
    rcases ite_ok h16 with ⟨_, h16⟩ | ⟨_, h16⟩
    · cases h16
      exact f10
    obtain ⟨t15, h15, h16⟩ := Rust.bind_eq_ok h16
    cases h16
    refine sp_anyM_inv (P := Fx c σ0 s0 st0 pn a.1 T S Q M) (fun b x q hx hq => ?_) _ t10.2 t15 f10 h15
    obtain ⟨u, hu, hq⟩ := Rust.bind_eq_ok hq
    have fu : Fx c σ0 s0 st0 pn a.1 T S Q M u.2 := by
      rcases ite_ok hu with ⟨_, hu⟩ | ⟨_, hu⟩
      · obtain ⟨v, hv, hu⟩ := Rust.bind_eq_ok hu
        cases hu
        exact fx_kOnly (f := Process_pgid b) hx (hProcess_pgid b) hv
      · cases hu
        exact hx
    obtain ⟨w, hw, hq⟩ := Rust.bind_eq_ok hq
    cases hq
    rcases ite_ok hw with ⟨_, hw⟩ | ⟨_, hw⟩
    · obtain ⟨v, hv, hw⟩ := Rust.bind_eq_ok hw
      cases hw
      exact fx_kOnly (f := Process_status b) fu (hProcess_status b) hv
    · cases hw
      exact fu
  have hTp : Rust.mapGet pid T = .some a.1 := mapGet_insert _ pid a.1 _
  have hQp : Q a.1 = pid := Rust.Field.set_same _ _ _
  have hS : ∀ b, parent = .some b → 2 ≤ S b := fun b hb => by
    have hne := hpar b hb
    show 2 ≤ n b
    rw [en, a1]
    show 2 ≤ (if b = a.1 then _ else (if b = a.1 then 1 else st.Process_strong b))
    rw [if_neg hne, if_neg hne]
    exact hP b hb
  rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
  · -- doomed
    have eg : (Rust.mapRemove pid t16.2.TABLE).1 = .some a.1 := by
      rw [mapRemove_fst, f16.2.1]
      exact hTp
    have er : (Rust.mapRemove pid t16.2.TABLE).2 = st0.TABLE := by
      rw [f16.2.1, eT]
      exact remove_insert _ pid a.1 st0.TABLE hfr
    obtain ⟨r10, h10', hd⟩ := Rust.bind_eq_ok hd
    rw [eg] at h10'
    obtain ⟨k10, t10e, _, p10, s10, m10⟩ := si_dropArc hc (st := { t16.2 with TABLE := (Rust.mapRemove pid t16.2.TABLE).2 })
      (si_congr f16.1 rfl rfl) hdrop_FdTable h10'
    have S10 : r10.2.Process_strong = Rust.Field.set (fun y => st0.Process_strong y + occ y (po parent)) a.1 1 := by
      rw [s10]
      show Rust.Field.set t16.2.Process_strong a.1 (t16.2.Process_strong a.1 - 1) = _
      rw [f16.2.2.1, eS, Rust.Field.set_same, set_set]
    have M10 : r10.2.Process_mm = Rust.Field.set st0.Process_mm a.1 (.some mm) := by
      rw [m10]
      show (if t16.2.Process_strong a.1 = 1 then _ else t16.2.Process_mm) = _
      rw [f16.2.2.1, eS, Rust.Field.set_same, if_neg (by decide : ¬((2 : Nat) = 1)), f16.2.2.2.2, eM]
    obtain ⟨t17, h17, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k17, e17, _⟩ := si_kOnlyM (f := FdTable_clear _) k10 (hFdTable_clear _) h17
    have k17' : SI c σ0 s0 st0 pn a.1 { t17.2.2 with Process_files := Rust.Field.set t17.2.2.Process_files a.1 t17.2.1 } :=
      si_congr k17 rfl rfl
    obtain ⟨r11, h11, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k11, e11, _⟩ := si_list_drop k17' h11 hdrop_File
    obtain ⟨r12, h12, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k12, t12e, ks12, p12, s12, m12⟩ := si_dropArc hc k11 hdrop_FdTable h12
    have S11 : r11.2.Process_strong = Rust.Field.set (fun y => st0.Process_strong y + occ y (po parent)) a.1 1 := by
      rw [kept_strong e11]
      show t17.2.2.Process_strong = _
      rw [kept_strong e17]
      exact S10
    have M11 : r11.2.Process_mm = Rust.Field.set st0.Process_mm a.1 (.some mm) := by
      rw [kept_mm e11]
      show t17.2.2.Process_mm = _
      rw [kept_mm e17]
      exact M10
    have T11 : r11.2.TABLE = st0.TABLE := by
      rw [kept_table e11]
      show t17.2.2.TABLE = _
      rw [kept_table e17, t10e]
      exact er
    have S12 : r12.2.Process_strong = Rust.Field.set (fun y => st0.Process_strong y + occ y (po parent)) a.1 0 := by
      rw [s12, S11, Rust.Field.set_same, set_set]
    have M12 : r12.2.Process_mm = Rust.Field.set st0.Process_mm a.1 .none := by
      rw [m12, S11, Rust.Field.set_same, if_pos rfl, M11, set_set]
    obtain ⟨r13, h13, hd⟩ := Rust.bind_eq_ok hd
    have c13 : ∀ b, parent = .some b → 2 ≤ r12.2.Process_strong b := fun b hb => by
      have hne := hpar b hb
      rw [ks12 b hne, show r11.2.Process_strong = t17.2.2.Process_strong from kept_strong e11,
        kept_strong e17, s10]
      show 2 ≤ Rust.Field.set t16.2.Process_strong a.1 (t16.2.Process_strong a.1 - 1) b
      rw [Rust.Field.set_other _ _ hne, f16.2.2.1]
      exact hS b hb
    have e13 := dropOpt_parent c13 h13
    have k13 : SI c σ0 s0 st0 pn a.1 r13.2 := by rw [e13]; exact si_congr k12 rfl rfl
    obtain ⟨r14, h14, hd⟩ := Rust.bind_eq_ok hd
    cases hd
    obtain ⟨k14, e14⟩ := doneG_kOnlyK (f := drop_SpawnOptions opts) k13.1 (hdrop_SpawnOptions opts) h14
    have S14 : r14.2.Process_strong = st0.Process_strong := by
      rw [kept_strong e14, e13]
      show dropPar parent r12.2.Process_strong = _
      rw [S12, dropPar_new st0.Process_strong _ _ _ hpar, set_zero h0]
    have P14 : r14.2.Process_pid = Rust.Field.set st0.Process_pid a.1 pid := by
      rw [kept_pid e14, e13]
      show r12.2.Process_pid = _
      rw [p12, kept_pid e11]
      show t17.2.2.Process_pid = _
      rw [kept_pid e17, p10]
      show t16.2.Process_pid = _
      rw [f16.2.2.2.1, eQ]
    exact ⟨.none, spFr_drop (by rw [kept_table e14, e13]; show r12.2.TABLE = _; rw [t12e]; exact T11) S14
      (by rw [kept_mm e14, e13]; exact M12) P14 h0, Or.inl ⟨rfl, k14⟩⟩
  · obtain ⟨r15, h15, hd⟩ := Rust.bind_eq_ok hd
    have e15 := dropOpt_parent (fun b hb => by rw [f16.2.2.1]; exact hS b hb) h15
    have k15 : SI c σ0 s0 st0 pn a.1 r15.2 := by rw [e15]; exact si_congr f16.1 rfl rfl
    have pid1 : r15.2.Process_pid a.1 = pid := by rw [e15]; show t16.2.Process_pid a.1 = pid; rw [f16.2.2.2.1]; exact hQp
    have F15 : FB st0 a.1 2 mm (Tins st0 a.1 pid) pid r15.2 := by
      rw [e15]
      refine ⟨by show t16.2.TABLE = _; rw [f16.2.1, eT], ?_, by show t16.2.Process_mm = _; rw [f16.2.2.2.2, eM],
        by show t16.2.Process_pid = _; rw [f16.2.2.2.1, eQ]⟩
      show dropPar parent t16.2.Process_strong = _
      rw [f16.2.2.1, eS, dropPar_new st0.Process_strong _ _ _ hpar]
    rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · obtain ⟨t28, h28, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k28, e28, _⟩ := si_kOnly (f := set_session _) k15 (hset_session _) h28
      rw [pid1] at hd
      exact spawn_j6 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable)
        (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread)
        (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new)
        (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) k28 h0 hfr
        (fb_kept F15 e28) hd
    · rw [pid1] at hd
      exact spawn_j6 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable)
        (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread)
        (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new)
        (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) k15 h0 hfr F15 hd

include hProcess_parent halloc_pid

/-- An error path before `Arc::new`: the parent's reference (not the last),
the fd table, the memory map (`live_drop`), the options. -/
theorem spawn_fail {opts : Mm.SpawnOptions} {mm : Mm.Mm} {files : Mm.FdTable} {parent : Option UInt64} {st : Mm.St}
    {e : Mm.Errno} {r : Rust.Result UInt32 Mm.Errno × Mm.St} (h : Live c σ0 s0 st0 pn mm.space st)
    (hP : ∀ b, parent = .some b → 2 ≤ st.Process_strong b) (hA : PA st0 parent st)
    (hd : Rust.bind (Rust.dropOptM (Mm.Process.dropArc c drop_FdTable) parent st) (fun r_1 =>
      Rust.bind (drop_FdTable files r_1.2) (fun r_2 =>
      Rust.bind (Mm.Mm.drop c mm r_2.2) (fun r_3 =>
      Rust.bind (drop_SpawnOptions opts r_3.2) (fun r_4 =>
      .ok (Rust.Result.err e, r_4.2))))) = .ok r) : SpEnd c σ0 s0 st0 pn r.2 := by
  obtain ⟨r1, h1, hd⟩ := Rust.bind_eq_ok hd
  have e1 := dropOpt_parent hP h1
  have k1 : Live c σ0 s0 st0 pn mm.space r1.2 := by rw [e1]; exact live_congr h rfl
  obtain ⟨r2, h2, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨k2, e2, _⟩ := live_kOnly' (f := drop_FdTable files) k1 (hdrop_FdTable files) h2
  obtain ⟨r3, h3, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨k3, e3⟩ := live_dropG_kept hc k2 h3
  obtain ⟨r4, h4, hd⟩ := Rust.bind_eq_ok hd
  cases hd
  obtain ⟨k4, e4⟩ := doneG_kOnlyK (f := drop_SpawnOptions opts) k3 (hdrop_SpawnOptions opts) h4
  have E := e4.trans (e3.trans e2)
  refine ⟨.none, spFr_same ?_ ?_ ?_ ?_, Or.inl ⟨rfl, k4⟩⟩
  · rw [kept_table E, e1]
    exact hA.1
  · rw [kept_strong E, e1]
    show dropPar parent st.Process_strong = _
    rw [hA.2.2.1, dropPar_old st0.Process_strong]
  · rw [kept_mm E, e1]
    exact hA.2.1
  · rw [kept_pid E, e1]
    exact hA.2.2.2

theorem spawn_j4 {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {limit : UInt64} {cwd : List UInt8} {mm : Mm.Mm}
    {entry sp argv_ptr : UInt64} {files : Mm.FdTable} {parent : Option UInt64} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} (h : Live c σ0 s0 st0 pn mm.space st)
    (hP : ∀ b, parent = .some b → 2 ≤ st.Process_strong b) (hA : PA st0 parent st)
    (hd : Mm.spawn.j_4 c drop_SpawnOptions drop_FdTable Process_parent alloc_pid Process_killed Process_pgid Process_status
      FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main
      join_handle_thread set_session argv opts limit cwd mm entry sp argv_ptr files parent st = .ok r) :
    SpEnd c σ0 s0 st0 pn r.2 := by
  unfold Mm.spawn.j_4 at hd
  rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
  · exact spawn_fail (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) h hP hA hd
  obtain ⟨t6, h6, hd⟩ := Rust.bind_eq_ok hd
  -- The children's count reads the table: the state's run, table and counts kept.
  have k6 : Live c σ0 s0 st0 pn mm.space t6.2 ∧ Kept t6.2 = Kept st ∧ t6.2.Process_pid = st.Process_pid := by
    rcases ite_ok h6 with ⟨_, h6⟩ | ⟨_, h6⟩
    · obtain ⟨t5, h5, h6⟩ := Rust.bind_eq_ok h6
      cases h6
      refine sp_filterCountM_inv (P := fun x => Live c σ0 s0 st0 pn mm.space x ∧ Kept x = Kept st ∧
        x.Process_pid = st.Process_pid) (fun b x q hx hq => ?_) _ st t5 ⟨h, rfl, rfl⟩ h5
      obtain ⟨u, hu, hq⟩ := Rust.bind_eq_ok hq
      cases hq
      obtain ⟨k, ek, ep⟩ := live_kOnly' (f := Process_parent b) hx.1 (hProcess_parent b) hu
      exact ⟨k, ek.trans hx.2.1, ep.trans hx.2.2⟩
    · cases h6
      exact ⟨h, rfl, rfl⟩
  have hP6 : ∀ b, parent = .some b → 2 ≤ t6.2.Process_strong b := fun b hb => by
    rw [kept_strong k6.2.1]
    exact hP b hb
  rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
  · exact spawn_fail (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) k6.1 hP6
      (pa_kept hA k6.2.1) hd
  obtain ⟨t7, h7, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨σ, s, _, hr⟩ := live_done k6.1
  obtain ⟨_, hfr⟩ := halloc_pid σ s t6.2.TABLE t6.2 t7 hr h7
  obtain ⟨k7, e7, _⟩ := live_okr k6.1 (fun σ' s' hr' => (halloc_pid σ' s' t6.2.TABLE t6.2 t7 hr' h7).1)
  have hT7 : Rust.mapGet t7.1 t7.2.TABLE = .none := by rw [kept_table e7]; exact hfr
  have hP7 : ∀ b, parent = .some b → 2 ≤ t7.2.Process_strong b := fun b hb => by
    rw [kept_strong e7]
    exact hP6 b hb
  have hA7 : PA st0 parent t7.2 := pa_kept (pa_kept hA k6.2.1) e7
  have j5 := fun {pg : UInt32} {x : Mm.St} {q : Rust.Result UInt32 Mm.Errno × Mm.St} (hx : Live c σ0 s0 st0 pn mm.space x)
      (hpx : ∀ b, parent = .some b → 2 ≤ x.Process_strong b) (htx : Rust.mapGet t7.1 x.TABLE = .none)
      (hax : PA st0 parent x)
      (hq : Mm.spawn.j_5 c drop_SpawnOptions drop_FdTable Process_killed Process_pgid Process_status FdTable_clear drop_File
        builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main join_handle_thread set_session argv
        opts cwd mm entry sp argv_ptr files parent t7.1 pg x = .ok q) =>
    spawn_j5 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable)
      (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread)
      (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new)
      (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main)
      (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status)
      (hset_session := hset_session) hx hpx htx hax hq
  rcases opt_ok hd with ⟨v, _, hd⟩ | ⟨_, hd⟩
  · rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact j5 k7 hP7 hT7 hA7 hd
    · exact j5 k7 hP7 hT7 hA7 hd
  · rcases opt_ok hd with ⟨v, _, hd⟩ | ⟨_, hd⟩
    · obtain ⟨t29, h29, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k29, e29, _⟩ := live_kOnly' (f := Process_pgid v) k7 (hProcess_pgid v) h29
      exact j5 k29 (fun b hb => by rw [kept_strong e29]; exact hP7 b hb) (by rw [kept_table e29]; exact hT7)
        (pa_kept hA7 e29) hd
    · exact j5 k7 hP7 hT7 hA7 hd

theorem spawn_j3 {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {limit : UInt64} {cwd : List UInt8} {mm : Mm.Mm}
    {entry sp argv_ptr : UInt64} {files : Mm.FdTable} {st : Mm.St} {r : Rust.Result UInt32 Mm.Errno × Mm.St}
    (h : Live c σ0 s0 st0 pn mm.space st) (hK : Kept st = Kept st0)
    (hd : Mm.spawn.j_3 c drop_SpawnOptions drop_FdTable Process_parent alloc_pid Process_killed Process_pgid Process_status
      FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main
      join_handle_thread set_session argv opts limit cwd mm entry sp argv_ptr files st = .ok r) :
    SpEnd c σ0 s0 st0 pn r.2 := by
  have hA0 : PA st0 .none st := ⟨kept_table hK, kept_mm hK, by rw [kept_strong hK, po_none st0.Process_strong], kept_pid hK⟩
  unfold Mm.spawn.j_3 at hd
  rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
  · exact spawn_j4 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) h (fun b hb => by cases hb) hA0 hd
  obtain ⟨n2, h2, hd⟩ := Rust.bind_eq_ok hd
  cases hg : Rust.mapGet opts.parent st.TABLE with
  | none =>
    rw [hg] at h2 hd
    cases h2
    obtain ⟨r1, h1, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k1, e1, _⟩ := live_kOnly' (f := drop_FdTable files) h (hdrop_FdTable files) h1
    obtain ⟨r3, h3, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k3, e3⟩ := live_dropG_kept hc k1 h3
    obtain ⟨r4, h4, hd⟩ := Rust.bind_eq_ok hd
    cases hd
    obtain ⟨k4, e4⟩ := doneG_kOnlyK (f := drop_SpawnOptions opts) k3 (hdrop_SpawnOptions opts) h4
    have E := e4.trans (e3.trans (e1.trans hK))
    exact ⟨.none, spFr_same (kept_table E) (kept_strong E) (kept_mm E) (kept_pid E), Or.inl ⟨rfl, k4⟩⟩
  | some b =>
    rw [hg] at h2 hd
    obtain ⟨e2, hb0⟩ := arc_clone_spec h2
    have hb1 : 1 ≤ st.Process_strong b := by omega
    have hP' : ∀ b', Option.some b = Option.some b' → 2 ≤ ({ st with Process_strong := n2 } : Mm.St).Process_strong b' := by
      intro b' hb'
      injection hb' with e
      subst e
      show 2 ≤ n2 b
      rw [e2, Rust.Field.set_same]
      omega
    exact spawn_j4 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) (st := { st with Process_strong := n2 }) (live_congr h rfl) hP'
      ⟨(kept_table hK : st.TABLE = st0.TABLE), (kept_mm hK : st.Process_mm = st0.Process_mm), by
        show n2 = _
        funext y
        rw [e2]
        show (if y = b then st.Process_strong b + 1 else st.Process_strong y) = st0.Process_strong y + occ y [b]
        rw [kept_strong hK]
        by_cases ey : y = b
        · rw [if_pos ey, ey]
          show st0.Process_strong b + 1 = st0.Process_strong b + ((if b = b then 1 else 0) + 0)
          rw [if_pos rfl]
        · rw [if_neg ey]
          show st0.Process_strong y = st0.Process_strong y + ((if b = y then 1 else 0) + 0)
          rw [if_neg (Ne.symm ey)]
          omega, (kept_pid hK : st.Process_pid = st0.Process_pid)⟩ hd

include hclone_FdTable hFdTable_new hOutput_file hFdTable_set hFile_console

theorem spawn_j2 {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {limit : UInt64} {cwd : List UInt8} {mm : Mm.Mm}
    {x : List UInt8 × UInt64} {st : Mm.St} {r : Rust.Result UInt32 Mm.Errno × Mm.St}
    (h : Live c σ0 s0 st0 pn mm.space st) (hB : BufsK σ0 st.bufs) (hK : Kept st = Kept st0)
    (hd : Mm.spawn.j_2 c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu
      Builder_spawn_process_main join_handle_thread set_session FdTable_new Output_file FdTable_set File_console argv opts
      limit cwd mm x st = .ok r) :
    SpEnd c σ0 s0 st0 pn r.2 := by
  unfold Mm.spawn.j_2 at hd
  obtain ⟨t2, h2, hd⟩ := Rust.bind_eq_ok hd
  obtain ⟨k2, e2⟩ := live_setup hc h hB h2
  rcases res_ok hd with ⟨x4, _, hd⟩ | ⟨e1, _, hd⟩
  · let P : Mm.St → Prop := fun y => Live c σ0 s0 st0 pn t2.2.1.space y ∧ Kept y = Kept t2.2.2
    have hk : ∀ {α : Type} {f : Mm.St → Rust.Out (α × Mm.St)} {y : Mm.St} {q : α × Mm.St}, KOnlyR c f → P y →
        f y = .ok q → P q.2 := fun hf hy hq => by
      obtain ⟨k, ek, _⟩ := live_kOnly' hy.1 hf hq
      exact ⟨k, ek.trans hy.2⟩
    have hkm : ∀ {α β : Type} {f : Mm.St → Rust.Out (α × β × Mm.St)} {y : Mm.St} {q : α × β × Mm.St}, KOnlyRM c f → P y →
        f y = .ok q → P q.2.2 := fun hf hy hq => by
      obtain ⟨k, ek, _⟩ := live_kOnlyM' hy.1 hf hq
      exact ⟨k, ek.trans hy.2⟩
    have hdf : ∀ (y : Mm.St) (o : Rust.Result (Option UInt64) Mm.Errno) (q : Unit × Mm.St), P y →
        (Rust.dropResM (Rust.dropOptM drop_File)) o y = .ok q → P q.2 := fun y o q hy hq =>
      dropResM_inv (P := P) (d := Rust.dropOptM drop_File) (fun a y' q' hy' hq' => dropOptM_inv (P := P) (d := drop_File)
        (fun b y2 q2 hy2 hq2 => hk (hdrop_File b) hy2 hq2) hy' hq') hy hq
    have j3 : ∀ (fs : Mm.FdTable) (y : Mm.St) (q : Rust.Result UInt32 Mm.Errno × Mm.St), P y →
        Mm.spawn.j_3 c drop_SpawnOptions drop_FdTable Process_parent alloc_pid Process_killed Process_pgid Process_status
          FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main
          join_handle_thread set_session argv opts limit cwd t2.2.1 x.2 x4.1 x4.2 fs y = .ok q → SpEnd c σ0 s0 st0 pn q.2 :=
      fun fs y q hy hq => spawn_j3 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) hy.1 (hy.2.trans (e2.trans hK)) hq
    have p7 : P t2.2.2 := ⟨k2, rfl⟩
    obtain ⟨t3, h3, hd⟩ := Rust.bind_eq_ok hd
    have p8 : P t3.2 := sp_mapOptM_inv (P := P) (fun a y q hy hq => hk (hclone_FdTable a) hy hq) p7 h3
    rcases opt_ok hd with ⟨v1, _, hd⟩ | ⟨_, hd⟩
    · exact j3 _ _ _ p8 hd
    obtain ⟨t30, h30, hd⟩ := Rust.bind_eq_ok hd
    have p30 := hk hFdTable_new p8 h30
    obtain ⟨t32, h32, hd⟩ := Rust.bind_eq_ok hd
    have p32 := hk (hOutput_file _) p30 h32
    obtain ⟨t33, h33, hd⟩ := Rust.bind_eq_ok hd
    have p33 := hk hFile_console p32 h33
    obtain ⟨t34, h34, hd⟩ := Rust.bind_eq_ok hd
    have p34 := hkm (hFdTable_set _ _ _) p33 h34
    obtain ⟨r29, h29, hd⟩ := Rust.bind_eq_ok hd
    have q29 := hdf _ _ _ p34 h29
    obtain ⟨t36, h36, hd⟩ := Rust.bind_eq_ok hd
    have p36 := hkm (hFdTable_set _ _ _) q29 h36
    obtain ⟨r30, h30', hd⟩ := Rust.bind_eq_ok hd
    have q30 := hdf _ _ _ p36 h30'
    obtain ⟨t38, h38, hd⟩ := Rust.bind_eq_ok hd
    have p38 := hkm (hFdTable_set _ _ _) q30 h38
    obtain ⟨r31, h31, hd⟩ := Rust.bind_eq_ok hd
    have q31 := hdf _ _ _ p38 h31
    exact j3 _ _ _ q31 hd
  · obtain ⟨r32, h32, hd⟩ := Rust.bind_eq_ok hd
    obtain ⟨k32, e32⟩ := live_dropG_kept hc k2 h32
    obtain ⟨r33, h33, hd⟩ := Rust.bind_eq_ok hd
    cases hd
    obtain ⟨k33, e33⟩ := doneG_kOnlyK (f := drop_SpawnOptions opts) k32 (hdrop_SpawnOptions opts) h33
    have E := e33.trans (e32.trans (e2.trans hK))
    exact ⟨.none, spFr_same (kept_table E) (kept_strong E) (kept_mm E) (kept_pid E), Or.inl ⟨rfl, k33⟩⟩

include hresolve_program hInode_with_data hdrop_Inode h16 h64 h32

theorem spawn_j1 {image : Mm.Image} {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {limit : UInt64} {cwd : List UInt8}
    {st : Mm.St} {r : Rust.Result UInt32 Mm.Errno × Mm.St} (hr : Mmu.Rel c.mmu σ0 (mmuSt st) s0) (hfresh : σ0.procs pn = .none)
    (hB : BufsK σ0 st.bufs)
    (hd : Mm.spawn.j_1 c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu
      Builder_spawn_process_main join_handle_thread set_session FdTable_new Output_file FdTable_set File_console
      resolve_program Inode_with_data drop_Inode u16_at u64_at u32_at image argv opts limit cwd st = .ok r) :
    SpEnd c σ0 s0 st pn r.2 := by
  unfold Mm.spawn.j_1 at hd
  obtain ⟨t1, h1, hd⟩ := Rust.bind_eq_ok hd
  have e1 := new_kept h1
  rcases res_ok hd with ⟨mm, hm, hd⟩ | ⟨e7, he7, hd⟩
  · have k1 : Live c σ0 s0 st pn mm.space t1.2 := live_new hc hr hfresh (by rw [← hm]; exact h1)
    -- What the run keeps until `spawn.j_2`.
    let P : Mmu.AddressSpace → Mm.St → Prop := fun a y => Live c σ0 s0 st pn a y ∧ Kept y = Kept st
    have hk : ∀ {α : Type} {f : Mm.St → Rust.Out (α × Mm.St)} {a : Mmu.AddressSpace} {y : Mm.St} {q : α × Mm.St},
        KOnlyR c f → P a y → f y = .ok q → P a q.2 := fun hf hy hq => by
      obtain ⟨k, ek, _⟩ := live_kOnly' hy.1 hf hq
      exact ⟨k, ek.trans hy.2⟩
    have fail : ∀ (m : Mm.Mm) (y : Mm.St) (e : Mm.Errno) (q : Rust.Result UInt32 Mm.Errno × Mm.St), P m.space y →
        Rust.bind (Mm.Mm.drop c m y) (fun r_1 => Rust.bind (drop_SpawnOptions opts r_1.2) (fun r_2 =>
          .ok (Rust.Result.err e, r_2.2))) = .ok q → SpEnd c σ0 s0 st pn q.2 := by
      intro m y e q hy hq
      obtain ⟨r1, h1', hq⟩ := Rust.bind_eq_ok hq
      obtain ⟨r2, h2', hq⟩ := Rust.bind_eq_ok hq
      cases hq
      obtain ⟨k1, e1⟩ := live_dropG_kept hc hy.1 h1'
      obtain ⟨k2, e2⟩ := doneG_kOnlyK (f := drop_SpawnOptions opts) k1 (hdrop_SpawnOptions opts) h2'
      have E := e2.trans (e1.trans hy.2)
      exact ⟨.none, spFr_same (kept_table E) (kept_strong E) (kept_mm E) (kept_pid E), Or.inl ⟨rfl, k2⟩⟩
    have j2 : ∀ (m : Mm.Mm) (x : List UInt8 × UInt64) (y : Mm.St) (q : Rust.Result UInt32 Mm.Errno × Mm.St), P m.space y →
        Mm.spawn.j_2 c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
          Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu
          Builder_spawn_process_main join_handle_thread set_session FdTable_new Output_file FdTable_set File_console argv opts
          limit cwd m x y = .ok q → SpEnd c σ0 s0 st pn q.2 :=
      fun m x y q hy hq => spawn_j2 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) (hclone_FdTable := hclone_FdTable) (hFdTable_new := hFdTable_new) (hOutput_file := hOutput_file) (hFdTable_set := hFdTable_set) (hFile_console := hFile_console) hy.1 (bufsK_kept hy.2 hB) hy.2 hq
    have p1 : P mm.space t1.2 := ⟨k1, e1⟩
    rcases image with path | elf
    · obtain ⟨t40, h40, hd⟩ := Rust.bind_eq_ok hd
      have p40 := hk (hresolve_program _ _) p1 h40
      rcases res_ok hd with ⟨x24, _, hd⟩ | ⟨e4, _, hd⟩
      · obtain ⟨t41, h41, hd⟩ := Rust.bind_eq_ok hd
        have p41 := hk (hInode_with_data _) p40 h41
        rcases res_ok hd with ⟨x25, _, hd⟩ | ⟨e2, _, hd⟩
        · obtain ⟨t42, h42, hd⟩ := Rust.bind_eq_ok hd
          obtain ⟨k42, e42⟩ := live_load hc h16 h64 h32 p41.1 h42
          have p42 : P t42.2.1.space t42.2.2 := ⟨k42, e42.trans p41.2⟩
          rcases res_ok hd with ⟨x26, _, hd⟩ | ⟨e3, _, hd⟩
          · obtain ⟨r37, h37, hd⟩ := Rust.bind_eq_ok hd
            exact j2 _ _ _ _ (hk (hdrop_Inode _) p42 h37) hd
          · obtain ⟨r38, h38, hd⟩ := Rust.bind_eq_ok hd
            exact fail _ _ _ _ (hk (hdrop_Inode _) p42 h38) hd
        · obtain ⟨r34, h34, hd⟩ := Rust.bind_eq_ok hd
          exact fail _ _ _ _ (hk (hdrop_Inode _) p41 h34) hd
      · exact fail _ _ _ _ p40 hd
    · obtain ⟨t43, h43, hd⟩ := Rust.bind_eq_ok hd
      obtain ⟨k43, e43⟩ := live_load hc h16 h64 h32 p1.1 h43
      have p43 : P t43.2.1.space t43.2.2 := ⟨k43, e43.trans p1.2⟩
      rcases res_ok hd with ⟨x27, _, hd⟩ | ⟨e6, _, hd⟩
      · exact j2 _ _ _ _ p43 hd
      · exact fail _ _ _ _ p43 hd
  · obtain ⟨σ', ins, _, _, hs, hr', _, herr⟩ := new_spec hc hr hfresh h1
    obtain ⟨eσ, ett⟩ := herr e7 he7
    rw [eσ] at hs hr'
    have d1 : DoneG c σ0 s0 st pn t1.2 :=
      ⟨σ0, _, hs, hr', ett, grow_refl σ0 pn, fun hb f0 => new_fl hc hb hr f0 h1⟩
    obtain ⟨r45, h45, hd⟩ := Rust.bind_eq_ok hd
    cases hd
    obtain ⟨k45, e45⟩ := doneG_kOnlyK (f := drop_SpawnOptions opts) d1 (hdrop_SpawnOptions opts) h45
    have E := e45.trans e1
    exact ⟨.none, spFr_same (kept_table E) (kept_strong E) (kept_mm E) (kept_pid E), Or.inl ⟨rfl, k45⟩⟩

theorem spawn_j {image : Mm.Image} {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {limit : UInt64} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} (hr : Mmu.Rel c.mmu σ0 (mmuSt st) s0) (hfresh : σ0.procs pn = .none)
    (hB : BufsK σ0 st.bufs)
    (hd : Mm.spawn.j c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu
      Builder_spawn_process_main join_handle_thread set_session FdTable_new Output_file FdTable_set File_console
      resolve_program Inode_with_data drop_Inode u16_at u64_at u32_at image argv opts limit st = .ok r) :
    SpEnd c σ0 s0 st pn r.2 := by
  unfold Mm.spawn.j at hd
  obtain ⟨t, ht, hd⟩ := Rust.bind_eq_ok hd
  unfold Mm.count at ht
  cases ht
  rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
  · obtain ⟨r1, h1, hd⟩ := Rust.bind_eq_ok hd
    cases hd
    obtain ⟨k1, e1⟩ := doneG_kOnlyK (f := drop_SpawnOptions opts) (doneG_rel (pn := pn) hr) (hdrop_SpawnOptions opts) h1
    exact ⟨.none, spFr_same (kept_table e1) (kept_strong e1) (kept_mm e1) (kept_pid e1), Or.inl ⟨rfl, k1⟩⟩
  · rcases opt_ok hd with ⟨v, _, hd⟩ | ⟨_, hd⟩
    · exact spawn_j1 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) (hclone_FdTable := hclone_FdTable) (hFdTable_new := hFdTable_new) (hOutput_file := hOutput_file) (hFdTable_set := hFdTable_set) (hFile_console := hFile_console) (hresolve_program := hresolve_program) (hInode_with_data := hInode_with_data) (hdrop_Inode := hdrop_Inode) (h16 := h16) (h64 := h64) (h32 := h32) (pn := pn) hr hfresh hB hd
    · exact spawn_j1 (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) (hclone_FdTable := hclone_FdTable) (hFdTable_new := hFdTable_new) (hOutput_file := hOutput_file) (hFdTable_set := hFdTable_set) (hFile_console := hFile_console) (hresolve_program := hresolve_program) (hInode_with_data := hInode_with_data) (hdrop_Inode := hdrop_Inode) (h16 := h16) (h64 := h64) (h32 := h32) (pn := pn) hr hfresh hB hd

/-- **What `process::spawn` leaves** (`SpEnd`): every run that returns, from
a state in `Mmu.Rel` with kernel-owned buffers and a process id `pn` not in
use, is a run of accepted `Steps` keeping `Mmu.Rel` and the free list,
leaving `TTBR0_EL1` and every other address space alone; it adds at most
the new process to the table, referenced by the table and its new thread,
with its memory map the handle of `pn`'s address space, and changes no
other process object but for memory maps dropped with their last
reference. -/
theorem spawn_end {image : Mm.Image} {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} (hr : Mmu.Rel c.mmu σ0 (mmuSt st) s0) (hfresh : σ0.procs pn = .none)
    (hB : BufsK σ0 st.bufs)
    (hd : Mm.spawn c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu
      Builder_spawn_process_main join_handle_thread set_session FdTable_new Output_file FdTable_set File_console
      resolve_program Inode_with_data drop_Inode u16_at u64_at u32_at image argv opts st = .ok r) :
    SpEnd c σ0 s0 st pn r.2 := by
  unfold Mm.spawn at hd
  rcases ite_ok hd with ⟨_, hd⟩ | ⟨_, hd⟩
  · exact spawn_j (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) (hclone_FdTable := hclone_FdTable) (hFdTable_new := hFdTable_new) (hOutput_file := hOutput_file) (hFdTable_set := hFdTable_set) (hFile_console := hFile_console) (hresolve_program := hresolve_program) (hInode_with_data := hInode_with_data) (hdrop_Inode := hdrop_Inode) (h16 := h16) (h64 := h64) (h32 := h32) hr hfresh hB hd
  · obtain ⟨t44, _, hd⟩ := Rust.bind_eq_ok hd
    exact spawn_j (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) (hclone_FdTable := hclone_FdTable) (hFdTable_new := hFdTable_new) (hOutput_file := hOutput_file) (hFdTable_set := hFdTable_set) (hFile_console := hFile_console) (hresolve_program := hresolve_program) (hInode_with_data := hInode_with_data) (hdrop_Inode := hdrop_Inode) (h16 := h16) (h64 := h64) (h32 := h32) hr hfresh hB hd

/-- **`process::spawn` is accepted**: every run of `spawn` that returns, from
a state in `Mmu.Rel` with kernel-owned buffers and a process id `pn` not in
use, is a run of accepted
`Steps` keeping `Mmu.Rel`, under the contracts of its opaque functions. -/
theorem spawn_done {image : Mm.Image} {argv : List Rust.Slice} {opts : Mm.SpawnOptions} {st : Mm.St}
    {r : Rust.Result UInt32 Mm.Errno × Mm.St} (hr : Mmu.Rel c.mmu σ0 (mmuSt st) s0) (hfresh : σ0.procs pn = .none)
    (hB : BufsK σ0 st.bufs)
    (hd : Mm.spawn c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu
      Builder_spawn_process_main join_handle_thread set_session FdTable_new Output_file FdTable_set File_console
      resolve_program Inode_with_data drop_Inode u16_at u64_at u32_at image argv opts st = .ok r) :
    Done c σ0 s0 r.2 :=
  spEnd_done (spawn_end (hc := hc) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hdrop_FdTable := hdrop_FdTable) (hFdTable_clear := hFdTable_clear) (hdrop_File := hdrop_File) (hjoin_handle_thread := hjoin_handle_thread) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hProcess_killed := hProcess_killed) (hProcess_pgid := hProcess_pgid) (hProcess_status := hProcess_status) (hset_session := hset_session) (hProcess_parent := hProcess_parent) (halloc_pid := halloc_pid) (hclone_FdTable := hclone_FdTable) (hFdTable_new := hFdTable_new) (hOutput_file := hOutput_file) (hFdTable_set := hFdTable_set) (hFile_console := hFile_console) (hresolve_program := hresolve_program) (hInode_with_data := hInode_with_data) (hdrop_Inode := hdrop_Inode) (h16 := h16) (h64 := h64) (h32 := h32) hr hfresh hB hd)

end


end PtOs.MmRust
