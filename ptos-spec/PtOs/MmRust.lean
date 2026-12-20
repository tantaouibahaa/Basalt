/-!
# The memory map of a process, translated from Rust

`PtOs.Generated.Mm` is pt-os's `os/src/mm.rs` (with the error numbers of
`os/src/errno.rs`) as `basalt-rust` translates it: a process's memory map
`Mm` over an `AddressSpace` of `mmu.rs` (whose translation, refinement
and drop are `PtOs.Mmu`'s), `map_region`, `sbrk`, and the checked copies
between user and kernel memory. This file proves what isolation needs of
them (`ptos-spec/ASSUMPTIONS.md`, "The memory system calls").

* `Reach c σ₀ s₀ st₀ p a st`: from the machine state `s₀` related to `σ₀`
  (`Mmu.Rel`), the state `st` (with `a` the address space's handle) is
  reached by a run of accepted `Steps` that issued no `msr ttbr0_el1`
  (`NoTtbr`), keeps `Mmu.Rel`, keeps `a` the handle of `p`'s address space,
  and changes no other address space and no frame of another
  (`Others`). `reach_map`, `reach_unmap`: each `AddressSpace::map` and
  `unmap` call extends such a run (by `Mmu.map_refines`,
  `Mmu.unmap_refines`). `reach_ttbr0`: such a run leaves `TTBR0_EL1`
  alone; `reach_owner`: a frame `p` owns at its end belonged to no other
  address space at its start.
* `map_region_reach`, `sbrk_reach`: every run of `Mm::map_region` and
  `Mm::sbrk` that returns, from a state in `Mmu.Rel` with a live handle,
  is such a run, whatever it returns (the rollback on a failed `map`
  included): page tables change only through `map_refines`/`unmap_refines`
  steps, `TTBR0` not at all, and only `p`'s address space.
* `translate_spec`: `Mm::translate(va)` reads the process's own tables: a
  physical address it returns lies in a frame mapped at `va`'s page, so
  owned by `p`. `check_spec`, `check_vmas`: `Mm::check` fails only with
  `EFAULT`, and succeeds only if every byte of the range is in a VMA
  (writable for a write).
* `copy_raw_spec`: the chunks `copy_raw` hands its closure each lie in
  one frame `p` maps at the chunk's user address.
  `copy_to_user_spec`, `write_unchecked_spec`: the copies to user memory
  write only bytes of frames `p` owns, and are accepted steps; they return
  `Ok` or `EFAULT`. `copy_from_user_spec`: the copy from user memory
  writes only the kernel buffer, and on `Ok` each byte of it is the byte of
  `p`'s frame mapped at the corresponding user address.
* `new_spec`: `Mm::new` is `Mmu.new_refines`. `fresh_user_frame`: a run
  changing only the new process's address space maps there only frames
  that were free (or its own) before `Mm::new`: so `spawn`'s loader
  (`write_unchecked` into the new `Mm`) writes only the new process's
  frames.
* `exit_mm_steps`, `exit_tcb`: the memory part of `exit_process`
  (`os/src/process.rs:474-478`: `set_address_space(0)`, then the `Mm`'s
  drop, whose drop glue is `Drop for AddressSpace`) is a run of accepted
  steps to `(σ.destroy p).freeAsid P.asid`, freeing exactly the address
  space's frames and ASID (`Mmu.drop_refines`), and afterwards no thread's
  saved `TTBR0` names the destroyed address space (`TcbTtbrOk`), given that
  only the exiting thread had it.
* `spawn_rollback`: `spawn`'s error paths. `Mm::new`, a run on the new
  address space alone (`Local`: `local_map_region`,
  `local_write_unchecked`, `local_trans`) and the drop of the never-loaded
  address space, under whatever tables the spawning thread has loaded
  (`KStep.destroy` accepts any but the destroyed address space's,
  `fresh_not_loaded`), are a run of accepted steps from `σ` back to
  `σ.destroy p` (`σ` itself if no frame was `p`'s, `destroy_unused`),
  with `TTBR0_EL1` unchanged.
-/

import PtOs.Generated.Mm
import PtOs.MmuNew
import PtOs.MmuDrop
import PtOs.El1Rust
import PtOs.MmuTotal

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## Generic shapes -/

theorem ite_ok {β : Type} {c : Prop} [Decidable c] {a b : Rust.Out β} {r : β} (h : (if c then a else b) = .ok r) :
    (c ∧ a = .ok r) ∨ (¬c ∧ b = .ok r) := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h
    exact Or.inr ⟨hc, h⟩

theorem res_ok {α ε β : Type} {o : Rust.Result α ε} {a : α → Rust.Out β} {b : ε → Rust.Out β} {r : β}
    (h : @Rust.Result.rec α ε (fun _ => Rust.Out β) a b o = .ok r) :
    (∃ x, o = .ok x ∧ a x = .ok r) ∨ (∃ e, o = .err e ∧ b e = .ok r) := by
  cases o with
  | ok x => exact Or.inl ⟨x, rfl, h⟩
  | err e => exact Or.inr ⟨e, rfl, h⟩

/-- What holds of a loop body's outcome: `I` of the state it goes on
with, `J` of the result it returns. -/
def CtlOk {α ρ : Type} (I : α → Prop) (J : ρ → Prop) : Rust.Ctl α ρ → Prop
  | .next s => I s
  | .brk s => I s
  | .ret r => J r

theorem loopN_ok {σ ρ : Type} {m : σ → Nat} {I : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    (hb : ∀ s r, I s → body s = .ok r → CtlOk I J r) (n : Nat) :
    ∀ (s : σ) (r : Rust.Ctl σ ρ), I s → Rust.loopN m n s body = .ok r → CtlOk I J r := by
  induction n with
  | zero =>
    intro s r _ h
    cases h
  | succ n ih =>
    intro s r hs h
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb s c1 hs h1
    cases c1 with
    | next s' =>
      rcases ite_ok h2 with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact ih s' r hc h3
      · cases h3
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

theorem loopDec_ok {σ ρ : Type} {m : σ → Nat} {I : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    {s : σ} {r : Rust.Ctl σ ρ} (h : Rust.loopDec m s body = .ok r) (hs : I s)
    (hb : ∀ s r, I s → body s = .ok r → CtlOk I J r) : CtlOk I J r :=
  loopN_ok hb _ s r hs h

theorem loopThen_ok {α ρ β : Type} {I : α → Prop} {J : ρ → Prop} {P : β → Prop} {c : Rust.Ctl α ρ}
    {k : α → Rust.Out β} {ret : ρ → Rust.Out β} {r : β} (h : Rust.loopThen c k ret = .ok r) (hc : CtlOk I J c)
    (hk : ∀ s r, I s → k s = .ok r → P r) (hr : ∀ x r, J x → ret x = .ok r → P r) : P r := by
  cases c with
  | next s => exact hk s r hc h
  | brk s => exact hk s r hc h
  | ret x => exact hr x r hc h

/-! ## The page-table code's part of the state -/

/-- The page-table code's part of `Mm.St` (all of it but the heap). -/
def mmuSt (st : Mm.St) : Mmu.St := { ASIDS := st.ASIDS, POOL := st.POOL, mem := st.mem, asm := st.asm }

/-- `st` after a call of the page-table code that left `m`. -/
def wb (st : Mm.St) (m : Mmu.St) : Mm.St := { st with ASIDS := m.ASIDS, POOL := m.POOL, mem := m.mem, asm := m.asm }

theorem mmuSt_wb (st : Mm.St) (m : Mmu.St) : mmuSt (wb st m) = m := rfl

/-! ## Runs that touch one address space -/

/-- No `msr ttbr0_el1` among the instructions. -/
def NoTtbr : List Rust.Arm.Insn → Prop
  | [] => True
  | .msrTtbr0 _ :: _ => False
  | _ :: is => NoTtbr is

theorem noTtbr_append : ∀ (a b : List Rust.Arm.Insn), NoTtbr a → NoTtbr b → NoTtbr (a ++ b)
  | [], _, _, hb => hb
  | .dsbIshst :: is, b, ha, hb => noTtbr_append is b ha hb
  | .dsbIsh :: is, b, ha, hb => noTtbr_append is b ha hb
  | .isb :: is, b, ha, hb => noTtbr_append is b ha hb
  | .tlbiVae1is _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .tlbiAside1is _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .tlbiVmalle1is :: is, b, ha, hb => noTtbr_append is b ha hb
  | .msrTtbr0 _ :: _, _, ha, _ => absurd ha id
  | .dcCvau _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .icIalluis :: is, b, ha, hb => noTtbr_append is b ha hb
  | .daifSet _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .daifClr _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .msrDaif _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .msrCntpCval _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .msrCntpCtl _ :: is, b, ha, hb => noTtbr_append is b ha hb
  | .msrTpidr _ :: is, b, ha, hb => noTtbr_append is b ha hb

/-- Instructions without `msr ttbr0_el1` leave `TTBR0_EL1` alone. -/
theorem noTtbr_ttbr0 : ∀ (l : List Rust.Arm.Insn) (s : State), NoTtbr l → (Rust.Arm.run l s).sys.TTBR0_EL1 = s.sys.TTBR0_EL1
  | [], _, _ => rfl
  | .dsbIshst :: is, s, h => noTtbr_ttbr0 is _ h
  | .dsbIsh :: is, s, h => noTtbr_ttbr0 is _ h
  | .isb :: is, s, h => noTtbr_ttbr0 is _ h
  | .tlbiVae1is _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .tlbiAside1is _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .tlbiVmalle1is :: is, s, h => noTtbr_ttbr0 is _ h
  | .msrTtbr0 _ :: _, _, h => absurd h id
  | .dcCvau _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .icIalluis :: is, s, h => noTtbr_ttbr0 is _ h
  | .daifSet _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .daifClr _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .msrDaif _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .msrCntpCval _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .msrCntpCtl _ :: is, s, h => noTtbr_ttbr0 is _ h
  | .msrTpidr _ :: is, s, h => noTtbr_ttbr0 is _ h

/-- From `σ` to `σ'` only address space `p` changed: the kernel's tables,
every other address space and every frame of another address space are
as they were. -/
structure Others (σ σ' : Sys) (p : Nat) : Prop where
  K : σ'.K = σ.K
  procs : ∀ q, q ≠ p → σ'.procs q = σ.procs q
  owner : ∀ x q, q ≠ p → (σ.owner x).belongs q = true → σ'.owner x = σ.owner x
  /-- A frame whose owner changed was free or `p`'s. -/
  chg : ∀ x, σ.owner x = σ'.owner x ∨ σ.owner x = .free ∨ (σ.owner x).belongs p = true
  /-- … and is now free or `p`'s. -/
  into : ∀ x, σ'.owner x = σ.owner x ∨ σ'.owner x = .free ∨ (σ'.owner x).belongs p = true
  /-- No ASID was allocated or freed. -/
  asid : σ'.asidUsed = σ.asidUsed
  /-- `p` stays live, with its ASID and its L1 table. -/
  pasid : ∀ P, σ.procs p = .some P → ∃ P', σ'.procs p = .some P' ∧ P'.asid = P.asid ∧ P'.l1 = P.l1

theorem others_refl (σ : Sys) (p : Nat) : Others σ σ p :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl, rfl, fun P h => ⟨P, h, rfl, rfl⟩⟩

theorem others_trans {σ1 σ2 σ3 : Sys} {p : Nat} (h1 : Others σ1 σ2 p) (h2 : Others σ2 σ3 p) : Others σ1 σ3 p := by
  refine ⟨h2.K.trans h1.K, fun q hq => (h2.procs q hq).trans (h1.procs q hq), fun x q hq hx => ?_, fun x => ?_,
    fun x => ?_, h2.asid.trans h1.asid, fun P h => ?_⟩
  · rw [h2.owner x q hq (by rw [h1.owner x q hq hx]; exact hx), h1.owner x q hq hx]
  · rcases h1.chg x with e | e
    · rcases h2.chg x with e2 | e2
      · exact Or.inl (e.trans e2)
      · rw [e]
        exact Or.inr e2
    · exact Or.inr e
  · rcases h2.into x with e | e
    · rcases h1.into x with e1 | e1
      · exact Or.inl (e.trans e1)
      · rw [e]
        exact Or.inr e1
    · exact Or.inr e
  · obtain ⟨P1, h1p, e1, l1⟩ := h1.pasid P h
    obtain ⟨P2, h2p, e2, l2⟩ := h2.pasid P1 h1p
    exact ⟨P2, h2p, e2.trans e1, l2.trans l1⟩

/-- A frame free or owned by `p` belongs to no other address space. -/
theorem not_other {o : Owner} {p q : Nat} (h : o = .free ∨ o.belongs p = true) (hq : q ≠ p) : o.belongs q = false := by
  rcases h with h | h
  · rw [h]
    rfl
  · cases hb : o.belongs q with
    | false => rfl
    | true => exact absurd (belongs_unique hb h) hq

theorem others_upd {σ : Sys} {p : Nat} {P' : Proc} {x : Nat} {o : Owner} (hx : σ.owner x = .free ∨ (σ.owner x).belongs p = true)
    (ho : o = .free ∨ o.belongs p = true) (hP : ∀ P, σ.procs p = .some P → P'.asid = P.asid ∧ P'.l1 = P.l1) :
    Others σ { σ with procs := upd σ.procs p (.some P'), owner := upd σ.owner x o } p := by
  refine ⟨rfl, fun q hq => upd_ne _ _ hq, fun y q hq hy => ?_, fun y => ?_, fun y => ?_, rfl,
    fun P h => ⟨P', upd_eq _ _ _, hP P h⟩⟩
  · by_cases e : y = x
    · subst e
      rw [not_other hx hq] at hy
      cases hy
    · exact upd_ne _ _ e
  · by_cases e : y = x
    · rw [e]
      exact Or.inr hx
    · exact Or.inl (upd_ne _ _ e).symm
  · by_cases e : y = x
    · show upd σ.owner x o y = _ ∨ upd σ.owner x o y = _ ∨ (upd σ.owner x o y).belongs p = true
      rw [e, upd_eq]
      exact Or.inr ho
    · exact Or.inl (upd_ne _ _ e)

theorem others_allocL3 {σ : Sys} {p : Nat} {P : Proc} {j t : Nat} (pre : AllocL3Pre σ p P j t) : Others σ (σ.allocL3 p P j t) p :=
  others_upd (Or.inl pre.free) (Or.inr (belongs_self_l3 p j)) (fun P0 h0 => by
    rw [pre.live] at h0
    injection h0 with e
    rw [← e]
    exact ⟨rfl, rfl⟩)

theorem others_mapLeaf {σ : Sys} {p : Nat} {P : Proc} {j k f : Nat} {r : Perms} (pre : MapLeafPre σ p P j k f r) :
    Others σ (σ.mapLeaf p P j k f r) p :=
  others_upd (Or.inl pre.free) (Or.inr (belongs_self_user p)) (fun P0 h0 => by
    rw [pre.live] at h0
    injection h0 with e
    rw [← e]
    exact ⟨rfl, rfl⟩)

theorem others_unmap {σ : Sys} {p : Nat} {P : Proc} {j k f : Nat} {r : Perms} (hi : Inv σ) (pre : UnmapPre σ p P j k f r) :
    Others σ (σ.unmap p P j k f) p := by
  have h := (hi.procs p P pre.live).page_own _ _ f r pre.mapped
  refine others_upd (Or.inr ?_) (Or.inl rfl) (fun P0 h0 => ?_)
  · rw [h]
    exact belongs_self_user p
  · rw [pre.live] at h0
    injection h0 with e
    rw [← e]
    exact ⟨rfl, rfl⟩

/-- The instructions neither read nor write memory. -/
theorem run_with_mem : ∀ (l : List Rust.Arm.Insn) (t : State) (x y : BitVec 64 → BitVec 8),
    { Rust.Arm.run l { t with mem := x } with mem := y } = { Rust.Arm.run l t with mem := y }
  | [], _, _, _ => rfl
  | i :: is, t, x, y => by
    have e : i.exec { t with mem := x } = { i.exec t with mem := x } := by cases i <;> rfl
    show { Rust.Arm.run is (i.exec { t with mem := x }) with mem := y } = { Rust.Arm.run is (i.exec t) with mem := y }
    rw [e]
    exact run_with_mem is (i.exec t) x y

theorem after_after (s : State) (l l' : List Rust.Arm.Insn) (m m' : Mmu.St) :
    Mmu.after l' (Mmu.after l s m) m' = Mmu.after (l ++ l') s m' := by
  show { Rust.Arm.run l' { Rust.Arm.run l s with mem := armMem m.mem } with mem := armMem m'.mem } =
    { Rust.Arm.run (l ++ l') s with mem := armMem m'.mem }
  rw [Rust.Arm.run_append]
  exact run_with_mem l' (Rust.Arm.run l s) (armMem m.mem) (armMem m'.mem)

/-- The frame allocator's free list intact and the ASID allocator's
counters right: what `Mmu.RelF` adds to `Mmu.Rel`. -/
def FL (c : Mm.Ctx) (st : Mm.St) : Prop := Frame.FreeList c.mmu.frame st.POOL st.mem ∧ Mmu.AsidCtr c.mmu st.ASIDS

/-- A change of memory that leaves both allocators alone and no frame the
model has free keeps the free list (`Frame.freeList_owner`). -/
theorem fl_mem {c : Mm.Ctx} {σ : Sys} {s : State} {st cur : Mm.St} (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hf : FL c st)
    (hp : cur.POOL = st.POOL) (ha : cur.ASIDS = st.ASIDS) (hm : ∀ x, σ.owner (x / 4096) = .free → cur.mem x = st.mem x) :
    FL c cur := by
  refine ⟨?_, by rw [ha]; exact hf.2⟩
  rw [hp]
  exact Frame.freeList_owner hr.pool hr.coupled hf.1 hm

theorem fl_congr {c : Mm.Ctx} {st st' : Mm.St} (h : FL c st) (e : mmuSt st' = mmuSt st) : FL c st' := by
  have e1 : st'.POOL = st.POOL := congrArg Mmu.St.POOL e
  have e2 : st'.mem = st.mem := congrArg Mmu.St.mem e
  have e3 : st'.ASIDS = st.ASIDS := congrArg Mmu.St.ASIDS e
  exact ⟨by rw [e1, e2]; exact h.1, by rw [e3]; exact h.2⟩

/-- From `s₀`, related to `σ₀` with `st₀`, the state `st` with the handle
`a` of `p`'s address space is reached by accepted `Steps` that issued no
`msr ttbr0_el1` and changed only `p`'s address space. -/
def Reach (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (p : Nat) (a : Mmu.AddressSpace) (st : Mm.St) : Prop :=
  ∃ (σ : Sys) (P : Proc) (l : List Rust.Arm.Insn), st.asm = st0.asm ++ l ∧ NoTtbr l ∧
    Steps σ0 s0 σ (Mmu.after l s0 (mmuSt st)) ∧ Mmu.Rel c.mmu σ (mmuSt st) (Mmu.after l s0 (mmuSt st)) ∧
    Mmu.Handle σ p P a ∧ Others σ0 σ p ∧ (FL c st0 → FL c st)

theorem reach_refl {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {p : Nat} {P : Proc} {a : Mmu.AddressSpace}
    (hr : Mmu.Rel c.mmu σ0 (mmuSt st0) s0) (hh : Mmu.Handle σ0 p P a) : Reach c σ0 s0 st0 p a st0 := by
  obtain ⟨hs, hr'⟩ := Mmu.rel_same hr
  exact ⟨σ0, P, [], (List.append_nil _).symm, True.intro, hs, hr', hh, others_refl σ0 p, id⟩

/-- The heap is not part of the relation. -/
theorem reach_heap {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : Reach c σ0 s0 st0 p a st) (hp : Rust.Heap) : Reach c σ0 s0 st0 p a { st with heap := hp } := h

/-- One `AddressSpace::map` call extends the run (`Mmu.map_refines`). -/
theorem reach_map {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat}
    {a a' : Mmu.AddressSpace} {va : UInt64} {perms : Mmu.PagePerms} {r : Rust.Result UInt64 Mmu.VmError} {m : Mmu.St}
    (h : Reach c σ0 s0 st0 p a st) (hm : Mmu.AddressSpace.map c.mmu a va perms (mmuSt st) = .ok (r, a', m)) :
    Reach c σ0 s0 st0 p a' (wb st m) := by
  obtain ⟨σ, P, l, hasm, hl, hs, hr, hh, ho, hfl⟩ := h
  obtain ⟨σ1, P1, σ', P', ins, hasm', _, hs', hr', hh', _, hcase, hok, herr⟩ := Mmu.map_refines hc hr hh hm
  rw [after_after] at hs' hr'
  have hins : NoTtbr ins := by
    cases r with
    | ok pa => rw [(hok pa rfl).1]; exact True.intro
    | err e => rw [(herr e rfl).1]; exact True.intro
  have ho1 : Others σ σ1 p := by
    rcases hcase with ⟨e, _⟩ | ⟨t, pre, e, _⟩
    · rw [e]
      exact others_refl σ p
    · rw [e]
      exact others_allocL3 pre
  have ho' : Others σ σ' p := by
    cases r with
    | ok pa =>
      obtain ⟨_, _, _, f, _, pre, e⟩ := hok pa rfl
      rw [e]
      exact others_trans ho1 (others_mapLeaf pre)
    | err e =>
      rw [(herr e rfl).2.1]
      exact ho1
  have hfl' : FL c st0 → FL c (wb st m) := fun f0 => by
    have f := hfl f0
    obtain ⟨hf, ha⟩ := Mmu.map_keeps hc hr hh f.1 hm
    exact ⟨hf, by show Mmu.AsidCtr c.mmu m.ASIDS; rw [ha]; exact f.2⟩
  refine ⟨σ', P', l ++ ins, ?_, noTtbr_append l ins hl hins, Mmu.steps_trans hs hs', hr', hh', others_trans ho ho', hfl'⟩
  show m.asm = st0.asm ++ (l ++ ins)
  rw [hasm', ← List.append_assoc]
  show st.asm ++ ins = _
  rw [hasm]

/-- One `AddressSpace::unmap` call extends the run (`Mmu.unmap_refines`). -/
theorem reach_unmap {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat}
    {a a' : Mmu.AddressSpace} {va : UInt64} {b : Bool} {m : Mmu.St}
    (h : Reach c σ0 s0 st0 p a st) (hm : Mmu.AddressSpace.unmap c.mmu a va (mmuSt st) = .ok (b, a', m)) :
    Reach c σ0 s0 st0 p a' (wb st m) := by
  obtain ⟨σ, P, l, hasm, hl, hs, hr, hh, ho, hfl⟩ := h
  obtain ⟨σ', P', ins, hasm', _, hs', hr', hh', hf, ht⟩ := Mmu.unmap_refines hc hr hh hm
  rw [after_after] at hs' hr'
  have hins : NoTtbr ins := by
    cases b with
    | false => rw [(hf rfl).2.1]; exact True.intro
    | true =>
      obtain ⟨_, _, _, _, _, _, e, _⟩ := ht rfl
      rw [e]
      exact True.intro
  have ho' : Others σ σ' p := by
    cases b with
    | false =>
      rw [(hf rfl).1]
      exact others_refl σ p
    | true =>
      obtain ⟨_, f, r, x, pre, e, _⟩ := ht rfl
      rw [e]
      exact others_unmap hr.good.inv pre
  have hfl' : FL c st0 → FL c (wb st m) := fun f0 => by
    have f := hfl f0
    obtain ⟨hf, ha⟩ := Mmu.unmap_keeps hc hr hh f.1 hm
    exact ⟨hf, by show Mmu.AsidCtr c.mmu m.ASIDS; rw [ha]; exact f.2⟩
  refine ⟨σ', P', l ++ ins, ?_, noTtbr_append l ins hl hins, Mmu.steps_trans hs hs', hr', hh', others_trans ho ho', hfl'⟩
  show m.asm = st0.asm ++ (l ++ ins)
  rw [hasm', ← List.append_assoc]
  show st.asm ++ ins = _
  rw [hasm]

/-! ## `map_region` -/

/-- `Mm::map_region` (`mm.rs:138-155`) from a reached state: every run that
returns, `Ok` or `Err` (after rolling back the pages it mapped), reaches
its final state by such a run. -/
theorem map_region_reach' {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st0 st st' : Mm.St}
    {p : Nat} {m m' : Mm.Mm} {start end_ : UInt64} {perms : Mmu.PagePerms} {kind : Mm.VmaKind}
    {r : Rust.Result Unit Mm.Errno} (h0 : Reach c σ s st0 p m.space st)
    (h : Mm.Mm.map_region c m start end_ perms kind st = .ok (r, m', st')) : Reach c σ s st0 p m'.space st' := by
  unfold Mm.Mm.map_region at h
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact h0
  obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
  have c10 : CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => Reach c σ s st0 p x.1.space x.2.2)
      (fun x : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) t10 := by
    refine loopDec_ok h10 h0 ?_
    intro x r hx hb
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · obtain ⟨t4, h4, hb⟩ := Rust.bind_eq_ok hb
      have k4 := reach_map hc hx h4
      rcases res_ok hb with ⟨y, _, hb⟩ | ⟨e, _, hb⟩
      · obtain ⟨t9, _, hb⟩ := Rust.bind_eq_ok hb
        cases hb
        exact k4
      · obtain ⟨t8, h8, hb⟩ := Rust.bind_eq_ok hb
        have c8 : CtlOk (fun z : Mm.Mm × UInt64 × Mm.St => Reach c σ s st0 p z.1.space z.2.2)
            (fun z : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p z.2.1.space z.2.2) t8 := by
          refine loopDec_ok h8 k4 ?_
          intro z q hz hq
          rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
          · obtain ⟨t5, _, hq⟩ := Rust.bind_eq_ok hq
            obtain ⟨t6, h6, hq⟩ := Rust.bind_eq_ok hq
            have k6 := reach_unmap hc hz h6
            cases hq
            exact k6
          · cases hq
            exact hz
        refine loopThen_ok (P := fun w : Rust.Ctl (Mm.Mm × UInt64 × Mm.St) (Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St) =>
          CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => Reach c σ s st0 p x.1.space x.2.2)
            (fun x : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) w) hb c8 ?_ ?_
        · intro z w hz hw
          obtain ⟨t7, _, hw⟩ := Rust.bind_eq_ok hw
          cases hw
          exact hz
        · intro z w hz hw
          cases hw
          exact hz
    · cases hb
      exact hx
  refine loopThen_ok (P := fun x : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) h c10 ?_ ?_
  · intro z w hz hw
    obtain ⟨hp, _, hw⟩ := Rust.bind_eq_ok hw
    cases hw
    exact reach_heap hz hp
  · intro z w hz hw
    cases hw
    exact hz

/-! ## `sbrk` -/

/-- A state with the same page-table part is reached as well. -/
theorem reach_congr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : Reach c σ0 s0 st0 p a st) (e : mmuSt st' = mmuSt st) : Reach c σ0 s0 st0 p a st' := by
  obtain ⟨σ, P, l, hasm, hl, hs, hr, hh, ho, hfl⟩ := h
  refine ⟨σ, P, l, ?_, hl, ?_, ?_, hh, ho, fun f0 => fl_congr (hfl f0) e⟩
  · show (mmuSt st').asm = _
    rw [e]
    exact hasm
  · rw [e]
    exact hs
  · rw [e]
    exact hr

/-- The loops of `sbrk` (`mm.rs:263-283`, the join point after the limit
checks): mapping up to the new top (rolling back on failure), unmapping
down from the old one, and the heap VMA's end and the break updated. -/
theorem sbrk_j_reach {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st0 st st' : Mm.St}
    {p : Nat} {m m' : Mm.Mm} {old new old_top new_top : UInt64} {r : Rust.Result UInt64 Mm.Errno}
    (h0 : Reach c σ s st0 p m.space st) (h : Mm.Mm.sbrk.j c m old new old_top new_top st = .ok (r, m', st')) :
    Reach c σ s st0 p m'.space st' := by
  unfold Mm.Mm.sbrk.j at h
  obtain ⟨t14, h14, h⟩ := Rust.bind_eq_ok h
  have c14 : CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => Reach c σ s st0 p x.1.space x.2.2)
      (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) t14 := by
    refine loopDec_ok h14 h0 ?_
    intro x r hx hb
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · obtain ⟨t4, h4, hb⟩ := Rust.bind_eq_ok hb
      have k4 := reach_map hc hx h4
      rcases res_ok hb with ⟨y, _, hb⟩ | ⟨e, _, hb⟩
      · obtain ⟨t9, _, hb⟩ := Rust.bind_eq_ok hb
        cases hb
        exact k4
      · obtain ⟨t8, h8, hb⟩ := Rust.bind_eq_ok hb
        have c8 : CtlOk (fun z : Mm.Mm × UInt64 × Mm.St => Reach c σ s st0 p z.1.space z.2.2)
            (fun z : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p z.2.1.space z.2.2) t8 := by
          refine loopDec_ok h8 k4 ?_
          intro z q hz hq
          rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
          · obtain ⟨t5, _, hq⟩ := Rust.bind_eq_ok hq
            obtain ⟨t6, h6, hq⟩ := Rust.bind_eq_ok hq
            have k6 := reach_unmap hc hz h6
            cases hq
            exact k6
          · cases hq
            exact hz
        refine loopThen_ok (P := fun w : Rust.Ctl (Mm.Mm × UInt64 × Mm.St) (Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St) =>
          CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => Reach c σ s st0 p x.1.space x.2.2)
            (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) w) hb c8 ?_ ?_
        · intro z w hz hw
          obtain ⟨t7, _, hw⟩ := Rust.bind_eq_ok hw
          cases hw
          exact hz
        · intro z w hz hw
          cases hw
          exact hz
    · cases hb
      exact hx
  refine loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) h c14 ?_ ?_
  · intro z w hz hw
    obtain ⟨t13, h13, hw⟩ := Rust.bind_eq_ok hw
    have c13 : CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => Reach c σ s st0 p x.1.space x.2.2)
        (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) t13 := by
      refine loopDec_ok h13 hz ?_
      intro x q hx hq
      rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · obtain ⟨t11, h11, hq⟩ := Rust.bind_eq_ok hq
        have k11 := reach_unmap hc hx h11
        obtain ⟨t12, _, hq⟩ := Rust.bind_eq_ok hq
        cases hq
        exact k11
      · cases hq
        exact hx
    refine loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) hw c13 ?_ ?_
    · intro y v hy hv
      cases hv
      exact hy
    · intro y v hy hv
      cases hv
      exact hy
  · intro z w hz hw
    cases hw
    exact hz

/-- `Mm::sbrk` (`mm.rs:249-284`) from a reached state: every run that
returns reaches its final state by such a run, given that the two
policy functions it calls (`max_process_pages`, `user_frames_available`:
reads of the frame allocator's statistics, not translated) change no
page-table state. -/
theorem sbrk_reach' {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st0 st st' : Mm.St}
    {p : Nat} {m m' : Mm.Mm} {incr : UInt64} {r : Rust.Result UInt64 Mm.Errno}
    {mpp : Mm.St → Rust.Out (UInt64 × Mm.St)} {ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    (hmpp : ∀ x q, mpp x = .ok q → mmuSt q.2 = mmuSt x) (hufa : ∀ n x q, ufa n x = .ok q → mmuSt q.2 = mmuSt x)
    (h0 : Reach c σ s st0 p m.space st) (h : Mm.Mm.sbrk c mpp ufa m incr st = .ok (r, m', st')) :
    Reach c σ s st0 p m'.space st' := by
  unfold Mm.Mm.sbrk at h
  rcases res_ok h with ⟨nw, _, h⟩ | ⟨e, _, h⟩
  · rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact h0
    obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t15, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t16, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t17, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t18, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t19, h19, h⟩ := Rust.bind_eq_ok h
      have k19 := reach_congr h0 (hmpp _ _ h19)
      obtain ⟨t21, h21, h⟩ := Rust.bind_eq_ok h
      have k21 : Reach c σ s st0 p m.space t21.2 := by
        rcases ite_ok h21 with ⟨_, h21⟩ | ⟨_, h21⟩
        · cases h21
          exact k19
        · obtain ⟨t20, h20, h21⟩ := Rust.bind_eq_ok h21
          cases h21
          exact reach_congr k19 (hufa _ _ _ h20)
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
        exact k21
      · exact sbrk_j_reach hc k21 h
    · exact sbrk_j_reach hc h0 h
  · cases h
    exact h0

/-! ## `translate`: the process's own tables -/

theorem opt_ok {α β : Type} {o : Option α} {a : α → Rust.Out β} {b : Rust.Out β} {r : β}
    (h : @Option.rec α (fun _ => Rust.Out β) b a o = .ok r) : (∃ x, o = .some x ∧ a x = .ok r) ∨ (o = .none ∧ b = .ok r) := by
  cases o with
  | some x => exact Or.inl ⟨x, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

/-- `AddressSpace::translate(va)` (`mmu.rs:513-522`) reads `p`'s tables and
changes nothing: an address it returns is in the frame the model maps at
`va`'s page, at `va`'s offset. -/
theorem as_translate_spec {c : Mmu.Ctx} {σ : Sys} {st st' : Mmu.St} {s : State} {self : Mmu.AddressSpace}
    {va : UInt64} {o : Option (UInt64 × Mmu.PagePerms)} {p : Nat} {P : Proc}
    (hr : Mmu.Rel c σ st s) (hh : Mmu.Handle σ p P self) (h : Mmu.AddressSpace.translate c self va st = .ok (o, st')) :
    st' = st ∧ ∀ pa q, o = .some (pa, q) → Mmu.InWin va.toNat ∧
      ∃ f r, P.pages (Mmu.vaJ va.toNat) (Mmu.vaK va.toNat) = .some (f, r) ∧ pa.toNat = f * 4096 + va.toNat % 4096 := by
  have ok := hr.good.inv.procs p P hh.live
  have hsm := hr.good.smem p P hh.live
  rw [hr.mem] at hsm
  unfold Mmu.AddressSpace.translate at h
  obtain ⟨t0, ht0, h1⟩ := Rust.bind_eq_ok h
  have hva1 := Mmu.pageAlign_val (va := va) ht0
  have hj : Mmu.vaJ (va &&& ~~~t0).toNat = Mmu.vaJ va.toNat := by rw [hva1, Mmu.vaJ_align]
  have hk : Mmu.vaK (va &&& ~~~t0).toNat = Mmu.vaK va.toNat := by rw [hva1, Mmu.vaK_align]
  have hwin : Mmu.InWin (va &&& ~~~t0).toNat ↔ Mmu.InWin va.toNat := by rw [hva1]; exact Mmu.inWin_align
  obtain ⟨x1, hx1, h2⟩ := Rust.bind_eq_ok h1
  obtain ⟨r1, st1⟩ := x1
  obtain ⟨hst1, hcase⟩ := Mmu.pte_read hsm hh.l1 ok.l2_lt ok.l3_lt hx1
  rw [hj, hk] at hcase
  rw [hst1] at h2
  have none_case : ∀ (st2 : Mmu.St), (Rust.Out.ok (Option.none, st2) : Rust.Out (Option (UInt64 × Mmu.PagePerms) × Mmu.St)) =
      .ok (o, st') → st2 = st → o = .none ∧ st' = st := by
    intro st2 e e2
    have e' := Rust.ok_inj e
    exact ⟨(congrArg Prod.fst e').symm, (congrArg Prod.snd e').symm.trans e2⟩
  rcases hcase with ⟨_, hr1⟩ | ⟨_, _, hr1⟩ | ⟨hw, t, a, hl3, hr1, ha⟩
  · rw [hr1] at h2
    obtain ⟨eo, es⟩ := none_case st h2 rfl
    exact ⟨es, fun _ _ hn => by rw [eo] at hn; cases hn⟩
  · rw [hr1] at h2
    obtain ⟨eo, es⟩ := none_case st h2 rfl
    exact ⟨es, fun _ _ hn => by rw [eo] at hn; cases hn⟩
  · rw [hr1] at h2
    obtain ⟨v, hv, h3⟩ := Rust.bind_eq_ok h2
    have hd := (readUsize_desc hv).1
    rw [ha, hsm.l3 _ t hl3 _ (Mmu.vaK_lt _)] at hd
    have hvn := Mmu.toNat_of_bv hd
    cases hpg : P.pages (Mmu.vaJ va.toNat) (Mmu.vaK va.toNat) with
    | none =>
      rw [hpg] at hvn
      have hv0 : v = 0 := Mmu.u64_eq hvn
      subst hv0
      obtain ⟨eo, es⟩ := none_case st h3 rfl
      exact ⟨es, fun _ _ hn => by rw [eo] at hn; cases hn⟩
    | some fr =>
      obtain ⟨f, r⟩ := fr
      have hf36 := ok.page_lt _ _ f r hpg
      rw [hpg, pteOf_some, Mmu.pageDesc_toNat r hf36] at hvn
      have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
        have e2 := congrArg UInt64.toNat e
        rw [Mmu.valid_val hvn (Mmu.pageLo_lt r), Mmu.pageLo_valid] at e2
        cases e2
      rw [decide_eq_false hne, if_neg (fun e => by cases e)] at h3
      obtain ⟨t3, ht3, h4⟩ := Rust.bind_eq_ok h3
      obtain ⟨t4, ht4, h5⟩ := Rust.bind_eq_ok h4
      have e5 := Rust.ok_inj h5
      have eo : Option.some (t4, _) = o := congrArg Prod.fst e5
      have es : st = st' := congrArg Prod.snd e5
      subst eo
      subst es
      refine ⟨rfl, fun pa q hpq => ?_⟩
      have e6 : t4 = pa := congrArg Prod.fst (Option.some.inj hpq)
      subst e6
      have hpa : (v &&& Mmu.ADDR_MASK c).toNat = f * 4096 := Mmu.table_val hvn (Mmu.pageLo_lt r) hf36
      have h3' : t3 = va % Mmu.PAGE_SIZE c := by
        unfold Rust.rem at ht3
        exact (Rust.ok_inj ht3).symm
      have e7 := Mmu.add_ok_eq ht4
      refine ⟨hwin.mp hw, f, r, rfl, ?_⟩
      rw [e7, UInt64.toNat_add, hpa, h3']
      show (f * 4096 + va.toNat % 4096) % 2 ^ 64 = _
      have hlt : va.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (by omega)]

/-- `Mm::translate(va)` (`mm.rs:124-126`): the address space's translation
of `va`, its permissions dropped. -/
theorem translate_spec {c : Mm.Ctx} {σ : Sys} {st st' : Mm.St} {s : State} {m : Mm.Mm} {va : UInt64}
    {o : Option UInt64} {p : Nat} {P : Proc}
    (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space) (h : Mm.Mm.translate c m va st = .ok (o, st')) :
    st' = st ∧ ∀ pa, o = .some pa → Mmu.InWin va.toNat ∧
      ∃ f r, P.pages (Mmu.vaJ va.toNat) (Mmu.vaK va.toNat) = .some (f, r) ∧ pa.toNat = f * 4096 + va.toNat % 4096 := by
  unfold Mm.Mm.translate at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  obtain ⟨o1, m1⟩ := t
  obtain ⟨e1, hs⟩ := as_translate_spec hr hh ht
  have e := Rust.ok_inj h
  have eo : Option.map (fun (x : UInt64 × Mmu.PagePerms) => x.1) o1 = o := congrArg Prod.fst e
  have es : wb st m1 = st' := congrArg Prod.snd e
  refine ⟨?_, fun pa hpa => ?_⟩
  · rw [← es, e1]
    rfl
  · rw [← eo] at hpa
    cases o1 with
    | none => cases hpa
    | some x =>
      obtain ⟨pa1, q⟩ := x
      have e2 : pa1 = pa := Option.some.inj hpa
      subst e2
      exact hs pa1 q rfl

/-! ## The copies between user and kernel memory -/

/-- A write that leaves the protected frames (the page tables) and the
allocators alone is an accepted step and keeps `Mmu.Rel`. -/
theorem rel_mem {c : Mmu.Ctx} {σ : Sys} {m m' : Mmu.St} {s : State} (hr : Mmu.Rel c σ m s)
    (hp : m'.POOL = m.POOL) (ha : m'.ASIDS = m.ASIDS) (hx : ∀ x, Protected σ (x / 4096) → m'.mem x = m.mem x) :
    Steps σ s σ { s with mem := armMem m'.mem } ∧ Mmu.Rel c σ m' { s with mem := armMem m'.mem } := by
  have hs : Steps σ s σ { s with mem := armMem m'.mem } := by
    refine Steps.step (KStep.other (s' := { s with mem := armMem m'.mem }) rfl rfl rfl rfl (fun x hx' => ?_)) (Steps.refl _ _)
    show armMem m'.mem x = s.mem x
    rw [hr.mem]
    show BitVec.ofNat 8 (m'.mem x.toNat).toNat = BitVec.ofNat 8 (m.mem x.toNat).toNat
    rw [hx x.toNat hx']
  refine ⟨hs, steps_good hr.good hs, rfl, ?_, ?_, ?_, ?_, hr.boot⟩
  · rw [hp]
    exact hr.pool
  · rw [hp]
    exact hr.coupled
  · rw [hp]
    exact hr.live
  · rw [ha]
    exact hr.asids

theorem okOr_ok {α ε : Type} {o : Option α} {e : ε} {x : α} (h : Rust.okOr o e = .ok x) : o = .some x := by
  cases o with
  | some a =>
    have e2 : Rust.Result.ok a = (Rust.Result.ok x : Rust.Result α ε) := h
    cases e2
    rfl
  | none => cases h

theorem okOr_err {α ε : Type} {o : Option α} {e e' : ε} (h : Rust.okOr o e = .err e') : o = .none ∧ e' = e := by
  cases o with
  | some a => cases h
  | none =>
    have e2 : Rust.Result.err e = (Rust.Result.err e' : Rust.Result α ε) := h
    cases e2
    exact ⟨rfl, rfl⟩

theorem min_toNat (a b : UInt64) : (Rust.min a b).toNat = Nat.min a.toNat b.toNat := by
  unfold Rust.min
  by_cases h : a.toNat ≤ b.toNat
  · rw [if_pos h]
    exact (Nat.min_eq_left h).symm
  · rw [if_neg h]
    exact (Nat.min_eq_right (by omega)).symm

/-- What a loop body's outcome satisfies: `I` of the state it goes on
with, `B` of the state it breaks with, `J` of the result it returns. -/
def BodyOk {α ρ : Type} (I B : α → Prop) (J : ρ → Prop) : Rust.Ctl α ρ → Prop
  | .next s => I s
  | .brk s => B s
  | .ret r => J r

/-- What a loop's outcome satisfies: it ends by `break` or `return`. -/
def LoopOk {α ρ : Type} (B : α → Prop) (J : ρ → Prop) : Rust.Ctl α ρ → Prop
  | .next _ => False
  | .brk s => B s
  | .ret r => J r

theorem loopN_ok3 {σ ρ : Type} {m : σ → Nat} {I B : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    (hb : ∀ s r, I s → body s = .ok r → BodyOk I B J r) (n : Nat) :
    ∀ (s : σ) (r : Rust.Ctl σ ρ), I s → Rust.loopN m n s body = .ok r → LoopOk B J r := by
  induction n with
  | zero =>
    intro s r _ h
    cases h
  | succ n ih =>
    intro s r hs h
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb s c1 hs h1
    cases c1 with
    | next s' =>
      rcases ite_ok h2 with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact ih s' r hc h3
      · cases h3
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

theorem loopDec_ok3 {σ ρ : Type} {m : σ → Nat} {I B : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    {s : σ} {r : Rust.Ctl σ ρ} (h : Rust.loopDec m s body = .ok r) (hs : I s)
    (hb : ∀ s r, I s → body s = .ok r → BodyOk I B J r) : LoopOk B J r :=
  loopN_ok3 hb _ s r hs h

theorem loopThen_ok3 {α ρ β : Type} {B : α → Prop} {J : ρ → Prop} {P : β → Prop} {c : Rust.Ctl α ρ}
    {k : α → Rust.Out β} {ret : ρ → Rust.Out β} {r : β} (h : Rust.loopThen c k ret = .ok r) (hc : LoopOk B J c)
    (hk : ∀ s r, B s → k s = .ok r → P r) (hr : ∀ x r, J x → ret x = .ok r → P r) : P r := by
  cases c with
  | next s => exact absurd hc id
  | brk s => exact hk s r hc h
  | ret x => exact hr x r hc h

/-- What `copy_raw` (`mm.rs:175-185`) guarantees of the chunks it hands
its closure: chunk `done` of `n > 0` bytes, within the `len` bytes, at
the user address `cur` (`va + done`), whose page is mapped to frame `fr`
in `p`'s address space; `pa` is `cur`'s address in that frame, and the
chunk stays in it. -/
structure Chunk (P : Proc) (len done cur pa n : UInt64) (fr : Nat) : Prop where
  len : done.toNat + n.toNat ≤ len.toNat
  pos : 0 < n.toNat
  win : Mmu.InWin cur.toNat
  page : ∃ q, P.pages (Mmu.vaJ cur.toNat) (Mmu.vaK cur.toNat) = .some (fr, q)
  pa : pa.toNat = fr * 4096 + cur.toNat % 4096
  frame : cur.toNat % 4096 + n.toNat ≤ 4096

/-- The invariant of `copy_raw`'s loop: the state is the first one with
other memory, which differs only outside the protected frames, the bytes
done are at most `len`, and `R` holds of them. -/
def CopyInv (σ : Sys) (st : Mm.St) (len : UInt64) (R : UInt64 → Rust.Mem → Prop) (done : UInt64) (st1 : Mm.St) : Prop :=
  st1 = { st with mem := st1.mem } ∧ (∀ x, Protected σ (x / 4096) → st1.mem x = st.mem x) ∧ done.toNat ≤ len.toNat ∧
    R done st1.mem

theorem rem_val {a b r : UInt64} (h : Rust.rem a b = .ok r) : r = a % b := by
  unfold Rust.rem at h
  by_cases h0 : b.toNat = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    exact (Rust.ok_inj h).symm

/-- `copy_raw(va, len, f)` (`mm.rs:175-185`), for any closure `f` that, on
each chunk `copy_raw` hands it, changes only memory outside the protected
frames and keeps `R` (from `done` to `done + n` bytes): the call is an
accepted step that keeps `Mmu.Rel` and changes only the memory, `R` holds
of the bytes done, all `len` of them if it returns `Ok`; otherwise it
returned `EFAULT` (a page not mapped). -/
theorem copy_raw_spec {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va len : UInt64}
    {f : UInt64 → UInt64 → UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} {st st' : Mm.St} {r : Rust.Result Unit Mm.Errno}
    (R : UInt64 → Rust.Mem → Prop) (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space)
    (hR : R 0 st.mem)
    (hf : ∀ (done pa n : UInt64) (fr : Nat) (st1 : Mm.St) (r1 : Unit × Mm.St), CopyInv σ st len R done st1 →
      Chunk P len done (va + done) pa n fr → f pa done n st1 = .ok r1 →
      r1.2 = { st1 with mem := r1.2.mem } ∧ (∀ x, Protected σ (x / 4096) → r1.2.mem x = st1.mem x) ∧
        R (done + n) r1.2.mem)
    (h : Mm.Mm.copy_raw c m va len f st = .ok (r, st')) :
    st' = { st with mem := st'.mem } ∧ Steps σ s σ { s with mem := armMem st'.mem } ∧
      Mmu.Rel c.mmu σ (mmuSt st') { s with mem := armMem st'.mem } ∧
      (r = .ok () ∧ R len st'.mem ∨ r = .err (Mm.Errno.EFAULT c) ∧ ∃ d : UInt64, d.toNat ≤ len.toNat ∧ R d st'.mem) := by
  unfold Mm.Mm.copy_raw at h
  obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
  have i0 : CopyInv σ st len R (0 : UInt64) st := ⟨rfl, fun _ _ => rfl, Nat.zero_le _, hR⟩
  have c8 : LoopOk (fun x : UInt64 × Mm.St => CopyInv σ st len R x.1 x.2 ∧ x.1 = len)
      (fun x : Rust.Result Unit Mm.Errno × Mm.St => x.1 = .err (Mm.Errno.EFAULT c) ∧ ∃ d, CopyInv σ st len R d x.2) t8 := by
    refine loopDec_ok3 (I := fun x : UInt64 × Mm.St => CopyInv σ st len R x.1 x.2) h8 i0 ?_
    intro y q hx hb
    have hx' : CopyInv σ st len R y.1 y.2 := hx
    have e2 : y.2 = { st with mem := y.2.mem } := hx'.1
    have hp2 : ∀ x, Protected σ (x / 4096) → y.2.mem x = st.mem x := hx'.2.1
    have hle : y.1.toNat ≤ len.toNat := hx'.2.2.1
    have hR2 : R y.1 y.2.mem := hx'.2.2.2
    rcases ite_ok hb with ⟨hlt, hb⟩ | ⟨hge, hb⟩
    · have hlt' : y.1.toNat < len.toNat := of_decide_eq_true hlt
      obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
      have e1 := Mmu.add_ok_eq h1
      obtain ⟨t2, h2, hb⟩ := Rust.bind_eq_ok hb
      have v2 : t2.toNat = len.toNat - y.1.toNat := by
        rw [Mmu.sub_ok_eq h2, PtOs.Frame.u64_sub (by omega)]
      obtain ⟨t3, h3, hb⟩ := Rust.bind_eq_ok hb
      have v3 : t3.toNat = t1.toNat % 4096 := by
        rw [rem_val h3]
        rfl
      obtain ⟨t4, h4, hb⟩ := Rust.bind_eq_ok hb
      have v4 : t4.toNat = 4096 - t1.toNat % 4096 := by
        have hlt3 : t3.toNat < 4096 := by rw [v3]; exact Nat.mod_lt _ (by decide)
        rw [Mmu.sub_ok_eq h4, PtOs.Frame.u64_sub (show t3.toNat ≤ (Mmu.PAGE_SIZE c.mmu).toNat by show t3.toNat ≤ 4096; omega), v3]
        rfl
      obtain ⟨t5, h5, hb⟩ := Rust.bind_eq_ok hb
      obtain ⟨o5, st3⟩ := t5
      have hr2 := (rel_mem hr (show (mmuSt y.2).POOL = (mmuSt st).POOL by rw [e2]; rfl)
        (show (mmuSt y.2).ASIDS = (mmuSt st).ASIDS by rw [e2]; rfl) hp2).2
      obtain ⟨e3, htr⟩ := translate_spec hr2 hh h5
      rcases res_ok hb with ⟨pa, hpa, hb⟩ | ⟨e, he, hb⟩
      · have ho := okOr_ok hpa
        obtain ⟨hwin, fr, q, hpg, hpav⟩ := htr pa ho
        obtain ⟨t6, h6, hb⟩ := Rust.bind_eq_ok hb
        have hn : (Rust.min t2 t4).toNat = Nat.min t2.toNat t4.toNat := min_toNat t2 t4
        have hn1 : (Rust.min t2 t4).toNat ≤ len.toNat - y.1.toNat := by rw [hn, ← v2]; exact Nat.min_le_left _ _
        have hn2 : (Rust.min t2 t4).toNat ≤ 4096 - t1.toNat % 4096 := by rw [hn, ← v4]; exact Nat.min_le_right _ _
        have hmod : t1.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
        have hn0 : 0 < (Rust.min t2 t4).toNat := by
          rw [hn]
          have a1 : 0 < t2.toNat := by rw [v2]; omega
          have a2 : 0 < t4.toNat := by rw [v4]; omega
          show 0 < (if t2.toNat ≤ t4.toNat then t2.toNat else t4.toNat)
          by_cases hc : t2.toNat ≤ t4.toNat
          · rw [if_pos hc]
            exact a1
          · rw [if_neg hc]
            exact a2
        have hch : Chunk P len y.1 (va + y.1) pa (Rust.min t2 t4) fr := by
          rw [← e1]
          exact ⟨by omega, hn0, hwin, ⟨q, hpg⟩, hpav, by omega⟩
        rw [e3] at h6
        have i2 : CopyInv σ st len R y.1 y.2 := ⟨e2, hp2, hle, hR2⟩
        obtain ⟨e6, hp6, hR6⟩ := hf y.1 pa (Rust.min t2 t4) fr y.2 t6 i2 hch h6
        obtain ⟨t7, h7, hb⟩ := Rust.bind_eq_ok hb
        have e7 := Mmu.add_ok_eq h7
        cases hb
        refine ⟨?_, fun x hx => (hp6 x hx).trans (hp2 x hx), ?_, ?_⟩
        · show t6.2 = _
          rw [e6, e2]
        · show t7.toNat ≤ len.toNat
          have hl64 := PtOs.Frame.u64_lt len
          rw [e7, UInt64.toNat_add, Nat.mod_eq_of_lt (show y.1.toNat + (Rust.min t2 t4).toNat < UInt64.size by
            show _ < 2 ^ 64
            omega)]
          omega
        · show R t7 t6.2.mem
          rw [e7]
          exact hR6
      · obtain ⟨_, ee⟩ := okOr_err he
        cases hb
        refine ⟨by rw [ee], y.1, ?_⟩
        show CopyInv σ st len R y.1 st3
        rw [e3]
        exact hx'
    · cases hb
      have hge' : ¬(y.1.toNat < len.toNat) := fun e => hge (decide_eq_true e)
      refine ⟨hx', ?_⟩
      show y.1 = len
      exact UInt64.eq_of_toNat_eq (by omega)
  have fin : ∀ (st1 : Mm.St), (∃ d, CopyInv σ st len R d st1) →
      st1 = { st with mem := st1.mem } ∧ Steps σ s σ { s with mem := armMem st1.mem } ∧
        Mmu.Rel c.mmu σ (mmuSt st1) { s with mem := armMem st1.mem } := by
    intro st1 hi
    obtain ⟨d, e1, hp1, _, _⟩ := hi
    have hh' := rel_mem hr (show (mmuSt st1).POOL = (mmuSt st).POOL by rw [e1]; rfl)
      (show (mmuSt st1).ASIDS = (mmuSt st).ASIDS by rw [e1]; rfl) hp1
    exact ⟨e1, hh'.1, hh'.2⟩
  refine loopThen_ok3 (P := fun x : Rust.Result Unit Mm.Errno × Mm.St => x.2 = { st with mem := x.2.mem } ∧
      Steps σ s σ { s with mem := armMem x.2.mem } ∧ Mmu.Rel c.mmu σ (mmuSt x.2) { s with mem := armMem x.2.mem } ∧
      (x.1 = .ok () ∧ R len x.2.mem ∨ x.1 = .err (Mm.Errno.EFAULT c) ∧ ∃ d : UInt64, d.toNat ≤ len.toNat ∧ R d x.2.mem)) h c8 ?_ ?_
  · intro z w hz hw
    cases hw
    obtain ⟨hi, hd⟩ := hz
    obtain ⟨a1, a2, a3⟩ := fin z.2 ⟨z.1, hi⟩
    refine ⟨a1, a2, a3, Or.inl ⟨rfl, ?_⟩⟩
    rw [← hd]
    exact hi.2.2.2
  · intro z w hz hw
    cases hw
    obtain ⟨he, d, hi⟩ := hz
    obtain ⟨a1, a2, a3⟩ := fin z.2 ⟨d, hi⟩
    exact ⟨a1, a2, a3, Or.inr ⟨he, d, hi.2.2.1, hi.2.2.2⟩⟩

/-- `copy_nonoverlapping(src, dst, n)`: byte `dst + i` is byte `src + i`
for `i < n`, every other byte is as it was; neither range wraps and they
do not overlap. -/
theorem copyNonoverlapping_spec {m m' : Rust.Mem} {src dst n : UInt64} (h : Rust.copyNonoverlapping m src dst n = .ok m') :
    src.toNat + n.toNat ≤ 2 ^ 64 ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧
      (dst.toNat + n.toNat ≤ src.toNat ∨ src.toNat + n.toNat ≤ dst.toNat) ∧
      ∀ x, m' x = if dst.toNat ≤ x ∧ x < dst.toNat + n.toNat then m (src.toNat + (x - dst.toNat)) else m x := by
  unfold Rust.copyNonoverlapping at h
  by_cases h1 : src.toNat = 0 ∨ dst.toNat = 0
  · rw [if_pos h1] at h
    cases h
  rw [if_neg h1] at h
  by_cases h2 : UInt64.size < src.toNat + n.toNat ∨ UInt64.size < dst.toNat + n.toNat
  · rw [if_pos h2] at h
    cases h
  rw [if_neg h2] at h
  by_cases h3 : src.toNat < dst.toNat + n.toNat ∧ dst.toNat < src.toNat + n.toNat
  · rw [if_pos h3] at h
    cases h
  rw [if_neg h3] at h
  cases h
  have a1 : src.toNat + n.toNat ≤ 2 ^ 64 := by
    have : ¬(UInt64.size < src.toNat + n.toNat) := fun e => h2 (Or.inl e)
    show _ ≤ UInt64.size
    omega
  have a2 : dst.toNat + n.toNat ≤ 2 ^ 64 := by
    have : ¬(UInt64.size < dst.toNat + n.toNat) := fun e => h2 (Or.inr e)
    show _ ≤ UInt64.size
    omega
  refine ⟨a1, a2, ?_, fun _ => rfl⟩
  by_cases e : src.toNat < dst.toNat + n.toNat
  · have : ¬(dst.toNat < src.toNat + n.toNat) := fun e2 => h3 ⟨e, e2⟩
    exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- A frame mapped in a live address space is not a page table. -/
theorem user_not_protected {σ : Sys} {p f : Nat} (hi : Inv σ) (hf : σ.owner f = .user p) : ¬Protected σ f := by
  intro hy
  have hk : ∀ g, σ.owner g = .kernel → f ≠ g := fun g hg ef => by rw [ef, hg] at hf; cases hf
  rcases hy with h1 | h1 | h1 | h1
  · exact hk _ hi.kl1_own h1
  · exact hk _ hi.kl2_own h1
  · exact hk _ hi.kl3_own h1
  · rw [hf] at h1
    cases h1

/-- `write_unchecked(va, data)` (`mm.rs:204-208`; the loader's write,
ignoring the page permissions): every byte it changes is in a frame `p`
owns (`ASSUMPTIONS.md`: the copy goes through `p`'s own tables, not
through whatever `TTBR0` holds); the call is an accepted step, keeps
`Mmu.Rel` and changes nothing but memory; it returns `Ok` or `EFAULT`. -/
theorem write_unchecked_spec {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va : UInt64}
    {data : Rust.Slice} {st st' : Mm.St} {r : Rust.Result Unit Mm.Errno}
    (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space)
    (h : Mm.Mm.write_unchecked c m va data st = .ok (r, st')) :
    st' = { st with mem := st'.mem } ∧ Steps σ s σ { s with mem := armMem st'.mem } ∧
      Mmu.Rel c.mmu σ (mmuSt st') { s with mem := armMem st'.mem } ∧
      (∀ x, st'.mem x ≠ st.mem x → σ.owner (x / 4096) = .user p) ∧ (r = .ok () ∨ r = .err (Mm.Errno.EFAULT c)) := by
  have ok := hr.good.inv.procs p P hh.live
  unfold Mm.Mm.write_unchecked at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have e := Rust.ok_inj h
  have er : t1.1 = r := congrArg Prod.fst e
  have es : t1.2 = st' := congrArg Prod.snd e
  subst er
  subst es
  obtain ⟨rr, st1⟩ := t1
  let R : UInt64 → Rust.Mem → Prop := fun _ mem => ∀ x, mem x ≠ st.mem x → σ.owner (x / 4096) = .user p
  have hc := copy_raw_spec R hr hh (fun _ hx => absurd rfl hx) ?_ h1
  · obtain ⟨a1, a2, a3, a4⟩ := hc
    refine ⟨a1, a2, a3, ?_, ?_⟩
    · rcases a4 with ⟨_, hR⟩ | ⟨_, d, hR⟩
      · exact hR
      · exact hR.2
    · rcases a4 with ⟨e1, _⟩ | ⟨e1, _⟩
      · exact Or.inl e1
      · exact Or.inr e1
  intro done pa n fr st2 r1 hinv hch hf
  obtain ⟨t, ht, hf⟩ := Rust.bind_eq_ok hf
  obtain ⟨m1, hm1, hf⟩ := Rust.bind_eq_ok hf
  cases hf
  obtain ⟨_, _, _, hm⟩ := copyNonoverlapping_spec hm1
  obtain ⟨q, hpg⟩ := hch.page
  have hown : σ.owner fr = .user p := ok.page_own _ _ fr q hpg
  -- A byte the chunk changes is in frame `fr`.
  have inframe : ∀ x, m1 x ≠ st2.mem x → x / 4096 = fr := by
    intro x hx
    rw [hm x] at hx
    by_cases hin : pa.toNat ≤ x ∧ x < pa.toNat + n.toNat
    · have hpa := hch.pa
      have hfr := hch.frame
      omega
    · rw [if_neg hin] at hx
      exact absurd rfl hx
  refine ⟨rfl, fun x hx => ?_, fun x hx => ?_⟩
  · show m1 x = st2.mem x
    by_cases e : m1 x = st2.mem x
    · exact e
    · exact absurd hx (by rw [inframe x e]; exact user_not_protected hr.good.inv hown)
  · have hx' : m1 x ≠ st.mem x := hx
    by_cases e : m1 x = st2.mem x
    · rw [e] at hx'
      exact hinv.2.2.2 x hx'
    · rw [inframe x e]
      exact hown

/-- `check(va, len, write)` (`mm.rs:158-172`) fails only with `EFAULT`, and
when it succeeds on a nonempty range the range does not wrap around. -/
theorem check_spec {c : Mm.Ctx} {m : Mm.Mm} {va len : UInt64} {write : Bool} {r : Rust.Result Unit Mm.Errno}
    (h : Mm.Mm.check c m va len write = .ok r) :
    (r = .ok () → len.toNat = 0 ∨ va.toNat + len.toNat < 2 ^ 64) ∧ (∀ e, r = .err e → e = Mm.Errno.EFAULT c) := by
  unfold Mm.Mm.check at h
  rcases ite_ok h with ⟨h0, h⟩ | ⟨_, h⟩
  · cases h
    have h0' : len = 0 := of_decide_eq_true h0
    exact ⟨fun _ => Or.inl (by rw [h0']; rfl), fun e he => by cases he⟩
  rcases res_ok h with ⟨x, hx, h⟩ | ⟨e, he, h⟩
  · have hca := okOr_ok hx
    have hnw : va.toNat + len.toNat < 2 ^ 64 := by
      unfold Rust.checkedAdd at hca
      by_cases hc : va.toNat + len.toNat < UInt64.size
      · exact hc
      · rw [if_neg hc] at hca
        cases hca
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have c2 : CtlOk (fun _ : UInt64 => True) (fun r' : Rust.Result Unit Mm.Errno => r' = .err (Mm.Errno.EFAULT c)) t2 := by
      refine loopDec_ok h2 True.intro ?_
      intro y q _ hb
      rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
      · obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
        rcases res_ok hb with ⟨v, _, hb⟩ | ⟨e, he, hb⟩
        · rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
          · cases hb
            rfl
          · cases hb
            exact True.intro
        · cases hb
          show Rust.Result.err e = _
          rw [(okOr_err he).2]
      · cases hb
        exact True.intro
    refine loopThen_ok (P := fun r' : Rust.Result Unit Mm.Errno =>
      (r' = .ok () → len.toNat = 0 ∨ va.toNat + len.toNat < 2 ^ 64) ∧ (∀ e, r' = .err e → e = Mm.Errno.EFAULT c)) h c2 ?_ ?_
    · intro z w _ hw
      cases hw
      exact ⟨fun _ => Or.inr hnw, fun e he => by cases he⟩
    · intro z w hz hw
      cases hw
      refine ⟨fun e => by rw [hz] at e; cases e, fun e he => ?_⟩
      rw [hz] at he
      cases he
      rfl
  · cases h
    refine ⟨fun e => by cases e, fun e' he' => ?_⟩
    cases he'
    exact (okOr_err he).2

theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

/-- `check(va, len, write)` (`mm.rs:158-172`), the address-space map's
half of the copies' checks: when it succeeds, every byte of
`va .. va + len` lies in one of the process's VMAs, writable if `write`. -/
theorem check_vmas {c : Mm.Ctx} {m : Mm.Mm} {va len : UInt64} {write : Bool}
    (h : Mm.Mm.check c m va len write = .ok (.ok ())) :
    ∀ a, va.toNat ≤ a → a < va.toNat + len.toNat → ∃ v, List.Mem v m.vmas ∧ v.start.toNat ≤ a ∧ a < v.«end».toNat ∧
      (write = true → v.perms.write = true) := by
  unfold Mm.Mm.check at h
  rcases ite_ok h with ⟨h0, _⟩ | ⟨_, h⟩
  · have h0' : len = 0 := of_decide_eq_true h0
    intro a h1 h2
    rw [h0'] at h2
    exact absurd h2 (by show ¬(a < va.toNat + 0); omega)
  rcases res_ok h with ⟨x, hx, h⟩ | ⟨e, _, h⟩
  · have hca := okOr_ok hx
    have hxv : x.toNat = va.toNat + len.toNat := by
      unfold Rust.checkedAdd at hca
      by_cases hc : va.toNat + len.toNat < UInt64.size
      · rw [if_pos hc] at hca
        rw [← Option.some.inj hca, UInt64.toNat_add, Nat.mod_eq_of_lt hc]
      · rw [if_neg hc] at hca
        cases hca
    let Cov : UInt64 → Prop := fun cur => ∀ a, va.toNat ≤ a → a < cur.toNat → a < x.toNat →
      ∃ v, List.Mem v m.vmas ∧ v.start.toNat ≤ a ∧ a < v.«end».toNat ∧ (write = true → v.perms.write = true)
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have c2 : LoopOk (fun cur : UInt64 => Cov cur ∧ x.toNat ≤ cur.toNat) (fun r' : Rust.Result Unit Mm.Errno => r' ≠ .ok ()) t2 := by
      refine loopDec_ok3 (I := Cov) h2 (fun a h1 h2 _ => absurd h2 (by omega)) ?_
      intro cur q hc hb
      rcases ite_ok hb with ⟨hlt, hb⟩ | ⟨hge, hb⟩
      · obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
        have ht1 : t1 = List.find? (fun (y : Mm.Vma) => (decide (y.start ≤ cur)) && (decide (cur < y.«end»))) m.vmas :=
          (Rust.ok_inj h1).symm
        rcases res_ok hb with ⟨v, hv, hb⟩ | ⟨e, _, hb⟩
        · have hf := okOr_ok hv
          rw [ht1] at hf
          have hmem := List.mem_of_find?_eq_some hf
          have hp : (decide (v.start ≤ cur) && decide (cur < v.«end»)) = true := List.find?_some hf
          obtain ⟨hp1', hp2'⟩ := band_true hp
          have hp1 : v.start.toNat ≤ cur.toNat := of_decide_eq_true hp1'
          have hp2 : cur.toNat < v.«end».toNat := of_decide_eq_true hp2'
          rcases ite_ok hb with ⟨_, hb⟩ | ⟨hw, hb⟩
          · cases hb
            exact fun e => by cases e
          · cases hb
            intro a ha1 ha2 ha3
            by_cases hac : a < cur.toNat
            · exact hc a ha1 hac ha3
            · refine ⟨v, hmem, by omega, ha2, fun hwr => ?_⟩
              cases hpw : v.perms.write with
              | true => rfl
              | false =>
                rw [hwr, hpw] at hw
                exact absurd rfl hw
        · cases hb
          exact fun e => by cases e
      · cases hb
        have hge' : ¬(cur.toNat < x.toNat) := fun e => hge (decide_eq_true e)
        exact ⟨hc, by omega⟩
    refine loopThen_ok3 (P := fun r' : Rust.Result Unit Mm.Errno => r' = .ok () →
      ∀ a, va.toNat ≤ a → a < va.toNat + len.toNat → ∃ v, List.Mem v m.vmas ∧ v.start.toNat ≤ a ∧ a < v.«end».toNat ∧
        (write = true → v.perms.write = true)) h c2 ?_ ?_ rfl
    · intro z w hz hw
      cases hw
      intro _ a h1 h2
      exact hz.1 a h1 (by omega) (by rw [hxv]; exact h2)
    · intro z w hz hw
      cases hw
      intro e
      exact absurd e hz
  · cases h

/-- `copy_to_user(va, data)` (`mm.rs:197-200`): after the VMA check,
`write_unchecked`: it writes only bytes of frames `p` owns, is an accepted
step that keeps `Mmu.Rel`, and returns `Ok` or the check's or the copy's
`EFAULT`. -/
theorem copy_to_user_spec {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va : UInt64}
    {data : Rust.Slice} {st st' : Mm.St} {r : Rust.Result Unit Mm.Errno}
    (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space)
    (h : Mm.Mm.copy_to_user c m va data st = .ok (r, st')) :
    st' = { st with mem := st'.mem } ∧ Steps σ s σ { s with mem := armMem st'.mem } ∧
      Mmu.Rel c.mmu σ (mmuSt st') { s with mem := armMem st'.mem } ∧
      (∀ x, st'.mem x ≠ st.mem x → σ.owner (x / 4096) = .user p) ∧ (r = .ok () ∨ r = .err (Mm.Errno.EFAULT c)) := by
  unfold Mm.Mm.copy_to_user at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  rcases res_ok h with ⟨x, _, h⟩ | ⟨e, he, h⟩
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    cases h
    exact write_unchecked_spec hr hh h1
  · cases h
    obtain ⟨hs, hr'⟩ := Mmu.rel_same hr
    refine ⟨rfl, hs, hr', fun _ hx => absurd rfl hx, Or.inr ?_⟩
    rw [(check_spec ht).2 e he]

/-! ### `copy_from_user` -/

/-- A kernel buffer: its bytes are in frames that are no page table, no
address space's page and not free (kernel heap or stack: `ASSUMPTIONS.md`). -/
def KernelBuf (σ : Sys) (b : Rust.Slice) : Prop :=
  ∀ x, b.ptr.toNat ≤ x → x < b.ptr.toNat + b.len.toNat →
    ¬Protected σ (x / 4096) ∧ (∀ q, σ.owner (x / 4096) ≠ .user q) ∧ σ.owner (x / 4096) ≠ .free

theorem page_shift {x d : Nat} (h : x % 4096 + d < 4096) : (x + d) / 4096 = x / 4096 ∧ (x + d) % 4096 = x % 4096 + d := by
  omega

theorem win_shift {x d : Nat} (hw : Mmu.InWin x) (h : x % 4096 + d < 4096) :
    Mmu.InWin (x + d) ∧ Mmu.vaJ (x + d) = Mmu.vaJ x ∧ Mmu.vaK (x + d) = Mmu.vaK x := by
  have hw1 := hw.1
  have hw2 := hw.2
  unfold Mmu.vaJ Mmu.vaK
  refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- What `copy_from_user` guarantees of the first `d` bytes of the buffer:
the memory differs from `mem₀` only in them, and byte `i` is the byte at
offset `(va + i) % 4096` of the frame `p` maps at the page of `va + i`. -/
def FromUser (σ : Sys) (p : Nat) (P : Proc) (va : UInt64) (buf : Rust.Slice) (mem0 : Rust.Mem) (d : Nat) (mem : Rust.Mem) : Prop :=
  (∀ x, mem x ≠ mem0 x → buf.ptr.toNat ≤ x ∧ x < buf.ptr.toNat + d) ∧
    ∀ i, i < d → Mmu.InWin (va.toNat + i) ∧ ∃ f q, P.pages (Mmu.vaJ (va.toNat + i)) (Mmu.vaK (va.toNat + i)) = .some (f, q) ∧
      σ.owner f = .user p ∧ mem (buf.ptr.toNat + i) = mem0 (f * 4096 + (va.toNat + i) % 4096)

/-! Arithmetic of a chunk of `copy_from_user` (the buffer at `b`, `d` bytes
done, the chunk of `n` bytes written at `t = b + d`). -/

theorem fu_new {b d n t i v pa fr : Nat} (ht : t = b + d) (hfr : (v + d) % 4096 + n ≤ 4096)
    (hpa : pa = fr * 4096 + (v + d) % 4096) (hi : i < d + n) (hi' : ¬i < d) :
    v + i = (v + d) + (i - d) ∧ (v + d) % 4096 + (i - d) < 4096 ∧ (t ≤ b + i ∧ b + i < t + n) ∧
      pa + (b + i - t) = fr * 4096 + ((v + d) % 4096 + (i - d)) ∧ (fr * 4096 + ((v + d) % 4096 + (i - d))) / 4096 = fr := by
  omega

theorem fu_old {b d n t i : Nat} (ht : t = b + d) (hi : i < d) : ¬(t ≤ b + i ∧ b + i < t + n) := by
  omega

theorem fu_in {b d n t x L : Nat} (ht : t = b + d) (hlen : d + n ≤ L) (h : t ≤ x ∧ x < t + n) :
    (b ≤ x ∧ x < b + (d + n)) ∧ b ≤ x ∧ x < b + L := by
  omega

theorem fu_le {b d n x L : Nat} (hlen : d + n ≤ L) (h : b ≤ x ∧ x < b + d) : (b ≤ x ∧ x < b + (d + n)) ∧ b ≤ x ∧ x < b + L := by
  omega

/-- `copy_from_user(va, buf)` (`mm.rs:188-194`), into a kernel buffer: it
writes only the buffer, is an accepted step that keeps `Mmu.Rel`, and
returns `Ok` or `EFAULT`; on `Ok` every byte of the buffer is the byte of
the frame `p` owns at the corresponding user address, translated through
`p`'s own tables: it reads only frames `p` owns. -/
theorem copy_from_user_spec {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va : UInt64}
    {buf : Rust.Slice} {st st' : Mm.St} {r : Rust.Result Unit Mm.Errno}
    (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space) (hb : KernelBuf σ buf)
    (h : Mm.Mm.copy_from_user c m va buf st = .ok (r, st')) :
    st' = { st with mem := st'.mem } ∧ Steps σ s σ { s with mem := armMem st'.mem } ∧
      Mmu.Rel c.mmu σ (mmuSt st') { s with mem := armMem st'.mem } ∧
      (∀ x, st'.mem x ≠ st.mem x → buf.ptr.toNat ≤ x ∧ x < buf.ptr.toNat + buf.len.toNat) ∧
      (r = .ok () → FromUser σ p P va buf st.mem buf.len.toNat st'.mem) ∧ (r = .ok () ∨ r = .err (Mm.Errno.EFAULT c)) := by
  have ok := hr.good.inv.procs p P hh.live
  unfold Mm.Mm.copy_from_user at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  rcases res_ok h with ⟨x, hx, h⟩ | ⟨e, he, h⟩
  · have hnw := (check_spec ht).1 hx
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have e2 := Rust.ok_inj h
    have er : t2.1 = r := congrArg Prod.fst e2
    have es : t2.2 = st' := congrArg Prod.snd e2
    subst er
    subst es
    obtain ⟨rr, st1⟩ := t2
    let R : UInt64 → Rust.Mem → Prop := fun d mem => FromUser σ p P va buf st.mem d.toNat mem
    have hc := copy_raw_spec R hr hh ⟨fun _ hx => absurd rfl hx, fun i hi => absurd hi (by show ¬(i < 0); omega)⟩ ?_ h2
    · obtain ⟨a1, a2, a3, a4⟩ := hc
      refine ⟨a1, a2, a3, ?_, ?_, ?_⟩
      · intro y hy
        rcases a4 with ⟨_, hR⟩ | ⟨_, d, hR⟩
        · exact hR.1 y hy
        · obtain ⟨hd, hR⟩ := hR
          have := hR.1 y hy
          omega
      · intro e
        rcases a4 with ⟨_, hR⟩ | ⟨e', _⟩
        · exact hR
        · have e2 : rr = .ok () := e
          rw [e2] at e'
          cases e'
      · rcases a4 with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact Or.inl e1
        · exact Or.inr e1
    intro done pa n fr st2 r1 hinv hch hf
    have hR2 : FromUser σ p P va buf st.mem done.toNat st2.mem := hinv.2.2.2
    have hp2 : ∀ x, Protected σ (x / 4096) → st2.mem x = st.mem x := hinv.2.1
    obtain ⟨t1, ht1, hf⟩ := Rust.bind_eq_ok hf
    have vt1 : t1.toNat = buf.ptr.toNat + done.toNat := by
      rw [Mmu.ptrAdd_ok ht1, Nat.one_mul]
    obtain ⟨m1, hm1, hf⟩ := Rust.bind_eq_ok hf
    cases hf
    obtain ⟨_, _, _, hm⟩ := copyNonoverlapping_spec hm1
    obtain ⟨q, hpg⟩ := hch.page
    have hown : σ.owner fr = .user p := ok.page_own _ _ fr q hpg
    have hlen := hch.len
    have hpos := hch.pos
    have hfr := hch.frame
    have hpa := hch.pa
    have hnw' : va.toNat + buf.len.toNat < 2 ^ 64 := by
      rcases hnw with e | e
      · omega
      · exact e
    have hcur : (va + done).toNat = va.toNat + done.toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
    have hdn : (done + n).toNat = done.toNat + n.toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
    have hwin := hch.win
    rw [hcur] at hfr hpa hwin hpg
    -- A byte of the buffer is in no frame of `p`, and not protected.
    have notbuf : ∀ y, y / 4096 = fr → ¬(buf.ptr.toNat ≤ y ∧ y < buf.ptr.toNat + buf.len.toNat) := by
      intro y hy hin
      exact (hb y hin.1 hin.2).2.1 p (by rw [hy]; exact hown)
    have chg : ∀ x, m1 x ≠ st2.mem x → t1.toNat ≤ x ∧ x < t1.toNat + n.toNat := by
      intro x hx
      rw [hm x] at hx
      by_cases hin : t1.toNat ≤ x ∧ x < t1.toNat + n.toNat
      · exact hin
      · rw [if_neg hin] at hx
        exact absurd rfl hx
    refine ⟨rfl, fun x hx => ?_, ?_⟩
    · show m1 x = st2.mem x
      by_cases e : m1 x = st2.mem x
      · exact e
      · have hin := (fu_in vt1 hlen (chg x e)).2
        exact absurd hx (hb x hin.1 hin.2).1
    · show FromUser σ p P va buf st.mem (done + n).toNat m1
      rw [hdn]
      refine ⟨fun x hx => ?_, fun i hi => ?_⟩
      · by_cases e : m1 x = st2.mem x
        · rw [e] at hx
          exact (fu_le hlen (hR2.1 x hx)).1
        · exact (fu_in vt1 hlen (chg x e)).1
      · by_cases hi' : i < done.toNat
        · obtain ⟨hw, f, q', hpg', hown', hv⟩ := hR2.2 i hi'
          refine ⟨hw, f, q', hpg', hown', ?_⟩
          rw [hm, if_neg (fu_old vt1 hi')]
          exact hv
        · obtain ⟨e1, hlt, hinr, e2, hdiv⟩ := fu_new (b := buf.ptr.toNat) (pa := pa.toNat) vt1 hfr hpa hi hi'
          obtain ⟨hw', hj, hk⟩ := win_shift (d := i - done.toNat) hwin hlt
          obtain ⟨_, hmod⟩ := page_shift (x := va.toNat + done.toNat) (d := i - done.toNat) hlt
          rw [e1]
          refine ⟨hw', fr, q, by rw [hj, hk]; exact hpg, hown, ?_⟩
          rw [hm, if_pos hinr, hmod, e2]
          -- That byte of `fr` is not in the buffer: `st2` has it as `st` does.
          by_cases e : st2.mem (fr * 4096 + ((va.toNat + done.toNat) % 4096 + (i - done.toNat))) =
              st.mem (fr * 4096 + ((va.toNat + done.toNat) % 4096 + (i - done.toNat)))
          · exact e
          · exact absurd (fu_le hlen (hR2.1 _ e)).2 (notbuf _ hdiv)
  · cases h
    obtain ⟨hs, hr'⟩ := Mmu.rel_same hr
    refine ⟨rfl, hs, hr', fun _ hx => absurd rfl hx, fun e => by cases e, Or.inr ?_⟩
    rw [(check_spec ht).2 e he]

/-! ## From a state in `Mmu.Rel` -/

/-- **`map_region` changes page tables only through `map`/`unmap` steps of
its own address space**: from a state in `Mmu.Rel` with `m.space` the
handle of the live address space `p`, every run of `map_region` that
returns (`Ok` or `Err`) is a run of `Steps` issuing no `msr ttbr0_el1`,
ending in `Mmu.Rel` with `m'.space` still `p`'s handle, other address
spaces and their frames unchanged. -/
theorem map_region_reach {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st st' : Mm.St}
    {p : Nat} {P : Proc} {m m' : Mm.Mm} {start end_ : UInt64} {perms : Mmu.PagePerms} {kind : Mm.VmaKind}
    {r : Rust.Result Unit Mm.Errno} (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space)
    (h : Mm.Mm.map_region c m start end_ perms kind st = .ok (r, m', st')) : Reach c σ s st p m'.space st' :=
  map_region_reach' hc (reach_refl hr hh) h

/-- **`sbrk` changes page tables only through `map`/`unmap` steps of its own
address space** (as `map_region_reach`), given that the policy checks it
calls change no page-table state. -/
theorem sbrk_reach {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st st' : Mm.St}
    {p : Nat} {P : Proc} {m m' : Mm.Mm} {incr : UInt64} {r : Rust.Result UInt64 Mm.Errno}
    {mpp : Mm.St → Rust.Out (UInt64 × Mm.St)} {ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    (hmpp : ∀ x q, mpp x = .ok q → mmuSt q.2 = mmuSt x) (hufa : ∀ n x q, ufa n x = .ok q → mmuSt q.2 = mmuSt x)
    (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space)
    (h : Mm.Mm.sbrk c mpp ufa m incr st = .ok (r, m', st')) : Reach c σ s st p m'.space st' :=
  sbrk_reach' hc hmpp hufa (reach_refl hr hh) h

/-- A run that touches only `p`'s address space leaves `TTBR0_EL1` as it
was. -/
theorem reach_ttbr0 {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : Reach c σ0 s0 st0 p a st) : ∃ l, st.asm = st0.asm ++ l ∧ (Mmu.after l s0 (mmuSt st)).sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 := by
  obtain ⟨_, _, l, hasm, hl, _⟩ := h
  exact ⟨l, hasm, noTtbr_ttbr0 l s0 hl⟩

/-- A frame `p` owns at the end of such a run belonged to no other address
space at its start: what `map_region` maps for a new process (the ELF's
segments, `elf.rs:80`) and the stack (`mm.rs:304`) take only frames that
were free or `p`'s. -/
theorem others_owner {σ0 σ : Sys} {p f q : Nat} (ho : Others σ0 σ p) (hf : σ.owner f = .user p) (hq : q ≠ p) :
    (σ0.owner f).belongs q = false := by
  cases hb : (σ0.owner f).belongs q with
  | false => rfl
  | true =>
    have e := ho.owner f q hq hb
    rw [hf] at e
    rw [← e] at hb
    exact absurd (of_decide_eq_true hb).symm hq

theorem reach_owner {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : Reach c σ0 s0 st0 p a st) :
    ∃ (σ : Sys) (P : Proc) (l : List Rust.Arm.Insn), Mmu.Rel c.mmu σ (mmuSt st) (Mmu.after l s0 (mmuSt st)) ∧
      Mmu.Handle σ p P a ∧ ∀ f q, σ.owner f = .user p → q ≠ p → (σ0.owner f).belongs q = false := by
  obtain ⟨σ, P, l, _, _, _, hr, hh, ho, _⟩ := h
  exact ⟨σ, P, l, hr, hh, fun f q hf hq => others_owner ho hf hq⟩

/-! ## `Mm::new` -/

/-- `Mm::new()` (`mm.rs:94-96`) is `AddressSpace::new` (`Mmu.new_refines`):
on `Ok(m)` the model takes `KStep.create` for the fresh process id `p`,
with the ASID and frames the allocators returned, `m.space` is its handle
and `m` has no VMA; on `Err` the model is unchanged. -/
theorem new_spec {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st st' : Mm.St} {p : Nat}
    {r : Rust.Result Mm.Mm Mm.Errno} (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hfresh : σ.procs p = .none)
    (h : Mm.Mm.new c st = .ok (r, st')) :
    ∃ (σ' : Sys) (ins : List Rust.Arm.Insn), st'.asm = st.asm ++ ins ∧ st'.heap = st.heap ∧
      Steps σ s σ' (Mmu.after ins s (mmuSt st')) ∧ Mmu.Rel c.mmu σ' (mmuSt st') (Mmu.after ins s (mmuSt st')) ∧
      (∀ m, r = .ok m → ins = [.dsbIshst] ∧ m.vmas = [] ∧ ∃ (a l1 l2 : Nat), CreatePre σ p a l1 l2 ∧
        σ' = σ.create p a l1 l2 ∧ Mmu.Handle σ' p (Proc.empty a l1 l2) m.space) ∧
      (∀ e, r = .err e → σ' = σ ∧ (Mmu.after ins s (mmuSt st')).sys.TTBR0_EL1 = s.sys.TTBR0_EL1) := by
  unfold Mm.Mm.new at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  obtain ⟨r1, m1⟩ := t
  obtain ⟨σ', ins, hasm, hs, hr', hok, herr⟩ := Mmu.new_refines hc hr hfresh ht
  have est : st' = wb st m1 := by
    rcases res_ok h with ⟨x, _, h⟩ | ⟨e, _, h⟩
    · cases h
      rfl
    · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      cases h
      rfl
  have em : mmuSt st' = m1 := by rw [est]; rfl
  refine ⟨σ', ins, ?_, by rw [est]; rfl, by rw [em]; exact hs, by rw [em]; exact hr', ?_, ?_⟩
  · show (mmuSt st').asm = _
    rw [em]
    exact hasm
  · intro mm hm
    rcases res_ok h with ⟨x, hx, h⟩ | ⟨e, _, h⟩
    · cases h
      have e2 : x = mm.space := by
        cases hm
        rfl
      obtain ⟨hi, a, l1, l2, pre, eσ, hh⟩ := hok x hx
      refine ⟨hi, ?_, a, l1, l2, pre, eσ, ?_⟩
      · cases hm
        rfl
      · rw [← e2]
        exact hh
    · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      cases h
      cases hm
  · intro e he
    rcases res_ok h with ⟨x, _, h⟩ | ⟨e', he', h⟩
    · cases h
      cases he
    · rw [em]
      exact ⟨(herr e' he').1, (herr e' he').2.2⟩

/-! ## Exit: `set_address_space(0)`, then the `Mm`'s drop -/

theorem append_cancel {α : Type} : ∀ (l : List α) {a b : List α}, l ++ a = l ++ b → a = b
  | [], _, _, h => h
  | x :: l, a, b, h => by
    injection h with _ h2
    exact append_cancel l h2

/-- The memory part of `exit_process` (`os/src/process.rs:474-478`):
`set_address_space(0)`, then dropping the process's `Mm`, whose drop glue
is `Drop for AddressSpace` (`mmu.rs:530-554`; the `Vec` of VMAs is heap
memory). From a state in `Mmu.Rel`, with the core's cached `TTBR0`
(`PerCpu::ttbr0`) naming what the register holds (0 for the kernel's
tables, `hcache`), the two calls are a run of accepted `Steps` to
`(σ.destroy p).freeAsid P.asid`: **exactly the address space's frames and
ASID are freed** (`Mmu.drop_refines`: its L1, L2, L3 tables and pages are
free in the allocator afterwards); the core's cache and the current
thread's saved `TTBR0` are 0, every other thread's is unchanged. -/
theorem exit_mm_steps {c : Sched.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st st1 : Sched.St}
    {m2 : Mmu.St} {a a' : Mmu.AddressSpace} {p : Nat} {P : Proc} {u u' : Unit}
    (hr : Mmu.Rel c.mmu σ (El1Rust.mmuSt st) s) (hh : Mmu.Handle σ p P a)
    (hcache : st.PerCpu_ttbr0 c.percpu.TPIDR_EL1 = 0 → s.sys.TTBR0_EL1 = kernelTtbr σ.K)
    (hs : Sched.set_address_space c 0 st = .ok (u, st1))
    (hd : Mmu.AddressSpace.drop c.mmu a (El1Rust.mmuSt st1) = .ok (u', a', m2)) :
    ∃ ins, m2.asm = st.asm ++ ins ∧
      Steps σ s ((σ.destroy p).freeAsid P.asid) (Mmu.after ins s m2) ∧
      Mmu.Rel c.mmu ((σ.destroy p).freeAsid P.asid) m2 (Mmu.after ins s m2) ∧
      Frame.Free c.mmu.frame m2.POOL (P.l1 * 4096) ∧ Frame.Free c.mmu.frame m2.POOL (P.l2 * 4096) ∧
      (∀ (j t : Nat), P.l3 j = .some t → Frame.Free c.mmu.frame m2.POOL (t * 4096)) ∧
      (∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → Frame.Free c.mmu.frame m2.POOL (f * 4096)) ∧
      st1.PerCpu_ttbr0 c.percpu.TPIDR_EL1 = 0 ∧
      ∃ t, st.PerCpu_current c.percpu.TPIDR_EL1 = .some t ∧ st1.Tcb_ttbr0 = Rust.Field.set st.Tcb_ttbr0 t 0 := by
  obtain ⟨t, st1a, st2a, hcur, h1, hl, hs'⟩ := El1Rust.set_address_space_cases hs
  obtain ⟨ins1, hi1, hsteps1, hrel1⟩ := El1Rust.set_address_space_steps hr (Or.inl rfl) hs
  have hk0 : Rust.Arm.bv c.mmu.BOOT_L1 = kernelTtbr σ.K := by
    show BitVec.ofNat 64 c.mmu.BOOT_L1.toNat = BitVec.ofNat 64 (σ.K.l1f * 4096 + 2 ^ 48 * 0)
    rw [hr.boot, Nat.mul_zero, Nat.add_zero]
  have hcache' : st1a.PerCpu_ttbr0 c.percpu.TPIDR_EL1 = st.PerCpu_ttbr0 c.percpu.TPIDR_EL1 := by rw [h1]
  have hk : (El1Rust.land ins1 s st1.mem).sys.TTBR0_EL1 = kernelTtbr σ.K ∧ st1.PerCpu_ttbr0 c.percpu.TPIDR_EL1 = 0 ∧
      st1.Tcb_ttbr0 = Rust.Field.set st.Tcb_ttbr0 t 0 := by
    rcases El1Rust.load_ttbr0_cases hl with ⟨hc0, e2⟩ | ⟨_, _, e2⟩ | ⟨_, hv0, _⟩
    · have hins : ins1 = [.daifSet 2, .msrDaif st.daif] := by
        apply append_cancel st.asm
        rw [← hi1, hs', e2, h1]
        show (st.asm ++ [Rust.Arm.Insn.daifSet 2]) ++ [Rust.Arm.Insn.msrDaif st.daif] = _
        rw [List.append_assoc]
        rfl
      subst hins
      refine ⟨hcache (by rw [← hcache']; exact hc0), ?_, ?_⟩
      · rw [hs', e2]
        exact hc0
      · rw [hs', e2, h1]
    · have hins : ins1 = [.daifSet 2, .dsbIshst, .msrTtbr0 c.mmu.BOOT_L1, .isb, .msrDaif st.daif] := by
        apply append_cancel st.asm
        rw [← hi1, hs', e2, h1]
        show ((st.asm ++ [Rust.Arm.Insn.daifSet 2]) ++ [.dsbIshst, .msrTtbr0 c.mmu.BOOT_L1, .isb]) ++
          [Rust.Arm.Insn.msrDaif st.daif] = _
        rw [List.append_assoc, List.append_assoc]
        rfl
      subst hins
      refine ⟨hk0, ?_, ?_⟩
      · rw [hs', e2]
        exact Rust.Field.set_same _ _ _
      · rw [hs', e2, h1]
    · exact absurd rfl hv0
  obtain ⟨hk1, hk2, hk3⟩ := hk
  obtain ⟨hasm2, hsteps2, hrel2, hf1, hf2, hf3, hf4⟩ := Mmu.drop_refines hc hrel1 hh
    (by rw [hk1]; exact kernelTtbr_ne hrel1.good.inv hh.live) hd
  have e : El1Rust.land ins1 s st1.mem = Mmu.after ins1 s (El1Rust.mmuSt st1) := rfl
  rw [e, after_after] at hsteps2 hrel2
  refine ⟨ins1 ++ (Mmu.flushAsidIns a.asid ++ Mmu.flushAsidIns a.asid), ?_, Mmu.steps_trans hsteps1 hsteps2, hrel2, hf1, hf2, hf3,
    hf4, hk2, t, hcur, hk3⟩
  rw [hasm2]
  show st1.asm ++ (Mmu.flushAsidIns a.asid ++ Mmu.flushAsidIns a.asid) = _
  rw [hi1, List.append_assoc]

/-- **No thread is left pointing at the destroyed address space**: after
the exit sequence, `TcbTtbrOk` holds for `(σ.destroy p).freeAsid P.asid`
if every thread other than the exiting one had a saved `TTBR0` that is 0
or a live address space's other than `p`'s there (a process is one
kernel thread, `os/src/process.rs:3`, and only `process_main` loads its
`TTBR0`, `process.rs:436`). -/
theorem exit_tcb {c : Sched.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st st1 : Sched.St}
    {m2 : Mmu.St} {a a' : Mmu.AddressSpace} {p : Nat} {P : Proc} {u u' : Unit}
    (hr : Mmu.Rel c.mmu σ (El1Rust.mmuSt st) s) (hh : Mmu.Handle σ p P a)
    (hcache : st.PerCpu_ttbr0 c.percpu.TPIDR_EL1 = 0 → s.sys.TTBR0_EL1 = kernelTtbr σ.K)
    (hothers : ∀ t, st.PerCpu_current c.percpu.TPIDR_EL1 ≠ .some t →
      El1Rust.TtbrArg ((σ.destroy p).freeAsid P.asid) (st.Tcb_ttbr0 t))
    (hs : Sched.set_address_space c 0 st = .ok (u, st1))
    (hd : Mmu.AddressSpace.drop c.mmu a (El1Rust.mmuSt st1) = .ok (u', a', m2)) :
    El1Rust.TcbTtbrOk ((σ.destroy p).freeAsid P.asid) st1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, t, hcur, he⟩ := exit_mm_steps hc hr hh hcache hs hd
  intro t'
  rw [he]
  by_cases e : t' = t
  · rw [e, Rust.Field.set_same]
    exact Or.inl rfl
  · rw [Rust.Field.set_other _ _ e]
    exact hothers t' (fun h2 => e (Option.some.inj (hcur.symm.trans h2)).symm)

/-- **A new process's pages were free**: after `Mm::new` created the address
space of the fresh process `p` (`σ₀.create p a l1 l2`, `new_spec`), a run
that changes only `p`'s address space (`Others`: `map_region_reach`,
`sbrk_reach`) gives `p` as pages only frames that were free in `σ₀` (or
already `p`'s there): never the kernel's, never another address space's.
So what the loader writes with `write_unchecked` into the new `Mm`
(`write_unchecked_spec`: only frames `p` owns), the ELF's segments
(`elf.rs:80-81`) and the stack and arguments (`mm.rs:304-322`), lands
only in the new process's frames. -/
theorem fresh_user_frame {σ0 σ2 : Sys} {p a l1 l2 f : Nat} (pre : CreatePre σ0 p a l1 l2)
    (ho : Others (σ0.create p a l1 l2) σ2 p) (hf : σ2.owner f = .user p) :
    σ0.owner f = .free ∨ (σ0.owner f).belongs p = true := by
  have own1 : (σ0.create p a l1 l2).owner f = upd (upd σ0.owner l1 (.l1 p)) l2 (.l2 p) f := rfl
  by_cases e2 : f = l2
  · rw [e2]
    exact Or.inl pre.l2_free
  by_cases e1 : f = l1
  · rw [e1]
    exact Or.inl pre.l1_free
  have e0 : (σ0.create p a l1 l2).owner f = σ0.owner f := by
    rw [own1, upd_ne _ _ e2, upd_ne _ _ e1]
  rcases ho.chg f with e | e
  · rw [← e0, e, hf]
    exact Or.inr (belongs_self_user p)
  · rw [← e0]
    exact e

/-! ## Runs on a new address space, and dropping one that was never loaded -/

/-- A run of the memory map's code from `st` (with handle `a` of `p`'s
address space) to `st'` (with handle `a'`) that, from every state related
to the model with `a` live, is a `Reach` run: it changes page tables only
through steps of `p`'s address space and issues no `msr ttbr0_el1`. -/
def Local (c : Mm.Ctx) (p : Nat) (st : Mm.St) (a : Mmu.AddressSpace) (st' : Mm.St) (a' : Mmu.AddressSpace) : Prop :=
  ∀ (σ : Sys) (s : State) (P : Proc), Mmu.Rel c.mmu σ (mmuSt st) s → Mmu.Handle σ p P a → Reach c σ s st p a' st'

theorem local_refl (c : Mm.Ctx) (p : Nat) (st : Mm.St) (a : Mmu.AddressSpace) : Local c p st a st a :=
  fun _ _ _ hr hh => reach_refl hr hh

/-- A `Reach` run followed by a `Local` one is a `Reach` run. -/
theorem reach_local {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {p : Nat} {a a' : Mmu.AddressSpace}
    (h : Reach c σ0 s0 st0 p a st) (hl : Local c p st a st' a') : Reach c σ0 s0 st0 p a' st' := by
  obtain ⟨σ, P, l, hasm, hn, hs, hr, hh, ho, hfl⟩ := h
  obtain ⟨σ', P', l', hasm', hn', hs', hr', hh', ho', hfl2⟩ := hl σ _ P hr hh
  rw [after_after] at hs' hr'
  refine ⟨σ', P', l ++ l', ?_, noTtbr_append l l' hn hn', Mmu.steps_trans hs hs', hr', hh', others_trans ho ho',
    fun f0 => hfl2 (hfl f0)⟩
  rw [hasm', hasm, List.append_assoc]

theorem local_trans {c : Mm.Ctx} {p : Nat} {st1 st2 st3 : Mm.St} {a1 a2 a3 : Mmu.AddressSpace}
    (h1 : Local c p st1 a1 st2 a2) (h2 : Local c p st2 a2 st3 a3) : Local c p st1 a1 st3 a3 :=
  fun σ s P hr hh => reach_local (h1 σ s P hr hh) h2

theorem local_map_region {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {st st' : Mm.St} {p : Nat} {m m' : Mm.Mm}
    {start end_ : UInt64} {perms : Mmu.PagePerms} {kind : Mm.VmaKind} {r : Rust.Result Unit Mm.Errno}
    (h : Mm.Mm.map_region c m start end_ perms kind st = .ok (r, m', st')) : Local c p st m.space st' m'.space :=
  fun _ _ _ hr hh => map_region_reach hc hr hh h

/-- `write_unchecked` into `p`'s address space (an accepted step that
writes only `p`'s frames, `write_unchecked_spec`) is a `Local` run. -/
theorem local_write_unchecked {c : Mm.Ctx} {st st' : Mm.St} {p : Nat} {m : Mm.Mm} {va : UInt64} {data : Rust.Slice}
    {r : Rust.Result Unit Mm.Errno} (h : Mm.Mm.write_unchecked c m va data st = .ok (r, st')) :
    Local c p st m.space st' m.space := by
  intro σ s P hr hh
  obtain ⟨est, hs, hr', hw, _⟩ := write_unchecked_spec hr hh h
  have ea : st'.asm = st.asm := by rw [est]
  have e : Mmu.after [] s (mmuSt st') = { s with mem := armMem st'.mem } := rfl
  have hfl' : FL c st → FL c st' := fun f0 => by
    refine fl_mem hr f0 (by rw [est]) (by rw [est]) (fun x hx => ?_)
    by_cases hne : st'.mem x = st.mem x
    · exact hne
    · have := hw x hne
      rw [hx] at this
      cases this
  refine ⟨σ, P, [], by rw [ea, List.append_nil], True.intro, ?_, ?_, hh, others_refl σ p, hfl'⟩
  · rw [e]
    exact hs
  · rw [e]
    exact hr'

/-- Instructions without `msr ttbr0_el1` keep the core's `TTBR0_EL1`, so
the kernel's tables or another live address space's stay loaded. -/
theorem fresh_not_loaded {σ0 σ : Sys} {s0 : State} {p : Nat} {P : Proc} (ht : TtbrOk σ0 s0.sys.TTBR0_EL1)
    (hfresh : σ0.procs p = .none) (hi : Inv σ) (hp : σ.procs p = .some P) (hK : σ.K = σ0.K)
    (hq : ∀ q, q ≠ p → σ.procs q = σ0.procs q) : s0.sys.TTBR0_EL1 ≠ ttbrOf P.l1 P.asid := by
  rcases ht with hk | ⟨q, Q, hq0, hQ⟩
  · rw [hk, ← hK]
    exact kernelTtbr_ne hi hp
  · have hne : q ≠ p := fun e => by
      rw [e, hfresh] at hq0
      cases hq0
    have hq1 : σ.procs q = .some Q := by rw [hq q hne]; exact hq0
    intro e
    rw [hQ] at e
    have okQ := hi.procs q Q hq1
    have okP := hi.procs p P hp
    have ea := congrArg (fun v => fld v 48 16) e
    have e1 : fld (ttbrOf Q.l1 Q.asid) 48 16 = Q.asid := ttbr_asid okQ.l1_lt (lt_256_lt_16 okQ.asid_lt)
    have e2 : fld (ttbrOf P.l1 P.asid) 48 16 = P.asid := ttbr_asid okP.l1_lt (lt_256_lt_16 okP.asid_lt)
    have e3 : Q.asid = P.asid := e1.symm.trans (ea.trans e2)
    exact hne (hi.asid_inj q p Q P hq1 hp e3)

/-- The owner of a frame after creating `p`, a run on `p` and destroying
`p`, is its owner after destroying `p` at the start (see `spawn_rollback`). -/
theorem rollback_owner {p : Nat} {o0 o1 o2 : Owner} (f1 : o1 = o0 ∨ (o0 = .free ∧ o1.belongs p = true))
    (f2 : o1 = o2 ∨ o1 = .free ∨ o1.belongs p = true) (f3 : o2 = o1 ∨ o2 = .free ∨ o2.belongs p = true) :
    (if o2.belongs p = true then Owner.free else o2) = (if o0.belongs p = true then Owner.free else o0) := by
  cases h0 : o0.belongs p with
  | true =>
    show (if o2.belongs p = true then Owner.free else o2) = .free
    cases h2 : o2.belongs p with
    | true => rfl
    | false =>
      show o2 = .free
      rcases f3 with e | e | e
      · rcases f1 with e1 | ⟨e1, _⟩
        · rw [e, e1] at h2
          rw [h2] at h0
          cases h0
        · rw [e1] at h0
          cases h0
      · exact e
      · rw [e] at h2
        cases h2
  | false =>
    show (if o2.belongs p = true then Owner.free else o2) = o0
    cases h2 : o2.belongs p with
    | true =>
      show Owner.free = o0
      rcases f1 with e1 | ⟨e1, _⟩
      · rcases f2 with e | e | e
        · rw [← e, e1] at h2
          rw [h2] at h0
          cases h0
        · rw [← e1, e]
        · rw [e1] at e
          rw [e] at h0
          cases h0
      · exact e1.symm
    | false =>
      show o2 = o0
      rcases f3 with e | e | e
      · rcases f1 with e1 | ⟨_, e1⟩
        · rw [e, e1]
        · rw [e, e1] at h2
          cases h2
      · rw [e]
        rcases f1 with e1 | ⟨e1, _⟩
        · rcases f2 with e2 | e2 | e2
          · rw [← e1, e2, e]
          · rw [← e1, e2]
          · rw [e1] at e2
            rw [e2] at h0
            cases h0
        · exact e1.symm
      · rw [e] at h2
        cases h2

theorem sys_eq {σ σ' : Sys} (hK : σ.K = σ'.K) (hp : σ.procs = σ'.procs) (ho : σ.owner = σ'.owner)
    (ha : σ.asidUsed = σ'.asidUsed) : σ = σ' := by
  cases σ with
  | mk K1 p1 o1 a1 =>
    cases σ' with
    | mk K2 p2 o2 a2 =>
      have e1 : K1 = K2 := hK
      have e2 : p1 = p2 := hp
      have e3 : o1 = o2 := ho
      have e4 : a1 = a2 := ha
      subst e1
      subst e2
      subst e3
      subst e4
      rfl

/-- **`spawn`'s error paths roll the model back** (`os/src/process.rs:326-335`,
`386-391`, `416-421`): `Mm::new` creates the fresh process `p`'s address
space (`new_spec`), a run on it alone follows (`Local`: what `elf::load`
and `setup_stack` do, `map_region`, `write_unchecked`, ...), and then the
`Mm` is dropped (`Drop for AddressSpace`, its drop glue) without ever
having been loaded, while whatever `TTBR0_EL1` held at the start of
`spawn` (the kernel's tables or the spawning process's) is still loaded.
The whole is a run of accepted `Steps` from `σ₀` to `σ₀.destroy p`, which
is `σ₀` if no frame was `p`'s (`destroy_unused`): every frame and the ASID
`Mm::new` took, every page and table the run added, are free again
(`Mmu.drop_refines`), nothing else changed, `TTBR0_EL1` is as it was, and
`Mmu.Rel` holds. -/
theorem spawn_rollback {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st1 st2 : Mm.St}
    {p : Nat} {m : Mm.Mm} {a a' : Mmu.AddressSpace} {u : Unit} {m3 : Mmu.St}
    (hr : Mmu.Rel c.mmu σ0 (mmuSt st0) s0) (hfresh : σ0.procs p = .none)
    (hnew : Mm.Mm.new c st0 = .ok (.ok m, st1)) (hrun : Local c p st1 m.space st2 a)
    (hd : Mmu.AddressSpace.drop c.mmu a (mmuSt st2) = .ok (u, a', m3)) :
    ∃ ins, m3.asm = st0.asm ++ ins ∧ NoTtbr ins ∧
      Steps σ0 s0 (σ0.destroy p) (Mmu.after ins s0 m3) ∧ Mmu.Rel c.mmu (σ0.destroy p) m3 (Mmu.after ins s0 m3) ∧
      (Mmu.after ins s0 m3).sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 := by
  obtain ⟨σ1, ins1, hasm1, _, hs1, hr1, hok, _⟩ := new_spec hc hr hfresh hnew
  obtain ⟨hins1, _, a0, l1, l2, pre, eσ1, hh1⟩ := hok m rfl
  subst eσ1
  obtain ⟨σ2, P2, l, hasm2, hn2, hs2, hr2, hh2, ho, _⟩ := hrun _ _ _ hr1 hh1
  rw [after_after] at hs2 hr2
  have hn12 : NoTtbr (ins1 ++ l) := noTtbr_append ins1 l (by rw [hins1]; exact True.intro) hn2
  have httbr2 : (Mmu.after (ins1 ++ l) s0 (mmuSt st2)).sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 :=
    noTtbr_ttbr0 (ins1 ++ l) s0 hn12
  have hq : ∀ q, q ≠ p → σ2.procs q = σ0.procs q := fun q hne => by
    rw [ho.procs q hne]
    exact upd_ne _ _ hne
  have hnl : (Mmu.after (ins1 ++ l) s0 (mmuSt st2)).sys.TTBR0_EL1 ≠ ttbrOf P2.l1 P2.asid := by
    rw [httbr2]
    exact fresh_not_loaded hr.good.ttbr hfresh hr2.good.inv hh2.live ho.K hq
  obtain ⟨hasm3, hs3, hr3, _, _, _, _⟩ := Mmu.drop_refines hc hr2 hh2 hnl hd
  rw [after_after] at hs3 hr3
  obtain ⟨P2', hP2', eP2, _⟩ := ho.pasid (Proc.empty a0 l1 l2) (upd_eq _ _ _)
  have eP : P2.asid = a0 := by
    rw [hh2.live] at hP2'
    injection hP2' with e
    rw [e]
    exact eP2
  have eσ : (σ2.destroy p).freeAsid P2.asid = σ0.destroy p := by
    refine sys_eq (σ := (σ2.destroy p).freeAsid P2.asid) (σ' := σ0.destroy p) ho.K ?_ ?_ ?_
    · funext q
      by_cases e : q = p
      · show upd σ2.procs p .none q = upd σ0.procs p .none q
        rw [e, upd_eq, upd_eq]
      · show upd σ2.procs p .none q = upd σ0.procs p .none q
        rw [upd_ne _ _ e, upd_ne _ _ e]
        exact hq q e
    · funext x
      show (if (σ2.owner x).belongs p = true then Owner.free else σ2.owner x) =
        (if (σ0.owner x).belongs p = true then Owner.free else σ0.owner x)
      apply rollback_owner (o1 := (σ0.create p a0 l1 l2).owner x) _ (ho.chg x) (ho.into x)
      show upd (upd σ0.owner l1 (.l1 p)) l2 (.l2 p) x = σ0.owner x ∨
        (σ0.owner x = .free ∧ (upd (upd σ0.owner l1 (.l1 p)) l2 (.l2 p) x).belongs p = true)
      by_cases e2 : x = l2
      · rw [e2, upd_eq]
        exact Or.inr ⟨pre.l2_free, belongs_self_l2 p⟩
      · rw [upd_ne _ _ e2]
        by_cases e1 : x = l1
        · rw [e1, upd_eq]
          exact Or.inr ⟨pre.l1_free, belongs_self_l1 p⟩
        · rw [upd_ne _ _ e1]
          exact Or.inl rfl
    · funext y
      show upd σ2.asidUsed P2.asid false y = σ0.asidUsed y
      rw [ho.asid, eP]
      by_cases e : y = a0
      · rw [e, upd_eq]
        exact pre.asid_free.symm
      · rw [upd_ne _ _ e]
        show upd σ0.asidUsed a0 true y = σ0.asidUsed y
        rw [upd_ne _ _ e]
  rw [eσ] at hs3 hr3
  have hn3 : NoTtbr (ins1 ++ l ++ (Mmu.flushAsidIns a.asid ++ Mmu.flushAsidIns a.asid)) :=
    noTtbr_append _ _ hn12 True.intro
  refine ⟨ins1 ++ l ++ (Mmu.flushAsidIns a.asid ++ Mmu.flushAsidIns a.asid), ?_, hn3,
    Mmu.steps_trans hs1 (Mmu.steps_trans hs2 hs3), hr3, noTtbr_ttbr0 _ s0 hn3⟩
  rw [hasm3]
  show st2.asm ++ _ = _
  rw [hasm2, hasm1, List.append_assoc, List.append_assoc, List.append_assoc]

/-- Destroying an address space id that is not live and owns no frame
changes nothing. -/
theorem destroy_unused {σ : Sys} {p : Nat} (hp : σ.procs p = .none) (ho : ∀ x, (σ.owner x).belongs p = false) :
    σ.destroy p = σ := by
  refine sys_eq (σ := σ.destroy p) (σ' := σ) rfl ?_ ?_ ?_
  · funext q
    by_cases e : q = p
    · show upd σ.procs p .none q = σ.procs q
      rw [e, upd_eq, hp]
    · exact upd_ne _ _ e
  · funext x
    show (if (σ.owner x).belongs p = true then Owner.free else σ.owner x) = σ.owner x
    rw [ho x]
    rfl
  · rfl

end PtOs.MmRust
