/-!
# Dropping a process: `Arc<Process>`, translated

`Arc<Process>` is counted (`St.Process_strong`, `rust/README.md`, "Process
creation and reaping"); dropping one is the generated `Process.dropArc`: the
count goes down, and at the last reference the process's fields with drops
are dropped, its memory map's `AddressSpace` among them
(`Drop for AddressSpace`: the address space destroyed, `drop_refines`).

The drops a system call of process `q` (object `p`) makes:

* `Sub σ' σ q`: `σ'` is `σ` with address spaces other than `q`'s destroyed
  (and their ASIDs freed): fewer guarded bytes (`guarded_sub`), the same
  kernel buffers (`kernelBuf_sub`), the opaque functions' contract kept
  (`kOnly_sub`).
* `Ran c σ s q p cur`: accepted `Steps` from `(σ, s)` to a state where the
  system call's invariants (`Pre`) hold again for `cur`, the system having
  lost only other address spaces (`Sub`). `ran_uk`: a `UK` run extends it;
  `done_ran`: it is `Done`.
* **`dropArc_ran`**: from `Pre`, dropping a reference to any object `a` is
  `Ran`, provided `a` is not `p` or `p` has another two references (its
  thread's and the process table's). At the last reference to an object
  with a memory map (another process's, `Objs.other`: its address space is
  not loaded, `TtbrQ`), its address space is destroyed; the drop of its fd
  table is an opaque drop (`KOnly`).
-/

import PtOs.SyscallRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## Losing other address spaces -/

/-- `σ'` is `σ` with some address spaces other than `q`'s destroyed. -/
structure Sub (σ' σ : Sys) (q : Nat) : Prop where
  K : σ'.K = σ.K
  owner : ∀ x, σ'.owner x = σ.owner x ∨ σ'.owner x = .free
  procs : ∀ r P, σ'.procs r = .some P → σ.procs r = .some P
  self : σ'.procs q = σ.procs q
  kernel : ∀ x, σ.owner x = .kernel → σ'.owner x = .kernel

theorem sub_refl (σ : Sys) (q : Nat) : Sub σ σ q :=
  ⟨rfl, fun _ => Or.inl rfl, fun _ _ h => h, rfl, fun _ h => h⟩

theorem sub_trans {σ2 σ1 σ0 : Sys} {q : Nat} (h2 : Sub σ2 σ1 q) (h1 : Sub σ1 σ0 q) : Sub σ2 σ0 q := by
  refine ⟨h2.K.trans h1.K, fun x => ?_, fun r P h => h1.procs r P (h2.procs r P h), h2.self.trans h1.self,
    fun x h => h2.kernel x (h1.kernel x h)⟩
  rcases h2.owner x with e | e
  · rw [e]
    exact h1.owner x
  · exact Or.inr e

/-- Destroying another address space and freeing an ASID. -/
theorem sub_destroy {σ : Sys} {q r : Nat} (hne : r ≠ q) (A : Nat) : Sub ((σ.destroy r).freeAsid A) σ q := by
  refine ⟨rfl, fun x => ?_, fun t P h => ?_, ?_, fun x h => ?_⟩
  · show (if (σ.owner x).belongs r = true then Owner.free else σ.owner x) = σ.owner x ∨
      (if (σ.owner x).belongs r = true then Owner.free else σ.owner x) = Owner.free
    by_cases e : (σ.owner x).belongs r = true
    · exact Or.inr (if_pos e)
    · exact Or.inl (if_neg e)
  · have h' : upd σ.procs r .none t = .some P := h
    by_cases e : t = r
    · rw [e, upd_eq] at h'
      cases h'
    · rw [upd_ne _ _ e] at h'
      exact h'
  · show upd σ.procs r .none q = σ.procs q
    exact upd_ne _ _ (Ne.symm hne)
  · show (if (σ.owner x).belongs r = true then Owner.free else σ.owner x) = Owner.kernel
    rw [h]
    rfl

theorem isTable_free : Owner.free.isTable = false := rfl

/-- Fewer bytes are guarded. -/
theorem guarded_sub {σ' σ : Sys} {q x : Nat} (h : Sub σ' σ q) (hx : Guarded σ' x) : Guarded σ x := by
  rcases hx with hp | ⟨r, hr⟩ | hf
  · rcases hp with e | e | e | e
    · exact Or.inl (Or.inl (by rw [← h.K]; exact e))
    · exact Or.inl (Or.inr (Or.inl (by rw [← h.K]; exact e)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (by rw [← h.K]; exact e))))
    · rcases h.owner (x / 4096) with o | o
      · exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [← o]; exact e))))
      · rw [o] at e
        cases e
  · rcases h.owner (x / 4096) with o | o
    · exact Or.inr (Or.inl ⟨r, by rw [← o]; exact hr⟩)
    · rw [o] at hr
      cases hr
  · -- A frame free in `σ'` was free in `σ` or belonged to a destroyed address
    -- space: one of its tables (protected) or pages (a user frame).
    rcases h.owner (x / 4096) with o | o
    · exact Or.inr (Or.inr (by rw [← o]; exact hf))
    · cases e : σ.owner (x / 4096) with
      | free => exact Or.inr (Or.inr e)
      | kernel => rw [h.kernel _ e] at hf; cases hf
      | l1 r => exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [e]; rfl))))
      | l2 r => exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [e]; rfl))))
      | l3 r j => exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [e]; rfl))))
      | user r => exact Or.inr (Or.inl ⟨r, e⟩)

/-- A kernel buffer is in frames the kernel owns. -/
theorem kernelBuf_kernel {σ : Sys} {b : Rust.Slice} (hb : KernelBuf σ b) {x : Nat} (h1 : b.ptr.toNat ≤ x)
    (h2 : x < b.ptr.toNat + b.len.toNat) : σ.owner (x / 4096) = .kernel := by
  obtain ⟨np, nu, nf⟩ := hb x h1 h2
  cases e : σ.owner (x / 4096) with
  | free => exact absurd e nf
  | kernel => rfl
  | l1 r => exact absurd (Or.inr (Or.inr (Or.inr (by rw [e]; rfl)))) np
  | l2 r => exact absurd (Or.inr (Or.inr (Or.inr (by rw [e]; rfl)))) np
  | l3 r j => exact absurd (Or.inr (Or.inr (Or.inr (by rw [e]; rfl)))) np
  | user r => exact absurd e (nu r)

theorem kernelBuf_sub {σ' σ : Sys} {q : Nat} {b : Rust.Slice} (h : Sub σ' σ q) (hb : KernelBuf σ b) : KernelBuf σ' b := by
  intro x h1 h2
  obtain ⟨np, nu, nf⟩ := hb x h1 h2
  have hk : σ'.owner (x / 4096) = .kernel := h.kernel _ (kernelBuf_kernel hb h1 h2)
  refine ⟨fun hp => ?_, fun r e => ?_, fun e => ?_⟩
  · exact np (guarded_sub (x := x) h (Or.inl hp) |>.elim id (fun g => g.elim (fun ⟨r, hr⟩ => absurd hr (nu r))
      (fun hf => absurd hf nf)))
  · rw [hk] at e
    cases e
  · rw [hk] at e
    cases e

theorem bufsK_sub {σ' σ : Sys} {q : Nat} {b : Rust.Bufs} (h : Sub σ' σ q) (hb : BufsK σ b) : BufsK σ' b := by
  intro i n h0 hw x h1 h2
  obtain ⟨hk, n1, n2, n3⟩ := hb i n h0 hw x h1 h2
  rw [h.K]
  exact ⟨h.kernel _ hk, n1, n2, n3⟩

theorem kOnly_sub {α : Type} {σ' σ : Sys} {q : Nat} {f : Mm.St → Rust.Out (α × Mm.St)} (h : Sub σ' σ q) (hf : KOnly σ f) :
    KOnly σ' f := by
  intro st r e
  have o := hf st r e
  exact ⟨o.asids, o.pool, o.asm, o.stack, o.bufs, o.mm, fun x hx => o.mem x (guarded_sub h hx), o.strong, o.table, o.pid⟩

theorem kOnlyM_sub {α β : Type} {σ' σ : Sys} {q : Nat} {f : Mm.St → Rust.Out (α × β × Mm.St)} (h : Sub σ' σ q)
    (hf : KOnlyM σ f) : KOnlyM σ' f := by
  intro st r e
  have o := hf st r e
  exact ⟨o.asids, o.pool, o.asm, o.stack, o.bufs, o.mm, fun x hx => o.mem x (guarded_sub h hx), o.strong, o.table, o.pid⟩

theorem handle_sub {σ' σ : Sys} {q r : Nat} {P : Proc} {a : Mmu.AddressSpace} (h : Sub σ' σ q) (hh : Mmu.Handle σ' r P a) :
    Mmu.Handle σ r P a :=
  ⟨h.procs r P hh.live, hh.l1, hh.asid, hh.pages⟩

/-! ## Runs of a system call that may destroy other address spaces -/

/-- The run is a run of accepted steps keeping `Mmu.Rel`. -/
def Done (c : Mm.Ctx) (σ : Sys) (s : State) (st' : Mm.St) : Prop :=
  ∃ σ' s', Steps σ s σ' s' ∧ Mmu.Rel c.mmu σ' (mmuSt st') s'

/-- The run from `(σ, s)` reached `cur`: accepted steps to a state where the
system call's invariants hold again, only other address spaces lost. -/
def Ran (c : Mm.Ctx) (σ : Sys) (s : State) (q : Nat) (p : UInt64) (cur : Mm.St) : Prop :=
  ∃ σ' s', Steps σ s σ' s' ∧ Pre c σ' s' q p cur ∧ Sub σ' σ q

theorem ran_refl {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St} (E : Pre c σ s q p st) :
    Ran c σ s q p st :=
  ⟨σ, s, Steps.refl σ s, E, sub_refl σ q⟩

theorem done_ran {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {cur : Mm.St} (h : Ran c σ s q p cur) :
    Done c σ s cur := by
  obtain ⟨σ', s', hs, E, _⟩ := h
  exact ⟨σ', s', hs, E.rel⟩

/-- `Pre` after a `UK` run (the memory written back). -/
theorem pre_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} (E : Pre c σ s q p st)
    (k : UKW σ q st cur) : Pre c σ { s with mem := armMem cur.mem } q p cur := by
  have hb : BufsK σ cur.bufs := by
    intro i n
    rw [k.bufs]
    exact E.bufs i n
  refine ⟨pre_rel E k, pre_mm E k, pre_stack E k, hb, ⟨fun a m hne hm => ?_, fun a b ma mb r P R hne ha hb => ?_⟩, E.ttbr,
    fl_ukw E.rel E.fl k⟩
  · rw [k.mm] at hm
    exact E.objs.other a m hne hm
  · rw [k.mm] at ha hb
    exact E.objs.inj a b ma mb r P R hne ha hb

/-- A `UK` run (relative to the system the run reached) extends it. -/
theorem ran_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {cur cur' : Mm.St} (h : Ran c σ s q p cur)
    (k : ∀ σ' s', Sub σ' σ q → Pre c σ' s' q p cur → UKW σ' q cur cur') : Ran c σ s q p cur' := by
  obtain ⟨σ', s', hs, E, hsub⟩ := h
  have k' := k σ' s' hsub E
  exact ⟨σ', _, Mmu.steps_trans hs (uk_steps E.rel k').1, pre_uk E k', hsub⟩

/-- A run that changes nothing `UK` constrains. -/
theorem ukw_of_eq {σ : Sys} {q : Nat} {st cur : Mm.St} (ha : cur.ASIDS = st.ASIDS) (hp : cur.POOL = st.POOL)
    (hs : cur.asm = st.asm) (hk : cur.stack.addr = st.stack.addr) (hb : cur.bufs.addr = st.bufs.addr)
    (hm : cur.Process_mm = st.Process_mm) (hme : cur.mem = st.mem) : UKW σ q st cur :=
  ukw_same (ukw_refl σ q st) ha hp hs hk hb hm hme

/-! ## `UKW` runs: `UK` but for the references they take and drop -/

theorem ukw_grow {σ : Sys} {q : Nat} {st cur : Mm.St} {g : Rust.Heap} (k : UKW σ q st cur) :
    UKW σ q st { cur with heap := g } :=
  ukw_same k rfl rfl rfl rfl rfl rfl rfl

theorem ukw_placeBytes {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {l : List UInt8}
    {t : Rust.Slice × Rust.Mem × Rust.Bufs} (E : Pre c σ s q p st) (k : UKW σ q st cur)
    (h : Rust.placeBytes cur.mem cur.bufs l = .ok t) :
    UKW σ q st { cur with mem := t.2.1, bufs := t.2.2 } ∧ KernelBuf σ t.1 ∧ t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 :=
  let r := uk_placeBytes_w (uk_refl σ q cur) (pre_bufs E k) h
  ⟨ukw_trans k r.1.w, r.2⟩

theorem ukw_copyOut {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {va : UInt64}
    {data : Rust.Slice} {r : Rust.Result Unit Mm.Errno × Mm.St} (E : Pre c σ s q p st) (k : UKW σ q st cur)
    (h : Mm.copy_out c p va data cur = .ok r) : UKW σ q st r.2 ∧ r.2.Process_strong = cur.Process_strong :=
  let u := copy_out_uk (pre_uk E k) (uk_refl σ q cur) h
  ⟨ukw_trans k u.w, u.strong⟩

theorem ukw_stackBuf {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {len : UInt64}
    {t : Rust.Slice × Rust.Mem × Rust.Stack} (E : Pre c σ s q p st) (k : UKW σ q st cur) (hl : len.toNat ≤ 256)
    (h : Rust.stackBuf cur.mem cur.stack len = .ok t) :
    UKW σ q st { cur with mem := t.2.1, stack := t.2.2 } ∧ KernelBuf σ t.1 ∧ t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 :=
  let r := uk_stackBuf (pre_uk E k) (uk_refl σ q cur) hl h
  ⟨ukw_trans k r.1.w, r.2⟩

theorem ukw_copyFromList {σ : Sys} {q : Nat} {st cur : Mm.St} {d : Rust.Slice} {l : List UInt8} {m' : Rust.Mem}
    (k : UKW σ q st cur) (hb : KernelBuf σ d) (h : Rust.copyFromList cur.mem d l = .ok m') :
    UKW σ q st { cur with mem := m' } :=
  ukw_trans k (uk_copyFromList (uk_refl σ q cur) hb h).w

/-! ## `Process.dropArc` -/

/-- Setting an object's field to the value it has changes nothing. -/
theorem field_set_self {α : Type} (f : Rust.Field α) (a : UInt64) : Rust.Field.set f a (f a) = f := by
  funext x
  show (if x = a then f a else f x) = f x
  by_cases e : x = a
  · rw [if_pos e, e]
  · rw [if_neg e]

/-- `TTBR0_EL1` is not another process's tables. -/
theorem ttbrQ_ne {σ : Sys} {s : State} {q r : Nat} {P : Proc} (hi : Inv σ) (ht : TtbrQ σ q s) (hr : σ.procs r = .some P)
    (hne : r ≠ q) : s.sys.TTBR0_EL1 ≠ ttbrOf P.l1 P.asid := by
  rcases ht with hk | ⟨Q, hq, hQ⟩
  · rw [hk]
    exact kernelTtbr_ne hi hr
  · intro e
    rw [hQ] at e
    have okQ := hi.procs q Q hq
    have okP := hi.procs r P hr
    have ea := congrArg (fun v => fld v 48 16) e
    have e1 : fld (ttbrOf Q.l1 Q.asid) 48 16 = Q.asid := ttbr_asid okQ.l1_lt (lt_256_lt_16 okQ.asid_lt)
    have e2 : fld (ttbrOf P.l1 P.asid) 48 16 = P.asid := ttbr_asid okP.l1_lt (lt_256_lt_16 okP.asid_lt)
    have e3 : Q.asid = P.asid := e1.symm.trans (ea.trans e2)
    exact hne (hi.asid_inj q r Q P hq hr e3).symm

/-- The state after the last reference's bookkeeping (count 0, the object
freed). -/
def freed (st : Mm.St) (a : UInt64) : Mm.St :=
  { st with Process_strong := Rust.Field.set st.Process_strong a 0, heap := { st.heap with frees := st.heap.frees ++ [a] } }

/-- The drop of a process's memory map at the last reference: destroying
another process's address space (not loaded) is `Ran`, and the object's
field is `None`. -/
theorem mmDrop_ran {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p a : UInt64}
    {st : Mm.St} {m : Mm.Mm} {r : Unit × Mm.St} (E : Pre c σ s q p st) (hne : a ≠ p) (hm : st.Process_mm a = .some m)
    (h : Mm.Mm.drop c m { st with Process_mm := Rust.Field.set st.Process_mm a .none } = .ok r) :
    ∃ σ' s', Steps σ s σ' s' ∧ Pre c σ' s' q p r.2 ∧ Sub σ' σ q ∧ r.2.Process_strong = st.Process_strong ∧
      r.2.Process_files = st.Process_files ∧ r.2.TABLE = st.TABLE ∧ r.2.heap = st.heap := by
  obtain ⟨rr, P, hrq, hh⟩ := E.objs.other a m hne hm
  unfold Mm.Mm.drop at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, h2, h1⟩ := Rust.bind_eq_ok h1
  cases h1
  cases h
  have hd : Mmu.AddressSpace.drop c.mmu m.space (mmuSt st) = .ok t2 := h2
  have hnl := ttbrQ_ne E.rel.good.inv E.ttbr hh.live hrq
  obtain ⟨t2a, t2b, t2c⟩ := t2
  obtain ⟨hasm, hs, hr, _, _, _, _⟩ := Mmu.drop_refines hc E.rel hh hnl hd
  have hsub := sub_destroy (σ := σ) hrq P.asid
  have hn : NoTtbr (Mmu.flushAsidIns m.space.asid ++ Mmu.flushAsidIns m.space.asid) := True.intro
  have httbr : (Mmu.after (Mmu.flushAsidIns m.space.asid ++ Mmu.flushAsidIns m.space.asid) s t2c).sys.TTBR0_EL1 =
      s.sys.TTBR0_EL1 := noTtbr_ttbr0 _ s hn
  refine ⟨_, _, hs, ⟨hr, ?_, fun i => kernelBuf_sub hsub (E.stack i), bufsK_sub hsub E.bufs,
    ⟨fun b mb hb hmb => ?_, fun b b' mb mb' r' P' R' hbb hmb hmb' h1' h2' => ?_⟩, ?_, ?_⟩, hsub, rfl, rfl, rfl, rfl⟩
  · intro mp hmp
    have hmp' : st.Process_mm p = .some mp := by
      have e : Rust.Field.set st.Process_mm a .none p = st.Process_mm p := if_neg (Ne.symm hne)
      rw [← e]
      exact hmp
    obtain ⟨Pq, hq⟩ := E.mm mp hmp'
    refine ⟨Pq, ⟨?_, hq.l1, hq.asid, hq.pages⟩⟩
    rw [hsub.self]
    exact hq.live
  · by_cases e : b = a
    · have : Rust.Field.set st.Process_mm a .none b = .none := by rw [e]; exact if_pos rfl
      have hmb2 : Rust.Field.set st.Process_mm a .none b = .some mb := hmb
      rw [this] at hmb2
      cases hmb2
    · have hmb' : st.Process_mm b = .some mb := by
        have e2 : Rust.Field.set st.Process_mm a .none b = st.Process_mm b := if_neg e
        rw [← e2]
        exact hmb
      obtain ⟨rb, Pb, hrbq, hhb⟩ := E.objs.other b mb hb hmb'
      have hrb : rb ≠ rr := fun e3 => E.objs.inj b a mb m rb Pb P e hmb' hm hhb (by rw [e3]; exact hh)
      refine ⟨rb, Pb, hrbq, ⟨?_, hhb.l1, hhb.asid, hhb.pages⟩⟩
      show upd σ.procs rr .none rb = .some Pb
      rw [upd_ne _ _ hrb]
      exact hhb.live
  · have get : ∀ x mx, (wb { st with Process_mm := Rust.Field.set st.Process_mm a .none } t2c).Process_mm x = .some mx →
        st.Process_mm x = .some mx ∧ x ≠ a := by
      intro x mx hx
      by_cases e : x = a
      · have : Rust.Field.set st.Process_mm a .none x = .none := by rw [e]; exact if_pos rfl
        have hx2 : Rust.Field.set st.Process_mm a .none x = .some mx := hx
        rw [this] at hx2
        cases hx2
      · have e2 : Rust.Field.set st.Process_mm a .none x = st.Process_mm x := if_neg e
        exact ⟨by rw [← e2]; exact hx, e⟩
    exact E.objs.inj b b' mb mb' r' P' R' hbb (get b mb hmb).1 (get b' mb' hmb').1 (handle_sub hsub h1') (handle_sub hsub h2')
  · show TtbrQ ((σ.destroy rr).freeAsid P.asid) q (Mmu.after _ s t2c)
    unfold TtbrQ
    rw [httbr]
    rcases E.ttbr with hk | ⟨Q, hq, hQ⟩
    · exact Or.inl hk
    · exact Or.inr ⟨Q, by rw [hsub.self]; exact hq, hQ⟩
  · obtain ⟨hf, _, ha⟩ := Mmu.drop_keeps hc E.relF hh hd
    exact ⟨hf, ha⟩

/-- **Dropping a reference to a process object** (`Process.dropArc`) from
`Pre` is `Ran`, if the object is not the calling process's or that has two
more references; the calling process's count goes down only if it is the
object. -/
theorem dropArc_ran {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p a : UInt64}
    {st : Mm.St} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St}
    (E : Pre c σ s q p st) (hfd : ∀ x, KOnly σ (drop_FdTable x)) (hp : a = p → 2 ≤ st.Process_strong p)
    (h : Mm.Process.dropArc c drop_FdTable a st = .ok r) :
    Ran c σ s q p r.2 ∧ r.2.Process_strong p = (if a = p then st.Process_strong p - 1 else st.Process_strong p) ∧
      r.2.TABLE = st.TABLE := by
  unfold Mm.Process.dropArc at h
  by_cases h0 : st.Process_strong a = 0
  · rw [if_pos h0] at h
    cases h
  rw [if_neg h0] at h
  by_cases h1 : st.Process_strong a = 1
  · rw [if_pos h1] at h
    have hne : a ≠ p := fun e => by
      have := hp e
      rw [← e, h1] at this
      exact absurd this (by decide)
    -- The memory map, then the fd table, then the bookkeeping.
    obtain ⟨r0, h0', h⟩ := Rust.bind_eq_ok h
    obtain ⟨r1, h1', h⟩ := Rust.bind_eq_ok h
    cases h
    have hcnt : (if a = p then st.Process_strong p - 1 else st.Process_strong p) = st.Process_strong p := if_neg hne
    cases hm : st.Process_mm a with
    | none =>
      rw [hm] at h0'
      cases h0'
      have eq : { st with Process_mm := Rust.Field.set st.Process_mm a .none } = st := by
        rw [← hm, field_set_self]
      rw [eq] at h1'
      have o := hfd (st.Process_files a) st r1 h1'
      have k : UKW σ q st (freed r1.2 a) :=
        ukw_step (ukw_refl σ q st) o.asids o.pool o.asm o.stack o.bufs o.mm (fun x hx hne' => absurd (o.mem x hx) hne')
      refine ⟨ran_uk (ran_refl E) (fun σ' s' hsub E' => ?_), ?_, o.table⟩
      · exact ukw_trans (ukw_refl σ' q st) (ukw_step (ukw_refl σ' q st) o.asids o.pool o.asm o.stack o.bufs o.mm
          (fun x hx hne' => absurd (o.mem x (guarded_sub hsub hx)) hne'))
      · show (if p = a then 0 else r1.2.Process_strong p) = _
        rw [if_neg (Ne.symm hne), o.strong, hcnt]
    | some m =>
      rw [hm] at h0'
      obtain ⟨σ1, s1, hs1, E1, hsub1, hstr, hfi, htab, _⟩ := mmDrop_ran hc E hne hm h0'
      have o := kOnly_sub hsub1 (hfd (st.Process_files a)) r0.2 r1 (by rw [hfi] at h1'; exact h1')
      have k1 : UKW σ1 q r0.2 (freed r1.2 a) :=
        ukw_step (ukw_refl σ1 q r0.2) o.asids o.pool o.asm o.stack o.bufs o.mm (fun x hx hne' => absurd (o.mem x hx) hne')
      refine ⟨⟨σ1, _, Mmu.steps_trans hs1 (uk_steps E1.rel k1).1, pre_uk E1 k1, hsub1⟩, ?_, ?_⟩
      · show (if p = a then 0 else r1.2.Process_strong p) = _
        rw [if_neg (Ne.symm hne), o.strong, hstr, hcnt]
      · show r1.2.TABLE = st.TABLE
        rw [o.table, htab]
  · rw [if_neg h1] at h
    cases h
    refine ⟨ran_uk (ran_refl E) (fun σ' s' _ _ => ukw_of_eq rfl rfl rfl rfl rfl rfl rfl), ?_, rfl⟩
    show (if p = a then st.Process_strong a - 1 else st.Process_strong p) = _
    by_cases e : a = p
    · rw [if_pos e.symm, if_pos e, e]
    · rw [if_neg (Ne.symm e), if_neg e]

/-- The keys of a map (a list of pairs) are distinct. -/
def KeysNodup : List (UInt32 × UInt64) → Prop
  | [] => True
  | e :: l => Rust.mapGet e.1 l = .none ∧ KeysNodup l

/-! ## The contracts of the process table's functions -/

/-- How often `a` is in a list. -/
def occ (a : UInt64) : List UInt64 → Nat
  | [] => 0
  | b :: l => (if b = a then 1 else 0) + occ a l

/-- `process::find`: a run is `OK` but for the object it returns, if any,
whose strong count goes up by one (`TABLE.lock().get(&pid).cloned()`: a
new reference). -/
def FindOk (σ : Sys) (find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)) : Prop :=
  ∀ pid st r, find pid st = .ok r → OK σ st { r.2 with Process_strong := st.Process_strong } ∧
    ∀ a, r.2.Process_strong a = st.Process_strong a + occ a (match r.1 with | .some b => [b] | .none => [])

/-- `process::list`: a run is `OK` but for the objects it returns, whose
strong counts go up by one each (`TABLE.lock().values().cloned().collect()`). -/
def ListOk (σ : Sys) (list : Mm.St → Rust.Out (List UInt64 × Mm.St)) : Prop :=
  ∀ st r, list st = .ok r → OK σ st { r.2 with Process_strong := st.Process_strong } ∧
    ∀ a, r.2.Process_strong a = st.Process_strong a + occ a r.1

/-- `Process::status`: a run is `OK`, and a process with an exit status has
no memory map (`exit_process` takes it, `drop(p.mm.lock().take())`, before
it sets the status, and nothing gives one back). -/
def StatusOk (σ : Sys) (status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)) : Prop :=
  ∀ a st r, status a st = .ok r → OK σ st r.2 ∧ (r.1.isSome = true → st.Process_mm a = .none)

/-- `alloc_pid`: a run is `OK`, and the pid it returns is not a key of the
table it was given (its loop ends on one that `!t.contains_key(&pid)`). -/
def AllocOk (σ : Sys) (alloc_pid : List (UInt32 × UInt64) → Mm.St → Rust.Out (UInt32 × Mm.St)) : Prop :=
  ∀ t st r, alloc_pid t st = .ok r → OK σ st r.2 ∧ Rust.mapGet r.1 t = .none

/-- The process table's references are counted: an object is in the table no
more often than its strong count (each entry holds an `Arc`). -/
def TabOk (st : Mm.St) : Prop := ∀ a, occ a (Rust.mapValues st.TABLE) ≤ st.Process_strong a

end PtOs.MmRust
