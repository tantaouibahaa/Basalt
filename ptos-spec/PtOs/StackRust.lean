/-!
# `Mm::setup_stack`, translated from Rust

`PtOs.Mm.Mm.setup_stack` is `os/src/mm.rs:299-324` as `basalt-rust`
translates it: it maps the stack (`map_region`), copies each argument
string and its terminating zero (`write_unchecked`, the zero from a
one-byte list placed in a kernel buffer, `Rust.placeBytes`), and the
argument vector, built on the heap and placed in a kernel buffer.

* `KOnlyR`: an opaque function's run is `OK` in whatever system its state
  is related to (`KOnly σ` for a fixed σ says nothing of address spaces
  made later, as `spawn`'s is).
* `PureB`: a read of the image (`u16_at`, ...) that changes neither the
  page-table state nor the buffers' input (`ElfRust.Pure` and the buffers).
* `reach_placeBytes`: a byte list placed in a buffer in frames the kernel
  owned at the start (`BufsK`) extends a `Reach` run: those frames stay the
  kernel's (`Others` takes only free frames and `p`'s), none is a table.
* `reach_ok`: a run `OK` in the related system extends a `Reach` run.
* **`setup_stack_reach`**: every run of `setup_stack` that returns, from a
  `Reach` run on `p`'s address space whose buffers are kernel-owned, is a
  `Reach` run: page tables change only through `map_region`'s steps of `p`,
  the copies write only `p`'s frames and kernel buffers, and the buffers'
  addresses are kept.
* `load_reachB`: `elf::load`'s `Reach` run (`ElfRust.load_reach`) keeps the
  buffers, given `PureB` reads.
-/

import PtOs.ProcDrop

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## Contracts relative to the related system -/

/-- An opaque function whose every run is `OK` in the system its state is
related to. -/
def KOnlyR {α : Type} (c : Mm.Ctx) (f : Mm.St → Rust.Out (α × Mm.St)) : Prop :=
  ∀ σ s st r, Mmu.Rel c.mmu σ (mmuSt st) s → f st = .ok r → OK σ st r.2

/-- `KOnlyR` of an opaque `&mut self` method (the receiver's new value
second). -/
def KOnlyRM {α β : Type} (c : Mm.Ctx) (f : Mm.St → Rust.Out (α × β × Mm.St)) : Prop :=
  ∀ σ s st r, Mmu.Rel c.mmu σ (mmuSt st) s → f st = .ok r → OK σ st r.2.2

/-- A read of the image that changes neither the page-table state nor the
buffers. -/
def PureB {α : Type} (f : Rust.Slice → UInt64 → Mm.St → Rust.Out (α × Mm.St)) : Prop :=
  ∀ s o x q, f s o x = .ok q → mmuSt q.2 = mmuSt x ∧ q.2.bufs = x.bufs

theorem pure_of_pureB {α : Type} {f : Rust.Slice → UInt64 → Mm.St → Rust.Out (α × Mm.St)} (h : PureB f) : Pure f :=
  fun s o x q e => (h s o x q e).1

/-! ## Kernel-owned buffers along a run -/

/-- Kernel frames stay the kernel's along a run on `p`'s address space. -/
theorem bufsK_others {σ0 σ : Sys} {p : Nat} {b : Rust.Bufs} (ho : Others σ0 σ p) (hb : BufsK σ0 b) : BufsK σ b := by
  intro i n h0 hw x h1 h2
  obtain ⟨hk, n1, n2, n3⟩ := hb i n h0 hw x h1 h2
  have ek : σ.owner (x / 4096) = .kernel := by
    rcases ho.chg (x / 4096) with e | e | e
    · rw [← e]
      exact hk
    · rw [hk] at e
      cases e
    · rw [hk] at e
      cases e
  rw [ho.K]
  exact ⟨ek, n1, n2, n3⟩

/-- Kernel frames stay the kernel's when an address space is made. -/
theorem bufsK_create {σ : Sys} {p a l1 l2 : Nat} {b : Rust.Bufs} (pre : CreatePre σ p a l1 l2) (hb : BufsK σ b) :
    BufsK (σ.create p a l1 l2) b := by
  intro i n h0 hw x h1 h2
  obtain ⟨hk, n1, n2, n3⟩ := hb i n h0 hw x h1 h2
  have e2 : x / 4096 ≠ l2 := fun e => by
    rw [e, pre.l2_free] at hk
    cases hk
  have e1 : x / 4096 ≠ l1 := fun e => by
    rw [e, pre.l1_free] at hk
    cases hk
  refine ⟨?_, n1, n2, n3⟩
  show upd (upd σ.owner l1 (.l1 p)) l2 (.l2 p) (x / 4096) = .kernel
  rw [upd_ne _ _ e2, upd_ne _ _ e1]
  exact hk

/-! ## Steps that extend a `Reach` run -/

/-- A run `OK` in the related system extends a `Reach` run. -/
theorem reach_ok {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : Reach c σ0 s0 st0 p a st) (ho : ∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OK σ st st') :
    Reach c σ0 s0 st0 p a st' := by
  obtain ⟨σ, P, l, hasm, hn, hs, hr, hh, hot⟩ := h
  have o := ho σ _ hr
  obtain ⟨hs', hr'⟩ := rel_mem (m' := mmuSt st') hr o.pool o.asids (fun x hx => o.mem x (Or.inl hx))
  have e : Mmu.after l s0 (mmuSt st') = { Mmu.after l s0 (mmuSt st) with mem := armMem st'.mem } := rfl
  refine ⟨σ, P, l, by rw [o.asm]; exact hasm, hn, ?_, ?_, hh, hot⟩
  · rw [e]
    exact Mmu.steps_trans hs hs'
  · rw [e]
    exact hr'

/-- A byte list placed in a kernel-owned buffer extends a `Reach` run. -/
theorem reach_placeBytes {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    {l : List UInt8} {t : Rust.Slice × Rust.Mem × Rust.Bufs} (h : Reach c σ0 s0 st0 p a st) (hb : BufsK σ0 st.bufs)
    (hp : Rust.placeBytes st.mem st.bufs l = .ok t) :
    Reach c σ0 s0 st0 p a { st with mem := t.2.1, bufs := t.2.2 } ∧ t.2.2.addr = st.bufs.addr := by
  obtain ⟨b, m', k'⟩ := t
  unfold Rust.placeBytes at hp
  by_cases hc : (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat = 0 ∨ UInt64.size ≤ l.length ∨
      UInt64.size < (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat + l.length
  · rw [if_pos hc] at hp
    cases hp
  rw [if_neg hc] at hp
  cases hp
  refine ⟨?_, rfl⟩
  have hlen : (UInt64.ofNat l.length).toNat = l.length := by
    have : l.length < UInt64.size := by
      have : ¬UInt64.size ≤ l.length := fun e => hc (Or.inr (Or.inl e))
      omega
    show l.length % UInt64.size = l.length
    exact Nat.mod_eq_of_lt this
  have h0 : (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat ≠ 0 := fun e => hc (Or.inl e)
  have hw : (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat + (UInt64.ofNat l.length).toNat ≤ UInt64.size := by
    have : ¬UInt64.size < (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat + l.length := fun e => hc (Or.inr (Or.inr e))
    rw [hlen]
    omega
  obtain ⟨σ, P, l', hasm, hn, hs, hr, hh, hot⟩ := h
  have hK := bufsK_others hot hb _ _ h0 hw
  let st' : Mm.St := { st with mem := fun x => if (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat ≤ x ∧
      x < (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat + l.length then
      Rust.byteAt l (x - (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat) else st.mem x,
    bufs := { st.bufs with n := st.bufs.n + 1 } }
  obtain ⟨hs', hr'⟩ := rel_mem (m' := mmuSt st') hr rfl rfl (fun x hx => by
    show (if _ then _ else st.mem x) = st.mem x
    by_cases e : (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat ≤ x ∧
        x < (st.bufs.addr st.bufs.n (UInt64.ofNat l.length)).toNat + l.length
    · obtain ⟨hk, n1, n2, n3⟩ := hK x e.1 (by rw [hlen]; exact e.2)
      exact absurd hx (fun hp => by
        rcases hp with e1 | e1 | e1 | e1
        · exact n1 e1
        · exact n2 e1
        · exact n3 e1
        · rw [hk] at e1
          cases e1)
    · exact if_neg e)
  have e : Mmu.after l' s0 (mmuSt st') = { Mmu.after l' s0 (mmuSt st) with mem := armMem st'.mem } := rfl
  refine ⟨σ, P, l', hasm, hn, ?_, ?_, hh, hot⟩
  · show Steps σ0 s0 σ (Mmu.after l' s0 (mmuSt st'))
    rw [e]
    exact Mmu.steps_trans hs hs'
  · show Mmu.Rel c.mmu σ (mmuSt st') (Mmu.after l' s0 (mmuSt st'))
    rw [e]
    exact hr'

/-- `BufsK` is about the buffers' addresses only. -/
theorem bufsK_addr {σ : Sys} {b b' : Rust.Bufs} (e : b'.addr = b.addr) (h : BufsK σ b) : BufsK σ b' := by
  intro i n
  rw [e]
  exact h i n

/-- `map_region` keeps the buffers. -/
theorem map_region_bufs {c : Mm.Ctx} {st st' : Mm.St} {m m' : Mm.Mm} {start end_ : UInt64} {perms : Mmu.PagePerms}
    {kind : Mm.VmaKind} {r : Rust.Result Unit Mm.Errno} (h : Mm.Mm.map_region c m start end_ perms kind st = .ok (r, m', st')) :
    st'.bufs = st.bufs := by
  unfold Mm.Mm.map_region at h
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    rfl
  obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
  have c10 : CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => x.2.2.bufs = st.bufs)
      (fun x : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => x.2.2.bufs = st.bufs) t10 := by
    refine loopDec_ok h10 rfl ?_
    intro x r hx hb
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · obtain ⟨t4, _, hb⟩ := Rust.bind_eq_ok hb
      rcases res_ok hb with ⟨y, _, hb⟩ | ⟨e, _, hb⟩
      · obtain ⟨t9, _, hb⟩ := Rust.bind_eq_ok hb
        cases hb
        exact hx
      · obtain ⟨t8, h8, hb⟩ := Rust.bind_eq_ok hb
        have c8 : CtlOk (fun z : Mm.Mm × UInt64 × Mm.St => z.2.2.bufs = st.bufs)
            (fun z : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => z.2.2.bufs = st.bufs) t8 := by
          refine loopDec_ok h8 hx ?_
          intro z q hz hq
          rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
          · obtain ⟨t5, _, hq⟩ := Rust.bind_eq_ok hq
            obtain ⟨t6, _, hq⟩ := Rust.bind_eq_ok hq
            cases hq
            exact hz
          · cases hq
            exact hz
        refine loopThen_ok (P := fun w : Rust.Ctl (Mm.Mm × UInt64 × Mm.St) (Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St) =>
          CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => x.2.2.bufs = st.bufs)
            (fun x : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => x.2.2.bufs = st.bufs) w) hb c8 ?_ ?_
        · intro z w hz hw
          obtain ⟨t7, _, hw⟩ := Rust.bind_eq_ok hw
          cases hw
          exact hz
        · intro z w hz hw
          cases hw
          exact hz
    · cases hb
      exact hx
  refine loopThen_ok (P := fun x : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St => x.2.2.bufs = st.bufs) h c10 ?_ ?_
  · intro z w hz hw
    obtain ⟨hp, _, hw⟩ := Rust.bind_eq_ok hw
    cases hw
    exact hz
  · intro z w hz hw
    cases hw
    exact hz

/-- `l.iter().map(f).sum()` with an `f` that keeps the state keeps it. -/
theorem sumMapM_state {α : Type} {ov : Rust.Overflow} {f : α → Mm.St → Rust.Out (UInt64 × Mm.St)}
    (hf : ∀ x s r, f x s = .ok r → r.2 = s) : ∀ (l : List α) (acc : UInt64) (s : Mm.St) (r : UInt64 × Mm.St),
    Rust.sumMapM ov f l acc s = .ok r → r.2 = s
  | [], _, _, r, h => by
    cases h
    rfl
  | x :: l, acc, s, r, h => by
    obtain ⟨q, hq, h⟩ := Rust.bind_eq_ok h
    obtain ⟨a, _, h⟩ := Rust.bind_eq_ok h
    rw [sumMapM_state hf l a q.2 r h]
    exact hf x s q hq

/-- **`setup_stack` is a run on the memory map's own address space**: from
a `Reach` run on `p`'s address space whose buffers are kernel-owned at the
start, every run that returns is a `Reach` run, the buffers' addresses
kept. -/
theorem setup_stack_reach {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St}
    {p : Nat} {m m' : Mm.Mm} {argv : List Rust.Slice} {r : Rust.Result (UInt64 × UInt64) Mm.Errno}
    (h0 : Reach c σ0 s0 st0 p m.space st) (hB : BufsK σ0 st.bufs)
    (h : Mm.Mm.setup_stack c m argv st = .ok (r, m', st')) :
    Reach c σ0 s0 st0 p m'.space st' ∧ st'.bufs.addr = st.bufs.addr := by
  unfold Mm.Mm.setup_stack at h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have e2 : t2.2 = st := sumMapM_state (fun x s r hx => by
    obtain ⟨_, _, hx⟩ := Rust.bind_eq_ok hx
    obtain ⟨_, _, hx⟩ := Rust.bind_eq_ok hx
    cases hx
    rfl) _ _ _ _ h2
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    rw [e2]
    exact ⟨h0, rfl⟩
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  rw [e2] at h4
  have k4 := map_region_reach' hc h0 h4
  have b4 : t4.2.2.bufs = st.bufs := map_region_bufs h4
  -- What every later state keeps: a `Reach` run on the mapped address space,
  -- the buffers' addresses.
  let R : Mm.St → Prop := fun x => Reach c σ0 s0 st0 p t4.2.1.space x ∧ x.bufs.addr = st.bufs.addr
  have r4 : R t4.2.2 := ⟨k4, by rw [b4]⟩
  have hw : ∀ (x y : Mm.St) (va : UInt64) (d : Rust.Slice) (rr : Rust.Result Unit Mm.Errno),
      R x → Mm.Mm.write_unchecked c t4.2.1 va d x = .ok (rr, y) → R y := by
    intro x y va d rr hx hy
    obtain ⟨σ, P, l, _, _, _, hr, hh, _⟩ := hx.1
    obtain ⟨est, _, _, _, _⟩ := write_unchecked_spec hr hh hy
    refine ⟨reach_write hx.1 hy, ?_⟩
    rw [est]
    exact hx.2
  have hpl : ∀ (x : Mm.St) (l : List UInt8) (t : Rust.Slice × Rust.Mem × Rust.Bufs),
      R x → Rust.placeBytes x.mem x.bufs l = .ok t → R { x with mem := t.2.1, bufs := t.2.2 } := by
    intro x l t hx ht
    obtain ⟨k, e⟩ := reach_placeBytes hx.1 (bufsK_addr hx.2 hB) ht
    exact ⟨k, e.trans hx.2⟩
  have hheap : ∀ (x : Mm.St) (g : Rust.Heap), R x → R { x with heap := g } := fun x g hx => ⟨reach_heap hx.1 g, hx.2⟩
  rcases res_ok h with ⟨x1, _, h⟩ | ⟨e3, _, h⟩
  · obtain ⟨t23, h23, h⟩ := Rust.bind_eq_ok h
    have c23 : CtlOk (fun s : UInt64 × List UInt64 × Mm.St => R s.2.2)
        (fun q : Rust.Result (UInt64 × UInt64) Mm.Errno × Mm.Mm × Mm.St => R q.2.2 ∧ q.2.1 = t4.2.1) t23 := by
      refine forList_inv (fun a s q hs hb => ?_) argv _ t23 r4 h23
      obtain ⟨t5, _, hb⟩ := Rust.bind_eq_ok hb
      obtain ⟨t6, _, hb⟩ := Rust.bind_eq_ok hb
      obtain ⟨t7, h7, hb⟩ := Rust.bind_eq_ok hb
      have r7 := hw _ _ _ _ _ hs h7
      rcases res_ok hb with ⟨x3, _, hb⟩ | ⟨e1, _, hb⟩
      · obtain ⟨t8, _, hb⟩ := Rust.bind_eq_ok hb
        obtain ⟨t9, h9, hb⟩ := Rust.bind_eq_ok hb
        have r9 := hpl _ _ _ r7 h9
        obtain ⟨t10, h10, hb⟩ := Rust.bind_eq_ok hb
        have r10 := hw _ _ _ _ _ r9 h10
        rcases res_ok hb with ⟨x4, _, hb⟩ | ⟨e, _, hb⟩
        · obtain ⟨g, _, hb⟩ := Rust.bind_eq_ok hb
          cases hb
          exact hheap _ g r10
        · cases hb
          exact ⟨r10, rfl⟩
      · cases hb
        exact ⟨r7, rfl⟩
    have hq : R st' ∧ m' = t4.2.1 := by
      refine loopThen_ok (P := fun q : Rust.Result (UInt64 × UInt64) Mm.Errno × Mm.Mm × Mm.St => R q.2.2 ∧ q.2.1 = t4.2.1)
        h c23 ?_ (fun z w hz hw3 => by cases hw3; exact hz)
      intro s3 w hw3' hw3
      have hs3 := hw3'
      obtain ⟨_, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨_, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨_, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨_, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨_, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨_, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨_, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨g1, _, hw3⟩ := Rust.bind_eq_ok hw3
      obtain ⟨t22, h22, hw3⟩ := Rust.bind_eq_ok hw3
      have c22 : CtlOk (fun s : List UInt8 × Mm.St => R s.2)
          (fun q : Rust.Result (UInt64 × UInt64) Mm.Errno × Mm.Mm × Mm.St => R q.2.2 ∧ q.2.1 = t4.2.1) t22 := by
        refine forList_inv (fun a s q hs hb => ?_) _ _ t22 (hheap _ g1 hs3) h22
        obtain ⟨g, _, hb⟩ := Rust.bind_eq_ok hb
        cases hb
        exact hheap _ g hs
      refine loopThen_ok (P := fun q : Rust.Result (UInt64 × UInt64) Mm.Errno × Mm.Mm × Mm.St => R q.2.2 ∧ q.2.1 = t4.2.1)
        hw3 c22 (fun s4 w4 hs4 hw4 => ?_) (fun z w hz hw4 => by cases hw4; exact hz)
      obtain ⟨_, _, hw4⟩ := Rust.bind_eq_ok hw4
      obtain ⟨g2, _, hw4⟩ := Rust.bind_eq_ok hw4
      obtain ⟨t19, h19, hw4⟩ := Rust.bind_eq_ok hw4
      have r19 := hpl _ _ _ (hheap _ g2 hs4) h19
      obtain ⟨t20, h20, hw4⟩ := Rust.bind_eq_ok hw4
      have r20 := hw _ _ _ _ _ r19 h20
      rcases res_ok hw4 with ⟨x6, _, hw4⟩ | ⟨e, _, hw4⟩
      · obtain ⟨_, _, hw4⟩ := Rust.bind_eq_ok hw4
        cases hw4
        exact ⟨r20, rfl⟩
      · cases hw4
        exact ⟨r20, rfl⟩
    obtain ⟨hq1, hq2⟩ := hq
    rw [hq2]
    exact hq1
  · cases h
    exact r4

end PtOs.MmRust
