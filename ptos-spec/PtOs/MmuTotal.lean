/-!
# The page-table operations are total in every reachable state

`Rel` (`MmuRefine.lean`) relates the translated code's state to the
model; it says nothing about the frame allocator's free list (its links
live in the free frames) or the ASID allocator's counters. `RelF` adds
them:

* `Frame.FreeList`: the free list is intact (`PtOs/FrameList.lean`);
* `AsidCtr`: in debug builds, the ASID allocator's `free` counter plus
  the number of bits set in its bitmap is 256, and its `next` hint is at
  most 256 (`asid_alloc`'s `next + i` and `asid_free`'s `free += 1`
  cannot overflow). Release builds wrap and need nothing.

What is proved:

* `relF_boot`: `rel_boot`'s facts with `frame::init`'s pool give `RelF`
  (connected to the boot path in `PtOs/InitTotal.lean`).
* `alloc_safe`, `free_room`: in a `RelF` state the conditions `map_ok`
  and `unmap_ok` assumed hold.
* `map_total`, `unmap_total`: **`AddressSpace::map` and
  `AddressSpace::unmap` return** (no panic, no undefined behaviour) from
  every `RelF` state with a live handle, in both build profiles, with no
  further hypothesis.
* `map_relF`, `unmap_relF`: and they keep `RelF` (with `map_refines` and
  `unmap_refines` for the model's side): the free list is kept because
  their only stores go to page-table frames the address space owns, which
  are allocated (`OwnedLive`), and to frames `alloc_frame` just returned.
* `relF_mem`: a change of memory that leaves the allocator alone and
  writes no frame the model has `free` keeps `RelF` (no use after free).

`new` and `Drop` are in `PtOs/MmuLife.lean`.
-/

import PtOs.MmuSafe
import PtOs.MmuBoot

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-! ## The relation -/

/-- The number of `n' < n` with `f n'`. -/
def cntBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntBits f n + (if f n = true then 1 else 0)

/-- The ASID allocator's counters (`mmu.rs:276-311`), in debug builds:
`free` counts the clear bits of the bitmap's 256, and `next` is at most
256. -/
def AsidCtr (c : Ctx) (a : Asids) : Prop :=
  c.ov = .wrap ∨ (a.free.toNat + cntBits (asidBit a) 256 = 256 ∧ a.next.toNat ≤ 256)

/-- `Rel`, with the frame allocator's free list intact and the ASID
allocator's counters right: the relation of every reachable state. -/
structure RelF (c : Ctx) (σ : Sys) (st : St) (s : State) : Prop where
  rel : Rel c σ st s
  flist : Frame.FreeList c.frame st.POOL st.mem
  asid : AsidCtr c st.ASIDS

theorem asidCtr_init (c : Ctx) : AsidCtr c (ASIDS.init c) := by
  refine Or.inr ⟨?_, ?_⟩
  · have e : cntBits (asidBit (ASIDS.init c)) 256 = 1 := by decide
    rw [e]
    rfl
  · show (1 : UInt64).toNat ≤ 256
    decide

/-- `RelF` at boot: `rel_boot`'s hypotheses, and a pool whose free list
is empty with its counter the pool's size, as `frame::init` leaves it
(`Frame.freeList_init`). -/
theorem relF_boot {c : Ctx} {σ : Sys} {st : St} {s : State} (hg : Good σ s) (hmem : s.mem = armMem st.mem)
    (hA : st.ASIDS = ASIDS.init c) (hused : ∀ a, 0 < a → a < 256 → σ.asidUsed a = false)
    (hp : Frame.PoolInv c.frame st.POOL) (hfl : Frame.FreeList c.frame st.POOL st.mem)
    (hpool : ∀ b, Frame.InPool st.POOL b → σ.owner (b / 4096) = .free)
    (hown : ∀ x q, (σ.owner x).belongs q = false) (hboot : c.BOOT_L1.toNat = σ.K.l1f * 4096) :
    RelF c σ st s :=
  ⟨rel_boot hg hmem hA hused hp hpool hown hboot, hfl, by rw [hA]; exact asidCtr_init c⟩

/-! ## Allocator facts in a `RelF` state -/

theorem alloc_safe {c : Ctx} {σ : Sys} {st : St} {s : State} (hr : RelF c σ st s) : AllocSafe c.frame st.POOL :=
  Frame.allocOk_of hr.rel.pool hr.flist

theorem free_room {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st : St} {s : State} (hr : RelF c σ st s) :
    c.frame.ov = .wrap ∨ st.POOL.free.toNat + 1 < UInt64.size := by
  have := Frame.free_lt hc hr.rel.pool hr.flist
  exact Or.inr (by show _ < 2 ^ 64; omega)

theorem writeUsize_al {m m' : Rust.Mem} {a v : UInt64} (h : Rust.writeUsize m a v = .ok m') : a.toNat % 8 = 0 := by
  unfold Rust.writeUsize at h
  by_cases h0 : a.toNat = 0
  · rw [if_pos h0] at h
    exact (Rust.ok_ne_ub h.symm).elim
  · rw [if_neg h0] at h
    by_cases h8 : a.toNat % 8 = 0
    · exact h8
    · rw [if_neg h8] at h
      exact (Rust.ok_ne_ub h.symm).elim

/-- A store into an allocated frame keeps the free list. -/
theorem freeList_writeLive {c : Frame.Ctx} {p : Frame.Pool} {m m' : Rust.Mem} {a v : UInt64} {t : Nat}
    (hp : Frame.PoolInv c p) (hf : Frame.FreeList c p m) (hl : Frame.Live c p (t * 4096))
    (hw : Rust.writeUsize m a v = .ok m') (ht : a.toNat / 4096 = t) : Frame.FreeList c p m' := by
  have hmem := Frame.writeUsize_frame hw
  have ha8 := writeUsize_al hw
  refine Frame.freeList_mem hp hf (fun x hx => hmem x ?_)
  by_cases hx' : x < a.toNat ∨ a.toNat + 8 ≤ x
  · exact hx'
  · have e : x / 4096 * 4096 = t * 4096 := by omega
    rw [e] at hx
    exact absurd hx (Frame.Live.not_free hl)

/-- The pool after `alloc_frame` still satisfies `PoolInv`, and every
frame allocated before still is. -/
theorem alloc_keeps {c : Frame.Ctx} (hc : Frame.CtxOk c) {st st' : Frame.St} {o : Option UInt64}
    (hp : Frame.PoolInv c st.POOL) (h : Frame.alloc_frame c st = .ok (o, st')) :
    Frame.PoolInv c st'.POOL ∧ ∀ b, Frame.Live c st.POOL b → Frame.Live c st'.POOL b := by
  cases o with
  | none =>
    obtain ⟨e, _, _⟩ := Frame.alloc_frame_none h
    rw [e]
    exact ⟨hp, fun b hb => hb⟩
  | some a =>
    obtain ⟨hf, hpost⟩ := Frame.alloc_frame_some hc hp h
    exact ⟨Frame.AllocPost.inv hp hf hpost, fun b hb => Frame.AllocPost.live_other hp hpost hb⟩

/-! ## `pte` -/

/-- `pte` keeps the free list: its one store is the new L3 table's
descriptor in the address space's L2 table, which is allocated. -/
theorem pte_flist {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st1 : St} {s : State} {self : AddressSpace}
    {va : UInt64} {alloc : Bool} {r : Rust.Result (Option UInt64) VmError} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (hf : Frame.FreeList c.frame st.POOL st.mem)
    (h : AddressSpace.pte c self va alloc st = .ok (r, st1)) :
    Frame.FreeList c.frame st1.POOL st1.mem ∧ Frame.PoolInv c.frame st1.POOL ∧ st1.ASIDS = st.ASIDS := by
  have ok := hr.good.inv.procs p P hh.live
  have hsm : SpaceMem (armMem st.mem) σ.K P.l1 P.l2 P.l3 P.pages := by
    rw [← hr.mem]
    exact hr.good.smem p P hh.live
  have hl2live : Frame.Live c.frame st.POOL (P.l2 * 4096) := hr.live P.l2 p (by rw [ok.l2_own]; exact belongs_self_l2 p)
  have same : Frame.FreeList c.frame st.POOL st.mem ∧ Frame.PoolInv c.frame st.POOL ∧ st.ASIDS = st.ASIDS :=
    ⟨hf, hr.pool, rfl⟩
  unfold AddressSpace.pte at h
  rw [win_check] at h
  by_cases hw : InWin va.toNat
  · rw [win_true hw, if_neg (fun e => by cases e)] at h
    obtain ⟨off, hoff, h⟩ := Rust.bind_eq_ok h
    have hb : (USER_BASE c).toNat ≤ va.toNat := by rw [userBase_toNat]; exact hw.1
    have hoffv : off.toNat = va.toNat - 274877906944 := by
      rw [sub_ok_eq hoff, Frame.u64_sub hb, userBase_toNat]
    have hj := l2i_val hoffv
    have hjl := vaJ_lt va.toNat
    obtain ⟨x2, hx2, h⟩ := Rust.bind_eq_ok h
    obtain ⟨l2v, st2⟩ := x2
    obtain ⟨hst2, hl2v⟩ := l2_spec hsm hh.l1 ok.l2_lt hx2
    subst hst2
    obtain ⟨l2e, hl2e, h⟩ := Rust.bind_eq_ok h
    have hl2e' := ptrAdd_ok hl2e
    rw [hl2v] at hl2e'
    rw [hj] at hl2e'
    obtain ⟨e, _, h⟩ := Rust.bind_eq_ok h
    by_cases he0 : (decide ((e &&& (1 : UInt64)) = (0 : UInt64))) = true
    · rw [if_pos he0] at h
      cases alloc with
      | false =>
        have e1 : _ = st1 := congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2) (Rust.ok_inj h)
        rw [← e1]
        exact same
      | true =>
        rw [if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
        obtain ⟨y, hy, h⟩ := Rust.bind_eq_ok h
        obtain ⟨o, fs⟩ := y
        have hfs := Frame.freeList_alloc hc hr.pool hf hy
        obtain ⟨hpfs, hlv⟩ := alloc_keeps hc hr.pool hy
        cases o with
        | none =>
          have e1 : _ = st1 := congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2) (Rust.ok_inj h)
          rw [← e1]
          exact ⟨hfs, hpfs, rfl⟩
        | some l3 =>
          obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
          obtain ⟨t5, _, h⟩ := Rust.bind_eq_ok h
          obtain ⟨t6, _, h⟩ := Rust.bind_eq_ok h
          have e1 : _ = st1 := congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2) (Rust.ok_inj h)
          rw [← e1]
          refine ⟨freeList_writeLive hpfs hfs (hlv _ hl2live) hm ?_, hpfs, rfl⟩
          rw [hl2e']
          omega
    · rw [if_neg he0] at h
      obtain ⟨t7, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t8, _, h⟩ := Rust.bind_eq_ok h
      have e1 : _ = st1 := congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2) (Rust.ok_inj h)
      rw [← e1]
      exact same
  · rw [win_false hw, if_pos rfl] at h
    have e1 : _ = st1 := congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2) (Rust.ok_inj h)
    rw [← e1]
    exact same

/-! ## `map` and `unmap` keep the free list -/

theorem fin3 {α β γ : Type} {a a' : α} {b b' : β} {x x' : γ} (h : (Rust.Out.ok (a, b, x) : Rust.Out (α × β × γ)) = .ok (a', b', x')) :
    x = x' :=
  congrArg (fun z : α × β × γ => z.2.2) (Rust.ok_inj h)

/-- `map`'s stores go to its own L2 table (through `pte`) and to its L3
table, both allocated, besides the allocator's: the free list is kept,
and the ASID allocator is not touched. -/
theorem map_keeps {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State}
    {self self' : AddressSpace} {va : UInt64} {perms : PagePerms} {r : Rust.Result UInt64 VmError} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (hf : Frame.FreeList c.frame st.POOL st.mem)
    (h : AddressSpace.map c self va perms st = .ok (r, self', st')) :
    Frame.FreeList c.frame st'.POOL st'.mem ∧ st'.ASIDS = st.ASIDS := by
  unfold AddressSpace.map at h
  by_cases hwx : (perms.write && perms.exec) = true
  · rw [if_pos hwx] at h
    rw [← fin3 h]
    exact ⟨hf, rfl⟩
  rw [if_neg hwx] at h
  by_cases hm : (!(Rust.isMultipleOf va (PAGE_SIZE c))) = true
  · rw [if_pos hm] at h
    rw [← fin3 h]
    exact ⟨hf, rfl⟩
  rw [if_neg hm] at h
  obtain ⟨x, hx, h⟩ := Rust.bind_eq_ok h
  obtain ⟨r1, st1⟩ := x
  obtain ⟨hf1, hp1, ha1⟩ := pte_flist hc hr hh hf hx
  obtain ⟨_, _, σ1, P1, _, hr1, hh1, _, _, hsome, _, _⟩ := pte_alloc_rel hc hr hh hx
  cases r1 with
  | err e =>
    rw [← fin3 h]
    exact ⟨hf1, ha1⟩
  | ok o =>
    cases o with
    | none =>
      rw [← fin3 h]
      exact ⟨hf1, ha1⟩
    | some a =>
      obtain ⟨_, t, ht, ha⟩ := hsome a rfl
      have ok1 := hr1.good.inv.procs p P1 hh1.live
      have htl : Frame.Live c.frame st1.POOL (t * 4096) :=
        hr1.live t p (by rw [ok1.l3_own _ _ ht]; exact belongs_self_l3 p _)
      have hk := vaK_lt va.toNat
      obtain ⟨v, _, h⟩ := Rust.bind_eq_ok h
      by_cases hv1 : (v &&& (1 : UInt64)) ≠ 0
      · rw [if_pos (decide_eq_true hv1)] at h
        rw [← fin3 h]
        exact ⟨hf1, ha1⟩
      rw [if_neg (fun e => hv1 (of_decide_eq_true e))] at h
      obtain ⟨y, hy, h⟩ := Rust.bind_eq_ok h
      obtain ⟨o2, fs2⟩ := y
      have hfs := Frame.freeList_alloc hc hp1 hf1 hy
      obtain ⟨hpfs, hlv⟩ := alloc_keeps hc hp1 hy
      cases o2 with
      | none =>
        rw [← fin3 h]
        exact ⟨hfs, ha1⟩
      | some pa =>
        obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
        obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
        rw [← fin3 h]
        exact ⟨freeList_writeLive hpfs hfs (hlv _ htl) hm (by rw [ha]; omega), ha1⟩

/-- `unmap`'s stores: the cleared descriptor in its L3 table (allocated),
and the allocator's free. -/
theorem unmap_keeps {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State}
    {self self' : AddressSpace} {va : UInt64} {b : Bool} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (hf : Frame.FreeList c.frame st.POOL st.mem)
    (h : AddressSpace.unmap c self va st = .ok (b, self', st')) :
    Frame.FreeList c.frame st'.POOL st'.mem ∧ st'.ASIDS = st.ASIDS := by
  have ok := hr.good.inv.procs p P hh.live
  have hsm := hr.good.smem p P hh.live
  rw [hr.mem] at hsm
  unfold AddressSpace.unmap at h
  obtain ⟨t0, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨x1, hx1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨r1, st1⟩ := x1
  obtain ⟨hst1, hcase⟩ := pte_read hsm hh.l1 ok.l2_lt ok.l3_lt hx1
  subst hst1
  rcases hcase with ⟨_, hr1⟩ | ⟨_, _, hr1⟩ | ⟨_, t, a, hl3, hr1, ha⟩
  · subst hr1
    rw [← fin3 h]
    exact ⟨hf, rfl⟩
  · subst hr1
    rw [← fin3 h]
    exact ⟨hf, rfl⟩
  · subst hr1
    have htl : Frame.Live c.frame st1.POOL (t * 4096) :=
      hr.live t p (by rw [ok.l3_own _ _ hl3]; exact belongs_self_l3 p _)
    have hk := vaK_lt (va &&& ~~~t0).toNat
    obtain ⟨v, _, h⟩ := Rust.bind_eq_ok h
    by_cases hv0 : (decide ((v &&& (1 : UInt64)) = (0 : UInt64))) = true
    · rw [if_pos hv0] at h
      rw [← fin3 h]
      exact ⟨hf, rfl⟩
    rw [if_neg hv0] at h
    obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
    have hfm := freeList_writeLive hr.pool hf htl hm (by rw [ha]; omega)
    obtain ⟨t3, ht3, h⟩ := Rust.bind_eq_ok h
    have e3 : t3.2 = { st1 with mem := m, asm := st1.asm ++ _ } := (congrArg Prod.snd (Rust.ok_inj ht3)).symm
    obtain ⟨t4, ht4, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u4, fs4⟩ := t4
    cases u4
    have hp3 : Frame.PoolInv c.frame ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL := by
      show Frame.PoolInv c.frame t3.2.POOL
      rw [e3]
      exact hr.pool
    have hf3 : Frame.FreeList c.frame ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL
        ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).mem := by
      show Frame.FreeList c.frame t3.2.POOL t3.2.mem
      rw [e3]
      exact hfm
    have hf4 := Frame.freeList_free hc hp3 hf3 ht4
    obtain ⟨t5, _, h⟩ := Rust.bind_eq_ok h
    rw [← fin3 h]
    refine ⟨hf4, ?_⟩
    show t3.2.ASIDS = st1.ASIDS
    rw [e3]

/-! ## Total -/

/-- **`AddressSpace::map` returns** from every `RelF` state with a live
handle, in both build profiles: no panic and no undefined behaviour. -/
theorem map_total {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st : St} {s : State} {self : AddressSpace}
    {va : UInt64} {perms : PagePerms} {p : Nat} {P : Proc} (hr : RelF c σ st s) (hh : Handle σ p P self) :
    ∃ x, AddressSpace.map c self va perms st = .ok x :=
  map_ok hc hr.rel hh (alloc_safe hr) (fun _ _ hfs =>
    Frame.allocOk_of (alloc_keeps hc hr.rel.pool hfs).1 (Frame.freeList_alloc hc hr.rel.pool hr.flist hfs))

/-- **`AddressSpace::unmap` returns** from every `RelF` state with a live
handle, in both build profiles. -/
theorem unmap_total {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st : St} {s : State} {self : AddressSpace}
    {va : UInt64} {p : Nat} {P : Proc} (hr : RelF c σ st s) (hh : Handle σ p P self) :
    ∃ x, AddressSpace.unmap c self va st = .ok x :=
  unmap_ok hc hr.rel hh (free_room hc hr)

/-- `RelF` carries over to any state related to the model that has the
free list and ASID counters of one reached by `map`/`unmap`. -/
theorem relF_of {c : Ctx} {σ σ' : Sys} {st st' : St} {s s' : State} (hr : RelF c σ st s) (hr' : Rel c σ' st' s')
    (hf : Frame.FreeList c.frame st'.POOL st'.mem) (ha : st'.ASIDS = st.ASIDS) : RelF c σ' st' s' :=
  ⟨hr', hf, by rw [ha]; exact hr.asid⟩

theorem map_relF {c : Ctx} (hc : Frame.CtxOk c.frame) {σ σ' : Sys} {st st' : St} {s s' : State}
    {self self' : AddressSpace} {va : UInt64} {perms : PagePerms} {r : Rust.Result UInt64 VmError} {p : Nat} {P : Proc}
    (hr : RelF c σ st s) (hh : Handle σ p P self) (h : AddressSpace.map c self va perms st = .ok (r, self', st'))
    (hr' : Rel c σ' st' s') : RelF c σ' st' s' := by
  obtain ⟨hf, ha⟩ := map_keeps hc hr.rel hh hr.flist h
  exact relF_of hr hr' hf ha

theorem unmap_relF {c : Ctx} (hc : Frame.CtxOk c.frame) {σ σ' : Sys} {st st' : St} {s s' : State}
    {self self' : AddressSpace} {va : UInt64} {b : Bool} {p : Nat} {P : Proc}
    (hr : RelF c σ st s) (hh : Handle σ p P self) (h : AddressSpace.unmap c self va st = .ok (b, self', st'))
    (hr' : Rel c σ' st' s') : RelF c σ' st' s' := by
  obtain ⟨hf, ha⟩ := unmap_keeps hc hr.rel hh hr.flist h
  exact relF_of hr hr' hf ha

/-- **No use after free keeps `RelF`.** A step that leaves both
allocators alone and changes no byte of a frame the model has `free`
keeps the free list. -/
theorem relF_mem {c : Ctx} {σ σ' : Sys} {st st' : St} {s s' : State} (hr : RelF c σ st s) (hr' : Rel c σ' st' s')
    (hp : st'.POOL = st.POOL) (ha : st'.ASIDS = st.ASIDS) (hm : ∀ x, σ.owner (x / 4096) = .free → st'.mem x = st.mem x) :
    RelF c σ' st' s' := by
  refine relF_of hr hr' ?_ ha
  rw [hp]
  exact Frame.freeList_owner hr.rel.pool hr.rel.coupled hr.flist hm

end PtOs.Mmu
