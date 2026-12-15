/-!
# `map` and `unmap` do not panic (or have undefined behaviour)

Under `Rel` and `Handle`, `AddressSpace::map` and `AddressSpace::unmap`
return (`Rust.Out.ok`) in every build profile, given conditions on the
frame allocator only:

* `map` needs `AllocSafe` for the allocator state of each `alloc_frame`
  call it makes: the free list's head, if any, is a frame handed out and
  free (otherwise `alloc_frame`'s `assert!` fires, `frame.rs:121`), and
  in debug builds the free counter is not 0 (`free -= 1`, `frame.rs:126`
  and `:134`). Whether every reachable allocator state has these
  properties is a property of the allocator's free list as a whole (the
  links live in the free frames), which `FrameAlloc.lean` does not track.
* `unmap` needs, in debug builds, that the free counter is below
  `2^64 - 1` (`free += 1`, `frame.rs:157`).

`pages += 1` and `pages -= 1` (`mmu.rs:483`, `:502`) never overflow:
`Handle.pages` ties `pages` to the number of mapped pages, at most
`512 * 512 = 2^18` (`pageCount_le`), and `unmap` decrements it only after
finding a mapped page.
-/

import PtOs.MmuDrop

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-! ## The frame allocator -/

/-- An allocator state from which `alloc_frame` returns. -/
def AllocSafe (c : Frame.Ctx) (p : Frame.Pool) : Prop :=
  (p.free_list ≠ 0 → Frame.HandedOut p p.free_list.toNat ∧ Frame.usedBit c p p.free_list.toNat = false) ∧
  (c.ov = .wrap ∨ 1 ≤ p.free.toNat)

theorem alloc_frame_ok {c : Frame.Ctx} (hc : Frame.CtxOk c) {st : Frame.St} (hp : Frame.PoolInv c st.POOL)
    (hs : AllocSafe c st.POOL) : ∃ r, Frame.alloc_frame c st = .ok r := by
  have hlt := hc.lt
  have hfr : c.ov = .wrap ∨ (1 : UInt64).toNat ≤ st.POOL.free.toNat := hs.2
  unfold Frame.alloc_frame
  by_cases h0 : st.POOL.free_list ≠ 0
  · rw [if_pos (decide_eq_true h0)]
    obtain ⟨hh, hu⟩ := hs.1 h0
    have hram := Frame.PoolInv.handed_inRam hp hh
    rw [Frame.handed_out_true hh, Rust.bind_ok, if_pos rfl, Frame.is_used_eq hc hram, Rust.bind_ok, Rust.bind_ok, hu,
      if_pos (show (!false) = true from rfl)]
    have hpa := Frame.HandedOut.addr hp hh
    obtain ⟨v, hv⟩ := Frame.readUsize_some st.mem hpa.1 hpa.2
    rw [hv, Rust.bind_ok, Frame.set_used_eq hc _ hram true, Rust.bind_ok]
    refine Frame.ok_bind (Frame.sub_some hfr) (fun fr _ => ?_)
    have hsz : st.POOL.free_list.toNat + (Frame.FRAME_SIZE c).toNat ≤ UInt64.size := by
      rw [Frame.frame_size]
      have := hram.2.2
      show _ ≤ 2 ^ 64
      omega
    exact Frame.ok_bind (Frame.writeBytes_some st.mem 0 hpa.1 hsz) (fun m _ => ⟨_, rfl⟩)
  · rw [if_neg (fun e => h0 (of_decide_eq_true e))]
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)]
      have hb' : st.POOL.bump.toNat < st.POOL.«end».toNat := hb
      have hE := hp.rest_ram hb'
      have hram : Frame.InRam c st.POOL.bump.toNat := ⟨hp.bump_al, Nat.le_trans hp.start_ram hp.start_bump, by omega⟩
      have hpos := hp.pos (by have := hp.start_bump; omega)
      have hne : st.POOL.bump.toNat ≠ 0 := by have := hp.start_bump; omega
      have hsz : st.POOL.bump.toNat + (Frame.FRAME_SIZE c).toNat ≤ UInt64.size := by
        rw [Frame.frame_size]
        show _ ≤ 2 ^ 64
        omega
      have hadd : c.ov = .wrap ∨ st.POOL.bump.toNat + (Frame.FRAME_SIZE c).toNat < UInt64.size := by
        refine Or.inr ?_
        rw [Frame.frame_size]
        show _ < 2 ^ 64
        omega
      refine Frame.ok_bind (Frame.add_some hadd) (fun nb _ => ?_)
      rw [Frame.set_used_eq hc _ hram true, Rust.bind_ok]
      refine Frame.ok_bind (Frame.sub_some hfr) (fun fr _ => ?_)
      exact Frame.ok_bind (Frame.writeBytes_some st.mem 0 hne hsz) (fun m _ => ⟨_, rfl⟩)
    · rw [if_neg (fun e => hb (of_decide_eq_true e))]
      exact ⟨_, rfl⟩

/-! ## `l2` and `pte` -/

theorem ptrAdd_some {size : Nat} {p n : UInt64} (h1 : size * n.toNat < 2 ^ 63) (h2 : p.toNat + size * n.toNat < UInt64.size) :
    Rust.ptrAdd size p n = .ok (UInt64.ofNat (p.toNat + size * n.toNat)) := by
  unfold Rust.ptrAdd
  rw [if_pos h1, if_pos h2]

theorem and_mask_lt (c : Ctx) (x : UInt64) : (x &&& ADDR_MASK c).toNat < 2 ^ 48 := by
  show x.toNat &&& (ADDR_MASK c).toNat < _
  rw [addrMask_toNat]
  have e : (281474976706560 : Nat) = 281474976706560 &&& (2 ^ 48 - 1) := (land_low_mask (by decide)).symm
  rw [e, ← Nat.land_assoc, land_mod]
  exact Nat.mod_lt _ (by decide)

theorem l2_ok {c : Ctx} {self : AddressSpace} {st : St} {l1 : Nat} (hl1 : self.l1.toNat = l1 * 4096) (hlt : l1 < 2 ^ 36) :
    ∃ x, AddressSpace.l2 c self st = .ok x := by
  unfold AddressSpace.l2
  have e256 : (USER_L1_INDEX c).toNat = 256 := by rfl
  refine Frame.ok_bind ⟨_, ptrAdd_some (by rw [e256]; omega) (by rw [hl1, e256]; show _ < 2 ^ 64; omega)⟩
    (fun a ha => ?_)
  have ha' := ptrAdd_ok ha
  rw [hl1, e256] at ha'
  refine Frame.ok_bind (Frame.readUsize_some st.mem (by omega) (by omega)) (fun v _ => ?_)
  exact Frame.ok_bind ⟨_, rfl⟩ (fun t _ => ⟨_, rfl⟩)

theorem l2_state {c : Ctx} {self : AddressSpace} {st st' : St} {r : UInt64} (h : AddressSpace.l2 c self st = .ok (r, st')) :
    st' = st := by
  unfold AddressSpace.l2 at h
  obtain ⟨a, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨v, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  exact (congrArg Prod.snd (Rust.ok_inj h)).symm

/-- `pte` returns, allocating at most once (with `alloc`). -/
theorem pte_ok {c : Ctx} {σ : Sys} {st : St} {s : State} {self : AddressSpace} {va : UInt64} {alloc : Bool}
    {p : Nat} {P : Proc} (hc : Frame.CtxOk c.frame) (hr : Rel c σ st s) (hh : Handle σ p P self)
    (hA : alloc = true → AllocSafe c.frame st.POOL) :
    ∃ x, AddressSpace.pte c self va alloc st = .ok x := by
  have ok := hr.good.inv.procs p P hh.live
  have hsm : SpaceMem (armMem st.mem) σ.K P.l1 P.l2 P.l3 P.pages := by
    rw [← hr.mem]
    exact hr.good.smem p P hh.live
  have hl2live : Frame.Live c.frame st.POOL (P.l2 * 4096) := hr.live P.l2 p (by rw [ok.l2_own]; exact belongs_self_l2 p)
  have hl2a := Frame.HandedOut.addr hr.pool hl2live.1
  have hl2lt := ok.l2_lt
  unfold AddressSpace.pte
  rw [win_check]
  by_cases hw : InWin va.toNat
  · rw [win_true hw, if_neg (fun e => by cases e)]
    have hb : (USER_BASE c).toNat ≤ va.toNat := by rw [userBase_toNat]; exact hw.1
    refine Frame.ok_bind ⟨_, Rust.sub_ok _ hb⟩ (fun off hoff => ?_)
    have hoffv : off.toNat = va.toNat - 274877906944 := by
      rw [sub_ok_eq hoff, Frame.u64_sub hb, userBase_toNat]
    have hj := l2i_val hoffv
    have hk := l3i_val hoffv
    have hjl := vaJ_lt va.toNat
    have hkl := vaK_lt va.toNat
    refine Frame.ok_bind (l2_ok hh.l1 ok.l1_lt) (fun x2 hx2 => ?_)
    obtain ⟨l2v, st2⟩ := x2
    obtain ⟨hst2, hl2v⟩ := l2_spec hsm hh.l1 ok.l2_lt hx2
    subst hst2
    refine Frame.ok_bind ⟨_, ptrAdd_some (by rw [hj]; omega) (by rw [hj, hl2v]; show _ < 2 ^ 64; omega)⟩
      (fun l2e hl2e => ?_)
    have hl2e' := ptrAdd_ok hl2e
    rw [hl2v, hj] at hl2e'
    refine Frame.ok_bind (Frame.readUsize_some st2.mem (by omega) (by omega)) (fun e he => ?_)
    by_cases he0 : (e &&& (1 : UInt64)) = 0
    · rw [if_pos (decide_eq_true he0)]
      cases alloc with
      | false => exact ⟨_, rfl⟩
      | true =>
        rw [if_neg (show ¬((!true) = true) from fun e => by cases e)]
        refine Frame.ok_bind (alloc_frame_ok hc hr.pool (hA rfl)) (fun y hy => ?_)
        obtain ⟨o, fs⟩ := y
        cases o with
        | none => exact ⟨_, rfl⟩
        | some l3 =>
          refine Frame.ok_bind (Frame.writeUsize_some _ _ (by omega) (by omega)) (fun m _ => ?_)
          refine Frame.ok_bind ⟨_, rfl⟩ (fun t5 ht5 => ?_)
          have ht5' : t5.toNat < 2 ^ 48 := by
            rw [← Rust.ok_inj ht5]
            exact and_mask_lt c _
          exact Frame.ok_bind ⟨_, ptrAdd_some (by rw [hk]; omega) (by rw [hk]; show _ < 2 ^ 64; omega)⟩
            (fun _ _ => ⟨_, rfl⟩)
    · rw [if_neg (fun e => he0 (of_decide_eq_true e))]
      refine Frame.ok_bind ⟨_, rfl⟩ (fun t7 ht7 => ?_)
      have ht7' : t7.toNat < 2 ^ 48 := by
        rw [← Rust.ok_inj ht7]
        exact and_mask_lt c _
      exact Frame.ok_bind ⟨_, ptrAdd_some (by rw [hk]; omega) (by rw [hk]; show _ < 2 ^ 64; omega)⟩
        (fun _ _ => ⟨_, rfl⟩)
  · rw [win_false hw, if_pos rfl]
    exact ⟨_, rfl⟩

/-- `pte` changes the allocator only by its one `alloc_frame`. -/
theorem pte_pool {c : Ctx} {st st1 : St} {self : AddressSpace} {va : UInt64} {alloc : Bool}
    {r : Rust.Result (Option UInt64) VmError} (h : AddressSpace.pte c self va alloc st = .ok (r, st1)) :
    st1.POOL = st.POOL ∨ ∃ o fs, Frame.alloc_frame c.frame ({ POOL := st.POOL, mem := st.mem } : Frame.St) = .ok (o, fs) ∧
      st1.POOL = fs.POOL := by
  unfold AddressSpace.pte at h
  by_cases hw : (!(decide ((USER_BASE c) ≤ va) && decide (va < (USER_END c)))) = true
  · rw [if_pos hw] at h
    exact Or.inl (congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2.POOL) (Rust.ok_inj h)).symm
  · rw [if_neg hw] at h
    obtain ⟨off, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨x2, hx2, h⟩ := Rust.bind_eq_ok h
    obtain ⟨l2v, st2⟩ := x2
    have hst2 := l2_state hx2
    subst hst2
    obtain ⟨l2e, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨e, _, h⟩ := Rust.bind_eq_ok h
    by_cases he0 : (decide ((e &&& (1 : UInt64)) = (0 : UInt64))) = true
    · rw [if_pos he0] at h
      cases alloc with
      | false => exact Or.inl (congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2.POOL) (Rust.ok_inj h)).symm
      | true =>
        rw [if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
        obtain ⟨y, hy, h⟩ := Rust.bind_eq_ok h
        obtain ⟨o, fs⟩ := y
        refine Or.inr ⟨o, fs, hy, ?_⟩
        cases o with
        | none => exact (congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2.POOL) (Rust.ok_inj h)).symm
        | some l3 =>
          obtain ⟨m, _, h⟩ := Rust.bind_eq_ok h
          obtain ⟨t5, _, h⟩ := Rust.bind_eq_ok h
          obtain ⟨t6, _, h⟩ := Rust.bind_eq_ok h
          exact (congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2.POOL) (Rust.ok_inj h)).symm
    · rw [if_neg he0] at h
      obtain ⟨t7, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t8, _, h⟩ := Rust.bind_eq_ok h
      exact Or.inl (congrArg (fun z : Rust.Result (Option UInt64) VmError × St => z.2.POOL) (Rust.ok_inj h)).symm

/-! ## `map` and `unmap` -/

/-- `AddressSpace::map` (`mmu.rs:455-485`) returns, given `AllocSafe` for
the allocator state of each `alloc_frame` call: the one `pte` may make
(on `st`) and the one for the page (on `st` or on the state that first
call left). -/
theorem map_ok {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st : St} {s : State} {self : AddressSpace}
    {va : UInt64} {perms : PagePerms} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (hA : AllocSafe c.frame st.POOL)
    (hA2 : ∀ o fs, Frame.alloc_frame c.frame ({ POOL := st.POOL, mem := st.mem } : Frame.St) = .ok (o, fs) →
      AllocSafe c.frame fs.POOL) :
    ∃ x, AddressSpace.map c self va perms st = .ok x := by
  unfold AddressSpace.map
  by_cases hwx : (perms.write && perms.exec) = true
  · rw [if_pos hwx]
    exact ⟨_, rfl⟩
  rw [if_neg hwx]
  by_cases hm : (!(Rust.isMultipleOf va (PAGE_SIZE c))) = true
  · rw [if_pos hm]
    exact ⟨_, rfl⟩
  rw [if_neg hm]
  refine Frame.ok_bind (pte_ok hc hr hh (fun _ => hA)) (fun x hx => ?_)
  obtain ⟨r1, st1⟩ := x
  have hsafe1 : AllocSafe c.frame st1.POOL := by
    rcases pte_pool hx with e | ⟨o, fs, hfs, e⟩
    · rw [e]
      exact hA
    · rw [e]
      exact hA2 o fs hfs
  obtain ⟨_, _, σ1, P1, _, hr1, hh1, _, _, hsome, _, hnone⟩ := pte_alloc_rel hc hr hh hx
  cases r1 with
  | err e => exact ⟨_, rfl⟩
  | ok o =>
    cases o with
    | none => exact (hnone rfl).elim
    | some a =>
      obtain ⟨_, t, ht, ha⟩ := hsome a rfl
      have ok1 := hr1.good.inv.procs p P1 hh1.live
      have htl : Frame.Live c.frame st1.POOL (t * 4096) :=
        hr1.live t p (by rw [ok1.l3_own _ _ ht]; exact belongs_self_l3 p _)
      have hta := Frame.HandedOut.addr hr1.pool htl.1
      refine Frame.ok_bind (Frame.readUsize_some st1.mem (by rw [ha]; omega) (by rw [ha]; omega)) (fun v _ => ?_)
      by_cases hv1 : (v &&& (1 : UInt64)) ≠ 0
      · rw [if_pos (decide_eq_true hv1)]
        exact ⟨_, rfl⟩
      rw [if_neg (fun e => hv1 (of_decide_eq_true e))]
      refine Frame.ok_bind (alloc_frame_ok hc hr1.pool hsafe1) (fun y _ => ?_)
      obtain ⟨o2, fs2⟩ := y
      cases o2 with
      | none => exact ⟨_, rfl⟩
      | some pa =>
        refine Frame.ok_bind (Frame.writeUsize_some _ _ (by rw [ha]; omega) (by rw [ha]; omega)) (fun m _ => ?_)
        have hpg := hh1.pages
        have hle := pageCount_le P1.pages
        have hadd : c.ov = .wrap ∨ self.pages.toNat + (1 : UInt64).toNat < UInt64.size := by
          refine Or.inr ?_
          rw [hpg]
          have e1 : (1 : UInt64).toNat = 1 := by rfl
          rw [e1]
          show _ < 2 ^ 64
          omega
        exact Frame.ok_bind (Frame.add_some hadd) (fun _ _ => ⟨_, rfl⟩)

/-- `AddressSpace::unmap` (`mmu.rs:489-504`) returns, given (in debug
builds) room in the allocator's free counter. -/
theorem unmap_ok {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st : St} {s : State} {self : AddressSpace}
    {va : UInt64} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self)
    (hfree : c.frame.ov = .wrap ∨ st.POOL.free.toNat + 1 < UInt64.size) :
    ∃ x, AddressSpace.unmap c self va st = .ok x := by
  have ok := hr.good.inv.procs p P hh.live
  have hsm := hr.good.smem p P hh.live
  rw [hr.mem] at hsm
  unfold AddressSpace.unmap
  have hps : (PAGE_SIZE c).toNat = 4096 := by rfl
  have h1p : (1 : UInt64).toNat ≤ (PAGE_SIZE c).toNat := by rw [hps]; decide
  refine Frame.ok_bind ⟨_, Rust.sub_ok _ h1p⟩ (fun t0 ht0 => ?_)
  have hva1 := pageAlign_val (va := va) ht0
  have hj : vaJ (va &&& ~~~t0).toNat = vaJ va.toNat := by rw [hva1, vaJ_align]
  have hk : vaK (va &&& ~~~t0).toNat = vaK va.toNat := by rw [hva1, vaK_align]
  refine Frame.ok_bind (pte_ok hc hr hh (fun e => by cases e)) (fun x hx => ?_)
  obtain ⟨r1, st1⟩ := x
  obtain ⟨hst1, hcase⟩ := pte_read hsm hh.l1 ok.l2_lt ok.l3_lt hx
  rw [hj, hk] at hcase
  subst hst1
  rcases hcase with ⟨_, hr1⟩ | ⟨_, _, hr1⟩ | ⟨_, t, a, hl3, hr1, ha⟩
  · subst hr1
    exact ⟨_, rfl⟩
  · subst hr1
    exact ⟨_, rfl⟩
  · subst hr1
    have htl : Frame.Live c.frame st1.POOL (t * 4096) :=
      hr.live t p (by rw [ok.l3_own _ _ hl3]; exact belongs_self_l3 p _)
    have hta := Frame.HandedOut.addr hr.pool htl.1
    refine Frame.ok_bind (Frame.readUsize_some st1.mem (by rw [ha]; omega) (by rw [ha]; omega)) (fun v hv => ?_)
    have hd := (readUsize_desc hv).1
    rw [ha, hsm.l3 _ t hl3 _ (vaK_lt _)] at hd
    have hvn := toNat_of_bv hd
    cases hpg : P.pages (vaJ va.toNat) (vaK va.toNat) with
    | none =>
      rw [hpg] at hvn
      have hv0 : v = 0 := u64_eq hvn
      subst hv0
      rw [if_pos (decide_eq_true zero_and_one)]
      exact ⟨_, rfl⟩
    | some fr =>
      obtain ⟨f, r⟩ := fr
      have hf36 := ok.page_lt _ _ f r hpg
      rw [hpg, pteOf_some, pageDesc_toNat r hf36] at hvn
      have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
        have e2 := congrArg UInt64.toNat e
        rw [valid_val hvn (pageLo_lt r), pageLo_valid] at e2
        cases e2
      rw [decide_eq_false hne, if_neg (fun e => by cases e)]
      refine Frame.ok_bind (Frame.writeUsize_some _ _ (by rw [ha]; omega) (by rw [ha]; omega)) (fun m _ => ?_)
      refine Frame.ok_bind ⟨_, rfl⟩ (fun t3 ht3 => ?_)
      have epool : t3.2.POOL = st1.POOL := (congrArg (fun x : Unit × St => x.2.POOL) (Rust.ok_inj ht3)).symm
      have hpa : (v &&& ADDR_MASK c).toNat = f * 4096 := table_val hvn (pageLo_lt r) hf36
      have hfl : Frame.Live c.frame st1.POOL (f * 4096) :=
        hr.live f p (by rw [ok.page_own _ _ _ _ hpg]; exact decide_eq_true rfl)
      have hp3 : Frame.PoolInv c.frame ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL := by
        show Frame.PoolInv c.frame t3.2.POOL
        rw [epool]
        exact hr.pool
      have hl3' : Frame.Live c.frame ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL (v &&& ADDR_MASK c).toNat := by
        show Frame.Live c.frame t3.2.POOL _
        rw [epool, hpa]
        exact hfl
      have hfree3 : c.frame.ov = .wrap ∨
          ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL.free.toNat + 1 < UInt64.size := by
        show _ ∨ t3.2.POOL.free.toNat + 1 < _
        rw [epool]
        exact hfree
      obtain ⟨st4, htry, _, _⟩ := Frame.try_free_frame_live hc hp3 hl3' hfree3
      have hff : Frame.free_frame c.frame (v &&& ADDR_MASK c) ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St) =
          .ok ((), st4) := by
        unfold Frame.free_frame
        rw [htry, Rust.bind_ok]
      refine Frame.ok_bind ⟨_, hff⟩ (fun _ _ => ?_)
      have hcnt := pageCount_upd2 P.pages (vaJ_lt va.toNat) (vaK_lt va.toNat) Option.none
      rw [hpg] at hcnt
      have e1 : present (Option.some (f, r)) = 1 := rfl
      have e0 : present (Option.none : Option (Nat × Perms)) = 0 := rfl
      have hp1 : c.ov = .wrap ∨ (1 : UInt64).toNat ≤ self.pages.toNat := by
        refine Or.inr ?_
        rw [hh.pages]
        show 1 ≤ _
        omega
      exact Frame.ok_bind (Frame.sub_some hp1) (fun _ _ => ⟨_, rfl⟩)

end PtOs.Mmu
