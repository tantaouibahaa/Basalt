/-!
# `Drop for AddressSpace` refines `Sys.destroy` and `Sys.freeAsid`

`drop` (`src/arch/mmu.rs:530-554`) flushes the ASID (`tlb_flush_asid`),
walks the L2 table and, for each L3 table, frees every mapped page and
then the table, frees the L2 and L1 tables, and gives the ASID back
(`asid_free`, which flushes it again). `drop_refines` proves that a call
that returns is the model's `KStep.destroy` followed by
`KStep.freeAsid` (with a `TLBI` and the allocator's own writes, which go
only to frames the address space owned, in between), keeps `Rel`, and
leaves every frame the address space used `Free` in the allocator.
-/

import PtOs.MmuNew

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-! ## The allocator after a free -/

theorem freePost_self {c : Frame.Ctx} {p p' : Frame.Pool} {a : Nat} (hp : Frame.PoolInv c p) (hl : Frame.Live c p a)
    (h : Frame.FreePost c p p' a) : Frame.Free c p' a := by
  have e1 : p'.start.toNat = p.start.toNat := by rw [h.start_eq]
  have e2 : p'.«end».toNat = p.«end».toNat := by rw [h.end_eq]
  have hin := Frame.HandedOut.inPool hp hl.1
  refine ⟨⟨hin.1, by rw [e1]; exact hin.2.1, by rw [e2]; exact hin.2.2⟩, ?_⟩
  rw [h.bits a (Frame.PoolInv.inPool_inRam hp hin), if_pos rfl]

theorem freePost_other {c : Frame.Ctx} {p p' : Frame.Pool} {a b : Nat} (hp : Frame.PoolInv c p) (hf : Frame.Free c p b)
    (h : Frame.FreePost c p p' a) : Frame.Free c p' b := by
  have e1 : p'.start.toNat = p.start.toNat := by rw [h.start_eq]
  have e2 : p'.«end».toNat = p.«end».toNat := by rw [h.end_eq]
  refine ⟨⟨hf.1.1, by rw [e1]; exact hf.1.2.1, by rw [e2]; exact hf.1.2.2⟩, ?_⟩
  rw [h.bits b (Frame.PoolInv.inPool_inRam hp hf.1)]
  by_cases e : b = a
  · rw [if_pos e]
  · rw [if_neg e]
    exact hf.2

/-! ## The model after `destroy` -/

theorem destroy_owner_free {σ : Sys} {p x : Nat} (h : (σ.owner x).belongs p = true) : (σ.destroy p).owner x = .free :=
  if_pos h

theorem destroy_coupled {c : Frame.Ctx} {pool : Frame.Pool} {σ : Sys} {p : Nat} (hcp : Frame.Coupled c pool σ) :
    Frame.Coupled c pool (σ.destroy p) := by
  intro b hb
  show (if (σ.owner (b / 4096)).belongs p = true then Owner.free else σ.owner (b / 4096)) = .free
  by_cases e : (σ.owner (b / 4096)).belongs p = true
  · rw [if_pos e]
  · rw [if_neg e]
    exact hcp b hb

theorem destroy_ownedLive {c : Frame.Ctx} {pool : Frame.Pool} {σ : Sys} {p : Nat} (hl : OwnedLive c pool σ) :
    OwnedLive c pool (σ.destroy p) := by
  intro x q hx
  by_cases e : (σ.owner x).belongs p = true
  · rw [destroy_owner_free e] at hx
    cases hx
  · have e2 : (σ.destroy p).owner x = σ.owner x := if_neg e
    rw [e2] at hx
    exact hl x q hx

/-! ## The loop invariant -/

/-- What holds while `drop` frees frames: the ASIDs and the instruction
log are those after the first flush, the allocator is coupled to the
model after `destroy`, memory differs from `s.mem` only in frames
`Chg`, and the frames `Done` are `Free`. -/
def DropInv (c : Ctx) (σ : Sys) (p : Nat) (s : State) (st1 : St) (Chg Done : Nat → Prop) (cur : St) : Prop :=
  cur.ASIDS = st1.ASIDS ∧ cur.asm = st1.asm ∧ Frame.PoolInv c.frame cur.POOL ∧
  Frame.Coupled c.frame cur.POOL (σ.destroy p) ∧ OwnedLive c.frame cur.POOL (σ.destroy p) ∧
  (∀ y : BitVec 64, ¬Chg (y.toNat / 4096) → armMem cur.mem y = s.mem y) ∧
  (∀ x, Done x → Frame.Free c.frame cur.POOL (x * 4096))

theorem dropInv_mono {c : Ctx} {σ : Sys} {p : Nat} {s : State} {st1 cur : St} {Chg Chg' Done Done' : Nat → Prop}
    (h : DropInv c σ p s st1 Chg Done cur) (hc : ∀ x, Chg x → Chg' x) (hd : ∀ x, Done' x → Done x) :
    DropInv c σ p s st1 Chg' Done' cur := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun y hy => h6 y (fun e => hy (hc _ e)), fun x hx => h7 x (hd x hx)⟩

/-- One `free_frame` of a frame the address space owned. -/
theorem drop_free {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {p : Nat} {s : State} {st1 cur : St}
    {Chg Done : Nat → Prop} {pa : UInt64} {x : Nat} {fs : Frame.St}
    (hI : DropInv c σ p s st1 Chg Done cur) (hpa : pa.toNat = x * 4096) (hx : (σ.owner x).belongs p = true)
    (hchg : Chg x) (h : Frame.free_frame c.frame pa ({ POOL := cur.POOL, mem := cur.mem } : Frame.St) = .ok ((), fs)) :
    DropInv c σ p s st1 Chg (fun y => Done y ∨ y = x) { cur with POOL := fs.POOL, mem := fs.mem } := by
  obtain ⟨ha, hasm, hp, hcp, hl, hm, hd⟩ := hI
  have hp' : Frame.PoolInv c.frame ({ POOL := cur.POOL, mem := cur.mem } : Frame.St).POOL := hp
  obtain ⟨fpost, fmem, r, htry⟩ := free_frame_spec hc hp' h
  have hlive := (Frame.free_frame_ok hc hp' h).1
  have hfree : (σ.destroy p).owner x = .free := destroy_owner_free hx
  have hx' : pa.toNat / 4096 = x := by
    rw [hpa]
    omega
  have hfree' : (σ.destroy p).owner (pa.toNat / 4096) = .free := by
    rw [hx']
    exact hfree
  refine ⟨ha, hasm, Frame.FreePost.inv hp' fpost, Frame.free_coupled hc hp' hcp htry hfree',
    ownedLive_free hl hp' fpost hpa (fun y q hy => ⟨ne_of_belongs_free hy hfree, hy⟩), fun y hy => ?_, fun y hy => ?_⟩
  · have hne : y.toNat / 4096 ≠ x := fun e => hy (by rw [e]; exact hchg)
    show armMem fs.mem y = s.mem y
    rw [← hm y hy]
    unfold armMem
    rw [fmem y.toNat (by rw [hpa]; exact outside_frame hne)]
  · rcases hy with hy | hy
    · exact freePost_other hp' (hd y hy) fpost
    · rw [hy, ← hpa]
      exact freePost_self hp' hlive fpost

/-- Frames written by the time the outer loop reaches index `i`: user
pages, and the L3 tables of indices below `i`. -/
def ChgAt (σ : Sys) (p i x : Nat) : Prop := σ.owner x = .user p ∨ ∃ j, j < i ∧ σ.owner x = .l3 p j

/-- Frames freed by the time the outer loop reaches index `i`. -/
def DoneAt (P : Proc) (i x : Nat) : Prop := ∃ j, j < i ∧ (P.l3 j = .some x ∨ ∃ (k : Nat) (r : Perms), P.pages j k = .some (x, r))

/-- … and by the time the inner loop of index `i` reaches `k0`. -/
def DoneIn (P : Proc) (i k0 x : Nat) : Prop := DoneAt P i x ∨ ∃ (k : Nat) (r : Perms), k < k0 ∧ P.pages i k = .some (x, r)

theorem zero_and_one : ((0 : UInt64) &&& (1 : UInt64)) = 0 :=
  u64_eq (show (0 : UInt64).toNat &&& (1 : UInt64).toNat = (0 : UInt64).toNat from Nat.zero_land _)

theorem flush_twice (a : UInt8) (s : State) :
    Rust.Arm.run (flushAsidIns a ++ flushAsidIns a) s =
      tlbi .ASIDE1 (Rust.Arm.bv ((Rust.u8ToU64 a) <<< (48 : UInt64)))
        (tlbi .ASIDE1 (Rust.Arm.bv ((Rust.u8ToU64 a) <<< (48 : UInt64))) s) := rfl

theorem tlbi_with_mem (op : TlbiOp) (v : BitVec 64) (s : State) (m : BitVec 64 → BitVec 8) :
    { tlbi op v s with mem := m } = tlbi op v { s with mem := m } := rfl

/-- `Drop for AddressSpace` (`mmu.rs:530-554`) refines the model, for an
address space that is not loaded (`TTBR0_EL1` holds the kernel's tables
or another address space's, as `KStep.destroy` requires): the run is `TLBI ASIDE1IS`,
`Sys.destroy`, the allocator's writes (to frames the address space owned
only), and `Sys.freeAsid` with its `TLBI ASIDE1IS`. Afterwards `Rel`
holds and the L1 and L2 tables, every L3 table and every mapped page
are `Free` in the allocator. -/
theorem drop_refines {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State}
    {self self' : AddressSpace} {u : Unit} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (httbr : s.sys.TTBR0_EL1 ≠ ttbrOf P.l1 P.asid)
    (h : AddressSpace.drop c self st = .ok (u, self', st')) :
    st'.asm = st.asm ++ (flushAsidIns self.asid ++ flushAsidIns self.asid) ∧
    Steps σ s ((σ.destroy p).freeAsid P.asid) (after (flushAsidIns self.asid ++ flushAsidIns self.asid) s st') ∧
    Rel c ((σ.destroy p).freeAsid P.asid) st' (after (flushAsidIns self.asid ++ flushAsidIns self.asid) s st') ∧
    Frame.Free c.frame st'.POOL (P.l1 * 4096) ∧ Frame.Free c.frame st'.POOL (P.l2 * 4096) ∧
    (∀ (j t : Nat), P.l3 j = .some t → Frame.Free c.frame st'.POOL (t * 4096)) ∧
    (∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → Frame.Free c.frame st'.POOL (f * 4096)) := by
  have hi := hr.good.inv
  have ok := hi.procs p P hh.live
  have hsm := hr.good.smem p P hh.live
  have hsm' : SpaceMem (armMem st.mem) σ.K P.l1 P.l2 P.l3 P.pages := by
    rw [← hr.mem]
    exact hsm
  unfold AddressSpace.drop at h
  obtain ⟨t0, ht0, h1⟩ := Rust.bind_eq_ok h
  have e0 : (((), { st with asm := st.asm ++ flushAsidIns self.asid }) : Unit × St) = t0 := Rust.ok_inj ht0
  subst e0
  obtain ⟨t1, ht1, h2⟩ := Rust.bind_eq_ok h1
  obtain ⟨l2v, st2⟩ := t1
  obtain ⟨hst2, hl2v⟩ := l2_spec (st := { st with asm := st.asm ++ flushAsidIns self.asid }) hsm' hh.l1 ok.l2_lt ht1
  subst hst2
  obtain ⟨c13, hc13, h3⟩ := Rust.bind_eq_ok h2
  have hP0 : DropInv c σ p s { st with asm := st.asm ++ flushAsidIns self.asid } (ChgAt σ p 0) (DoneAt P 0)
      { st with asm := st.asm ++ flushAsidIns self.asid } :=
    ⟨rfl, rfl, hr.pool, destroy_coupled hr.coupled, destroy_ownedLive hr.live, fun y _ => by rw [hr.mem],
      fun x hx => by
        obtain ⟨j, hj, _⟩ := hx
        exact absurd hj (by omega)⟩
  have hloop : CtlOk (fun i cur => DropInv c σ p s { st with asm := st.asm ++ flushAsidIns self.asid }
      (ChgAt σ p i) (DoneAt P i) cur) (fun _ => False) (fun _ => False) (512 : UInt64).toNat c13 := by
    refine forRange_inv _ _ _ _ (Nat.zero_le _) (fun i s0 c0 hi0 hP hb => ?_) hP0 hc13
    obtain ⟨a, ha, hb1⟩ := Rust.bind_eq_ok hb
    obtain ⟨v, hv, hb2⟩ := Rust.bind_eq_ok hb1
    have ha' := ptrAdd_ok ha
    rw [hl2v, Nat.mul_comm 8] at ha'
    have hnc : ¬ChgAt σ p i.toNat P.l2 := fun hc' => by
      rcases hc' with e | ⟨j', _, e⟩
      · rw [ok.l2_own] at e
        cases e
      · rw [ok.l2_own] at e
        cases e
    have hd := (readUsize_desc hv).1
    rw [ha', readDesc_frame s.mem (armMem s0.mem) ok.l2_lt hi0 (fun y hy => hP.2.2.2.2.2.1 y (by rw [hy]; exact hnc)),
      hsm.l2 _ hi0] at hd
    have hvn := toNat_of_bv hd
    cases hj : P.l3 i.toNat with
    | none =>
      rw [hj] at hvn
      have hv0 : v = 0 := u64_eq hvn
      subst hv0
      rw [if_pos (decide_eq_true zero_and_one)] at hb2
      rw [← Rust.ok_inj hb2]
      refine dropInv_mono hP (fun x hx => ?_) (fun x hx => ?_)
      · rcases hx with e | ⟨j', hj', e⟩
        · exact Or.inl e
        · exact Or.inr ⟨j', by omega, e⟩
      · obtain ⟨j', hj', hx⟩ := hx
        by_cases e : j' = i.toNat
        · rw [e] at hx
          rcases hx with hx | ⟨k, r, hx⟩
          · rw [hj] at hx
            cases hx
          · obtain ⟨t, ht⟩ := ok.page_tbl _ _ _ _ hx
            rw [hj] at ht
            cases ht
        · exact ⟨j', by omega, hx⟩
    | some t =>
      have ht36 := ok.l3_lt _ _ hj
      rw [hj, l2DescOf_some, l3TableDesc_toNat ht36] at hvn
      have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
        have e2 := congrArg UInt64.toNat e
        rw [valid_val hvn (by decide)] at e2
        cases e2
      rw [decide_eq_false hne, if_neg (fun e => by cases e)] at hb2
      obtain ⟨tb, htb, hb3⟩ := Rust.bind_eq_ok hb2
      have htb' : tb.toNat = t * 4096 := by
        unfold table at htb
        rw [← Rust.ok_inj htb]
        exact table_val hvn (by decide) ht36
      have hnct : ¬ChgAt σ p i.toNat t := fun hc' => by
        have ho := ok.l3_own _ _ hj
        rcases hc' with e | ⟨j', hj', e⟩
        · rw [ho] at e
          cases e
        · rw [ho] at e
          injection e with _ e2
          omega
      obtain ⟨c9, hc9, hb4⟩ := Rust.bind_eq_ok hb3
      have hin : CtlOk (fun k cur => DropInv c σ p s { st with asm := st.asm ++ flushAsidIns self.asid }
          (ChgAt σ p i.toNat) (DoneIn P i.toNat k) cur) (fun _ => False) (fun _ => False) (512 : UInt64).toNat c9 := by
        refine forRange_inv _ _ _ _ (Nat.zero_le _) (fun j s1 c1 hj1 hQ hb' => ?_)
          (dropInv_mono hP (fun _ e => e) (fun x hx => ?_)) hc9
        · obtain ⟨a1, ha1, hc1⟩ := Rust.bind_eq_ok hb'
          obtain ⟨w, hw, hc2⟩ := Rust.bind_eq_ok hc1
          have ha1' := ptrAdd_ok ha1
          rw [htb', Nat.mul_comm 8] at ha1'
          have hd1 := (readUsize_desc hw).1
          rw [ha1', readDesc_frame s.mem (armMem s1.mem) ht36 hj1
            (fun y hy => hQ.2.2.2.2.2.1 y (by rw [hy]; exact hnct)), hsm.l3 _ _ hj _ hj1] at hd1
          have hwn := toNat_of_bv hd1
          cases hk : P.pages i.toNat j.toNat with
          | none =>
            rw [hk] at hwn
            have hw0 : w = 0 := u64_eq hwn
            subst hw0
            have hz : ¬((0 : UInt64) &&& (1 : UInt64) ≠ 0) := fun e => e zero_and_one
            rw [decide_eq_false hz, if_neg (fun e => by cases e)] at hc2
            rw [← Rust.ok_inj hc2]
            refine dropInv_mono hQ (fun _ e => e) (fun x hx => ?_)
            rcases hx with hx | ⟨k, r, hk', hx⟩
            · exact Or.inl hx
            · by_cases e : k = j.toNat
              · rw [e, hk] at hx
                cases hx
              · exact Or.inr ⟨k, r, by omega, hx⟩
          | some fq =>
            obtain ⟨f, q⟩ := fq
            have hf36 := ok.page_lt _ _ _ _ hk
            rw [hk] at hwn
            have hwn' : w.toNat = bitsVal (pageLo q) + 2 ^ 12 * (f + 2 ^ 36 * (16 * bitsVal (pageHi q))) := by
              rw [hwn]
              exact pageDesc_toNat q hf36
            have hval : ((w &&& (1 : UInt64)) ≠ 0) := fun e => by
              have e2 := congrArg UInt64.toNat e
              rw [valid_val hwn' (pageLo_lt q), pageLo_valid] at e2
              cases e2
            rw [if_pos (decide_eq_true hval)] at hc2
            obtain ⟨t7, ht7, hc3⟩ := Rust.bind_eq_ok hc2
            obtain ⟨u7, fs7⟩ := t7
            cases u7
            rw [← Rust.ok_inj hc3]
            have hown := ok.page_own _ _ _ _ hk
            have hF := drop_free hc hQ (table_val hwn' (pageLo_lt q) hf36)
              (by rw [hown]; exact decide_eq_true rfl) (Or.inl hown) ht7
            refine dropInv_mono hF (fun _ e => e) (fun x hx => ?_)
            rcases hx with hx | ⟨k, r, hk', hx⟩
            · exact Or.inl (Or.inl hx)
            · by_cases e : k = j.toNat
              · rw [e, hk] at hx
                injection hx with hx
                injection hx with hx
                exact Or.inr hx.symm
              · exact Or.inl (Or.inr ⟨k, r, by omega, hx⟩)
        · rcases hx with hx | ⟨k, r, hk', _⟩
          · exact hx
          · have e0 : (0 : UInt64).toNat = 0 := rfl
            exact absurd hk' (by omega)
      cases c9 with
      | brk _ => exact hin.elim
      | ret _ => exact hin.elim
      | next s2 =>
        obtain ⟨t8, ht8, hb5⟩ := Rust.bind_eq_ok hb4
        obtain ⟨u8, fs8⟩ := t8
        cases u8
        rw [← Rust.ok_inj hb5]
        have hI := dropInv_mono (Chg' := ChgAt σ p (i.toNat + 1)) hin
          (fun x hx => by
            rcases hx with e | ⟨j', hj', e⟩
            · exact Or.inl e
            · exact Or.inr ⟨j', by omega, e⟩) (fun x hx => hx)
        have hF := drop_free hc hI htb' (by rw [ok.l3_own _ _ hj]; exact belongs_self_l3 p _)
          (Or.inr ⟨i.toNat, by omega, ok.l3_own _ _ hj⟩) ht8
        refine dropInv_mono hF (fun _ e => e) (fun x hx => ?_)
        obtain ⟨j', hj', hx⟩ := hx
        by_cases e : j' = i.toNat
        · rw [e] at hx
          rcases hx with hx | ⟨k, r, hx⟩
          · rw [hj] at hx
            injection hx with hx
            exact Or.inr hx.symm
          · exact Or.inl (Or.inr ⟨k, r, (ok.page_idx _ _ _ _ hx).2, hx⟩)
        · exact Or.inl (Or.inl ⟨j', by omega, hx⟩)
  cases c13 with
  | brk _ => exact hloop.elim
  | ret _ => exact hloop.elim
  | next s3 =>
    have hI3 := dropInv_mono (Chg' := fun x => (σ.owner x).belongs p = true) hloop
      (fun x hx => by
        rcases hx with e | ⟨j', _, e⟩
        · rw [e]
          exact decide_eq_true rfl
        · rw [e]
          exact belongs_self_l3 p j') (fun x hx => hx)
    obtain ⟨t10, ht10, h4⟩ := Rust.bind_eq_ok h3
    obtain ⟨u10, fs10⟩ := t10
    cases u10
    have hF1 := drop_free hc hI3 hl2v (by rw [ok.l2_own]; exact belongs_self_l2 p)
      (by show (σ.owner P.l2).belongs p = true; rw [ok.l2_own]; exact belongs_self_l2 p) ht10
    obtain ⟨t11, ht11, h5⟩ := Rust.bind_eq_ok h4
    obtain ⟨u11, fs11⟩ := t11
    cases u11
    have hF2 := drop_free hc hF1 hh.l1 (by rw [ok.l1_own]; exact belongs_self_l1 p)
      (by show (σ.owner P.l1).belongs p = true; rw [ok.l1_own]; exact belongs_self_l1 p) ht11
    obtain ⟨t12, ht12, h6⟩ := Rust.bind_eq_ok h5
    obtain ⟨u12, st12⟩ := t12
    obtain ⟨fr, hst12, _⟩ := asid_free_spec ht12
    have est : st12 = st' := congrArg (fun (z : Unit × AddressSpace × St) => z.2.2) (Rust.ok_inj h6)
    subst est
    obtain ⟨hA, hasm, hp, hcp, hl, hm, hd⟩ := hF2
    have hAs : Rust.Arm.bv ((Rust.u8ToU64 self.asid) <<< (48 : UInt64)) = tlbiVal P.asid 0 := by
      rw [aside1_val, hh.asid]
    have hfree : ∀ (q : Nat) (Q : Proc), (σ.destroy p).procs q = .some Q → Q.asid ≠ P.asid := fun q Q hq e =>
      (destroy_procs hq).1 (hi.asid_inj q p Q P (destroy_procs hq).2 hh.live e)
    have hs : Steps σ s ((σ.destroy p).freeAsid P.asid) (after (flushAsidIns self.asid ++ flushAsidIns self.asid) s st12) := by
      rw [hst12]
      unfold after
      rw [flush_twice, hAs, tlbi_with_mem]
      exact Steps.step (KStep.tlbiAny .ASIDE1 (tlbiVal P.asid 0)) (Steps.step (KStep.destroy (p := p) (fun P' hp' => by
          rw [hh.live] at hp'
          injection hp' with e
          rw [← e]
          exact httbr))
        (Steps.step (KStep.other (s' := { tlbi .ASIDE1 (tlbiVal P.asid 0) s with mem := armMem fs11.mem }) rfl rfl rfl rfl
          (fun x hx => hm x (fun hb => free_not_protected (destroy_inv hi) (destroy_owner_free hb) hx rfl)))
        (Steps.step (KStep.freeAsid ok.asid_lt hfree) (Steps.refl _ _))))
    rw [hst12] at hs ⊢
    refine ⟨?_, hs, ⟨steps_good hr.good hs, rfl, hp, hcp, hl, ?_, hr.boot⟩, hd _ (Or.inr rfl), hd _ (Or.inl (Or.inr rfl)),
      fun j t ht => hd t (Or.inl (Or.inl ⟨j, ok.l3_idx j t ht, Or.inl ht⟩)),
      fun j k f q hpg => hd f (Or.inl (Or.inl ⟨j, (ok.page_idx _ _ _ _ hpg).1, Or.inr ⟨k, q, hpg⟩⟩))⟩
    · show _ ++ flushAsidIns self.asid = _
      rw [hasm]
      exact List.append_assoc _ _ _
    · refine asidsOk_setBit (σ := σ.destroy p) ?_ (fun n => ?_)
      · rw [hA]
        exact hr.asids
      · rw [← hh.asid]
        rfl

end PtOs.Mmu
