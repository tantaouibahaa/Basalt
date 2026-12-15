/-!
# Loops and ASIDs of the translated `mmu.rs`

* `forN_inv`, `forRange_inv`: an invariant of a translated `for` loop
  (`Rust.forRange`), with the index.
* `asid_alloc_some`, `asid_alloc_none`: `asid_alloc` (`mmu.rs:284-300`)
  returns an ASID in 1..255 whose bit was clear, and sets it; `None`
  changes nothing the model sees.
* `asid_free_spec`: `asid_free` (`mmu.rs:302-311`) issues `TLBI
  ASIDE1IS` of the ASID and then clears its bit.
* `aside1_val`: the operand `(asid as u64) << 48` of `tlb_flush_asid`
  (`mmu.rs:233-240`) is the model's `tlbiVal asid 0`.
-/

import PtOs.MmuRefine

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-! ## Loops -/

/-- What a loop's control outcome satisfies: the invariant `P` at index
`k` for `next`, `Q` for `brk`, `R` for `ret`. -/
def CtlOk {σ ρ : Type} (P : Nat → σ → Prop) (Q : σ → Prop) (R : ρ → Prop) (k : Nat) (c : Rust.Ctl σ ρ) : Prop :=
  match c with
  | .next s => P k s
  | .brk s => Q s
  | .ret r => R r

theorem forN_inv {σ ρ : Type} (P : Nat → σ → Prop) (Q : σ → Prop) (R : ρ → Prop)
    (body : UInt64 → σ → Rust.Out (Rust.Ctl σ ρ)) (top : Nat) (htop : top < 2 ^ 64)
    (hstep : ∀ (i : UInt64) (s : σ) (c : Rust.Ctl σ ρ), i.toNat < top → P i.toNat s → body i s = .ok c →
      CtlOk P Q R (i.toNat + 1) c) :
    ∀ (n : Nat) (i : UInt64) (s : σ) (c : Rust.Ctl σ ρ), i.toNat + n = top → P i.toNat s →
      Rust.forN n i s body = .ok c → CtlOk P Q R top c := by
  intro n
  induction n with
  | zero =>
    intro i s c hn hP h
    have h' : (Rust.Out.ok (Rust.Ctl.next s) : Rust.Out (Rust.Ctl σ ρ)) = .ok c := h
    rw [← Rust.ok_inj h']
    show P top s
    have e : i.toNat = top := by omega
    rw [← e]
    exact hP
  | succ n ih =>
    intro i s c hn hP h
    unfold Rust.forN at h
    obtain ⟨c0, hc0, h1⟩ := Rust.bind_eq_ok h
    have hok := hstep i s c0 (by omega) hP hc0
    have hi1 : (i + 1).toNat = i.toNat + 1 := Frame.u64_add (by have e : (1 : UInt64).toNat = 1 := rfl; rw [e]; omega)
    cases c0 with
    | next s' =>
      have hP' : P (i + 1).toNat s' := by rw [hi1]; exact hok
      exact ih (i + 1) s' c (by rw [hi1]; omega) hP' h1
    | brk s' =>
      rw [← Rust.ok_inj h1]
      exact hok
    | ret r =>
      rw [← Rust.ok_inj h1]
      exact hok

theorem forRange_inv {σ ρ : Type} (P : Nat → σ → Prop) (Q : σ → Prop) (R : ρ → Prop)
    (body : UInt64 → σ → Rust.Out (Rust.Ctl σ ρ)) {lo hi : UInt64} {s : σ} {c : Rust.Ctl σ ρ}
    (hle : lo.toNat ≤ hi.toNat)
    (hstep : ∀ (i : UInt64) (s : σ) (c : Rust.Ctl σ ρ), i.toNat < hi.toNat → P i.toNat s → body i s = .ok c →
      CtlOk P Q R (i.toNat + 1) c)
    (hP : P lo.toNat s) (h : Rust.forRange lo hi s body = .ok c) : CtlOk P Q R hi.toNat c :=
  forN_inv P Q R body hi.toNat hi.toBitVec.isLt hstep (hi.toNat - lo.toNat) lo s c (by omega) hP h

/-! ## Bits -/

theorem one_shl_toNat {b : UInt64} (hb : b.toNat < 64) : ((1 : UInt64) <<< b).toNat = 2 ^ b.toNat := by
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq, e1, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hb)

theorem u64ToU8_toNat {x : UInt64} (h : x.toNat < 256) : (Rust.u64ToU8 x).toNat = x.toNat := by
  show (UInt8.ofNat x.toNat).toNat = x.toNat
  rw [UInt8.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- The bitmap after `used[id / 64] |= 1 << (id % 64)` (`b = true`) or
`used[id / 64] &= !(1 << (id % 64))` (`b = false`). -/
def setBit (used : Rust.Arr UInt64) (id : Nat) (b : Bool) : Rust.Arr UInt64 :=
  fun j => if j = id / 64 then
    (match b with
     | true => used (id / 64) ||| ((1 : UInt64) <<< UInt64.ofNat (id % 64))
     | false => used (id / 64) &&& ~~~((1 : UInt64) <<< UInt64.ofNat (id % 64)))
  else used j

theorem asidBit_setBit (a : Asids) (id : Nat) (b : Bool) (n : Nat) :
    asidBit { a with used := setBit a.used id b } n = if n = id then b else asidBit a n := by
  have hm : ((1 : UInt64) <<< UInt64.ofNat (id % 64)).toNat = 2 ^ (id % 64) := by
    have h64 : id % 64 < 64 := Nat.mod_lt _ (by decide)
    have e : (UInt64.ofNat (id % 64)).toNat = id % 64 := by
      rw [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans h64 (by decide))
    rw [one_shl_toNat (by rw [e]; exact h64), e]
  unfold asidBit
  show Nat.testBit (setBit a.used id b (n / 64)).toNat (n % 64) = _
  unfold setBit
  by_cases hw : n / 64 = id / 64
  · rw [if_pos hw]
    cases b with
    | true =>
      show Nat.testBit (a.used (id / 64) ||| ((1 : UInt64) <<< UInt64.ofNat (id % 64))).toNat (n % 64) = _
      rw [FrameBits.testBit_or_two_pow _ _ _ hm]
      by_cases e : n = id
      · rw [if_pos e, e, decide_eq_true rfl]
        cases Nat.testBit _ _ <;> rfl
      · rw [if_neg e, ← hw]
        have hb : ¬(n % 64 = id % 64) := fun hb => e (by omega)
        rw [decide_eq_false hb]
        cases Nat.testBit _ _ <;> rfl
    | false =>
      show Nat.testBit (a.used (id / 64) &&& ~~~((1 : UInt64) <<< UInt64.ofNat (id % 64))).toNat (n % 64) = _
      rw [FrameBits.testBit_and_not_two_pow _ _ _ hm]
      by_cases e : n = id
      · rw [if_pos e, e, decide_eq_true rfl]
        cases Nat.testBit _ _ <;> rfl
      · rw [if_neg e, ← hw]
        have hb : ¬(n % 64 = id % 64) := fun hb => e (by omega)
        rw [decide_eq_false hb]
        cases Nat.testBit _ _ <;> rfl
  · rw [if_neg hw]
    have e : ¬(n = id) := fun e => hw (by rw [e])
    rw [if_neg e]

/-- `AsidsOk` after setting or clearing one bit, as the model sets or
clears `asidUsed`. -/
theorem asidsOk_setBit {a : Asids} {σ σ' : Sys} {id : Nat} {b : Bool} (h : AsidsOk a σ)
    (hσ : ∀ n, σ'.asidUsed n = if n = id then b else σ.asidUsed n) :
    AsidsOk { a with used := setBit a.used id b } σ' := by
  intro n h0 h1
  rw [asidBit_setBit, hσ n]
  by_cases e : n = id
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e]
    exact h n h0 h1

/-! ## `asid_alloc` -/

/-- What `asid_alloc` returns when it finds an ASID. -/
def AllocAsid (st : St) (r : (Option UInt8) × St) : Prop :=
  ∃ (id : UInt64) (fr nx : UInt64), r = (Option.some (Rust.u64ToU8 id),
      { st with ASIDS := { st.ASIDS with used := setBit st.ASIDS.used id.toNat true, free := fr, next := nx } }) ∧
    0 < id.toNat ∧ id.toNat < 256 ∧ asidBit st.ASIDS id.toNat = false

theorem asid_alloc_loop {c : Ctx} {st : St} {i : UInt64} {s : Asids × St} {r : Rust.Ctl (Asids × St) ((Option UInt8) × St)}
    (hs : s = (st.ASIDS, st))
    (h : (let a_1 := s.1
      let st_2 := s.2
      Rust.bind (Rust.add c.ov a_1.next i) (fun t =>
      let id := (t % (256 : UInt64))
      Rust.bind (if (decide (id ≠ (0 : UInt64))) = true then
      Rust.bind (Rust.index (4 : UInt64).toNat a_1.used (id / (64 : UInt64))) (fun t_3 =>
      Rust.bind (Rust.shl c.ov (1 : UInt64) (id % (64 : UInt64))) (fun t_4 =>
      .ok (decide ((t_3 &&& t_4) = (0 : UInt64)))))
      else .ok false) (fun t_5 =>
      (if t_5 = true then
        Rust.bind (Rust.shl c.ov (1 : UInt64) (id % (64 : UInt64))) (fun t_6 =>
        Rust.bind (Rust.index (4 : UInt64).toNat a_1.used (id / (64 : UInt64))) (fun t_7 =>
        Rust.bind (Rust.update (4 : UInt64).toNat a_1.used (id / (64 : UInt64)) (t_7 ||| t_6)) (fun a_2 =>
        let a_3 := { a_1 with used := a_2 }
        Rust.bind (Rust.sub c.ov a_3.free (1 : UInt64)) (fun t_8 =>
        let a_4 := { a_3 with free := t_8 }
        Rust.bind (Rust.add c.ov id (1 : UInt64)) (fun t_9 =>
        let a_5 := { a_4 with next := t_9 }
        let st_3 := { st_2 with ASIDS := a_5 }
        .ok (Rust.Ctl.ret (Option.some (Rust.u64ToU8 id), st_3)))))))
      else
        .ok (Rust.Ctl.next (a_1, st_2)))))) = .ok r) :
    CtlOk (fun _ s' => s' = (st.ASIDS, st)) (fun _ => False) (AllocAsid st) (i.toNat + 1) r := by
  subst hs
  obtain ⟨t, ht, h1⟩ := Rust.bind_eq_ok h
  obtain ⟨t5, ht5, h2⟩ := Rust.bind_eq_ok h1
  cases t5 with
  | false =>
    rw [if_neg (fun e => by cases e)] at h2
    rw [← Rust.ok_inj h2]
    rfl
  | true =>
    rw [if_pos rfl] at h2
    have hid64 : (t % (256 : UInt64)).toNat < 256 := by
      rw [UInt64.toNat_mod]
      exact Nat.mod_lt _ (by decide)
    have hw : ((t % (256 : UInt64)) / (64 : UInt64)).toNat = (t % (256 : UInt64)).toNat / 64 := UInt64.toNat_div _ _
    have hb : ((t % (256 : UInt64)) % (64 : UInt64)).toNat = (t % (256 : UInt64)).toNat % 64 := UInt64.toNat_mod _ _
    have hw4 : ((t % (256 : UInt64)) / (64 : UInt64)).toNat < (4 : UInt64).toNat := by
      rw [hw]
      show (t % (256 : UInt64)).toNat / 64 < 4
      omega
    have hb64 : ((t % (256 : UInt64)) % (64 : UInt64)).toNat < 64 := by rw [hb]; exact Nat.mod_lt _ (by decide)
    -- the bit was clear and the ASID is not 0
    by_cases hz : decide ((t % (256 : UInt64)) ≠ (0 : UInt64)) = true
    · rw [if_pos hz, Rust.index_ok _ hw4] at ht5
      have hshl : Rust.shl c.ov (1 : UInt64) ((t % (256 : UInt64)) % (64 : UInt64)) =
          .ok ((1 : UInt64) <<< ((t % (256 : UInt64)) % (64 : UInt64))) := if_pos hb64
      obtain ⟨t3, ht3, ht5a⟩ := Rust.bind_eq_ok ht5
      rw [hshl] at ht5a
      obtain ⟨t4, ht4, ht5b⟩ := Rust.bind_eq_ok ht5a
      have e3 := Rust.ok_inj ht3
      have e4 := Rust.ok_inj ht4
      subst e3
      subst e4
      have hclear := Rust.ok_inj ht5b
      have hm : ((1 : UInt64) <<< ((t % (256 : UInt64)) % (64 : UInt64))).toNat = 2 ^ ((t % (256 : UInt64)).toNat % 64) := by
        rw [one_shl_toNat hb64, hb]
      have hbit := FrameBits.and_two_pow_ne_zero (st.ASIDS.used ((t % (256 : UInt64)) / (64 : UInt64)).toNat) _ _ hm
      have hne0 : (t % (256 : UInt64)).toNat ≠ 0 := by
        intro e
        apply of_decide_eq_true hz
        exact UInt64.eq_of_toNat_eq e
      rw [hshl] at h2
      obtain ⟨t6, ht6, h2a⟩ := Rust.bind_eq_ok h2
      rw [Rust.index_ok _ hw4] at h2a
      obtain ⟨t7, ht7, h2b⟩ := Rust.bind_eq_ok h2a
      rw [Rust.update_ok _ _ hw4] at h2b
      obtain ⟨a2, ha2, h2c⟩ := Rust.bind_eq_ok h2b
      have e6 := Rust.ok_inj ht6
      have e7 := Rust.ok_inj ht7
      have e2 := Rust.ok_inj ha2
      subst e6
      subst e7
      subst e2
      obtain ⟨t8, _, h3⟩ := Rust.bind_eq_ok h2c
      obtain ⟨t9, _, h4⟩ := Rust.bind_eq_ok h3
      rw [← Rust.ok_inj h4]
      refine ⟨t % (256 : UInt64), t8, t9, ?_, Nat.pos_of_ne_zero hne0, hid64, ?_⟩
      · have e : (fun (j : Nat) => if j = ((t % (256 : UInt64)) / (64 : UInt64)).toNat then
              st.ASIDS.used ((t % (256 : UInt64)) / (64 : UInt64)).toNat ||| ((1 : UInt64) <<< ((t % (256 : UInt64)) % (64 : UInt64)))
            else st.ASIDS.used j) = setBit st.ASIDS.used (t % (256 : UInt64)).toNat true := by
          funext j
          unfold setBit
          rw [hw]
          have e2 : (t % (256 : UInt64)) % (64 : UInt64) = UInt64.ofNat ((t % (256 : UInt64)).toNat % 64) := by
            apply UInt64.eq_of_toNat_eq
            rw [hb, UInt64.toNat_ofNat]
            exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
          rw [e2]
        rw [e]
      · show Nat.testBit (st.ASIDS.used ((t % (256 : UInt64)).toNat / 64)).toNat ((t % (256 : UInt64)).toNat % 64) = false
        rw [← hw, ← hbit]
        apply decide_eq_false
        exact fun e => e (of_decide_eq_true hclear)
    · rw [if_neg hz] at ht5
      cases Rust.ok_inj ht5

/-- `asid_alloc` (`mmu.rs:284-300`) returning `Some(x)`: `x` is in
1..255, its bit was clear, and the bitmap now has exactly that bit set
more; nothing else but the allocator's counters changes. -/
theorem asid_alloc_some {c : Ctx} {st st' : St} {x : UInt8} (h : asid_alloc c st = .ok (Option.some x, st')) :
    ∃ (fr nx : UInt64), st' = { st with ASIDS := { st.ASIDS with used := setBit st.ASIDS.used x.toNat true, free := fr,
      next := nx } } ∧ 0 < x.toNat ∧ x.toNat < 256 ∧ asidBit st.ASIDS x.toNat = false := by
  unfold asid_alloc at h
  by_cases h0 : decide (st.ASIDS.free = (0 : UInt64)) = true
  · rw [if_pos h0] at h
    cases congrArg Prod.fst (Rust.ok_inj h)
  rw [if_neg h0] at h
  obtain ⟨c1, hc1, h1⟩ := Rust.bind_eq_ok h
  have hl := forRange_inv (fun _ s' => s' = (st.ASIDS, st)) (fun _ => False) (AllocAsid st) _ (by decide)
    (fun i s c hi hP hb => asid_alloc_loop hP hb) rfl hc1
  cases c1 with
  | next s1 =>
    have hs1 : s1 = (st.ASIDS, st) := hl
    subst hs1
    cases congrArg Prod.fst (Rust.ok_inj h1)
  | brk s1 => exact hl.elim
  | ret r =>
    obtain ⟨id, fr, nx, hr, hpos, hlt, hbit⟩ := hl
    have e := Rust.ok_inj h1
    rw [hr] at e
    have ex : Rust.u64ToU8 id = x := by
      have := congrArg Prod.fst e
      cases this
      rfl
    have hx : x.toNat = id.toNat := by rw [← ex]; exact u64ToU8_toNat hlt
    rw [hx]
    exact ⟨fr, nx, (congrArg Prod.snd e).symm, hpos, hlt, hbit⟩

/-- `asid_alloc` returning `None` changes nothing. -/
theorem asid_alloc_none {c : Ctx} {st st' : St} (h : asid_alloc c st = .ok (Option.none, st')) : st' = st := by
  unfold asid_alloc at h
  by_cases h0 : decide (st.ASIDS.free = (0 : UInt64)) = true
  · rw [if_pos h0] at h
    exact (congrArg Prod.snd (Rust.ok_inj h)).symm
  rw [if_neg h0] at h
  obtain ⟨c1, hc1, h1⟩ := Rust.bind_eq_ok h
  have hl := forRange_inv (fun _ s' => s' = (st.ASIDS, st)) (fun _ => False) (AllocAsid st) _ (by decide)
    (fun i s c hi hP hb => asid_alloc_loop hP hb) rfl hc1
  cases c1 with
  | next s1 =>
    have hs1 : s1 = (st.ASIDS, st) := hl
    subst hs1
    exact (congrArg Prod.snd (Rust.ok_inj h1)).symm
  | brk s1 => exact hl.elim
  | ret r =>
    obtain ⟨id, fr, nx, hr, _, _, _⟩ := hl
    have e := Rust.ok_inj h1
    rw [hr] at e
    cases congrArg Prod.fst e

/-! ## `asid_free` -/

theorem mod64_ofNat (x : UInt64) : x % (64 : UInt64) = UInt64.ofNat (x.toNat % 64) := by
  apply UInt64.eq_of_toNat_eq
  rw [UInt64.toNat_mod, UInt64.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm

theorem setBit_false_eq (used : Rust.Arr UInt64) (x : UInt64) :
    (fun (j : Nat) => if j = (x / (64 : UInt64)).toNat then
      used (x / (64 : UInt64)).toNat &&& ~~~((1 : UInt64) <<< (x % (64 : UInt64))) else used j) =
      setBit used x.toNat false := by
  funext j
  unfold setBit
  rw [UInt64.toNat_div, mod64_ofNat]
  rfl

/-- The operand `(asid as u64) << 48` of `tlbi aside1is` in
`tlb_flush_asid` (`mmu.rs:237-238`) is the model's `tlbiVal asid 0`. -/
theorem aside1_val (a : UInt8) : Rust.Arm.bv ((Rust.u8ToU64 a) <<< (48 : UInt64)) = tlbiVal a.toNat 0 := by
  unfold Rust.Arm.bv tlbiVal
  apply congrArg (BitVec.ofNat 64)
  rw [UInt64.toNat_shiftLeft, u8ToU64_toNat]
  show a.toNat * 2 ^ 48 % 2 ^ 64 = _
  have := a.toNat_lt
  have hs : UInt8.size = 256 := rfl
  rw [hs] at this
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The instructions of `tlb_flush_asid(a)` (`mmu.rs:233-240`). -/
def flushAsidIns (a : UInt8) : List Rust.Arm.Insn :=
  [.dsbIshst, .tlbiAside1is ((Rust.u8ToU64 a) <<< (48 : UInt64)), .dsbIsh, .isb]

/-- `asid_free(id)` (`mmu.rs:302-311`): `TLBI ASIDE1IS` of `id`, then its
bit is cleared (in debug builds only if it was set: the `debug_assert!`). -/
theorem asid_free_spec {c : Ctx} {id : UInt8} {st st' : St} {u : Unit} (h : asid_free c id st = .ok (u, st')) :
    ∃ fr : UInt64, st' = { st with asm := st.asm ++ flushAsidIns id,
      ASIDS := { st.ASIDS with used := setBit st.ASIDS.used id.toNat false, free := fr } } ∧
      (c.ov = .panic → asidBit st.ASIDS id.toNat = true) := by
  unfold asid_free at h
  obtain ⟨t, ht, h1⟩ := Rust.bind_eq_ok h
  have et := Rust.ok_inj ht
  subst et
  have hlt : (Rust.u8ToU64 id).toNat < 256 := by
    rw [u8ToU64_toNat]
    exact id.toNat_lt
  have hw4 : ((Rust.u8ToU64 id) / (64 : UInt64)).toNat < (4 : UInt64).toNat := by
    rw [UInt64.toNat_div]
    show (Rust.u8ToU64 id).toNat / 64 < 4
    omega
  have hb64 : ((Rust.u8ToU64 id) % (64 : UInt64)).toNat < 64 := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  have hshl : Rust.shl c.ov (1 : UInt64) ((Rust.u8ToU64 id) % (64 : UInt64)) =
      .ok ((1 : UInt64) <<< ((Rust.u8ToU64 id) % (64 : UInt64))) := if_pos hb64
  have hid : (Rust.u8ToU64 id).toNat = id.toNat := u8ToU64_toNat id
  -- the common tail: clear the bit, `free += 1`
  have tail : ∀ (st1 : St), st1 = { st with asm := st.asm ++ flushAsidIns id } →
      Rust.bind (Rust.shl c.ov (1 : UInt64) ((Rust.u8ToU64 id) % (64 : UInt64))) (fun t_1 =>
      Rust.bind (Rust.index (4 : UInt64).toNat st1.ASIDS.used ((Rust.u8ToU64 id) / (64 : UInt64))) (fun t_2 =>
      Rust.bind (Rust.update (4 : UInt64).toNat st1.ASIDS.used ((Rust.u8ToU64 id) / (64 : UInt64)) (t_2 &&& (~~~t_1))) (fun a_1 =>
      let a_2 := { st1.ASIDS with used := a_1 }
      Rust.bind (Rust.add c.ov a_2.free (1 : UInt64)) (fun t_3 =>
      let a_3 := { a_2 with free := t_3 }
      let st_2 := { st1 with ASIDS := a_3 }
      .ok ((), st_2))))) = .ok (u, st') →
      ∃ fr : UInt64, st' = { st with asm := st.asm ++ flushAsidIns id,
        ASIDS := { st.ASIDS with used := setBit st.ASIDS.used id.toNat false, free := fr } } := by
    intro st1 hst1 h2
    subst hst1
    rw [hshl] at h2
    obtain ⟨t1, ht1, h3⟩ := Rust.bind_eq_ok h2
    rw [Rust.index_ok _ hw4] at h3
    obtain ⟨t2, ht2, h4⟩ := Rust.bind_eq_ok h3
    rw [Rust.update_ok _ _ hw4] at h4
    obtain ⟨a1, ha1, h5⟩ := Rust.bind_eq_ok h4
    obtain ⟨t3, _, h6⟩ := Rust.bind_eq_ok h5
    have e1 := Rust.ok_inj ht1
    have e2 := Rust.ok_inj ht2
    have e3 := Rust.ok_inj ha1
    subst e1
    subst e2
    subst e3
    refine ⟨t3, ?_⟩
    have e6 : _ = st' := congrArg Prod.snd (Rust.ok_inj h6)
    rw [← e6]
    show _ = { st with asm := st.asm ++ flushAsidIns id,
      ASIDS := { st.ASIDS with used := setBit st.ASIDS.used id.toNat false, free := t3 } }
    rw [← hid, ← setBit_false_eq]
  cases hov : c.ov with
  | wrap =>
    rw [hov] at h1
    obtain ⟨fr, e⟩ := tail _ rfl (by rw [hov]; exact h1)
    exact ⟨fr, e, fun e2 => by cases e2⟩
  | panic =>
    rw [hov] at h1
    obtain ⟨t4, ht4, h2⟩ := Rust.bind_eq_ok h1
    obtain ⟨t5, ht5, h3⟩ := Rust.bind_eq_ok h2
    have hshl' : Rust.shl .panic (1 : UInt64) ((Rust.u8ToU64 id) % (64 : UInt64)) =
        .ok ((1 : UInt64) <<< ((Rust.u8ToU64 id) % (64 : UInt64))) := if_pos hb64
    rw [Rust.index_ok _ hw4] at ht4
    rw [hshl'] at ht5
    have e4 := Rust.ok_inj ht4
    have e5 := Rust.ok_inj ht5
    subst e4
    subst e5
    have hm : ((1 : UInt64) <<< ((Rust.u8ToU64 id) % (64 : UInt64))).toNat = 2 ^ (id.toNat % 64) := by
      rw [one_shl_toNat hb64, UInt64.toNat_mod, hid]
      rfl
    by_cases hset : decide ((st.ASIDS.used ((Rust.u8ToU64 id) / (64 : UInt64)).toNat &&&
        ((1 : UInt64) <<< ((Rust.u8ToU64 id) % (64 : UInt64)))) ≠ (0 : UInt64)) = true
    · rw [if_pos hset] at h3
      obtain ⟨fr, e⟩ := tail _ rfl (by rw [hov]; exact h3)
      refine ⟨fr, e, fun _ => ?_⟩
      have hbit := FrameBits.and_two_pow_ne_zero (st.ASIDS.used ((Rust.u8ToU64 id) / (64 : UInt64)).toNat) _ _ hm
      rw [hset, UInt64.toNat_div, hid] at hbit
      exact hbit.symm
    · rw [if_neg hset] at h3
      cases h3

end PtOs.Mmu
