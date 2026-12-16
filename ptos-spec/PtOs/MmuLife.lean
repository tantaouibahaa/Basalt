/-!
# `AddressSpace::new` and `Drop` are total in every reachable state

From a state in `RelF` (`MmuTotal.lean`: `Rel`, the free list intact, the
ASID allocator's counters right), in both build profiles:

* `asid_alloc_total`, `asid_free_total`: the ASID functions return
  (debug builds: `next + i` cannot overflow since `next ≤ 256`;
  `asid_free`'s `debug_assert!` holds for an ASID in use and its
  `free += 1` cannot overflow since `free` counts the clear bits), and
  keep `AsidCtr` (`asidCtr_alloc`, `asidCtr_free`).
* `new_total`, `new_keeps`, `new_relF`: **`AddressSpace::new` returns**
  (on every path: `NoAsid`, either `OutOfMemory` with its rollback, or
  `Ok`) and keeps the free list, the pool's invariant and the ASID
  counters. The one hypothesis besides `RelF` is that `BOOT_L1` is not at
  address 0 (a link-time constant, `0x40118000` on `virt`).
* `drop_total`, `drop_keeps`, `drop_relF`: **`Drop for AddressSpace`
  returns** for a live handle: every frame it frees is allocated when it
  is freed (a page is mapped once, `ProcOk.page_inj`, and the tables
  carry their owner tags), so no `free_frame` panics, and the final
  `asid_free` finds its bit set (`AsidsOk`).
-/

import PtOs.MmuTotal

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-! ## Returning, with a property -/

/-- `x` returns, with a result satisfying `P`. -/
def OkQ {α : Type} (x : Rust.Out α) (P : α → Prop) : Prop := ∃ a, x = .ok a ∧ P a

theorem okq_ok {α : Type} {a : α} {P : α → Prop} (h : P a) : OkQ (.ok a) P := ⟨a, rfl, h⟩

theorem okq_bind {α β : Type} {x : Rust.Out α} {f : α → Rust.Out β} {Q : α → Prop} {P : β → Prop}
    (hx : OkQ x Q) (hf : ∀ a, x = .ok a → Q a → OkQ (f a) P) : OkQ (Rust.bind x f) P := by
  obtain ⟨a, ha, hq⟩ := hx
  rw [ha, Rust.bind_ok]
  exact hf a ha hq

theorem okq_mono {α : Type} {x : Rust.Out α} {P Q : α → Prop} (h : OkQ x P) (hpq : ∀ a, P a → Q a) : OkQ x Q := by
  obtain ⟨a, ha, hp⟩ := h
  exact ⟨a, ha, hpq a hp⟩

theorem okq_ite {β : Type} {b : Bool} {x y : Rust.Out β} {P : β → Prop} (hx : b = true → OkQ x P)
    (hy : b = false → OkQ y P) : OkQ (if b = true then x else y) P := by
  cases b with
  | false =>
    rw [if_neg (fun e => by cases e)]
    exact hy rfl
  | true =>
    rw [if_pos rfl]
    exact hx rfl

theorem okq_ex {α : Type} {x : Rust.Out α} (h : ∃ a, x = .ok a) : OkQ x (fun _ => True) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha, True.intro⟩

theorem okq_add {ov : Rust.Overflow} {a b : UInt64} (h : ov = .wrap ∨ a.toNat + b.toNat < UInt64.size) :
    OkQ (Rust.add ov a b) (fun v => v = a + b) := by
  rcases h with h | h
  · subst h
    exact ⟨_, Rust.add_wrap a b, rfl⟩
  · exact ⟨_, Rust.add_ok ov h, rfl⟩

theorem okq_sub {ov : Rust.Overflow} {a b : UInt64} (h : ov = .wrap ∨ b.toNat ≤ a.toNat) :
    OkQ (Rust.sub ov a b) (fun v => v = a - b) := by
  rcases h with h | h
  · subst h
    exact ⟨_, Rust.sub_wrap a b, rfl⟩
  · exact ⟨_, Rust.sub_ok ov h, rfl⟩

theorem okq_shl {ov : Rust.Overflow} {a b : UInt64} (h : b.toNat < 64) : OkQ (Rust.shl ov a b) (fun v => v = a <<< b) :=
  ⟨_, if_pos h, rfl⟩

theorem okq_ptrAdd {p n : UInt64} (h1 : 8 * n.toNat < 2 ^ 63) (h2 : p.toNat + 8 * n.toNat < UInt64.size) :
    OkQ (Rust.ptrAdd 8 p n) (fun q => q.toNat = p.toNat + 8 * n.toNat) :=
  ⟨_, ptrAdd_some h1 h2, ptrAdd_ok (ptrAdd_some h1 h2)⟩

/-! ## Loops that return -/

theorem forN_okq {σ ρ : Type} (P : Nat → σ → Prop) (Q : σ → Prop) (R : ρ → Prop)
    (body : UInt64 → σ → Rust.Out (Rust.Ctl σ ρ)) (top : Nat) (htop : top < 2 ^ 64)
    (hstep : ∀ (i : UInt64) (s : σ), i.toNat < top → P i.toNat s → OkQ (body i s) (CtlOk P Q R (i.toNat + 1))) :
    ∀ (n : Nat) (i : UInt64) (s : σ), i.toNat + n = top → P i.toNat s → OkQ (Rust.forN n i s body) (CtlOk P Q R top) := by
  intro n
  induction n with
  | zero =>
    intro i s hn hP
    refine okq_ok ?_
    show P top s
    have e : i.toNat = top := by omega
    rw [← e]
    exact hP
  | succ n ih =>
    intro i s hn hP
    unfold Rust.forN
    have hi1 : (i + 1).toNat = i.toNat + 1 := Frame.u64_add (by have e : (1 : UInt64).toNat = 1 := rfl; rw [e]; omega)
    refine okq_bind (hstep i s (by omega) hP) (fun c0 _ hok => ?_)
    cases c0 with
    | next s' =>
      have hP' : P (i + 1).toNat s' := by rw [hi1]; exact hok
      exact ih (i + 1) s' (by rw [hi1]; omega) hP'
    | brk s' => exact okq_ok hok
    | ret r => exact okq_ok hok

theorem forRange_okq {σ ρ : Type} (P : Nat → σ → Prop) (Q : σ → Prop) (R : ρ → Prop)
    (body : UInt64 → σ → Rust.Out (Rust.Ctl σ ρ)) {lo hi : UInt64} {s : σ} (hle : lo.toNat ≤ hi.toNat)
    (hstep : ∀ (i : UInt64) (s : σ), i.toNat < hi.toNat → P i.toNat s → OkQ (body i s) (CtlOk P Q R (i.toNat + 1)))
    (hP : P lo.toNat s) : OkQ (Rust.forRange lo hi s body) (CtlOk P Q R hi.toNat) :=
  forN_okq P Q R body hi.toNat hi.toBitVec.isLt hstep (hi.toNat - lo.toNat) lo s (by omega) hP

/-! ## Counting the ASID bitmap's bits -/

def b2 (x : Bool) : Nat := if x = true then 1 else 0

theorem cntBits_succ (f : Nat → Bool) (n : Nat) : cntBits f (n + 1) = cntBits f n + b2 (f n) := rfl

/-- Changing one bit changes the count by the difference. -/
theorem cnt_upd {f g : Nat → Bool} {id : Nat} {b : Bool} (hg : ∀ m, g m = if m = id then b else f m) :
    ∀ n, cntBits g n + (if id < n then b2 (f id) else 0) = cntBits f n + (if id < n then b2 b else 0) := by
  intro n
  induction n with
  | zero =>
    have h0 : ¬id < 0 := fun h => by omega
    rw [if_neg h0, if_neg h0]
    rfl
  | succ n ih =>
    rw [cntBits_succ, cntBits_succ, hg n]
    by_cases e : n = id
    · subst e
      have h1 : ¬n < n := fun h => by omega
      have h2 : n < n + 1 := by omega
      rw [if_pos rfl]
      rw [if_neg h1, if_neg h1] at ih
      rw [if_pos h2, if_pos h2]
      omega
    · rw [if_neg e]
      by_cases hl : id < n
      · rw [if_pos hl, if_pos hl] at ih
        have h2 : id < n + 1 := by omega
        rw [if_pos h2, if_pos h2]
        omega
      · rw [if_neg hl, if_neg hl] at ih
        have hl' : ¬id < n + 1 := fun h => by omega
        rw [if_neg hl', if_neg hl']
        omega

theorem cnt_set {a : Asids} {id : Nat} (hid : id < 256) (hb : asidBit a id = false) :
    cntBits (asidBit { a with used := setBit a.used id true }) 256 = cntBits (asidBit a) 256 + 1 := by
  have h := cnt_upd (f := asidBit a) (g := asidBit { a with used := setBit a.used id true }) (id := id) (b := true)
    (fun m => asidBit_setBit a id true m) 256
  rw [if_pos hid, if_pos hid, hb] at h
  exact h

theorem cnt_clear {a : Asids} {id : Nat} (hid : id < 256) (hb : asidBit a id = true) :
    cntBits (asidBit { a with used := setBit a.used id false }) 256 + 1 = cntBits (asidBit a) 256 := by
  have h := cnt_upd (f := asidBit a) (g := asidBit { a with used := setBit a.used id false }) (id := id) (b := false)
    (fun m => asidBit_setBit a id false m) 256
  rw [if_pos hid, if_pos hid, hb] at h
  exact h

/-- `asid_alloc` keeps the counters: one bit more set, `free` one less,
`next` the ASID plus one. -/
theorem asidCtr_alloc {c : Ctx} {a : Asids} {id : Nat} {fr nx : UInt64} (h : AsidCtr c a) (hid : id < 256)
    (hb : asidBit a id = false) (hfr : fr = a.free - 1) (hf0 : a.free.toNat ≠ 0) (hnx : nx.toNat = id + 1) :
    AsidCtr c { a with used := setBit a.used id true, free := fr, next := nx } := by
  rcases h with h | ⟨h1, _⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, ?_⟩
    · have e : cntBits (asidBit { a with used := setBit a.used id true, free := fr, next := nx }) 256 =
          cntBits (asidBit { a with used := setBit a.used id true }) 256 := rfl
      show fr.toNat + _ = 256
      rw [e, cnt_set hid hb, hfr, Frame.u64_sub (show (1 : UInt64).toNat ≤ a.free.toNat by show 1 ≤ _; omega)]
      show a.free.toNat - 1 + _ = 256
      omega
    · show nx.toNat ≤ 256
      omega

/-- `asid_free` of a set bit keeps them. -/
theorem asidCtr_free {c : Ctx} {a : Asids} {id : Nat} {fr : UInt64} (h : AsidCtr c a) (hid : id < 256)
    (hb : c.ov = .panic → asidBit a id = true) (hfr : c.ov = .panic → fr = a.free + 1) :
    AsidCtr c { a with used := setBit a.used id false, free := fr } := by
  cases hov : c.ov with
  | wrap => exact Or.inl hov
  | panic =>
    rcases h with h | ⟨h1, h2⟩
    · rw [hov] at h
      cases h
    · refine Or.inr ⟨?_, h2⟩
      have hc := cnt_clear hid (hb hov)
      have e : cntBits (asidBit { a with used := setBit a.used id false, free := fr }) 256 =
          cntBits (asidBit { a with used := setBit a.used id false }) 256 := rfl
      show fr.toNat + _ = 256
      rw [e, hfr hov, Frame.u64_add (show a.free.toNat + (1 : UInt64).toNat < 2 ^ 64 by show _ + 1 < _; omega)]
      show a.free.toNat + 1 + _ = 256
      omega

/-- In debug builds, `free` is below 256 while a bit is set. -/
theorem asidCtr_free_lt {c : Ctx} {a : Asids} {id : Nat} (h : AsidCtr c a) (hid : id < 256) (hov : c.ov = .panic)
    (hb : asidBit a id = true) : a.free.toNat < 256 := by
  rcases h with h | ⟨h1, _⟩
  · rw [hov] at h
    cases h
  · have hc := cnt_clear hid hb
    omega

/-! ## `asid_alloc` and `asid_free` return -/

/-- `asid_alloc` returns; when it finds an ASID, `free` went down by one
and `next` is the ASID plus one. -/
theorem asid_alloc_okq {c : Ctx} {st : St} (ha : AsidCtr c st.ASIDS) :
    OkQ (asid_alloc c st) (fun r => (r.1 = Option.none → r.2 = st) ∧
      ∀ x, r.1 = Option.some x → st.ASIDS.free.toNat ≠ 0 ∧ r.2.ASIDS.free = st.ASIDS.free - 1 ∧
        r.2.ASIDS.next.toNat = x.toNat + 1) := by
  unfold asid_alloc
  by_cases h0 : decide (st.ASIDS.free = (0 : UInt64)) = true
  · rw [if_pos h0]
    exact okq_ok ⟨fun _ => rfl, fun x hx => by cases hx⟩
  rw [if_neg h0]
  have hf0 : st.ASIDS.free.toNat ≠ 0 := fun e => h0 (decide_eq_true (UInt64.eq_of_toNat_eq e))
  let R : (Option UInt8) × St → Prop := fun r => ∃ id : UInt64, id.toNat < 256 ∧ r.1 = Option.some (Rust.u64ToU8 id) ∧
    r.2.ASIDS.free = st.ASIDS.free - 1 ∧ r.2.ASIDS.next = id + 1
  refine okq_bind (Q := CtlOk (fun _ s' => s' = (st.ASIDS, st)) (fun _ => False) R (256 : UInt64).toNat)
    (forRange_okq _ _ _ _ (by decide) (fun i s hi hP => ?_) rfl) (fun c1 _ hc1 => ?_)
  · subst hP
    have hi' : i.toNat < 256 := hi
    refine okq_bind (okq_add (ov := c.ov) (a := st.ASIDS.next) (b := i) ?_) (fun t _ ht => ?_)
    · rcases ha with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr (by show _ < 2 ^ 64; omega)
    have hid64 : (t % (256 : UInt64)).toNat < 256 := by
      rw [UInt64.toNat_mod]
      exact Nat.mod_lt _ (by decide)
    have hw4 : ((t % (256 : UInt64)) / (64 : UInt64)).toNat < (4 : UInt64).toNat := by
      rw [UInt64.toNat_div]
      show (t % (256 : UInt64)).toNat / 64 < 4
      omega
    have hb64 : ((t % (256 : UInt64)) % (64 : UInt64)).toNat < 64 := by
      rw [UInt64.toNat_mod]
      exact Nat.mod_lt _ (by decide)
    refine okq_bind (Q := fun _ => True) ?_ (fun t5 _ _ => ?_)
    · refine okq_ite (fun _ => ?_) (fun _ => okq_ok True.intro)
      exact okq_bind (⟨_, Rust.index_ok _ hw4, True.intro⟩ : OkQ _ (fun _ => True))
        (fun _ _ _ => okq_bind (okq_shl hb64) (fun _ _ _ => okq_ok True.intro))
    refine okq_ite (fun _ => ?_) (fun _ => okq_ok rfl)
    refine okq_bind (okq_shl hb64) (fun _ _ _ => ?_)
    refine okq_bind (⟨_, Rust.index_ok _ hw4, True.intro⟩ : OkQ _ (fun _ => True)) (fun _ _ _ => ?_)
    refine okq_bind (⟨_, Rust.update_ok _ _ hw4, True.intro⟩ : OkQ _ (fun _ => True)) (fun _ _ _ => ?_)
    refine okq_bind (okq_sub (Or.inr (show (1 : UInt64).toNat ≤ st.ASIDS.free.toNat by show 1 ≤ _; omega)))
      (fun t8 _ ht8 => ?_)
    refine okq_bind (okq_add (Or.inr (show (t % (256 : UInt64)).toNat + (1 : UInt64).toNat < UInt64.size by
      show _ + 1 < 2 ^ 64; omega))) (fun t9 _ ht9 => ?_)
    exact okq_ok ⟨t % (256 : UInt64), hid64, rfl, ht8, ht9⟩
  · cases c1 with
    | next s1 =>
      have hs1 : s1 = (st.ASIDS, st) := hc1
      subst hs1
      exact okq_ok ⟨fun _ => rfl, fun x hx => by cases hx⟩
    | brk s1 => exact hc1.elim
    | ret r =>
      obtain ⟨id, hid, h1, h2, h3⟩ := hc1
      refine okq_ok ⟨fun hn => by rw [h1] at hn; cases hn, fun x hx => ?_⟩
      rw [h1] at hx
      have ex : Rust.u64ToU8 id = x := by cases hx; rfl
      have hx' : x.toNat = id.toNat := by rw [← ex]; exact u64ToU8_toNat hid
      refine ⟨hf0, h2, ?_⟩
      rw [h3, hx', Frame.u64_add (show id.toNat + (1 : UInt64).toNat < 2 ^ 64 by show _ + 1 < _; omega)]
      rfl

theorem asid_alloc_total {c : Ctx} {st : St} (ha : AsidCtr c st.ASIDS) : ∃ r, asid_alloc c st = .ok r := by
  obtain ⟨r, h, _⟩ := asid_alloc_okq ha
  exact ⟨r, h⟩

/-- `asid_free(id)` returns if, in debug builds, `id`'s bit is set (its
`debug_assert!`) and the counter has room; `free` goes up by one. -/
theorem asid_free_okq {c : Ctx} {id : UInt8} {st : St} (hb : c.ov = .panic → asidBit st.ASIDS id.toNat = true)
    (hf : c.ov = .panic → st.ASIDS.free.toNat + 1 < 2 ^ 64) :
    OkQ (asid_free c id st) (fun r => (c.ov = .panic → r.2.ASIDS.free = st.ASIDS.free + 1) ∧
      r.2.POOL = st.POOL ∧ r.2.mem = st.mem) := by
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
  have hid : (Rust.u8ToU64 id).toNat = id.toNat := u8ToU64_toNat id
  unfold asid_free
  unfold tlb_flush_asid
  rw [Rust.bind_ok]
  cases hov : c.ov with
  | wrap =>
    refine okq_bind (okq_shl hb64) (fun _ _ _ => ?_)
    refine okq_bind (⟨_, Rust.index_ok _ hw4, True.intro⟩ : OkQ _ (fun _ => True)) (fun _ _ _ => ?_)
    refine okq_bind (⟨_, Rust.update_ok _ _ hw4, True.intro⟩ : OkQ _ (fun _ => True)) (fun _ _ _ => ?_)
    refine okq_bind (okq_add (ov := .wrap) (Or.inl rfl)) (fun _ _ _ => ?_)
    exact okq_ok ⟨fun e => by cases e, rfl, rfl⟩
  | panic =>
    refine okq_bind (⟨_, Rust.index_ok _ hw4, rfl⟩ : OkQ _ (fun v => v = st.ASIDS.used ((Rust.u8ToU64 id) / (64 : UInt64)).toNat))
      (fun t4 _ ht4 => ?_)
    refine okq_bind (okq_shl hb64) (fun t5 _ ht5 => ?_)
    subst ht4
    subst ht5
    have hm : ((1 : UInt64) <<< ((Rust.u8ToU64 id) % (64 : UInt64))).toNat = 2 ^ (id.toNat % 64) := by
      rw [one_shl_toNat hb64, UInt64.toNat_mod, hid]
      rfl
    have hbit := FrameBits.and_two_pow_ne_zero (st.ASIDS.used ((Rust.u8ToU64 id) / (64 : UInt64)).toNat) _ _ hm
    have hset : decide ((st.ASIDS.used ((Rust.u8ToU64 id) / (64 : UInt64)).toNat &&&
        ((1 : UInt64) <<< ((Rust.u8ToU64 id) % (64 : UInt64)))) ≠ (0 : UInt64)) = true := by
      rw [hbit, UInt64.toNat_div, hid]
      exact hb hov
    rw [if_pos hset]
    refine okq_bind (okq_shl hb64) (fun _ _ _ => ?_)
    refine okq_bind (⟨_, Rust.index_ok _ hw4, True.intro⟩ : OkQ _ (fun _ => True)) (fun _ _ _ => ?_)
    refine okq_bind (⟨_, Rust.update_ok _ _ hw4, True.intro⟩ : OkQ _ (fun _ => True)) (fun _ _ _ => ?_)
    refine okq_bind (okq_add (ov := .panic) (Or.inr (show st.ASIDS.free.toNat + (1 : UInt64).toNat < UInt64.size from
      hf hov))) (fun t3 _ ht3 => ?_)
    exact okq_ok ⟨fun _ => ht3, rfl, rfl⟩

/-- `asid_free` of a set bit returns and keeps the counters. -/
theorem asid_free_ctr {c : Ctx} {id : UInt8} {st : St} (ha : AsidCtr c st.ASIDS)
    (hb : c.ov = .panic → asidBit st.ASIDS id.toNat = true) :
    OkQ (asid_free c id st) (fun r => AsidCtr c r.2.ASIDS ∧ r.2.POOL = st.POOL ∧ r.2.mem = st.mem) := by
  have hlt := id.toNat_lt
  have hs : UInt8.size = 256 := rfl
  rw [hs] at hlt
  have hf : c.ov = .panic → st.ASIDS.free.toNat + 1 < 2 ^ 64 := fun hov => by
    have := asidCtr_free_lt ha hlt hov (hb hov)
    omega
  obtain ⟨r, h, h1, h2, h3⟩ := asid_free_okq hb hf
  obtain ⟨u, st'⟩ := r
  obtain ⟨fr, e, _⟩ := asid_free_spec h
  refine ⟨_, h, ?_, h2, h3⟩
  show AsidCtr c st'.ASIDS
  rw [e]
  refine asidCtr_free ha hlt hb (fun hov => ?_)
  have := h1 hov
  rw [e] at this
  exact this

theorem asid_free_total {c : Ctx} {id : UInt8} {st : St} (ha : AsidCtr c st.ASIDS)
    (hb : c.ov = .panic → asidBit st.ASIDS id.toNat = true) : ∃ r, asid_free c id st = .ok r := by
  obtain ⟨r, h, _⟩ := asid_free_ctr ha hb
  exact ⟨r, h⟩

/-! ## The allocator's calls, returning -/

/-- What `new` and `drop` keep: the free list, the pool's invariant and
the ASID counters. -/
def Kept3 (c : Ctx) (st : St) : Prop :=
  Frame.FreeList c.frame st.POOL st.mem ∧ Frame.PoolInv c.frame st.POOL ∧ AsidCtr c st.ASIDS

theorem alloc_okq {c : Frame.Ctx} (hc : Frame.CtxOk c) {fs : Frame.St} (hp : Frame.PoolInv c fs.POOL)
    (hf : Frame.FreeList c fs.POOL fs.mem) :
    OkQ (Frame.alloc_frame c fs) (fun r => Frame.FreeList c r.2.POOL r.2.mem ∧ Frame.PoolInv c r.2.POOL ∧
      (∀ b, Frame.Live c fs.POOL b → Frame.Live c r.2.POOL b) ∧
      ∀ a, r.1 = Option.some a → Frame.Live c r.2.POOL a.toNat ∧ a.toNat % 4096 = 0 ∧ a.toNat ≠ 0 ∧ a.toNat < 2 ^ 48) := by
  obtain ⟨r, h⟩ := Frame.alloc_frame_total hc hp hf
  obtain ⟨o, fs'⟩ := r
  obtain ⟨hp', hlv⟩ := alloc_keeps hc hp h
  refine ⟨_, h, Frame.freeList_alloc hc hp hf h, hp', hlv, fun a ha => ?_⟩
  have ha' : o = Option.some a := ha
  subst ha'
  obtain ⟨hfr, hpost⟩ := Frame.alloc_frame_some hc hp h
  have hl := Frame.AllocPost.live hp hfr hpost
  have hram := Frame.PoolInv.inPool_inRam hp hfr.1
  have hlt := hc.lt
  exact ⟨hl, hfr.1.1, (Frame.HandedOut.addr hp' hl.1).1, by have := hram.2.2; omega⟩

theorem free_okq {c : Frame.Ctx} (hc : Frame.CtxOk c) {fs : Frame.St} {a : UInt64} (hp : Frame.PoolInv c fs.POOL)
    (hf : Frame.FreeList c fs.POOL fs.mem) (hl : Frame.Live c fs.POOL a.toNat) :
    OkQ (Frame.free_frame c a fs) (fun r => Frame.FreeList c r.2.POOL r.2.mem ∧ Frame.PoolInv c r.2.POOL ∧
      (∀ b, Frame.Live c fs.POOL b → b ≠ a.toNat → Frame.Live c r.2.POOL b) ∧
      (∀ x, x < a.toNat ∨ a.toNat + 8 ≤ x → r.2.mem x = fs.mem x)) := by
  obtain ⟨fs', h⟩ := Frame.free_frame_total hc hp hf hl
  obtain ⟨fpost, fmem, _⟩ := free_frame_spec hc hp h
  exact ⟨_, h, Frame.freeList_free hc hp hf h, Frame.FreePost.inv hp fpost,
    fun b hb hne => Frame.FreePost.live_other hp fpost hb hne, fmem⟩

/-! ## `AddressSpace::new` -/

theorem asidBit_alloc (a : Asids) (x : Nat) (fr nx : UInt64) :
    asidBit { a with used := setBit a.used x true, free := fr, next := nx } x = true := by
  have e : asidBit { a with used := setBit a.used x true, free := fr, next := nx } x =
      asidBit { a with used := setBit a.used x true } x := rfl
  rw [e, asidBit_setBit, if_pos rfl]

/-- **`AddressSpace::new` returns** from a `RelF` state, and keeps the
free list, the pool's invariant and the ASID counters, on every path. -/
theorem new_okq {c : Ctx} (hc : Frame.CtxOk c.frame) (hb : c.BOOT_L1.toNat ≠ 0) {σ : Sys} {st : St} {s : State}
    (hr : RelF c σ st s) : OkQ (AddressSpace.new c st) (fun r => Kept3 c r.2) := by
  have hboot := hr.rel.boot
  have hk1 := hr.rel.good.inv.kernel.l1f_lt
  unfold AddressSpace.new
  refine okq_bind (asid_alloc_okq hr.asid) (fun t ht hq => ?_)
  obtain ⟨o, st1⟩ := t
  cases o with
  | none =>
    have e : st1 = st := hq.1 rfl
    refine okq_ok ?_
    show Kept3 c st1
    rw [e]
    exact ⟨hr.flist, hr.rel.pool, hr.asid⟩
  | some x =>
    obtain ⟨fr, nx, est1, _, hx256, hclear⟩ := asid_alloc_some ht
    obtain ⟨hf0, hfr, hnx⟩ := hq.2 x rfl
    have hA1 : AsidCtr c st1.ASIDS := by
      rw [est1]
      rw [est1] at hfr hnx
      exact asidCtr_alloc hr.asid hx256 hclear hfr hf0 hnx
    have hbit1 : asidBit st1.ASIDS x.toNat = true := by
      rw [est1]
      exact asidBit_alloc _ _ _ _
    have hp1 : st1.POOL = st.POOL := by rw [est1]
    have hm1 : st1.mem = st.mem := by rw [est1]
    have hpi1 : Frame.PoolInv c.frame st1.POOL := by rw [hp1]; exact hr.rel.pool
    have hfl1 : Frame.FreeList c.frame st1.POOL st1.mem := by rw [hp1, hm1]; exact hr.flist
    refine okq_bind (alloc_okq hc (fs := { POOL := st1.POOL, mem := st1.mem }) hpi1 hfl1) (fun t1 _ hq1 => ?_)
    obtain ⟨hfl2, hpi2, _, hnew1⟩ := hq1
    obtain ⟨o1, fs1⟩ := t1
    cases o1 with
    | none =>
      refine okq_bind (asid_free_ctr (st := { st1 with POOL := fs1.POOL, mem := fs1.mem }) hA1 (fun _ => hbit1))
        (fun t10 _ hq10 => okq_ok ?_)
      obtain ⟨ha10, hp10, hm10⟩ := hq10
      show Kept3 c t10.2
      refine ⟨?_, ?_, ha10⟩
      · rw [hp10, hm10]
        exact hfl2
      · rw [hp10]
        exact hpi2
    | some l1 =>
      obtain ⟨hl1, hl1a, hl10, hl1lt⟩ := hnew1 l1 rfl
      refine okq_bind (alloc_okq hc (fs := { POOL := fs1.POOL, mem := fs1.mem }) hpi2 hfl2) (fun t2 _ hq2 => ?_)
      obtain ⟨hfl3, hpi3, hkeep3, hnew2⟩ := hq2
      obtain ⟨o2, fs2⟩ := t2
      have hl1' : Frame.Live c.frame fs2.POOL l1.toNat := hkeep3 _ hl1
      cases o2 with
      | none =>
        refine okq_bind (free_okq hc (fs := { POOL := fs2.POOL, mem := fs2.mem }) hpi3 hfl3 hl1') (fun t8 _ hq8 => ?_)
        obtain ⟨hfl8, hpi8, _, _⟩ := hq8
        refine okq_bind (asid_free_ctr (st := { { { st1 with POOL := fs1.POOL, mem := fs1.mem } with POOL := fs2.POOL,
          mem := fs2.mem } with POOL := t8.2.POOL, mem := t8.2.mem }) hA1 (fun _ => hbit1)) (fun t9 _ hq9 => okq_ok ?_)
        obtain ⟨ha9, hp9, hm9⟩ := hq9
        show Kept3 c t9.2
        refine ⟨?_, ?_, ha9⟩
        · rw [hp9, hm9]
          exact hfl8
        · rw [hp9]
          exact hpi8
      | some l2 =>
        have hl1t : Frame.Live c.frame fs2.POOL (l1.toNat / 4096 * 4096) := by
          have e : l1.toNat / 4096 * 4096 = l1.toNat := by omega
          rw [e]
          exact hl1'
        have hbl : c.BOOT_L1.toNat < 2 ^ 48 := by rw [hboot]; omega
        have hba : c.BOOT_L1.toNat % 8 = 0 := by rw [hboot]; omega
        refine okq_bind (forRange_okq (P := fun _ (s : St) => s.POOL = fs2.POOL ∧ s.ASIDS = st1.ASIDS ∧
            Frame.FreeList c.frame fs2.POOL s.mem) (Q := fun _ => False) (R := fun _ => False) _ (lo := 0) (hi := 512)
            (s := { { st1 with POOL := fs1.POOL, mem := fs1.mem } with POOL := fs2.POOL, mem := fs2.mem }) (by decide)
            (fun i s0 hi hP => ?_) ⟨rfl, rfl, hfl3⟩) (fun t7 _ h7 => ?_)
        · have hi' : i.toNat < 512 := hi
          obtain ⟨hP1, hP2, hP3⟩ := hP
          refine okq_ite (fun _ => ?_) (fun _ => ?_)
          · refine okq_bind (okq_ptrAdd (p := l1) (n := i) (by omega) (by show _ < 2 ^ 64; omega)) (fun t3 _ ht3 => ?_)
            refine okq_bind (okq_ex (Frame.writeUsize_some s0.mem ((l2 ||| (VALID_TABLE c)) ||| (PXN_TABLE c))
              (a := t3) (by omega) (by omega))) (fun m hm _ => okq_ok ?_)
            exact ⟨hP1, hP2, freeList_writeLive hpi3 hP3 hl1t hm (by omega)⟩
          · refine okq_bind (okq_ptrAdd (p := c.BOOT_L1) (n := i) (by omega) (by show _ < 2 ^ 64; omega))
              (fun t4 _ ht4 => ?_)
            refine okq_bind (okq_ex (Frame.readUsize_some s0.mem (a := t4) (by omega) (by omega))) (fun t5 _ _ => ?_)
            refine okq_bind (okq_ptrAdd (p := l1) (n := i) (by omega) (by show _ < 2 ^ 64; omega)) (fun t6 _ ht6 => ?_)
            refine okq_bind (okq_ex (Frame.writeUsize_some s0.mem t5 (a := t6) (by omega) (by omega)))
              (fun m hm _ => okq_ok ?_)
            exact ⟨hP1, hP2, freeList_writeLive hpi3 hP3 hl1t hm (by omega)⟩
        · cases t7 with
          | next s1 =>
            obtain ⟨h1, h2, h3⟩ := h7
            refine okq_ok ?_
            show Kept3 c { s1 with asm := s1.asm ++ _ }
            refine ⟨?_, ?_, ?_⟩
            · show Frame.FreeList c.frame s1.POOL s1.mem
              rw [h1]
              exact h3
            · show Frame.PoolInv c.frame s1.POOL
              rw [h1]
              exact hpi3
            · show AsidCtr c s1.ASIDS
              rw [h2]
              exact hA1
          | brk _ => exact h7.elim
          | ret _ => exact h7.elim

theorem okq_eq {α : Type} {x : Rust.Out α} {P : α → Prop} {a : α} (h : OkQ x P) (hx : x = .ok a) : P a := by
  obtain ⟨b, hb, hp⟩ := h
  rw [hb] at hx
  rw [← Rust.ok_inj hx]
  exact hp

theorem new_total {c : Ctx} (hc : Frame.CtxOk c.frame) (hb : c.BOOT_L1.toNat ≠ 0) {σ : Sys} {st : St} {s : State}
    (hr : RelF c σ st s) : ∃ x, AddressSpace.new c st = .ok x := by
  obtain ⟨x, h, _⟩ := new_okq hc hb hr
  exact ⟨x, h⟩

theorem new_keeps {c : Ctx} (hc : Frame.CtxOk c.frame) (hb : c.BOOT_L1.toNat ≠ 0) {σ : Sys} {st st' : St} {s : State}
    {r : Rust.Result AddressSpace VmError} (hr : RelF c σ st s) (h : AddressSpace.new c st = .ok (r, st')) :
    Frame.FreeList c.frame st'.POOL st'.mem ∧ Frame.PoolInv c.frame st'.POOL ∧ AsidCtr c st'.ASIDS :=
  okq_eq (new_okq hc hb hr) h

/-- With `new_refines` for the model's side: `RelF` after `new`. -/
theorem new_relF {c : Ctx} (hc : Frame.CtxOk c.frame) (hb : c.BOOT_L1.toNat ≠ 0) {σ σ' : Sys} {st st' : St}
    {s s' : State} {r : Rust.Result AddressSpace VmError} (hr : RelF c σ st s) (h : AddressSpace.new c st = .ok (r, st'))
    (hr' : Rel c σ' st' s') : RelF c σ' st' s' := by
  obtain ⟨hf, _, ha⟩ := new_keeps hc hb hr h
  exact ⟨hr', hf, ha⟩

/-! ## `Drop for AddressSpace` -/

/-- What holds while `drop` frees frames: the ASIDs are untouched, the
pool's invariant and the free list hold, memory differs from the
machine's `s.mem` only in frames `Chg`, and every frame of `p` not in
`Done` is still allocated. -/
def DT (c : Ctx) (σ : Sys) (p : Nat) (s : State) (st : St) (Chg Done : Nat → Prop) (cur : St) : Prop :=
  cur.ASIDS = st.ASIDS ∧ Frame.PoolInv c.frame cur.POOL ∧ Frame.FreeList c.frame cur.POOL cur.mem ∧
  (∀ y : BitVec 64, ¬Chg (y.toNat / 4096) → armMem cur.mem y = s.mem y) ∧
  (∀ x, (σ.owner x).belongs p = true → ¬Done x → Frame.Live c.frame cur.POOL (x * 4096))

theorem dt_mono {c : Ctx} {σ : Sys} {p : Nat} {s : State} {st cur : St} {Chg Chg' Done Done' : Nat → Prop}
    (h : DT c σ p s st Chg Done cur) (hc : ∀ x, Chg x → Chg' x) (hd : ∀ x, Done x → Done' x) :
    DT c σ p s st Chg' Done' cur := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, fun y hy => h4 y (fun e => hy (hc _ e)), fun x hx hn => h5 x hx (fun e => hn (hd x e))⟩

/-- One `free_frame` of a frame of `p` not freed yet returns, and the
invariant holds with the frame done. -/
theorem dt_free {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {p : Nat} {s : State} {st cur : St}
    {Chg Done : Nat → Prop} {pa : UInt64} {f : Nat} (hI : DT c σ p s st Chg Done cur) (hpa : pa.toNat = f * 4096)
    (hx : (σ.owner f).belongs p = true) (hnd : ¬Done f) (hchg : Chg f) :
    OkQ (Frame.free_frame c.frame pa ({ POOL := cur.POOL, mem := cur.mem } : Frame.St))
      (fun r => DT c σ p s st Chg (fun y => Done y ∨ y = f) { cur with POOL := r.2.POOL, mem := r.2.mem }) := by
  obtain ⟨hA, hp, hf, hm, hl⟩ := hI
  have hlf : Frame.Live c.frame cur.POOL pa.toNat := by rw [hpa]; exact hl f hx hnd
  refine okq_mono (free_okq hc (fs := { POOL := cur.POOL, mem := cur.mem }) hp hf hlf) (fun r hr => ?_)
  obtain ⟨hf', hp', hlv, hmem⟩ := hr
  refine ⟨hA, hp', hf', fun y hy => ?_, fun x hx' hn => ?_⟩
  · have hne : y.toNat / 4096 ≠ f := fun e => hy (by rw [e]; exact hchg)
    show armMem r.2.mem y = s.mem y
    rw [← hm y hy]
    unfold armMem
    rw [hmem y.toNat (by rw [hpa]; exact outside_frame hne)]
  · have hxf : x ≠ f := fun e => hn (Or.inr e)
    refine hlv _ (hl x hx' (fun e => hn (Or.inl e))) ?_
    rw [hpa]
    omega

theorem not_doneAt_l3 {σ : Sys} {p : Nat} {P : Proc} {i t : Nat} (ok : ProcOk σ p P) (ht : σ.owner t = .l3 p i) (k : Nat) :
    ¬DoneIn P i k t := by
  intro h
  rcases h with ⟨j, hj, h | ⟨k', r, h⟩⟩ | ⟨k', r, _, h⟩
  · rw [ok.l3_own _ _ h] at ht
    injection ht with _ e
    omega
  · rw [ok.page_own _ _ _ _ h] at ht
    cases ht
  · rw [ok.page_own _ _ _ _ h] at ht
    cases ht

theorem not_doneAt_tbl {σ : Sys} {p : Nat} {P : Proc} {i t : Nat} (ok : ProcOk σ p P)
    (ht : ∀ j, σ.owner t ≠ .l3 p j) (hu : σ.owner t ≠ .user p) : ¬DoneAt P i t := by
  intro h
  obtain ⟨j, _, h | ⟨k', r, h⟩⟩ := h
  · exact ht j (ok.l3_own _ _ h)
  · exact hu (ok.page_own _ _ _ _ h)

/-- **`Drop for AddressSpace` returns** for a live handle from a `RelF`
state, and keeps the free list, the pool's invariant and the ASID
counters. -/
theorem drop_okq {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st : St} {s : State} {self : AddressSpace}
    {p : Nat} {P : Proc} (hr : RelF c σ st s) (hh : Handle σ p P self) :
    OkQ (AddressSpace.drop c self st) (fun r => Kept3 c r.2.2) := by
  have hi := hr.rel.good.inv
  have ok := hi.procs p P hh.live
  have hsm := hr.rel.good.smem p P hh.live
  have hsm' : SpaceMem (armMem st.mem) σ.K P.l1 P.l2 P.l3 P.pages := by
    rw [← hr.rel.mem]
    exact hsm
  have hl2L : Frame.Live c.frame st.POOL (P.l2 * 4096) := hr.rel.live P.l2 p (by rw [ok.l2_own]; exact belongs_self_l2 p)
  have hl20 := (Frame.HandedOut.addr hr.rel.pool hl2L.1).1
  have hl2lt := ok.l2_lt
  unfold AddressSpace.drop
  rw [show tlb_flush_asid c self.asid st = .ok ((), { st with asm := st.asm ++ flushAsidIns self.asid }) from rfl,
    Rust.bind_ok]
  obtain ⟨x2, hx2⟩ := l2_ok (st := { st with asm := st.asm ++ flushAsidIns self.asid }) hh.l1 ok.l1_lt
  refine okq_bind ⟨x2, hx2, True.intro⟩ (fun t1 ht1 _ => ?_)
  obtain ⟨l2v, st2⟩ := t1
  obtain ⟨hst2, hl2v⟩ := l2_spec (st := { st with asm := st.asm ++ flushAsidIns self.asid }) hsm' hh.l1 ok.l2_lt ht1
  subst hst2
  have hP0 : DT c σ p s st (ChgAt σ p 0) (DoneAt P 0) { st with asm := st.asm ++ flushAsidIns self.asid } :=
    ⟨rfl, hr.rel.pool, hr.flist, fun y _ => by rw [hr.rel.mem],
      fun x hx _ => hr.rel.live x p hx⟩
  refine okq_bind (forRange_okq (P := fun i cur => DT c σ p s st (ChgAt σ p i) (DoneAt P i) cur)
      (Q := fun _ => False) (R := fun _ => False) _ (lo := 0) (hi := 512)
      (s := { st with asm := st.asm ++ flushAsidIns self.asid }) (by decide) (fun i s0 hi0 hP => ?_) hP0)
    (fun c13 _ hc13 => ?_)
  · have hi0' : i.toNat < 512 := hi0
    refine okq_bind (okq_ptrAdd (p := l2v) (n := i) (by omega) (by rw [hl2v]; show _ < 2 ^ 64; omega)) (fun a _ ha => ?_)
    have ha' : a.toNat = P.l2 * 4096 + i.toNat * 8 := by rw [ha, hl2v]; omega
    refine okq_bind (okq_ex (Frame.readUsize_some s0.mem (a := a) (by omega) (by omega))) (fun v hv _ => ?_)
    have hnc : ¬ChgAt σ p i.toNat P.l2 := fun hc' => by
      rcases hc' with e | ⟨j', _, e⟩
      · rw [ok.l2_own] at e
        cases e
      · rw [ok.l2_own] at e
        cases e
    have hd := (readUsize_desc hv).1
    rw [ha', readDesc_frame s.mem (armMem s0.mem) ok.l2_lt hi0 (fun y hy => hP.2.2.2.1 y (by rw [hy]; exact hnc)),
      hsm.l2 _ hi0] at hd
    have hvn := toNat_of_bv hd
    cases hj : P.l3 i.toNat with
    | none =>
      rw [hj] at hvn
      have hv0 : v = 0 := u64_eq hvn
      subst hv0
      rw [if_pos (decide_eq_true zero_and_one)]
      refine okq_ok (dt_mono hP (fun x hx => ?_) (fun x hx => ?_))
      · rcases hx with e | ⟨j', hj', e⟩
        · exact Or.inl e
        · exact Or.inr ⟨j', by omega, e⟩
      · obtain ⟨j', hj', hx⟩ := hx
        exact ⟨j', by omega, hx⟩
    | some t =>
      have ht36 := ok.l3_lt _ _ hj
      have hto := ok.l3_own _ _ hj
      rw [hj, l2DescOf_some, l3TableDesc_toNat ht36] at hvn
      have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
        have e2 := congrArg UInt64.toNat e
        rw [valid_val hvn (by decide)] at e2
        cases e2
      rw [decide_eq_false hne, if_neg (fun e => by cases e)]
      refine okq_bind (⟨_, rfl, table_val hvn (by decide) ht36⟩ : OkQ (table c v) (fun tb => tb.toNat = t * 4096))
        (fun tb _ htb => ?_)
      have hnct : ¬ChgAt σ p i.toNat t := fun hc' => by
        rcases hc' with e | ⟨j', hj', e⟩
        · rw [hto] at e
          cases e
        · rw [hto] at e
          injection e with _ e2
          omega
      have htL : Frame.Live c.frame s0.POOL (t * 4096) :=
        hP.2.2.2.2 t (by rw [hto]; exact belongs_self_l3 p _) (fun e => not_doneAt_l3 ok hto 0 (Or.inl e))
      have ht0 := (Frame.HandedOut.addr hP.2.1 htL.1).1
      refine okq_bind (forRange_okq (P := fun k cur => DT c σ p s st (ChgAt σ p i.toNat) (DoneIn P i.toNat k) cur)
          (Q := fun _ => False) (R := fun _ => False) _ (lo := 0) (hi := 512) (s := s0) (by decide)
          (fun j s1 hj1 hQ => ?_) (dt_mono hP (fun _ e => e) (fun x hx => Or.inl hx))) (fun c9 _ hc9 => ?_)
      · have hj1' : j.toNat < 512 := hj1
        refine okq_bind (okq_ptrAdd (p := tb) (n := j) (by omega) (by rw [htb]; show _ < 2 ^ 64; omega))
          (fun a1 _ ha1 => ?_)
        have ha1' : a1.toNat = t * 4096 + j.toNat * 8 := by rw [ha1, htb]; omega
        refine okq_bind (okq_ex (Frame.readUsize_some s1.mem (a := a1) (by omega) (by omega))) (fun w hw _ => ?_)
        have hd1 := (readUsize_desc hw).1
        rw [ha1', readDesc_frame s.mem (armMem s1.mem) ht36 hj1
          (fun y hy => hQ.2.2.2.1 y (by rw [hy]; exact hnct)), hsm.l3 _ _ hj _ hj1] at hd1
        have hwn := toNat_of_bv hd1
        cases hk : P.pages i.toNat j.toNat with
        | none =>
          rw [hk] at hwn
          have hw0 : w = 0 := u64_eq hwn
          subst hw0
          have hz : ¬((0 : UInt64) &&& (1 : UInt64) ≠ 0) := fun e => e zero_and_one
          rw [decide_eq_false hz, if_neg (fun e => by cases e)]
          refine okq_ok (dt_mono hQ (fun _ e => e) (fun x hx => ?_))
          rcases hx with hx | ⟨k, r, hk', hx⟩
          · exact Or.inl hx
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
          rw [if_pos (decide_eq_true hval)]
          have hown := ok.page_own _ _ _ _ hk
          have hnd : ¬DoneIn P i.toNat j.toNat f := by
            intro h
            rcases h with ⟨j', hj', h | ⟨k', r, h⟩⟩ | ⟨k', r, hk', h⟩
            · rw [ok.l3_own _ _ h] at hown
              cases hown
            · have := (ok.page_inj _ _ _ _ _ _ _ hk h).1
              omega
            · have := (ok.page_inj _ _ _ _ _ _ _ hk h).2
              omega
          refine okq_bind (dt_free hc hQ (table_val hwn' (pageLo_lt q) hf36) (by rw [hown]; exact decide_eq_true rfl)
            hnd (Or.inl hown)) (fun t7 _ hI7 => okq_ok ?_)
          refine dt_mono hI7 (fun _ e => e) (fun x hx => ?_)
          rcases hx with hx | hx
          · rcases hx with hx | ⟨k, r, hk', hx⟩
            · exact Or.inl hx
            · exact Or.inr ⟨k, r, by omega, hx⟩
          · rw [hx]
            exact Or.inr ⟨j.toNat, q, by omega, hk⟩
      · cases c9 with
        | brk _ => exact hc9.elim
        | ret _ => exact hc9.elim
        | next s2 =>
          have hI := dt_mono (Chg' := ChgAt σ p (i.toNat + 1)) hc9
            (fun x hx => by
              rcases hx with e | ⟨j', hj', e⟩
              · exact Or.inl e
              · exact Or.inr ⟨j', by omega, e⟩) (fun x hx => hx)
          refine okq_bind (dt_free hc hI htb (by rw [hto]; exact belongs_self_l3 p _) (not_doneAt_l3 ok hto 512)
            (Or.inr ⟨i.toNat, by omega, hto⟩)) (fun t8 _ hI8 => okq_ok ?_)
          refine dt_mono hI8 (fun _ e => e) (fun x hx => ?_)
          rcases hx with hx | hx
          · rcases hx with ⟨j', hj', hx⟩ | ⟨k, r, _, hx⟩
            · exact ⟨j', by omega, hx⟩
            · exact ⟨i.toNat, by omega, Or.inr ⟨k, r, hx⟩⟩
          · rw [hx]
            exact ⟨i.toNat, by omega, Or.inl hj⟩
  · cases c13 with
    | brk _ => exact hc13.elim
    | ret _ => exact hc13.elim
    | next s3 =>
      have hI3 := dt_mono (Chg' := fun x => (σ.owner x).belongs p = true) hc13
        (fun x hx => by
          rcases hx with e | ⟨j', _, e⟩
          · rw [e]
            exact decide_eq_true rfl
          · rw [e]
            exact belongs_self_l3 p j') (fun x hx => hx)
      have hl2b : (σ.owner P.l2).belongs p = true := by rw [ok.l2_own]; exact belongs_self_l2 p
      have hl1b : (σ.owner P.l1).belongs p = true := by rw [ok.l1_own]; exact belongs_self_l1 p
      refine okq_bind (dt_free hc hI3 hl2v hl2b
        (not_doneAt_tbl ok (fun j e => by rw [ok.l2_own] at e; cases e) (fun e => by rw [ok.l2_own] at e; cases e))
        hl2b) (fun t10 _ hI10 => ?_)
      have hne12 : P.l1 ≠ P.l2 := fun e => by
        have h1 := ok.l1_own
        rw [e, ok.l2_own] at h1
        cases h1
      refine okq_bind (dt_free hc hI10 hh.l1 hl1b (fun h => by
          rcases h with h | h
          · exact not_doneAt_tbl ok (fun j e => by rw [ok.l1_own] at e; cases e)
              (fun e => by rw [ok.l1_own] at e; cases e) h
          · exact hne12 h) hl1b) (fun t11 _ hI11 => ?_)
      obtain ⟨hA, hp11, hf11, _, _⟩ := hI11
      have hbit : c.ov = .panic → asidBit (({ { s3 with POOL := t10.2.POOL, mem := t10.2.mem } with POOL := t11.2.POOL,
          mem := t11.2.mem } : St)).ASIDS self.asid.toNat = true := fun _ => by
        rw [hA, hr.rel.asids _ (by rw [hh.asid]; exact ok.asid_pos) (by rw [hh.asid]; exact ok.asid_lt), hh.asid]
        exact ok.asid_used
      have hctr : AsidCtr c (({ { s3 with POOL := t10.2.POOL, mem := t10.2.mem } with POOL := t11.2.POOL,
          mem := t11.2.mem } : St)).ASIDS := by
        rw [hA]
        exact hr.asid
      refine okq_bind (asid_free_ctr hctr hbit) (fun t12 _ hq12 => okq_ok ?_)
      obtain ⟨ha12, hp12, hm12⟩ := hq12
      show Kept3 c t12.2
      refine ⟨?_, ?_, ha12⟩
      · rw [hp12, hm12]
        exact hf11
      · rw [hp12]
        exact hp11

theorem drop_total {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st : St} {s : State} {self : AddressSpace}
    {p : Nat} {P : Proc} (hr : RelF c σ st s) (hh : Handle σ p P self) : ∃ x, AddressSpace.drop c self st = .ok x := by
  obtain ⟨x, h, _⟩ := drop_okq hc hr hh
  exact ⟨x, h⟩

theorem drop_keeps {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State} {self self' : AddressSpace}
    {u : Unit} {p : Nat} {P : Proc} (hr : RelF c σ st s) (hh : Handle σ p P self)
    (h : AddressSpace.drop c self st = .ok (u, self', st')) :
    Frame.FreeList c.frame st'.POOL st'.mem ∧ Frame.PoolInv c.frame st'.POOL ∧ AsidCtr c st'.ASIDS :=
  okq_eq (drop_okq hc hr hh) h

/-- With `drop_refines` for the model's side: `RelF` after `drop`. -/
theorem drop_relF {c : Ctx} (hc : Frame.CtxOk c.frame) {σ σ' : Sys} {st st' : St} {s s' : State}
    {self self' : AddressSpace} {u : Unit} {p : Nat} {P : Proc} (hr : RelF c σ st s) (hh : Handle σ p P self)
    (h : AddressSpace.drop c self st = .ok (u, self', st')) (hr' : Rel c σ' st' s') : RelF c σ' st' s' := by
  obtain ⟨hf, _, ha⟩ := drop_keeps hc hr hh h
  exact ⟨hr', hf, ha⟩

end PtOs.Mmu
