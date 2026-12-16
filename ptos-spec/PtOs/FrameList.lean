/-!
# The frame allocator's free list stays intact

`PtOs.FrameAlloc` proves what each call of the translated allocator does
to the bitmap; this file proves that the intrusive free list, whose links
live in the first word of each free frame, stays well formed over every
run, and so that `alloc_frame` never panics and the free counter never
overflows.

* `Chain m h l`: following the links in memory `m` from `h` visits the
  frames `l` and ends at `0`.
* `FreeList c p m`: the free list of the pool `p` in memory `m` is such a
  chain of distinct frames, each handed out and free in the bitmap, and
  the counter `free` is its length plus the number of frames still to be
  handed out (`(end - bump) / 4096`).
* `freeList_init`, `freeList_alloc`, `freeList_tryFree`, `freeList_free`,
  `freeList_stats`: `init` establishes it and every call keeps it.
* `freeList_mem`: so does any change of memory that leaves the frames the
  allocator considers `Free` alone (**no use after free**: the kernel
  writes no frame after giving it back). `freeList_owner`: under
  `Coupled`, a change that leaves the frames the model's ownership map has
  `free` alone is one.
* `allocOk_of`, `alloc_frame_total`: with the invariant, `alloc_frame`
  returns in both overflow modes: the head of a nonempty list is a frame
  handed out and free (so the `assert!` of `frame.rs:121` holds), and
  `free -= 1` (`frame.rs:126`, `:134`) does not underflow.
  `free_lt`, `try_free_frame_total`, `free_frame_total`: the counter stays
  below `2^48`, so `free += 1` (`frame.rs:157`) does not overflow, and
  freeing a `Live` frame returns.
* `SafeRuns`, `safeRuns_inv`, `safeRuns_alloc`, `safeRuns_free`: over any
  run from `init` (calls of the public functions, and memory writes by the
  rest of the kernel that leave `Free` frames alone), the invariant holds,
  `alloc_frame` never panics and freeing a `Live` frame never panics.
-/

import PtOs.FrameRuns

namespace PtOs.Frame

open Rust

/-! ## Distinct lists, and how long they can be -/

/-- A list without repetitions. -/
inductive Distinct : List Nat → Prop where
  | nil : Distinct []
  | cons {a : Nat} {l : List Nat} : ¬List.Mem a l → Distinct l → Distinct (a :: l)

/-- `l` without the occurrences of `v`. -/
def dropVal (v : Nat) : List Nat → List Nat
  | [] => []
  | a :: l => if a = v then dropVal v l else a :: dropVal v l

theorem dropVal_nil (v : Nat) : dropVal v [] = [] := rfl

theorem dropVal_cons (v a : Nat) (l : List Nat) : dropVal v (a :: l) = if a = v then dropVal v l else a :: dropVal v l := rfl

theorem mem_dropVal {v x : Nat} {l : List Nat} (h : List.Mem x (dropVal v l)) : List.Mem x l ∧ x ≠ v := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [dropVal_cons] at h
    by_cases e : a = v
    · rw [if_pos e] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.Mem.tail a h1, h2⟩
    · rw [if_neg e] at h
      cases h with
      | head => exact ⟨List.Mem.head l, e⟩
      | tail _ h =>
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.Mem.tail _ h1, h2⟩

theorem distinct_inv {a : Nat} {l : List Nat} (h : Distinct (a :: l)) : ¬List.Mem a l ∧ Distinct l := by
  cases h with
  | cons ha hl => exact ⟨ha, hl⟩

theorem dropVal_distinct {v : Nat} {l : List Nat} (h : Distinct l) : Distinct (dropVal v l) := by
  induction l with
  | nil => exact Distinct.nil
  | cons a l ih0 =>
    obtain ⟨ha, hl⟩ := distinct_inv h
    have ih := ih0 hl
    rw [dropVal_cons]
    by_cases e : a = v
    · rw [if_pos e]
      exact ih
    · rw [if_neg e]
      exact Distinct.cons (fun hm => ha (mem_dropVal hm).1) ih

theorem dropVal_nonmem {v : Nat} {l : List Nat} (h : ¬List.Mem v l) : dropVal v l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dropVal_cons]
    have e : ¬a = v := fun e => h (by rw [e]; exact List.Mem.head l)
    rw [if_neg e, ih (fun hm => h (List.Mem.tail a hm))]

theorem dropVal_len {v : Nat} {l : List Nat} (h : Distinct l) : l.length ≤ (dropVal v l).length + 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih0 =>
    obtain ⟨ha, hl⟩ := distinct_inv h
    have ih := ih0 hl
    rw [dropVal_cons]
    by_cases e : a = v
    · rw [if_pos e]
      have hv : ¬List.Mem v l := by rw [← e]; exact ha
      rw [dropVal_nonmem hv]
      exact Nat.le_refl _
    · rw [if_neg e]
      show l.length + 1 ≤ (dropVal v l).length + 1 + 1
      omega

/-- **Pigeonhole**: distinct numbers below `n` are at most `n`. -/
theorem distinct_len_le (n : Nat) : ∀ {l : List Nat}, Distinct l → (∀ x, List.Mem x l → x < n) → l.length ≤ n := by
  induction n with
  | zero =>
    intro l _ hb
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l =>
      have := hb a (List.Mem.head l)
      omega
  | succ n ih =>
    intro l hd hb
    have h1 := dropVal_len (v := n) hd
    have h2 := ih (dropVal_distinct (v := n) hd) (fun x hx => by
      obtain ⟨hm, hne⟩ := mem_dropVal hx
      have := hb x hm
      omega)
    omega

/-- The index of a frame of the pool. -/
def fidx (s x : Nat) : Nat := (x - s) / 4096

theorem map_cons' {s a : Nat} {l : List Nat} : (a :: l).map (fidx s) = fidx s a :: l.map (fidx s) := rfl

theorem mem_map_fidx {s y : Nat} {l : List Nat} (h : List.Mem y (l.map (fidx s))) : ∃ x, List.Mem x l ∧ y = fidx s x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [map_cons'] at h
    cases h with
    | head => exact ⟨a, List.Mem.head l, rfl⟩
    | tail _ h =>
      obtain ⟨x, hx, e⟩ := ih h
      exact ⟨x, List.Mem.tail a hx, e⟩

theorem distinct_map_fidx {s : Nat} {l : List Nat} (h : Distinct l) (hs : s % 4096 = 0) :
    (∀ x, List.Mem x l → x % 4096 = 0 ∧ s ≤ x) → Distinct (l.map (fidx s)) := by
  induction l with
  | nil => exact fun _ => Distinct.nil
  | cons a l ih0 =>
    obtain ⟨hn, hl⟩ := distinct_inv h
    have ih := ih0 hl
    intro ha
    rw [map_cons']
    refine Distinct.cons (fun hm => ?_) (ih (fun x hx => ha x (List.Mem.tail a hx)))
    obtain ⟨x, hx, e⟩ := mem_map_fidx hm
    have h1 := ha a (List.Mem.head l)
    have h2 := ha x (List.Mem.tail a hx)
    unfold fidx at e
    have exa : x = a := by omega
    rw [exa] at hx
    exact hn hx

theorem length_map_fidx {s : Nat} (l : List Nat) : (l.map (fidx s)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [map_cons']
    show (l.map (fidx s)).length + 1 = l.length + 1
    rw [ih]

/-- Distinct frames of `[s, s + 4096 n)` are at most `n`. -/
theorem frames_len_le {s n : Nat} {l : List Nat} (hd : Distinct l) (hs : s % 4096 = 0)
    (hb : ∀ x, List.Mem x l → x % 4096 = 0 ∧ s ≤ x ∧ x < s + 4096 * n) : l.length ≤ n := by
  rw [← length_map_fidx (s := s) l]
  refine distinct_len_le n (distinct_map_fidx hd hs (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩)) (fun y hy => ?_)
  obtain ⟨x, hx, e⟩ := mem_map_fidx hy
  have := hb x hx
  rw [e]
  unfold fidx
  omega

/-! ## Words in memory -/

/-- `le64` reads only the eight bytes at `A`. -/
theorem le64_congr {m m' : Rust.Mem} {A : Nat} (h : ∀ x, A ≤ x → x < A + 8 → m' x = m x) : Rust.le64 m' A = Rust.le64 m A := by
  unfold Rust.le64
  rw [h A (Nat.le_refl _) (by omega), h (A + 1) (by omega) (by omega), h (A + 2) (by omega) (by omega),
    h (A + 3) (by omega) (by omega), h (A + 4) (by omega) (by omega), h (A + 5) (by omega) (by omega),
    h (A + 6) (by omega) (by omega), h (A + 7) (by omega) (by omega)]

theorem byteOf_toNat (v : UInt64) (k : Nat) : (Rust.byteOf v k).toNat = v.toNat / 2 ^ (8 * k) % 256 := by
  unfold Rust.byteOf
  rw [UInt8.toNat_ofNat]

/-- What `writeUsize` stored is what `le64` reads back. -/
theorem le64_writeUsize {m m' : Rust.Mem} {a v : UInt64} (h : Rust.writeUsize m a v = .ok m') : Rust.le64 m' a.toNat = v := by
  unfold Rust.writeUsize at h
  by_cases h0 : a.toNat = 0
  · rw [if_pos h0] at h
    exact (Rust.ok_ne_ub h.symm).elim
  rw [if_neg h0] at h
  by_cases h8 : a.toNat % 8 = 0
  · rw [if_pos h8] at h
    have hv : v.toNat < 2 ^ 64 := u64_lt v
    have hm : ∀ x, a.toNat ≤ x → x < a.toNat + 8 → m' x = Rust.byteOf v (x - a.toNat) := by
      intro x h1 h2
      rw [← Rust.ok_inj h]
      show (if a.toNat ≤ x ∧ x < a.toNat + 8 then Rust.byteOf v (x - a.toNat) else m x) = _
      rw [if_pos (show a.toNat ≤ x ∧ x < a.toNat + 8 from ⟨h1, h2⟩)]
    obtain ⟨A, eA⟩ : ∃ A, a.toNat = A := ⟨_, rfl⟩
    rw [eA] at hm h0
    rw [eA]
    unfold Rust.le64
    rw [hm A (Nat.le_refl _) (by omega), hm (A + 1) (by omega) (by omega), hm (A + 2) (by omega) (by omega),
      hm (A + 3) (by omega) (by omega), hm (A + 4) (by omega) (by omega), hm (A + 5) (by omega) (by omega),
      hm (A + 6) (by omega) (by omega), hm (A + 7) (by omega) (by omega)]
    have s0 : A - A = 0 := by omega
    have s1 : A + 1 - A = 1 := by omega
    have s2 : A + 2 - A = 2 := by omega
    have s3 : A + 3 - A = 3 := by omega
    have s4 : A + 4 - A = 4 := by omega
    have s5 : A + 5 - A = 5 := by omega
    have s6 : A + 6 - A = 6 := by omega
    have s7 : A + 7 - A = 7 := by omega
    rw [s0, s1, s2, s3, s4, s5, s6, s7]
    apply UInt64.eq_of_toNat_eq
    rw [UInt64.toNat_ofNat, byteOf_toNat, byteOf_toNat, byteOf_toNat, byteOf_toNat, byteOf_toNat, byteOf_toNat,
      byteOf_toNat, byteOf_toNat]
    have p0 : (2 : Nat) ^ (8 * 0) = 1 := rfl
    have p1 : (2 : Nat) ^ (8 * 1) = 256 := rfl
    have p2 : (2 : Nat) ^ (8 * 2) = 65536 := rfl
    have p3 : (2 : Nat) ^ (8 * 3) = 16777216 := rfl
    have p4 : (2 : Nat) ^ (8 * 4) = 4294967296 := rfl
    have p5 : (2 : Nat) ^ (8 * 5) = 1099511627776 := rfl
    have p6 : (2 : Nat) ^ (8 * 6) = 281474976710656 := rfl
    have p7 : (2 : Nat) ^ (8 * 7) = 72057594037927936 := rfl
    have hs : UInt64.size = 18446744073709551616 := rfl
    rw [p0, p1, p2, p3, p4, p5, p6, p7, hs, Nat.div_one]
    have hv' : v.toNat < 18446744073709551616 := hv
    omega
  · rw [if_neg h8] at h
    exact (Rust.ok_ne_ub h.symm).elim

/-! ## The free list -/

/-- Following the free-list links in `m` from `h` visits the frames `l`
and ends at `0` (`frame.rs:121-123`: a free frame's first word holds the
address of the next). -/
inductive Chain (m : Rust.Mem) : UInt64 → List Nat → Prop where
  | nil : Chain m 0 []
  | cons {h : UInt64} {l : List Nat} : h.toNat ≠ 0 → Chain m (Rust.le64 m h.toNat) l → Chain m h (h.toNat :: l)

theorem chain_zero_aux {m : Rust.Mem} {h : UInt64} {l : List Nat} (hc : Chain m h l) : h = 0 → l = [] := by
  cases hc with
  | nil => exact fun _ => rfl
  | cons h0 _ =>
    intro e
    rw [e] at h0
    exact absurd rfl h0

theorem chain_zero {m : Rust.Mem} {l : List Nat} (hc : Chain m 0 l) : l = [] := chain_zero_aux hc rfl

/-- The links of a chain are the first words of its frames: a change of
memory elsewhere keeps it. -/
theorem chain_frame {m m' : Rust.Mem} {h : UInt64} {l : List Nat} (hc : Chain m h l)
    (hm : ∀ b, List.Mem b l → ∀ x, b ≤ x → x < b + 8 → m' x = m x) : Chain m' h l := by
  induction hc with
  | nil => exact Chain.nil
  | cons h0 hc0 ih =>
    rename_i h1 l1
    have e : Rust.le64 m' h1.toNat = Rust.le64 m h1.toNat := le64_congr (hm _ (List.Mem.head l1))
    refine Chain.cons h0 ?_
    rw [e]
    exact ih (fun b hb => hm b (List.Mem.tail _ hb))

/-- **The allocator's free list is intact**: a chain of distinct frames,
each handed out and free in the bitmap, whose length plus the frames
never handed out is the counter `free`. -/
def FreeList (c : Ctx) (p : Pool) (m : Rust.Mem) : Prop :=
  ∃ l : List Nat, Chain m p.free_list l ∧ Distinct l ∧ (∀ a, List.Mem a l → HandedOut p a ∧ usedBit c p a = false) ∧
    p.free.toNat = l.length + (p.«end».toNat - p.bump.toNat) / 4096

theorem chain_cons_inv {m : Rust.Mem} {h : UInt64} {x : Nat} {l : List Nat} (hc : Chain m h (x :: l)) :
    h.toNat = x ∧ h.toNat ≠ 0 ∧ Chain m (Rust.le64 m h.toNat) l := by
  cases hc with
  | cons h0 hc => exact ⟨rfl, h0, hc⟩

theorem chain_ne_zero {m : Rust.Mem} {h : UInt64} {l : List Nat} (hc : Chain m h l) (h0 : h ≠ 0) :
    ∃ l', l = h.toNat :: l' := by
  cases hc with
  | nil => exact absurd rfl h0
  | cons _ _ => exact ⟨_, rfl⟩

/-! ## Arithmetic of the translation -/

theorem sub_eq {ov : Rust.Overflow} {a b r : UInt64} (h : Rust.sub ov a b = .ok r) : r = a - b := by
  unfold Rust.sub at h
  by_cases h1 : b.toNat ≤ a.toNat
  · rw [if_pos h1] at h
    exact (Rust.ok_inj h).symm
  · rw [if_neg h1] at h
    cases ov with
    | panic => exact (Rust.ok_ne_panic h.symm).elim
    | wrap => exact (Rust.ok_inj h).symm

theorem add_eq {ov : Rust.Overflow} {a b r : UInt64} (h : Rust.add ov a b = .ok r) : r = a + b := by
  unfold Rust.add at h
  by_cases h1 : a.toNat + b.toNat < UInt64.size
  · rw [if_pos h1] at h
    exact (Rust.ok_inj h).symm
  · rw [if_neg h1] at h
    cases ov with
    | panic => exact (Rust.ok_ne_panic h.symm).elim
    | wrap => exact (Rust.ok_inj h).symm

/-! ## What the calls do to the list's fields -/

/-- `set_used` changes only the bitmap. -/
theorem set_used_fields {c : Ctx} {p : Pool} {pa : UInt64} {b : Bool} {r : Unit × Pool} (h : Pool.set_used c p pa b = .ok r) :
    r.2.free = p.free ∧ r.2.free_list = p.free_list := by
  unfold Pool.set_used at h
  obtain ⟨x, _, h⟩ := Rust.bind_eq_ok h
  cases b with
  | true =>
    rw [if_pos rfl] at h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    rw [← Rust.ok_inj h]
    exact ⟨rfl, rfl⟩
  | false =>
    rw [if_neg (fun e => by cases e)] at h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    rw [← Rust.ok_inj h]
    exact ⟨rfl, rfl⟩

/-- The fields of the pool `alloc_frame` sets when it hands out a frame:
the counter goes down by one, and the head is the old head's link (list)
or stays `0` (bump). -/
theorem alloc_frame_fields {c : Ctx} {st st' : St} {a : UInt64} (h : alloc_frame c st = .ok (Option.some a, st')) :
    st'.POOL.free = st.POOL.free - 1 ∧
      ((st.POOL.free_list ≠ 0 ∧ a = st.POOL.free_list ∧ st'.POOL.free_list = Rust.le64 st.mem a.toNat) ∨
        (st.POOL.free_list = 0 ∧ st'.POOL.free_list = 0 ∧ a = st.POOL.bump ∧ st.POOL.bump.toNat < st.POOL.«end».toNat)) := by
  unfold alloc_frame at h
  by_cases h0 : st.POOL.free_list ≠ 0
  · rw [if_pos (decide_eq_true h0)] at h
    obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
    cases t3 with
    | false =>
      rw [if_neg (show ¬(false = true) from fun e => by cases e)] at h
      exact (Rust.ok_ne_panic h.symm).elim
    | true =>
      rw [if_pos rfl] at h
      obtain ⟨nx, hnx, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t5, ht5, h⟩ := Rust.bind_eq_ok h
      obtain ⟨fr, hfr, h⟩ := Rust.bind_eq_ok h
      obtain ⟨m, _, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have ha : st.POOL.free_list = a := congrArg (fun (x : Option UInt64 × St) => Option.getD x.1 0) (Rust.ok_inj h)
      subst hst
      subst ha
      have e5 : t5.2.free = st.POOL.free ∧ t5.2.free_list = nx := by
        exact set_used_fields ht5
      have hnx' : nx = Rust.le64 st.mem st.POOL.free_list.toNat := by
        unfold Rust.readUsize at hnx
        by_cases z : st.POOL.free_list.toNat = 0
        · rw [if_pos z] at hnx
          cases hnx
        · rw [if_neg z] at hnx
          by_cases z8 : st.POOL.free_list.toNat % 8 = 0
          · rw [if_pos z8] at hnx
            exact (Rust.ok_inj hnx).symm
          · rw [if_neg z8] at hnx
            cases hnx
      refine ⟨?_, Or.inl ⟨h0, rfl, ?_⟩⟩
      · show fr = _
        rw [sub_eq hfr, e5.1]
      · show t5.2.free_list = _
        rw [e5.2, hnx']
  · rw [if_neg (fun e => h0 (of_decide_eq_true e))] at h
    have h0' : st.POOL.free_list = 0 := by
      by_cases e : st.POOL.free_list = 0
      · exact e
      · exact absurd e h0
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)] at h
      obtain ⟨nb, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t8, ht8, h⟩ := Rust.bind_eq_ok h
      obtain ⟨fr, hfr, h⟩ := Rust.bind_eq_ok h
      obtain ⟨m, _, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have ha : st.POOL.bump = a := congrArg (fun (x : Option UInt64 × St) => Option.getD x.1 0) (Rust.ok_inj h)
      subst hst
      have e8 : t8.2.free = st.POOL.free ∧ t8.2.free_list = st.POOL.free_list := by
        exact set_used_fields (p := { st.POOL with bump := nb }) (pa := st.POOL.bump) (b := true) ht8
      refine ⟨?_, Or.inr ⟨h0', ?_, ha.symm, hb⟩⟩
      · show fr = _
        rw [sub_eq hfr, e8.1]
      · show t8.2.free_list = _
        rw [e8.2, h0']
    · rw [if_neg (fun e => hb (of_decide_eq_true e))] at h
      have e : false = true := congrArg (fun (x : Option UInt64 × St) => Option.isSome x.1) (Rust.ok_inj h)
      cases e

/-- The fields a successful `try_free_frame(pa)` sets: `pa` becomes the
head, its first word the old head, and the counter goes up by one. -/
theorem try_free_frame_fields {c : Ctx} {st st' : St} {pa : UInt64} (h : try_free_frame c pa st = .ok (Rust.Result.ok (), st')) :
    st'.POOL.free_list = pa ∧ st'.POOL.free = st.POOL.free + 1 ∧ Rust.writeUsize st.mem pa st.POOL.free_list = .ok st'.mem := by
  unfold try_free_frame at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  cases t with
  | false =>
    rw [if_pos (show (!false) = true from rfl)] at h
    have e := congrArg (fun (x : Rust.Result Unit FreeError × St) => isOkR x.1) (Rust.ok_inj h)
    cases e
  | true =>
    rw [if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
    obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
    cases t1 with
    | false =>
      rw [if_pos (show (!false) = true from rfl)] at h
      have e := congrArg (fun (x : Rust.Result Unit FreeError × St) => isOkR x.1) (Rust.ok_inj h)
      cases e
    | true =>
      rw [if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
      obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
      obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
      obtain ⟨fr, hfr, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      subst hst
      have e2 : t2.2.free = st.POOL.free ∧ t2.2.free_list = st.POOL.free_list := by
        exact set_used_fields ht2
      refine ⟨rfl, ?_, ?_⟩
      · show fr = _
        rw [add_eq hfr, e2.1]
      · show Rust.writeUsize st.mem pa st.POOL.free_list = .ok m
        rw [← e2.2]
        exact hm

/-! ## Every call keeps the free list -/

/-- `init` leaves an empty list and the whole pool to hand out. -/
theorem freeList_init {c : Ctx} {kr kt : UInt64 × UInt64} {re : UInt64} {st st' : St}
    (h : init c kr kt re st = .ok ((), st')) : FreeList c st'.POOL st'.mem := by
  unfold init at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨start, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
  have hfl : st'.POOL.free_list = 0 := by rw [← hst]
  have hbump : st'.POOL.bump = start := by rw [← hst]
  have hfree : st'.POOL.free = t4 := by rw [← hst]
  have hend : st'.POOL.«end» = Rust.max (Rust.min re c.RAM_END &&& ~~~t2) start := by rw [← hst]
  have h3' : Rust.sub c.ov (Rust.max (Rust.min re c.RAM_END &&& ~~~t2) start) start = .ok t3 := h3
  have hm := max_spec (Rust.min re c.RAM_END &&& ~~~t2) start
  have e3 := sub_eq h3'
  have e4 : t4 = t3 / FRAME_SIZE c := by
    unfold Rust.div at h4
    rw [if_neg (show ¬(FRAME_SIZE c).toNat = 0 by decide)] at h4
    exact (Rust.ok_inj h4).symm
  refine ⟨[], ?_, Distinct.nil, fun a ha => by cases ha, ?_⟩
  · rw [hfl]
    exact Chain.nil
  · rw [hfree, hend, hbump, e4, UInt64.toNat_div, e3, u64_sub hm.2.1, frame_size]
    show _ = 0 + _
    omega

/-- `alloc_frame` keeps the free list: a frame from the list is unlinked
(the next link was read before the frame is zeroed, and no other link
lies in it), a frame from the bump region leaves the list alone, and the
counter goes down with the number of free frames. -/
theorem freeList_alloc {c : Ctx} (hc : CtxOk c) {st st' : St} {o : Option UInt64} (hp : PoolInv c st.POOL)
    (hf : FreeList c st.POOL st.mem) (h : alloc_frame c st = .ok (o, st')) : FreeList c st'.POOL st'.mem := by
  cases o with
  | none =>
    obtain ⟨e, _, _⟩ := alloc_frame_none h
    rw [e]
    exact hf
  | some a =>
    obtain ⟨hfr, hpost⟩ := alloc_frame_some hc hp h
    have hmem := alloc_frame_mem h
    obtain ⟨hcnt, hcase⟩ := alloc_frame_fields h
    obtain ⟨l, hch, hd, hl, hn⟩ := hf
    have e1 : st'.POOL.start.toNat = st.POOL.start.toNat := by rw [hpost.start_eq]
    have e2 : st'.POOL.«end».toNat = st.POOL.«end».toNat := by rw [hpost.end_eq]
    have hal := hfr.1.1
    have keep : ∀ b, List.Mem b l → b ≠ a.toNat → HandedOut st'.POOL b ∧ usedBit c st'.POOL b = false := by
      intro b hb hne
      obtain ⟨hh, hu⟩ := hl b hb
      refine ⟨⟨hh.1, by rw [e1]; exact hh.2.1, ?_⟩, ?_⟩
      · rcases hpost.bump_eq with ⟨eb, _⟩ | ⟨_, eb⟩
        · rw [eb]
          exact hh.2.2
        · have := hh.2.2
          omega
      · rw [hpost.bits b (PoolInv.handed_inRam hp hh), if_neg hne]
        exact hu
    have hbe := hp.bump_end
    have hba := hp.bump_al
    have hea := hp.end_al
    rcases hcase with ⟨h0, ea, hnext⟩ | ⟨h0, h0', eab, hlt⟩
    · obtain ⟨l', el⟩ := chain_ne_zero hch h0
      subst el
      obtain ⟨_, _, hch'⟩ := chain_cons_inv hch
      obtain ⟨hn', hd'⟩ := distinct_inv hd
      have ha' : a.toNat = st.POOL.free_list.toNat := by rw [ea]
      have hah := (hl _ (List.Mem.head l')).1
      rcases hpost.bump_eq with ⟨eb, _⟩ | ⟨eab', _⟩
      · have eb' : st'.POOL.bump.toNat = st.POOL.bump.toNat := by rw [eb]
        refine ⟨l', ?_, hd', fun b hb => keep b (List.Mem.tail _ hb) (fun e => hn' (by rw [← ha', ← e]; exact hb)), ?_⟩
        · rw [hnext, ha']
          refine chain_frame hch' (fun b hb x h1 h2 => hmem x ?_)
          have hbh := (hl b (List.Mem.tail _ hb)).1
          have hne : b ≠ a.toNat := fun e => hn' (by rw [← ha', ← e]; exact hb)
          have := hbh.1
          omega
        · have h1 : (1 : UInt64).toNat ≤ st.POOL.free.toNat := by
            show 1 ≤ _
            rw [hn]
            show 1 ≤ l'.length + 1 + _
            omega
          rw [hcnt, u64_sub h1, hn, e2, eb']
          show l'.length + 1 + _ - 1 = _
          omega
      · have := hah.2.2
        omega
    · rw [h0] at hch
      have el := chain_zero hch
      subst el
      refine ⟨[], by rw [h0']; exact Chain.nil, Distinct.nil, fun b hb => by cases hb, ?_⟩
      rcases hpost.bump_eq with ⟨_, hab⟩ | ⟨_, eb⟩
      · rw [eab] at hab
        omega
      · have h1 : (1 : UInt64).toNat ≤ st.POOL.free.toNat := by
          show 1 ≤ _
          rw [hn]
          show 1 ≤ 0 + _
          have : 1 ≤ (st.POOL.«end».toNat - st.POOL.bump.toNat) / 4096 := by omega
          omega
        rw [hcnt, u64_sub h1, hn, e2, eb]
        show 0 + _ - 1 = 0 + _
        omega

/-- A successful free pushes the frame on the list: its first word
becomes the old head. A refused one changes nothing. -/
theorem freeList_tryFree {c : Ctx} (hc : CtxOk c) {st st' : St} {pa : UInt64} {r : Rust.Result Unit FreeError}
    (hp : PoolInv c st.POOL) (hf : FreeList c st.POOL st.mem) (h : try_free_frame c pa st = .ok (r, st')) :
    FreeList c st'.POOL st'.mem := by
  rcases try_free_frame_cases hc hp h with ⟨hr, hlive, hpost⟩ | ⟨_, _, hst⟩
  · have er : r = Rust.Result.ok () := by
      cases r with
      | ok u => cases u; rfl
      | err e => cases hr
    subst er
    obtain ⟨hfl, hcnt, hw⟩ := try_free_frame_fields h
    obtain ⟨l, hch, hd, hl, hn⟩ := hf
    have hpa := HandedOut.addr hp hlive.1
    have hpal := hlive.1.1
    have hnm : ¬List.Mem pa.toNat l := fun hm => by
      have h2 := (hl _ hm).2
      rw [hlive.2] at h2
      cases h2
    have hmem := writeUsize_frame hw
    have e1 : st'.POOL.start.toNat = st.POOL.start.toNat := by rw [hpost.start_eq]
    have e2 : st'.POOL.«end».toNat = st.POOL.«end».toNat := by rw [hpost.end_eq]
    have e3 : st'.POOL.bump.toNat = st.POOL.bump.toNat := by rw [hpost.bump_eq]
    have hsa := hp.start_al
    have hba := hp.bump_al
    have hsb := hp.start_bump
    have hbe := hp.bump_end
    have hbound : (pa.toNat :: l).length ≤ (st.POOL.bump.toNat - st.POOL.start.toNat) / 4096 := by
      refine frames_len_le (Distinct.cons hnm hd) hsa (fun x hx => ?_)
      have hh : HandedOut st.POOL x := by
        cases hx with
        | head => exact hlive.1
        | tail _ hx => exact (hl x hx).1
      have := hh.1
      have := hh.2.1
      have := hh.2.2
      omega
    refine ⟨pa.toNat :: l, ?_, Distinct.cons hnm hd, fun b hb => ?_, ?_⟩
    · rw [hfl]
      refine Chain.cons hpa.1 ?_
      rw [le64_writeUsize hw]
      refine chain_frame hch (fun b hb x h1 h2 => hmem x ?_)
      have hbh := (hl b hb).1
      have hne : b ≠ pa.toNat := fun e => hnm (by rw [← e]; exact hb)
      have := hbh.1
      omega
    · have hb' : b = pa.toNat ∨ List.Mem b l := by
        cases hb with
        | head => exact Or.inl rfl
        | tail _ hb => exact Or.inr hb
      rcases hb' with e | hb
      · rw [e]
        refine ⟨⟨hpal, by rw [e1]; exact hlive.1.2.1, by rw [e3]; exact hlive.1.2.2⟩, ?_⟩
        rw [hpost.bits _ (PoolInv.handed_inRam hp hlive.1), if_pos rfl]
      · obtain ⟨hh, hu⟩ := hl b hb
        have hne : b ≠ pa.toNat := fun e => hnm (by rw [← e]; exact hb)
        refine ⟨⟨hh.1, by rw [e1]; exact hh.2.1, by rw [e3]; exact hh.2.2⟩, ?_⟩
        rw [hpost.bits b (PoolInv.handed_inRam hp hh), if_neg hne]
        exact hu
    · have hlen : (pa.toNat :: l).length = l.length + 1 := rfl
      have hlt : st.POOL.free.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
        show _ + 1 < _
        have := u64_lt st.POOL.«end»
        omega
      rw [hcnt, u64_add hlt, hn, e2, e3, hlen]
      show _ + 1 = _
      omega
  · rw [hst]
    exact hf

theorem freeList_free {c : Ctx} (hc : CtxOk c) {st st' : St} {pa : UInt64} (hp : PoolInv c st.POOL)
    (hf : FreeList c st.POOL st.mem) (h : free_frame c pa st = .ok ((), st')) : FreeList c st'.POOL st'.mem := by
  unfold free_frame at h
  obtain ⟨x, h1, h2⟩ := Rust.bind_eq_ok h
  obtain ⟨r, st1⟩ := x
  have e : st1 = st' := by
    cases r with
    | ok u => exact congrArg Prod.snd (Rust.ok_inj h2)
    | err e => cases e <;> exact (Rust.ok_ne_panic h2.symm).elim
  rw [← e]
  exact freeList_tryFree hc hp hf h1

theorem freeList_stats {c : Ctx} {st st' : St} {s : FrameStats} (hf : FreeList c st.POOL st.mem)
    (h : frame_stats c st = .ok (s, st')) : FreeList c st'.POOL st'.mem := by
  rw [frame_stats_state h]
  exact hf

/-- **No use after free keeps the list.** A change of memory that leaves
every frame the allocator considers `Free` alone keeps the free list (its
links are the first words of such frames). -/
theorem freeList_mem {c : Ctx} {p : Pool} {m m' : Rust.Mem} (hp : PoolInv c p) (hf : FreeList c p m)
    (hm : ∀ x, Free c p (x / 4096 * 4096) → m' x = m x) : FreeList c p m' := by
  obtain ⟨l, hch, hd, hl, hn⟩ := hf
  refine ⟨l, chain_frame hch (fun b hb x h1 h2 => hm x ?_), hd, hl, hn⟩
  obtain ⟨hh, hu⟩ := hl b hb
  have hal := hh.1
  have e : x / 4096 * 4096 = b := by omega
  rw [e]
  exact ⟨HandedOut.inPool hp hh, hu⟩

/-- The same through the model: under `Coupled`, a change of memory that
leaves every frame the ownership map has `free` alone keeps the list. -/
theorem freeList_owner {c : Ctx} {p : Pool} {σ : Sys} {m m' : Rust.Mem} (hp : PoolInv c p) (hcp : Coupled c p σ)
    (hf : FreeList c p m) (hm : ∀ x, σ.owner (x / 4096) = .free → m' x = m x) : FreeList c p m' := by
  refine freeList_mem hp hf (fun x hx => hm x ?_)
  have e := hcp _ hx
  have e2 : x / 4096 * 4096 / 4096 = x / 4096 := by omega
  rw [e2] at e
  exact e

/-- An empty list does not depend on memory. -/
theorem freeList_empty {c : Ctx} {p : Pool} {m m' : Rust.Mem} (h0 : p.free_list = 0) (hf : FreeList c p m) :
    FreeList c p m' := by
  obtain ⟨l, hch, hd, hl, hn⟩ := hf
  rw [h0] at hch
  have el := chain_zero hch
  subst el
  exact ⟨[], by rw [h0]; exact Chain.nil, hd, hl, hn⟩

/-- `init` empties the list. -/
theorem init_free_list {c : Ctx} {kr kt : UInt64 × UInt64} {re : UInt64} {st st' : St}
    (h : init c kr kt re st = .ok ((), st')) : st'.POOL.free_list = 0 := by
  unfold init at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨start, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
  have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
  rw [← hst]

/-! ## So the allocator never panics -/

/-- An allocator state from which `alloc_frame` returns: the head of a
nonempty list is a frame handed out and free, and (in debug builds) the
counter is not 0 when a frame is handed out. -/
def AllocOk (c : Ctx) (p : Pool) : Prop :=
  (p.free_list ≠ 0 → HandedOut p p.free_list.toNat ∧ usedBit c p p.free_list.toNat = false) ∧
  (c.ov = .wrap ∨ 1 ≤ p.free.toNat ∨ (p.free_list = 0 ∧ p.«end».toNat ≤ p.bump.toNat))

theorem allocOk_of {c : Ctx} {p : Pool} {m : Rust.Mem} (hp : PoolInv c p) (hf : FreeList c p m) : AllocOk c p := by
  obtain ⟨l, hch, hd, hl, hn⟩ := hf
  have hba := hp.bump_al
  have hea := hp.end_al
  refine ⟨fun h0 => ?_, Or.inr ?_⟩
  · obtain ⟨l', el⟩ := chain_ne_zero hch h0
    subst el
    exact hl _ (List.Mem.head l')
  · by_cases h0 : p.free_list = 0
    · by_cases hb : p.«end».toNat ≤ p.bump.toNat
      · exact Or.inr ⟨h0, hb⟩
      · refine Or.inl ?_
        rw [hn]
        have : 1 ≤ (p.«end».toNat - p.bump.toNat) / 4096 := by omega
        omega
    · obtain ⟨l', el⟩ := chain_ne_zero hch h0
      subst el
      refine Or.inl ?_
      rw [hn]
      show 1 ≤ l'.length + 1 + _
      omega

/-- `alloc_frame` returns (no panic, no undefined behaviour) from an
`AllocOk` state. -/
theorem alloc_frame_returns {c : Ctx} (hc : CtxOk c) {st : St} (hp : PoolInv c st.POOL) (hs : AllocOk c st.POOL) :
    ∃ r, alloc_frame c st = .ok r := by
  have hlt := hc.lt
  unfold alloc_frame
  by_cases h0 : st.POOL.free_list ≠ 0
  · have hfr : c.ov = .wrap ∨ (1 : UInt64).toNat ≤ st.POOL.free.toNat := by
      rcases hs.2 with e | e | ⟨e, _⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e h0
    rw [if_pos (decide_eq_true h0)]
    obtain ⟨hh, hu⟩ := hs.1 h0
    have hram := PoolInv.handed_inRam hp hh
    rw [handed_out_true hh, Rust.bind_ok, if_pos rfl, is_used_eq hc hram, Rust.bind_ok, Rust.bind_ok, hu,
      if_pos (show (!false) = true from rfl)]
    have hpa := HandedOut.addr hp hh
    obtain ⟨v, hv⟩ := readUsize_some st.mem hpa.1 hpa.2
    rw [hv, Rust.bind_ok, set_used_eq hc _ hram true, Rust.bind_ok]
    refine ok_bind (sub_some hfr) (fun fr _ => ?_)
    have hsz : st.POOL.free_list.toNat + (FRAME_SIZE c).toNat ≤ UInt64.size := by
      rw [frame_size]
      have := hram.2.2
      show _ ≤ 2 ^ 64
      omega
    exact ok_bind (writeBytes_some st.mem 0 hpa.1 hsz) (fun m _ => ⟨_, rfl⟩)
  · rw [if_neg (fun e => h0 (of_decide_eq_true e))]
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)]
      have hb' : st.POOL.bump.toNat < st.POOL.«end».toNat := hb
      have hfr : c.ov = .wrap ∨ (1 : UInt64).toNat ≤ st.POOL.free.toNat := by
        rcases hs.2 with e | e | ⟨_, e⟩
        · exact Or.inl e
        · exact Or.inr e
        · omega
      have hE := hp.rest_ram hb'
      have hram : InRam c st.POOL.bump.toNat := ⟨hp.bump_al, Nat.le_trans hp.start_ram hp.start_bump, by omega⟩
      have hpos := hp.pos (by have := hp.start_bump; omega)
      have hne : st.POOL.bump.toNat ≠ 0 := by have := hp.start_bump; omega
      have hsz : st.POOL.bump.toNat + (FRAME_SIZE c).toNat ≤ UInt64.size := by
        rw [frame_size]
        show _ ≤ 2 ^ 64
        omega
      have hadd : c.ov = .wrap ∨ st.POOL.bump.toNat + (FRAME_SIZE c).toNat < UInt64.size := by
        refine Or.inr ?_
        rw [frame_size]
        show _ < 2 ^ 64
        omega
      refine ok_bind (add_some hadd) (fun nb _ => ?_)
      rw [set_used_eq hc _ hram true, Rust.bind_ok]
      refine ok_bind (sub_some hfr) (fun fr _ => ?_)
      exact ok_bind (writeBytes_some st.mem 0 hne hsz) (fun m _ => ⟨_, rfl⟩)
    · rw [if_neg (fun e => hb (of_decide_eq_true e))]
      exact ⟨_, rfl⟩

/-- **`alloc_frame` never panics** on an intact free list. -/
theorem alloc_frame_total {c : Ctx} (hc : CtxOk c) {st : St} (hp : PoolInv c st.POOL) (hf : FreeList c st.POOL st.mem) :
    ∃ r, alloc_frame c st = .ok r :=
  alloc_frame_returns hc hp (allocOk_of hp hf)

/-- The counter stays below `2^48`: it counts distinct frames of RAM. -/
theorem free_lt {c : Ctx} (hc : CtxOk c) {p : Pool} {m : Rust.Mem} (hp : PoolInv c p) (hf : FreeList c p m) :
    p.free.toNat < 2 ^ 48 := by
  obtain ⟨l, _, hd, hl, hn⟩ := hf
  have hsa := hp.start_al
  have hba := hp.bump_al
  have hsb := hp.start_bump
  have hbe := hp.bump_end
  have hlt := hc.lt
  have hbound : l.length ≤ (p.bump.toNat - p.start.toNat) / 4096 := by
    refine frames_len_le hd hsa (fun x hx => ?_)
    have hh := (hl x hx).1
    have := hh.1
    have := hh.2.1
    have := hh.2.2
    omega
  rw [hn]
  by_cases h1 : p.start.toNat < p.bump.toNat
  · have := hp.handed_ram h1
    by_cases h2 : p.bump.toNat < p.«end».toNat
    · have := hp.rest_ram h2
      omega
    · omega
  · by_cases h2 : p.bump.toNat < p.«end».toNat
    · have := hp.rest_ram h2
      omega
    · omega

/-- **Freeing a `Live` frame never panics**: the counter cannot overflow. -/
theorem try_free_frame_total {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (hp : PoolInv c st.POOL)
    (hf : FreeList c st.POOL st.mem) (hl : Live c st.POOL pa.toNat) :
    ∃ st', try_free_frame c pa st = .ok (Rust.Result.ok (), st') ∧ Free c st'.POOL pa.toNat ∧
      FreePost c st.POOL st'.POOL pa.toNat := by
  have := free_lt hc hp hf
  exact try_free_frame_live hc hp hl (Or.inr (by show _ < 2 ^ 64; omega))

theorem free_frame_total {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (hp : PoolInv c st.POOL)
    (hf : FreeList c st.POOL st.mem) (hl : Live c st.POOL pa.toNat) : ∃ st', free_frame c pa st = .ok ((), st') := by
  obtain ⟨st', h, _⟩ := try_free_frame_total hc hp hf hl
  refine ⟨st', ?_⟩
  unfold free_frame
  rw [h, Rust.bind_ok]

/-! ## Over every run -/

/-- The states reachable from `init` by calls of the allocator's public
functions that return, and by changes of memory by the rest of the kernel
that leave the frames the allocator considers `Free` alone (no use after
free). Unlike `Runs`, a stray write into a free frame is not a step. -/
inductive SafeRuns (c : Ctx) : St → Prop where
  | init {kr kt : UInt64 × UInt64} {re : UInt64} {st st' : St} :
      0 < kr.2.toNat → kr.2.toNat < 2 ^ 48 → kt.2.toNat < 2 ^ 48 →
      init c kr kt re st = .ok ((), st') → SafeRuns c st'
  | alloc {st st' : St} {o : Option UInt64} : SafeRuns c st → alloc_frame c st = .ok (o, st') → SafeRuns c st'
  | tryFree {st st' : St} {pa : UInt64} {r : Rust.Result Unit FreeError} :
      SafeRuns c st → try_free_frame c pa st = .ok (r, st') → SafeRuns c st'
  | free {st st' : St} {pa : UInt64} : SafeRuns c st → free_frame c pa st = .ok ((), st') → SafeRuns c st'
  | stats {st st' : St} {s : FrameStats} : SafeRuns c st → frame_stats c st = .ok (s, st') → SafeRuns c st'
  | mem {st : St} (m : Rust.Mem) : SafeRuns c st → (∀ x, Free c st.POOL (x / 4096 * 4096) → m x = st.mem x) →
      SafeRuns c { st with mem := m }

/-- **The free list is intact in every reachable state.** -/
theorem safeRuns_inv {c : Ctx} (hc : CtxOk c) {st : St} (h : SafeRuns c st) :
    PoolInv c st.POOL ∧ FreeList c st.POOL st.mem := by
  induction h with
  | init hk0 hk ht hi => exact ⟨(init_inv hc hk0 hk ht hi).1, freeList_init hi⟩
  | alloc hr0 ha ih =>
    obtain ⟨hp, hf⟩ := ih
    refine ⟨?_, freeList_alloc hc hp hf ha⟩
    rename_i st1 st2 o
    cases o with
    | none =>
      obtain ⟨e, _, _⟩ := alloc_frame_none ha
      rw [e]
      exact hp
    | some a =>
      obtain ⟨hfr, hpost⟩ := alloc_frame_some hc hp ha
      exact AllocPost.inv hp hfr hpost
  | tryFree _ hf ih =>
    obtain ⟨hp, hfl⟩ := ih
    refine ⟨?_, freeList_tryFree hc hp hfl hf⟩
    rcases try_free_frame_cases hc hp hf with ⟨_, _, hpost⟩ | ⟨_, _, hst⟩
    · exact FreePost.inv hp hpost
    · rw [hst]
      exact hp
  | free _ hf ih =>
    obtain ⟨hp, hfl⟩ := ih
    exact ⟨FreePost.inv hp (free_frame_ok hc hp hf).2, freeList_free hc hp hfl hf⟩
  | stats _ hs ih =>
    rw [frame_stats_state hs]
    exact ih
  | mem m _ hm ih => exact ⟨ih.1, freeList_mem ih.1 ih.2 hm⟩

/-- **`alloc_frame` never panics in a reachable state.** -/
theorem safeRuns_alloc {c : Ctx} (hc : CtxOk c) {st : St} (h : SafeRuns c st) : ∃ r, alloc_frame c st = .ok r := by
  obtain ⟨hp, hf⟩ := safeRuns_inv hc h
  exact alloc_frame_total hc hp hf

/-- **Freeing an allocated frame never panics in a reachable state.** -/
theorem safeRuns_free {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (h : SafeRuns c st) (hl : Live c st.POOL pa.toNat) :
    ∃ st', free_frame c pa st = .ok ((), st') := by
  obtain ⟨hp, hf⟩ := safeRuns_inv hc h
  exact free_frame_total hc hp hf hl

/-- Every such run is a `Runs` (so `alloc_fresh` applies to it too). -/
theorem safeRuns_runs {c : Ctx} {st : St} (h : SafeRuns c st) : ∃ es, Runs c es st := by
  induction h with
  | init hk0 hk ht hi => exact ⟨[], Runs.init hk0 hk ht hi⟩
  | alloc hr0 ha ih =>
    obtain ⟨es, hr⟩ := ih
    rename_i st1 st2 o
    cases o with
    | none => exact ⟨_, Runs.allocNone hr ha⟩
    | some a => exact ⟨_, Runs.alloc hr ha⟩
  | tryFree hr0 hf ih =>
    obtain ⟨es, hr⟩ := ih
    rename_i st1 st2 pa r
    cases r with
    | ok u => cases u; exact ⟨_, Runs.tryFreeOk hr hf⟩
    | err e => exact ⟨_, Runs.tryFreeErr hr hf⟩
  | free _ hf ih =>
    obtain ⟨es, hr⟩ := ih
    exact ⟨_, Runs.free hr hf⟩
  | stats _ hs ih =>
    obtain ⟨es, hr⟩ := ih
    exact ⟨_, Runs.stats hr hs⟩
  | mem m _ _ ih =>
    obtain ⟨es, hr⟩ := ih
    exact ⟨_, Runs.mem m hr⟩

end PtOs.Frame
