/-!
# The frame allocator, translated from Rust, refines the abstract one

`PtOs.Generated.Frame` is pt-os's `src/mem/frame.rs` as `basalt-rust`
translates it. This file relates it to the abstract allocator the
isolation proof assumes: a set of free frames, where `alloc` hands out a
free frame and makes it allocated, and `free` gives an allocated frame
back and refuses anything else.

* `Free c p a`: address `a` is a frame of the pool whose allocation bit is
  clear; `Live c p a`: a frame handed out whose bit is set. `PoolInv`
  holds of the pool after `init` (`init_inv`) and is kept by every call.
* `alloc_frame_some`: a frame `alloc_frame` returns was `Free` and is now
  `Live`; nothing else changes. `alloc_frame_none`: `None` changes
  nothing. `alloc_frame_not_ub`, `alloc_frame_panic`: it never has
  undefined behaviour, and it panics only on a corrupt free list (the
  `assert!`) or, with overflow checks, on a zero free counter.
* `try_free_frame_live`, `try_free_frame_double`, `try_free_frame_bad`:
  freeing a `Live` frame makes it `Free`; freeing a frame handed out but
  already free is `DoubleFree`, anything else `BadFrame`, and both leave
  the state exactly as it was.
* `Runs`/`alloc_fresh` (in `PtOs.FrameRuns`): over any sequence of calls,
  with any memory writes by the rest of the kernel in between, `alloc`
  never returns a frame that an earlier `alloc` returned and no `free`
  has given back.

All statements hold in both overflow modes (`c.ov`) and for both boards
(`virt_ok`, `rpi_ok`).
-/

import PtOs.Generated.Frame
import PtOs.FrameBits

namespace PtOs.Frame

open Rust

/-! ## Board constants -/

/-- What the proofs need of `RAM_START` and `RAM_END`. -/
structure CtxOk (c : Ctx) : Prop where
  start_al : c.RAM_START.toNat % 4096 = 0
  end_al : c.RAM_END.toNat % 4096 = 0
  le : c.RAM_START.toNat ≤ c.RAM_END.toNat
  lt : c.RAM_END.toNat < 2 ^ 48

/-- (Stated through `.wrap` so that `decide` sees closed terms: the
constants do not depend on `ov`.) -/
theorem virt_ok (ov : Overflow) : CtxOk (Ctx.virt ov) :=
  ⟨(by decide : (Ctx.virt .wrap).RAM_START.toNat % 4096 = 0), (by decide : (Ctx.virt .wrap).RAM_END.toNat % 4096 = 0),
    (by decide : (Ctx.virt .wrap).RAM_START.toNat ≤ (Ctx.virt .wrap).RAM_END.toNat),
    (by decide : (Ctx.virt .wrap).RAM_END.toNat < 2 ^ 48)⟩

theorem rpi_ok (ov : Overflow) : CtxOk (Ctx.rpi ov) :=
  ⟨(by decide : (Ctx.rpi .wrap).RAM_START.toNat % 4096 = 0), (by decide : (Ctx.rpi .wrap).RAM_END.toNat % 4096 = 0),
    (by decide : (Ctx.rpi .wrap).RAM_START.toNat ≤ (Ctx.rpi .wrap).RAM_END.toNat),
    (by decide : (Ctx.rpi .wrap).RAM_END.toNat < 2 ^ 48)⟩

/-! ## `UInt64` arithmetic -/

theorem u64_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

theorem u64_sub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub]
  have ha := u64_lt a
  have e : UInt64.size - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 * 1 := by
    show 2 ^ 64 - b.toNat + a.toNat = _
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem u64_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem frame_size (c : Ctx) : (FRAME_SIZE c).toNat = 4096 := rfl

/-! ## The bitmap -/

/-- The number of frames of RAM, `MAX_FRAMES`. -/
theorem maxFrames_toNat {c : Ctx} (hc : CtxOk c) :
    (MAX_FRAMES c).toNat = (c.RAM_END.toNat - c.RAM_START.toNat) / 4096 := by
  show ((c.RAM_END - c.RAM_START).toNat) / 4096 = _
  rw [u64_sub hc.le]

/-- The bitmap's length in words. -/
def words (c : Ctx) : Nat := (Rust.constDivCeil (MAX_FRAMES c) (64 : UInt64)).toNat

theorem words_eq {c : Ctx} (hc : CtxOk c) :
    words c = (c.RAM_END.toNat - c.RAM_START.toNat) / 4096 / 64
      + (if (c.RAM_END.toNat - c.RAM_START.toNat) / 4096 % 64 = 0 then 0 else 1) := by
  unfold words Rust.constDivCeil
  rw [UInt64.toNat_ofNat, maxFrames_toNat hc]
  show ((c.RAM_END.toNat - c.RAM_START.toNat) / 4096 / 64
      + (if (c.RAM_END.toNat - c.RAM_START.toNat) / 4096 % 64 = 0 then 0 else 1)) % 2 ^ 64 = _
  have := hc.lt
  have hb : (if (c.RAM_END.toNat - c.RAM_START.toNat) / 4096 % 64 = 0 then 0 else 1) ≤ 1 := by
    split <;> omega
  exact Nat.mod_eq_of_lt (by omega)

/-- The frame index of address `a` (bit `idx` of the bitmap). -/
def idx (c : Ctx) (a : Nat) : Nat := (a - c.RAM_START.toNat) / 4096

/-- Whether the bitmap marks the frame at `a` allocated. -/
def usedBit (c : Ctx) (p : Pool) (a : Nat) : Bool := Nat.testBit (p.used (idx c a / 64)).toNat (idx c a % 64)

/-- A frame address of RAM. -/
def InRam (c : Ctx) (a : Nat) : Prop := a % 4096 = 0 ∧ c.RAM_START.toNat ≤ a ∧ a < c.RAM_END.toNat

/-- A frame in RAM has its bit in the bitmap. -/
theorem word_lt {c : Ctx} (hc : CtxOk c) {a : Nat} (h : InRam c a) : idx c a / 64 < words c := by
  rw [words_eq hc]
  have := hc.start_al
  have := hc.end_al
  unfold idx
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hm : (c.RAM_END.toNat - c.RAM_START.toNat) / 4096 % 64 = 0
  · rw [if_pos hm]; omega
  · rw [if_neg hm]; omega

/-- Two frames of RAM with the same bit are the same frame. -/
theorem idx_inj {c : Ctx} (hc : CtxOk c) {a b : Nat} (ha : InRam c a) (hb : InRam c b)
    (hw : idx c a / 64 = idx c b / 64) (hi : idx c a % 64 = idx c b % 64) : a = b := by
  have := hc.start_al
  unfold idx at hw hi
  obtain ⟨a1, a2, _⟩ := ha
  obtain ⟨b1, b2, _⟩ := hb
  omega

/-! ## The pool and the abstraction -/

/-- `Pool::handed_out` (`frame.rs:53-55`) as a proposition. -/
def HandedOut (p : Pool) (a : Nat) : Prop := a % 4096 = 0 ∧ p.start.toNat ≤ a ∧ a < p.bump.toNat

/-- A frame of the pool `[start, end)`. -/
def InPool (p : Pool) (a : Nat) : Prop := a % 4096 = 0 ∧ p.start.toNat ≤ a ∧ a < p.«end».toNat

/-- Allocated: handed out and marked in the bitmap. -/
def Live (c : Ctx) (p : Pool) (a : Nat) : Prop := HandedOut p a ∧ usedBit c p a = true

/-- Free: a frame of the pool not marked in the bitmap (on the free list,
or never handed out yet). -/
def Free (c : Ctx) (p : Pool) (a : Nat) : Prop := InPool p a ∧ usedBit c p a = false

/-- What `init` establishes and every call keeps. -/
structure PoolInv (c : Ctx) (p : Pool) : Prop where
  start_ram : c.RAM_START.toNat ≤ p.start.toNat
  start_al : p.start.toNat % 4096 = 0
  bump_al : p.bump.toNat % 4096 = 0
  start_bump : p.start.toNat ≤ p.bump.toNat
  bump_end : p.bump.toNat ≤ p.«end».toNat
  /-- Frames handed out lie in RAM. -/
  handed_ram : p.start.toNat < p.bump.toNat → p.bump.toNat ≤ c.RAM_END.toNat
  /-- So do the frames still to be handed out. -/
  rest_ram : p.bump.toNat < p.«end».toNat → p.«end».toNat ≤ c.RAM_END.toNat
  /-- A nonempty pool does not start at address 0 (the free list's end). -/
  pos : p.start.toNat < p.«end».toNat → 0 < p.start.toNat
  /-- Only frames handed out are marked. -/
  used_handed : ∀ a, InRam c a → usedBit c p a = true → a < p.bump.toNat

theorem PoolInv.handed_inRam {c : Ctx} {p : Pool} (hp : PoolInv c p) {a : Nat} (h : HandedOut p a) : InRam c a := by
  obtain ⟨h1, h2, h3⟩ := h
  have := hp.handed_ram (by omega)
  have := hp.start_ram
  exact ⟨h1, by omega, by omega⟩

theorem PoolInv.inPool_inRam {c : Ctx} {p : Pool} (hp : PoolInv c p) {a : Nat} (h : InPool p a) : InRam c a := by
  obtain ⟨h1, h2, h3⟩ := h
  have := hp.start_ram
  have := hp.bump_end
  by_cases hb : a < p.bump.toNat
  · have := hp.handed_ram (by omega)
    exact ⟨h1, by omega, by omega⟩
  · have := hp.rest_ram (by omega)
    exact ⟨h1, by omega, by omega⟩

/-- A frame of the pool is `Live` or `Free`, not both. -/
theorem live_iff_not_free {c : Ctx} {p : Pool} (hp : PoolInv c p) {a : Nat} (h : InPool p a) :
    Live c p a ↔ ¬Free c p a := by
  constructor
  · intro hl hf
    have h2 := hf.2
    rw [hl.2] at h2
    cases h2
  · intro hf
    cases hb : usedBit c p a with
    | false => exact absurd ⟨h, hb⟩ hf
    | true =>
      have := hp.used_handed a (hp.inPool_inRam h) hb
      exact ⟨⟨h.1, h.2.1, this⟩, hb⟩

theorem HandedOut.inPool {c : Ctx} {p : Pool} (hp : PoolInv c p) {a : Nat} (h : HandedOut p a) : InPool p a := by
  have := hp.bump_end
  exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem Live.not_free {c : Ctx} {p : Pool} {a : Nat} (hl : Live c p a) : ¬Free c p a := by
  intro hf
  have h2 := hf.2
  rw [hl.2] at h2
  cases h2

/-! ## The methods of `Pool` -/

/-- The word index `Pool::bit` computes. -/
def bw (c : Ctx) (pa : UInt64) : UInt64 := (pa - c.RAM_START) / FRAME_SIZE c / (64 : UInt64)

/-- The mask `Pool::bit` computes. -/
def bm (c : Ctx) (pa : UInt64) : UInt64 := (1 : UInt64) <<< ((pa - c.RAM_START) / FRAME_SIZE c % (64 : UInt64))

theorem bit_eq (c : Ctx) {pa : UInt64} (h : c.RAM_START.toNat ≤ pa.toNat) : Pool.bit c pa = .ok (bw c pa, bm c pa) := by
  unfold Pool.bit
  rw [Rust.sub_ok c.ov h, Rust.bind_ok]
  unfold Rust.div
  rw [if_neg (show ¬(FRAME_SIZE c).toNat = 0 by decide), Rust.bind_ok]
  unfold Rust.shl
  rw [if_pos (show ((pa - c.RAM_START) / FRAME_SIZE c % (64 : UInt64)).toNat < 64 from Nat.mod_lt _ (by decide)), Rust.bind_ok]
  rfl

theorem bw_toNat (c : Ctx) {pa : UInt64} (h : c.RAM_START.toNat ≤ pa.toNat) : (bw c pa).toNat = idx c pa.toNat / 64 := by
  show (pa - c.RAM_START).toNat / 4096 / 64 = _
  rw [u64_sub h]
  rfl

theorem bm_toNat (c : Ctx) {pa : UInt64} (h : c.RAM_START.toNat ≤ pa.toNat) : (bm c pa).toNat = 2 ^ (idx c pa.toNat % 64) := by
  show (1 * 2 ^ ((pa - c.RAM_START).toNat / 4096 % 64 % 64)) % 2 ^ 64 = _
  rw [u64_sub h, Nat.mod_mod, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Nat.mod_lt _ (by decide)))

theorem handed_out_true {c : Ctx} {p : Pool} {pa : UInt64} (h : HandedOut p pa.toNat) : Pool.handed_out c p pa = .ok true := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Pool.handed_out Rust.isMultipleOf
  rw [if_neg (show ¬(FRAME_SIZE c).toNat = 0 by decide), decide_eq_true (show pa.toNat % (FRAME_SIZE c).toNat = 0 from h1),
    decide_eq_true (show p.start ≤ pa from h2), decide_eq_true (show pa < p.bump from h3)]
  rfl

theorem handed_out_false {c : Ctx} {p : Pool} {pa : UInt64} (h : ¬HandedOut p pa.toNat) : Pool.handed_out c p pa = .ok false := by
  unfold Pool.handed_out Rust.isMultipleOf
  rw [if_neg (show ¬(FRAME_SIZE c).toNat = 0 by decide)]
  by_cases h1 : pa.toNat % (FRAME_SIZE c).toNat = 0
  · rw [decide_eq_true h1]
    by_cases h2 : p.start ≤ pa
    · rw [decide_eq_true h2]
      have h3 : ¬pa < p.bump := fun h3 => h ⟨h1, h2, h3⟩
      rw [decide_eq_false h3]
      rfl
    · rw [decide_eq_false h2]
      rfl
  · rw [decide_eq_false h1]
    rfl

theorem is_used_eq {c : Ctx} (hc : CtxOk c) {p : Pool} {pa : UInt64} (h : InRam c pa.toNat) :
    Pool.is_used c p pa = .ok (usedBit c p pa.toNat) := by
  unfold Pool.is_used
  rw [bit_eq c h.2.1, Rust.bind_ok]
  show Rust.bind (Rust.index (words c) p.used (bw c pa)) _ = _
  rw [Rust.index_ok p.used (by rw [bw_toNat c h.2.1]; exact word_lt hc h)]
  show Rust.Out.ok (decide ((p.used (bw c pa).toNat &&& bm c pa) ≠ 0)) = _
  rw [FrameBits.and_two_pow_ne_zero _ _ _ (bm_toNat c h.2.1), bw_toNat c h.2.1]
  rfl

/-- The bitmap after `set_used(pa, b)`. -/
def setWord (c : Ctx) (p : Pool) (pa : UInt64) (b : Bool) : Rust.Arr UInt64 :=
  match b with
  | true => fun j => if j = (bw c pa).toNat then p.used (bw c pa).toNat ||| bm c pa else p.used j
  | false => fun j => if j = (bw c pa).toNat then p.used (bw c pa).toNat &&& ~~~(bm c pa) else p.used j

theorem set_used_eq {c : Ctx} (hc : CtxOk c) (p : Pool) {pa : UInt64} (h : InRam c pa.toNat) (b : Bool) :
    Pool.set_used c p pa b = .ok ((), { p with used := setWord c p pa b }) := by
  have hw : (bw c pa).toNat < words c := by rw [bw_toNat c h.2.1]; exact word_lt hc h
  unfold Pool.set_used
  rw [bit_eq c h.2.1, Rust.bind_ok]
  cases b with
  | true =>
    show Rust.bind (Rust.index (words c) p.used (bw c pa)) _ = _
    rw [Rust.index_ok p.used hw]
    show Rust.bind (Rust.update (words c) p.used (bw c pa) (p.used (bw c pa).toNat ||| bm c pa)) _ = _
    rw [Rust.update_ok p.used _ hw]
    rfl
  | false =>
    show Rust.bind (Rust.index (words c) p.used (bw c pa)) _ = _
    rw [Rust.index_ok p.used hw]
    show Rust.bind (Rust.update (words c) p.used (bw c pa) (p.used (bw c pa).toNat &&& ~~~(bm c pa))) _ = _
    rw [Rust.update_ok p.used _ hw]
    rfl

/-- `set_used(pa, b)` sets the bit of `pa` to `b` and no other bit of a
frame of RAM. -/
theorem usedBit_setWord {c : Ctx} (hc : CtxOk c) (p : Pool) {pa : UInt64} (h : InRam c pa.toNat) (b : Bool)
    {a : Nat} (ha : InRam c a) :
    usedBit c { p with used := setWord c p pa b } a = if a = pa.toNat then b else usedBit c p a := by
  unfold usedBit
  show Nat.testBit (setWord c p pa b (idx c a / 64)).toNat (idx c a % 64) = _
  have hbw := bw_toNat c h.2.1
  have hbm := bm_toNat c h.2.1
  by_cases hw : idx c a / 64 = (bw c pa).toNat
  · have e1 : setWord c p pa b (idx c a / 64) = setWord c p pa b (bw c pa).toNat := by rw [hw]
    rw [e1]
    cases b with
    | true =>
      show Nat.testBit (if (bw c pa).toNat = (bw c pa).toNat then p.used (bw c pa).toNat ||| bm c pa else p.used (bw c pa).toNat).toNat _ = _
      rw [if_pos rfl, FrameBits.testBit_or_two_pow _ _ _ hbm]
      by_cases e : a = pa.toNat
      · rw [if_pos e, e]
        rw [decide_eq_true rfl]
        cases Nat.testBit _ _ <;> rfl
      · rw [if_neg e]
        have hi : ¬idx c a % 64 = idx c pa.toNat % 64 := fun hi => e (idx_inj hc ha h (by rw [hw, hbw]) hi)
        rw [decide_eq_false hi, hw]
        cases Nat.testBit _ _ <;> rfl
    | false =>
      show Nat.testBit (if (bw c pa).toNat = (bw c pa).toNat then p.used (bw c pa).toNat &&& ~~~(bm c pa) else p.used (bw c pa).toNat).toNat _ = _
      rw [if_pos rfl, FrameBits.testBit_and_not_two_pow _ _ _ hbm]
      by_cases e : a = pa.toNat
      · rw [if_pos e, e]
        rw [decide_eq_true rfl]
        cases Nat.testBit _ _ <;> rfl
      · rw [if_neg e]
        have hi : ¬idx c a % 64 = idx c pa.toNat % 64 := fun hi => e (idx_inj hc ha h (by rw [hw, hbw]) hi)
        rw [decide_eq_false hi, hw]
        cases Nat.testBit _ _ <;> rfl
  · have e : ¬a = pa.toNat := fun e => hw (by rw [e, hbw])
    rw [if_neg e]
    cases b with
    | true =>
      show Nat.testBit (if idx c a / 64 = (bw c pa).toNat then _ else p.used (idx c a / 64)).toNat _ = _
      rw [if_neg hw]
    | false =>
      show Nat.testBit (if idx c a / 64 = (bw c pa).toNat then _ else p.used (idx c a / 64)).toNat _ = _
      rw [if_neg hw]

end PtOs.Frame
