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
  `Live`; no other bit changes (`AllocPost`), and the invariant is kept
  (`AllocPost.inv`). `alloc_frame_none`: `None` comes only from an empty
  free list and a used-up pool, and changes nothing.
* `try_free_frame_live`, `try_free_frame_double`, `try_free_frame_bad`:
  freeing a `Live` frame makes it `Free`; freeing a frame handed out but
  already free is `DoubleFree`, anything else (unaligned, outside the
  pool, never handed out) `BadFrame`, and both leave the state exactly as
  it was. `try_free_frame_cases`: those are the only outcomes.
  `free_frame_ok`, `free_frame_not_live`: `free_frame` returns exactly on
  `Live` frames and panics otherwise.
* `alloc_frame_bad_head`: a free-list head that is not a frame handed
  out and free makes `alloc_frame` panic (the `assert!`) instead of
  handing it out.
* `alloc_frame_mem`, `try_free_frame_mem`: `alloc_frame` writes only the
  frame it returns, `try_free_frame` only the first word of the frame it
  frees, and only when it succeeds.
* `alloc_frame_not_ub`, `try_free_frame_not_ub`, `free_frame_not_ub`:
  no call has undefined behaviour (the raw-pointer accesses are to
  non-null, aligned addresses that do not wrap).
* `init_inv`: `init` establishes the invariant with an empty bitmap.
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
  end_al : p.«end».toNat % 4096 = 0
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

theorem usedBit_of_used_eq {c : Ctx} (hc : CtxOk c) {p q : Pool} {pa : UInt64} (h : InRam c pa.toNat) {b : Bool}
    (hq : q.used = setWord c p pa b) {a : Nat} (ha : InRam c a) :
    usedBit c q a = if a = pa.toNat then b else usedBit c p a := by
  have e : usedBit c q a = usedBit c { p with used := setWord c p pa b } a := by
    unfold usedBit
    rw [hq]
  rw [e]
  exact usedBit_setWord hc p h b ha

/-! ## Small facts about the translated primitives -/

theorem ok_bind {α β : Type} {x : Rust.Out α} {f : α → Rust.Out β} (hx : ∃ a, x = .ok a)
    (hf : ∀ a, x = .ok a → ∃ b, f a = .ok b) : ∃ b, Rust.bind x f = .ok b := by
  obtain ⟨a, ha⟩ := hx
  rw [ha, Rust.bind_ok]
  exact hf a ha

theorem add_some {ov : Rust.Overflow} {a b : UInt64} (h : ov = .wrap ∨ a.toNat + b.toNat < UInt64.size) :
    ∃ n, Rust.add ov a b = .ok n := by
  rcases h with h | h
  · subst h
    exact ⟨_, Rust.add_wrap a b⟩
  · exact ⟨_, Rust.add_ok ov h⟩

theorem sub_some {ov : Rust.Overflow} {a b : UInt64} (h : ov = .wrap ∨ b.toNat ≤ a.toNat) :
    ∃ n, Rust.sub ov a b = .ok n := by
  rcases h with h | h
  · subst h
    exact ⟨_, Rust.sub_wrap a b⟩
  · exact ⟨_, Rust.sub_ok ov h⟩

theorem writeUsize_some (m : Rust.Mem) {a : UInt64} (v : UInt64) (h0 : a.toNat ≠ 0) (h8 : a.toNat % 8 = 0) :
    ∃ m', Rust.writeUsize m a v = .ok m' :=
  ⟨_, by
    unfold Rust.writeUsize
    rw [if_neg h0, if_pos h8]⟩

theorem readUsize_some (m : Rust.Mem) {a : UInt64} (h0 : a.toNat ≠ 0) (h8 : a.toNat % 8 = 0) :
    ∃ v, Rust.readUsize m a = .ok v :=
  ⟨_, by
    unfold Rust.readUsize
    rw [if_neg h0, if_pos h8]⟩

theorem writeBytes_some (m : Rust.Mem) {a : UInt64} (b : UInt8) {n : UInt64} (h0 : a.toNat ≠ 0)
    (hn : a.toNat + n.toNat ≤ UInt64.size) : ∃ m', Rust.writeBytes m a b n = .ok m' :=
  ⟨_, by
    unfold Rust.writeBytes
    rw [if_neg h0, if_pos hn]⟩

/-- Whether a `Result` is `Ok`. -/
def isOkR (r : Rust.Result Unit FreeError) : Bool :=
  match r with
  | .ok _ => true
  | .err _ => false

/-- A frame handed out is not at address 0 and is 8-aligned. -/
theorem HandedOut.addr {p : Pool} {c : Ctx} (hp : PoolInv c p) {a : Nat} (h : HandedOut p a) : a ≠ 0 ∧ a % 8 = 0 := by
  have := hp.pos (by have := hp.bump_end; have := h.2.2; have := h.2.1; omega)
  have := h.1
  have := h.2.1
  omega

/-! ## `alloc_frame` -/

/-- How `alloc_frame` changes the pool when it hands out `a`: only `a`'s
bit, and `bump` if `a` came from the never-used part of the pool. -/
structure AllocPost (c : Ctx) (p p' : Pool) (a : Nat) : Prop where
  start_eq : p'.start = p.start
  end_eq : p'.«end» = p.«end»
  bump_eq : (p'.bump = p.bump ∧ a < p.bump.toNat) ∨ (a = p.bump.toNat ∧ p'.bump.toNat = p.bump.toNat + 4096)
  bits : ∀ b, InRam c b → usedBit c p' b = if b = a then true else usedBit c p b

/-- `alloc_frame` returns only a frame that was `Free`, and marks it used. -/
theorem alloc_frame_some {c : Ctx} (hc : CtxOk c) {st st' : St} {a : UInt64} (hp : PoolInv c st.POOL)
    (h : alloc_frame c st = .ok (Option.some a, st')) :
    Free c st.POOL a.toNat ∧ AllocPost c st.POOL st'.POOL a.toNat := by
  unfold alloc_frame at h
  by_cases h0 : st.POOL.free_list ≠ 0
  · rw [if_pos (decide_eq_true h0)] at h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    by_cases hh : HandedOut st.POOL st.POOL.free_list.toNat
    · rw [handed_out_true hh] at ht
      have e := Rust.ok_inj ht
      subst e
      have hram := PoolInv.handed_inRam hp hh
      rw [if_pos rfl, is_used_eq hc hram, Rust.bind_ok, Rust.bind_ok] at h
      cases hu : usedBit c st.POOL st.POOL.free_list.toNat with
      | true =>
        rw [hu, if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
        exact (Rust.ok_ne_panic h.symm).elim
      | false =>
        rw [hu, if_pos (show (!false) = true from rfl)] at h
        obtain ⟨nxt, _, h⟩ := Rust.bind_eq_ok h
        rw [set_used_eq hc _ hram true, Rust.bind_ok] at h
        obtain ⟨fr, _, h⟩ := Rust.bind_eq_ok h
        obtain ⟨m, _, h⟩ := Rust.bind_eq_ok h
        have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
        have ha : st.POOL.free_list = a := congrArg (fun (x : Option UInt64 × St) => Option.getD x.1 0) (Rust.ok_inj h)
        subst hst
        subst ha
        exact ⟨⟨HandedOut.inPool hp hh, hu⟩, ⟨rfl, rfl, Or.inl ⟨rfl, hh.2.2⟩, fun b hb => usedBit_of_used_eq hc hram rfl hb⟩⟩
    · rw [handed_out_false hh] at ht
      have e := Rust.ok_inj ht
      subst e
      rw [if_neg (show ¬(false = true) from fun e => by cases e), Rust.bind_ok,
        if_neg (show ¬(false = true) from fun e => by cases e)] at h
      exact (Rust.ok_ne_panic h.symm).elim
  · rw [if_neg (fun e => h0 (of_decide_eq_true e))] at h
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)] at h
      have hb' : st.POOL.bump.toNat < st.POOL.«end».toNat := hb
      have hE := hp.rest_ram hb'
      have hlt := hc.lt
      have hram : InRam c st.POOL.bump.toNat := ⟨hp.bump_al, Nat.le_trans hp.start_ram hp.start_bump, by omega⟩
      obtain ⟨nb, hnb, h⟩ := Rust.bind_eq_ok h
      rw [set_used_eq hc _ hram true, Rust.bind_ok] at h
      obtain ⟨fr, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨m, _, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have ha : st.POOL.bump = a := congrArg (fun (x : Option UInt64 × St) => Option.getD x.1 0) (Rust.ok_inj h)
      have hsz : st.POOL.bump.toNat + (FRAME_SIZE c).toNat < 2 ^ 64 := by rw [frame_size]; omega
      have hnb' : nb.toNat = st.POOL.bump.toNat + 4096 := by
        rw [Rust.add_ok c.ov hsz] at hnb
        rw [← Rust.ok_inj hnb, u64_add hsz, frame_size]
      subst hst
      subst ha
      have hfree : usedBit c st.POOL st.POOL.bump.toNat = false := by
        cases e : usedBit c st.POOL st.POOL.bump.toNat with
        | false => rfl
        | true =>
          have := hp.used_handed _ hram e
          omega
      exact ⟨⟨⟨hp.bump_al, hp.start_bump, hb'⟩, hfree⟩, ⟨rfl, rfl, Or.inr ⟨rfl, hnb'⟩, fun b hb => usedBit_of_used_eq hc hram rfl hb⟩⟩
    · rw [if_neg (fun e => hb (of_decide_eq_true e))] at h
      have e : false = true := congrArg (fun (x : Option UInt64 × St) => Option.isSome x.1) (Rust.ok_inj h)
      cases e

/-- `alloc_frame` returns `None` only when the free list is empty and the
pool is used up, and then changes nothing. -/
theorem alloc_frame_none {c : Ctx} {st st' : St} (h : alloc_frame c st = .ok (Option.none, st')) :
    st' = st ∧ st.POOL.free_list = 0 ∧ st.POOL.«end».toNat ≤ st.POOL.bump.toNat := by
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
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      have e : true = false := congrArg (fun (x : Option UInt64 × St) => Option.isSome x.1) (Rust.ok_inj h)
      cases e
  · have h0' : st.POOL.free_list = 0 := by
      by_cases e : st.POOL.free_list = 0
      · exact e
      · exact absurd e h0
    rw [if_neg (fun e => h0 (of_decide_eq_true e))] at h
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)] at h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      have e : true = false := congrArg (fun (x : Option UInt64 × St) => Option.isSome x.1) (Rust.ok_inj h)
      cases e
    · rw [if_neg (fun e => hb (of_decide_eq_true e))] at h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      subst hst
      exact ⟨rfl, h0', Nat.le_of_not_lt hb⟩

/-- `alloc_frame` panics (the `assert!`) when the free list's head is not a
frame handed out and free: a corrupt link is never followed. -/
theorem alloc_frame_bad_head {c : Ctx} (hc : CtxOk c) {st : St} (hp : PoolInv c st.POOL) (h0 : st.POOL.free_list ≠ 0)
    (hb : ¬(HandedOut st.POOL st.POOL.free_list.toNat ∧ usedBit c st.POOL st.POOL.free_list.toNat = false)) :
    alloc_frame c st = .panic := by
  unfold alloc_frame
  rw [if_pos (decide_eq_true h0)]
  by_cases hh : HandedOut st.POOL st.POOL.free_list.toNat
  · have hram := PoolInv.handed_inRam hp hh
    have hu : usedBit c st.POOL st.POOL.free_list.toNat = true := by
      cases e : usedBit c st.POOL st.POOL.free_list.toNat with
      | true => rfl
      | false => exact absurd ⟨hh, e⟩ hb
    rw [handed_out_true hh, Rust.bind_ok, if_pos rfl, is_used_eq hc hram, Rust.bind_ok, Rust.bind_ok, hu,
      if_neg (show ¬((!true) = true) from fun e => by cases e)]
  · rw [handed_out_false hh, Rust.bind_ok, if_neg (show ¬(false = true) from fun e => by cases e), Rust.bind_ok,
      if_neg (show ¬(false = true) from fun e => by cases e)]

/-- `alloc_frame` keeps the invariant. -/
theorem AllocPost.inv {c : Ctx} {p p' : Pool} {a : Nat} (hp : PoolInv c p) (hf : Free c p a)
    (h : AllocPost c p p' a) : PoolInv c p' := by
  have hs := h.start_eq
  have he := h.end_eq
  have e1 : p'.start.toNat = p.start.toNat := by rw [hs]
  have e2 : p'.«end».toNat = p.«end».toNat := by rw [he]
  have := hp.start_ram
  have := hp.start_al
  have := hp.bump_al
  have := hp.start_bump
  have := hp.bump_end
  have := hp.end_al
  have hpos := hp.pos
  have hhr := hp.handed_ram
  have hrr := hp.rest_ram
  have := hf.1.1
  have := hf.1.2.1
  have := hf.1.2.2
  rcases h.bump_eq with ⟨hb, hab⟩ | ⟨hab, hb⟩
  · have e3 : p'.bump.toNat = p.bump.toNat := by rw [hb]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h1 => by have := hhr (by omega); omega,
      fun h1 => by have := hrr (by omega); omega, fun h1 => by have := hpos (by omega); omega, fun b hb hu => ?_⟩
    rw [h.bits b hb] at hu
    by_cases e : b = a
    · omega
    · rw [if_neg e] at hu
      have := hp.used_handed b hb hu
      omega
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h1 => by have := hrr (by omega); omega,
      fun h1 => by have := hrr (by omega); omega, fun h1 => by have := hpos (by omega); omega, fun b hb hu => ?_⟩
    rw [h.bits b hb] at hu
    by_cases e : b = a
    · omega
    · rw [if_neg e] at hu
      have := hp.used_handed b hb hu
      omega

/-! ## `try_free_frame` and `free_frame` -/

/-- How a successful `try_free_frame(a)` changes the pool: only `a`'s bit. -/
structure FreePost (c : Ctx) (p p' : Pool) (a : Nat) : Prop where
  start_eq : p'.start = p.start
  end_eq : p'.«end» = p.«end»
  bump_eq : p'.bump = p.bump
  bits : ∀ b, InRam c b → usedBit c p' b = if b = a then false else usedBit c p b

theorem FreePost.inv {c : Ctx} {p p' : Pool} {a : Nat} (hp : PoolInv c p) (h : FreePost c p p' a) : PoolInv c p' := by
  have e1 : p'.start.toNat = p.start.toNat := by rw [h.start_eq]
  have e2 : p'.«end».toNat = p.«end».toNat := by rw [h.end_eq]
  have e3 : p'.bump.toNat = p.bump.toNat := by rw [h.bump_eq]
  have := hp.start_ram
  have := hp.start_al
  have := hp.bump_al
  have := hp.start_bump
  have := hp.bump_end
  have := hp.end_al
  have hpos := hp.pos
  have hhr := hp.handed_ram
  have hrr := hp.rest_ram
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h1 => by have := hhr (by omega); omega,
    fun h1 => by have := hrr (by omega); omega, fun h1 => by have := hpos (by omega); omega, fun b hb hu => ?_⟩
  rw [h.bits b hb] at hu
  by_cases e : b = a
  · rw [if_pos e] at hu
    cases hu
  · rw [if_neg e] at hu
    have := hp.used_handed b hb hu
    omega

/-- A frame not handed out is refused with `BadFrame`, and nothing changes. -/
theorem try_free_frame_bad {c : Ctx} {st : St} {pa : UInt64} (h : ¬HandedOut st.POOL pa.toNat) :
    try_free_frame c pa st = .ok (Rust.Result.err FreeError.BadFrame, st) := by
  unfold try_free_frame
  rw [handed_out_false h, Rust.bind_ok, if_pos (show (!false) = true from rfl)]

/-- A frame handed out but already free is refused with `DoubleFree`, and
nothing changes. -/
theorem try_free_frame_double {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (hp : PoolInv c st.POOL)
    (h : Free c st.POOL pa.toNat) (hh : HandedOut st.POOL pa.toNat) :
    try_free_frame c pa st = .ok (Rust.Result.err FreeError.DoubleFree, st) := by
  unfold try_free_frame
  rw [handed_out_true hh, Rust.bind_ok, if_neg (show ¬((!true) = true) from fun e => by cases e),
    is_used_eq hc (PoolInv.handed_inRam hp hh), Rust.bind_ok, h.2, if_pos (show (!false) = true from rfl)]

/-- Whatever `try_free_frame(pa)` returns: `Ok` only for a `Live` frame,
which it makes `Free`; an error only for a frame that is not `Live`, and
then nothing changes. -/
theorem try_free_frame_cases {c : Ctx} (hc : CtxOk c) {st st' : St} {pa : UInt64} {r : Rust.Result Unit FreeError}
    (hp : PoolInv c st.POOL) (h : try_free_frame c pa st = .ok (r, st')) :
    (isOkR r = true ∧ Live c st.POOL pa.toNat ∧ FreePost c st.POOL st'.POOL pa.toNat) ∨
    (isOkR r = false ∧ ¬Live c st.POOL pa.toNat ∧ st' = st) := by
  unfold try_free_frame at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  by_cases hh : HandedOut st.POOL pa.toNat
  · rw [handed_out_true hh] at ht
    have e := Rust.ok_inj ht
    subst e
    have hram := PoolInv.handed_inRam hp hh
    rw [if_neg (show ¬((!true) = true) from fun e => by cases e), is_used_eq hc hram, Rust.bind_ok] at h
    cases hu : usedBit c st.POOL pa.toNat with
    | false =>
      rw [hu, if_pos (show (!false) = true from rfl)] at h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have hr : false = isOkR r := congrArg (fun (x : Rust.Result Unit FreeError × St) => isOkR x.1) (Rust.ok_inj h)
      subst hst
      refine Or.inr ⟨hr.symm, fun hl => ?_, rfl⟩
      have h2 := hl.2
      rw [hu] at h2
      cases h2
    | true =>
      rw [hu, if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
      obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
      rw [set_used_eq hc _ hram false] at ht2
      have e2 := Rust.ok_inj ht2
      subst e2
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have hr : true = isOkR r := congrArg (fun (x : Rust.Result Unit FreeError × St) => isOkR x.1) (Rust.ok_inj h)
      subst hst
      exact Or.inl ⟨hr.symm, ⟨hh, hu⟩, ⟨rfl, rfl, rfl, fun b hb => usedBit_of_used_eq hc hram rfl hb⟩⟩
  · rw [handed_out_false hh] at ht
    have e := Rust.ok_inj ht
    subst e
    rw [if_pos (show (!false) = true from rfl)] at h
    have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
    have hr : false = isOkR r := congrArg (fun (x : Rust.Result Unit FreeError × St) => isOkR x.1) (Rust.ok_inj h)
    subst hst
    exact Or.inr ⟨hr.symm, fun hl => hh hl.1, rfl⟩

/-- Freeing a `Live` frame succeeds (if the free counter cannot overflow:
always in release builds, which wrap) and makes it `Free`. -/
theorem try_free_frame_live {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (hp : PoolInv c st.POOL)
    (hl : Live c st.POOL pa.toNat) (hfree : c.ov = .wrap ∨ st.POOL.free.toNat + 1 < UInt64.size) :
    ∃ st', try_free_frame c pa st = .ok (Rust.Result.ok (), st') ∧
      Free c st'.POOL pa.toNat ∧ FreePost c st.POOL st'.POOL pa.toNat := by
  have hram := PoolInv.handed_inRam hp hl.1
  have hok : ∃ r, try_free_frame c pa st = .ok r := by
    unfold try_free_frame
    rw [handed_out_true hl.1, Rust.bind_ok, if_neg (show ¬((!true) = true) from fun e => by cases e),
      is_used_eq hc hram, Rust.bind_ok, hl.2, if_neg (show ¬((!true) = true) from fun e => by cases e)]
    refine ok_bind ⟨_, set_used_eq hc _ hram false⟩ (fun t ht => ?_)
    rw [set_used_eq hc _ hram false] at ht
    have et := Rust.ok_inj ht
    subst et
    have hpa := HandedOut.addr hp hl.1
    refine ok_bind (writeUsize_some _ _ hpa.1 hpa.2) (fun m _ => ?_)
    have hfree' : c.ov = .wrap ∨ st.POOL.free.toNat + (1 : UInt64).toNat < UInt64.size := hfree
    refine ok_bind (add_some hfree') (fun n _ => ?_)
    exact ⟨_, rfl⟩
  obtain ⟨x, h⟩ := hok
  obtain ⟨r, st'⟩ := x
  rcases try_free_frame_cases hc hp h with ⟨hr, _, hpost⟩ | ⟨_, hnl, _⟩
  · have e : r = Rust.Result.ok () := by
      cases r with
      | ok u => cases u; rfl
      | err e => cases hr
    subst e
    refine ⟨st', h, ⟨?_, ?_⟩, hpost⟩
    · have hi := HandedOut.inPool hp hl.1
      have e1 : st'.POOL.start.toNat = st.POOL.start.toNat := by rw [hpost.start_eq]
      have e2 : st'.POOL.«end».toNat = st.POOL.«end».toNat := by rw [hpost.end_eq]
      exact ⟨hi.1, by rw [e1]; exact hi.2.1, by rw [e2]; exact hi.2.2⟩
    · rw [hpost.bits _ hram, if_pos rfl]
  · exact absurd hl hnl

/-- `free_frame` succeeds exactly on `Live` frames (it panics otherwise). -/
theorem free_frame_ok {c : Ctx} (hc : CtxOk c) {st st' : St} {pa : UInt64} (hp : PoolInv c st.POOL)
    (h : free_frame c pa st = .ok ((), st')) :
    Live c st.POOL pa.toNat ∧ FreePost c st.POOL st'.POOL pa.toNat := by
  unfold free_frame at h
  obtain ⟨x, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨r, st1⟩ := x
  rcases try_free_frame_cases hc hp h1 with ⟨_, hl, hpost⟩ | ⟨hr, _, _⟩
  · cases r with
    | ok u =>
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      subst hst
      exact ⟨hl, hpost⟩
    | err e => cases e <;> exact (Rust.ok_ne_panic h.symm).elim
  · cases r with
    | ok u => cases hr
    | err e => cases e <;> exact (Rust.ok_ne_panic h.symm).elim

theorem free_frame_not_live {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (hp : PoolInv c st.POOL)
    (h : ¬Live c st.POOL pa.toNat) : free_frame c pa st = .panic := by
  unfold free_frame
  by_cases hh : HandedOut st.POOL pa.toNat
  · have hu : usedBit c st.POOL pa.toNat = false := by
      cases e : usedBit c st.POOL pa.toNat with
      | false => rfl
      | true => exact absurd ⟨hh, e⟩ h
    rw [try_free_frame_double hc hp ⟨HandedOut.inPool hp hh, hu⟩ hh, Rust.bind_ok]
  · rw [try_free_frame_bad hh, Rust.bind_ok]

/-! ## What the allocator writes to memory -/

theorem writeBytes_frame {m m' : Rust.Mem} {a n : UInt64} {b : UInt8} (h : Rust.writeBytes m a b n = .ok m') :
    ∀ x, x < a.toNat ∨ a.toNat + n.toNat ≤ x → m' x = m x := by
  unfold Rust.writeBytes at h
  by_cases h0 : a.toNat = 0
  · rw [if_pos h0] at h
    exact (Rust.ok_ne_ub h.symm).elim
  · rw [if_neg h0] at h
    by_cases h1 : a.toNat + n.toNat ≤ UInt64.size
    · rw [if_pos h1] at h
      have e := Rust.ok_inj h
      subst e
      intro x hx
      show (if a.toNat ≤ x ∧ x < a.toNat + n.toNat then b else m x) = m x
      rw [if_neg (fun hh => by have := hh.1; have := hh.2; omega)]
    · rw [if_neg h1] at h
      exact (Rust.ok_ne_ub h.symm).elim

theorem writeUsize_frame {m m' : Rust.Mem} {a v : UInt64} (h : Rust.writeUsize m a v = .ok m') :
    ∀ x, x < a.toNat ∨ a.toNat + 8 ≤ x → m' x = m x := by
  unfold Rust.writeUsize at h
  by_cases h0 : a.toNat = 0
  · rw [if_pos h0] at h
    exact (Rust.ok_ne_ub h.symm).elim
  · rw [if_neg h0] at h
    by_cases h1 : a.toNat % 8 = 0
    · rw [if_pos h1] at h
      have e := Rust.ok_inj h
      subst e
      intro x hx
      show (if a.toNat ≤ x ∧ x < a.toNat + 8 then Rust.byteOf v (x - a.toNat) else m x) = m x
      rw [if_neg (fun hh => by have := hh.1; have := hh.2; omega)]
    · rw [if_neg h1] at h
      exact (Rust.ok_ne_ub h.symm).elim

/-- `alloc_frame` writes only the frame it returns (zeroing it). -/
theorem alloc_frame_mem {c : Ctx} {st st' : St} {a : UInt64} (h : alloc_frame c st = .ok (Option.some a, st')) :
    ∀ x, x < a.toNat ∨ a.toNat + 4096 ≤ x → st'.mem x = st.mem x := by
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
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have ha : st.POOL.free_list = a := congrArg (fun (x : Option UInt64 × St) => Option.getD x.1 0) (Rust.ok_inj h)
      subst hst
      subst ha
      intro x hx
      exact writeBytes_frame hm x (by rw [frame_size]; exact hx)
  · rw [if_neg (fun e => h0 (of_decide_eq_true e))] at h
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)] at h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have ha : st.POOL.bump = a := congrArg (fun (x : Option UInt64 × St) => Option.getD x.1 0) (Rust.ok_inj h)
      subst hst
      subst ha
      intro x hx
      exact writeBytes_frame hm x (by rw [frame_size]; exact hx)
    · rw [if_neg (fun e => hb (of_decide_eq_true e))] at h
      have e : false = true := congrArg (fun (x : Option UInt64 × St) => Option.isSome x.1) (Rust.ok_inj h)
      cases e

/-- `try_free_frame(pa)` writes memory only when it succeeds, and then only
the first word of the frame it frees (the free-list link). -/
theorem try_free_frame_mem {c : Ctx} {st st' : St} {pa : UInt64} {r : Rust.Result Unit FreeError}
    (h : try_free_frame c pa st = .ok (r, st')) :
    ∀ x, (isOkR r = false ∨ x < pa.toNat ∨ pa.toNat + 8 ≤ x) → st'.mem x = st.mem x := by
  unfold try_free_frame at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  cases t with
  | false =>
    rw [if_pos (show (!false) = true from rfl)] at h
    have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
    subst hst
    intro x _
    rfl
  | true =>
    rw [if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
    obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
    cases t1 with
    | false =>
      rw [if_pos (show (!false) = true from rfl)] at h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      subst hst
      intro x _
      rfl
    | true =>
      rw [if_neg (show ¬((!true) = true) from fun e => by cases e)] at h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
      have hr : true = isOkR r := congrArg (fun (x : Rust.Result Unit FreeError × St) => isOkR x.1) (Rust.ok_inj h)
      subst hst
      intro x hx
      rcases hx with hx | hx
      · rw [← hr] at hx
        cases hx
      · exact writeUsize_frame hm x hx

/-! ## No undefined behaviour -/

/-- `alloc_frame` never has undefined behaviour: it reads the free-list link
only after checking the head, and zeroes a frame of RAM. -/
theorem alloc_frame_not_ub {c : Ctx} (hc : CtxOk c) {st : St} (hp : PoolInv c st.POOL) : alloc_frame c st ≠ .ub := by
  have hlt := hc.lt
  unfold alloc_frame
  by_cases h0 : st.POOL.free_list ≠ 0
  · rw [if_pos (decide_eq_true h0)]
    by_cases hh : HandedOut st.POOL st.POOL.free_list.toNat
    · have hram := PoolInv.handed_inRam hp hh
      rw [handed_out_true hh, Rust.bind_ok, if_pos rfl, is_used_eq hc hram, Rust.bind_ok, Rust.bind_ok]
      cases hu : usedBit c st.POOL st.POOL.free_list.toNat with
      | true =>
        rw [if_neg (show ¬((!true) = true) from fun e => by cases e)]
        exact Rust.panic_ne_ub
      | false =>
        rw [if_pos (show (!false) = true from rfl)]
        have hpa := HandedOut.addr hp hh
        obtain ⟨v, hv⟩ := readUsize_some st.mem hpa.1 hpa.2
        rw [hv, Rust.bind_ok, set_used_eq hc _ hram true, Rust.bind_ok]
        refine Rust.bind_ne_ub (Rust.sub_ne_ub _ _ _) (fun fr => ?_)
        have hsz : st.POOL.free_list.toNat + (FRAME_SIZE c).toNat ≤ UInt64.size := by
          rw [frame_size]
          have := hram.2.2
          show _ ≤ 2 ^ 64
          omega
        obtain ⟨m, hm⟩ := writeBytes_some st.mem 0 hpa.1 hsz
        refine Rust.bind_ne_ub (by rw [hm]; exact fun e => Rust.ok_ne_ub e) (fun m' => ?_)
        exact fun e => Rust.ok_ne_ub e
    · rw [handed_out_false hh, Rust.bind_ok, if_neg (show ¬(false = true) from fun e => by cases e), Rust.bind_ok,
        if_neg (show ¬(false = true) from fun e => by cases e)]
      exact Rust.panic_ne_ub
  · rw [if_neg (fun e => h0 (of_decide_eq_true e))]
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)]
      have hb' : st.POOL.bump.toNat < st.POOL.«end».toNat := hb
      have hE := hp.rest_ram hb'
      have hram : InRam c st.POOL.bump.toNat := ⟨hp.bump_al, Nat.le_trans hp.start_ram hp.start_bump, by omega⟩
      have hpos := hp.pos (by have := hp.start_bump; omega)
      have hne : st.POOL.bump.toNat ≠ 0 := by have := hp.start_bump; omega
      refine Rust.bind_ne_ub (Rust.add_ne_ub _ _ _) (fun nb => ?_)
      rw [set_used_eq hc _ hram true, Rust.bind_ok]
      refine Rust.bind_ne_ub (Rust.sub_ne_ub _ _ _) (fun fr => ?_)
      have hsz : st.POOL.bump.toNat + (FRAME_SIZE c).toNat ≤ UInt64.size := by
        rw [frame_size]
        show _ ≤ 2 ^ 64
        omega
      obtain ⟨m, hm⟩ := writeBytes_some st.mem 0 hne hsz
      refine Rust.bind_ne_ub (by rw [hm]; exact fun e => Rust.ok_ne_ub e) (fun m' => ?_)
      exact fun e => Rust.ok_ne_ub e
    · rw [if_neg (fun e => hb (of_decide_eq_true e))]
      exact fun e => Rust.ok_ne_ub e

/-- Neither does `try_free_frame`: it writes the link only into a frame it
has checked. -/
theorem try_free_frame_not_ub {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (hp : PoolInv c st.POOL) :
    try_free_frame c pa st ≠ .ub := by
  unfold try_free_frame
  by_cases hh : HandedOut st.POOL pa.toNat
  · have hram := PoolInv.handed_inRam hp hh
    rw [handed_out_true hh, Rust.bind_ok, if_neg (show ¬((!true) = true) from fun e => by cases e),
      is_used_eq hc hram, Rust.bind_ok]
    cases hu : usedBit c st.POOL pa.toNat with
    | false =>
      rw [if_pos (show (!false) = true from rfl)]
      exact fun e => Rust.ok_ne_ub e
    | true =>
      rw [if_neg (show ¬((!true) = true) from fun e => by cases e), set_used_eq hc _ hram false, Rust.bind_ok]
      have hpa := HandedOut.addr hp hh
      obtain ⟨m, hm⟩ := writeUsize_some st.mem st.POOL.free_list hpa.1 hpa.2
      rw [hm, Rust.bind_ok]
      exact Rust.bind_ne_ub (Rust.add_ne_ub _ _ _) (fun n => fun e => Rust.ok_ne_ub e)
  · rw [handed_out_false hh, Rust.bind_ok, if_pos (show (!false) = true from rfl)]
    exact fun e => Rust.ok_ne_ub e

theorem free_frame_not_ub {c : Ctx} (hc : CtxOk c) {st : St} {pa : UInt64} (hp : PoolInv c st.POOL) :
    free_frame c pa st ≠ .ub := by
  unfold free_frame
  refine Rust.bind_ne_ub (try_free_frame_not_ub hc hp) (fun t => ?_)
  cases t.1 with
  | ok u => exact fun e => Rust.ok_ne_ub e
  | err e =>
    cases e with
    | BadFrame => exact Rust.panic_ne_ub
    | DoubleFree => exact Rust.panic_ne_ub

/-! ## `init` -/

theorem max_spec (a b : UInt64) : a.toNat ≤ (Rust.max a b).toNat ∧ b.toNat ≤ (Rust.max a b).toNat ∧
    ((Rust.max a b).toNat = a.toNat ∨ (Rust.max a b).toNat = b.toNat) := by
  unfold Rust.max
  by_cases h : a.toNat ≤ b.toNat
  · rw [if_pos h]
    exact ⟨h, Nat.le_refl _, Or.inr rfl⟩
  · rw [if_neg h]
    exact ⟨Nat.le_refl _, by omega, Or.inl rfl⟩

theorem min_spec (a b : UInt64) : (Rust.min a b).toNat ≤ a.toNat ∧ (Rust.min a b).toNat ≤ b.toNat := by
  unfold Rust.min
  by_cases h : a.toNat ≤ b.toNat
  · rw [if_pos h]
    exact ⟨Nat.le_refl _, h⟩
  · rw [if_neg h]
    exact ⟨by omega, Nat.le_refl _⟩

/-- `a.next_multiple_of(b)`, when it cannot overflow. -/
theorem nextMultipleOf_spec {ov : Rust.Overflow} {a b r : UInt64} (h : Rust.nextMultipleOf ov a b = .ok r)
    (hb : 0 < b.toNat) (hab : a.toNat + b.toNat < 2 ^ 64) :
    r.toNat % b.toNat = 0 ∧ a.toNat ≤ r.toNat ∧ r.toNat < a.toNat + b.toNat := by
  unfold Rust.nextMultipleOf at h
  rw [if_neg (show ¬b.toNat = 0 by omega)] at h
  by_cases hm : a.toNat % b.toNat = 0
  · rw [if_pos hm] at h
    have e := Rust.ok_inj h
    subst e
    exact ⟨hm, Nat.le_refl _, by omega⟩
  · rw [if_neg hm] at h
    have hR := Nat.mod_lt a.toNat hb
    have hX := Nat.div_add_mod a.toNat b.toNat hb
    have hq : (UInt64.ofNat (a.toNat % b.toNat)).toNat = a.toNat % b.toNat := by
      rw [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := u64_lt b; show _ < 2 ^ 64; omega)
    have hs : (b - UInt64.ofNat (a.toNat % b.toNat)).toNat = b.toNat - a.toNat % b.toNat := by
      rw [u64_sub (by rw [hq]; omega), hq]
    have hsum : a.toNat + (b - UInt64.ofNat (a.toNat % b.toNat)).toNat < 2 ^ 64 := by rw [hs]; omega
    rw [Rust.add_ok ov hsum] at h
    have e := Rust.ok_inj h
    subst e
    rw [u64_add hsum, hs]
    obtain ⟨R, eR⟩ : ∃ R, a.toNat % b.toNat = R := ⟨_, rfl⟩
    obtain ⟨Q, eQ⟩ : ∃ Q, a.toNat / b.toNat = Q := ⟨_, rfl⟩
    rw [eR] at hR hX hm ⊢
    rw [eQ] at hX
    have e2 : a.toNat + (b.toNat - R) = b.toNat * (Q + 1) := by
      rw [Nat.left_distrib, Nat.mul_one]
      omega
    rw [e2]
    exact ⟨Nat.mul_mod_right _ _, by omega, by omega⟩

/-- `init` sets up a pool satisfying the invariant with every bit clear,
given what boot provides: the kernel image ends at a nonzero address
below 2^48, and so does its code. -/
theorem init_inv {c : Ctx} (hc : CtxOk c) {kr kt : UInt64 × UInt64} {re : UInt64} {st st' : St}
    (hk0 : 0 < kr.2.toNat) (hk : kr.2.toNat < 2 ^ 48) (ht : kt.2.toNat < 2 ^ 48)
    (h : init c kr kt re st = .ok ((), st')) :
    PoolInv c st'.POOL ∧ ∀ a, usedBit c st'.POOL a = false := by
  unfold init at h
  have hlt := hc.lt
  have hle := hc.le
  obtain ⟨t, h1, h⟩ := Rust.bind_eq_ok h
  have e21 : ((1 : UInt64) <<< (21 : UInt64)).toNat = 2 ^ 21 := by decide
  have ht1 := nextMultipleOf_spec h1 (by rw [e21]; decide) (by rw [e21]; omega)
  rw [e21] at ht1
  obtain ⟨start, h2, h⟩ := Rust.bind_eq_ok h
  have hm1 := max_spec kr.2 c.RAM_START
  have hm2 := max_spec (Rust.max kr.2 c.RAM_START) t
  have hs := nextMultipleOf_spec h2 (by rw [frame_size]; decide) (by rw [frame_size]; omega)
  rw [frame_size] at hs
  obtain ⟨t2, h3, h⟩ := Rust.bind_eq_ok h
  rw [Rust.sub_ok c.ov (show (1 : UInt64).toNat ≤ (FRAME_SIZE c).toNat from
    (by decide : (1 : UInt64).toNat ≤ (4096 : UInt64).toNat))] at h3
  have e3 := Rust.ok_inj h3
  subst e3
  have e4 : FRAME_SIZE c - 1 = (4095 : UInt64) := (by decide : (4096 : UInt64) - 1 = 4095)
  rw [e4] at h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
  have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
  subst hst
  have hand := FrameBits.and_mask (Rust.min re c.RAM_END) (~~~(4095 : UInt64)) FrameBits.not_4095_low
  have hmin := min_spec re c.RAM_END
  have hm3 := max_spec (Rust.min re c.RAM_END &&& ~~~(4095 : UInt64)) start
  have hzero : ∀ a, usedBit c ({ st.POOL with start := start, «end» := Rust.max (Rust.min re c.RAM_END &&& ~~~(4095 : UInt64)) start,
      bump := start, free_list := 0, free := t4, used := Rust.Arr.repeat 0 } : Pool) a = false := by
    intro a
    exact FrameBits.testBit_zero_left _
  refine ⟨⟨show c.RAM_START.toNat ≤ start.toNat by omega, hs.1, hs.1, Nat.le_refl _, hm3.2.1, ?_,
    fun h => absurd h (Nat.lt_irrefl _), ?_, fun _ => show 0 < start.toNat by omega, fun a _ hu => ?_⟩, hzero⟩
  · show (Rust.max (Rust.min re c.RAM_END &&& ~~~(4095 : UInt64)) start).toNat % 4096 = 0
    rcases hm3.2.2 with e | e
    · rw [e]
      exact hand.1
    · rw [e]
      exact hs.1
  · show start.toNat < (Rust.max (Rust.min re c.RAM_END &&& ~~~(4095 : UInt64)) start).toNat →
      (Rust.max (Rust.min re c.RAM_END &&& ~~~(4095 : UInt64)) start).toNat ≤ c.RAM_END.toNat
    intro hlt2
    rcases hm3.2.2 with e | e
    · rw [e]
      omega
    · omega
  · rw [hzero a] at hu
    cases hu

end PtOs.Frame
