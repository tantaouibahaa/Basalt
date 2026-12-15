/-!
# Symbolic execution of straight-line code

Lemmas for running concrete instruction words on a *symbolic* state whose
PC and code are concrete (PHASE2.md 2.4):

* addresses as `BitVec.ofNat 64 A` with `A : Nat`, and the memory
  lemmas for `writeLE`/`readLE` over them: a read of the bytes just
  written, a read disjoint from a write, bytes outside a write;
* `Prefix`: the first `c` bytes of a region hold a given byte image,
  extended write by write (how a stack frame is filled);
* `IdAt`: an access translates to its own address in every state that
  agrees with a reference state on the translation registers and on
  memory outside a written region (the identity map of the kernel's text
  and stack, as a hypothesis);
* register read-over-write lemmas;
* `XState` updates (`nx`, `wrm`, `setX`, …) and one step lemma per
  instruction form: `xstep x = .normal (…)` from the fetched word, its
  decoding (by `rfl` on the literal) and the address facts.
-/

import Arm64.FpExt

namespace Arm64

/-! ## Addresses -/

theorem ofNat_add_ofNat (A B : Nat) : BitVec.ofNat 64 A + BitVec.ofNat 64 B = BitVec.ofNat 64 (A + B) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]

theorem two64_pos : 0 < 2 ^ 64 := Nat.two_pow_pos 64

/-- `P - c + x = (x - c) + 1 * P` for `c ≤ x < P`, stated for any `P` so that
`omega` never sees `2 ^ 64` as a numeral (`checker2` is slow on large ones). -/
theorem sub_add_wrap (P x c : Nat) (hx : x < P) (h : c ≤ x) : P - c + x = (x - c) + 1 * P := by omega

/-- `x - c` for `c ≤ x`, without wrap-around. -/
theorem sub_ofNat_of_le (x : BitVec 64) (c : Nat) (h : c ≤ x.toNat) :
    x - BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat - c) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hc : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hx)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hc, sub_add_wrap _ _ _ hx h,
    Nat.add_mul_mod_self_right]

/-- The distance from `a` to `x` modulo `2 ^ 64`. -/
theorem toNat_sub_of_le (x a : BitVec 64) (h : a.toNat ≤ x.toNat) : (x - a).toNat = x.toNat - a.toNat := by
  have hx := x.isLt
  rw [BitVec.toNat_sub, sub_add_wrap _ _ _ hx h, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx)

theorem sub_add_lt (P x a : Nat) (ha : a < P) (h : x < a) : P - a + x < P := by omega

theorem toNat_sub_of_lt (x a : BitVec 64) (h : x.toNat < a.toNat) : (x - a).toNat = 2 ^ 64 - a.toNat + x.toNat := by
  rw [BitVec.toNat_sub]
  exact Nat.mod_eq_of_lt (sub_add_lt _ _ _ a.isLt h)

/-- `(a + k) - a = k`. -/
theorem add_ofNat_sub (a : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) : (a + BitVec.ofNat 64 k - a).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hk

theorem toNat_ofNat_lt {A : Nat} (h : A < 2 ^ 64) : (BitVec.ofNat 64 A).toNat = A := Nat.mod_eq_of_lt h

/-! ## Bytes of a write -/

theorem writeLE_apply (m : BitVec 64 → BitVec 8) (a : BitVec 64) (v n : Nat) (x : BitVec 64) :
    writeLE m a v n x = if (x - a).toNat < n then BitVec.ofNat 8 (v >>> (8 * (x - a).toNat)) else m x := rfl

/-- Byte `k` of a write. -/
theorem writeLE_at (m : BitVec 64 → BitVec 8) (a : BitVec 64) (v n k : Nat) (hk : k < n) (h64 : k < 2 ^ 64) :
    writeLE m a v n (a + BitVec.ofNat 64 k) = BitVec.ofNat 8 (v >>> (8 * k)) := by
  rw [writeLE_apply, add_ofNat_sub a k h64]
  exact if_pos hk

theorem wrap_out (P x A n : Nat) (hx : x < P) (hA : A + n ≤ P) (hlt : P - A + x < n) (h1 : x < A) : False := by
  omega

/-- A byte outside a write (the write does not wrap around). -/
theorem writeLE_out (m : BitVec 64 → BitVec 8) (A v n : Nat) (x : BitVec 64) (hA : A + n ≤ 2 ^ 64)
    (h : x.toNat < A ∨ A + n ≤ x.toNat) : writeLE m (BitVec.ofNat 64 A) v n x = m x := by
  have hx := x.isLt
  have hn : ¬ (x - BitVec.ofNat 64 A).toNat < n := by
    intro hlt
    by_cases hA' : A < 2 ^ 64
    case neg => omega
    have ha : (BitVec.ofNat 64 A).toNat = A := Nat.mod_eq_of_lt hA'
    by_cases hle : A ≤ x.toNat
    · have h1 : (BitVec.ofNat 64 A).toNat ≤ x.toNat := by rw [ha]; exact hle
      rw [toNat_sub_of_le x _ h1, ha] at hlt
      omega
    · have h1' : x.toNat < A := by omega
      have h1 : x.toNat < (BitVec.ofNat 64 A).toNat := by rw [ha]; exact h1'
      rw [toNat_sub_of_lt x _ h1, ha] at hlt
      exact wrap_out _ _ _ _ hx hA hlt h1'
  rw [writeLE_apply]
  exact if_neg hn

/-! ## Reads -/

theorem ofNat_add_one (x : Nat) : BitVec.ofNat 64 x + 1 = BitVec.ofNat 64 (x + 1) := ofNat_add_ofNat x 1

theorem readLE_succ (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) :
    readLE mem a (n + 1) = (mem a).toNat + 256 * readLE mem (a + 1) n := rfl

theorem readLE_congr (mem mem' : BitVec 64 → BitVec 8) (A : Nat) :
    ∀ n, (∀ k, k < n → mem' (BitVec.ofNat 64 (A + k)) = mem (BitVec.ofNat 64 (A + k))) →
      readLE mem' (BitVec.ofNat 64 A) n = readLE mem (BitVec.ofNat 64 A) n := by
  intro n
  induction n generalizing A with
  | zero => intro _; rfl
  | succ n ih =>
    intro hb
    rw [readLE_succ, readLE_succ, ofNat_add_one]
    have h0 := hb 0 (Nat.succ_pos n)
    rw [Nat.add_zero] at h0
    rw [h0, ih (A + 1) (fun k hk => by
      have := hb (k + 1) (by omega)
      have e : A + 1 + k = A + (k + 1) := by omega
      rw [e]
      exact this)]

theorem shift8_succ (v j : Nat) : v >>> (8 * (j + 1)) = (v >>> (8 * j)) >>> 8 := by
  rw [← Nat.shiftRight_add]
  have : 8 * (j + 1) = 8 * j + 8 := Nat.mul_succ 8 j
  rw [this]

theorem mod_mul_split (x a b : Nat) (ha : 0 < a) (hb : 0 < b) : x % (a * b) = x % a + a * (x / a % b) := by
  have hD := Nat.mod_add_div (x / a) b
  have hx := Nat.mod_add_div x a
  have e1 : a * (x / a) = a * (x / a % b) + a * b * (x / a / b) := by
    rw [Nat.mul_assoc, ← Nat.left_distrib, hD]
  have hr : x % a < a := Nat.mod_lt x ha
  have hR : x / a % b < b := Nat.mod_lt _ hb
  have h3 : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left a hR
  have h4 : a * (x / a % b + 1) = a * (x / a % b) + a := Nat.mul_succ _ _
  have u := Nat.div_mod_unique (n := x) (m := a * b) (q := x / a / b) (r := x % a + a * (x / a % b)) (by omega)
    (by omega)
  exact u.2

/-- `x % 2^(8(n+1)) = x % 256 + 256 * ((x >>> 8) % 2^(8n))`. -/
theorem mod_byte_split (x n : Nat) : x % 2 ^ (8 * (n + 1)) = x % 256 + 256 * ((x >>> 8) % 2 ^ (8 * n)) := by
  have e : (2 : Nat) ^ (8 * (n + 1)) = 2 ^ 8 * 2 ^ (8 * n) := by
    rw [← Nat.pow_add]
    have : 8 * (n + 1) = 8 + 8 * n := by omega
    rw [this]
  rw [e, mod_mul_split x (2 ^ 8) (2 ^ (8 * n)) (Nat.two_pow_pos 8) (Nat.two_pow_pos _), Nat.shiftRight_eq]

/-- `n` bytes holding the little-endian bytes of `v` (from byte `j` on)
read back as `v`'s bytes. -/
theorem readLE_bytes (mem : BitVec 64 → BitVec 8) (A v N : Nat)
    (hb : ∀ k, k < N → mem (BitVec.ofNat 64 (A + k)) = BitVec.ofNat 8 (v >>> (8 * k))) :
    ∀ n j, j + n ≤ N → readLE mem (BitVec.ofNat 64 (A + j)) n = (v >>> (8 * j)) % 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero =>
    intro j _
    show 0 = (v >>> (8 * j)) % 2 ^ 0
    rw [Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    intro j hj
    rw [readLE_succ, hb j (by omega), ofNat_add_one, Nat.add_assoc, ih (j + 1) (by omega), shift8_succ,
      mod_byte_split, BitVec.toNat_ofNat]

/-- Reading back the `n` bytes just written. -/
theorem readLE_writeLE_same (m : BitVec 64 → BitVec 8) (A v n : Nat) (hn : n < 2 ^ 64) :
    readLE (writeLE m (BitVec.ofNat 64 A) v n) (BitVec.ofNat 64 A) n = v % 2 ^ (8 * n) := by
  have h := readLE_bytes (writeLE m (BitVec.ofNat 64 A) v n) A v n (fun k hk => by
    rw [← ofNat_add_ofNat]
    exact writeLE_at m _ v n k hk (by omega)) n 0 (by omega)
  rw [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
  exact h

/-- A read disjoint from a write. -/
theorem readLE_writeLE_disj (m : BitVec 64 → BitVec 8) (A v n B k : Nat) (hA : A + n ≤ 2 ^ 64) (hB : B + k ≤ 2 ^ 64)
    (h : B + k ≤ A ∨ A + n ≤ B) :
    readLE (writeLE m (BitVec.ofNat 64 A) v n) (BitVec.ofNat 64 B) k = readLE m (BitVec.ofNat 64 B) k := by
  apply readLE_congr
  intro j hj
  apply writeLE_out m A v n _ hA
  rw [toNat_ofNat_lt (A := B + j) (by omega)]
  omega

/-- A read of bytes that agree with another memory. -/
theorem readLE_agree (m m' : BitVec 64 → BitVec 8) (B k : Nat) (h : ∀ x : BitVec 64, B ≤ x.toNat → x.toNat < B + k → m' x = m x)
    (hB : B + k ≤ 2 ^ 64) : readLE m' (BitVec.ofNat 64 B) k = readLE m (BitVec.ofNat 64 B) k := by
  apply readLE_congr
  intro j hj
  apply h
  · rw [toNat_ofNat_lt (A := B + j) (by omega)]
    omega
  · rw [toNat_ofNat_lt (A := B + j) (by omega)]
    omega

/-! ## Filling a region -/

/-- The first `c` bytes from `F` on hold the image `E`. -/
def Prefix (m : BitVec 64 → BitVec 8) (F c : Nat) (E : Nat → BitVec 8) : Prop :=
  ∀ j, j < c → m (BitVec.ofNat 64 (F + j)) = E j

theorem prefix_zero (m : BitVec 64 → BitVec 8) (F : Nat) (E : Nat → BitVec 8) : Prefix m F 0 E :=
  fun j h => absurd h (Nat.not_succ_le_zero j)

/-- The next `n` bytes written with the image. -/
theorem prefix_write {m : BitVec 64 → BitVec 8} {F c : Nat} {E : Nat → BitVec 8} (hp : Prefix m F c E) (v n : Nat)
    (hF : F + c + n ≤ 2 ^ 64) (hv : ∀ j, j < n → BitVec.ofNat 8 (v >>> (8 * j)) = E (c + j)) :
    Prefix (writeLE m (BitVec.ofNat 64 (F + c)) v n) F (c + n) E := by
  intro j hj
  by_cases hlt : j < c
  · rw [writeLE_out m (F + c) v n _ (by omega) (by rw [toNat_ofNat_lt (A := F + j) (by omega)]; omega)]
    exact hp j hlt
  · have e : BitVec.ofNat 64 (F + j) = BitVec.ofNat 64 (F + c) + BitVec.ofNat 64 (j - c) := by
      rw [ofNat_add_ofNat]
      have : F + j = F + c + (j - c) := by omega
      rw [this]
    rw [e, writeLE_at m _ v n (j - c) (by omega) (by omega)]
    have := hv (j - c) (by omega)
    have e2 : c + (j - c) = j := by omega
    rw [e2] at this
    exact this

/-- A write outside the prefix keeps it. -/
theorem prefix_write_out {m : BitVec 64 → BitVec 8} {F c : Nat} {E : Nat → BitVec 8} (hp : Prefix m F c E)
    (A v n : Nat) (hF : F + c ≤ 2 ^ 64) (hA : A + n ≤ 2 ^ 64) (h : A + n ≤ F ∨ F + c ≤ A) :
    Prefix (writeLE m (BitVec.ofNat 64 A) v n) F c E := by
  intro j hj
  rw [writeLE_out m A v n _ hA (by rw [toNat_ofNat_lt (A := F + j) (by omega)]; omega)]
  exact hp j hj

/-- The byte image of a frame of 64-bit slots `vals 0, vals 1, …`. -/
def frameByte (vals : Nat → BitVec 64) (o : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((vals (o / 8)).toNat >>> (8 * (o % 8)))

theorem div8 (i k : Nat) (hk : k < 8) : (8 * i + k) / 8 = i := Nat.div_eq_of_lt_le (by omega) (by omega)

theorem mod8 (i k : Nat) (hk : k < 8) : (8 * i + k) % 8 = k :=
  (Nat.div_mod_unique (q := i) (r := k) hk (by omega)).2

/-- Slot `i` of a filled frame. -/
theorem readLE_frame {m : BitVec 64 → BitVec 8} {F c : Nat} {vals : Nat → BitVec 64}
    (hp : Prefix m F c (frameByte vals)) (i : Nat) (hi : 8 * i + 8 ≤ c) :
    readLE m (BitVec.ofNat 64 (F + 8 * i)) 8 = (vals i).toNat := by
  have h := readLE_bytes m (F + 8 * i) (vals i).toNat 8 (fun k hk => by
    have e : F + 8 * i + k = F + (8 * i + k) := Nat.add_assoc _ _ _
    rw [e, hp (8 * i + k) (by omega)]
    unfold frameByte
    rw [div8 i k hk, mod8 i k hk]) 8 0 (by decide)
  rw [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
  rw [h]
  exact BitVec.toNat_mod (vals i)

/-- Writing slot `i` (8 bytes) extends the prefix `8 i` to `8 i + 8`. -/
theorem prefix_slot {m : BitVec 64 → BitVec 8} {F : Nat} {vals : Nat → BitVec 64} (i : Nat)
    (hp : Prefix m F (8 * i) (frameByte vals)) (w : BitVec 64) (hw : vals i = w) (hF : F + 8 * i + 8 ≤ 2 ^ 64) :
    Prefix (writeLE m (BitVec.ofNat 64 (F + 8 * i)) w.toNat 8) F (8 * i + 8) (frameByte vals) := by
  apply prefix_write hp w.toNat 8 hF
  intro j hj
  unfold frameByte
  rw [div8 i j hj, mod8 i j hj, hw]

/-- `(a + 2 ^ s * X) / 2 ^ s % 2 ^ 8 = a / 2 ^ s % 2 ^ 8` when `X` is a multiple of `2 ^ 8`
(no `omega` on large numerals: those are slow for `checker2`). -/
theorem div_add_mul_mod (a s Y : Nat) : (a + 2 ^ s * (2 ^ 8 * Y)) / 2 ^ s % 2 ^ 8 = a / 2 ^ s % 2 ^ 8 := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.add_mul_mod_self_left]

theorem shift_lo (a b j : Nat) (_ha : a < 2 ^ 32) (hj : j < 4) :
    BitVec.ofNat 8 (a >>> (8 * j)) = BitVec.ofNat 8 (((a + 2 ^ 32 * b) % 2 ^ 64) >>> (8 * j)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq, Nat.shiftRight_eq,
    Nat.mod_two_pow_shiftRight_mod _ (show 8 * j + 8 ≤ 64 by omega)]
  have e : 2 ^ 32 * b = 2 ^ (8 * j) * (2 ^ 8 * (2 ^ (24 - 8 * j) * b)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    have : 8 * j + 8 + (24 - 8 * j) = 32 := by omega
    rw [this]
  rw [e, div_add_mul_mod]

theorem shift_hi (a b j : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hj : j < 4) :
    BitVec.ofNat 8 (b >>> (8 * j)) = BitVec.ofNat 8 (((a + 2 ^ 32 * b) % 2 ^ 64) >>> (8 * (4 + j))) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq, Nat.shiftRight_eq,
    Nat.mod_two_pow_shiftRight_mod _ (show 8 * (4 + j) + 8 ≤ 64 by omega)]
  have e : 2 ^ (8 * (4 + j)) = 2 ^ 32 * 2 ^ (8 * j) := by
    rw [← Nat.pow_add]
    have : 32 + 8 * j = 8 * (4 + j) := by omega
    rw [this]
  rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Writing slot `i` as two 4-byte halves `a` (low) and `b` (high). -/
theorem prefix_slot_halves {m : BitVec 64 → BitVec 8} {F : Nat} {vals : Nat → BitVec 64} (i : Nat)
    (hp : Prefix m F (8 * i) (frameByte vals)) (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hw : vals i = BitVec.ofNat 64 (a + 2 ^ 32 * b)) (hF : F + 8 * i + 8 ≤ 2 ^ 64) :
    Prefix (writeLE (writeLE m (BitVec.ofNat 64 (F + 8 * i)) a 4) (BitVec.ofNat 64 (F + (8 * i + 4))) b 4) F
      (8 * i + 8) (frameByte vals) := by
  have h1 := prefix_write hp a 4 (by omega) (fun j hj => by
    unfold frameByte
    rw [div8 i j (by omega), mod8 i j (by omega), hw, BitVec.toNat_ofNat]
    exact shift_lo a b j ha hj)
  have h2 := prefix_write h1 b 4 (by omega) (fun j hj => by
    unfold frameByte
    have e : 8 * i + 4 + j = 8 * i + (4 + j) := by omega
    rw [e, div8 i (4 + j) (by omega), mod8 i (4 + j) (by omega), hw, BitVec.toNat_ofNat]
    exact shift_hi a b j ha hb hj)
  exact h2

/-- `readLE` of `n + k` bytes in two parts. -/
theorem readLE_add (m : BitVec 64 → BitVec 8) (n k : Nat) :
    ∀ A, readLE m (BitVec.ofNat 64 A) (n + k) =
      readLE m (BitVec.ofNat 64 A) n + 2 ^ (8 * n) * readLE m (BitVec.ofNat 64 (A + n)) k := by
  induction n with
  | zero =>
    intro A
    show readLE m (BitVec.ofNat 64 A) (0 + k) = 0 + 1 * readLE m (BitVec.ofNat 64 (A + 0)) k
    rw [Nat.zero_add, Nat.zero_add, Nat.one_mul, Nat.add_zero]
  | succ n ih =>
    intro A
    rw [Nat.succ_add, readLE_succ, readLE_succ, ofNat_add_one, ih (A + 1)]
    have e : A + 1 + n = A + (n + 1) := by omega
    rw [e]
    have e2 : (2 : Nat) ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [e2, Nat.left_distrib, Nat.mul_assoc, Nat.add_assoc]

theorem readLE_lt (m : BitVec 64 → BitVec 8) (n : Nat) : ∀ a, readLE m a n < 2 ^ (8 * n) := by
  induction n with
  | zero => intro a; exact Nat.succ_pos 0
  | succ n ih =>
    intro a
    rw [readLE_succ]
    have h1 := (m a).isLt
    have h2 := ih (a + 1)
    have e2 : (2 : Nat) ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [e2]
    have h3 : 256 * readLE m (a + 1) n + 256 ≤ 256 * 2 ^ (8 * n) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left 256 h2
    have h1' : (m a).toNat < 256 := h1
    omega

/-- The two 32-bit halves of a 64-bit read. -/
theorem readLE_halves (m : BitVec 64 → BitVec 8) (A v : Nat) (h : readLE m (BitVec.ofNat 64 A) 8 = v) :
    readLE m (BitVec.ofNat 64 A) 4 = v % 2 ^ 32 ∧ readLE m (BitVec.ofNat 64 (A + 4)) 4 = v / 2 ^ 32 := by
  have e := readLE_add m 4 4 A
  rw [h] at e
  have l1 := readLE_lt m 4 (BitVec.ofNat 64 A)
  have q := Nat.div_mod_unique (n := v) (m := 2 ^ 32) (q := readLE m (BitVec.ofNat 64 (A + 4)) 4)
    (r := readLE m (BitVec.ofNat 64 A) 4) l1 (by rw [e, Nat.mul_comm]; exact Nat.add_comm _ _)
  exact ⟨q.2.symm, q.1.symm⟩

/-! ## Memory outside a written region; identity translation -/

/-- `m` agrees with `m0` outside the addresses `W` (by value). -/
def Agree (m m0 : BitVec 64 → BitVec 8) (W : Nat → Prop) : Prop := ∀ x : BitVec 64, ¬ W x.toNat → m x = m0 x

theorem agree_refl (m : BitVec 64 → BitVec 8) (W : Nat → Prop) : Agree m m W := fun _ _ => rfl

/-- A write inside `W` keeps the agreement. -/
theorem agree_write {m m0 : BitVec 64 → BitVec 8} {W : Nat → Prop} (h : Agree m m0 W) (A v n : Nat)
    (hA : A + n ≤ 2 ^ 64) (hW : ∀ y, A ≤ y → y < A + n → W y) : Agree (writeLE m (BitVec.ofNat 64 A) v n) m0 W := by
  intro x hx
  rw [writeLE_out m A v n x hA (by
    by_cases h1 : x.toNat < A
    · exact Or.inl h1
    · by_cases h2 : A + n ≤ x.toNat
      · exact Or.inr h2
      · exact absurd (hW x.toNat (by omega) (by omega)) hx)]
  exact h x hx

/-- Bytes outside `W` read as in `m0`. -/
theorem readLE_of_agree {m m0 : BitVec 64 → BitVec 8} {W : Nat → Prop} (h : Agree m m0 W) (B k : Nat)
    (hB : B + k ≤ 2 ^ 64) (hW : ∀ y, B ≤ y → y < B + k → ¬ W y) :
    readLE m (BitVec.ofNat 64 B) k = readLE m0 (BitVec.ofNat 64 B) k :=
  readLE_agree m0 m B k (fun x h1 h2 => h x (hW x.toNat h1 h2)) hB

/-- `acc` at `va` translates to `va` in every state that agrees with `s0` on
the registers translation reads (`SCTLR_EL1`, `TCR_EL1`, `TTBR0_EL1`,
`MAIR_EL1`, the EL) and on memory outside `W`: the identity map of
`va`, with the page tables outside `W`. -/
def IdAt (s0 : State) (W : Nat → Prop) (acc : AccType) (va : BitVec 64) : Prop :=
  ∀ s : State, s.sys.SCTLR_EL1 = s0.sys.SCTLR_EL1 → s.sys.TCR_EL1 = s0.sys.TCR_EL1 →
    s.sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 → s.sys.MAIR_EL1 = s0.sys.MAIR_EL1 → s.PSTATE.EL = s0.PSTATE.EL →
    Agree s.mem s0.mem W → ∃ d, translate s acc va = .ok va d

/-- With the MMU off every address below `2 ^ 48` is the identity: `IdAt`
is satisfiable. -/
theorem idAt_mmu_off (s0 : State) (W : Nat → Prop) (acc : AccType) (va : BitVec 64)
    (hM : bit s0.sys.SCTLR_EL1 0 = false) (hva : va.toNat < 2 ^ 48) : IdAt s0 W acc va := by
  intro s h1 _ _ _ _ _
  have hs : va.toNat >>> 48 = 0 := by
    rw [Nat.shiftRight_eq]
    exact Nat.div_eq_of_lt hva
  refine ⟨acc != .FETCH, ?_⟩
  unfold translate translateUsing
  rw [h1, hM, hs]
  rfl

/-! ## Registers -/

theorem rXSP_31 (s : State) (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true) : s.rXSP 31 = s.SP_EL1 := by
  unfold State.rXSP State.rSP
  rw [hEL]
  show (if s.PSTATE.SPSel then s.SP_EL1 else s.SP_EL0) = _
  rw [hSP]
  rfl

theorem wXSP_31 (s : State) (v : BitVec 64) (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true) :
    s.wXSP 31 v = { s with SP_EL1 := v } := by
  unfold State.wXSP State.wSP
  rw [hEL]
  show (if s.PSTATE.SPSel then { s with SP_EL1 := v } else { s with SP_EL0 := v }) = _
  rw [hSP]
  rfl

theorem rXSP_lt (s : State) (n : Nat) (h : n < 31) : s.rXSP n = s.rX n := by
  unfold State.rXSP State.rX
  rw [dif_pos h, dif_pos h]

theorem wXSP_lt (s : State) (n : Nat) (v : BitVec 64) (h : n < 31) : s.wXSP n v = s.wX n v := by
  unfold State.wXSP
  exact if_pos h

theorem rX_wX_same (s : State) (n : Nat) (v : BitVec 64) (h : n < 31) : (s.wX n v).rX n = v := by
  unfold State.wX State.rX
  rw [dif_pos h, dif_pos h]
  exact if_pos rfl

theorem rX_wX_ne (s : State) (n j : Nat) (v : BitVec 64) (h : j ≠ n) : (s.wX n v).rX j = s.rX j := by
  unfold State.wX
  by_cases hn : n < 31
  · rw [dif_pos hn]
    unfold State.rX
    by_cases hj : j < 31
    · rw [dif_pos hj, dif_pos hj]
      exact if_neg (fun e => h (congrArg (fun (f : Fin 31) => f.val) e))
    · rw [dif_neg hj, dif_neg hj]
  · rw [dif_neg hn]

theorem storeVal_8 (s : State) (t : Nat) : storeVal s t 8 = (s.rX t).toNat := BitVec.toNat_mod (s.rX t)

theorem loadExt_8 (v : BitVec 64) : loadExt 8 false 64 v.toNat = v := by
  show BitVec.ofNat 64 (v.toNat % 2 ^ 64) = v
  rw [BitVec.toNat_mod, BitVec.ofNat_toNat]

theorem loadExt_4 (r : Nat) (h : r < 2 ^ 32) : loadExt 4 false 32 r = BitVec.ofNat 64 r := by
  show BitVec.ofNat 64 (r % 2 ^ 32) = _
  rw [Nat.mod_eq_of_lt h]

/-- `ORR Xd, XZR, Xm` (`MOV Xd, Xm`) moves `Xm`. -/
theorem orr_mov (v : BitVec 64) : (0 : BitVec 64) ||| BitVec.ofNat 64 (shiftW 64 v.toNat .LSL 0) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_zero, Nat.zero_lor, BitVec.toNat_ofNat]
  show (BitVec.ofNat 64 v.toNat <<< (0 : Nat)).toNat % 2 ^ 64 = v.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_zero, BitVec.toNat_ofNat, BitVec.toNat_mod, BitVec.toNat_mod,
    BitVec.toNat_mod]

/-! ## Memory accesses under the identity -/

theorem alignFault_none (s : State) (va : BitVec 64) (bytes : Nat) (acc : AccType) (h : va.toNat % bytes = 0) :
    alignFault s va bytes false acc = .none := by
  unfold alignFault
  rw [h]
  cases bit s.sys.SCTLR_EL1 1 <;> rfl

theorem memWrite_id (tr : Translator) (s : State) (va : BitVec 64) (bytes v : Nat) (hal : va.toNat % bytes = 0)
    (ht : ∃ d, tr .WRITE va = .ok va d) :
    memWrite tr s va bytes v false = .ok { s with mem := writeLE s.mem va v bytes } := by
  obtain ⟨d, hd⟩ := ht
  unfold memWrite
  rw [alignFault_none s va bytes .WRITE hal, hal, hd]
  rfl

theorem memRead_id (tr : Translator) (s : State) (va : BitVec 64) (bytes : Nat) (hal : va.toNat % bytes = 0)
    (ht : ∃ d, tr .READ va = .ok va d) : memRead tr s va bytes false = .ok (readLE s.mem va bytes) := by
  obtain ⟨d, hd⟩ := ht
  unfold memRead
  rw [alignFault_none s va bytes .READ hal, hal, hd]
  rfl

/-! ## The fetch -/

theorem fetch_id (s : State) (w : BitVec 32) (hal : s.PC.toNat % 4 = 0) (ht : ∃ d, translate s .FETCH s.PC = .ok s.PC d)
    (hw : readLE s.mem s.PC 4 = w.toNat) : fetch (translate s) s = .ok w := by
  obtain ⟨d, hd⟩ := ht
  unfold fetch
  rw [hal]
  show (match translate s .FETCH s.PC with
    | .fault f => .exc (.INSTR_ABORT f)
    | .ok pa _ => .ok (BitVec.ofNat 32 (readLE s.mem pa 4)) : Res (BitVec 32)) = _
  rw [hd]
  show Res.ok (BitVec.ofNat 32 (readLE s.mem s.PC 4)) = _
  rw [hw, BitVec.ofNat_toNat]

/-- The fetch of a code word at `pc`, in a state whose translation and
code agree with `s0`'s. -/
theorem fetch_of (s0 s : State) (W : Nat → Prop) (pc : BitVec 64) (w : BitVec 32) (hpc : s.PC = pc)
    (h1 : s.sys.SCTLR_EL1 = s0.sys.SCTLR_EL1) (h2 : s.sys.TCR_EL1 = s0.sys.TCR_EL1)
    (h3 : s.sys.TTBR0_EL1 = s0.sys.TTBR0_EL1) (h4 : s.sys.MAIR_EL1 = s0.sys.MAIR_EL1) (h5 : s.PSTATE.EL = s0.PSTATE.EL)
    (hag : Agree s.mem s0.mem W) (htr : IdAt s0 W .FETCH pc) (hal : pc.toNat % 4 = 0)
    (hW : ∀ y, pc.toNat ≤ y → y < pc.toNat + 4 → ¬ W y) (hpc64 : pc.toNat + 4 ≤ 2 ^ 64)
    (hcode : readLE s0.mem pc 4 = w.toNat) : fetch (translate s) s = .ok w := by
  apply fetch_id
  · rw [hpc]; exact hal
  · rw [hpc]; exact htr s h1 h2 h3 h4 h5 hag
  · rw [hpc, ← BitVec.ofNat_toNat pc, readLE_of_agree hag pc.toNat 4 hpc64 hW, BitVec.ofNat_toNat]
    exact hcode

/-! ## Steps -/

/-- A core instruction: `xstep` is the model's execution of the decoded word. -/
theorem xstep_exec (x : XState) (w : BitVec 32) (i : Instr) (s' : State) (hf : fetch (translate x.core) x.core = .ok w)
    (hIL : x.core.PSTATE.IL = false) (hfp : decodeFpPair w = .none) (hd : decode w = i)
    (he : exec false (translate x.core) i x.core = .ok s') : xstep x = .normal ⟨s', x.V⟩ := by
  rw [xstep_of_core x w hf hfp]
  unfold step stepWith
  rw [hf]
  unfold execWord
  rw [hIL]
  show XStepResult.ofCore (match exec false (translate x.core) (decode w) x.core with
    | .ok s' => .normal s'
    | .exc e => .exception e (takeException x.core e)) x.V = _
  rw [hd, he]
  rfl

/-- A SIMD&FP pair. -/
theorem xstep_fp (x : XState) (w : BitVec 32) (i : FpPair) (x' : XState) (hf : fetch (translate x.core) x.core = .ok w)
    (hIL : x.core.PSTATE.IL = false) (hd : decodeFpPair w = .some i)
    (he : execFpPair (translate x.core) i x = .ok x') : xstep x = .normal x' := by
  unfold xstep
  rw [hf]
  show (match decodeFpPair w with
    | .none => XStepResult.ofCore (execWord false (translate x.core) w x.core) x.V
    | .some i =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hd]
  show (if x.core.PSTATE.IL then XStepResult.exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hIL]
  show (match execFpPair (translate x.core) i x with
        | .ok x' => XStepResult.normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [he]

/-! ## Instruction forms

Each lemma gives the result of one instruction form as a record update
whose new values are parameters (`v`, `a`, …) tied to the state by
hypotheses, so that a chain of steps describes its states by explicit
terms. -/

theorem exec_subSP (tr : Translator) (s : State) (imm : BitVec 64) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) :
    exec false tr (.ADD_SUB_IMM true true false 31 31 imm) s = .ok { s with SP_EL1 := s.SP_EL1 - imm, PC := s.PC + 4 } := by
  show Res.ok (State.next (s.wXSP 31 (BitVec.adc (s.rXSP 31) (~~~imm) true).1)) = _
  rw [rXSP_31 s hEL hSP, wXSP_31 s _ hEL hSP, BitVec.adc_sub_fst]
  rfl

theorem exec_addSP (tr : Translator) (s : State) (imm : BitVec 64) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) :
    exec false tr (.ADD_SUB_IMM true false false 31 31 imm) s = .ok { s with SP_EL1 := s.SP_EL1 + imm, PC := s.PC + 4 } := by
  show Res.ok (State.next (s.wXSP 31 (BitVec.adc (s.rXSP 31) imm false).1)) = _
  rw [rXSP_31 s hEL hSP, wXSP_31 s _ hEL hSP, BitVec.adc_false_fst]
  rfl

/-- `MOV Xd, SP`. -/
theorem exec_movFromSP (tr : Translator) (s : State) (d : Nat) (hd : d < 31) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) :
    exec false tr (.ADD_SUB_IMM true false false d 31 0) s = .ok (s.wX d s.SP_EL1).next := by
  show Res.ok (State.next (s.wXSP d (BitVec.adc (s.rXSP 31) 0 false).1)) = _
  rw [rXSP_31 s hEL hSP, wXSP_lt s d _ hd, BitVec.adc_false_fst, BitVec.add_zero]

/-- `MOV SP, Xn`. -/
theorem exec_movToSP (tr : Translator) (s : State) (n : Nat) (hn : n < 31) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) :
    exec false tr (.ADD_SUB_IMM true false false 31 n 0) s = .ok { s with SP_EL1 := s.rX n, PC := s.PC + 4 } := by
  show Res.ok (State.next (s.wXSP 31 (BitVec.adc (s.rXSP n) 0 false).1)) = _
  rw [rXSP_lt s n hn, wXSP_31 s _ hEL hSP, BitVec.adc_false_fst, BitVec.add_zero]
  rfl

/-- `MOV Xd, Xm` (`ORR Xd, XZR, Xm`). -/
theorem exec_movReg (tr : Translator) (s : State) (d m : Nat) :
    exec false tr (.LOGICAL_SHIFT true .ORR false false d 31 m .LSL 0) s = .ok (s.wX d (s.rX m)).next := by
  show Res.ok (State.next (s.wX d ((0 : BitVec 64) ||| BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL 0)))) = _
  rw [orr_mov]

/-- `STP Xt, Xt2, [Xn|SP, #off]` and `STP Wt, Wt2, …` (`size` 3 or 2). -/
theorem exec_stp (tr : Translator) (s : State) (size t t2 n : Nat) (off a a2 : BitVec 64)
    (ha : s.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 (2 ^ size) = a2)
    (hal : a.toNat % 2 ^ size = 0) (hal2 : a2.toNat % 2 ^ size = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) (ht2 : ∃ d, tr .WRITE a2 = .ok a2 d) :
    exec false tr (.LDST_PAIR .STORE size false t t2 n off false false) s =
      .ok { s with mem := writeLE (writeLE s.mem a (storeVal s t (2 ^ size)) (2 ^ size)) a2 (storeVal s t2 (2 ^ size)) (2 ^ size),
                   PC := s.PC + 4 } := by
  show ((memWrite tr s (s.rXSP n + off) (2 ^ size) (storeVal s t (2 ^ size)) false).bind fun s1 =>
    (memWrite tr s1 (s.rXSP n + off + BitVec.ofNat 64 (2 ^ size)) (2 ^ size) (storeVal s t2 (2 ^ size)) false).bind
      fun s2 => Res.ok (State.next (if false then s2.wXSP n (s.rXSP n + off) else s2))) = _
  rw [ha, ha2, memWrite_id tr s a _ _ hal ht]
  show ((memWrite tr { s with mem := writeLE s.mem a (storeVal s t (2 ^ size)) (2 ^ size) } a2 (2 ^ size)
      (storeVal s t2 (2 ^ size)) false).bind fun s2 => Res.ok (State.next s2)) = _
  rw [memWrite_id tr _ a2 _ _ hal2 ht2]
  rfl

/-- `STR Xt, [Xn|SP, #off]`. -/
theorem exec_str (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64) (ha : s.rXSP n + off = a)
    (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.LDST .STORE 3 false 64 t n (.imm off false false) false) s =
      .ok { s with mem := writeLE s.mem a (storeVal s t 8) 8, PC := s.PC + 4 } := by
  show ((memWrite tr s (s.rXSP n + off) 8 (storeVal s t 8) false).bind fun s1 => Res.ok (State.next s1)) = _
  rw [ha, memWrite_id tr s a _ _ hal ht]
  rfl

/-- `LDP Xt, Xt2, [Xn|SP, #off]` (`size` 3, 64-bit) or `LDP Wt, Wt2, …`
(`size` 2, zero-extended). -/
theorem exec_ldp (tr : Translator) (s : State) (size t t2 n : Nat) (off a a2 : BitVec 64)
    (ha : s.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 (2 ^ size) = a2)
    (hal : a.toNat % 2 ^ size = 0) (hal2 : a2.toNat % 2 ^ size = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) :
    exec false tr (.LDST_PAIR .LOAD size false t t2 n off false false) s =
      .ok ((s.wX t (loadExt (2 ^ size) false (if size == 3 then 64 else 32) (readLE s.mem a (2 ^ size)))).wX t2
        (loadExt (2 ^ size) false (if size == 3 then 64 else 32) (readLE s.mem a2 (2 ^ size)))).next := by
  show ((memRead tr s (s.rXSP n + off) (2 ^ size) false).bind fun v1 =>
    (memRead tr s (s.rXSP n + off + BitVec.ofNat 64 (2 ^ size)) (2 ^ size) false).bind fun v2 =>
      Res.ok (State.next ((s.wX t (loadExt (2 ^ size) false (if size == 3 || false then 64 else 32) v1)).wX t2
        (loadExt (2 ^ size) false (if size == 3 || false then 64 else 32) v2)))) = _
  rw [ha, ha2, memRead_id tr s a _ hal ht, memRead_id tr s a2 _ hal2 ht2]
  cases size == 3 <;> rfl

/-- `LDR Xt, [Xn|SP, #off]` with `n ≠ t`. -/
theorem exec_ldr (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64) (hnt : (n == t && n != 31) = false)
    (ha : s.rXSP n + off = a) (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDST .LOAD 3 false 64 t n (.imm off false false) false) s =
      .ok (s.wX t (loadExt 8 false 64 (readLE s.mem a 8))).next := by
  show ((memRead tr s (s.rXSP n + off) 8 false).bind fun v =>
    Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 8 false 64 v) else s.wX t (loadExt 8 false 64 v)))) = _
  rw [ha, memRead_id tr s a _ hal ht]
  cases (n == t && n != 31) <;> rfl

/-- `MRS Xt, <reg>` at EL1. -/
theorem exec_mrs (tr : Translator) (s : State) (t key : Nat) (v : BitVec 64) (hEL : s.PSTATE.EL = .EL1)
    (hv : sysRead s key = .some v) : exec false tr (.MRS t key) s = .ok (s.wX t v).next := by
  unfold exec sysGate
  rw [hEL]
  show (match sysRead s key with
    | .some v => Res.ok (s.wX t v).next
    | .none => .exc .UNDEFINED : Res State) = _
  rw [hv]

/-- `MSR <reg>, Xt` at EL1. -/
theorem exec_msr (tr : Translator) (s s' : State) (t key : Nat) (hEL : s.PSTATE.EL = .EL1)
    (hv : sysWrite s key (s.rX t) = .some s') : exec false tr (.MSR_REG key t) s = .ok s'.next := by
  unfold exec sysGate
  rw [hEL]
  show (match sysWrite s key (s.rX t) with
    | .some s' => Res.ok s'.next
    | .none => .exc .UNDEFINED : Res State) = _
  rw [hv]

/-- `RET` (`RET X30`). -/
theorem exec_ret (tr : Translator) (s : State) : exec false tr (.BRANCH_REG .RET 30) s = .ok { s with PC := s.rX 30 } := rfl

theorem loadExt_8' (r : Nat) : loadExt 8 false 64 r = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  show r % 2 ^ 64 % 2 ^ 64 = r % 2 ^ 64
  rw [Nat.mod_mod]

/-- `STP Xt, Xt2, [Xn|SP, #off]` storing the values `v1`, `v2`. -/
theorem exec_stpX (tr : Translator) (s : State) (t t2 n : Nat) (off a a2 v1 v2 : BitVec 64)
    (ha : s.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 8 = a2) (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) (ht2 : ∃ d, tr .WRITE a2 = .ok a2 d) (hv1 : s.rX t = v1) (hv2 : s.rX t2 = v2) :
    exec false tr (.LDST_PAIR .STORE 3 false t t2 n off false false) s =
      .ok { s with mem := writeLE (writeLE s.mem a v1.toNat 8) a2 v2.toNat 8, PC := s.PC + 4 } := by
  rw [exec_stp tr s 3 t t2 n off a a2 ha ha2 hal hal2 ht ht2]
  show Res.ok { s with mem := writeLE (writeLE s.mem a (storeVal s t 8) 8) a2 (storeVal s t2 8) 8, PC := s.PC + 4 } = _
  rw [storeVal_8, storeVal_8, hv1, hv2]

/-- `STP Wt, Wt2, [Xn|SP, #off]` storing the values `v1`, `v2`. -/
theorem exec_stpW (tr : Translator) (s : State) (t t2 n : Nat) (off a a2 : BitVec 64) (v1 v2 : Nat)
    (ha : s.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 4 = a2) (hal : a.toNat % 4 = 0) (hal2 : a2.toNat % 4 = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) (ht2 : ∃ d, tr .WRITE a2 = .ok a2 d) (hv1 : storeVal s t 4 = v1)
    (hv2 : storeVal s t2 4 = v2) :
    exec false tr (.LDST_PAIR .STORE 2 false t t2 n off false false) s =
      .ok { s with mem := writeLE (writeLE s.mem a v1 4) a2 v2 4, PC := s.PC + 4 } := by
  rw [exec_stp tr s 2 t t2 n off a a2 ha ha2 hal hal2 ht ht2]
  show Res.ok { s with mem := writeLE (writeLE s.mem a (storeVal s t 4) 4) a2 (storeVal s t2 4) 4, PC := s.PC + 4 } = _
  rw [hv1, hv2]

/-- `STR Xt, [Xn|SP, #off]` storing the value `v`. -/
theorem exec_strX (tr : Translator) (s : State) (t n : Nat) (off a v : BitVec 64) (ha : s.rXSP n + off = a)
    (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .WRITE a = .ok a d) (hv : s.rX t = v) :
    exec false tr (.LDST .STORE 3 false 64 t n (.imm off false false) false) s =
      .ok { s with mem := writeLE s.mem a v.toNat 8, PC := s.PC + 4 } := by
  rw [exec_str tr s t n off a ha hal ht, storeVal_8, hv]

/-- `LDP Xt, Xt2, [Xn|SP, #off]` loading the 8-byte values `r1`, `r2`. -/
theorem exec_ldpX (tr : Translator) (s : State) (t t2 n : Nat) (off a a2 : BitVec 64) (r1 r2 : Nat)
    (ha : s.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 8 = a2) (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) (hr1 : readLE s.mem a 8 = r1)
    (hr2 : readLE s.mem a2 8 = r2) :
    exec false tr (.LDST_PAIR .LOAD 3 false t t2 n off false false) s =
      .ok ((s.wX t (BitVec.ofNat 64 r1)).wX t2 (BitVec.ofNat 64 r2)).next := by
  rw [exec_ldp tr s 3 t t2 n off a a2 ha ha2 hal hal2 ht ht2]
  show Res.ok ((s.wX t (loadExt 8 false 64 (readLE s.mem a 8))).wX t2 (loadExt 8 false 64 (readLE s.mem a2 8))).next = _
  rw [loadExt_8', loadExt_8', hr1, hr2]

/-- `LDP Wt, Wt2, [Xn|SP, #off]` loading the 4-byte values `r1`, `r2`. -/
theorem exec_ldpW (tr : Translator) (s : State) (t t2 n : Nat) (off a a2 : BitVec 64) (r1 r2 : Nat)
    (ha : s.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 4 = a2) (hal : a.toNat % 4 = 0) (hal2 : a2.toNat % 4 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) (hr1 : readLE s.mem a 4 = r1)
    (hr2 : readLE s.mem a2 4 = r2) :
    exec false tr (.LDST_PAIR .LOAD 2 false t t2 n off false false) s =
      .ok ((s.wX t (BitVec.ofNat 64 r1)).wX t2 (BitVec.ofNat 64 r2)).next := by
  rw [exec_ldp tr s 2 t t2 n off a a2 ha ha2 hal hal2 ht ht2]
  show Res.ok ((s.wX t (loadExt 4 false 32 (readLE s.mem a 4))).wX t2 (loadExt 4 false 32 (readLE s.mem a2 4))).next = _
  rw [loadExt_4 _ (readLE_lt s.mem 4 a), loadExt_4 _ (readLE_lt s.mem 4 a2), hr1, hr2]

/-- `LDR Xt, [Xn|SP, #off]` (`n ≠ t`) loading the 8-byte value `r`. -/
theorem exec_ldrX (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64) (r : Nat)
    (hnt : (n == t && n != 31) = false) (ha : s.rXSP n + off = a) (hal : a.toNat % 8 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (hr : readLE s.mem a 8 = r) :
    exec false tr (.LDST .LOAD 3 false 64 t n (.imm off false false) false) s = .ok (s.wX t (BitVec.ofNat 64 r)).next := by
  rw [exec_ldr tr s t n off a hnt ha hal ht, loadExt_8', hr]

/-! ## SIMD&FP pairs -/

theorem execFp_stp (tr : Translator) (x : XState) (t t2 n : Nat) (off a a2 : BitVec 64)
    (ha : x.core.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 8 = a2) (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) (ht2 : ∃ d, tr .WRITE a2 = .ok a2 d) :
    execFpPair tr { load := false, q := false, t := t, t2 := t2, n := n, off := off } x =
      .ok ⟨{ x.core with mem := writeLE (writeLE x.core.mem a (x.rD t).toNat 8) a2 (x.rD t2).toNat 8,
                         PC := x.core.PC + 4 }, x.V⟩ := by
  show ((memWrite tr x.core (x.core.rXSP n + off) 8 (x.rD t).toNat false).bind fun s1 =>
    (memWrite tr s1 (x.core.rXSP n + off + BitVec.ofNat 64 8) 8 (x.rD t2).toNat false).bind fun s2 =>
      Res.ok ({ core := s2.next, V := x.V } : XState)) = _
  rw [ha, ha2, memWrite_id tr x.core a _ _ hal ht]
  show ((memWrite tr { x.core with mem := writeLE x.core.mem a (x.rD t).toNat 8 } a2 8 (x.rD t2).toNat false).bind
    fun s2 => Res.ok ({ core := s2.next, V := x.V } : XState)) = _
  rw [memWrite_id tr _ a2 _ _ hal2 ht2]
  rfl

theorem execFp_ldp (tr : Translator) (x : XState) (t t2 n : Nat) (off a a2 : BitVec 64) (r1 r2 : Nat)
    (ha : x.core.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 8 = a2) (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) (hr1 : readLE x.core.mem a 8 = r1)
    (hr2 : readLE x.core.mem a2 8 = r2) :
    execFpPair tr { load := true, q := false, t := t, t2 := t2, n := n, off := off } x =
      .ok { core := x.core.next, V := ((x.wD t (BitVec.ofNat 64 r1)).wD t2 (BitVec.ofNat 64 r2)).V } := by
  show ((memRead tr x.core (x.core.rXSP n + off) 8 false).bind fun v1 =>
    (memRead tr x.core (x.core.rXSP n + off + BitVec.ofNat 64 8) 8 false).bind fun v2 =>
      Res.ok ({ core := x.core.next, V := ((x.wD t (BitVec.ofNat 64 v1)).wD t2 (BitVec.ofNat 64 v2)).V } : XState)) = _
  rw [ha, ha2, memRead_id tr x.core a _ hal ht, memRead_id tr x.core a2 _ hal2 ht2, hr1, hr2]
  rfl

/-- `Xn|SP` (as SP at EL1h) plus an offset, as a `Nat` address. -/
theorem addr_sp (s : State) (B o : Nat) (off : BitVec 64) (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true)
    (hs : s.SP_EL1 = BitVec.ofNat 64 B) (ho : off = BitVec.ofNat 64 o) : s.rXSP 31 + off = BitVec.ofNat 64 (B + o) := by
  rw [rXSP_31 s hEL hSP, hs, ho, ofNat_add_ofNat]

theorem addr_add (B o k : Nat) : BitVec.ofNat 64 (B + o) + BitVec.ofNat 64 k = BitVec.ofNat 64 (B + (o + k)) := by
  rw [ofNat_add_ofNat, Nat.add_assoc]

end Arm64
