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

/-- `x - c` for `c ≤ x`, without wrap-around. -/
theorem sub_ofNat_of_le (x : BitVec 64) (c : Nat) (h : c ≤ x.toNat) :
    x - BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat - c) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hc : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hc]
  have e : 2 ^ 64 - c + x.toNat = (x.toNat - c) + 1 * 2 ^ 64 := by omega
  rw [e, Nat.add_mul_mod_self_right]

/-- The distance from `a` to `x` modulo `2 ^ 64`. -/
theorem toNat_sub_of_le (x a : BitVec 64) (h : a.toNat ≤ x.toNat) : (x - a).toNat = x.toNat - a.toNat := by
  have hx := x.isLt
  rw [BitVec.toNat_sub]
  have e : 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 1 * 2 ^ 64 := by omega
  rw [e, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem toNat_sub_of_lt (x a : BitVec 64) (h : x.toNat < a.toNat) : (x - a).toNat = 2 ^ 64 - a.toNat + x.toNat := by
  have ha := a.isLt
  rw [BitVec.toNat_sub]
  exact Nat.mod_eq_of_lt (by omega)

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
    · have h1 : x.toNat < (BitVec.ofNat 64 A).toNat := by rw [ha]; omega
      rw [toNat_sub_of_lt x _ h1, ha] at hlt
      omega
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

theorem shift_lo (a b j : Nat) (ha : a < 2 ^ 32) (hj : j < 4) :
    BitVec.ofNat 8 (a >>> (8 * j)) = BitVec.ofNat 8 (((a + 2 ^ 32 * b) % 2 ^ 64) >>> (8 * j)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq, Nat.shiftRight_eq]
  have ha' : a < 4294967296 := ha
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with h | h | h | h <;> rw [h]
  · show a / 1 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 1 % 256
    omega
  · show a / 256 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 256 % 256
    omega
  · show a / 65536 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 65536 % 256
    omega
  · show a / 16777216 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 16777216 % 256
    omega

theorem shift_hi (a b j : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hj : j < 4) :
    BitVec.ofNat 8 (b >>> (8 * j)) = BitVec.ofNat 8 (((a + 2 ^ 32 * b) % 2 ^ 64) >>> (8 * (4 + j))) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq, Nat.shiftRight_eq]
  have ha' : a < 4294967296 := ha
  have hb' : b < 4294967296 := hb
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with h | h | h | h <;> rw [h]
  · show b / 1 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 4294967296 % 256
    omega
  · show b / 256 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 1099511627776 % 256
    omega
  · show b / 65536 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 281474976710656 % 256
    omega
  · show b / 16777216 % 256 = (a + 4294967296 * b) % 18446744073709551616 / 72057594037927936 % 256
    omega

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

end Arm64
