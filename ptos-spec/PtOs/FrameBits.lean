/-!
# Bits of the frame allocator's bitmap words

The allocator (`src/mem/frame.rs:47-69`) tests, sets and clears bit `b`
of a `u64` word with `w & (1 << b)`, `w | (1 << b)` and `w & !(1 << b)`.
These are the facts about such words the refinement proof uses.
-/

import UInt

namespace PtOs.FrameBits

theorem testBit_zero_left (i : Nat) : Nat.testBit 0 i = false := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq, Nat.zero_div]
  rfl

/-- A number whose bits are all clear is `0`. -/
theorem eq_zero_of_testBit : ∀ (n x : Nat), x < n → (∀ i, Nat.testBit x i = false) → x = 0 := by
  intro n
  induction n with
  | zero => intro x hx _; omega
  | succ n ih =>
    intro x hx hb
    by_cases hx0 : x = 0
    · exact hx0
    have h0 : x % 2 = 0 := by
      have := hb 0
      rw [Nat.testBit_zero] at this
      have := of_decide_eq_false this
      omega
    have hh : x / 2 = 0 := by
      refine ih (x / 2) (by omega) (fun i => ?_)
      rw [← Nat.testBit_succ]
      exact hb (i + 1)
    omega

theorem testBit_two_pow : ∀ (b i : Nat), Nat.testBit (2 ^ b) i = decide (i = b) := by
  intro b
  induction b with
  | zero =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.testBit_succ]
      show Nat.testBit (1 / 2) i = decide (i + 1 = 0)
      rw [show (1 : Nat) / 2 = 0 by decide, testBit_zero_left]
      exact (decide_eq_false (by omega)).symm
  | succ b ih =>
    intro i
    have e : 2 ^ (b + 1) = 2 * 2 ^ b + 0 := by rw [Nat.two_pow_succ]; omega
    cases i with
    | zero =>
      rw [Nat.testBit_zero, e, Nat.two_mul_add_mod_two (by omega)]
      rfl
    | succ i =>
      rw [Nat.testBit_succ, e, Nat.two_mul_add_div_two (by omega), ih i]
      exact Nat.decide_eq_decide ⟨fun h => by omega, fun h => by omega⟩

/-- The bits of `2 ^ n - 1 - x` (`~~~x` on `n` bits). -/
theorem testBit_compl : ∀ (n x i : Nat), x < 2 ^ n → Nat.testBit (2 ^ n - 1 - x) i = (decide (i < n) && !Nat.testBit x i) := by
  intro n
  induction n with
  | zero =>
    intro x i hx
    have : x = 0 := by
      have : (2 : Nat) ^ 0 = 1 := rfl
      omega
    subst this
    rw [show (2 : Nat) ^ 0 - 1 - 0 = 0 by decide, testBit_zero_left]
    rw [decide_eq_false (by omega)]
    rfl
  | succ n ih =>
    intro x i hx0
    show Nat.testBit (2 ^ (n + 1) - 1 - x) i = (decide (i < n + 1) && !Nat.testBit x i)
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.two_pow_succ n
    have hx : x < 2 * 2 ^ n := by rw [← hp]; exact hx0
    have hr : x % 2 ≤ 1 := Nat.mod_two_le x
    have hq : x / 2 < 2 ^ n := by omega
    have e : 2 ^ (n + 1) - 1 - x = 2 * (2 ^ n - 1 - x / 2) + (1 - x % 2) := by omega
    cases i with
    | zero =>
      rw [e, Nat.testBit_zero, Nat.two_mul_add_mod_two (by omega), Nat.testBit_zero]
      rw [decide_eq_true (show 0 < n + 1 by omega)]
      rcases Nat.mod_two_cases x with h | h
      · rw [h]; rfl
      · rw [h]; rfl
    | succ i =>
      rw [e, Nat.testBit_succ, Nat.two_mul_add_div_two (by omega), ih (x / 2) i hq, Nat.testBit_succ]
      rw [Nat.decide_eq_decide (show i < n ↔ i + 1 < n + 1 from ⟨fun h => by omega, fun h => by omega⟩)]

/-! ## `u64` words -/

theorem toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

/-- `x & (1 << b) != 0` tests bit `b`. -/
theorem and_two_pow_ne_zero (x : UInt64) (m : UInt64) (b : Nat) (hm : m.toNat = 2 ^ b) :
    decide ((x &&& m) ≠ 0) = Nat.testBit x.toNat b := by
  cases hb : Nat.testBit x.toNat b with
  | true =>
    apply decide_eq_true
    intro h
    have h1 : (x &&& m).toNat = x.toNat &&& m.toNat := rfl
    have h2 : Nat.testBit (x &&& m).toNat b = true := by
      rw [h1, Nat.testBit_land, hm, testBit_two_pow, hb, decide_eq_true rfl]
      rfl
    rw [h] at h2
    have : Nat.testBit (0 : UInt64).toNat b = false := testBit_zero_left b
    rw [this] at h2
    cases h2
  | false =>
    apply decide_eq_false
    intro h
    apply h
    apply UInt64.eq_of_toNat_eq
    have h1 : (x &&& m).toNat = x.toNat &&& m.toNat := rfl
    rw [h1]
    refine eq_zero_of_testBit (2 ^ 64) _ (Nat.land_lt_two_pow (toNat_lt x) (toNat_lt m)) (fun i => ?_)
    rw [Nat.testBit_land, hm, testBit_two_pow]
    by_cases hi : i = b
    · subst hi; rw [hb]; rfl
    · rw [decide_eq_false hi]
      cases Nat.testBit x.toNat i <;> rfl

/-- `x | (1 << b)` sets bit `b`. -/
theorem testBit_or_two_pow (x m : UInt64) (b : Nat) (hm : m.toNat = 2 ^ b) (i : Nat) :
    Nat.testBit (x ||| m).toNat i = (Nat.testBit x.toNat i || decide (i = b)) := by
  show Nat.testBit (x.toNat ||| m.toNat) i = _
  rw [Nat.testBit_lor, hm, testBit_two_pow]

/-- `x & !(1 << b)` clears bit `b`. -/
theorem testBit_and_not_two_pow (x m : UInt64) (b : Nat) (hm : m.toNat = 2 ^ b) (i : Nat) :
    Nat.testBit (x &&& ~~~m).toNat i = (Nat.testBit x.toNat i && !decide (i = b)) := by
  show Nat.testBit (x.toNat &&& (2 ^ 64 - 1 - m.toNat)) i = _
  rw [Nat.testBit_land, testBit_compl 64 m.toNat i (toNat_lt m), hm, testBit_two_pow]
  by_cases hi : i < 64
  · rw [decide_eq_true hi]
    rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (toNat_lt x) (Nat.pow_le_pow_right (by omega)))]
    rfl

end PtOs.FrameBits
