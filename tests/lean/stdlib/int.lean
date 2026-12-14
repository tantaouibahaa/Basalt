-- Integers: computation, ring and order laws, division conventions.
import Int

open Int

example : (-7 : Int) + 3 = -4 := by decide
example : (-7 : Int) * (-3) = 21 := by decide
example : (2 : Int) - 5 = -3 := rfl
example : (-7 : Int) / 2 = -4 := by decide
example : (-7 : Int) % 2 = 1 := by decide
example : tdiv (-7) 2 = -3 := by decide
example : tmod (-7) 2 = -1 := by decide
example : tdiv 7 (-2) = -3 := by decide
example : (-8 : Int) < -3 := by decide
example : ¬((3 : Int) ≤ -3) := by decide
example : natAbs (-17) = 17 := rfl
example : toNat (-17) = 0 := rfl
example : toNat 17 = 17 := rfl
example : ((5 : Nat) : Int) = 5 := rfl

example (a b c : Int) : a * (b + c) = a * b + a * c := left_distrib a b c
example (a b c : Int) : a + b + c = c + (b + a) := by
  rw [add_comm c, add_comm b a, add_assoc]
example (a b : Int) : (a + b) * (a - b) = a * a - b * b := by
  rw [mul_sub, right_distrib, right_distrib, sub_eq_add_neg, sub_eq_add_neg, neg_add, mul_comm b a,
    add_assoc, ← add_assoc (a * b), add_right_neg, zero_add]
example (a : Int) : a - a = 0 := sub_self a
example (a b : Int) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := le_antisymm h₁ h₂
example (a b c : Int) (h₁ : a < b) (h₂ : b ≤ c) : a < c := lt_of_lt_of_le h₁ h₂
example (a b c d : Int) (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := add_le_add h₁ h₂
example (a b : Int) : b * (a / b) + a % b = a := ediv_add_emod a b
example (a b : Int) : b * tdiv a b + tmod a b = a := tdiv_add_tmod a b
example (a b : Int) (h : b ≠ 0) : 0 ≤ a % b := emod_nonneg a h
example (a b : Int) (h : 0 < b) : a % b < b := emod_lt_of_pos a h
example (a : Int) : a / 0 = 0 := ediv_zero a
example (a b : Int) : natAbs (a * b) = natAbs a * natAbs b := natAbs_mul a b
example (m n : Nat) : (↑(m + n) : Int) = ↑m + ↑n := ofNat_add m n
