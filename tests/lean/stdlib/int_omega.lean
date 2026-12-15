-- `omega` on `Int`: atoms become differences of naturals
-- (`Int.eq_subNatNat`), then the `Nat` procedure runs.
import Int

example (x y : Int) (h : x < y) : x + 1 ≤ y := by omega
example (x y : Int) (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by omega
example (x : Int) : x - x = 0 := by omega
example (x : Int) (h : x < 0) : -x > 0 := by omega
example (a b c : Int) (h1 : a + b ≤ c) (h2 : c < 2 * a) (h3 : 0 ≤ b) : b < a := by omega
example (x y : Int) (h : x ≠ y) : x < y ∨ y < x := by omega
example (n : Nat) : (↑n : Int) ≥ 0 := by omega
example (n m : Nat) (h : n < m) : (↑n : Int) - ↑m < 0 := by omega
example (n : Nat) (x : Int) (h : x = ↑n + 1) : x > 0 := by omega
example (n : Nat) (x : Int) (h : n + x = 0) (h2 : n > 0) : x < 0 := by omega
example (x : Int) (h : 3 * x + 2 ≤ -1) : x ≤ -1 := by omega
example (x y : Int) (h : x = y + 3) : x > y := by omega
example (x : Int) : -(-x) = x := by omega
example (x y z : Int) : x - (y - z) = x - y + z := by omega
example (x y : Int) (h : x - y = 5) (h2 : y - x = -5) : True := by omega
example (x : Int) (h : x * 4 ≤ 10) (h2 : 3 ≤ x) : False := by omega
example (f : Int → Int) (a : Int) (h : f a ≤ 3) : f a - 3 ≤ 0 := by omega
example (p : Prop) (x : Int) (h : p ∨ x > 5) (hp : ¬p) : x ≥ 6 := by omega

theorem int_omega_named (a b : Int) (h : a ≤ b) : a - b ≤ 0 := by omega

-- Mixed with the library lemmas.
example (a b : Int) (h : 0 < b) : 0 ≤ a % b ∧ a % b < b := by
  have h1 := Int.emod_nonneg a (b := b) (by omega)
  have h2 := Int.emod_lt_of_pos a h
  omega

-- Integer reasoning on `Int`.
example (x : Int) (h : 2 * x = 7) : False := by omega
example (x : Int) (h : 2 * x + 1 = 0) : False := by omega
example (x y : Int) (h : 6 * x + 9 * y = 4) : False := by omega
example (x y : Int) (h : 3 * x = 5 * y + 1) (h2 : 0 ≤ x) (h3 : x ≤ 1) : False := by omega
-- Pugh's example: feasible over the rationals, not over the integers.
example (x y : Int) (h1 : 27 ≤ 11 * x + 13 * y) (h2 : 11 * x + 13 * y ≤ 45)
    (h3 : -10 ≤ 7 * x - 9 * y) (h4 : 7 * x - 9 * y ≤ 4) : False := by omega
-- `%` and `/` by numerals, casts.
example (x : Int) : (2 * x + 1) % 2 = 1 := by omega
example (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by omega
example (x : Int) (h : 0 ≤ x) : x / 2 ≤ x := by omega
example (x : Int) : 2 * (x / 2) ≤ x := by omega
example (x : Int) (h : x % 3 = 1) : (x + 2) % 3 = 0 := by omega
example (x : Int) (h : x / 4 = 2) : 8 ≤ x ∧ x < 12 := by omega
example (n : Nat) : (↑n : Int) % 2 = ↑(n % 2) := by omega
example (n : Nat) (x : Int) (h : x = 2 * ↑n + 1) : x ≠ 0 := by omega
