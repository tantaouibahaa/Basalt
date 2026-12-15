-- Linear arithmetic over Nat.

example (x y : Nat) (h : x < y) : x + 1 ≤ y := by omega
example (x y : Nat) (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by omega
example (a b c : Nat) (h1 : a + b ≤ c) (h2 : c < 2 * a) : b < a := by omega
example (x : Nat) : x + x = 2 * x := by omega
example (x y : Nat) (h : x ≠ y) : x < y ∨ y < x := by omega
example (x : Nat) (h : 3 * x + 2 ≤ 1) : False := by omega
example (x y z : Nat) (h : x ≤ y ∧ y ≤ z) : x ≤ z + 5 := by omega
example (x y : Nat) : x ≤ y → y ≤ x + 1 → y = x ∨ y = x + 1 := by omega
example (a b : Nat) (h : a + 2 = b + 5) : a ≥ 3 := by omega
example (n : Nat) (h : ¬(n ≤ 4)) : n ≥ 5 := by omega
example (x y : Nat) (h : x = y + 3) : x > y := by omega
example (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by omega
example (x : Nat) (h : x > 0) : x ≠ 0 := by omega
example (x y : Nat) (h1 : 2 * x + 3 * y ≤ 12) (h2 : x ≥ 3) (h3 : y ≥ 2) : x ≤ 3 := by omega
example (n m : Nat) (h : n < m) : Nat.succ n ≤ m := by omega
example (x : Nat) (h : x < 1) : x = 0 := by omega
example (p : Prop) (x : Nat) (h : p ∨ x > 5) (hp : ¬p) : x ≥ 6 := by omega
example (x y : Nat) (h : x + y = 10) (h2 : x = 4) : y = 6 := by omega
example (x : Nat) : x ≤ x * 1 + 0 := by omega

-- Truncated subtraction (case split with `Nat.sub_cases`).
example (n : Nat) (h : n > 0) : n - 1 + 1 = n := by omega
example (a b : Nat) : a - b ≤ a := by omega
example (a b c : Nat) (h : a - b = c) (h2 : b ≤ a) : a = b + c := by omega
example (n m : Nat) (h : n - m > 0) : m < n := by omega

theorem sub_le_named (a b : Nat) : a - b ≤ a := by omega

-- Integer reasoning (rounding, equalities without a unit coefficient,
-- the dark and grey shadows): none of these hold over the rationals.
example (x : Nat) (h : 2 * x = 7) : False := by omega
example (x y : Nat) (h : 2 * x + 1 = 2 * y) : False := by omega
example (x y : Nat) (h : 3 * x + 5 * y = 7) : False := by omega
example (x y : Nat) (h : 6 * x + 4 * y = 9) : False := by omega
example (x y z : Nat) (h1 : x + y = 2 * z + 1) (h2 : x = y) : False := by omega
example (x y : Nat) (h1 : 2 ≤ 3 * x + 2 * y) (h2 : 3 * x + 2 * y ≤ 3) (h3 : x ≤ 2 * y)
    (h4 : 2 * y ≤ x + 1) : False := by omega
-- Parity and `%`, `/` by numerals.
example (a : Nat) : (a + a) % 2 = 0 := by omega
example (a : Nat) : a % 2 = 0 ∨ a % 2 = 1 := by omega
example (a : Nat) (h : a % 4 = 3) : a % 2 = 1 := by omega
example (n : Nat) (h : n % 2 = 1) : (n + 1) % 2 = 0 := by omega
example (n : Nat) : n / 2 + n / 2 ≤ n := by omega
example (n : Nat) (h : n % 3 = 2) : (2 * n) % 3 = 1 := by omega
