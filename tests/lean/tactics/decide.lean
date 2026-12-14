-- `decide` on concrete facts (evaluated by the kernel).

example : 2 + 3 = 5 := by decide
example : 10 ≤ 20 := by decide
example : ¬(20 ≤ 10) := by decide
example : 3 < 7 ∧ 7 < 10 := by decide
example : 100000 * 100000 = 10000000000 := by decide
example : (5 = 6) ∨ (6 = 6) := by decide
example : 2 ^ 10 = 1024 := by decide
example : 12345678901234567890 ≠ 12345678901234567891 := by decide
example : (2 ≤ 3) → (3 ≤ 4) := by decide
example : true = true ∧ ¬(false = true) := by decide
example : (1 = 1) ↔ (2 = 2) := by decide
example : 7 - 10 = 0 := by decide
