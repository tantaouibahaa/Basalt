-- `ring` and `ring_nf` over Nat (commutative semiring normal forms).

example (a b : Nat) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by ring
example (a b c : Nat) : a * (b + c) = c * a + b * a := by ring
example (x : Nat) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
example (x y : Nat) : x * y * 3 + 2 = 2 + y * (3 * x) := by ring
example (a b c d : Nat) : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by ring
example (x : Nat) : (x + 2) * (x + 3) = x * x + 5 * x + 6 := by ring
example (n : Nat) : n * (n + 1) * 2 = 2 * n * n + 2 * n := by ring
example (x : Nat) : x * x * x = x ^ 3 := by ring
example (a b : Nat) (f : Nat → Nat) : f a * (b + 1) = f a + b * f a := by ring

theorem ring_named (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

example (a b : Nat) : a * b + 2 * a ≤ b * a + a * 2 + 1 := by
  ring_nf
  omega
example (a b : Nat) : (a + 1) * b = b + a * b := by
  ring_nf
