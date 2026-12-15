-- `ring` on `Int`: commutative ring identities, through the `Nat`
-- translation of `omega` (`Int.subNatNat_mul`, `Int.subNatNat_eq_iff`).
import Int

example (a b : Int) : (a - b) * (a + b) = a * a - b * b := by ring
example (x y : Int) (h : x = 1) : -(x * y) = (-x) * y := by ring
example (x : Int) : (x + 1) * (x - 1) = x * x - 1 := by ring
example (a b c : Int) : a * (b - c) + c * a = a * b := by ring
example (a b : Int) : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by ring
