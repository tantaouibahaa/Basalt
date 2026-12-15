-- `&&&` and `|||` with an operand that really depends on a local are not
-- evaluated: they are defined by recursion on fuel `n + m`, so reduction
-- unfolds one step per unit of the literal operand (README, known
-- limitations). Prove such facts with `Nat.land_mod`, `Nat.testBit_land`, …
import NatLemmas
-- expect-error: decide failed
-- expect-error: The rfl tactic failed
example (x : Nat) : (x % 1 + 4095) &&& 1 = 1 := by decide
example (x : Nat) : (x % 1 + 4095) ||| 4096 = 8191 := by rfl
