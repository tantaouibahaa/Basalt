-- `omega` on `Int` does not prove false or non-linear-integer facts.
import Int
-- expect-error: omega could not prove the goal
example (x y : Int) (h : x < y) : x + 2 ≤ y := by omega
