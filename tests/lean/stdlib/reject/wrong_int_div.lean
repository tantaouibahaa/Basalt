-- `Int` `/` is Euclidean: -7 / 2 = -4, not -3.
import Int
-- expect-error: decide failed
example : (-7 : Int) / 2 = -3 := by decide
