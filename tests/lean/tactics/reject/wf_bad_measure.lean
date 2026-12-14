-- expect-error: failed to prove termination
-- A measure that does not decrease.
def g (a b : Nat) : Nat := if b = 0 then a else g b (a % b)
termination_by a
