-- expect-error: failed to prove termination
-- The `decreasing_by` proof does not close the goal.
def down (n : Nat) : Nat := if n = 0 then 0 else down (n - 1)
decreasing_by simp
