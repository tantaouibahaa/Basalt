-- expect-error: failed to prove termination
-- A recursive call on a larger argument: no measure decreases.
def loop (n : Nat) : Nat := loop (n + 1)
