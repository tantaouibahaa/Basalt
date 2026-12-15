-- The second component of a dependent pair must have the type given by the
-- first.
-- expect-error: type mismatch

def bad : Σ' n : Nat, n = 3 := ⟨4, rfl⟩
