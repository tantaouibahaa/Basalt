-- An action in the middle of a `do` block must return `PUnit`; its value
-- cannot be silently dropped.
-- expect-error: type mismatch

def dropped (xs : List Nat) : Option Nat := do
  xs.head?
  return 1
