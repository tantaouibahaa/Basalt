-- Only variables declared with `let mut` can be reassigned in a `do` block.
-- expect-error: `x` cannot be mutated

def bump : Id Nat := do
  let x := 1
  x := x + 1
  return x
