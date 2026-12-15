-- `for` loops are not supported yet.
-- expect-error: `for` loops in `do` blocks are not supported yet

def loop : Id Nat := do
  for _ in [1, 2] do
    pure ()
  return 0
