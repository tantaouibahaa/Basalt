-- Only `let mut` variables can be updated in a loop body.
-- expect-error: `s` cannot be mutated

def loop : Nat := Id.run do
  let s := 0
  for i in [0:3] do
    s := s + i
  return s
