-- `break` and `continue` are only allowed in `for` loops.
-- expect-error: invalid `break`, it must be used inside a `for` loop
-- expect-error: invalid `continue`, it must be used inside a `for` loop

def loop : Id Nat := do
  break
  return 0

def loop2 : Id Nat := do
  continue
  return 0
