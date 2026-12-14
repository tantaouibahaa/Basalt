-- expect-error: fields missing: `y`
structure P where
  x : Nat := 0
  y : Nat

def p : P := {}
