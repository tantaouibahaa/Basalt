structure Bad where
  x : Nat
  y
  z : Nat

inductive BadInd where
  | a : BadInd
  | (b : Nat)
  | c : BadInd

def after : Nat := 0

-- expect-error: 4:3
-- expect-error: 8:5
-- expect-decls: Bad BadInd after
