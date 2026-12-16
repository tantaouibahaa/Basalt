-- A mutual call that does not decrease the measure.
-- expect-error: failed to prove termination
mutual
def bad1 : Nat → Nat
  | n => bad2 (n + 1)
termination_by n => n
def bad2 : Nat → Nat
  | n => bad1 n
termination_by n => n
end
