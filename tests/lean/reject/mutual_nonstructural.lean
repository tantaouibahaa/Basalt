-- expect-error: mutual recursion
-- Mutual recursion that is not structural.
mutual
def pingA : Nat → Nat
  | n => pingB (n + 1)
def pingB : Nat → Nat
  | n => pingA n
end
