-- expect-error: non-positive occurrence
inductive Bad where
  | mk : (Bad → Nat) → Bad
