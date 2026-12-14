-- expect-error: deriving `Repr` is not supported
inductive T where
  | a | b
  deriving Repr
