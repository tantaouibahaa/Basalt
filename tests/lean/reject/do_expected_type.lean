-- A `do` block needs to know its monad from the expected type.
-- expect-error: `do` block: the expected type must be known

def noMonad := do
  return 1
