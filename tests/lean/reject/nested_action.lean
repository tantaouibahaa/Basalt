-- `(← e)` is only meaningful inside a `do` block.
-- expect-error: `(← …)` must be inside a `do` block

def outside : Option Nat := (← Option.some 3)
