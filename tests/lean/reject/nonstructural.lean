-- expect-error: structural recursion cannot be used
def loop : Nat → Nat
  | n => loop (n + 1)
