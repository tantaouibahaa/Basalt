-- `if let` with an irrefutable pattern makes the `else` branch unreachable.
-- expect-error: redundant alternative

def first (p : Nat × Nat) : Nat := if let (a, _) := p then a else 0
