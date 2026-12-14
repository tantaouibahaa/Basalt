-- expect-error: redundant alternative
def f : Nat → Bool
  | _ => true
  | 0 => false
