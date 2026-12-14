-- expect-error: type mismatch
theorem add_comm' : (n m : Nat) → n + m = m + n
  | n, .zero => rfl
  | n, .succ m => congrArg Nat.succ (add_comm' n m)
