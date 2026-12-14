-- expect-error: the function is not recursive
def f (n : Nat) : Nat := n
termination_by n
