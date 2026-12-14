-- expect-error: unknown universe level
def f : Nat := (fun (_ : Sort z) => 0) Nat
