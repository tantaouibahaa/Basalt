def bad (n : Nat) : Nat := if n = 0 1 else 2

def after (n : Nat) : Nat :=
  match n with
  | 0 =>
  | _ => 2

def after2 : Nat := 0

-- expect-error: 1:39
-- expect-error: 6:3
-- expect-decls: bad after after2
