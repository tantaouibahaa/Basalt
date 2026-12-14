def : Nat := 1

def after : Nat := 2

inductive where
  | a

structure after2 where
  x : Nat

-- expect-error: 1:5
-- expect-error: 5:11
-- expect-decls: after after2
