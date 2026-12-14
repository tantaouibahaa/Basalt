def bad (x : Nat : Nat := x

def after (x : Nat) : Nat := x

def bad2 {α : Type) (a : α) : α := a

def after2 : Nat := 0

-- expect-error: 1:18
-- expect-error: 3:1
-- expect-error: 5:19
-- expect-decls: bad after bad2 after2
