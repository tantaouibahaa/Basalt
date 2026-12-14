def before : Nat := 1

def bad : Nat := (1 + (2 * 3)

def after (x : Nat) : Nat := x + 1

theorem after2 : 1 = 1 := rfl

-- expect-error: 5:1
-- expect-decls: before bad after after2
