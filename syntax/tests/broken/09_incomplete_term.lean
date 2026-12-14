def bad : Nat := 1 +

def bad2 : Nat → Nat := fun x =>

def after : Nat := 2

theorem bad3 : ∀ n : Nat, := sorry

def after2 : Nat := 3

-- expect-error: 3:1
-- expect-error: 5:1
-- expect-error: 7:27
-- expect-decls: bad bad2 after bad3 after2
