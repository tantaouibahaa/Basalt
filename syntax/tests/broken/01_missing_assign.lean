def before : Nat := 1

theorem bad : True by trivial

theorem bad2 (n : Nat) : n = n
  rfl

def after : Nat := 2

-- expect-error: 3:20
-- expect-error: 8:1
-- expect-decls: before bad bad2 after
