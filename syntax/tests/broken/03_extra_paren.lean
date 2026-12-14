def before : Nat := 1

def bad : Nat := (1 + 2))

def after : Nat := 3

-- expect-error: 3:25
-- expect-decls: before bad after
