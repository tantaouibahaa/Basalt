def before : String := "ok"

def bad : String := "abc

def after : Nat := 1

def after2 : String := "fine"

-- expect-error: 3:21
-- expect-error: 5:1
-- expect-decls: before bad after after2
