run_cmd_unknown
  | `(foo) => `(bar)

def after : Nat := 1 ¤ 2

def after2 : Nat := 2

-- expect-error: 1:1
-- expect-error: 4:22
-- expect-decls: after after2
