def before : Nat := 1

$$$ %%% garbage ### here
  and more garbage ) ] }

def after : Nat := 2

theorem after2 (p : Prop) (hp : p) : p := hp

-- expect-error: 3:1
-- expect-decls: before after after2
