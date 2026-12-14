def before : Nat := 1

theorem t (p : Prop) (hp : p) : p := hp

/- this comment never ends
def hidden : Nat := 2

-- expect-error: 5:1
-- expect-decls: before t
