-- A surrogate code point is not a valid character: `Eq.refl true` does not
-- prove `Nat.isValidChar 0xD800`.
-- expect-error: Nat.isValidChar 55296

def surrogate : Char := Char.mk 0xD800 (Eq.refl true)
