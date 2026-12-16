-- `open X (a)` makes only `a` visible; unknown names are errors.
-- expect-error: unknown constant `Geo.nope`
-- expect-error: unknown identifier `triple`

namespace Geo
def double (n : Nat) : Nat := 2 * n
def triple (n : Nat) : Nat := 3 * n
end Geo

open Geo (double nope)
example : triple 1 = 3 := rfl
