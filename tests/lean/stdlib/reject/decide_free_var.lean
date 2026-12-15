-- `decide` on propositions with free variables fails with an error, never
-- a crash. Evaluating `1073741824 % 4096` under the free variable `n`
-- (which matters: `n % 1` is stuck on it, so the term has no closed form)
-- can't use big-integer arithmetic (as in Lean, only closed terms are
-- evaluated that way) and is unary: the elaborator's recursion budget
-- stops it with a resource error, where it used to overflow the stack.
-- (With a local that does not matter, `(ov, x).2`, the proposition is
-- closed first and decided: `tests/lean/stdlib/irrelevant_locals.lean`.)
import UInt
-- expect-error: decide failed: reducing the `Decidable` instance
-- expect-error: resource limit: elaborator recursion depth exceeds
-- expect-error: did not reduce to `true` or `false`
example (n : Nat) : (n % 1 + (1073741824 : UInt64).toNat) % 4096 = 0 := by decide
example (n : Nat) : (n % 1 + (1073741824 : UInt64).toNat) % 4096 = 0 := rfl
example (ov : Bool) : (if ov then (4096 : UInt64) else 4096).toNat = 4096 := by decide
