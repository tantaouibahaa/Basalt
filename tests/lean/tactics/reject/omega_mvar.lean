-- `omega` on a goal whose metavariables were never determined fails at
-- once instead of searching with them as atoms.
-- expect-error: omega: the goal contains metavariables
example : ∃ a b : Nat, a < b := ⟨_, _, by omega⟩
