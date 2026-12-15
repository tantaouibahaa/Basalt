-- `decide` and `rfl` evaluate within the elaborator's recursion budget
-- (20000) but the kernel re-checks the proof with its own (4000): an
-- evaluation too deep for the kernel is reported at the tactic.
-- (`tactic/tests/resource.rs` has the same with a recursive definition.)
theorem t1 : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.succ ih) 5000 = 5000 := by decide
-- expect-error: decide failed: checking the proof exceeds the kernel's resource limits
theorem t2 : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.succ ih) 5000 = 5000 := by rfl
-- expect-error: The rfl tactic failed: checking the proof exceeds the kernel's resource limits
-- expect-error: the kernel's recursion limit is 4000
