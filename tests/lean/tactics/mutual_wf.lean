/-! Well-founded recursion in `mutual` blocks: `termination_by` and
`decreasing_by` on the functions of a block, with the unfolding equations
`f.eq_def` (used by `rw`, `simp` and `unfold`). -/


mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
termination_by n => n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
termination_by n => n
end

theorem isEven_two : isEven 2 = true := by simp [isEven, isOdd]

mutual
def down (n : Nat) : Nat := if n = 0 then 0 else up (n - 1) + 1
termination_by n
def up (n : Nat) : Nat := if n = 0 then 1 else down (n - 1)
termination_by n
end

theorem down_zero : down 0 = 0 := by rw [down.eq_def]; simp

-- Measures on different arguments.
mutual
def f (a b : Nat) : Nat := if a = 0 then b else g (a - 1) (b + 1)
termination_by a + a
def g (a b : Nat) : Nat := if b = 0 then a else f a (b - 1)
termination_by a + a + 1
end
mutual
def a3 : Nat → Nat
  | 0 => 0
  | n + 1 => b3 n + 1
termination_by n => n
def b3 : Nat → Nat
  | 0 => 0
  | n + 1 => c3 n
termination_by n => n
def c3 : Nat → Nat
  | 0 => 0
  | n + 1 => a3 n
termination_by n => n
end

theorem a3_three : a3 3 = 1 := by simp [a3, b3, c3]

mutual
def ev (n : Nat) : Bool := if n = 0 then true else od (n - 1)
termination_by n
decreasing_by omega
def od (n : Nat) : Bool := if n = 0 then false else ev (n - 1)
termination_by n
decreasing_by omega
end

theorem ev_od (n : Nat) : ev (n + 1) = od n := by
  rw [ev.eq_def]
  simp

theorem ev_spec : ∀ n, ev (2 * n) = true
  | 0 => by rw [ev.eq_def]; simp
  | n + 1 => by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, ev_od, od.eq_def]
    simp
    exact ev_spec n
