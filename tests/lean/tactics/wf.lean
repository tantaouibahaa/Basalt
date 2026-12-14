-- Well-founded recursion on a `Nat` measure: `termination_by`,
-- `decreasing_by`, automatic measures, and the `f.eq_def` unfolding lemma
-- used by `simp [f]`, `rw [f]` and `unfold f`.

-- Euclid's algorithm, decreasing on the second argument.
def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (by omega)

theorem gcd'_zero (n : Nat) : gcd' n 0 = n := by simp [gcd']
theorem gcd'_zero' (n : Nat) : gcd' n 0 = n := by rw [gcd'.eq_def]; simp
theorem gcd'_zero'' (n : Nat) : gcd' n 0 = n := by unfold gcd'; simp
theorem gcd'_succ (n m : Nat) : gcd' n (m + 1) = gcd' (m + 1) (n % (m + 1)) := by
  simp [gcd']
#check @gcd'.eq_def

-- The same with the default decreasing tactic (`omega` / `Nat.mod_lt`).
def gcd2 : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => gcd2 (m % (n + 1)) (n + 1)
termination_by n m => n

theorem gcd2_zero (m : Nat) : gcd2 0 m = m := by simp [gcd2]

-- Binary search for the first index in `[lo, hi)` satisfying `p`.
def bsearch (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    if p ((lo + hi) / 2) then bsearch p lo ((lo + hi) / 2)
    else bsearch p ((lo + hi) / 2 + 1) hi
  else lo
termination_by hi - lo

theorem bsearch_empty (p : Nat → Bool) (n : Nat) : bsearch p n n = n := by simp [bsearch]

theorem bsearch_le (p : Nat → Bool) (lo hi : Nat) (h : hi ≤ lo) : bsearch p lo hi = lo := by
  rw [bsearch]
  split
  · omega
  · rfl

-- Fibonacci with an `n + 2` pattern: course-of-values structural recursion
-- (through `Nat.brecOn`), with the unfolding equation `fib.eq_def`.
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := by simp [fib]
theorem fib_add_two' (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := by rw [fib]
theorem fib_add_two'' (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl
theorem fib_five : fib 5 = 5 := by simp [fib]
theorem fib_twenty : fib 20 = 6765 := by decide

-- A loop counting down by halving, automatic measure.
def log2' (n : Nat) : Nat := if n < 2 then 0 else log2' (n / 2) + 1

theorem log2'_one : log2' 1 = 0 := by simp [log2']
theorem log2'_four : log2' 4 = 2 := by simp [log2']

def countdown (n : Nat) : List Nat := if n = 0 then [] else n :: countdown (n - 1)

theorem countdown_zero : countdown 0 = [] := by simp [countdown]
theorem countdown_length (n : Nat) : (countdown n).length = n := by
  induction n with
  | zero => simp [countdown]
  | succ k ih => rw [countdown]; simp [ih]

-- Ackermann, with a lexicographic measure encoded in `Nat` is out of
-- scope; a two-argument function decreasing on a sum is fine.
def interleave : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length
decreasing_by simp; omega
