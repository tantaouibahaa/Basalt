def ackermann : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)
termination_by m n => (m, n)

def log2 (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + log2 (n / 2)
  termination_by n
  decreasing_by omega

def gcd' : Nat → Nat → Nat
  | 0, b => b
  | a + 1, b => gcd' (b % (a + 1)) (a + 1)
termination_by a => a
decreasing_by
  simp_wf
  exact Nat.mod_lt _ (Nat.succ_pos _)

def sumTo (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + k + 1)
  helper (x : Nat) : Nat := x
