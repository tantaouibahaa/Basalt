-- Classic Nat arithmetic by induction, `rw` and `simp`.

namespace MyNat

theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ih]

theorem succ_add (n m : Nat) : Nat.succ n + m = Nat.succ (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, ih]; rfl

theorem add_comm (n m : Nat) : n + m = m + n := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih => rw [Nat.add_succ, ih, succ_add]

theorem add_assoc (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => simp [Nat.add_succ, ih]

theorem add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem mul_succ' (n m : Nat) : n * Nat.succ m = n * m + n := rfl

theorem zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mul_succ', ih]

theorem succ_mul (n m : Nat) : Nat.succ n * m = n * m + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mul_succ', mul_succ', ih]
    simp only [Nat.add_succ]
    rw [add_right_comm]

theorem mul_comm (n m : Nat) : n * m = m * n := by
  induction m with
  | zero => rw [zero_mul]; rfl
  | succ m ih => rw [mul_succ', ih, succ_mul]

theorem left_distrib (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.add_succ, mul_succ', ih, mul_succ', add_assoc]

theorem mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [mul_succ', mul_succ', ih, left_distrib]

theorem two_mul (n : Nat) : 2 * n = n + n := by
  rw [mul_comm, mul_succ', mul_succ', Nat.mul_zero, zero_add]

theorem add_left_cancel {a b c : Nat} : a + b = a + c → b = c := by
  induction a with
  | zero => intro h; simpa [Nat.zero_add] using h
  | succ a ih =>
    intro h
    apply ih
    rw [succ_add, succ_add] at h
    injection h

theorem le_add (n m : Nat) : n ≤ n + m := by
  induction m with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih

theorem succ_ne_self (n : Nat) : Nat.succ n ≠ n := by
  induction n with
  | zero => intro h; cases h
  | succ n ih =>
    intro h
    apply ih
    injection h

theorem pred_succ (n : Nat) : Nat.pred (Nat.succ n) = n := by
  simp [Nat.pred]

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

theorem double_eq (n : Nat) : double n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [double, ih]; omega

end MyNat
