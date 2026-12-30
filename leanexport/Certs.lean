import NatLemmas

/-!
# Characterizations of the accelerated `Nat` operations

con-leche evaluates `Nat.div`, `Nat.mod`, `Nat.gcd` and the bitwise
operations on literals only if it can check that they satisfy the
equations below. It ships proofs for Lean's own definitions; these are the
proofs for Basalt's, which are bounded `Nat.rec` loops (DESIGN.md §9a).

Each theorem has exactly the shape con-leche asks for (`divModCertStmts` in
its `ConLeche/Kernel/Checker.lean`): conditions are equations of `Nat.ble`,
and `1` and `2` are spelled with `Nat.succ`.
-/

namespace LeanExport

open Nat

theorem one_le {x : Nat} (h : Nat.ble (succ zero) x = true) : 1 ≤ x := le_of_ble_eq_true _ _ h

theorem eq_zero {x : Nat} (h : Nat.ble (succ zero) x = false) : x = 0 := by
  have := not_le_of_ble_eq_false _ _ h
  show x = 0
  cases x with
  | zero => rfl
  | succ n => exact absurd (succ_le_succ (Nat.zero_le n)) this

theorem not_le {x y : Nat} (h : Nat.ble y x = false) : ¬y ≤ x := not_le_of_ble_eq_false _ _ h

theorem mod_1 (x y : Nat) (h : Nat.ble y x = true) (h' : Nat.ble (succ zero) y = true) :
    Nat.mod x y = Nat.mod (Nat.sub x y) y := by
  have a : y ≤ x := le_of_ble_eq_true _ _ h
  have e : x - y + y * 1 = x := by omega
  have := add_mul_mod_self_left (x - y) 1 y
  rw [e] at this
  exact this

theorem mod_2 (x y : Nat) (h : Nat.ble y x = false) : Nat.mod x y = x := by
  have a := not_le h
  exact mod_eq_of_lt (by omega)

theorem mod_3 (x y : Nat) (h : Nat.ble (succ zero) y = false) : Nat.mod x y = x := by
  have a := eq_zero h
  subst a
  exact mod_zero x

theorem div_1 (x y : Nat) (h : Nat.ble y x = true) (h' : Nat.ble (succ zero) y = true) :
    Nat.div x y = succ (Nat.div (Nat.sub x y) y) := by
  have a : y ≤ x := le_of_ble_eq_true _ _ h
  have b : 0 < y := one_le h'
  have e : x - y + y * 1 = x := by omega
  have := add_mul_div_left (x - y) 1 b
  rw [e] at this
  exact this

theorem div_2 (x y : Nat) (h : Nat.ble y x = false) : Nat.div x y = zero := by
  have a := not_le h
  exact div_eq_of_lt (by omega)

theorem div_3 (x y : Nat) (h : Nat.ble (succ zero) y = false) : Nat.div x y = zero := by
  have a := eq_zero h
  subst a
  exact div_zero x

/-- `Nat.gcd` with its fuel apart. -/
def gcdLoop (k x y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (y : Nat) => y)
    (fun (_ : Nat) (g : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Bool.rec (motive := fun _ => Nat) (g (Nat.mod y x) x) y (Nat.beq x Nat.zero)) k x y

theorem gcdLoop_zero : (k y : Nat) → gcdLoop k 0 y = y
  | .zero, _ => rfl
  | .succ _, _ => rfl

theorem gcdLoop_succ (k x y : Nat) : gcdLoop (k + 1) (x + 1) y = gcdLoop k (y % (x + 1)) (x + 1) := rfl

theorem gcdLoop_fuel : ∀ k j x y, x ≤ k → x ≤ j → gcdLoop k x y = gcdLoop j x y := by
  intro k
  induction k with
  | zero =>
    intro j x y hk _
    have e : x = 0 := by omega
    subst e
    rw [gcdLoop_zero, gcdLoop_zero]
  | succ k ih =>
    intro j x y hk hj
    cases x with
    | zero => rw [gcdLoop_zero, gcdLoop_zero]
    | succ x =>
      cases j with
      | zero => exact absurd hj (not_succ_le_zero _)
      | succ j =>
        have l : y % (x + 1) < x + 1 := mod_lt y (succ_le_succ (Nat.zero_le x))
        rw [gcdLoop_succ, gcdLoop_succ]
        exact ih j _ _ (by omega) (by omega)

theorem gcd_1 (x y : Nat) (h : Nat.ble (succ zero) x = true) : Nat.gcd x y = Nat.gcd (Nat.mod y x) x := by
  have a := one_le h
  cases x with
  | zero => exact absurd a (not_succ_le_zero _)
  | succ x =>
    have l : y % (x + 1) < x + 1 := mod_lt y (succ_le_succ (Nat.zero_le x))
    show gcdLoop (x + 1) (x + 1) y = gcdLoop (y % (x + 1)) (y % (x + 1)) (x + 1)
    rw [gcdLoop_succ]
    exact gcdLoop_fuel _ _ _ _ (by omega) (Nat.le_refl _)

theorem gcd_2 (x y : Nat) (h : Nat.ble (succ zero) x = false) : Nat.gcd x y = y := by
  have a := eq_zero h
  subst a
  rfl

theorem shiftLeft_1 (x y : Nat) (h : Nat.ble (succ zero) y = true) :
    Nat.shiftLeft x y = Nat.shiftLeft (Nat.mul (succ (succ zero)) x) (Nat.sub y (succ zero)) := by
  have a := one_le h
  cases y with
  | zero => exact absurd a (not_succ_le_zero _)
  | succ y =>
    show x * (2 ^ y * 2) = 2 * x * 2 ^ y
    rw [mul_comm (2 ^ y) 2, ← mul_assoc, mul_comm x 2]

theorem shiftLeft_2 (x y : Nat) (h : Nat.ble (succ zero) y = false) : Nat.shiftLeft x y = x := by
  have a := eq_zero h
  subst a
  exact shiftLeft_zero x

theorem shiftRight_1 (x y : Nat) (h : Nat.ble (succ zero) y = true) :
    Nat.shiftRight x y = Nat.div (Nat.shiftRight x (Nat.sub y (succ zero))) (succ (succ zero)) := by
  have a := one_le h
  cases y with
  | zero => exact absurd a (not_succ_le_zero _)
  | succ y => exact Eq.symm (div_div_eq_div_mul x (2 ^ y) 2)

theorem shiftRight_2 (x y : Nat) (h : Nat.ble (succ zero) y = false) : Nat.shiftRight x y = x := by
  have a := eq_zero h
  subst a
  exact shiftRight_zero x

theorem loop_step (f : Nat → Nat → Nat) (hf : f 0 0 = 0) (x y : Nat) :
    bitwiseLoop f (x + y) x y =
      2 * bitwiseLoop f (x / 2 + y / 2) (x / 2) (y / 2) + f (x % 2) (y % 2) := by
  have hx : x < 2 ^ (x + y) := lt_of_lt_of_le (lt_two_pow x) (pow_le_pow_right (le_add_right x y))
  have hy : y < 2 ^ (x + y) := lt_of_lt_of_le (lt_two_pow y) (pow_le_pow_right (by omega))
  have hx' : x / 2 < 2 ^ (x + y) := lt_of_le_of_lt (div_le_self x 2) hx
  have hy' : y / 2 < 2 ^ (x + y) := lt_of_le_of_lt (div_le_self y 2) hy
  rw [bitwiseLoop_self_fuel f hf hx' hy', ← bitwiseLoop_succ, bitwiseLoop_fuel_succ f hf _ _ _ hx hy]

theorem land_1 (x y : Nat) (_ : Nat.ble (succ zero) x = true) :
    Nat.land x y =
      Nat.add (Nat.mul (succ (succ zero)) (Nat.land (Nat.div x (succ (succ zero))) (Nat.div y (succ (succ zero)))))
        (Nat.mul (Nat.mod x (succ (succ zero))) (Nat.mod y (succ (succ zero)))) :=
  loop_step (fun a b => a * b) rfl x y

theorem land_2 (x y : Nat) (h : Nat.ble (succ zero) x = false) : Nat.land x y = zero := by
  have a := eq_zero h
  subst a
  exact zero_land y

theorem lor_1 (x y : Nat) (_ : Nat.ble (succ zero) x = true) :
    Nat.lor x y =
      Nat.add (Nat.mul (succ (succ zero)) (Nat.lor (Nat.div x (succ (succ zero))) (Nat.div y (succ (succ zero)))))
        (Nat.sub (Nat.add (Nat.mod x (succ (succ zero))) (Nat.mod y (succ (succ zero))))
          (Nat.mul (Nat.mod x (succ (succ zero))) (Nat.mod y (succ (succ zero))))) :=
  loop_step (fun a b => a + b - a * b) rfl x y

theorem lor_2 (x y : Nat) (h : Nat.ble (succ zero) x = false) : Nat.lor x y = y := by
  have a := eq_zero h
  subst a
  exact zero_lor y

theorem xor_1 (x y : Nat) (_ : Nat.ble (succ zero) x = true) :
    Nat.xor x y =
      Nat.add (Nat.mul (succ (succ zero)) (Nat.xor (Nat.div x (succ (succ zero))) (Nat.div y (succ (succ zero)))))
        (Nat.mod (Nat.add (Nat.mod x (succ (succ zero))) (Nat.mod y (succ (succ zero)))) (succ (succ zero))) :=
  loop_step (fun a b => (a + b) % 2) rfl x y

theorem xor_2 (x y : Nat) (h : Nat.ble (succ zero) x = false) : Nat.xor x y = y := by
  have a := eq_zero h
  subst a
  exact zero_xor y

end LeanExport
