-- `Fin n`: arithmetic modulo `n`.
import Fin

example : (3 : Fin 5) + 4 = 2 := by decide
example : (3 : Fin 5) * 4 = 2 := by decide
example : (1 : Fin 5) - 3 = 3 := by decide
example : Fin.last 9 = 9 := by decide
example : (Fin.last 9).val = 9 := rfl
example : (7 : Fin 4) = 3 := rfl
example (n : Nat) (a b : Fin n) : a + b = b + a := Fin.add_comm a b
example (n : Nat) (a b c : Fin n) : a * (b + c) = a * b + a * c := Fin.left_distrib a b c
example (n : Nat) (a : Fin (n + 1)) : a + 0 = a := Fin.add_zero a
example (n : Nat) (a : Fin (n + 1)) : a ≤ Fin.last n := Fin.le_last a
example (n : Nat) (a b : Fin n) (h : a.val = b.val) : a = b := Fin.eq_of_val_eq h
