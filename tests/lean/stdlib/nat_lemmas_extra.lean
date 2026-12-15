-- `Nat.div_mul_cancel_of_mod_eq_zero` and `Nat.lt_succ_of_le`.
import NatLemmas

theorem page_aligned (a : Nat) (h : a % 4096 = 0) : a / 4096 * 4096 = a := Nat.div_mul_cancel_of_mod_eq_zero h
theorem dm_zero : (0 : Nat) / 0 * 0 = 0 := Nat.div_mul_cancel_of_mod_eq_zero rfl
theorem lt_succ (a b : Nat) (h : a ≤ b) : a < Nat.succ b := Nat.lt_succ_of_le h
theorem lt_succ' (a b : Nat) (h : a ≤ b) : a < b + 1 := Nat.lt_succ_of_le h
