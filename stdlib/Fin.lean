/-!
# `Fin n`

The naturals below `n`, as Lean's structure (`val`, `isLt`). Arithmetic
is modulo `n`; numerals are available on `Fin (n + 1)`.
-/

import NatLemmas

structure Fin (n : Nat) where
  mk ::
  val : Nat
  isLt : val < n

namespace Fin

theorem eq_of_val_eq {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp at h
  subst h
  rfl

theorem val_eq_of_eq {n : Nat} {a b : Fin n} (h : a = b) : a.val = b.val := congrArg Fin.val h

theorem ext_iff {n : Nat} {a b : Fin n} : a = b ↔ a.val = b.val := ⟨val_eq_of_eq, eq_of_val_eq⟩

theorem val_mk {n : Nat} (v : Nat) (h : v < n) : (Fin.mk v h).val = v := rfl

theorem pos {n : Nat} (a : Fin n) : 0 < n := Nat.pos_of_lt a.isLt

instance decEq {n : Nat} (a b : Fin n) : Decidable (a = b) :=
  match Nat.decEq a.val b.val with
  | .isTrue h => .isTrue (eq_of_val_eq h)
  | .isFalse h => .isFalse (fun e => h (val_eq_of_eq e))

instance instLE {n : Nat} : LE (Fin n) := ⟨fun a b => a.val ≤ b.val⟩

instance instLT {n : Nat} : LT (Fin n) := ⟨fun a b => a.val < b.val⟩

instance decLe {n : Nat} (a b : Fin n) : Decidable (a ≤ b) := Nat.decLe a.val b.val

instance decLt {n : Nat} (a b : Fin n) : Decidable (a < b) := Nat.decLt a.val b.val

theorem le_def {n : Nat} (a b : Fin n) : (a ≤ b) = (a.val ≤ b.val) := rfl

theorem lt_def {n : Nat} (a b : Fin n) : (a < b) = (a.val < b.val) := rfl

/-! ## Constructions -/

/-- `a % (n + 1)` as an element of `Fin (n + 1)`. -/
def ofNat {n : Nat} (a : Nat) : Fin (n + 1) := ⟨a % (n + 1), Nat.mod_lt a (Nat.succ_le_succ (Nat.zero_le n))⟩

instance instOfNat {n i : Nat} : OfNat (Fin (n + 1)) i := ⟨Fin.ofNat i⟩

instance instInhabited {n : Nat} : Inhabited (Fin (n + 1)) := ⟨⟨0, Nat.succ_le_succ (Nat.zero_le n)⟩⟩

/-- The largest element of `Fin (n + 1)`. -/
def last (n : Nat) : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩

/-- The embedding `Fin n → Fin (n + 1)` that keeps the value. -/
def castSucc {n : Nat} (a : Fin n) : Fin (n + 1) := ⟨a.val, Nat.le_succ_of_le a.isLt⟩

/-- `a + 1`, as a map `Fin n → Fin (n + 1)`. -/
def succ {n : Nat} (a : Fin n) : Fin (n + 1) := ⟨a.val + 1, Nat.succ_le_succ a.isLt⟩

/-- Reinterpret along an equality of bounds. -/
def cast {n m : Nat} (h : n = m) (a : Fin n) : Fin m := ⟨a.val, Eq.subst (motive := fun k => a.val < k) h a.isLt⟩

/-! ## Arithmetic modulo `n` -/

protected def add {n : Nat} (a b : Fin n) : Fin n := ⟨(a.val + b.val) % n, Nat.mod_lt _ a.pos⟩

protected def mul {n : Nat} (a b : Fin n) : Fin n := ⟨(a.val * b.val) % n, Nat.mod_lt _ a.pos⟩

/-- `a - b` modulo `n` (Lean's `(n - b) + a`). -/
protected def sub {n : Nat} (a b : Fin n) : Fin n := ⟨((n - b.val) + a.val) % n, Nat.mod_lt _ a.pos⟩

protected def neg {n : Nat} (a : Fin n) : Fin n := ⟨(n - a.val) % n, Nat.mod_lt _ a.pos⟩

protected def div {n : Nat} (a b : Fin n) : Fin n :=
  ⟨a.val / b.val, Nat.lt_of_le_of_lt (Nat.div_le_self a.val b.val) a.isLt⟩

protected def mod {n : Nat} (a b : Fin n) : Fin n :=
  ⟨a.val % b.val, Nat.lt_of_le_of_lt (Nat.mod_le a.val b.val) a.isLt⟩

instance instAdd {n : Nat} : Add (Fin n) := ⟨Fin.add⟩
instance instMul {n : Nat} : Mul (Fin n) := ⟨Fin.mul⟩
instance instSub {n : Nat} : Sub (Fin n) := ⟨Fin.sub⟩
instance instNeg {n : Nat} : Neg (Fin n) := ⟨Fin.neg⟩
instance instDiv {n : Nat} : Div (Fin n) := ⟨Fin.div⟩
instance instMod {n : Nat} : Mod (Fin n) := ⟨Fin.mod⟩

theorem val_add {n : Nat} (a b : Fin n) : (a + b).val = (a.val + b.val) % n := rfl
theorem val_mul {n : Nat} (a b : Fin n) : (a * b).val = (a.val * b.val) % n := rfl
theorem val_sub {n : Nat} (a b : Fin n) : (a - b).val = ((n - b.val) + a.val) % n := rfl
theorem val_neg {n : Nat} (a : Fin n) : (-a).val = (n - a.val) % n := rfl
theorem val_div {n : Nat} (a b : Fin n) : (a / b).val = a.val / b.val := rfl
theorem val_mod {n : Nat} (a b : Fin n) : (a % b).val = a.val % b.val := rfl
theorem val_last (n : Nat) : (last n).val = n := rfl
theorem val_ofNat {n : Nat} (a : Nat) : (Fin.ofNat a : Fin (n + 1)).val = a % (n + 1) := rfl
theorem val_castSucc {n : Nat} (a : Fin n) : (castSucc a).val = a.val := rfl
theorem val_succ {n : Nat} (a : Fin n) : (succ a).val = a.val + 1 := rfl

theorem val_lt {n : Nat} (a : Fin n) : a.val < n := a.isLt

theorem mod_val {n : Nat} (a : Fin n) : a.val % n = a.val := Nat.mod_eq_of_lt a.isLt

theorem ofNat_val {n : Nat} (a : Fin (n + 1)) : Fin.ofNat a.val = a := eq_of_val_eq (mod_val a)

theorem le_last {n : Nat} (a : Fin (n + 1)) : a ≤ last n := Nat.le_of_lt_succ a.isLt

theorem add_comm {n : Nat} (a b : Fin n) : a + b = b + a := by
  apply eq_of_val_eq
  rw [val_add, val_add, Nat.add_comm]

theorem add_assoc {n : Nat} (a b c : Fin n) : a + b + c = a + (b + c) := by
  apply eq_of_val_eq
  rw [val_add, val_add, val_add, val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem mul_comm {n : Nat} (a b : Fin n) : a * b = b * a := by
  apply eq_of_val_eq
  rw [val_mul, val_mul, Nat.mul_comm]

theorem mul_assoc {n : Nat} (a b c : Fin n) : a * b * c = a * (b * c) := by
  apply eq_of_val_eq
  rw [val_mul, val_mul, val_mul, val_mul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem left_distrib {n : Nat} (a b c : Fin n) : a * (b + c) = a * b + a * c := by
  apply eq_of_val_eq
  rw [val_mul, val_add, val_add, val_mul, val_mul, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.left_distrib]

theorem add_zero {n : Nat} (a : Fin (n + 1)) : a + 0 = a := by
  apply eq_of_val_eq
  show (a.val + 0 % (n + 1)) % (n + 1) = a.val
  rw [Nat.zero_mod, Nat.add_zero, mod_val]

theorem zero_add {n : Nat} (a : Fin (n + 1)) : 0 + a = a := by rw [add_comm]; exact add_zero a

theorem mul_one {n : Nat} (a : Fin (n + 1)) : a * 1 = a := by
  apply eq_of_val_eq
  show (a.val * (1 % (n + 1))) % (n + 1) = a.val
  rw [Nat.mul_mod_mod, Nat.mul_one, mod_val]

theorem add_neg_cancel {n : Nat} (a : Fin n) : a + -a = ⟨0, a.pos⟩ := by
  apply eq_of_val_eq
  rw [val_add, val_neg, Nat.add_mod_mod]
  have : a.val + (n - a.val) = n := by have := a.isLt; omega
  rw [this, Nat.mod_self]

theorem sub_eq_add_neg {n : Nat} (a b : Fin n) : a - b = a + -b := by
  apply eq_of_val_eq
  rw [val_sub, val_add, val_neg, Nat.add_mod_mod, Nat.add_comm]

theorem val_add_of_lt {n : Nat} {a b : Fin n} (h : a.val + b.val < n) : (a + b).val = a.val + b.val := by
  rw [val_add, Nat.mod_eq_of_lt h]

example : (3 : Fin 5) + 4 = 2 := by decide
example : (3 : Fin 5) - 4 = 4 := by decide
example : (3 : Fin 5) * 4 = 2 := by decide
example : -(2 : Fin 5) = 3 := by decide
example : (last 7).val = 7 := rfl
example : (2 : Fin 5) < 3 := by decide

end Fin
