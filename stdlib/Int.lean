/-!
# Integers

`Int` is Lean 4's inductive: `ofNat n` is `n`, `negSucc n` is `-(n + 1)`.
The operations are Lean core's definitions, by pattern matching down to
`Nat` operations, so concrete computations reduce in the kernel with its
`Nat` acceleration.

Division: `/` and `%` are Lean's Euclidean `Int.ediv`/`Int.emod`
(`0 ≤ a % b` for `b ≠ 0`); `Int.tdiv`/`Int.tmod` round toward zero (C, Rust
and ARM64 `sdiv`), and `Int.div`/`Int.mod` are their historical names.
Division by zero gives `0` (and `a % 0 = a`).

Proofs: every integer is a difference of naturals, `x = subNatNat
x.toNat x.negPart` (`Int.eq_subNatNat`), and `+`, `-`, `*`, `≤`, `<`, `=` on
differences are `Nat` statements (`subNatNat_add`, `neg_subNatNat`,
`subNatNat_mul`, `subNatNat_le_iff`, ...). The ring and order laws follow
from `Nat` lemmas and `omega`; the same reduction is how `omega` handles
`Int` goals.
-/

import NatLemmas

inductive Int : Type where
  | ofNat : Nat → Int
  | negSucc : Nat → Int

namespace Int

instance instOfNat {n : Nat} : OfNat Int n := ⟨Int.ofNat n⟩

instance instInhabited : Inhabited Int := ⟨ofNat 0⟩

/-- `-n` for a natural `n`. -/
def negOfNat : Nat → Int
  | 0 => ofNat 0
  | n + 1 => negSucc n

protected def neg (n : Int) : Int :=
  match n with
  | ofNat n => negOfNat n
  | negSucc n => ofNat (n + 1)

/-- `m - n` for naturals `m`, `n`. -/
def subNatNat (m n : Nat) : Int :=
  match (n - m : Nat) with
  | 0 => ofNat (m - n)
  | k + 1 => negSucc k

protected def add (m n : Int) : Int :=
  match m, n with
  | ofNat m, ofNat n => ofNat (m + n)
  | ofNat m, negSucc n => subNatNat m (n + 1)
  | negSucc m, ofNat n => subNatNat n (m + 1)
  | negSucc m, negSucc n => negSucc (m + n + 1)

protected def mul (m n : Int) : Int :=
  match m, n with
  | ofNat m, ofNat n => ofNat (m * n)
  | ofNat m, negSucc n => negOfNat (m * (n + 1))
  | negSucc m, ofNat n => negOfNat ((m + 1) * n)
  | negSucc m, negSucc n => ofNat ((m + 1) * (n + 1))

instance instNeg : Neg Int := ⟨Int.neg⟩
instance instAdd : Add Int := ⟨Int.add⟩
instance instMul : Mul Int := ⟨Int.mul⟩

protected def sub (m n : Int) : Int := m + -n

instance instSub : Sub Int := ⟨Int.sub⟩

/-- `0 ≤ x`. -/
inductive NonNeg : Int → Prop where
  | mk (n : Nat) : NonNeg (ofNat n)

protected def le (a b : Int) : Prop := NonNeg (b - a)

instance instLE : LE Int := ⟨Int.le⟩

protected def lt (a b : Int) : Prop := a + 1 ≤ b

instance instLT : LT Int := ⟨Int.lt⟩

/-- The absolute value, as a natural. -/
def natAbs (m : Int) : Nat :=
  match m with
  | ofNat m => m
  | negSucc m => m + 1

/-- `x` if `0 ≤ x`, else `0`. -/
def toNat (m : Int) : Nat :=
  match m with
  | ofNat m => m
  | negSucc _ => 0

/-- `-x` if `x < 0`, else `0` (so `x = toNat x - negPart x`). -/
def negPart (m : Int) : Nat :=
  match m with
  | ofNat _ => 0
  | negSucc m => m + 1

def sign (m : Int) : Int :=
  match m with
  | ofNat 0 => 0
  | ofNat (_ + 1) => 1
  | negSucc _ => -1

/-! ## Decidability -/

theorem ofNat_inj {m n : Nat} (h : ofNat m = ofNat n) : m = n := by injection h

theorem negSucc_inj {m n : Nat} (h : negSucc m = negSucc n) : m = n := by injection h

theorem ofNat_ne_negSucc (m n : Nat) : ofNat m ≠ negSucc n := by intro h; cases h

theorem negSucc_ne_ofNat (m n : Nat) : negSucc m ≠ ofNat n := by intro h; cases h

instance decEq (a b : Int) : Decidable (a = b) :=
  match a, b with
  | ofNat m, ofNat n =>
    (match Nat.decEq m n with
    | .isTrue h => .isTrue (congrArg ofNat h)
    | .isFalse h => .isFalse (fun e => h (ofNat_inj e)))
  | ofNat m, negSucc n => .isFalse (ofNat_ne_negSucc m n)
  | negSucc m, ofNat n => .isFalse (negSucc_ne_ofNat m n)
  | negSucc m, negSucc n =>
    (match Nat.decEq m n with
    | .isTrue h => .isTrue (congrArg negSucc h)
    | .isFalse h => .isFalse (fun e => h (negSucc_inj e)))

instance instDecidableEq : DecidableEq Int := Int.decEq

instance instBEq : BEq Int := ⟨fun a b => decide (a = b)⟩

theorem not_nonNeg_negSucc (n : Nat) : ¬NonNeg (negSucc n) := by intro h; cases h

def decNonNeg (m : Int) : Decidable (NonNeg m) :=
  match m with
  | ofNat m => .isTrue (NonNeg.mk m)
  | negSucc m => .isFalse (not_nonNeg_negSucc m)

instance decLe (a b : Int) : Decidable (a ≤ b) := decNonNeg (b - a)

instance decLt (a b : Int) : Decidable (a < b) := decNonNeg (b - (a + 1))

/-! ## Computation -/

example : (3 : Int) + (-5) = -2 := by decide
example : (-3 : Int) * (-5) = 15 := by decide
example : (7 : Int) - 10 < 0 := by decide

/-! ## Differences of naturals -/

theorem subNatNat_of_le {m n : Nat} (h : n ≤ m) : subNatNat m n = ofNat (m - n) := by
  unfold subNatNat
  rw [Nat.sub_eq_zero_of_le h]

theorem subNatNat_of_lt {m n : Nat} (h : m < n) : subNatNat m n = negSucc (n - m - 1) := by
  unfold subNatNat
  have e : n - m = (n - m - 1) + 1 := by omega
  rw [e]
  rfl

theorem ofNat_eq_subNatNat (n : Nat) : ofNat n = subNatNat n 0 := by
  rw [subNatNat_of_le (Nat.zero_le n)]
  rfl

theorem negSucc_eq_subNatNat (n : Nat) : negSucc n = subNatNat 0 (n + 1) := by
  rw [subNatNat_of_lt (Nat.succ_le_succ (Nat.zero_le n))]
  rfl

theorem negOfNat_eq_subNatNat (n : Nat) : negOfNat n = subNatNat 0 n := by
  cases n with
  | zero => rfl
  | succ n => exact negSucc_eq_subNatNat n

/-- Two differences are equal when they are equal "cross-multiplied". -/
theorem subNatNat_congr {a b c d : Nat} (h : a + d = c + b) : subNatNat a b = subNatNat c d := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    have hcd : c < d := by omega
    rw [subNatNat_of_lt hab, subNatNat_of_lt hcd]
    have : b - a - 1 = d - c - 1 := by omega
    rw [this]
  | inr hab =>
    have hcd : d ≤ c := by omega
    rw [subNatNat_of_le hab, subNatNat_of_le hcd]
    have : a - b = c - d := by omega
    rw [this]

theorem eq_subNatNat (x : Int) : x = subNatNat (toNat x) (negPart x) := by
  cases x with
  | ofNat n => exact ofNat_eq_subNatNat n
  | negSucc n => exact negSucc_eq_subNatNat n

theorem exists_subNatNat (x : Int) : ∃ p n : Nat, x = subNatNat p n := ⟨_, _, eq_subNatNat x⟩

theorem subNatNat_add (a b c d : Nat) : subNatNat a b + subNatNat c d = subNatNat (a + c) (b + d) := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      have h3 : a + c < b + d := by omega
      rw [subNatNat_of_lt hab, subNatNat_of_lt hcd, subNatNat_of_lt h3]
      show negSucc (b - a - 1 + (d - c - 1) + 1) = _
      have : b - a - 1 + (d - c - 1) + 1 = b + d - (a + c) - 1 := by omega
      rw [this]
    | inr hcd =>
      rw [subNatNat_of_lt hab, subNatNat_of_le hcd]
      show subNatNat (c - d) (b - a - 1 + 1) = _
      exact subNatNat_congr (by omega)
  | inr hab =>
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      rw [subNatNat_of_le hab, subNatNat_of_lt hcd]
      show subNatNat (a - b) (d - c - 1 + 1) = _
      exact subNatNat_congr (by omega)
    | inr hcd =>
      have h3 : b + d ≤ a + c := by omega
      rw [subNatNat_of_le hab, subNatNat_of_le hcd, subNatNat_of_le h3]
      show ofNat (a - b + (c - d)) = _
      have : a - b + (c - d) = a + c - (b + d) := by omega
      rw [this]

theorem neg_subNatNat (a b : Nat) : -subNatNat a b = subNatNat b a := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    rw [subNatNat_of_lt hab]
    show ofNat (b - a - 1 + 1) = _
    rw [ofNat_eq_subNatNat]
    exact subNatNat_congr (by omega)
  | inr hab =>
    rw [subNatNat_of_le hab]
    show negOfNat (a - b) = _
    rw [negOfNat_eq_subNatNat]
    exact subNatNat_congr (by omega)

theorem subNatNat_sub (a b c d : Nat) : subNatNat a b - subNatNat c d = subNatNat (a + d) (b + c) := by
  show subNatNat a b + -subNatNat c d = _
  rw [neg_subNatNat, subNatNat_add]

theorem ofNat_mul_subNatNat (n a b : Nat) : ofNat n * subNatNat a b = subNatNat (n * a) (n * b) := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    rw [subNatNat_of_lt hab]
    show negOfNat (n * (b - a - 1 + 1)) = _
    rw [negOfNat_eq_subNatNat]
    have e : b - a - 1 + 1 = b - a := by omega
    rw [e, Nat.mul_sub]
    have := Nat.mul_le_mul_left n (Nat.le_of_lt hab)
    exact subNatNat_congr (by omega)
  | inr hab =>
    rw [subNatNat_of_le hab]
    show ofNat (n * (a - b)) = _
    rw [ofNat_eq_subNatNat, Nat.mul_sub]
    have := Nat.mul_le_mul_left n hab
    exact subNatNat_congr (by omega)

theorem subNatNat_mul (a b c d : Nat) :
    subNatNat a b * subNatNat c d = subNatNat (a * c + b * d) (a * d + b * c) := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    rw [subNatNat_of_lt hab]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hab
    have e1 : Nat.succ a + p - a - 1 = p := by omega
    rw [e1]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      rw [subNatNat_of_lt hcd]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hcd
      have e2 : Nat.succ c + q - c - 1 = q := by omega
      rw [e2]
      show ofNat ((p + 1) * (q + 1)) = _
      rw [ofNat_eq_subNatNat]
      apply subNatNat_congr
      simp only [Nat.left_distrib, Nat.right_distrib, Nat.add_succ, Nat.succ_mul, Nat.mul_succ]
      omega
    | inr hcd =>
      rw [subNatNat_of_le hcd]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hcd
      have e2 : d + q - d = q := by omega
      rw [e2]
      show negOfNat ((p + 1) * q) = _
      rw [negOfNat_eq_subNatNat]
      apply subNatNat_congr
      simp only [Nat.left_distrib, Nat.right_distrib, Nat.add_succ, Nat.succ_mul, Nat.mul_succ]
      omega
  | inr hab =>
    rw [subNatNat_of_le hab]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hab
    have e1 : b + p - b = p := by omega
    rw [e1]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      rw [subNatNat_of_lt hcd]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hcd
      have e2 : Nat.succ c + q - c - 1 = q := by omega
      rw [e2]
      show negOfNat (p * (q + 1)) = _
      rw [negOfNat_eq_subNatNat]
      apply subNatNat_congr
      simp only [Nat.left_distrib, Nat.right_distrib, Nat.add_succ, Nat.succ_mul, Nat.mul_succ]
      omega
    | inr hcd =>
      rw [subNatNat_of_le hcd]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hcd
      have e2 : d + q - d = q := by omega
      rw [e2]
      show ofNat (p * q) = _
      rw [ofNat_eq_subNatNat]
      apply subNatNat_congr
      simp only [Nat.left_distrib, Nat.right_distrib, Nat.add_succ, Nat.succ_mul, Nat.mul_succ]
      omega

theorem nonNeg_subNatNat_iff (a b : Nat) : NonNeg (subNatNat a b) ↔ b ≤ a := by
  constructor
  · intro h
    cases Nat.lt_or_ge a b with
    | inl hab => rw [subNatNat_of_lt hab] at h; cases h
    | inr hab => exact hab
  · intro h
    rw [subNatNat_of_le h]
    exact NonNeg.mk _

theorem subNatNat_le_iff (a b c d : Nat) : subNatNat a b ≤ subNatNat c d ↔ a + d ≤ c + b := by
  show NonNeg (subNatNat c d - subNatNat a b) ↔ _
  rw [subNatNat_sub, nonNeg_subNatNat_iff]
  constructor <;> intro h <;> omega

theorem zero_eq_subNatNat : (0 : Int) = subNatNat 0 0 := ofNat_eq_subNatNat 0

/-- A numeral as a difference (used by `omega` on `Int`). -/
theorem lit_eq_subNatNat (n : Nat) : (@OfNat.ofNat Int n instOfNat) = subNatNat n 0 := ofNat_eq_subNatNat n

theorem one_eq_subNatNat : (1 : Int) = subNatNat 1 0 := ofNat_eq_subNatNat 1

theorem subNatNat_lt_iff (a b c d : Nat) : subNatNat a b < subNatNat c d ↔ a + d < c + b := by
  show subNatNat a b + 1 ≤ subNatNat c d ↔ _
  rw [one_eq_subNatNat, subNatNat_add, subNatNat_le_iff]
  constructor <;> intro h <;> omega

theorem subNatNat_eq_iff (a b c d : Nat) : subNatNat a b = subNatNat c d ↔ a + d = c + b := by
  constructor
  · intro h
    have r := (subNatNat_le_iff c d c d).2 (Nat.le_refl _)
    have h1 := (subNatNat_le_iff a b c d).1 (by rw [h]; exact r)
    have h2 := (subNatNat_le_iff c d a b).1 (by rw [← h]; rw [h]; exact r)
    omega
  · exact subNatNat_congr

/-! ## Ring laws -/

theorem add_comm (a b : Int) : a + b = b + a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_add, subNatNat_add]
  apply subNatNat_congr; omega

theorem add_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  obtain ⟨r, k, rfl⟩ := exists_subNatNat c
  rw [subNatNat_add, subNatNat_add, subNatNat_add, subNatNat_add]
  apply subNatNat_congr; omega

theorem add_zero (a : Int) : a + 0 = a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  rw [zero_eq_subNatNat, subNatNat_add]
  rfl

theorem zero_add (a : Int) : 0 + a = a := by rw [add_comm]; exact add_zero a

theorem add_left_neg (a : Int) : -a + a = 0 := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  rw [neg_subNatNat, subNatNat_add, zero_eq_subNatNat]
  apply subNatNat_congr; omega

theorem add_right_neg (a : Int) : a + -a = 0 := by rw [add_comm]; exact add_left_neg a

theorem sub_eq_add_neg (a b : Int) : a - b = a + -b := rfl

theorem sub_self (a : Int) : a - a = 0 := add_right_neg a

theorem sub_zero (a : Int) : a - 0 = a := add_zero a

theorem neg_neg (a : Int) : -(-a) = a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  rw [neg_subNatNat, neg_subNatNat]

theorem neg_zero : -(0 : Int) = 0 := rfl

theorem neg_add (a b : Int) : -(a + b) = -a + -b := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_add, neg_subNatNat, neg_subNatNat, neg_subNatNat, subNatNat_add]

theorem zero_sub (a : Int) : 0 - a = -a := zero_add (-a)

theorem sub_add_cancel (a b : Int) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : Int) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem neg_sub (a b : Int) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem add_left_cancel {a b c : Int} (h : a + b = a + c) : b = c := by
  have : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at this
  exact this

theorem eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have : a - b + b = 0 + b := by rw [h]
  rw [sub_add_cancel, zero_add] at this
  exact this

theorem sub_eq_zero_of_eq {a b : Int} (h : a = b) : a - b = 0 := by rw [h]; exact sub_self b

theorem mul_comm (a b : Int) : a * b = b * a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_mul, subNatNat_mul, Nat.mul_comm q p, Nat.mul_comm m n, Nat.mul_comm q n, Nat.mul_comm m p]
  apply subNatNat_congr; omega

theorem mul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  obtain ⟨r, k, rfl⟩ := exists_subNatNat c
  rw [subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_mul]
  apply subNatNat_congr
  simp only [Nat.left_distrib, Nat.right_distrib, Nat.mul_assoc]
  omega

theorem mul_one (a : Int) : a * 1 = a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  rw [one_eq_subNatNat, subNatNat_mul]
  apply subNatNat_congr
  simp only [Nat.mul_one, Nat.mul_zero]
  omega

theorem one_mul (a : Int) : 1 * a = a := by rw [mul_comm]; exact mul_one a

theorem mul_zero (a : Int) : a * 0 = 0 := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  rw [zero_eq_subNatNat, subNatNat_mul]
  apply subNatNat_congr
  simp only [Nat.mul_zero]

theorem zero_mul (a : Int) : 0 * a = 0 := by rw [mul_comm]; exact mul_zero a

theorem left_distrib (a b c : Int) : a * (b + c) = a * b + a * c := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  obtain ⟨r, k, rfl⟩ := exists_subNatNat c
  rw [subNatNat_add, subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_add]
  apply subNatNat_congr
  simp only [Nat.left_distrib]
  omega

theorem right_distrib (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : Int) : -a * b = -(a * b) := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [neg_subNatNat, subNatNat_mul, subNatNat_mul, neg_subNatNat]
  apply subNatNat_congr; omega

theorem mul_neg (a b : Int) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_eq_neg_one_mul (a : Int) : -a = -1 * a := by
  rw [neg_mul, one_mul]

theorem mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem add_sub_assoc (a b c : Int) : a + b - c = a + (b - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]

theorem add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm (a b c : Int) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

/-! ## Casts from `Nat` -/

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := rfl

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := rfl

theorem ofNat_zero : ofNat 0 = 0 := rfl

theorem ofNat_one : ofNat 1 = 1 := rfl

theorem ofNat_succ (n : Nat) : ofNat (n + 1) = ofNat n + 1 := rfl

theorem ofNat_sub {m n : Nat} (h : n ≤ m) : ofNat (m - n) = ofNat m - ofNat n := by
  rw [ofNat_eq_subNatNat, ofNat_eq_subNatNat m, ofNat_eq_subNatNat n, subNatNat_sub]
  apply subNatNat_congr; omega

theorem subNatNat_eq_sub (m n : Nat) : subNatNat m n = ofNat m - ofNat n := by
  rw [ofNat_eq_subNatNat m, ofNat_eq_subNatNat n, subNatNat_sub]
  apply subNatNat_congr; omega

theorem negSucc_eq (n : Nat) : negSucc n = -(ofNat n) - 1 := by
  rw [negSucc_eq_subNatNat, ofNat_eq_subNatNat, neg_subNatNat, one_eq_subNatNat, subNatNat_sub]

theorem neg_ofNat_succ (n : Nat) : -(ofNat (n + 1)) = negSucc n := rfl

theorem ofNat_inj_iff (m n : Nat) : ofNat m = ofNat n ↔ m = n := ⟨ofNat_inj, congrArg ofNat⟩

/-! ## Order -/

theorem le_def (a b : Int) : (a ≤ b) = NonNeg (b - a) := rfl

theorem lt_iff_add_one_le (a b : Int) : a < b ↔ a + 1 ≤ b := Iff.refl _

/-- `≤` on differences of naturals. -/
theorem le_iff_nat (a b : Int) : a ≤ b ↔ toNat a + negPart b ≤ toNat b + negPart a := by
  have h := subNatNat_le_iff (toNat a) (negPart a) (toNat b) (negPart b)
  rw [← eq_subNatNat a, ← eq_subNatNat b] at h
  exact h

theorem ofNat_le (m n : Nat) : ofNat m ≤ ofNat n ↔ m ≤ n := by
  rw [ofNat_eq_subNatNat m, ofNat_eq_subNatNat n, subNatNat_le_iff]
  try (constructor <;> intro h <;> omega)

theorem ofNat_lt (m n : Nat) : ofNat m < ofNat n ↔ m < n := by
  rw [ofNat_eq_subNatNat m, ofNat_eq_subNatNat n, subNatNat_lt_iff]
  try (constructor <;> intro h <;> omega)

theorem ofNat_nonneg (n : Nat) : 0 ≤ ofNat n := (ofNat_le 0 n).2 (Nat.zero_le n)

theorem negSucc_lt_zero (n : Nat) : negSucc n < 0 := by
  rw [negSucc_eq_subNatNat, zero_eq_subNatNat, subNatNat_lt_iff]
  omega

theorem le_refl (a : Int) : a ≤ a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  exact (subNatNat_le_iff p n p n).2 (Nat.le_refl _)

theorem le_trans {a b c : Int} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  obtain ⟨r, k, rfl⟩ := exists_subNatNat c
  rw [subNatNat_le_iff] at h₁ h₂ ⊢
  omega

theorem le_antisymm {a b : Int} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_le_iff] at h₁ h₂
  apply subNatNat_congr; omega

theorem le_total (a b : Int) : a ≤ b ∨ b ≤ a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_le_iff, subNatNat_le_iff]
  omega

theorem lt_iff_le_and_ne {a b : Int} : a < b ↔ a ≤ b ∧ a ≠ b := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_lt_iff, subNatNat_le_iff, ne_eq, subNatNat_eq_iff]
  constructor
  · intro h; constructor <;> omega
  · intro h; omega

theorem not_le {a b : Int} : ¬a ≤ b ↔ b < a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_lt_iff, subNatNat_le_iff]
  constructor <;> intro h <;> omega

theorem not_lt {a b : Int} : ¬a < b ↔ b ≤ a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_lt_iff, subNatNat_le_iff]
  constructor <;> intro h <;> omega

theorem lt_irrefl (a : Int) : ¬a < a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  rw [subNatNat_lt_iff]; omega

theorem le_of_lt {a b : Int} (h : a < b) : a ≤ b := (lt_iff_le_and_ne.1 h).1

theorem lt_of_lt_of_le {a b c : Int} (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  obtain ⟨r, k, rfl⟩ := exists_subNatNat c
  rw [subNatNat_lt_iff] at h₁ ⊢
  rw [subNatNat_le_iff] at h₂
  omega

theorem lt_of_le_of_lt {a b c : Int} (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  obtain ⟨r, k, rfl⟩ := exists_subNatNat c
  rw [subNatNat_lt_iff] at h₂ ⊢
  rw [subNatNat_le_iff] at h₁
  omega

theorem add_le_add {a b c d : Int} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  obtain ⟨r, k, rfl⟩ := exists_subNatNat c
  obtain ⟨s, l, rfl⟩ := exists_subNatNat d
  rw [subNatNat_le_iff] at h₁ h₂
  rw [subNatNat_add, subNatNat_add, subNatNat_le_iff]
  omega

theorem add_le_add_left {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b := add_le_add (le_refl c) h

theorem add_le_add_right {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := add_le_add h (le_refl c)

theorem neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_le_iff] at h
  rw [neg_subNatNat, neg_subNatNat, subNatNat_le_iff]
  omega

theorem sub_nonneg {a b : Int} : 0 ≤ a - b ↔ b ≤ a := by
  obtain ⟨p, n, rfl⟩ := exists_subNatNat a
  obtain ⟨q, m, rfl⟩ := exists_subNatNat b
  rw [subNatNat_sub, zero_eq_subNatNat, subNatNat_le_iff, subNatNat_le_iff]
  constructor <;> intro h <;> omega

theorem mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | negSucc n => exact absurd (lt_of_le_of_lt ha (negSucc_lt_zero n)) (lt_irrefl 0)
  | ofNat m =>
    cases b with
    | negSucc n => exact absurd (lt_of_le_of_lt hb (negSucc_lt_zero n)) (lt_irrefl 0)
    | ofNat n => exact ofNat_nonneg (m * n)

theorem nonneg_iff (a : Int) : 0 ≤ a ↔ ∃ n : Nat, a = ofNat n := by
  constructor
  · intro h
    cases a with
    | ofNat n => exact ⟨n, rfl⟩
    | negSucc n => exact absurd (lt_of_le_of_lt h (negSucc_lt_zero n)) (lt_irrefl 0)
  · intro h
    obtain ⟨n, rfl⟩ := h
    exact ofNat_nonneg n

theorem lt_iff_neg (a : Int) : a < 0 ↔ ∃ n : Nat, a = negSucc n := by
  constructor
  · intro h
    cases a with
    | ofNat n => exact absurd (lt_of_le_of_lt (ofNat_nonneg n) h) (lt_irrefl 0)
    | negSucc n => exact ⟨n, rfl⟩
  · intro h
    obtain ⟨n, rfl⟩ := h
    exact negSucc_lt_zero n

/-! ## `natAbs`, `toNat`, `negPart` -/

theorem natAbs_ofNat (n : Nat) : natAbs (ofNat n) = n := rfl

theorem natAbs_negSucc (n : Nat) : natAbs (negSucc n) = n + 1 := rfl

theorem natAbs_negOfNat (n : Nat) : natAbs (negOfNat n) = n := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem natAbs_neg (a : Int) : natAbs (-a) = natAbs a := by
  cases a with
  | ofNat n => exact natAbs_negOfNat n
  | negSucc n => rfl

theorem natAbs_eq_zero {a : Int} : natAbs a = 0 ↔ a = 0 := by
  cases a with
  | ofNat n => exact ⟨fun h => congrArg ofNat h, fun h => ofNat_inj h⟩
  | negSucc n => exact ⟨fun h => absurd h (Nat.succ_ne_zero n), fun h => absurd h (negSucc_ne_ofNat n 0)⟩

theorem natAbs_mul (a b : Int) : natAbs (a * b) = natAbs a * natAbs b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => exact natAbs_negOfNat (m * (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n => exact natAbs_negOfNat ((m + 1) * n)
    | negSucc n => rfl

theorem natAbs_of_nonneg {a : Int} (h : 0 ≤ a) : ofNat (natAbs a) = a := by
  obtain ⟨n, rfl⟩ := (nonneg_iff a).1 h
  rfl

theorem ofNat_natAbs_of_neg {a : Int} (h : a < 0) : ofNat (natAbs a) = -a := by
  obtain ⟨n, rfl⟩ := (lt_iff_neg a).1 h
  rfl

theorem toNat_of_nonneg {a : Int} (h : 0 ≤ a) : ofNat (toNat a) = a := by
  obtain ⟨n, rfl⟩ := (nonneg_iff a).1 h
  rfl

theorem toNat_ofNat (n : Nat) : toNat (ofNat n) = n := rfl

theorem toNat_sub_negPart (a : Int) : ofNat (toNat a) - ofNat (negPart a) = a := by
  rw [← subNatNat_eq_sub]; exact Eq.symm (eq_subNatNat a)

theorem toNat_eq_zero {a : Int} : toNat a = 0 ↔ a ≤ 0 := by
  cases a with
  | ofNat n =>
    rw [toNat_ofNat, ← ofNat_zero, ofNat_le]
    constructor <;> intro h <;> omega
  | negSucc n => exact ⟨fun _ => le_of_lt (negSucc_lt_zero n), fun _ => rfl⟩

/-! ## Division

Lean core's conventions: `/` and `%` are `ediv`/`emod` (`0 ≤ a % b < |b|`
for `b ≠ 0`), `tdiv`/`tmod` truncate toward zero (`tmod a b` has the sign
of `a`), and division by zero gives `0`, with `a % 0 = a`. -/

/-- Division rounding toward zero (ARM64 `sdiv`, C, Rust). -/
def tdiv (m n : Int) : Int :=
  match m, n with
  | ofNat m, ofNat n => ofNat (m / n)
  | ofNat m, negSucc n => -(ofNat (m / (n + 1)))
  | negSucc m, ofNat n => -(ofNat ((m + 1) / n))
  | negSucc m, negSucc n => ofNat ((m + 1) / (n + 1))

/-- The remainder of `tdiv`, with the sign of the dividend. -/
def tmod (m n : Int) : Int :=
  match m with
  | ofNat m => ofNat (m % natAbs n)
  | negSucc m => -(ofNat ((m + 1) % natAbs n))

/-- Lean's historical name for `tdiv`. -/
abbrev div : Int → Int → Int := tdiv

/-- Lean's historical name for `tmod`. -/
abbrev mod : Int → Int → Int := tmod

/-- Euclidean division (`/` on `Int`). -/
def ediv (m n : Int) : Int :=
  match m, n with
  | ofNat m, ofNat n => ofNat (m / n)
  | ofNat m, negSucc n => -(ofNat (m / (n + 1)))
  | negSucc _, ofNat 0 => ofNat 0
  | negSucc m, ofNat (n + 1) => negSucc (m / (n + 1))
  | negSucc m, negSucc n => ofNat (m / (n + 1) + 1)

/-- Euclidean remainder (`%` on `Int`): `0 ≤ m % n` for `n ≠ 0`. -/
def emod (m n : Int) : Int :=
  match m with
  | ofNat m => ofNat (m % natAbs n)
  | negSucc m => subNatNat (natAbs n) (m % natAbs n + 1)

instance instDiv : Div Int := ⟨ediv⟩

instance instMod : Mod Int := ⟨emod⟩

example : (-7 : Int) / 2 = -4 := by decide
example : (-7 : Int) % 2 = 1 := by decide
example : tdiv (-7) 2 = -3 := by decide
example : tmod (-7) 2 = -1 := by decide
example : (7 : Int) / (-2) = -3 := by decide
example : (7 : Int) % (-2) = 1 := by decide
example : (5 : Int) / 0 = 0 := by decide
example : (-5 : Int) % 0 = -5 := by decide

theorem ofNat_ediv (m n : Nat) : ofNat (m / n) = ofNat m / ofNat n := rfl

theorem ofNat_emod (m n : Nat) : ofNat (m % n) = ofNat m % ofNat n := rfl

theorem ofNat_tdiv (m n : Nat) : ofNat (m / n) = tdiv (ofNat m) (ofNat n) := rfl

theorem ofNat_tmod (m n : Nat) : ofNat (m % n) = tmod (ofNat m) (ofNat n) := rfl

theorem ediv_zero (a : Int) : a / 0 = 0 := by
  cases a with
  | ofNat m => show ofNat (m / 0) = 0; rw [Nat.div_zero]
  | negSucc m => rfl

theorem emod_zero (a : Int) : a % 0 = a := by
  cases a with
  | ofNat m => show ofNat (m % 0) = _; rw [Nat.mod_zero]
  | negSucc m =>
    show subNatNat 0 (m % 0 + 1) = _
    rw [Nat.mod_zero, negSucc_eq_subNatNat]

theorem tdiv_zero (a : Int) : tdiv a 0 = 0 := by
  cases a with
  | ofNat m => show ofNat (m / 0) = 0; rw [Nat.div_zero]
  | negSucc m => show -(ofNat ((m + 1) / 0)) = 0; rw [Nat.div_zero]; rfl

theorem tmod_zero (a : Int) : tmod a 0 = a := by
  cases a with
  | ofNat m => show ofNat (m % 0) = _; rw [Nat.mod_zero]
  | negSucc m => show -(ofNat ((m + 1) % 0)) = _; rw [Nat.mod_zero]; rfl

/-- `a % b + b * (a / b) = a`. -/
theorem emod_add_ediv (a b : Int) : a % b + b * (a / b) = a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofNat (m % n + n * (m / n)) = ofNat m
      rw [Nat.mod_add_div]
    | negSucc n =>
      show ofNat (m % (n + 1)) + negSucc n * -(ofNat (m / (n + 1))) = ofNat m
      have := Nat.mod_add_div m (n + 1)
      rw [negSucc_eq_subNatNat, ofNat_eq_subNatNat (m / (n + 1)), neg_subNatNat, subNatNat_mul,
        ofNat_eq_subNatNat (m % (n + 1)), ofNat_eq_subNatNat m, subNatNat_add]
      apply subNatNat_congr
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        show subNatNat 0 (m % 0 + 1) + 0 * 0 = negSucc m
        rw [Nat.mod_zero, negSucc_eq_subNatNat]
        rfl
      | succ n =>
        show subNatNat (n + 1) (m % (n + 1) + 1) + ofNat (n + 1) * negSucc (m / (n + 1)) = negSucc m
        have := Nat.mod_add_div m (n + 1)
        rw [negSucc_eq_subNatNat (m / (n + 1)), ofNat_eq_subNatNat (n + 1), subNatNat_mul, subNatNat_add,
          negSucc_eq_subNatNat]
        apply subNatNat_congr
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_succ]
        omega
    | negSucc n =>
      show subNatNat (n + 1) (m % (n + 1) + 1) + negSucc n * ofNat (m / (n + 1) + 1) = negSucc m
      have := Nat.mod_add_div m (n + 1)
      rw [negSucc_eq_subNatNat n, ofNat_eq_subNatNat (m / (n + 1) + 1), subNatNat_mul, subNatNat_add,
        negSucc_eq_subNatNat]
      apply subNatNat_congr
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_succ]
      omega

theorem ediv_add_emod (a b : Int) : b * (a / b) + a % b = a := by
  rw [add_comm]; exact emod_add_ediv a b

theorem emod_nonneg (a : Int) {b : Int} (h : b ≠ 0) : 0 ≤ a % b := by
  cases a with
  | ofNat m => exact ofNat_nonneg _
  | negSucc m =>
    show 0 ≤ subNatNat (natAbs b) (m % natAbs b + 1)
    have hb : 0 < natAbs b := Nat.pos_of_ne_zero (fun e => h (natAbs_eq_zero.1 e))
    have := Nat.mod_lt m hb
    rw [zero_eq_subNatNat, subNatNat_le_iff]
    omega

theorem emod_lt_of_pos (a : Int) {b : Int} (h : 0 < b) : a % b < b := by
  obtain ⟨n, rfl⟩ := (nonneg_iff b).1 (le_of_lt h)
  have hn : 0 < n := (ofNat_lt 0 n).1 h
  cases a with
  | ofNat m => exact (ofNat_lt _ _).2 (Nat.mod_lt m hn)
  | negSucc m =>
    show subNatNat n (m % n + 1) < ofNat n
    rw [ofNat_eq_subNatNat n, subNatNat_lt_iff]
    omega

/-- The facts `omega` uses about `a / k` and `a % k` for a numeral `k > 0`. -/
theorem emod_ediv_facts (a : Int) (k : Nat) (h : 0 < k) :
    a % ofNat k + ofNat k * (a / ofNat k) = a ∧ 0 ≤ a % ofNat k ∧ a % ofNat k < ofNat k := by
  have hk : ofNat k ≠ 0 := by
    intro e
    have e' : k = 0 := ofNat_inj e
    omega
  exact ⟨emod_add_ediv a (ofNat k), emod_nonneg a hk, emod_lt_of_pos a ((ofNat_lt 0 k).2 h)⟩

/-- `tmod a b + b * tdiv a b = a`. -/
theorem tmod_add_tdiv (a b : Int) : tmod a b + b * tdiv a b = a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofNat (m % n + n * (m / n)) = ofNat m
      rw [Nat.mod_add_div]
    | negSucc n =>
      show ofNat (m % (n + 1)) + negSucc n * -(ofNat (m / (n + 1))) = ofNat m
      have := Nat.mod_add_div m (n + 1)
      rw [negSucc_eq_subNatNat, ofNat_eq_subNatNat (m / (n + 1)), neg_subNatNat, subNatNat_mul,
        ofNat_eq_subNatNat (m % (n + 1)), ofNat_eq_subNatNat m, subNatNat_add]
      apply subNatNat_congr
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      show -(ofNat ((m + 1) % n)) + ofNat n * -(ofNat ((m + 1) / n)) = negSucc m
      have := Nat.mod_add_div (m + 1) n
      rw [ofNat_eq_subNatNat ((m + 1) % n), ofNat_eq_subNatNat ((m + 1) / n), ofNat_eq_subNatNat n,
        neg_subNatNat, neg_subNatNat, subNatNat_mul, subNatNat_add, negSucc_eq_subNatNat]
      apply subNatNat_congr
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      omega
    | negSucc n =>
      show -(ofNat ((m + 1) % (n + 1))) + negSucc n * ofNat ((m + 1) / (n + 1)) = negSucc m
      have := Nat.mod_add_div (m + 1) (n + 1)
      rw [ofNat_eq_subNatNat ((m + 1) % (n + 1)), ofNat_eq_subNatNat ((m + 1) / (n + 1)),
        negSucc_eq_subNatNat n, neg_subNatNat, subNatNat_mul, subNatNat_add, negSucc_eq_subNatNat]
      apply subNatNat_congr
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      omega

theorem tdiv_add_tmod (a b : Int) : b * tdiv a b + tmod a b = a := by
  rw [add_comm]; exact tmod_add_tdiv a b

theorem natAbs_tmod_lt (a : Int) {b : Int} (h : b ≠ 0) : natAbs (tmod a b) < natAbs b := by
  have hb : 0 < natAbs b := Nat.pos_of_ne_zero (fun e => h (natAbs_eq_zero.1 e))
  cases a with
  | ofNat m => exact Nat.mod_lt m hb
  | negSucc m =>
    show natAbs (-(ofNat ((m + 1) % natAbs b))) < _
    rw [natAbs_neg]
    exact Nat.mod_lt (m + 1) hb

theorem tmod_nonneg {a : Int} (b : Int) (h : 0 ≤ a) : 0 ≤ tmod a b := by
  obtain ⟨m, rfl⟩ := (nonneg_iff a).1 h
  exact ofNat_nonneg _

end Int
