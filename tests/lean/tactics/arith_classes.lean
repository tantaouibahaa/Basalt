-- Numerals and operators through `OfNat` and the heterogeneous arithmetic
-- classes, at `Nat` and at a user type; `if`-`then`-`else` proofs with
-- `split`; mutual recursion, `where`, structure defaults and `deriving`.

/-! ## A user type with numerals and arithmetic -/

structure Mod7 where
  val : Nat

namespace Mod7

instance : OfNat Mod7 n := ⟨⟨n % 7⟩⟩
instance : Add Mod7 := ⟨fun a b => ⟨(a.val + b.val) % 7⟩⟩
instance : Mul Mod7 := ⟨fun a b => ⟨(a.val * b.val) % 7⟩⟩

example : (3 : Mod7).val = 3 := rfl
example : (10 : Mod7).val = 3 := rfl
example : ((5 : Mod7) + 4).val = 2 := rfl
example : ((3 : Mod7) * 5).val = 1 := rfl
example (x : Mod7) : (x + 1).val = (x.val + 1) % 7 := rfl
example (x : Mod7) : (x + 2 * x).val = (x.val + (2 * x.val) % 7) % 7 := rfl

end Mod7

/-! ## Mixed `Nat` arithmetic through the classes -/

example (a b : Nat) : a + b * 2 = 2 * b + a := by omega
example (a b : Nat) (h : a < b) : a / 2 < b := by omega
example (n : Nat) : n % 2 < 2 := by omega
example (n : Nat) : 2 * (n / 2) + n % 2 = n := by omega
example : (17 : Nat) / 5 = 3 := by decide
example : 2 ^ 10 = 1024 := by decide
example (x y : Nat) (h : x = y) : x + 0 = y := by simp [h]
example (x : Nat) : x * 1 + 0 = x := by simp
example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a + 1 = c + 1 := by rw [h₁, h₂]
example (a : Nat) (h : 3 ≤ a) : 1 < a := by omega
example : (3 == 3) = true := rfl
example : (3 != 4) = true := rfl
example : (12 &&& 10) = 8 := by decide
example : (12 ||| 3) = 15 := by decide
example : (1 <<< 4) = 16 := by decide

/-! ## `if`-`then`-`else` -/

def max' (a b : Nat) : Nat := if a ≤ b then b else a

theorem le_max' (a b : Nat) : a ≤ max' a b := by
  unfold max'
  split <;> omega

theorem max'_comm (a b : Nat) : max' a b = max' b a := by
  unfold max'
  split <;> split <;> omega

theorem max'_self (a : Nat) : max' a a = a := by simp [max']

def clampSub (a b : Nat) : Nat := if h : b ≤ a then a - b else 0

theorem clampSub_le (a b : Nat) : clampSub a b ≤ a := by
  unfold clampSub
  split
  · omega
  · omega

example : (if 3 < 5 then 1 else 2) = 1 := by simp
example (p : Prop) [Decidable p] (x : Nat) : (if p then x else x) = x := by simp
example (b : Bool) : (b && true) = b := by cases b <;> rfl
example : (true || false) = true := rfl
example : (!false) = true := rfl
example : cond true 1 2 = 1 := rfl

def isZero : Nat → Bool
  | 0 => true
  | _ + 1 => false

example : (if isZero 0 then 1 else 2) = 1 := rfl

def boolToNat (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

example : boolToNat (decide (2 < 3)) = 1 := rfl

/-! ## Mutual structural recursion -/

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

example : isEven 10 = true := rfl
example : isOdd 7 = true := by decide
theorem isEven_succ (n : Nat) : isEven (n + 1) = isOdd n := by simp [isEven]
theorem isOdd_add_two (n : Nat) : isOdd (n + 2) = isOdd n := by simp [isOdd, isEven]

theorem even_or_odd (n : Nat) : isEven n = true ∨ isOdd n = true := by
  induction n with
  | zero => simp [isEven]
  | succ k ih =>
    simp [isEven, isOdd]
    cases ih with
    | inl h => exact Or.inr h
    | inr h => exact Or.inl h

/-! ## `where` and `let rec` -/

def sumTo (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + k + 1)

example : sumTo 4 = 10 := rfl

def rev (xs : List Nat) : List Nat :=
  let rec loop : List Nat → List Nat → List Nat
    | [], acc => acc
    | x :: xs, acc => loop xs (x :: acc)
  loop xs []

example : rev [1, 2, 3] = [3, 2, 1] := rfl

/-! ## Structure defaults and `deriving` -/

structure Config where
  width : Nat := 80
  height : Nat := width / 2
  verbose : Bool

def c₁ : Config := { verbose := true }
example : c₁.height = 40 := rfl
example : ({ width := 100, verbose := false } : Config).height = 50 := rfl

inductive Color where
  | red | green | blue
  deriving DecidableEq, BEq, Inhabited

example : Color.red ≠ Color.blue := by decide
example : (Color.green == Color.green) = true := rfl
example : (default : Color) = Color.red := rfl
example (c : Color) : (if c = c then 1 else 0) = 1 := by simp
