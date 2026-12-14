-- Numerals, operators, `if`, mutual recursion, `where`, structure defaults
-- and `deriving` (elaborator only, no tactics: proofs are by `rfl`).

/-! ## Numerals through `OfNat` -/

structure Fin3 where
  val : Nat

instance : OfNat Fin3 n := ⟨⟨n % 3⟩⟩
instance : Add Fin3 := ⟨fun a b => ⟨(a.val + b.val) % 3⟩⟩
instance : Neg Fin3 := ⟨fun a => ⟨(3 - a.val) % 3⟩⟩

def three : Fin3 := 3
example : three.val = 0 := rfl
example : ((2 : Fin3) + 2).val = 1 := rfl
example : (-(1 : Fin3)).val = 2 := rfl
example (x : Fin3) : x + 1 = x + (1 : Fin3) := rfl

-- `x + 1` elaborates `1` at the type of `x`; a numeral alone defaults to `Nat`.
def addOne (x : Fin3) : Fin3 := x + 1
def n₀ := 5
example : n₀ = (5 : Nat) := rfl
example : @OfNat.ofNat Nat 7 (instOfNatNat 7) = 7 := rfl

/-! ## `Nat` operators (all accelerated in the kernel) -/

example : 2 + 3 * 4 = 14 := rfl
example : 2 ^ 64 = 18446744073709551616 := rfl
example : 100 / 7 = 14 := rfl
example : 100 % 7 = 2 := rfl
example : 100 - 101 = 0 := rfl
example : Nat.gcd 84 36 = 12 := rfl
example : (0xF0 &&& 0x3C) = 0x30 := rfl
example : (5 ^^^ 3) = 6 := rfl
example : 3 < 5 := Nat.le_of_ble_eq_true 4 5 rfl
example : (3 == 3) = true := rfl
example : ([1, 2] ++ [3]) = [1, 2, 3] := rfl

/-! ## Conditionals -/

def sign (n : Nat) : Nat := if n = 0 then 0 else 1
example : sign 0 = 0 := rfl
example : sign 7 = 1 := rfl

def safePred (n : Nat) : Nat := if h : 0 < n then n - 1 else 0
example : safePred 5 = 4 := rfl

def both (a b : Bool) : Bool := a && !b || cond a false b
example : both true false = true := rfl
example : both false true = true := rfl

def flag (n : Nat) : Bool := n < 10
example : flag 3 = true := rfl

/-! ## Mutual recursion, `where`, defaults, `deriving` -/

mutual
def evenB : Nat → Bool
  | 0 => true
  | n + 1 => oddB n
def oddB : Nat → Bool
  | 0 => false
  | n + 1 => evenB n
end

example : evenB 6 = true := rfl
example : oddB 6 = false := rfl

def triple (n : Nat) : Nat := helper n + n
where
  helper (k : Nat) : Nat := 2 * k

example : triple 4 = 12 := rfl

structure Point where
  x : Nat := 0
  y : Nat := x + 1

example : ({} : Point).y = 1 := rfl
example : ({ x := 5 } : Point).y = 6 := rfl

inductive Suit where
  | hearts | spades
  deriving DecidableEq, Inhabited

example : decide (Suit.hearts = Suit.spades) = false := rfl
example : (default : Suit) = Suit.hearts := rfl
