/-! Projections after closed terms, numeral separators and Lean's prefix
operator precedences. -/

def listLen : Nat := [1, 2, 3].length

def strLen : Nat := "hello".length

def charNat : Nat := 'a'.toNat

def pairFst (f : Nat → Nat × Nat) (x : Nat) : Nat := (f x).1

def anonSnd : Nat := (⟨1, 2⟩ : Nat × Nat).2 + ⟨3, 4⟩.2

def tupleChain : Nat := (1, 2).fst.succ

def mapLen (xs : List Nat) : Nat := [xs, xs].map List.length |>.length

def cdotProj : Nat × Nat → Nat := (·.1)

def million : Nat := 1_000_000

def mask : Nat := 0xff_ff + 0b1010_1010 + 0o7_7

theorem not_not_paren (b : Bool) : (!(!b)) = b := by cases b <;> rfl

def boolExpr (a b : Bool) : Bool := !a && b || !(a && b)

def negSub (f x : Int) : Int := f -x

def negPow (x : Int) : Int := -x ^ 2 + -f x * 3

def coeArg (n : Nat) : Int := ↑n.succ + 1

theorem notEq (a b : Nat) : ¬a = b ∨ ¬ ¬ a = b := sorry

def orElse (a b c : Option Nat) : Option Nat := a <|> b <|> c

def bits (a b : Nat) : Nat := a <<< 2 ||| b >>> 1 &&& ~~~a ^^^ b

def memUnion (a : Nat) (s t : Set Nat) : Prop := a ∈ s ∪ t ∧ a ∉ t ∩ s

def pipeIdx (f : Nat → Nat × Nat) (x : Nat) : Nat := f x |>.1
