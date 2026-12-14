def isZero (n : Nat) : Bool := n == 0

def both (a b : Bool) : Bool := a && b

def either (a b : Bool) : Bool := a || !b

def neq (a b : Nat) : Bool := a != b

theorem isZero_zero : isZero 0 = true := rfl

instance : DecidableEq Bool := inferInstance

example : (3 : Nat) < 5 := by decide
example : 10 % 3 = 1 := by decide
example : 2 ^ 10 = 1024 := by norm_num
example (a b : Nat) (h : a ≤ b) (h' : b ≤ a) : a = b := by omega
example (x : Nat) : x - x = 0 := by simp
example (p : Prop) [Decidable p] (h : ¬¬p) : p := by
  by_contra hn
  exact h hn
