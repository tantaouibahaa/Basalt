def Nat.myAdd (a b : Nat) : Nat := a + b

infixl:65 " +' " => Nat.myAdd
infixr:67 " ::: " => List.cons
prefix:max "√" => Nat.sqrt
postfix:max "⁺" => Nat.succ

notation:50 a " ≺ " b => a < b
notation "‖" x "‖" => Int.natAbs x
local notation "ℕ" => Nat

def double (n : ℕ) : ℕ := n +' n

example : 1 +' 2 +' 3 = 6 := rfl
example : (1 ::: 2 ::: []) = [1, 2] := rfl
example : 3⁺ = 4 := rfl
example : √16 = 4 := by decide
example : (1 : Nat) ≺ 2 := by decide
example : ‖(-3 : Int)‖ = 3 := rfl
theorem myAdd_comm (a b : ℕ) : a +' b = b +' a := Nat.add_comm a b

infix:50 " ≈≈ " => fun a b => a = b
example : (2 : Nat) ≈≈ 2 := rfl
