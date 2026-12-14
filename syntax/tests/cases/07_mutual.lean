mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n

  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | succ (n : Nat) (h : Odd n) : Even (n + 1)

inductive Odd : Nat → Prop where
  | succ (n : Nat) (h : Even n) : Odd (n + 1)
end

theorem even_two : Even 2 := Even.succ 1 (Odd.succ 0 Even.zero)

#eval isEven 10
