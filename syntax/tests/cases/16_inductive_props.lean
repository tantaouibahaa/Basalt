inductive Le : Nat → Nat → Prop where
  | refl (n : Nat) : Le n n
  | step {n m : Nat} : Le n m → Le n (m + 1)

theorem le_zero (n : Nat) : Le 0 n := by
  induction n with
  | zero => exact Le.refl 0
  | succ n ih => exact Le.step ih

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} (head : α) (tail : Vec α n) : Vec α (n + 1)

namespace Vec

def head {α : Type u} {n : Nat} : Vec α (n + 1) → α
  | cons h _ => h

def toList {α : Type u} {n : Nat} : Vec α n → List α
  | nil => []
  | cons h t => h :: toList t

theorem toList_length {α : Type u} {n : Nat} (v : Vec α n) : v.toList.length = n := by
  induction v with
  | nil => rfl
  | cons h t ih => simp [toList, ih]

end Vec

inductive Color where
  | red | green | blue
  deriving Repr, DecidableEq

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red
