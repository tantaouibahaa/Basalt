/-! A port of the kernel prelude to surface syntax. -/

inductive Eq' {α : Sort u} (a : α) : α → Prop where
  | refl : Eq' a a

inductive Nat' where
  | zero : Nat'
  | succ : Nat' → Nat'

namespace Nat'

def add : Nat' → Nat' → Nat'
  | n, .zero => n
  | n, .succ m => .succ (add n m)

theorem add_zero (n : Nat') : add n .zero = n := rfl

end Nat'

inductive List' (α : Type u) where
  | nil : List' α
  | cons (head : α) (tail : List' α) : List' α

namespace List'

def length {α : Type u} : List' α → Nat
  | nil => 0
  | cons _ t => t.length + 1

def append {α : Type u} : List' α → List' α → List' α
  | nil, ys => ys
  | cons x xs, ys => cons x (append xs ys)

theorem length_append {α : Type u} (xs ys : List' α) :
    (append xs ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp [append, length]
  | cons x xs ih =>
    simp only [append, length, ih]
    omega

end List'
