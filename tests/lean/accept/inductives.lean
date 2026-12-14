-- Inductive types: parameters, indices, mutual blocks, universe inference.

inductive Tree (α : Type u) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

namespace Tree

def size {α : Type u} : Tree α → Nat
  | leaf => 0
  | node l _ r => size l + 1 + size r

def mirror {α : Type u} : Tree α → Tree α
  | leaf => leaf
  | node l x r => node (mirror r) x (mirror l)

theorem mirror_mirror {α : Type u} : (t : Tree α) → mirror (mirror t) = t
  | leaf => rfl
  | node l x r =>
    Eq.trans (congrArg (fun l' => node l' x (mirror (mirror r))) (mirror_mirror l))
      (congrArg (fun r' => node l x r') (mirror_mirror r))

end Tree

example : (Tree.node .leaf 1 (.node .leaf 2 .leaf)).size = 2 := rfl

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} (head : α) (tail : Vec α n) : Vec α (n + 1)

def Vec.toList {α : Type u} {n : Nat} : Vec α n → List α
  | .nil => []
  | .cons a v => a :: v.toList

def Vec.map {α β : Type u} (f : α → β) {n : Nat} : Vec α n → Vec β n
  | .nil => .nil
  | .cons a v => .cons (f a) (v.map f)

example : (Vec.cons 1 (Vec.cons 2 Vec.nil)).toList = [1, 2] := rfl

mutual
  inductive Even : Nat → Prop where
    | zero : Even 0
    | succ {n : Nat} : Odd n → Even (n + 1)
  inductive Odd : Nat → Prop where
    | succ {n : Nat} : Even n → Odd (n + 1)
end

theorem even_two : Even 2 := .succ (.succ .zero)

-- Universe inference: `Box` lands in `Type u`.
inductive Box (α : Type u) where
  | mk : α → Box α

def Box.get {α : Type u} : Box α → α
  | .mk a => a

inductive Sigma' {α : Type u} (β : α → Type v) where
  | mk (a : α) (b : β a) : Sigma' β

inductive Color where
  | red | green | blue

def Color.next : Color → Color
  | red => green
  | green => blue
  | blue => red

example : Color.red.next.next.next = Color.red := rfl

inductive Expr where
  | num : Nat → Expr
  | plus : Expr → Expr → Expr
  | times : Expr → Expr → Expr

def Expr.eval : Expr → Nat
  | num n => n
  | plus a b => a.eval + b.eval
  | times a b => a.eval * b.eval

example : (Expr.plus (.num 2) (.times (.num 3) (.num 4))).eval = 14 := rfl
