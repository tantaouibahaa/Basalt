inductive Tree (α : Type) where
  | leaf : Tree α
  | node (left : Tree α) (val : α) (right : Tree α) : Tree α
  deriving Repr

namespace Tree

def size : Tree α → Nat
  | leaf => 0
  | node l _ r => l.size + 1 + r.size

def mirror : Tree α → Tree α
  | leaf => leaf
  | node l v r => node (mirror r) v (mirror l)

def insert (t : Tree Nat) (x : Nat) : Tree Nat :=
  match t with
  | leaf => node leaf x leaf
  | node l v r =>
    if x < v then node (insert l x) v r
    else if v < x then node l v (insert r x)
    else t

def toList : Tree α → List α
  | .leaf => []
  | .node l v r => toList l ++ [v] ++ toList r

theorem size_mirror (t : Tree α) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr =>
    simp only [mirror, size, ihl, ihr]
    omega

end Tree
