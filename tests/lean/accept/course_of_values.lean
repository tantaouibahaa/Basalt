-- Course-of-values structural recursion through `brecOn`: recursive calls
-- on strict subterms of the matched argument, not only immediate fields.
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

example : fib 10 = 55 := rfl
theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

def everyOther {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: everyOther rest

example : everyOther [1, 2, 3, 4, 5] = [1, 3, 5] := rfl

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

-- Recursion on grandchildren.
def Tree.grand : Tree → Nat
  | .leaf => 0
  | .node .leaf r => 1 + Tree.grand r
  | .node (.node a b) r => Tree.grand a + Tree.grand b + Tree.grand r

example : Tree.grand (.node (.node .leaf .leaf) (.node .leaf .leaf)) = 1 := rfl

-- Indexed families.
inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

def Vec.alt : Vec Nat n → Nat
  | .nil => 0
  | .cons a .nil => a
  | .cons a (.cons _ v) => a + Vec.alt v

example : Vec.alt (.cons 1 (.cons 2 (.cons 3 .nil))) = 4 := rfl

-- A function-typed result: recursion at arity 1.
def iter : Nat → Nat → Nat
  | 0 => fun m => m
  | 1 => fun m => m + 1
  | n + 2 => fun m => iter n (m + 2)

example : iter 7 3 = 10 := rfl
