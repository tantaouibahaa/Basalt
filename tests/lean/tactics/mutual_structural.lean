-- Structural recursion over mutual and nested inductive types.

-- Mutual `Even`/`Odd` on a `Nat`-like mutual pair.
mutual
inductive ENat where
  | zero : ENat
  | succ : ONat → ENat
inductive ONat where
  | succ : ENat → ONat
end

mutual
def ENat.toNat : ENat → Nat
  | .zero => 0
  | .succ o => o.toNat + 1
def ONat.toNat : ONat → Nat
  | .succ e => e.toNat + 1
end

example : (ENat.succ (.succ .zero)).toNat = 2 := rfl

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

example : isEven 10 = true := rfl
example : isOdd 7 = true := by decide

-- An expression/statement syntax tree with an evaluator.
mutual
inductive Expr where
  | num : Nat → Expr
  | add : Expr → Expr → Expr
  | block : Stmt → Expr → Expr
inductive Stmt where
  | skip : Stmt
  | seq : Stmt → Stmt → Stmt
  | assert : Expr → Stmt
end

mutual
def Expr.eval : Expr → Nat
  | .num n => n
  | .add a b => a.eval + b.eval
  | .block s e => s.cost + e.eval
def Stmt.cost : Stmt → Nat
  | .skip => 0
  | .seq a b => a.cost + b.cost
  | .assert e => e.eval
end

example : (Expr.block (.seq (.assert (.num 3)) .skip) (.add (.num 1) (.num 2))).eval = 6 := rfl

-- Course-of-values: a call on a grandchild.
mutual
def Expr.depth2 : Expr → Nat
  | .block (.assert e) _ => e.depth2 + 1
  | _ => 0
def Stmt.depth2 : Stmt → Nat
  | _ => 0
end

-- A rose tree: nested recursion through `List`.
inductive Tree where
  | node : Nat → List Tree → Tree

mutual
def Tree.size : Tree → Nat
  | .node _ ts => 1 + Tree.sizeList ts
def Tree.sizeList : List Tree → Nat
  | [] => 0
  | t :: ts => t.size + Tree.sizeList ts
end

mutual
def Tree.map (f : Nat → Nat) : Tree → Tree
  | .node n ts => .node (f n) (Tree.mapList f ts)
def Tree.mapList (f : Nat → Nat) : List Tree → List Tree
  | [] => []
  | t :: ts => t.map f :: Tree.mapList f ts
end

example : (Tree.node 1 [.node 2 [], .node 3 [.node 4 []]]).size = 4 := rfl
example : (Tree.map (· + 1) (.node 1 [.node 2 []])).size = 2 := rfl

-- Mutual theorems by structural recursion.
mutual
theorem Tree.size_pos : (t : Tree) → 0 < t.size
  | .node _ ts => by simp [Tree.size]; omega
theorem Tree.sizeList_map (f : Nat → Nat) : (ts : List Tree) → Tree.sizeList (Tree.mapList f ts) = Tree.sizeList ts
  | [] => rfl
  | t :: ts => by
    simp [Tree.mapList, Tree.sizeList, Tree.size_map f t, Tree.sizeList_map f ts]
theorem Tree.size_map (f : Nat → Nat) : (t : Tree) → (t.map f).size = t.size
  | .node n ts => by simp [Tree.map, Tree.size, Tree.sizeList_map f ts]
end

mutual
theorem ENat.toNat_even : (e : ENat) → e.toNat % 2 = 0
  | .zero => rfl
  | .succ o => by have := ONat.toNat_odd o; simp [ENat.toNat]; omega
theorem ONat.toNat_odd : (o : ONat) → o.toNat % 2 = 1
  | .succ e => by have := ENat.toNat_even e; simp [ONat.toNat]; omega
end

-- The generated `below`/`brecOn` (Lean's names).
#check @Tree.below_1
#check @Tree.brecOn_1
#check @Expr.brecOn
#check @Stmt.below

-- A single function over a nested type, with a call on a grandchild
-- (course-of-values through `Tree.brecOn`; the `List Tree` motive is
-- constant).
def Tree.first : Tree → Nat
  | .node n [] => n
  | .node _ (t :: _) => t.first

example : (Tree.node 1 [.node 2 [], .node 3 []]).first = 2 := rfl
theorem Tree.first_cons (n : Nat) (t : Tree) (ts : List Tree) :
    (Tree.node n (t :: ts)).first = t.first := by
  simp [Tree.first]

-- Course-of-values over a mutual block, single function.
def Expr.blockDepth : Expr → Nat
  | .block (.assert e) _ => e.blockDepth + 1
  | .block (.seq _ _) e => e.blockDepth
  | _ => 0

example : (Expr.block (.assert (.block (.assert (.num 0)) (.num 1))) (.num 2)).blockDepth = 2 := rfl

-- Several functions on one type of the block (their results are tupled).
mutual
def Expr.size : Expr → Nat
  | .num _ => 1
  | .add a b => a.size + b.size + 1
  | .block s e => s.size + e.size + 1
def Expr.nums : Expr → Nat
  | .num _ => 1
  | .add a b => a.nums + b.nums
  | .block s e => s.nums + e.nums
def Stmt.size : Stmt → Nat
  | .skip => 1
  | .seq a b => a.size + b.size + 1
  | .assert e => e.size + 1
def Stmt.nums : Stmt → Nat
  | .skip => 0
  | .seq a b => a.nums + b.nums
  | .assert e => e.nums
end

example : (Expr.add (.num 1) (.block (.assert (.num 2)) (.num 3))).size = 6 := rfl
example : (Expr.add (.num 1) (.block (.assert (.num 2)) (.num 3))).nums = 3 := by decide

mutual
theorem Expr.nums_le : (e : Expr) → e.nums ≤ e.size
  | .num _ => by simp [Expr.nums, Expr.size]
  | .add a b => by have := a.nums_le; have := b.nums_le; simp [Expr.nums, Expr.size]; omega
  | .block s e => by have := s.nums_le; have := e.nums_le; simp [Expr.nums, Expr.size]; omega
theorem Stmt.nums_le : (s : Stmt) → s.nums ≤ s.size
  | .skip => by simp [Stmt.nums, Stmt.size]
  | .seq a b => by have := a.nums_le; have := b.nums_le; simp [Stmt.nums, Stmt.size]; omega
  | .assert e => by have := e.nums_le; simp [Stmt.nums, Stmt.size]; omega
end

-- Parameters, and two nested occurrences (`List` and `Option`).
inductive Rose (α : Type u) where
  | node : α → List (Rose α) → Option (Rose α) → Rose α

mutual
def Rose.count {α : Type u} : Rose α → Nat
  | .node _ ts o => 1 + Rose.countList ts + Rose.countOpt o
def Rose.countList {α : Type u} : List (Rose α) → Nat
  | [] => 0
  | t :: ts => t.count + Rose.countList ts
def Rose.countOpt {α : Type u} : Option (Rose α) → Nat
  | .none => 0
  | .some t => t.count
end

example : (Rose.node 1 [.node 2 [] .none] (.some (.node 3 [] .none))).count = 3 := rfl

-- Mutual theorems by structural recursion on mutual inductive predicates
-- (they eliminate only into `Prop`: through the recursors directly).
mutual
inductive MEv : Nat → Prop where
  | zero : MEv 0
  | succ {n : Nat} : MOd n → MEv (n + 1)
inductive MOd : Nat → Prop where
  | osucc {n : Nat} : MEv n → MOd (n + 1)
end

mutual
theorem mev_even : ∀ {n : Nat}, MEv n → n % 2 = 0
  | _, .zero => rfl
  | _, .succ h => by have := mod_odd h; omega
theorem mod_odd : ∀ {n : Nat}, MOd n → n % 2 = 1
  | _, .osucc h => by have := mev_even h; omega
end

mutual
theorem mev_add_two : ∀ {n : Nat}, MEv n → MEv (n + 2)
  | _, .zero => .succ (.osucc .zero)
  | _, .succ h => .succ (.osucc (.succ h))
theorem mod_add_two : ∀ {n : Nat}, MOd n → MOd (n + 2)
  | _, .osucc h => .osucc (mev_add_two h)
end

-- A block whose call graph has several components (as in Lean, each is
-- compiled on its own, callees first): `A.lvl` recurses over the mutual
-- block, `B.ty` (in another universe) and `A.dbl` only call it, `twice`
-- recurses on `Nat`.
inductive Fin2 : Nat → Type where
  | z {n : Nat} : Fin2 (n + 1)
  | s {n : Nat} : Fin2 n → Fin2 (n + 1)

mutual
inductive A where
  | a0 : A
  | a1 : B → A
inductive B where
  | b1 : A → B
end

mutual
def A.lvl : A → Nat
  | .a0 => 0
  | .a1 (.b1 a) => a.lvl + 1
def B.ty : B → Type
  | .b1 a => Nat × List (Fin2 a.lvl)
def twice : Nat → Nat
  | 0 => 0
  | n + 1 => twice n + 2
def A.dbl (a : A) : Nat := twice a.lvl
end

example : (A.a1 (.b1 (.a1 (.b1 .a0)))).dbl = 4 := rfl
theorem A.lvl_a1 (a : A) : (A.a1 (.b1 a)).lvl = a.lvl + 1 := by simp [A.lvl]

-- Mutual theorems over a non-mutual type (one auxiliary function on `Nat`).
mutual
theorem isEven_or : ∀ n, isEven n = true ∨ isOdd n = true
  | 0 => Or.inl rfl
  | n + 1 => by
    have := isOdd_or n
    cases this with
    | inl h => exact Or.inl (by simp [isEven, h])
    | inr h => exact Or.inr (by simp [isOdd, h])
theorem isOdd_or : ∀ n, isOdd n = true ∨ isEven n = true
  | 0 => Or.inr rfl
  | n + 1 => by
    have := isEven_or n
    cases this with
    | inl h => exact Or.inl (by simp [isOdd, h])
    | inr h => exact Or.inr (by simp [isEven, h])
end
