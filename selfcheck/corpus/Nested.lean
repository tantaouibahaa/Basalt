/-!
Corpus for the reference checker: nested inductive types (DESIGN.md §10
"Nested inductives"), the accepted shapes of `kernel/tests/nested.rs`, with
computations through the auxiliary recursors `T.rec_k`. Checked with
`--no-stdlib`; the export starts with `FEAT nested-inductive`.
-/

universe u v

inductive Eq' {α : Sort u} (a : α) : α → Prop where
  | refl : Eq' a a

inductive N where
  | zero : N
  | succ : N → N

def add (m n : N) : N := @N.rec (fun _ => N) n (fun _ ih => N.succ ih) m

def n1 : N := N.succ N.zero
def n2 : N := N.succ n1
def n3 : N := N.succ n2

inductive L (α : Type u) where
  | nil : L α
  | cons : α → L α → L α

inductive Opt (α : Type u) where
  | none : Opt α
  | some : α → Opt α

structure Pair (α : Type u) (β : Type v) where
  fst : α
  snd : β

/-! A tree with a list of children: one auxiliary type (`L Tree`), whose
recursor is `Tree.rec_1`, keyed on `L.cons` (with `L`'s one parameter). -/

inductive Tree where
  | node : L Tree → Tree

def Tree.leaf : Tree := Tree.node L.nil

def Tree.size (t : Tree) : N :=
  @Tree.rec (fun _ => N) (fun _ => N) (fun _ ih => N.succ ih) N.zero (fun _ _ i j => add i j) t

def Tree.sizeL (l : L Tree) : N :=
  @Tree.rec_1 (fun _ => N) (fun _ => N) (fun _ ih => N.succ ih) N.zero (fun _ _ i j => add i j) l

def t3 : Tree := Tree.node (L.cons Tree.leaf (L.cons Tree.leaf L.nil))

theorem size_t3 : Eq' (Tree.size t3) n3 := Eq'.refl
theorem sizeL_t3 : Eq' (Tree.sizeL (L.cons t3 (L.cons Tree.leaf L.nil))) (add n3 n1) := Eq'.refl
theorem size_node (l : L Tree) : Eq' (Tree.size (Tree.node l)) (N.succ (Tree.sizeL l)) := Eq'.refl

/-! Two nestings (`Opt` and `Pair`): `R.rec_1` (for `Opt (Pair R R)`) and
`R.rec_2` (for `Pair R R`). `R.rec_2` on a variable reduces by structure
eta, keyed on `Pair`. -/

inductive R where
  | leaf : N → R
  | node : Opt (Pair R R) → R

def R.leaves (t : R) : N :=
  @R.rec (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => n1) (fun _ ih => ih) N.zero (fun _ ih => ih)
    (fun _ _ i j => add i j) t

def R.leaves2 (p : Pair R R) : N :=
  @R.rec_2 (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => n1) (fun _ ih => ih) N.zero (fun _ ih => ih)
    (fun _ _ i j => add i j) p

def r1 : R := R.node (Opt.some (Pair.mk (R.leaf N.zero) (R.leaf N.zero)))

theorem leaves_r1 : Eq' (R.leaves r1) n2 := Eq'.refl
theorem leaves_eta (p : Pair R R) : Eq' (R.leaves2 p) (add (R.leaves p.1) (R.leaves p.2)) := Eq'.refl

/-! Two levels: `L (L T2)`, then `L T2` inside the first copy. -/

inductive T2 where
  | mk : L (L T2) → T2

def T2.count (t : T2) : N :=
  @T2.rec (fun _ => N) (fun _ => N) (fun _ => N) (fun _ ih => N.succ ih) N.zero (fun _ _ i j => add i j)
    N.zero (fun _ _ i j => add i j) t

def T2.leaf : T2 := T2.mk L.nil

theorem count_t2 :
    Eq' (T2.count (T2.mk (L.cons (L.cons T2.leaf (L.cons T2.leaf L.nil)) (L.cons L.nil L.nil)))) n3 :=
  Eq'.refl

/-! A nested mutual block: the auxiliary recursor is named after the
first type (`A.rec_1`). -/

mutual
  inductive A where
    | a0 : A
    | a1 : L B → A
  inductive B where
    | b : A → B
end

def B.count (x : B) : N :=
  @B.rec (fun _ => N) (fun _ => N) (fun _ => N) n1 (fun _ ih => N.succ ih) (fun _ ih => N.succ ih) N.zero
    (fun _ _ i j => add i j) x

theorem count_b : Eq' (B.count (B.b (A.a1 (L.cons (B.b A.a0) L.nil)))) (N.succ n3) := Eq'.refl

/-! Nesting through a mutual `J`: both types of `J`'s block are copied. -/

mutual
  inductive EvenL (α : Type) where
    | nil : EvenL α
    | cons : α → OddL α → EvenL α
  inductive OddL (α : Type) where
    | cons : α → EvenL α → OddL α
end

inductive T3 where
  | mk : EvenL T3 → T3

def T3.count (t : T3) : N :=
  @T3.rec (fun _ => N) (fun _ => N) (fun _ => N) (fun _ ih => N.succ ih) N.zero (fun _ _ i j => add i j)
    (fun _ _ i j => add i j) t

def T3.leaf : T3 := T3.mk EvenL.nil

theorem count_t3 : Eq' (T3.count (T3.mk (EvenL.cons T3.leaf (OddL.cons T3.leaf EvenL.nil)))) n3 := Eq'.refl

/-! Universe-polymorphic and parametric. -/

inductive PTree (α : Type u) where
  | node : α → L (PTree α) → PTree α

def PTree.sum (t : PTree N) : N :=
  @PTree.rec N (fun _ => N) (fun _ => N) (fun x _ ih => add x ih) N.zero (fun _ _ i j => add i j) t

theorem sum_ptree :
    Eq' (PTree.sum (PTree.node n1 (L.cons (PTree.node n1 L.nil) (L.cons (PTree.node n1 L.nil) L.nil)))) n3 :=
  Eq'.refl

/-! Reflexive: the nested occurrence is in the codomain of a function
field. -/

inductive F where
  | leaf : F
  | mk : (N → L F) → F

def F.count (t : F) : N :=
  @F.rec (fun _ => N) (fun _ => N) n1 (fun _ ih => N.succ (ih N.zero)) N.zero (fun _ _ i j => add i j) t

theorem count_f : Eq' (F.count (F.mk (fun _ => L.cons F.leaf (L.cons F.leaf L.nil)))) n3 := Eq'.refl

/-! `T : Type 1` nested in `L.{1}`. -/

inductive T1 : Type 1 where
  | mk : L.{1} T1 → T1
  | ty : Type → T1
