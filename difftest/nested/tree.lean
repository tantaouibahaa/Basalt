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
def n4 : N := N.succ n3

inductive L (α : Type u) where
  | nil : L α
  | cons : α → L α → L α

inductive Opt (α : Type u) where
  | none : Opt α
  | some : α → Opt α

structure Pair (α : Type u) (β : Type v) where
  fst : α
  snd : β

inductive Vec (α : Type u) : N → Type u where
  | nil : Vec α N.zero
  | cons : {n : N} → α → Vec α n → Vec α (N.succ n)

/-! A rose tree with a parameter: `Rose.rec_1` is for `L (Rose α)`. -/

inductive Rose (α : Type) where
  | node : α → L (Rose α) → Rose α

def Rose.sum (t : Rose N) : N :=
  @Rose.rec N (fun _ => N) (fun _ => N) (fun a _ ih => add a ih) N.zero (fun _ _ i j => add i j) t

def Rose.sumL (l : L (Rose N)) : N :=
  @Rose.rec_1 N (fun _ => N) (fun _ => N) (fun a _ ih => add a ih) N.zero (fun _ _ i j => add i j) l

def Rose.leaf (a : N) : Rose N := Rose.node a L.nil

theorem sum_t : Eq' (Rose.sum (Rose.node n1 (L.cons (Rose.leaf n2) (L.cons (Rose.leaf n1) L.nil)))) n4 := Eq'.refl
theorem sum_node (a : N) (l : L (Rose N)) : Eq' (Rose.sum (Rose.node a l)) (add a (Rose.sumL l)) := Eq'.refl
theorem sumL_cons (t : Rose N) (l : L (Rose N)) :
    Eq' (Rose.sumL (L.cons t l)) (add (Rose.sum t) (Rose.sumL l)) := Eq'.refl

/-! Two levels: `L (L T2)` (`T2.rec_1`), then `L T2` (`T2.rec_2`). -/

inductive T2 where
  | mk : L (L T2) → T2

def T2.size (t : T2) : N :=
  @T2.rec (fun _ => N) (fun _ => N) (fun _ => N) (fun _ ih => N.succ ih)
    N.zero (fun _ _ i j => add i j) N.zero (fun _ _ i j => add i j) t

def T2.leaf : T2 := T2.mk L.nil

theorem size_t2 : Eq' (T2.size (T2.mk (L.cons (L.cons T2.leaf (L.cons T2.leaf L.nil)) L.nil))) n3 := Eq'.refl
