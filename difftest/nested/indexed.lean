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

/-! Nested through an indexed family (`Vec VT n`, the index a field), and
an indexed family nested in `L (F N.zero)`. -/

inductive VT where
  | mk : (n : N) → Vec VT n → VT

def VT.size (t : VT) : N :=
  @VT.rec (fun _ => N) (fun _ _ => N) (fun _ _ ih => N.succ ih) N.zero (fun _ _ i j => add i j) t

def VT.sizeV (n : N) (v : Vec VT n) : N :=
  @VT.rec_1 (fun _ => N) (fun _ _ => N) (fun _ _ ih => N.succ ih) N.zero (fun _ _ i j => add i j) n v

def v0 : VT := VT.mk N.zero Vec.nil

theorem size_vt : Eq' (VT.size (VT.mk n1 (Vec.cons v0 Vec.nil))) n2 := Eq'.refl
theorem sizeV_cons (n : N) (x : VT) (v : Vec VT n) :
    Eq' (VT.sizeV (N.succ n) (Vec.cons x v)) (add (VT.size x) (VT.sizeV n v)) := Eq'.refl

inductive F : N → Type where
  | leaf : F N.zero
  | node : (n : N) → L (F N.zero) → F (N.succ n)

def F.leaves (k : N) (x : F k) : N :=
  @F.rec (fun _ _ => N) (fun _ => N) n1 (fun _ _ ih => ih) N.zero (fun _ _ i j => add i j) k x

theorem leaves_f : Eq' (F.leaves n3 (F.node n2 (L.cons F.leaf (L.cons F.leaf L.nil)))) n2 := Eq'.refl
