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

/-! A structure nested in itself through `L`: projections work, structure
eta does not (a nested type is recursive). -/

structure S where
  val : N
  children : L S

def S.sum (s : S) : N :=
  @S.rec (fun _ => N) (fun _ => N) (fun v _ ih => add v ih) N.zero (fun _ _ i j => add i j) s

def S.sumL (l : L S) : N :=
  @S.rec_1 (fun _ => N) (fun _ => N) (fun v _ ih => add v ih) N.zero (fun _ _ i j => add i j) l

def s3 : S := S.mk n1 (L.cons (S.mk n2 L.nil) (L.cons (S.mk N.zero L.nil) L.nil))

theorem sum_s3 : Eq' (S.sum s3) n3 := Eq'.refl
theorem val_s3 : Eq' s3.val n1 := Eq'.refl
theorem children_mk (v : N) (c : L S) : Eq' (S.mk v c).children c := Eq'.refl
theorem sum_mk (v : N) (c : L S) : Eq' (S.sum (S.mk v c)) (add v (S.sumL c)) := Eq'.refl
