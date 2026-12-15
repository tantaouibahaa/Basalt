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

/-! A mutual block, each type nested in the other's container: `A.rec_1`
for `L B`, `A.rec_2` for `Opt A`. -/

mutual
inductive A where
  | a : L B → A
inductive B where
  | b : Opt A → B
  | b0 : B
end

def A.size (x : A) : N :=
  @A.rec (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => N)
    (fun _ ih => N.succ ih) (fun _ ih => N.succ ih) n1 N.zero (fun _ _ i j => add i j) N.zero (fun _ ih => ih) x

def B.size (x : B) : N :=
  @B.rec (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => N)
    (fun _ ih => N.succ ih) (fun _ ih => N.succ ih) n1 N.zero (fun _ _ i j => add i j) N.zero (fun _ ih => ih) x

def A.sizeL (x : L B) : N :=
  @A.rec_1 (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => N)
    (fun _ ih => N.succ ih) (fun _ ih => N.succ ih) n1 N.zero (fun _ _ i j => add i j) N.zero (fun _ ih => ih) x

def a0 : A := A.a L.nil

theorem size_t : Eq' (A.size (A.a (L.cons (B.b (Opt.some a0)) (L.cons B.b0 L.nil)))) n4 := Eq'.refl
theorem sizeB_b (o : Opt A) : Eq' (B.size (B.b o)) (N.succ (@A.rec_2 (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => N)
    (fun _ ih => N.succ ih) (fun _ ih => N.succ ih) n1 N.zero (fun _ _ i j => add i j) N.zero (fun _ ih => ih) o)) := Eq'.refl
theorem sizeL_cons (h : B) (t : L B) : Eq' (A.sizeL (L.cons h t)) (add (B.size h) (A.sizeL t)) := Eq'.refl
