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

/-! Nested through `Opt` and `Pair`: `R.rec_1` for `Opt (Pair R R)` and
`R.rec_2` for `Pair R R`, which reduces on a variable by structure eta. -/

inductive R where
  | leaf : N → R
  | node : Opt (Pair R R) → R

def R.leaves (t : R) : N :=
  @R.rec (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => n1) (fun _ ih => ih) N.zero (fun _ ih => ih)
    (fun _ _ i j => add i j) t

def R.leavesP (p : Pair R R) : N :=
  @R.rec_2 (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => n1) (fun _ ih => ih) N.zero (fun _ ih => ih)
    (fun _ _ i j => add i j) p

def R.leavesO (o : Opt (Pair R R)) : N :=
  @R.rec_1 (fun _ => N) (fun _ => N) (fun _ => N) (fun _ => n1) (fun _ ih => ih) N.zero (fun _ ih => ih)
    (fun _ _ i j => add i j) o

def r2 : R := R.node (Opt.some (Pair.mk (R.leaf N.zero) (R.node (Opt.some (Pair.mk (R.leaf n1) (R.leaf n2))))))

theorem leaves_r2 : Eq' (R.leaves r2) n3 := Eq'.refl
theorem leaves_eta (p : Pair R R) : Eq' (R.leavesP p) (add (R.leaves p.1) (R.leaves p.2)) := Eq'.refl
theorem leavesO_none : Eq' (R.leavesO Opt.none) N.zero := Eq'.refl
