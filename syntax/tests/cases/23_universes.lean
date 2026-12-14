universe u v

def idPoly {α : Sort u} (a : α) : α := a

def constFn.{w} {α : Sort w} {β : Sort v} (b : β) : α → β := fun _ => b

structure Wrapper (α : Type u) : Type u where
  val : α

def liftUp (x : Nat) : ULift.{1} Nat := ULift.up x

def maxSort (α : Sort u) (β : Sort v) : Sort (max u v) := PSum α β

def imaxSort (α : Sort u) (β : Sort v) : Sort (imax u v) := α → β

def typeSucc : Type (u + 1) := Type u

def explicitUniv := @idPoly.{1} Nat 3

def hole : Sort _ := Nat

example : Type 2 := Type 1
