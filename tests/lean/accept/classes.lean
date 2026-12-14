-- Type classes and instance resolution.

class Inhabited' (α : Type u) where
  default : α

instance : Inhabited' Nat := ⟨0⟩
instance instInhabitedBool' : Inhabited' Bool where
  default := true

instance {α : Type u} : Inhabited' (List α) := ⟨[]⟩

instance {α : Type u} {β : Type v} [Inhabited' α] [Inhabited' β] : Inhabited' (α × β) :=
  ⟨(Inhabited'.default, Inhabited'.default)⟩

def dflt (α : Type u) [Inhabited' α] : α := Inhabited'.default

example : dflt Nat = 0 := rfl
example : dflt Bool = true := rfl
example : dflt (Nat × Bool) = (0, true) := rfl
example : dflt (List Nat × Nat) = ([], 0) := rfl

class Add' (α : Type u) where
  add : α → α → α

instance : Add' Nat := ⟨Nat.add⟩

infixl:65 " +' " => Add'.add

example : (2 : Nat) +' 3 = 5 := rfl

class Monoid' (α : Type u) extends Add' α where
  zero : α

instance : Monoid' Nat := { add := Nat.add, zero := 0 }

def msum {α : Type u} [Monoid' α] : List α → α
  | [] => Monoid'.zero
  | x :: xs => Add'.add x (msum xs)

example : msum [1, 2, 3] = 6 := rfl

class Size (α : Type u) where
  size : α → Nat

instance : Size Nat := ⟨fun n => n⟩
instance {α : Type u} [Size α] : Size (List α) := ⟨fun xs => List.length xs⟩

def totalSize {α : Type u} [Size α] (x : α) : Nat := Size.size x

example : totalSize [1, 2, 3] = 3 := rfl
example : totalSize (7 : Nat) = 7 := rfl

-- Local instances from binders.
def useLocal {α : Type u} [inst : Inhabited' α] : α := inst.default
