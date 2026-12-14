structure Point (α : Type) where
  x : α
  y : α
  deriving Repr, BEq

namespace Point

def add [Add α] (p q : Point α) : Point α :=
  { x := p.x + q.x, y := p.y + q.y }

instance [Add α] : Add (Point α) where
  add := Point.add

def origin : Point Nat := ⟨0, 0⟩

def scale (k : Nat) (p : Point Nat) : Point Nat :=
  { p with x := k * p.x, y := k * p.y }

theorem add_x [Add α] (p q : Point α) : (p + q).x = p.x + q.x := rfl

end Point

structure Point3 extends Point Nat where
  z : Nat := 0

def p3 : Point3 := { x := 1, y := 2, z := 3 }

#eval p3.z
#check (Point.origin : Point Nat)
