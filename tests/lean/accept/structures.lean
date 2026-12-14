-- Structures, projections, anonymous constructors, field notation, extends.

structure Point where
  x : Nat
  y : Nat

namespace Point

def add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

def swap (p : Point) : Point := { x := p.y, y := p.x }

theorem swap_swap (p : Point) : p.swap.swap = p :=
  match p with
  | ⟨_, _⟩ => rfl

theorem add_x (p q : Point) : (p.add q).x = p.x + q.x := rfl

end Point

example : (Point.mk 1 2).add ⟨3, 4⟩ = ⟨4, 6⟩ := rfl
example : (Point.mk 1 2).1 = 1 := rfl
example : ({ x := 5, y := 7 } : Point).y = 7 := rfl

structure Point3 extends Point where
  z : Nat

def Point3.sum (p : Point3) : Nat := p.x + p.y + p.z

example : (Point3.mk ⟨1, 2⟩ 3).sum = 6 := rfl
example : ({ x := 1, y := 2, z := 3 } : Point3).sum = 6 := rfl

structure Pair (α : Type u) (β : Type v) where
  first : α
  second : β

def Pair.swap {α : Type u} {β : Type v} (p : Pair α β) : Pair β α := ⟨p.second, p.first⟩

example : (Pair.mk 1 true).swap.first = true := rfl

def p0 : Nat × Bool := (3, false)
example : p0.1 = 3 := rfl
example : p0.snd = false := rfl
example : Prod.fst (1, 2) = 1 := rfl

structure Wrapper where
  val : Nat
  pos : 0 < val + 1

def w1 : Wrapper := ⟨0, Nat.le.refl⟩

#check Point.x
#check @Point3.toPoint
