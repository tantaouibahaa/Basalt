class Semigroup' (α : Type u) where
  mul : α → α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)

class Monoid' (α : Type u) extends Semigroup' α where
  one : α
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a

instance : Monoid' Nat where
  mul := Nat.mul
  mul_assoc := Nat.mul_assoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one

def npow {α : Type u} [Monoid' α] : Nat → α → α
  | 0, _ => Monoid'.one
  | n + 1, a => Semigroup'.mul a (npow n a)

theorem npow_zero {α : Type u} [inst : Monoid' α] (a : α) : npow 0 a = Monoid'.one := rfl

class inductive Decision (p : Prop) where
  | yes (h : p) : Decision p
  | no (h : ¬p) : Decision p
