class Group (G : Type u) extends Mul G, One G, Inv G where
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul : ∀ a : G, 1 * a = a
  inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1

namespace Group

variable {G : Type u} [Group G]

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  calc b = 1 * b := (one_mul b).symm
    _ = a⁻¹ * a * b := by rw [inv_mul_cancel]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = a⁻¹ * a * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [inv_mul_cancel]
    _ = c := one_mul c

theorem mul_one' (a : G) : a * 1 = a := by
  have h : a⁻¹ * (a * 1) = a⁻¹ * a := by
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  exact mul_left_cancel h

end Group
