theorem trans_example (a b c d : Nat) (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) : a = d :=
  calc a = b := h₁
    _ = c := h₂
    _ = d := h₃

theorem le_example (a b c : Nat) (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  calc
    a ≤ b := h₁
    _ < c := h₂

theorem mul_example (x y : Nat) (h : x = 2 * y) : x + x = 4 * y := by
  calc x + x = 2 * y + 2 * y := by rw [h]
    _ = 4 * y := by omega

example (a b : Nat) (h : a = b) : b = a :=
  calc b = a := h.symm
