-- A binder with the name of the declaration being elaborated shadows the
-- declaration (the auxiliary local for recursive calls), in the signature
-- and inside tactic blocks, as in Lean 4.

theorem a (a b : Nat) (h : a = b) : a = b := by exact (h : a = b)

theorem a' (a' : Nat) : a' = a' := by
  calc a' = a' := rfl

theorem shadow_have (shadow_have : Nat) (h : shadow_have = 0) : shadow_have + 0 = 0 := by
  have h2 : shadow_have = 0 := h
  show shadow_have + 0 = 0
  rw [h2]

theorem shadow_simp (shadow_simp : Nat) (h : shadow_simp = 0) : shadow_simp + 0 = 0 := by
  simp [h]

-- A hypothesis named like the theorem, used as a rewrite / simp lemma.
theorem shadow_rw (n : Nat) (shadow_rw : n = 0) : n + 0 = 0 := by
  rw [shadow_rw]

theorem shadow_simp_hyp (n : Nat) (shadow_simp_hyp : n = 0) : n + 0 = 0 := by
  simp [shadow_simp_hyp]

theorem shadow_induction (shadow_induction : Nat) : shadow_induction + 0 = shadow_induction := by
  induction shadow_induction with
  | zero => rfl
  | succ k ih => rfl

theorem shadow_cases (shadow_cases : Nat) : shadow_cases = shadow_cases := by
  cases shadow_cases <;> rfl

-- Binders introduced by tactics shadow it too.
theorem shadow_intro : ∀ (shadow_intro : Nat), shadow_intro = shadow_intro := by
  intro shadow_intro
  exact Eq.refl shadow_intro

-- The binder is a `Nat`, not the definition: no recursion.
def dbl (dbl : Nat) : Nat := dbl + dbl
example : dbl 3 = 6 := by decide

-- Unshadowed, the name is still the recursive call: structural…
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n
example : sumTo 3 = 6 := by decide

def sumTo' (n : Nat) : Nat := match n with
  | 0 => 0
  | k + 1 => (k + 1) + sumTo' k
theorem sumTo'_succ (k : Nat) : sumTo' (k + 1) = (k + 1) + sumTo' k := by rfl

namespace Shadow
def len : List Nat → Nat
  | [] => 0
  | _ :: xs => len xs + 1
theorem len_nil : len [] = 0 := rfl
end Shadow

-- …and well-founded, with tactic blocks in `decreasing_by`.
def gcdS (a b : Nat) : Nat := if h : b = 0 then a else gcdS b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (by omega)

theorem gcdS_zero (n : Nat) : gcdS n 0 = n := by
  rw [gcdS.eq_def]
  simp

-- A recursive theorem whose binders do not shadow it.
theorem add_zero' : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => by rw [Nat.add_zero]
