-- `omega` closes any goal from contradictory hypotheses (Lean's
-- `falseOrByContra`): a goal that is not a decidable proposition is proved
-- with `False.elim`.

inductive OmegaColor where
  | red | green

def OmegaP (n : Nat) : Prop := ∀ m : Nat, m = n

example (n : Nat) (h : n + 1 ≤ n) : OmegaColor.red = OmegaColor.green := by omega
example (n : Nat) (h : n + 1 ≤ n) (Q : Prop) : Q := by omega
example (n : Nat) (h1 : 5 < n) (h2 : n < 3) : OmegaP n := by omega
example (n : Nat) (h : 5 < n) (Q : Prop) : n < 3 → Q := by omega
example (n : Nat) (h : 5 < n) : ∀ m : Nat, m < 3 → n < 3 → OmegaColor.red = OmegaColor.green := by omega
example (a b : Nat) (h1 : a ≤ b) (h2 : b + 1 ≤ a) : [a] = [b, a] := by omega
def omegaData (n : Nat) (h : n + 1 ≤ n) : Nat := by omega
theorem omega_goal_absurd (x : Nat) (P : Nat → Prop) (h1 : x ≥ 10) (h2 : x - 10 + 3 < 3) : P x := by omega
