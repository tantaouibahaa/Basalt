-- Dependent pairs: `Σ x, β x` / `(x : α) × β x` (`Sigma`) and
-- `Σ' x, β x` / `(x : α) ×' β x` (`PSigma`), built with `⟨a, b⟩`.

def vecOfLen : Σ n : Nat, List Nat := ⟨2, [1, 2]⟩

example : vecOfLen.1 = 2 := rfl
example : vecOfLen.snd = [1, 2] := rfl

def pairs : (n : Nat) × List Bool := ⟨0, []⟩

example : pairs.fst = 0 := rfl

-- `Σ'` allows propositions.
def three : Σ' n : Nat, n = 3 := ⟨3, rfl⟩
def bigger : (n : Nat) ×' 2 < n := ⟨3, Nat.le_refl 3⟩

example : three.1 = 3 := rfl
theorem three_spec : three.1 = 3 := three.2

-- Several binders nest.
def triple : Σ (a : Nat) (b : Nat), List (Nat × Nat) := ⟨1, 2, [(1, 2)]⟩

example : triple.2.1 = 2 := rfl

-- Dependent elimination.
def total : (Σ n : Nat, List Nat) → Nat
  | ⟨n, xs⟩ => n + xs.length

example : total ⟨3, [7, 8]⟩ = 5 := rfl

theorem sigma_eta (p : Σ' n : Nat, n = 3) : p = ⟨p.1, p.2⟩ := rfl

-- Term-level `if let`.
def getOr (o : Option Nat) (d : Nat) : Nat :=
  if let Option.some x := o then x else d

example : getOr (Option.some 4) 0 = 4 := rfl
example : getOr Option.none 7 = 7 := rfl

def firstOfSigma (s : Option (Σ n : Nat, List Nat)) : Nat :=
  if let Option.some ⟨n, _⟩ := s then n else 0

example : firstOfSigma (Option.some ⟨5, []⟩) = 5 := rfl
