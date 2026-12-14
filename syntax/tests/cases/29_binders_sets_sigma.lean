/-! Binder predicates, set-builder notation, Σ types, `if let`, `let rec`
and `match (motive := …)`. -/

theorem allPos (s : List Nat) : ∀ x ∈ s, x ≥ 0 := fun _ _ => Nat.zero_le _

theorem existsSmall (n : Nat) (h : n > 0) : ∃ m < n, m = 0 := ⟨0, h, rfl⟩

def boundedForall : Prop := ∀ x y ≥ 1, ∃ z ∣ x * y, z ≠ 0

def evens : Set Nat := {n | n % 2 = 0}

def typedEvens : Set Nat := { n : Nat | n % 2 = 0 ∧ n > 0 }

def subsetEvens (s : Set Nat) : Set Nat := {n ∈ s | n % 2 = 0}

def dpair : Σ n : Nat, Fin (n + 1) := ⟨0, 0⟩

def dpair' : Σ' (n : Nat) (h : n > 0), Nat := ⟨1, Nat.one_pos, 2⟩

def infixSigma : (n : Nat) × Fin (n + 1) := ⟨0, 0⟩

def infixPSigma : (p : Prop) ×' p := ⟨True, trivial⟩

def ifLet (o : Option Nat) : Nat := if let some x := o then x + 1 else 0

def letRec (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + 1)
  go n 0

def letRecTwo : Nat :=
  let rec a := 1, b := 2
  a + b

theorem byMotive (n : Nat) : n = n :=
  match (motive := ∀ m, m = m) n with
  | _ => rfl
