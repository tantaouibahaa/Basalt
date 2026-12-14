/-- A private helper. -/
private def helper (n : Nat) : Nat := n * 2

protected def Nat.myDouble (n : Nat) : Nat := helper n

@[simp, inline]
def triple (n : Nat) : Nat := 3 * n

@[reducible] def MyNat := Nat

@[simp ←] theorem triple_eq (n : Nat) : triple n = 3 * n := rfl

partial def loop (n : Nat) : Nat := if n = 0 then 0 else loop (n - 1)

unsafe def unsafeThing : Nat := 0

noncomputable def nc : Nat := Classical.choice ⟨0⟩

@[instance] def instInhabitedMyNat : Inhabited MyNat := ⟨(0 : Nat)⟩

attribute [simp] helper triple

attribute [local instance] instInhabitedMyNat

abbrev NatPair := Nat × Nat

opaque secret : Nat

axiom myAxiom : ∀ n : Nat, n = n

instance (priority := low) lowInst : Inhabited NatPair := ⟨(0, 0)⟩

/-- Documented theorem
    spanning lines. -/
theorem documented : True := trivial

lemma aLemma : 1 = 1 := rfl
