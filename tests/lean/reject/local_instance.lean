-- A local instance ends with its section.
-- expect-error: failed to synthesize instance

class Default' (α : Type) where
  val : α

def nine : Default' Nat := ⟨9⟩

section
attribute [local instance] nine
example : (Default'.val : Nat) = 9 := rfl
end

example : (Default'.val : Nat) = 9 := rfl
