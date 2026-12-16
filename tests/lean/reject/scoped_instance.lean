-- A scoped instance is inactive outside its namespace unless opened.
-- expect-error: failed to synthesize instance

class Default' (α : Type) where
  val : α

namespace Fallback
scoped instance natDefault : Default' Nat := ⟨7⟩
end Fallback

example : (Default'.val : Nat) = 7 := rfl
