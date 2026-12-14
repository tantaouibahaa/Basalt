-- expect-error: failed to synthesize instance
class C (α : Type) where
  val : α
def f : Nat := C.val
