import Std.Data.List

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option pp.all true

universe u v w

open Nat List

section Generic
variable {α : Type u} {β : Type v} (f : α → β)
variable [DecidableEq α] [inst : Inhabited β]

def applyTwice (g : α → α) (x : α) : α := g (g x)

#check applyTwice
#print applyTwice

end Generic

noncomputable section

noncomputable def choose' (h : Nonempty Nat) : Nat := Classical.choice h

end

namespace Foo.Bar
def baz : Nat := 1
end Foo.Bar

#check Foo.Bar.baz
#eval Foo.Bar.baz + 1
#reduce (fun x => x + 1) 2
