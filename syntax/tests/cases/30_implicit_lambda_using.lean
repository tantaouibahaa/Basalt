-- `no_implicit_lambda%`, `@fun`, and `induction … using r (motive_k := …)`.

def f : ∀ {a : Nat}, a = a → Nat := no_implicit_lambda% (fun _ => 1)

def g : ∀ {a : Nat}, a = a → Nat := @fun _ _ => 1

theorem t (n m : Nat) (h : Ev n) (hm : m = n) : True := by
  induction h using Ev.rec (motive_2 := fun _ _ => True) generalizing m with
  | zero => trivial
  | succ h ih => cases h with
    | succ h' => trivial
  | osucc h ih => trivial
