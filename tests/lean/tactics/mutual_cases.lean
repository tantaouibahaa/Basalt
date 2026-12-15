-- `cases`, `induction … using T.rec (motive_k := …)`, `injection`,
-- `contradiction` and `match` on mutual inductive types (as in Lean 4).

mutual
inductive MEv : Nat → Prop where
  | zero : MEv 0
  | succ {n : Nat} : MOd n → MEv (n + 1)
inductive MOd : Nat → Prop where
  | osucc {n : Nat} : MEv n → MOd (n + 1)
end

-- `cases`: the motive of the other type is constant.
theorem mev_cases (n : Nat) (h : MEv n) : n = 0 ∨ n ≥ 1 := by
  cases h with
  | zero => exact Or.inl rfl
  | succ h => exact Or.inr (Nat.succ_le_succ (Nat.zero_le _))

theorem mod_pos (n : Nat) (h : MOd n) : n ≥ 1 := by
  cases h
  omega

theorem mod_zero (h : MOd 0) : False := by
  cases h

-- Inversion with non-variable indices, nested `cases … with`.
theorem mev_inv {n : Nat} (h : MEv (n + 2)) : MEv n := by
  cases h with
  | succ h' => cases h' with
    | osucc h'' => exact h''

theorem mev_one (h : MEv 1) : False := by
  cases h with
  | succ h => cases h

-- `induction` gets the other motives with `using`: a case per minor
-- premise of the recursor, in its order.
theorem mev_even (n : Nat) (h : MEv n) : n % 2 = 0 := by
  induction h using MEv.rec (motive_2 := fun n _ => n % 2 = 1) with
  | zero => rfl
  | succ h ih => omega
  | osucc h ih => omega

theorem mod_odd (n : Nat) (h : MOd n) : n % 2 = 1 := by
  induction h using MOd.rec (motive_1 := fun n _ => n % 2 = 0) with
  | zero => rfl
  | succ h ih => omega
  | osucc h ih => omega

theorem mev_even' (n : Nat) (h : MEv n) : n % 2 = 0 := by
  induction h using MEv.rec (motive_2 := fun n _ => n % 2 = 1)
  · rfl
  · omega
  · omega

-- `generalizing` acts on the major premise's motive.
theorem mev_add_two (n m : Nat) (h : MEv n) (hm : m = n + 2) : MEv m := by
  induction h using MEv.rec (motive_2 := fun n _ => MOd (n + 2)) generalizing m with
  | zero => subst hm; exact .succ (.osucc .zero)
  | succ h ih => subst hm; exact .succ (.osucc (.succ h))
  | osucc h ih => exact .osucc (.succ (.osucc h))

-- Data: a mutual syntax of terms and term lists.
mutual
inductive MTm where
  | var : Nat → MTm
  | app : MTm → MTms → MTm
inductive MTms where
  | nil : MTms
  | cons : MTm → MTms → MTms
end

def MTm.isVar (t : MTm) : Bool := by
  cases t with
  | var _ => exact true
  | app _ _ => exact false
example : (MTm.var 3).isVar = true := rfl

theorem mtm_var_inj (a b : Nat) (h : MTm.var a = MTm.var b) : a = b := by
  injection h
theorem mtm_var_inj' (a b : Nat) (h : MTm.var a = MTm.var b) : a = b := by
  cases h
  rfl
theorem mtm_var_app (a : Nat) (f : MTm) (xs : MTms) (h : MTm.var a = MTm.app f xs) : False := by
  cases h
theorem mtm_var_app' (a : Nat) (f : MTm) (xs : MTms) (h : MTm.var a = MTm.app f xs) : False := by
  contradiction
theorem mtms_cons_nil (xs : MTms) (t : MTm) (h : MTms.cons t xs = MTms.nil) : False := by
  injection h

noncomputable def MTm.size (t : MTm) : Nat :=
  MTm.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ => 1) (fun _ _ a b => a + b + 1) 0 (fun _ _ a b => a + b) t

theorem mtm_size_pos (t : MTm) : t.size ≥ 1 := by
  induction t using MTm.rec (motive_2 := fun _ => True) with
  | var n => exact Nat.le_refl 1
  | app f xs ihf ihxs => show _ + _ + 1 ≥ 1; omega
  | nil => trivial
  | cons t ts iht ihts => trivial

-- Pattern matching (not recursive).
def MTm.args : MTm → MTms
  | .app _ (.cons a .nil) => .cons a .nil
  | _ => .nil
def MTms.head? : MTms → Option MTm
  | .nil => .none
  | .cons t _ => .some t
example : (MTm.app (.var 0) (.cons (.var 1) .nil)).args = .cons (.var 1) .nil := rfl
example : (MTms.cons (.var 1) .nil).head?.isSome = true := rfl

theorem mev_cases_match (n : Nat) (h : MEv n) : n = 0 ∨ n ≥ 1 :=
  match h with
  | .zero => Or.inl rfl
  | .succ _ => Or.inr (Nat.succ_le_succ (Nat.zero_le _))
theorem mod_pos_match : ∀ {n}, MOd n → n ≥ 1
  | _, .osucc _ => Nat.succ_le_succ (Nat.zero_le _)
