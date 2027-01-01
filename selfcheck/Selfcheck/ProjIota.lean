/-!
# Subject reduction for projection reduction, given injectivity

`proj S i (c params fields) : T` gives `fields[i] : T`
(`HasType.projIota_sr`), in a well-formed context, given `InjWF` and the
shape of structures in replayed environments (`Env.StructShape`,
`Env.StructCtor`), and given the sort condition of `IsDefEq.projIota` for
every field (`hpr`): `S params` has a sort, and if it is a proposition then
so are the fields' declared types.

* `HasType.inv_spine`: a constant applied to arguments, whose type is a
  telescope ending in a spine of an inductive type: each argument has the telescope's
  domain at its position, instantiated by the arguments before it, and
  the application's type is the end instantiated by all of them. By
  induction on the arguments, comparing at each step the head's type with
  the telescope by uniqueness (`HasType.unique`), Π-injectivity
  (`InjWF.pi`) where the telescope has a binder, and `InjWF.spinePi`
  where it has ended.
* The field's type in the `proj` rule is the field's domain instantiated
  by the parameters and the projections of the earlier fields; `fields[i]`
  has it instantiated by the constructor's parameters and fields. The
  parameters (and levels) agree by spine injectivity. A projection of an
  earlier field that the domain mentions is typed (the field is among
  the `needs` of field `i`, `projWalk_needs`), so it reduces to the field
  (`IsDefEq.projIota`); a projection the domain does not mention can be
  replaced by the field syntactically (`instSeqAt_mix`).
-/

import Selfcheck.Unique

namespace Selfcheck

/-! ## Lists -/

/-- Every element of `xs` is an element of `ys`. -/
def SubL (xs ys : List Expr) : Prop :=
  ∀ (k : Nat) (x : Expr), List.get? xs k = .some x → ∃ (k' : Nat), List.get? ys k' = .some x

theorem SubL.single (a : Expr) (ys : List Expr) : SubL (.cons a .nil) (.cons a ys) := by
  intro k x h
  cases k with
  | zero => cases h; exact ⟨0, rfl⟩
  | succ k => cases h

theorem SubL.cons_right {xs ys : List Expr} (a : Expr) (h : SubL xs ys) : SubL xs (.cons a ys) := by
  intro k x hk
  obtain ⟨k', hk'⟩ := h k x hk
  exact ⟨k' + 1, hk'⟩

theorem SubL.cons_cons {xs ys : List Expr} (a : Expr) (h : SubL xs ys) : SubL (.cons a xs) (.cons a ys) := by
  intro k x hk
  cases k with
  | zero => cases hk; exact ⟨0, rfl⟩
  | succ k =>
    obtain ⟨k', hk'⟩ := h k x hk
    exact ⟨k' + 1, hk'⟩

theorem IsDefEqs.symm {env : Env} {U : Nat} {Γ : Ctx} {as bs : List Expr} (h : IsDefEqs env U Γ as bs) :
    IsDefEqs env U Γ bs as := by
  induction h with
  | nil => exact IsDefEqs.nil
  | cons h1 _ ih => exact IsDefEqs.cons (IsDefEq.symm h1) ih

theorem IsDefEqs.append2 {env : Env} {U : Nat} {Γ : Ctx} {as bs : List Expr} (h : IsDefEqs env U Γ as bs)
    {cs ds : List Expr} (h' : IsDefEqs env U Γ cs ds) : IsDefEqs env U Γ (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact IsDefEqs.cons h1 ih

theorem pj_ltake_add {α : Type} : (n m : Nat) → (l : List α) → ltake (n + m) l = ltake n l ++ ltake m (ldrop n l) := by
  intro n
  induction n with
  | zero => intro m l; rw [Nat.zero_add]; rfl
  | succ n ih =>
    intro m l
    cases l with
    | nil =>
      have e : n + 1 + m = (n + m) + 1 := by omega
      rw [e]
      cases m <;> rfl
    | cons x xs =>
      have e : n + 1 + m = (n + m) + 1 := by omega
      rw [e]
      show List.cons x (ltake (n + m) xs) = List.cons x (ltake n xs ++ ltake m (ldrop n xs))
      rw [ih m xs]

theorem pj_get_ltake_ldrop {α : Type} : (n m k : Nat) → (l : List α) → (x : α) →
    List.get? (ltake m (ldrop n l)) k = .some x → List.get? l (n + k) = .some x := by
  intro n
  induction n with
  | zero =>
    intro m
    induction m with
    | zero => intro k l x h; cases h
    | succ m ih =>
      intro k l x h
      cases l with
      | nil => cases h
      | cons y ys =>
        cases k with
        | zero => exact h
        | succ k =>
          have r := ih k ys x h
          rw [Nat.zero_add] at r
          rw [Nat.zero_add]
          exact r
  | succ n ih =>
    intro m k l x h
    cases l with
    | nil => cases m <;> cases h
    | cons y ys =>
      have r := ih m k ys x h
      have e : n + 1 + k = (n + k) + 1 := by omega
      rw [e]
      exact r

theorem pj_length_projs (S : Nat) (e : Expr) : (j n : Nat) → List.length (Expr.projs S e j n) = n := by
  intro j n
  induction n generalizing j with
  | zero => rfl
  | succ n ih => show List.length (Expr.projs S e (j + 1) n) + 1 = n + 1; rw [ih (j + 1)]

theorem pj_get_projs (S : Nat) (e : Expr) : (n j k : Nat) → (q : Expr) → List.get? (Expr.projs S e j n) k = .some q →
    q = .proj S (j + k) e ∧ k < n := by
  intro n
  induction n with
  | zero => intro j k q h; cases h
  | succ n ih =>
    intro j k q h
    cases k with
    | zero => cases h; exact ⟨rfl, by omega⟩
    | succ k =>
      obtain ⟨h1, h2⟩ := ih (j + 1) k q h
      have e : j + 1 + k = j + (k + 1) := by omega
      rw [e] at h1
      exact ⟨h1, by omega⟩

theorem pj_get_append_length {α : Type} : (xs ys : List α) → List.get? (xs ++ ys) (List.length xs) = List.get? ys 0 := by
  intro xs ys
  have r := get?_append_length xs ys 0
  rw [Nat.zero_add] at r
  exact r

theorem pj_map_inst_lvls : (rest pre : List Level) →
    List.map (Level.inst (pre ++ rest)) (lvlsFrom (List.length pre) (List.length rest)) = rest := by
  intro rest
  induction rest with
  | nil => intro pre; rfl
  | cons r rest ih =>
    intro pre
    show List.cons (Level.inst (pre ++ r :: rest) (Level.param (List.length pre)))
      (List.map (Level.inst (pre ++ r :: rest)) (lvlsFrom (List.length pre + 1) (List.length rest))) = r :: rest
    have h1 : Level.inst (pre ++ r :: rest) (Level.param (List.length pre)) = r := by
      show (List.get? (pre ++ r :: rest) (List.length pre)).getD .zero = r
      rw [pj_get_append_length]
      rfl
    have h2 := ih (pre ++ .cons r .nil)
    rw [List.append_assoc, List.length_append] at h2
    rw [h1]
    have e : List.length pre + List.length (List.cons r List.nil) = List.length pre + 1 := rfl
    rw [e] at h2
    exact congrArg (List.cons r) h2

theorem pj_map_inst_lv (ls : List Level) : List.map (Level.inst ls) (BlockD.lv (List.length ls)) = ls :=
  pj_map_inst_lvls ls .nil

/-! ## Telescopes -/

theorem pj_telDrop_nonpi : (m : Nat) → (Z : Expr) → Expr.isPi Z = false → Expr.telDrop m Z = Z := by
  intro m Z h
  cases m with
  | zero => rfl
  | succ m =>
    cases Z with
    | pi A b => cases h
    | _ => rfl

theorem pj_telDrop_add : (n m : Nat) → (Z : Expr) → Expr.telDrop m (Expr.telDrop n Z) = Expr.telDrop (n + m) Z := by
  intro n
  induction n with
  | zero => intro m Z; rw [Nat.zero_add]; rfl
  | succ n ih =>
    intro m Z
    cases hZ : Expr.isPi Z with
    | false =>
      rw [pj_telDrop_nonpi (n + 1) Z hZ, pj_telDrop_nonpi m Z hZ, pj_telDrop_nonpi (n + 1 + m) Z hZ]
    | true =>
      cases Z with
      | pi A b =>
        have e : n + 1 + m = (n + m) + 1 := by omega
        rw [e]
        exact ih m b
      | _ => cases hZ

theorem pj_telDrop_succ {n : Nat} {Z A B : Expr} (h : Expr.telDrop n Z = .pi A B) : Expr.telDrop (n + 1) Z = B := by
  rw [← pj_telDrop_add n 1 Z, h]
  rfl

theorem pj_telDrop_pis (E : Expr) : (ds : List Expr) → Expr.telDrop (List.length ds) (Expr.pis ds E) = E := by
  intro ds
  induction ds with
  | nil => rfl
  | cons D ds ih => exact ih

theorem pj_telDrop_pis_end {E : Expr} (hE : Expr.isPi E = false) : (n : Nat) → (ds : List Expr) →
    Expr.isPi (Expr.telDrop n (Expr.pis ds E)) = false → Expr.telDrop n (Expr.pis ds E) = E := by
  intro n
  induction n with
  | zero =>
    intro ds h
    cases ds with
    | nil => rfl
    | cons D ds => cases h
  | succ n ih =>
    intro ds h
    cases ds with
    | nil => exact pj_telDrop_nonpi (n + 1) E hE
    | cons D ds => exact ih ds h

/-- A telescope whose every end is a spine of an inert inductive type. -/
def TeleEnd (env : Env) (Z : Expr) : Prop :=
  ∀ (n : Nat), Expr.isPi (Expr.telDrop n Z) = false →
    ∃ (S : Nat) (us : List Level) (ys : List Expr), Expr.telDrop n Z = Expr.apps (.const S us) ys ∧ Inert env S ∧
      IndHead env S

theorem pj_isPi_apps : (ys : List Expr) → (f : Expr) → Expr.isPi f = false → Expr.isPi (Expr.apps f ys) = false := by
  intro ys
  induction ys with
  | nil => intro f h; exact h
  | cons y ys ih => intro f _; exact ih (.app f y) rfl

theorem pj_isPi_apps_const (S : Nat) (us : List Level) (ys : List Expr) :
    Expr.isPi (Expr.apps (.const S us) ys) = false :=
  pj_isPi_apps ys _ rfl

theorem pj_teleEnd_pis {env : Env} {S : Nat} (hS : Inert env S) (hSi : IndHead env S) (us : List Level)
    (ys : List Expr) (ds : List Expr) : TeleEnd env (Expr.pis ds (Expr.apps (.const S us) ys)) := by
  intro n h
  exact ⟨S, us, ys, pj_telDrop_pis_end (pj_isPi_apps_const S us ys) n ds h, hS, hSi⟩

/-! ## Instantiation -/

theorem pj_instSeqAt_const (d : Nat) (as : List Expr) (c : Nat) (us : List Level) :
    Expr.instSeqAt d as (.const c us) = .const c us :=
  Expr.instSeqAt_fixed d as (.const c us) (fun _ _ => rfl)

theorem pj_instSeqAt_apps (d : Nat) (as : List Expr) : (xs : List Expr) → (f : Expr) →
    Expr.instSeqAt d as (Expr.apps f xs) = Expr.apps (Expr.instSeqAt d as f) (List.map (Expr.instSeqAt d as) xs) := by
  intro xs
  induction xs with
  | nil => intro f; rfl
  | cons x xs ih =>
    intro f
    show Expr.instSeqAt d as (Expr.apps (.app f x) xs) = _
    rw [ih (.app f x), Expr.instSeqAt_app]
    rfl

theorem pj_liftN_zero : (e : Expr) → (k : Nat) → Expr.liftN 0 k e = e := by
  intro e
  induction e with
  | bvar i =>
    intro k
    show (if i < k then Expr.bvar i else Expr.bvar (i + 0)) = Expr.bvar i
    by_cases h : i < k
    · rw [if_pos h]
    · rw [if_neg h, Nat.add_zero]
  | sort l => intro k; rfl
  | const c ls => intro k; rfl
  | app f a ihf iha =>
    intro k; show Expr.app (Expr.liftN 0 k f) (Expr.liftN 0 k a) = Expr.app f a; rw [ihf, iha]
  | lam A b ihA ihb =>
    intro k; show Expr.lam (Expr.liftN 0 k A) (Expr.liftN 0 (k + 1) b) = Expr.lam A b; rw [ihA, ihb]
  | pi A b ihA ihb =>
    intro k; show Expr.pi (Expr.liftN 0 k A) (Expr.liftN 0 (k + 1) b) = Expr.pi A b; rw [ihA, ihb]
  | letE T v b ihT ihv ihb =>
    intro k
    show Expr.letE (Expr.liftN 0 k T) (Expr.liftN 0 k v) (Expr.liftN 0 (k + 1) b) = Expr.letE T v b
    rw [ihT, ihv, ihb]
  | lit m => intro k; rfl
  | str t => intro k; rfl
  | proj s i e ih => intro k; show Expr.proj s i (Expr.liftN 0 k e) = Expr.proj s i e; rw [ih]

theorem pj_map_map {α β γ : Type} (f : α → β) (g : β → γ) : (l : List α) →
    List.map g (List.map f l) = List.map (fun x => g (f x)) l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => show List.cons (g (f x)) (List.map g (List.map f xs)) = _; rw [ih]; rfl

theorem pj_map_instN_vars (x : Expr) (j : Nat) : (n k : Nat) → k + n ≤ j →
    List.map (Expr.instN x j) (Expr.vars n k) = Expr.vars n k := by
  intro n
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k h
    show List.cons (Expr.instN x j (.bvar (k + n))) (List.map (Expr.instN x j) (Expr.vars n k)) =
      List.cons (.bvar (k + n)) (Expr.vars n k)
    rw [Expr.instN_bvar_lt (by omega), ih k (by omega)]

theorem pj_instSeqAt_vars : (n : Nat) → (xs : List Expr) → (k : Nat) → n + k = List.length xs →
    List.map (Expr.instSeqAt 0 xs) (Expr.vars n k) = ltake n xs := by
  intro n
  induction n with
  | zero => intro xs k _; rfl
  | succ n ih =>
    intro xs k h
    cases xs with
    | nil => exact absurd h (by show ¬ (n + 1 + k = 0); omega)
    | cons x xs =>
      have hl : n + k = List.length xs := by
        have : n + 1 + k = List.length xs + 1 := h
        omega
      show List.cons (Expr.instSeqAt 0 xs (Expr.instN x (0 + List.length xs) (.bvar (k + n))))
        (List.map (Expr.instSeqAt 0 (x :: xs)) (Expr.vars n k)) = List.cons x (ltake n xs)
      have e1 : Expr.instN x (0 + List.length xs) (.bvar (k + n)) = Expr.liftN (0 + List.length xs) 0 x := by
        have e : k + n = 0 + List.length xs := by omega
        rw [e]
        exact Expr.instN_bvar_eq x _
      rw [e1, Expr.instSeqAt_lift 0 x xs, pj_liftN_zero]
      have e2 : List.map (Expr.instSeqAt 0 (x :: xs)) (Expr.vars n k) =
          List.map (Expr.instSeqAt 0 xs) (List.map (Expr.instN x (0 + List.length xs)) (Expr.vars n k)) := by
        rw [pj_map_map]
        rfl
      rw [e2, pj_map_instN_vars x _ n k (by omega), ih xs k hl]

theorem pj_loose_instSeqAt : (as : List Expr) → (d k : Nat) → (X : Expr) → k < d →
    Expr.looseBVar k (Expr.instSeqAt d as X) = Expr.looseBVar k X := by
  intro as
  induction as with
  | nil => intro d k X _; rfl
  | cons a as ih =>
    intro d k X h
    show Expr.looseBVar k (Expr.instSeqAt d as (Expr.instN a (d + List.length as) X)) = _
    rw [ih d k _ h, Expr.looseBVar_instN_lt a X k _ (by omega)]

theorem pj_instN_indep : (e : Expr) → (k : Nat) → (s s' : Expr) → Expr.looseBVar k e = false →
    Expr.instN s k e = Expr.instN s' k e := by
  intro e
  induction e with
  | bvar i =>
    intro k s s' h
    have hne : i ≠ k := by
      intro he
      rw [he] at h
      have : Expr.looseBVar k (.bvar k) = true := Nat.beq_refl' k
      rw [this] at h
      cases h
    show (if i < k then Expr.bvar i else if i = k then Expr.liftN k 0 s else Expr.bvar (i - 1)) =
      (if i < k then Expr.bvar i else if i = k then Expr.liftN k 0 s' else Expr.bvar (i - 1))
    rw [if_neg hne, if_neg hne]
  | sort l => intro k s s' _; rfl
  | const c ls => intro k s s' _; rfl
  | app f a ihf iha =>
    intro k s s' h
    have h' : (Expr.looseBVar k f || Expr.looseBVar k a) = false := h
    cases hf : Expr.looseBVar k f <;> cases ha : Expr.looseBVar k a <;> rw [hf, ha] at h' <;> try cases h'
    show Expr.app (Expr.instN s k f) (Expr.instN s k a) = Expr.app (Expr.instN s' k f) (Expr.instN s' k a)
    rw [ihf k s s' hf, iha k s s' ha]
  | lam A b ihA ihb =>
    intro k s s' h
    have h' : (Expr.looseBVar k A || Expr.looseBVar (k + 1) b) = false := h
    cases hA : Expr.looseBVar k A <;> cases hb : Expr.looseBVar (k + 1) b <;> rw [hA, hb] at h' <;> try cases h'
    show Expr.lam (Expr.instN s k A) (Expr.instN s (k + 1) b) = Expr.lam (Expr.instN s' k A) (Expr.instN s' (k + 1) b)
    rw [ihA k s s' hA, ihb (k + 1) s s' hb]
  | pi A b ihA ihb =>
    intro k s s' h
    have h' : (Expr.looseBVar k A || Expr.looseBVar (k + 1) b) = false := h
    cases hA : Expr.looseBVar k A <;> cases hb : Expr.looseBVar (k + 1) b <;> rw [hA, hb] at h' <;> try cases h'
    show Expr.pi (Expr.instN s k A) (Expr.instN s (k + 1) b) = Expr.pi (Expr.instN s' k A) (Expr.instN s' (k + 1) b)
    rw [ihA k s s' hA, ihb (k + 1) s s' hb]
  | letE T v b ihT ihv ihb =>
    intro k s s' h
    have h' : (Expr.looseBVar k T || Expr.looseBVar k v || Expr.looseBVar (k + 1) b) = false := h
    cases hT : Expr.looseBVar k T <;> cases hv : Expr.looseBVar k v <;> cases hb : Expr.looseBVar (k + 1) b <;>
      rw [hT, hv, hb] at h' <;> try cases h'
    show Expr.letE (Expr.instN s k T) (Expr.instN s k v) (Expr.instN s (k + 1) b) =
      Expr.letE (Expr.instN s' k T) (Expr.instN s' k v) (Expr.instN s' (k + 1) b)
    rw [ihT k s s' hT, ihv k s s' hv, ihb (k + 1) s s' hb]
  | lit m => intro k s s' _; rfl
  | str t => intro k s s' _; rfl
  | proj p i e ih =>
    intro k s s' h
    show Expr.proj p i (Expr.instN s k e) = Expr.proj p i (Expr.instN s' k e)
    rw [ih k s s' h]

theorem pj_loose_telDrop : (m : Nat) → (X : Expr) → (k : Nat) → (A B : Expr) → Expr.telDrop m X = .pi A B →
    Expr.looseBVar (k + m) A = true → Expr.looseBVar k X = true := by
  intro m
  induction m with
  | zero =>
    intro X k A B hX hA
    have hX' : X = .pi A B := hX
    rw [hX']
    show (Expr.looseBVar k A || Expr.looseBVar (k + 1) B) = true
    rw [Nat.add_zero] at hA
    rw [hA]
    rfl
  | succ m ih =>
    intro X k A B hX hA
    cases hp : Expr.isPi X with
    | false =>
      rw [pj_telDrop_nonpi (m + 1) X hp] at hX
      rw [hX] at hp
      cases hp
    | true =>
      cases X with
      | pi A0 b =>
        have hA' : Expr.looseBVar (k + 1 + m) A = true := by
          have e : k + 1 + m = k + (m + 1) := by omega
          rw [e]
          exact hA
        have r := ih b (k + 1) A B hX hA'
        show (Expr.looseBVar k A0 || Expr.looseBVar (k + 1) b) = true
        rw [r]
        cases Expr.looseBVar k A0 <;> rfl
      | _ => cases hp

/-! ## Replacing the projections the domain does not mention -/

/-- Keep `q` where `X` mentions the hole (the hole of an element is the
length of the list after it), else take `f`. -/
def pjMix (X : Expr) : List Expr → List Expr → List Expr
  | .cons q qs, .cons f fs => .cons (if Expr.looseBVar (List.length qs) X then q else f) (pjMix X qs fs)
  | _, _ => .nil

theorem pj_instSeqAt_split : (xs ys : List Expr) → (d : Nat) → (X : Expr) →
    Expr.instSeqAt d (xs ++ ys) X = Expr.instSeqAt d ys (Expr.instSeqAt (d + List.length ys) xs X) := by
  intro xs
  induction xs with
  | nil => intro ys d X; rfl
  | cons x xs ih =>
    intro ys d X
    show Expr.instSeqAt d (xs ++ ys) (Expr.instN x (d + List.length (xs ++ ys)) X) =
      Expr.instSeqAt d ys (Expr.instSeqAt (d + List.length ys) xs (Expr.instN x (d + List.length ys + List.length xs) X))
    rw [ih ys d, List.length_append]
    have e : d + (List.length xs + List.length ys) = d + List.length ys + List.length xs := by omega
    rw [e]

theorem pj_length_mix (X : Expr) : (qs fs : List Expr) → List.length qs = List.length fs →
    List.length (pjMix X qs fs) = List.length qs := by
  intro qs
  induction qs with
  | nil => intro fs _; rfl
  | cons q qs ih =>
    intro fs hl
    cases fs with
    | nil => cases hl
    | cons f fs =>
      show List.length (pjMix X qs fs) + 1 = List.length qs + 1
      rw [ih fs (by have : List.length qs + 1 = List.length fs + 1 := hl; omega)]

theorem pj_instSeqAt_mix (X : Expr) : (qs fs : List Expr) → (W : Expr) → List.length qs = List.length fs →
    (∀ (k : Nat), k < List.length qs → Expr.looseBVar k W = Expr.looseBVar k X) →
    Expr.instSeqAt 0 qs W = Expr.instSeqAt 0 (pjMix X qs fs) W := by
  intro qs
  induction qs with
  | nil => intro fs W _ _; rfl
  | cons q qs ih =>
    intro fs W hl hw
    cases fs with
    | nil => cases hl
    | cons f fs =>
      have hl' : List.length qs = List.length fs := by
        have : List.length qs + 1 = List.length fs + 1 := hl
        omega
      have hlm : List.length (pjMix X qs fs) = List.length qs := pj_length_mix X qs fs hl'
      show Expr.instSeqAt 0 qs (Expr.instN q (0 + List.length qs) W) =
        Expr.instSeqAt 0 (pjMix X qs fs)
          (Expr.instN (if Expr.looseBVar (List.length qs) X then q else f) (0 + List.length (pjMix X qs fs)) W)
      rw [hlm]
      have hw' : ∀ (m : Expr) (k : Nat), k < List.length qs →
          Expr.looseBVar k (Expr.instN m (0 + List.length qs) W) = Expr.looseBVar k X := by
        intro m k hk
        rw [Expr.looseBVar_instN_lt m W k _ (by omega)]
        exact hw k (by show k < List.length qs + 1; omega)
      cases hx : Expr.looseBVar (List.length qs) X with
      | true =>
        exact ih fs _ hl' (hw' q)
      | false =>
        have hW : Expr.looseBVar (0 + List.length qs) W = false := by
          rw [Nat.zero_add, hw (List.length qs) (by show List.length qs < List.length qs + 1; omega), hx]
        rw [pj_instN_indep W _ q f hW]
        exact ih fs _ hl' (hw' f)

theorem pj_mix_defEqs {env : Env} {U : Nat} {Γ : Ctx} (X : Expr) : (qs fs : List Expr) →
    List.length qs = List.length fs →
    (∀ (k : Nat) (q f : Expr), List.get? qs k = .some q → List.get? fs k = .some f →
      Expr.looseBVar (List.length qs - 1 - k) X = true → IsDefEq env U Γ q f) →
    IsDefEqs env U Γ (pjMix X qs fs) fs := by
  intro qs
  induction qs with
  | nil =>
    intro fs hl _
    cases fs with
    | nil => exact IsDefEqs.nil
    | cons f fs => cases hl
  | cons q qs ih =>
    intro fs hl h
    cases fs with
    | nil => cases hl
    | cons f fs =>
      have hl' : List.length qs = List.length fs := by
        have : List.length qs + 1 = List.length fs + 1 := hl
        omega
      show IsDefEqs env U Γ (.cons (if Expr.looseBVar (List.length qs) X then q else f) (pjMix X qs fs)) (.cons f fs)
      refine IsDefEqs.cons ?_ (ih fs hl' (fun k q' f' h1 h2 h3 => h (k + 1) q' f' h1 h2 ?_))
      · cases hx : Expr.looseBVar (List.length qs) X with
        | true =>
          have e : List.length (List.cons q qs) - 1 - 0 = List.length qs := by
            show List.length qs + 1 - 1 - 0 = List.length qs
            omega
          exact h 0 q f rfl rfl (by rw [e]; exact hx)
        | false => exact IsDefEq.refl f
      · have e : List.length (List.cons q qs) - 1 - (k + 1) = List.length qs - 1 - k := by
          show List.length qs + 1 - 1 - (k + 1) = List.length qs - 1 - k
          omega
        rw [e]
        exact h3

/-! ## The earlier fields a field's type mentions are needed -/

/-- If the type of field `i` mentions field `m < i`, the walk to field `m`
succeeds and its `needs` are among field `i`'s. -/
theorem projWalk_needs {ls : List Level} (S : Nat) (e : Expr) : ∀ (i j : Nat) (as : List Expr) (Z T : Expr)
    (needs : List Expr), Expr.isBVar (Expr.telEnd Z) = false →
    projWalk S e j i (Expr.instSeqAt 0 as (Expr.instL ls Z)) = .some (T, needs) →
    ∀ (A B : Expr), Expr.telDrop i Z = .pi A B → ∀ (m : Nat), m < i → Expr.looseBVar (i - 1 - m) A = true →
    ∃ (Tm : Expr) (nm : List Expr), projWalk S e j m (Expr.instSeqAt 0 as (Expr.instL ls Z)) = .some (Tm, nm) ∧
      SubL nm needs := by
  intro i
  induction i with
  | zero => intro j as Z T needs _ _ A B _ m hm _; exact absurd hm (by omega)
  | succ i ih =>
    intro j as Z T needs he h A B hd m hm hl
    cases hZ : Expr.isPi Z with
    | false =>
      rw [projWalk_none S e _ (Expr.not_pi_seq ls as Z hZ he)] at h
      cases h
    | true =>
      cases Z with
      | pi A0 b =>
        have hd' : Expr.telDrop i b = .pi A B := hd
        have e0 : Expr.instSeqAt 0 as (Expr.instL ls (.pi A0 b)) =
            .pi (Expr.instSeqAt 0 as (Expr.instL ls A0)) (Expr.instSeqAt 1 as (Expr.instL ls b)) := by
          rw [← Expr.instSeqAt_pi_seq]
          rfl
        rw [e0] at h
        have h2 : (match projWalk S e (j + 1) i
            (Expr.inst (Expr.instSeqAt 1 as (Expr.instL ls b)) (.proj S j e)) with
           | Option.some (T, ps) => Option.some (T, if Expr.looseBVar 0 (Expr.instSeqAt 1 as (Expr.instL ls b))
               then List.cons (Expr.instSeqAt 0 as (Expr.instL ls A0)) ps else ps)
           | Option.none => Option.none) = Option.some (T, needs) := h
        cases hw : projWalk S e (j + 1) i (Expr.inst (Expr.instSeqAt 1 as (Expr.instL ls b)) (.proj S j e)) with
        | none => rw [hw] at h2; cases h2
        | some q =>
          rw [hw] at h2
          cases h2
          have hw' : projWalk S e (j + 1) i (Expr.instSeqAt 0 (as ++ .cons (.proj S j e) .nil) (Expr.instL ls b)) =
              .some (q.1, q.2) := by
            rw [Expr.instSeqAt_append]
            exact hw
          have hlb : Expr.looseBVar 0 (Expr.instSeqAt 1 as (Expr.instL ls b)) = Expr.looseBVar 0 b := by
            rw [pj_loose_instSeqAt as 1 0 _ (by omega), Expr.looseBVar_instL]
          rw [e0]
          cases m with
          | zero =>
            have hl0 : Expr.looseBVar (0 + i) A = true := by
              have ee : 0 + i = i + 1 - 1 - 0 := by omega
              rw [ee]
              exact hl
            have hx : Expr.looseBVar 0 (Expr.instSeqAt 1 as (Expr.instL ls b)) = true := by
              rw [hlb]
              exact pj_loose_telDrop i b 0 A B hd' hl0
            refine ⟨Expr.instSeqAt 0 as (Expr.instL ls A0), .cons (Expr.instSeqAt 0 as (Expr.instL ls A0)) .nil, rfl, ?_⟩
            rw [hx, if_pos rfl]
            exact SubL.single _ _
          | succ m =>
            have hl' : Expr.looseBVar (i - 1 - m) A = true := by
              have ee : i - 1 - m = i + 1 - 1 - (m + 1) := by omega
              rw [ee]
              exact hl
            obtain ⟨Tm, nm, hpw, hsub⟩ := ih (j + 1) _ b q.1 q.2 he hw' A B hd' m (by omega) hl'
            have hpw' : projWalk S e (j + 1) m (Expr.inst (Expr.instSeqAt 1 as (Expr.instL ls b)) (.proj S j e)) =
                .some (Tm, nm) := by
              rw [← hpw, Expr.instSeqAt_append]
              rfl
            refine ⟨Tm, if Expr.looseBVar 0 (Expr.instSeqAt 1 as (Expr.instL ls b))
              then List.cons (Expr.instSeqAt 0 as (Expr.instL ls A0)) nm else nm, ?_, ?_⟩
            · show (match projWalk S e (j + 1) m
                  (Expr.inst (Expr.instSeqAt 1 as (Expr.instL ls b)) (.proj S j e)) with
                 | Option.some (T, ps) => Option.some (T, if Expr.looseBVar 0 (Expr.instSeqAt 1 as (Expr.instL ls b))
                     then List.cons (Expr.instSeqAt 0 as (Expr.instL ls A0)) ps else ps)
                 | Option.none => Option.none) = _
              rw [hpw']
            · cases hx : Expr.looseBVar 0 (Expr.instSeqAt 1 as (Expr.instL ls b)) with
              | true => rw [if_pos rfl, if_pos rfl]; exact SubL.cons_cons _ hsub
              | false =>
                have hn : ¬ (Bool.false = Bool.true) := fun h => by cases h
                rw [if_neg hn, if_neg hn]
                exact hsub
      | _ => cases hZ

/-! ## Inversion of an application spine -/

/-- The head of a typed application spine is typed. -/
theorem HasType.inv_head {env : Env} {U : Nat} {Γ : Ctx} : (xs : List Expr) → (g T : Expr) →
    HasType env U Γ (Expr.apps g xs) T → ∃ (T' : Expr), HasType env U Γ g T' := by
  intro xs
  induction xs with
  | nil => intro g T h; exact ⟨T, h⟩
  | cons x xs ih =>
    intro g T h
    obtain ⟨T1, h1⟩ := ih (.app g x) T h
    obtain ⟨A1, B1, hg, _, _⟩ := HasType.inv_app h1
    exact ⟨_, hg⟩

theorem pj_instSeqAt_pi0 (as : List Expr) (ls : List Level) (A B : Expr) :
    Expr.instSeqAt 0 as (Expr.instL ls (.pi A B)) =
      .pi (Expr.instSeqAt 0 as (Expr.instL ls A)) (Expr.instSeqAt 1 as (Expr.instL ls B)) := by
  rw [← Expr.instSeqAt_pi_seq]
  rfl

theorem HasType.inv_spine_gen {env : Env} {U : Nat} (hc : Env.Closed env) (hI : InjWF env U)
    (hsh : Env.StructShape env) {Γ : Ctx} (hΓ : CtxWF env U Γ) {Z : Expr} (hZ : TeleEnd env Z) {ls : List Level} :
    ∀ (rest pre : List Expr) (f T : Expr),
    HasType env U Γ f (Expr.instSeqAt 0 pre (Expr.instL ls (Expr.telDrop (List.length pre) Z))) →
    HasType env U Γ (Expr.apps f rest) T →
    IsDefEq env U Γ (Expr.instSeqAt 0 (pre ++ rest) (Expr.instL ls (Expr.telDrop (List.length (pre ++ rest)) Z))) T ∧
    ∀ (k : Nat) (x : Expr), List.get? rest k = .some x → ∃ (A B : Expr),
      Expr.telDrop (List.length pre + k) Z = .pi A B ∧
      HasType env U Γ x (Expr.instSeqAt 0 (pre ++ ltake k rest) (Expr.instL ls A)) := by
  intro rest
  induction rest with
  | nil =>
    intro pre f T hf h
    refine ⟨?_, fun k x hk => by cases hk⟩
    rw [List.append_nil]
    exact HasType.unique hc hI hsh hΓ hf h
  | cons x rest ih =>
    intro pre f T hf h
    obtain ⟨T1, h1⟩ := HasType.inv_head rest (.app f x) T h
    obtain ⟨A1, B1, hf1, hx1, _⟩ := HasType.inv_app h1
    have u := HasType.unique hc hI hsh hΓ hf hf1
    cases hT : Expr.telDrop (List.length pre) Z with
    | pi DA DB =>
      rw [hT, pj_instSeqAt_pi0] at u
      rw [hT, pj_instSeqAt_pi0] at hf
      obtain ⟨hA, _⟩ := hI.pi Γ hΓ _ _ _ _ u
      have hx : HasType env U Γ x (Expr.instSeqAt 0 pre (Expr.instL ls DA)) := HasType.conv hx1 (IsDefEq.symm hA)
      have happ := HasType.app hf hx
      have hf' : HasType env U Γ (.app f x)
          (Expr.instSeqAt 0 (pre ++ .cons x .nil) (Expr.instL ls (Expr.telDrop (List.length (pre ++ .cons x .nil)) Z))) := by
        have e1 : List.length (pre ++ .cons x .nil) = List.length pre + 1 := by rw [List.length_append]; rfl
        rw [e1, pj_telDrop_succ hT, Expr.instSeqAt_append]
        exact happ
      obtain ⟨r1, r2⟩ := ih (pre ++ .cons x .nil) (.app f x) T hf' h
      refine ⟨?_, ?_⟩
      · rw [List.append_assoc] at r1
        exact r1
      · intro k y hk
        cases k with
        | zero =>
          cases hk
          refine ⟨DA, DB, by rw [Nat.add_zero]; exact hT, ?_⟩
          show HasType env U Γ x (Expr.instSeqAt 0 (pre ++ List.nil) (Expr.instL ls DA))
          rw [List.append_nil]
          exact hx
        | succ k =>
          obtain ⟨A, B, hd, hy⟩ := r2 k y hk
          have e1 : List.length (pre ++ .cons x .nil) + k = List.length pre + (k + 1) := by
            rw [List.length_append]
            show List.length pre + 1 + k = List.length pre + (k + 1)
            omega
          rw [e1] at hd
          rw [List.append_assoc] at hy
          exact ⟨A, B, hd, hy⟩
    | _ =>
      have hp : Expr.isPi (Expr.telDrop (List.length pre) Z) = false := by rw [hT]; rfl
      obtain ⟨S', us, ys, hE, hS', hSi'⟩ := hZ _ hp
      rw [hE, Expr.instL_apps, pj_instSeqAt_apps] at u
      rw [show Expr.instL ls (.const S' us) = .const S' (List.map (Level.inst ls) us) from rfl,
        pj_instSeqAt_const] at u
      exact absurd (hI.spinePi Γ hΓ S' _ _ A1 B1 hS' hSi' u) (fun h => h)

/-- Inversion of a constant applied to arguments, when the constant's type
is a telescope whose ends are inert spines: each argument has its domain,
instantiated by the arguments before it, and the application's type is
the rest of the telescope instantiated by all of them. -/
theorem HasType.inv_spine {env : Env} {U : Nat} (hc : Env.Closed env) (hI : InjWF env U)
    (hsh : Env.StructShape env) {Γ : Ctx} (hΓ : CtxWF env U Γ) {c : Nat} {ls : List Level} {ci : ConstInfo}
    {args : List Expr} {T : Expr} (hf : Env.find env c = .some ci) (hZ : TeleEnd env ci.type)
    (h : HasType env U Γ (Expr.apps (.const c ls) args) T) :
    List.length ls = ci.lparams ∧
    IsDefEq env U Γ (Expr.instSeqAt 0 args (Expr.instL ls (Expr.telDrop (List.length args) ci.type))) T ∧
    ∀ (k : Nat) (x : Expr), List.get? args k = .some x → ∃ (A B : Expr),
      Expr.telDrop k ci.type = .pi A B ∧
      HasType env U Γ x (Expr.instSeqAt 0 (ltake k args) (Expr.instL ls A)) := by
  obtain ⟨T0, h0⟩ := HasType.inv_head args (.const c ls) T h
  obtain ⟨ci', g1, g2, g3, _⟩ := HasType.inv_const h0
  rw [hf] at g1
  cases g1
  have hc0 : HasType env U Γ (.const c ls)
      (Expr.instSeqAt 0 .nil (Expr.instL ls (Expr.telDrop (List.length (List.nil : List Expr)) ci.type))) :=
    HasType.const hf g2 g3
  obtain ⟨r1, r2⟩ := HasType.inv_spine_gen hc hI hsh hΓ hZ args .nil _ T hc0 h
  refine ⟨g2, r1, fun k x hk => ?_⟩
  obtain ⟨A, B, hd, hx⟩ := r2 k x hk
  have hd' : Expr.telDrop k ci.type = .pi A B := by
    have e : Expr.telDrop k ci.type = Expr.telDrop (0 + k) ci.type := by rw [Nat.zero_add]
    rw [e]
    exact hd
  exact ⟨A, B, hd', hx⟩

/-- Arguments that have the domains of a telescope, instantiated by the
arguments before them, have the types the telescope declares. -/
theorem argsTy_of_tel {env : Env} {U : Nat} {Γ : Ctx} {Z : Expr} {ls : List Level} : (rest pre : List Expr) →
    (∀ (k : Nat) (x : Expr), List.get? rest k = .some x → ∃ (A B : Expr),
      Expr.telDrop (List.length pre + k) Z = .pi A B ∧
      HasType env U Γ x (Expr.instSeqAt 0 (pre ++ ltake k rest) (Expr.instL ls A))) →
    ArgsTy env U Γ (Expr.instSeqAt 0 pre (Expr.instL ls (Expr.telDrop (List.length pre) Z))) rest := by
  intro rest
  induction rest with
  | nil => intro pre _; exact ArgsTy.nil
  | cons x rest ih =>
    intro pre h
    obtain ⟨A, B, hd, hx⟩ := h 0 x rfl
    rw [Nat.add_zero] at hd
    have hx' : HasType env U Γ x (Expr.instSeqAt 0 (pre ++ List.nil) (Expr.instL ls A)) := hx
    rw [List.append_nil] at hx'
    have e1 : List.length (pre ++ .cons x .nil) = List.length pre + 1 := by rw [List.length_append]; rfl
    have hr := ih (pre ++ .cons x .nil) (fun k y hk => by
      obtain ⟨A', B', hd', hy⟩ := h (k + 1) y hk
      refine ⟨A', B', ?_, ?_⟩
      · rw [e1, show List.length pre + 1 + k = List.length pre + (k + 1) by omega]
        exact hd'
      · rw [List.append_assoc]
        exact hy)
    rw [e1, pj_telDrop_succ hd, Expr.instSeqAt_append] at hr
    rw [hd, pj_instSeqAt_pi0]
    exact ArgsTy.cons hx' hr

/-! ## Subject reduction for projection reduction -/

theorem pj_map_instL_vars (ls : List Level) : (n k : Nat) → List.map (Expr.instL ls) (Expr.vars n k) = Expr.vars n k := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    show List.cons (Expr.bvar (k + n)) (List.map (Expr.instL ls) (Expr.vars n k)) = List.cons (Expr.bvar (k + n)) (Expr.vars n k)
    rw [ih k]

theorem pj_length_ldrop {α : Type} : (n : Nat) → (l : List α) → List.length (ldrop n l) = List.length l - n := by
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil => show 0 = 0 - (n + 1); omega
    | cons x xs =>
      show List.length (ldrop n xs) = List.length xs + 1 - (n + 1)
      rw [ih xs]
      omega

theorem pj_get_lt {α : Type} : (l : List α) → (k : Nat) → (x : α) → List.get? l k = .some x → k < List.length l := by
  intro l
  induction l with
  | nil => intro k x h; cases h
  | cons y ys ih =>
    intro k x h
    cases k with
    | zero => show 0 < List.length ys + 1; omega
    | succ k =>
      have := ih k x h
      show k + 1 < List.length ys + 1
      omega

theorem HasType.projIota_sr {env : Env} {U : Nat} (hc : Env.Closed env) (hI : InjWF env U)
    (hsh : Env.StructShape env) (hsc : Env.StructCtor env) {Γ : Ctx} (hΓ : CtxWF env U Γ)
    {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a T : Expr}
    (hco : Env.ctorOf env c = .some (S, (np, nf))) (hlen : List.length args = np + nf)
    (ha : List.get? args (np + i) = .some a)
    (hpr : ∀ ts, declTypes env c ls args = .some ts → ∃ l,
      HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l) ∧
        (Level.alwaysZero l = true → ∀ (k : Nat) (p : Prod Expr Expr), List.get? ts (np + k) = .some p →
          HasType env U Γ p.2 (.sort .zero)))
    (h : HasType env U Γ (.proj S i (Expr.apps (.const c ls) args)) T) : HasType env U Γ a T := by
  obtain ⟨np', c', r, ls', ps, ci, l, t, T0, needs, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    (HasType.gen h : Gen env U Γ (.proj S i (Expr.apps (.const c ls) args)) T)
  obtain ⟨huniq, k0, nf', doms, hkind, hdl, hty⟩ := hsc S np' c' r ci g2 g3
  obtain ⟨hceq, hnp⟩ := huniq c np nf hco
  cases hceq
  cases hnp
  obtain ⟨hS, hz⟩ := hsh S np c r ci g2 g3
  have hco' : Env.ctorOf env c = .some (S, (np, nf')) := by
    unfold Env.ctorOf
    rw [g3]
    dsimp only
    rw [hkind]
  rw [hco] at hco'
  cases hco'
  -- the constructor's spine
  have hZ : TeleEnd env ci.type := by
    rw [hty]
    exact pj_teleEnd_pis hS (Env.structInfo_indHead g2) _ _ doms
  obtain ⟨hlen_ls, r1, r2⟩ := HasType.inv_spine hc hI hsh hΓ g3 hZ g1
  rw [hty, hlen, ← hdl, pj_telDrop_pis, Expr.instL_apps, pj_map_instL_vars, pj_instSeqAt_apps,
    show Expr.instL ls (.const S (BlockD.lv ci.lparams)) = .const S (List.map (Level.inst ls) (BlockD.lv ci.lparams)) from rfl,
    pj_instSeqAt_const, ← hlen_ls, pj_map_inst_lv,
    pj_instSeqAt_vars np args nf (by rw [hlen])] at r1
  obtain ⟨_, hll, hps⟩ := hI.spine Γ hΓ S S ls ls' (ltake np args) ps hS hS (Env.structInfo_indHead g2)
    (Env.structInfo_indHead g2) r1
  -- the field's type
  obtain ⟨Aa, Ba, hda, hat⟩ := r2 (np + i) a ha
  have q1 := instParams_seq (ls := ls') ps .nil ci.type t hz g5
  rw [g4] at q1
  have hz' : Expr.isBVar (Expr.telEnd (Expr.telDrop np ci.type)) = false := by
    rw [Expr.telEnd_telDrop]; exact hz
  have g6' := g6
  rw [q1] at g6'
  obtain ⟨A, B, hd1, hT0⟩ := projWalk_seq (ls := ls') S _ i 0 (.nil ++ ps) (Expr.telDrop np ci.type) T0 needs hz' g6'
  have hd2 := hd1
  rw [pj_telDrop_add, hda] at hd2
  cases hd2
  -- replace the projections the field's type does not mention
  have hqs : List.length (Expr.projs S (Expr.apps (.const c ls) args) 0 i) = i := pj_length_projs S _ 0 i
  have hfs : List.length (ltake i (ldrop np args)) = i := by
    have hlt := pj_get_lt args (np + i) a ha
    exact length_ltake' i _ (by rw [pj_length_ldrop]; omega)
  have hl' : List.length (Expr.projs S (Expr.apps (.const c ls) args) 0 i) = List.length (ltake i (ldrop np args)) := by
    rw [hqs, hfs]
  have hmix := pj_instSeqAt_mix (Expr.instL ls' Aa) (Expr.projs S (Expr.apps (.const c ls) args) 0 i)
    (ltake i (ldrop np args)) (Expr.instSeqAt (0 + List.length (Expr.projs S (Expr.apps (.const c ls) args) 0 i)) ps
      (Expr.instL ls' Aa)) hl'
    (fun k hk => pj_loose_instSeqAt ps _ k _ (by omega))
  have hT0' : T0 = Expr.instSeqAt 0 (ps ++ pjMix (Expr.instL ls' Aa) (Expr.projs S (Expr.apps (.const c ls) args) 0 i)
      (ltake i (ldrop np args))) (Expr.instL ls' Aa) := by
    rw [hT0, List.nil_append, pj_instSeqAt_split, hmix, pj_instSeqAt_split, pj_length_mix _ _ _ hl']
  -- the constructor's arguments have their declared types, so its projections reduce
  obtain ⟨ts, hts, hall⟩ := ArgsTy.decl (c := c) (ls := ls) g3 hlen_ls (argsTy_of_tel (Z := ci.type) (ls := ls) args .nil (fun k x hk => by
    obtain ⟨A', B', hd', hx⟩ := r2 k x hk
    exact ⟨A', B', (congrArg (fun n => Expr.telDrop n ci.type) (Nat.zero_add k)).trans hd', hx⟩))
  obtain ⟨l', hl1, hl2⟩ := hpr ts hts
  have hfield : ∀ (k : Nat) (q f : Expr), List.get? (Expr.projs S (Expr.apps (.const c ls) args) 0 i) k = .some q →
      List.get? (ltake i (ldrop np args)) k = .some f →
      Expr.looseBVar (List.length (Expr.projs S (Expr.apps (.const c ls) args) 0 i) - 1 - k) (Expr.instL ls' Aa) = true →
      IsDefEq env U Γ q f := by
    intro k q f hq hf hk
    obtain ⟨hq', hki⟩ := pj_get_projs S _ i 0 k q hq
    rw [Nat.zero_add] at hq'
    rw [hq']
    have hf' := pj_get_ltake_ldrop np i k args f hf
    exact IsDefEq.projIota hco hlen hf' hts hall hl1 (fun hz p hp => hl2 hz k p hp)
  have hcong := IsDefEq.instSeq_congr (U := U) hc (Level.equivs_symm hll)
    (IsDefEqs.append2 (IsDefEqs.symm hps) (pj_mix_defEqs (Expr.instL ls' Aa) _ _ hl' hfield)) Aa .nil
  have hD : IsDefEq env U Γ (Expr.instSeqAt 0 (ltake (np + i) args) (Expr.instL ls Aa)) T0 := by
    rw [pj_ltake_add, hT0']
    exact IsDefEq.symm hcong
  exact HasType.conv (HasType.conv hat hD) g9

end Selfcheck
