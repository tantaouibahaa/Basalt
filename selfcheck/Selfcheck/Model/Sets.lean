/-!
# Set theory, as a hypothesis

The model of Basalt's typing rules interprets terms as sets. `SetTheory`
is what it needs from them: the axioms of ZF, with separation and
replacement for the functions of the logic, and an infinite chain of
Grothendieck universes. It is a structure, not an axiom: each theorem
about the model takes a `SetTheory` as an argument, so what is assumed
stands in its statement.

Functions are Aczel's traces: `lam A F` is the set of pairs `(x, y)` with
`x ∈ A` and `y ∈ F x`. Every function whose values are all empty is then
the empty set. With `∅` as the only proof and `{∅}` as the true
proposition, proofs of the same proposition are equal, a function into
proofs is again `∅`, and propositions are closed under every product
(P. Aczel, *On relating type theories and set theories*, 1998).

The plan of the proof, a total interpretation of terms in a set theory
taken as a hypothesis, follows con-leche
(https://github.com/leanprover/con-leche), which encodes functions
differently: a special point stands for proofs.
-/

namespace Selfcheck.Model

universe u

structure SetTheory where
  V : Type u
  mem : V → V → Prop
  ext : ∀ a b : V, (∀ x, mem x a ↔ mem x b) → a = b
  empty : V
  mem_empty : ∀ x, ¬mem x empty
  pair : V → V → V
  mem_pair : ∀ a b x, mem x (pair a b) ↔ x = a ∨ x = b
  union : V → V
  mem_union : ∀ a x, mem x (union a) ↔ ∃ b, mem b a ∧ mem x b
  power : V → V
  mem_power : ∀ a x, mem x (power a) ↔ ∀ y, mem y x → mem y a
  sep : V → (V → Prop) → V
  mem_sep : ∀ a P x, mem x (sep a P) ↔ mem x a ∧ P x
  repl : V → (V → V) → V
  mem_repl : ∀ a F y, mem y (repl a F) ↔ ∃ x, mem x a ∧ F x = y
  /-- The chain of universes. -/
  univ : Nat → V
  univ_empty : ∀ n, mem empty (univ n)
  univ_trans : ∀ n a x, mem a (univ n) → mem x a → mem x (univ n)
  univ_pair : ∀ n a b, mem a (univ n) → mem b (univ n) → mem (pair a b) (univ n)
  univ_union : ∀ n a, mem a (univ n) → mem (union a) (univ n)
  univ_power : ∀ n a, mem a (univ n) → mem (power a) (univ n)
  univ_repl : ∀ n a F, mem a (univ n) → (∀ x, mem x a → mem (F x) (univ n)) → mem (repl a F) (univ n)
  univ_succ : ∀ n, mem (univ n) (univ (n + 1))

namespace SetTheory

variable (T : SetTheory.{u})

/-! ## Pairs -/

def single (a : T.V) : T.V := T.pair a a

theorem mem_single (a x : T.V) : T.mem x (T.single a) ↔ x = a :=
  ⟨fun h => ((T.mem_pair a a x).mp h).elim id id, fun h => (T.mem_pair a a x).mpr (Or.inl h)⟩

theorem single_inj {a b : T.V} (h : T.single a = T.single b) : a = b := by
  have h1 : T.mem a (T.single a) := (T.mem_single a a).mpr rfl
  rw [h] at h1
  exact (T.mem_single b a).mp h1

/-- Kuratowski's ordered pair. -/
def op (a b : T.V) : T.V := T.pair (T.single a) (T.pair a b)

theorem op_fst {a b c d : T.V} (h : T.op a b = T.op c d) : a = c := by
  have h1 : T.mem (T.single a) (T.op a b) := (T.mem_pair _ _ _).mpr (Or.inl rfl)
  rw [h] at h1
  rcases (T.mem_pair _ _ _).mp h1 with e | e
  · exact T.single_inj e
  · have h2 : T.mem c (T.pair c d) := (T.mem_pair _ _ _).mpr (Or.inl rfl)
    rw [← e] at h2
    exact ((T.mem_single _ _).mp h2).symm

theorem op_snd {a b c d : T.V} (h : T.op a b = T.op c d) : b = d := by
  have e := T.op_fst h
  subst e
  have h1 : T.mem (T.pair a b) (T.op a d) := by
    rw [← h]
    exact (T.mem_pair _ _ _).mpr (Or.inr rfl)
  have h2 : T.mem (T.pair a d) (T.op a b) := by
    rw [h]
    exact (T.mem_pair _ _ _).mpr (Or.inr rfl)
  have hb : b = a ∨ b = d := by
    rcases (T.mem_pair _ _ _).mp h1 with e | e
    · have h3 : T.mem b (T.pair a b) := (T.mem_pair _ _ _).mpr (Or.inr rfl)
      rw [e] at h3
      exact Or.inl ((T.mem_single _ _).mp h3)
    · have h3 : T.mem b (T.pair a b) := (T.mem_pair _ _ _).mpr (Or.inr rfl)
      rw [e] at h3
      exact (T.mem_pair _ _ _).mp h3
  have hd : d = a ∨ d = b := by
    rcases (T.mem_pair _ _ _).mp h2 with e | e
    · have h3 : T.mem d (T.pair a d) := (T.mem_pair _ _ _).mpr (Or.inr rfl)
      rw [e] at h3
      exact Or.inl ((T.mem_single _ _).mp h3)
    · have h3 : T.mem d (T.pair a d) := (T.mem_pair _ _ _).mpr (Or.inr rfl)
      rw [e] at h3
      exact (T.mem_pair _ _ _).mp h3
  rcases hb with e | e
  · rcases hd with e' | e'
    · exact e.trans e'.symm
    · exact e'.symm
  · exact e

/-! ## Indexed unions -/

/-- `⋃ x ∈ a, F x`. -/
def iUnion (a : T.V) (F : T.V → T.V) : T.V := T.union (T.repl a F)

theorem mem_iUnion (a : T.V) (F : T.V → T.V) (y : T.V) : T.mem y (T.iUnion a F) ↔ ∃ x, T.mem x a ∧ T.mem y (F x) := by
  constructor
  · intro h
    obtain ⟨b, hb, hy⟩ := (T.mem_union _ _).mp h
    obtain ⟨x, hx, e⟩ := (T.mem_repl _ _ _).mp hb
    exact ⟨x, hx, by rw [e]; exact hy⟩
  · intro h
    obtain ⟨x, hx, hy⟩ := h
    exact (T.mem_union _ _).mpr ⟨F x, (T.mem_repl _ _ _).mpr ⟨x, hx, rfl⟩, hy⟩

theorem univ_iUnion {n : Nat} {a : T.V} {F : T.V → T.V} (ha : T.mem a (T.univ n)) (hF : ∀ x, T.mem x a → T.mem (F x) (T.univ n)) :
    T.mem (T.iUnion a F) (T.univ n) := T.univ_union n _ (T.univ_repl n a F ha hF)

/-! ## Functions as traces -/

/-- The function `x ∈ A ↦ F x`. -/
def lam (A : T.V) (F : T.V → T.V) : T.V := T.iUnion A (fun x => T.repl (F x) (T.op x))

theorem mem_lam (A : T.V) (F : T.V → T.V) (p : T.V) :
    T.mem p (T.lam A F) ↔ ∃ x y, T.mem x A ∧ T.mem y (F x) ∧ p = T.op x y := by
  constructor
  · intro h
    obtain ⟨x, hx, hp⟩ := (T.mem_iUnion _ _ _).mp h
    obtain ⟨y, hy, e⟩ := (T.mem_repl _ _ _).mp hp
    exact ⟨x, y, hx, hy, e.symm⟩
  · intro h
    obtain ⟨x, y, hx, hy, e⟩ := h
    exact (T.mem_iUnion _ _ _).mpr ⟨x, hx, (T.mem_repl _ _ _).mpr ⟨y, hy, e.symm⟩⟩

/-- Application: `{y | (x, y) ∈ f}`. -/
def app (f x : T.V) : T.V := T.sep (T.union (T.union f)) (fun y => T.mem (T.op x y) f)

theorem mem_app (f x y : T.V) : T.mem y (T.app f x) ↔ T.mem (T.op x y) f := by
  constructor
  · intro h
    exact ((T.mem_sep _ _ _).mp h).2
  · intro h
    refine (T.mem_sep _ _ _).mpr ⟨(T.mem_union _ _).mpr ⟨T.pair x y, (T.mem_union _ _).mpr ⟨T.op x y, h, ?_⟩, ?_⟩, h⟩
    · exact (T.mem_pair _ _ _).mpr (Or.inr rfl)
    · exact (T.mem_pair _ _ _).mpr (Or.inr rfl)

theorem app_lam {A : T.V} {F : T.V → T.V} {x : T.V} (hx : T.mem x A) : T.app (T.lam A F) x = F x := by
  apply T.ext
  intro y
  constructor
  · intro h
    obtain ⟨x', y', _, hy, e⟩ := (T.mem_lam _ _ _).mp ((T.mem_app _ _ _).mp h)
    rw [T.op_fst e, T.op_snd e]
    exact hy
  · intro h
    exact (T.mem_app _ _ _).mpr ((T.mem_lam _ _ _).mpr ⟨x, y, hx, h, rfl⟩)

theorem lam_congr {A : T.V} {F G : T.V → T.V} (h : ∀ x, T.mem x A → F x = G x) : T.lam A F = T.lam A G := by
  apply T.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hx, hy, e⟩ := (T.mem_lam _ _ _).mp hp
    exact (T.mem_lam _ _ _).mpr ⟨x, y, hx, by rw [← h x hx]; exact hy, e⟩
  · intro hp
    obtain ⟨x, y, hx, hy, e⟩ := (T.mem_lam _ _ _).mp hp
    exact (T.mem_lam _ _ _).mpr ⟨x, y, hx, by rw [h x hx]; exact hy, e⟩

/-- The product `Π x ∈ A, B x`. -/
def pi (A : T.V) (B : T.V → T.V) : T.V :=
  T.sep (T.power (T.lam A (fun x => T.union (B x)))) (fun f => ∃ F : T.V → T.V, (∀ x, T.mem x A → T.mem (F x) (B x)) ∧ f = T.lam A F)

theorem mem_pi (A : T.V) (B : T.V → T.V) (f : T.V) :
    T.mem f (T.pi A B) ↔ ∃ F : T.V → T.V, (∀ x, T.mem x A → T.mem (F x) (B x)) ∧ f = T.lam A F := by
  constructor
  · intro h
    exact ((T.mem_sep _ _ _).mp h).2
  · intro h
    refine (T.mem_sep _ _ _).mpr ⟨?_, h⟩
    obtain ⟨F, hF, e⟩ := h
    refine (T.mem_power _ _).mpr (fun p hp => ?_)
    rw [e] at hp
    obtain ⟨x, y, hx, hy, e'⟩ := (T.mem_lam _ _ _).mp hp
    exact (T.mem_lam _ _ _).mpr ⟨x, y, hx, (T.mem_union _ _).mpr ⟨F x, hF x hx, hy⟩, e'⟩

theorem lam_mem_pi {A : T.V} {B F : T.V → T.V} (h : ∀ x, T.mem x A → T.mem (F x) (B x)) : T.mem (T.lam A F) (T.pi A B) :=
  (T.mem_pi _ _ _).mpr ⟨F, h, rfl⟩

theorem app_mem {A : T.V} {B : T.V → T.V} {f x : T.V} (hf : T.mem f (T.pi A B)) (hx : T.mem x A) : T.mem (T.app f x) (B x) := by
  obtain ⟨F, hF, e⟩ := (T.mem_pi _ _ _).mp hf
  rw [e, T.app_lam hx]
  exact hF x hx

/-- Eta. -/
theorem lam_app {A : T.V} {B : T.V → T.V} {f : T.V} (hf : T.mem f (T.pi A B)) : T.lam A (T.app f) = f := by
  obtain ⟨F, _, e⟩ := (T.mem_pi _ _ _).mp hf
  rw [e]
  exact T.lam_congr (fun x hx => T.app_lam hx)

theorem pi_congr {A : T.V} {B C : T.V → T.V} (h : ∀ x, T.mem x A → B x = C x) : T.pi A B = T.pi A C := by
  apply T.ext
  intro f
  constructor
  · intro hf
    obtain ⟨F, hF, e⟩ := (T.mem_pi _ _ _).mp hf
    exact (T.mem_pi _ _ _).mpr ⟨F, fun x hx => by rw [← h x hx]; exact hF x hx, e⟩
  · intro hf
    obtain ⟨F, hF, e⟩ := (T.mem_pi _ _ _).mp hf
    exact (T.mem_pi _ _ _).mpr ⟨F, fun x hx => by rw [h x hx]; exact hF x hx, e⟩

/-! ## The sorts -/

/-- `Sort n`: the two truth values, then the universes. -/
def sort : Nat → T.V
  | 0 => T.power (T.single T.empty)
  | n + 1 => T.univ n

theorem empty_mem_true : T.mem T.empty (T.single T.empty) := (T.mem_single _ _).mpr rfl

/-- **Proof irrelevance**: an element of a proposition is `∅`. -/
theorem proof_eq {p h : T.V} (hp : T.mem p (T.sort 0)) (hh : T.mem h p) : h = T.empty :=
  (T.mem_single _ _).mp ((T.mem_power _ _).mp hp h hh)

theorem univ_mono {n m : Nat} {a : T.V} (h : T.mem a (T.univ n)) (hnm : n ≤ m) : T.mem a (T.univ m) := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact T.univ_trans _ _ _ (T.univ_succ _) ih

theorem prop_univ : T.mem (T.sort 0) (T.univ 0) :=
  T.univ_power 0 _ (T.univ_pair 0 _ _ (T.univ_empty 0) (T.univ_empty 0))

theorem sort_mem : ∀ n, T.mem (T.sort n) (T.sort (n + 1))
  | 0 => T.prop_univ
  | n + 1 => T.univ_succ n

theorem sort_univ {n m : Nat} {a : T.V} (h : T.mem a (T.sort n)) (hnm : n ≤ m + 1) : T.mem a (T.univ m) := by
  cases n with
  | zero => exact T.univ_mono (T.univ_trans 0 _ _ T.prop_univ h) (Nat.zero_le m)
  | succ k => exact T.univ_mono h (Nat.le_of_succ_le_succ hnm)

theorem univ_op {n : Nat} {a b : T.V} (ha : T.mem a (T.univ n)) (hb : T.mem b (T.univ n)) : T.mem (T.op a b) (T.univ n) :=
  T.univ_pair n _ _ (T.univ_pair n _ _ ha ha) (T.univ_pair n _ _ ha hb)

theorem univ_lam {n : Nat} {A : T.V} {F : T.V → T.V} (hA : T.mem A (T.univ n)) (hF : ∀ x, T.mem x A → T.mem (F x) (T.univ n)) :
    T.mem (T.lam A F) (T.univ n) :=
  T.univ_iUnion hA (fun x hx => T.univ_repl n (F x) (T.op x) (hF x hx) (fun y hy =>
    T.univ_op (T.univ_trans n _ _ hA hx) (T.univ_trans n _ _ (hF x hx) hy)))

theorem univ_sub {n : Nat} {a b : T.V} (hb : T.mem b (T.univ n)) (h : ∀ x, T.mem x a → T.mem x b) : T.mem a (T.univ n) :=
  T.univ_trans n _ _ (T.univ_power n b hb) ((T.mem_power _ _).mpr h)

theorem univ_pi {n : Nat} {A : T.V} {B : T.V → T.V} (hA : T.mem A (T.univ n)) (hB : ∀ x, T.mem x A → T.mem (B x) (T.univ n)) :
    T.mem (T.pi A B) (T.univ n) :=
  T.univ_sub (T.univ_power n _ (T.univ_lam hA (fun x hx => T.univ_union n _ (hB x hx)))) (fun f hf => ((T.mem_sep _ _ _).mp hf).1)

/-- A product of propositions is a proposition, over any domain. -/
theorem pi_prop {A : T.V} {B : T.V → T.V} (hB : ∀ x, T.mem x A → T.mem (B x) (T.sort 0)) : T.mem (T.pi A B) (T.sort 0) := by
  refine (T.mem_power _ _).mpr (fun f hf => (T.mem_single _ _).mpr ?_)
  obtain ⟨F, hF, e⟩ := (T.mem_pi _ _ _).mp hf
  rw [e]
  apply T.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hx, hy, _⟩ := (T.mem_lam _ _ _).mp hp
    rw [T.proof_eq (hB x hx) (hF x hx)] at hy
    exact (T.mem_empty _ hy).elim
  · intro hp
    exact (T.mem_empty _ hp).elim

/-- The level of a product (DESIGN.md §3). -/
def imax (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.max n (m + 1)

theorem pi_sort {n m : Nat} {A : T.V} {B : T.V → T.V} (hA : T.mem A (T.sort n)) (hB : ∀ x, T.mem x A → T.mem (B x) (T.sort m)) :
    T.mem (T.pi A B) (T.sort (imax n m)) := by
  cases m with
  | zero => exact T.pi_prop hB
  | succ k =>
    have h2 : k + 1 ≤ Nat.max n (k + 1) := Nat.le_max_right _ _
    have h1 : n ≤ Nat.max n (k + 1) := Nat.le_max_left _ _
    show T.mem _ (T.sort (Nat.max n (k + 1)))
    obtain ⟨i, e⟩ : ∃ i, Nat.max n (k + 1) = i + 1 := ⟨Nat.max n (k + 1) - 1, by omega⟩
    rw [e] at h1 h2 ⊢
    exact T.univ_pi (T.sort_univ hA h1) (fun x hx => T.sort_univ (hB x hx) h2)

/-- The false proposition has no proof. -/
theorem false_prop : T.mem T.empty (T.sort 0) := (T.mem_power _ _).mpr (fun y hy => (T.mem_empty y hy).elim)

end SetTheory

end Selfcheck.Model
