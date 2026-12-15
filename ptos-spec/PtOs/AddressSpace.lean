/-!
# The abstract state of pt-os's memory management

`Sys` is the abstract state: the live address spaces (`AddressSpace`,
`src/arch/mmu.rs:369-373`, plus the table contents it owns), a ghost
frame-ownership map, the ASID allocator's bitmap (`Asids.used`,
`mmu.rs:276-282`) and the kernel's tables. The operations mirror the Rust
code; frames and ASIDs handed out by the allocators are arguments, and
the allocators' guarantees (a free frame, an unused ASID in 1..255) are
the operations' preconditions (`ptos-spec/ASSUMPTIONS.md`, items 2-3).
The frame allocator's guarantee is proved of its Rust code
(`PtOs.FrameRuns`: `createPre_of_allocs`, `allocL3Pre_of_alloc`,
`mapLeafPre_of_alloc`).

| operation | Rust |
|---|---|
| `Sys.create` | `AddressSpace::new` (`mmu.rs:381-404`) |
| `Sys.allocL3` | the allocating branch of `AddressSpace::pte` (`mmu.rs:440-447`) |
| `Sys.mapLeaf` | the rest of `AddressSpace::map` (`mmu.rs:455-485`) |
| `Sys.unmap` | `AddressSpace::unmap` (`mmu.rs:489-504`) |
| `Sys.destroy` | `Drop for AddressSpace` (`mmu.rs:524-548`) and `asid_free` (`mmu.rs:302-311`) |

`map` is `allocL3` (when the L2 entry is invalid) followed by `mapLeaf`;
`sbrk` (`os/src/mm.rs:249-284`) and `map_region` (`mm.rs:138-155`) are
sequences of `map` and `unmap`.

Pages are indexed by their L2 and L3 index `(j, k)` in the user window:
the page at `USER_BASE + j * 2 MiB + k * 4 KiB`.
-/

import PtOs.Mem

namespace PtOs

open Arm64

/-! ## State -/

/-- Who owns a physical frame (a ghost map: the frame allocator only knows
free and used). -/
inductive Owner where
  | free
  /-- The kernel image (its code included), `BOOT_L1`, `BOOT_L2`, `BOOT_L3`,
  kernel heap and stacks. -/
  | kernel
  /-- The private L1 table of address space `p`. -/
  | l1 (p : Nat)
  /-- The private L2 table of `p`. -/
  | l2 (p : Nat)
  /-- The L3 table of `p` for L2 index `j`. -/
  | l3 (p j : Nat)
  /-- A page mapped into `p`. -/
  | user (p : Nat)

/-- Whether an owner is (a table or page of) address space `q`. -/
def Owner.belongs : Owner → Nat → Bool
  | .l1 p, q => decide (p = q)
  | .l2 p, q => decide (p = q)
  | .l3 p _, q => decide (p = q)
  | .user p, q => decide (p = q)
  | _, _ => false

theorem belongs_self_l1 (q : Nat) : (Owner.l1 q).belongs q = true := decide_eq_true rfl
theorem belongs_self_l2 (q : Nat) : (Owner.l2 q).belongs q = true := decide_eq_true rfl
theorem belongs_self_l3 (q j : Nat) : (Owner.l3 q j).belongs q = true := decide_eq_true rfl
theorem belongs_unique {o : Owner} {p q : Nat} (hp : o.belongs p = true) (hq : o.belongs q = true) : p = q := by
  cases o with
  | free => cases hp
  | kernel => cases hp
  | l1 r => exact (of_decide_eq_true hp).symm.trans (of_decide_eq_true hq)
  | l2 r => exact (of_decide_eq_true hp).symm.trans (of_decide_eq_true hq)
  | l3 r j => exact (of_decide_eq_true hp).symm.trans (of_decide_eq_true hq)
  | user r => exact (of_decide_eq_true hp).symm.trans (of_decide_eq_true hq)

theorem belongs_self_user (q : Nat) : (Owner.user q).belongs q = true := decide_eq_true rfl

/-- One address space: its ASID, the frames of its L1 and L2 tables, its
L3 tables by L2 index, and its pages by `(L2 index, L3 index)`. -/
structure Proc where
  asid : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat → Option Nat
  pages : Nat → Nat → Option (Nat × Perms)

structure Sys where
  K : KernelTables
  procs : Nat → Option Proc
  owner : Nat → Owner
  asidUsed : Nat → Bool

def upd {α : Type} (f : Nat → α) (a : Nat) (v : α) : Nat → α := fun x => if x = a then v else f x

def upd2 {α : Type} (f : Nat → Nat → α) (j k : Nat) (v : α) : Nat → Nat → α :=
  fun j' k' => if j' = j ∧ k' = k then v else f j' k'

theorem upd_eq {α : Type} (f : Nat → α) (a : Nat) (v : α) : upd f a v a = v := if_pos rfl

theorem upd_ne {α : Type} (f : Nat → α) {a x : Nat} (v : α) (h : x ≠ a) : upd f a v x = f x := if_neg h

theorem upd2_eq {α : Type} (f : Nat → Nat → α) (j k : Nat) (v : α) : upd2 f j k v j k = v := if_pos ⟨rfl, rfl⟩

theorem upd2_ne {α : Type} (f : Nat → Nat → α) {j k j' k' : Nat} (v : α) (h : ¬(j' = j ∧ k' = k)) :
    upd2 f j k v j' k' = f j' k' := if_neg h

/-! ## Invariants -/

structure ProcOk (σ : Sys) (p : Nat) (P : Proc) : Prop where
  asid_pos : 0 < P.asid
  asid_lt : P.asid < 256
  asid_used : σ.asidUsed P.asid = true
  l1_own : σ.owner P.l1 = .l1 p
  l2_own : σ.owner P.l2 = .l2 p
  l1_lt : P.l1 < 2 ^ 36
  l2_lt : P.l2 < 2 ^ 36
  l3_own : ∀ (j t : Nat), P.l3 j = .some t → σ.owner t = .l3 p j
  l3_idx : ∀ (j t : Nat), P.l3 j = .some t → j < 512
  l3_lt : ∀ (j t : Nat), P.l3 j = .some t → t < 2 ^ (36 : Nat)
  page_own : ∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → σ.owner f = .user p
  page_idx : ∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → j < 512 ∧ k < 512
  page_lt : ∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → f < 2 ^ (36 : Nat)
  page_tbl : ∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → ∃ t, P.l3 j = .some t
  /-- Each frame is mapped at most once (`map` always takes a fresh frame). -/
  page_inj : ∀ (j k j' k' f : Nat) (q q' : Perms), P.pages j k = .some (f, q) → P.pages j' k' = .some (f, q') →
    j' = j ∧ k' = k
  /-- W^X (`mmu.rs:456-458`). -/
  wx : ∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → (q.write && q.exec) = false

structure Inv (σ : Sys) : Prop where
  kernel : KernelOk σ.K
  kl1_own : σ.owner σ.K.l1f = .kernel
  kl2_own : σ.owner σ.K.l2f = .kernel
  kl3_own : σ.owner σ.K.l3f = .kernel
  /-- The kernel's code frames belong to the kernel: the frame allocator's
  pool starts past their 2 MiB block (`ASSUMPTIONS.md`, "Rust code vs. the
  model", item 2). -/
  text_own : ∀ f, σ.K.textLo ≤ f → f < σ.K.textHi → σ.owner f = .kernel
  procs : ∀ (p : Nat) (P : Proc), σ.procs p = .some P → ProcOk σ p P
  /-- ASIDs are unique among live address spaces. -/
  asid_inj : ∀ (p q : Nat) (P Q : Proc), σ.procs p = .some P → σ.procs q = .some Q → P.asid = Q.asid → p = q

/-! ## Consequences: disjointness -/

/-- Frames of different address spaces are disjoint. -/
theorem pages_disjoint {σ : Sys} (hi : Inv σ) {p q : Nat} {P Q : Proc} (hp : σ.procs p = .some P)
    (hq : σ.procs q = .some Q) {j k j' k' f : Nat} {r r' : Perms} (h1 : P.pages j k = .some (f, r))
    (h2 : Q.pages j' k' = .some (f, r')) : p = q := by
  have a := (hi.procs p P hp).page_own j k f r h1
  have b := (hi.procs q Q hq).page_own j' k' f r' h2
  rw [a] at b
  injection b

/-- Kernel frames (including `BOOT_L1`/`BOOT_L2`/`BOOT_L3`) and page-table frames are
never mapped into a user address space. -/
theorem kernel_not_mapped {σ : Sys} (hi : Inv σ) {p : Nat} {P : Proc} (hp : σ.procs p = .some P)
    {j k f : Nat} {r : Perms} (h : P.pages j k = .some (f, r)) (hk : σ.owner f = .kernel) : False := by
  have a := (hi.procs p P hp).page_own j k f r h
  rw [hk] at a
  cases a

/-! ## Helpers -/

theorem owner_ne {σ : Sys} {x y : Nat} {o o' : Owner} (hx : σ.owner x = o) (hy : σ.owner y = o')
    (h : o ≠ o') : x ≠ y := by
  intro e
  rw [e] at hx
  exact h (hx.symm.trans hy)

theorem free_ne_l1 (p : Nat) : Owner.free ≠ .l1 p := fun h => by cases h
theorem free_ne_l2 (p : Nat) : Owner.free ≠ .l2 p := fun h => by cases h
theorem free_ne_l3 (p j : Nat) : Owner.free ≠ .l3 p j := fun h => by cases h
theorem free_ne_user (p : Nat) : Owner.free ≠ .user p := fun h => by cases h
theorem free_ne_kernel : Owner.free ≠ .kernel := fun h => by cases h

/-- `ProcOk` for an address space the operation does not touch: the
owners of its frames and its ASID's bit are unchanged. -/
theorem ProcOk.mono {σ σ' : Sys} {q : Nat} {Q : Proc} (h : ProcOk σ q Q)
    (hown : ∀ x, (σ.owner x).belongs q = true → σ'.owner x = σ.owner x)
    (hasid : σ'.asidUsed Q.asid = σ.asidUsed Q.asid) : ProcOk σ' q Q := by
  have keep : ∀ (x : Nat) (o : Owner), σ.owner x = o → o.belongs q = true → σ'.owner x = o := by
    intro x o hx ho
    rw [← hx] at ho
    rw [hown x ho, hx]
  have au : σ'.asidUsed Q.asid = true := by rw [hasid]; exact h.asid_used
  exact { asid_pos := h.asid_pos, asid_lt := h.asid_lt, asid_used := au,
          l1_own := keep _ _ h.l1_own (belongs_self_l1 q), l2_own := keep _ _ h.l2_own (belongs_self_l2 q),
          l1_lt := h.l1_lt, l2_lt := h.l2_lt,
          l3_own := fun j t ht => keep _ _ (h.l3_own j t ht) (belongs_self_l3 q j), l3_idx := h.l3_idx,
          l3_lt := h.l3_lt,
          page_own := fun j k f r hf => keep _ _ (h.page_own j k f r hf) (belongs_self_user q), page_idx := h.page_idx,
          page_lt := h.page_lt, page_tbl := h.page_tbl, page_inj := h.page_inj, wx := h.wx }

/-! ## Creating an address space (`AddressSpace::new`) -/

def Proc.empty (a l1 l2 : Nat) : Proc := ⟨a, l1, l2, fun _ => .none, fun _ _ => .none⟩

def Sys.create (σ : Sys) (p a l1 l2 : Nat) : Sys :=
  { σ with procs := upd σ.procs p (.some (Proc.empty a l1 l2)),
           owner := upd (upd σ.owner l1 (.l1 p)) l2 (.l2 p),
           asidUsed := upd σ.asidUsed a true }

/-- What `asid_alloc` (`mmu.rs:284-300`) and two `alloc_frame` calls
(`src/mem/frame.rs:115-140`) guarantee. -/
structure CreatePre (σ : Sys) (p a l1 l2 : Nat) : Prop where
  fresh : σ.procs p = .none
  asid_pos : 0 < a
  asid_lt : a < 256
  asid_free : σ.asidUsed a = false
  l1_free : σ.owner l1 = .free
  l2_free : σ.owner l2 = .free
  l12 : l1 ≠ l2
  l1_lt : l1 < 2 ^ 36
  l2_lt : l2 < 2 ^ 36

theorem create_owner_old {σ : Sys} {p a l1 l2 x : Nat} (pre : CreatePre σ p a l1 l2) (hx : σ.owner x ≠ .free) :
    (σ.create p a l1 l2).owner x = σ.owner x := by
  have h1 : x ≠ l1 := fun e => hx (by rw [e]; exact pre.l1_free)
  have h2 : x ≠ l2 := fun e => hx (by rw [e]; exact pre.l2_free)
  show upd (upd σ.owner l1 (.l1 p)) l2 (.l2 p) x = σ.owner x
  rw [upd_ne _ _ h2, upd_ne _ _ h1]

theorem pid_not_free {o : Owner} {q : Nat} (h : o.belongs q = true) : o ≠ .free := by
  intro e
  rw [e] at h
  cases h

theorem create_inv {σ : Sys} {p a l1 l2 : Nat} (hi : Inv σ) (pre : CreatePre σ p a l1 l2) :
    Inv (σ.create p a l1 l2) := by
  have hown := fun x (hx : σ.owner x ≠ .free) => create_owner_old pre hx
  refine ⟨hi.kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ.create p a l1 l2).owner σ.K.l1f = .kernel
    rw [hown σ.K.l1f (by rw [hi.kl1_own]; exact fun h => by cases h)]
    exact hi.kl1_own
  · show (σ.create p a l1 l2).owner σ.K.l2f = .kernel
    rw [hown σ.K.l2f (by rw [hi.kl2_own]; exact fun h => by cases h)]
    exact hi.kl2_own
  · show (σ.create p a l1 l2).owner σ.K.l3f = .kernel
    rw [hown σ.K.l3f (by rw [hi.kl3_own]; exact fun h => by cases h)]
    exact hi.kl3_own
  · intro x h1 h2
    show (σ.create p a l1 l2).owner x = .kernel
    rw [hown x (by rw [hi.text_own x h1 h2]; exact fun h => by cases h)]
    exact hi.text_own x h1 h2
  · intro q Q hq
    by_cases e : q = p
    · rw [e] at hq
      have hq' : upd σ.procs p (.some (Proc.empty a l1 l2)) p = .some Q := hq
      rw [upd_eq] at hq'
      injection hq' with hQ
      rw [← hQ, e]
      have hl1 : (σ.create p a l1 l2).owner l1 = .l1 p := by
        show upd (upd σ.owner l1 (.l1 p)) l2 (.l2 p) l1 = .l1 p
        rw [upd_ne _ _ pre.l12, upd_eq]
      have hl2 : (σ.create p a l1 l2).owner l2 = .l2 p := upd_eq _ _ _
      exact { asid_pos := pre.asid_pos, asid_lt := pre.asid_lt, asid_used := upd_eq _ _ _,
              l1_own := hl1, l2_own := hl2, l1_lt := pre.l1_lt, l2_lt := pre.l2_lt,
              l3_own := (fun _ _ h => by cases h), l3_idx := (fun _ _ h => by cases h),
              l3_lt := (fun _ _ h => by cases h), page_own := (fun _ _ _ _ h => by cases h),
              page_idx := (fun _ _ _ _ h => by cases h), page_lt := (fun _ _ _ _ h => by cases h),
              page_tbl := (fun _ _ _ _ h => by cases h), page_inj := (fun _ _ _ _ _ _ _ h => by cases h),
              wx := (fun _ _ _ _ h => by cases h) }
    · have hq' : σ.procs q = .some Q := by
        have : upd σ.procs p (.some (Proc.empty a l1 l2)) q = .some Q := hq
        rw [upd_ne _ _ e] at this
        exact this
      have ok := hi.procs q Q hq'
      apply ok.mono (fun x hx => hown x (pid_not_free hx))
      have hne : Q.asid ≠ a := by
        intro h
        have := ok.asid_used
        rw [h, pre.asid_free] at this
        cases this
      exact upd_ne _ _ hne
  · intro q q' Q Q' hq hq' hae
    have get : ∀ (r : Nat) (R : Proc), (σ.create p a l1 l2).procs r = .some R →
        (r = p ∧ R.asid = a) ∨ (r ≠ p ∧ σ.procs r = .some R) := by
      intro r R hr
      by_cases e : r = p
      · rw [e] at hr
        have hr' : upd σ.procs p (.some (Proc.empty a l1 l2)) p = .some R := hr
        rw [upd_eq] at hr'
        injection hr' with hR
        exact Or.inl ⟨e, by rw [← hR]; rfl⟩
      · have hr' : upd σ.procs p (.some (Proc.empty a l1 l2)) r = .some R := hr
        rw [upd_ne _ _ e] at hr'
        exact Or.inr ⟨e, hr'⟩
    have used : ∀ (r : Nat) (R : Proc), σ.procs r = .some R → R.asid ≠ a := by
      intro r R hr h
      have := (hi.procs r R hr).asid_used
      rw [h, pre.asid_free] at this
      cases this
    rcases get q Q hq with ⟨e1, a1⟩ | ⟨n1, h1⟩ <;> rcases get q' Q' hq' with ⟨e2, a2⟩ | ⟨n2, h2⟩
    · rw [e1, e2]
    · exact absurd (hae.symm.trans a1) (used q' Q' h2)
    · exact absurd (hae.trans a2) (used q Q h1)
    · exact hi.asid_inj q q' Q Q' h1 h2 hae

/-! ## Operations on one address space -/

/-- Replace address space `p` by `P'`, keeping every other one. -/
theorem procs_upd_cases {σ : Sys} {p : Nat} {P' : Proc} {procs' : Nat → Option Proc}
    (hdef : procs' = upd σ.procs p (.some P')) {q : Nat} {Q : Proc} (hq : procs' q = .some Q) :
    (q = p ∧ Q = P') ∨ (q ≠ p ∧ σ.procs q = .some Q) := by
  rw [hdef] at hq
  by_cases e : q = p
  · rw [e, upd_eq] at hq
    injection hq with hQ
    exact Or.inl ⟨e, hQ.symm⟩
  · rw [upd_ne _ _ e] at hq
    exact Or.inr ⟨e, hq⟩

/-- ASID uniqueness survives replacing `P` by `P'` with the same ASID. -/
theorem asid_inj_upd {σ : Sys} (hi : Inv σ) {p : Nat} {P P' : Proc} (hp : σ.procs p = .some P)
    (ha : P'.asid = P.asid) :
    ∀ (q q' : Nat) (Q Q' : Proc), upd σ.procs p (.some P') q = .some Q → upd σ.procs p (.some P') q' = .some Q' →
      Q.asid = Q'.asid → q = q' := by
  intro q q' Q Q' hq hq' hae
  have get : ∀ (r : Nat) (R : Proc), upd σ.procs p (.some P') r = .some R → ∃ R0, σ.procs r = .some R0 ∧ R.asid = R0.asid := by
    intro r R hr
    rcases procs_upd_cases rfl hr with ⟨e, hR⟩ | ⟨_, h⟩
    · exact ⟨P, by rw [e]; exact hp, by rw [hR]; exact ha⟩
    · exact ⟨R, h, rfl⟩
  obtain ⟨R1, h1, a1⟩ := get q Q hq
  obtain ⟨R2, h2, a2⟩ := get q' Q' hq'
  exact hi.asid_inj q q' R1 R2 h1 h2 (a1.symm.trans (hae.trans a2))

/-! ### Allocating an L3 table (`AddressSpace::pte` with `alloc`) -/

def Proc.setL3 (P : Proc) (j t : Nat) : Proc := { P with l3 := upd P.l3 j (.some t) }

def Sys.allocL3 (σ : Sys) (p : Nat) (P : Proc) (j t : Nat) : Sys :=
  { σ with procs := upd σ.procs p (.some (P.setL3 j t)), owner := upd σ.owner t (.l3 p j) }

structure AllocL3Pre (σ : Sys) (p : Nat) (P : Proc) (j t : Nat) : Prop where
  live : σ.procs p = .some P
  none : P.l3 j = .none
  idx : j < 512
  free : σ.owner t = .free
  lt : t < 2 ^ 36

theorem allocL3_inv {σ : Sys} {p : Nat} {P : Proc} {j t : Nat} (hi : Inv σ) (pre : AllocL3Pre σ p P j t) :
    Inv (σ.allocL3 p P j t) := by
  have hown : ∀ x, σ.owner x ≠ .free → (σ.allocL3 p P j t).owner x = σ.owner x := by
    intro x hx
    have : x ≠ t := fun e => hx (by rw [e]; exact pre.free)
    exact upd_ne _ _ this
  have ok := hi.procs p P pre.live
  refine ⟨hi.kernel, ?_, ?_, ?_, ?_, ?_, asid_inj_upd hi pre.live (P' := P.setL3 j t) rfl⟩
  · exact (hown σ.K.l1f (by rw [hi.kl1_own]; exact fun h => by cases h)).trans hi.kl1_own
  · exact (hown σ.K.l2f (by rw [hi.kl2_own]; exact fun h => by cases h)).trans hi.kl2_own
  · exact (hown σ.K.l3f (by rw [hi.kl3_own]; exact fun h => by cases h)).trans hi.kl3_own
  · intro x h1 h2
    exact (hown x (by rw [hi.text_own x h1 h2]; exact fun h => by cases h)).trans (hi.text_own x h1 h2)
  · intro q Q hq
    rcases procs_upd_cases rfl hq with ⟨e, hQ⟩ | ⟨e, hq'⟩
    · rw [hQ, e]
      have l3case : ∀ (j' t' : Nat), (P.setL3 j t).l3 j' = .some t' → (j' = j ∧ t' = t) ∨ (j' ≠ j ∧ P.l3 j' = .some t') := by
        intro j' t' h
        by_cases ej : j' = j
        · have h' : upd P.l3 j (.some t) j' = .some t' := h
          rw [ej, upd_eq] at h'
          injection h' with h''
          exact Or.inl ⟨ej, h''.symm⟩
        · have h' : upd P.l3 j (.some t) j' = .some t' := h
          rw [upd_ne _ _ ej] at h'
          exact Or.inr ⟨ej, h'⟩
      refine ⟨ok.asid_pos, ok.asid_lt, ok.asid_used, ?_, ?_, ok.l1_lt, ok.l2_lt, ?_, ?_, ?_, ?_, ok.page_idx, ok.page_lt, ?_, ok.page_inj, ok.wx⟩
      · exact (hown P.l1 (by rw [ok.l1_own]; exact fun h => by cases h)).trans ok.l1_own
      · exact (hown P.l2 (by rw [ok.l2_own]; exact fun h => by cases h)).trans ok.l2_own
      · intro j' t' h
        rcases l3case j' t' h with ⟨ej, et⟩ | ⟨_, h'⟩
        · rw [et, ej]
          exact upd_eq _ _ _
        · rw [hown _ (by rw [ok.l3_own j' t' h']; exact fun h => by cases h)]
          exact ok.l3_own j' t' h'
      · intro j' t' h
        rcases l3case j' t' h with ⟨ej, _⟩ | ⟨_, h'⟩
        · rw [ej]; exact pre.idx
        · exact ok.l3_idx j' t' h'
      · intro j' t' h
        rcases l3case j' t' h with ⟨_, et⟩ | ⟨_, h'⟩
        · rw [et]; exact pre.lt
        · exact ok.l3_lt j' t' h'
      · intro j' k f r h
        rw [hown _ (by rw [ok.page_own j' k f r h]; exact fun h => by cases h)]
        exact ok.page_own j' k f r h
      · intro j' k f r h
        obtain ⟨t', ht'⟩ := ok.page_tbl j' k f r h
        by_cases ej : j' = j
        · exact ⟨t, by show upd P.l3 j (.some t) j' = _; rw [ej, upd_eq]⟩
        · exact ⟨t', by show upd P.l3 j (.some t) j' = _; rw [upd_ne _ _ ej]; exact ht'⟩
    · apply (hi.procs q Q hq').mono (fun x hx => hown x (pid_not_free hx)) rfl

/-! ### Mapping a page (the rest of `AddressSpace::map`) -/

def Proc.setPage (P : Proc) (j k : Nat) (v : Option (Nat × Perms)) : Proc := { P with pages := upd2 P.pages j k v }

def Sys.mapLeaf (σ : Sys) (p : Nat) (P : Proc) (j k f : Nat) (r : Perms) : Sys :=
  { σ with procs := upd σ.procs p (.some (P.setPage j k (.some (f, r)))), owner := upd σ.owner f (.user p) }

structure MapLeafPre (σ : Sys) (p : Nat) (P : Proc) (j k f : Nat) (r : Perms) : Prop where
  live : σ.procs p = .some P
  tbl : ∃ t, P.l3 j = .some t
  /-- `AlreadyMapped` otherwise (`mmu.rs:464-466`). -/
  none : P.pages j k = .none
  jidx : j < 512
  kidx : k < 512
  free : σ.owner f = .free
  lt : f < 2 ^ 36
  /-- `WriteExec` otherwise (`mmu.rs:456-458`). -/
  wx : (r.write && r.exec) = false

theorem mapLeaf_inv {σ : Sys} {p : Nat} {P : Proc} {j k f : Nat} {r : Perms} (hi : Inv σ)
    (pre : MapLeafPre σ p P j k f r) : Inv (σ.mapLeaf p P j k f r) := by
  have hown : ∀ x, σ.owner x ≠ .free → (σ.mapLeaf p P j k f r).owner x = σ.owner x := by
    intro x hx
    have : x ≠ f := fun e => hx (by rw [e]; exact pre.free)
    exact upd_ne _ _ this
  have ok := hi.procs p P pre.live
  refine ⟨hi.kernel, ?_, ?_, ?_, ?_, ?_, asid_inj_upd hi pre.live (P' := P.setPage j k (.some (f, r))) rfl⟩
  · exact (hown σ.K.l1f (by rw [hi.kl1_own]; exact fun h => by cases h)).trans hi.kl1_own
  · exact (hown σ.K.l2f (by rw [hi.kl2_own]; exact fun h => by cases h)).trans hi.kl2_own
  · exact (hown σ.K.l3f (by rw [hi.kl3_own]; exact fun h => by cases h)).trans hi.kl3_own
  · intro x h1 h2
    exact (hown x (by rw [hi.text_own x h1 h2]; exact fun h => by cases h)).trans (hi.text_own x h1 h2)
  · intro q Q hq
    rcases procs_upd_cases rfl hq with ⟨e, hQ⟩ | ⟨e, hq'⟩
    · rw [hQ, e]
      have pcase : ∀ (j' k' f' : Nat) (r' : Perms), (P.setPage j k (.some (f, r))).pages j' k' = .some (f', r') →
          (j' = j ∧ k' = k ∧ f' = f ∧ r' = r) ∨ (¬(j' = j ∧ k' = k) ∧ P.pages j' k' = .some (f', r')) := by
        intro j' k' f' r' h
        by_cases ej : j' = j ∧ k' = k
        · have h' : upd2 P.pages j k (.some (f, r)) j' k' = .some (f', r') := h
          rw [ej.1, ej.2, upd2_eq] at h'
          injection h' with h''
          injection h'' with h1 h2
          exact Or.inl ⟨ej.1, ej.2, h1.symm, h2.symm⟩
        · have h' : upd2 P.pages j k (.some (f, r)) j' k' = .some (f', r') := h
          rw [upd2_ne _ _ ej] at h'
          exact Or.inr ⟨ej, h'⟩
      have notf : ∀ (j' k' f' : Nat) (r' : Perms), P.pages j' k' = .some (f', r') → f' ≠ f := by
        intro j' k' f' r' h ef
        have := ok.page_own j' k' f' r' h
        rw [ef, pre.free] at this
        cases this
      refine ⟨ok.asid_pos, ok.asid_lt, ok.asid_used, ?_, ?_, ok.l1_lt, ok.l2_lt, ?_, ok.l3_idx, ok.l3_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hown P.l1 (by rw [ok.l1_own]; exact fun h => by cases h)).trans ok.l1_own
      · exact (hown P.l2 (by rw [ok.l2_own]; exact fun h => by cases h)).trans ok.l2_own
      · intro j' t' h
        rw [hown _ (by rw [ok.l3_own j' t' h]; exact fun h => by cases h)]
        exact ok.l3_own j' t' h
      · intro j' k' f' r' h
        rcases pcase j' k' f' r' h with ⟨_, _, ef, _⟩ | ⟨_, h'⟩
        · rw [ef]
          exact upd_eq _ _ _
        · rw [hown _ (by rw [ok.page_own j' k' f' r' h']; exact fun h => by cases h)]
          exact ok.page_own j' k' f' r' h'
      · intro j' k' f' r' h
        rcases pcase j' k' f' r' h with ⟨ej, ek, _, _⟩ | ⟨_, h'⟩
        · rw [ej, ek]; exact ⟨pre.jidx, pre.kidx⟩
        · exact ok.page_idx j' k' f' r' h'
      · intro j' k' f' r' h
        rcases pcase j' k' f' r' h with ⟨_, _, ef, _⟩ | ⟨_, h'⟩
        · rw [ef]; exact pre.lt
        · exact ok.page_lt j' k' f' r' h'
      · intro j' k' f' r' h
        rcases pcase j' k' f' r' h with ⟨ej, _, _, _⟩ | ⟨_, h'⟩
        · rw [ej]; exact pre.tbl
        · exact ok.page_tbl j' k' f' r' h'
      · intro j1 k1 j2 k2 f' r1 r2 h1 h2
        rcases pcase j1 k1 f' r1 h1 with ⟨ej1, ek1, ef1, _⟩ | ⟨_, h1'⟩ <;>
          rcases pcase j2 k2 f' r2 h2 with ⟨ej2, ek2, ef2, _⟩ | ⟨_, h2'⟩
        · rw [ej1, ek1, ej2, ek2]; exact ⟨rfl, rfl⟩
        · exact absurd ef1 (notf j2 k2 f' r2 h2')
        · exact absurd ef2 (notf j1 k1 f' r1 h1')
        · exact ok.page_inj j1 k1 j2 k2 f' r1 r2 h1' h2'
      · intro j' k' f' r' h
        rcases pcase j' k' f' r' h with ⟨_, _, _, er⟩ | ⟨_, h'⟩
        · rw [er]; exact pre.wx
        · exact ok.wx j' k' f' r' h' 
    · apply (hi.procs q Q hq').mono (fun x hx => hown x (pid_not_free hx)) rfl

/-! ### Unmapping a page (`AddressSpace::unmap`) -/

def Sys.unmap (σ : Sys) (p : Nat) (P : Proc) (j k f : Nat) : Sys :=
  { σ with procs := upd σ.procs p (.some (P.setPage j k .none)), owner := upd σ.owner f .free }

structure UnmapPre (σ : Sys) (p : Nat) (P : Proc) (j k f : Nat) (r : Perms) : Prop where
  live : σ.procs p = .some P
  mapped : P.pages j k = .some (f, r)

theorem unmap_inv {σ : Sys} {p : Nat} {P : Proc} {j k f : Nat} {r : Perms} (hi : Inv σ)
    (pre : UnmapPre σ p P j k f r) : Inv (σ.unmap p P j k f) := by
  have ok := hi.procs p P pre.live
  have hfo := ok.page_own j k f r pre.mapped
  have hown : ∀ x, x ≠ f → (σ.unmap p P j k f).owner x = σ.owner x := fun x hx => upd_ne _ _ hx
  refine ⟨hi.kernel, ?_, ?_, ?_, ?_, ?_, asid_inj_upd hi pre.live (P' := P.setPage j k .none) rfl⟩
  · exact (hown σ.K.l1f (owner_ne hi.kl1_own hfo (fun h => by cases h))).trans hi.kl1_own
  · exact (hown σ.K.l2f (owner_ne hi.kl2_own hfo (fun h => by cases h))).trans hi.kl2_own
  · exact (hown σ.K.l3f (owner_ne hi.kl3_own hfo (fun h => by cases h))).trans hi.kl3_own
  · intro x h1 h2
    exact (hown x (owner_ne (hi.text_own x h1 h2) hfo (fun h => by cases h))).trans (hi.text_own x h1 h2)
  · intro q Q hq
    rcases procs_upd_cases rfl hq with ⟨e, hQ⟩ | ⟨e, hq'⟩
    · rw [hQ, e]
      have pcase : ∀ (j' k' f' : Nat) (r' : Perms), (P.setPage j k .none).pages j' k' = .some (f', r') →
          ¬(j' = j ∧ k' = k) ∧ P.pages j' k' = .some (f', r') := by
        intro j' k' f' r' h
        by_cases ej : j' = j ∧ k' = k
        · have h' : upd2 P.pages j k .none j' k' = .some (f', r') := h
          rw [ej.1, ej.2, upd2_eq] at h'
          cases h'
        · have h' : upd2 P.pages j k .none j' k' = .some (f', r') := h
          rw [upd2_ne _ _ ej] at h'
          exact ⟨ej, h'⟩
      refine ⟨ok.asid_pos, ok.asid_lt, ok.asid_used, ?_, ?_, ok.l1_lt, ok.l2_lt, ?_, ok.l3_idx, ok.l3_lt, ?_, fun j' k' f' r' h => ok.page_idx j' k' f' r' (pcase j' k' f' r' h).2, fun j' k' f' r' h => ok.page_lt j' k' f' r' (pcase j' k' f' r' h).2, fun j' k' f' r' h => ok.page_tbl j' k' f' r' (pcase j' k' f' r' h).2, fun j1 k1 j2 k2 f' r1 r2 h1 h2 => ok.page_inj j1 k1 j2 k2 f' r1 r2 (pcase j1 k1 f' r1 h1).2 (pcase j2 k2 f' r2 h2).2, fun j' k' f' r' h => ok.wx j' k' f' r' (pcase j' k' f' r' h).2⟩
      · exact (hown P.l1 (owner_ne ok.l1_own hfo (fun h => by cases h))).trans ok.l1_own
      · exact (hown P.l2 (owner_ne ok.l2_own hfo (fun h => by cases h))).trans ok.l2_own
      · intro j' t' h
        rw [hown _ (owner_ne (ok.l3_own j' t' h) hfo (fun h => by cases h))]
        exact ok.l3_own j' t' h
      · intro j' k' f' r' h
        obtain ⟨ne, h'⟩ := pcase j' k' f' r' h
        have hf : f' ≠ f := by
          intro ef
          rw [ef] at h'
          exact ne (ok.page_inj j k j' k' f r r' pre.mapped h')
        rw [hown _ hf]
        exact ok.page_own j' k' f' r' h'
    · refine (hi.procs q Q hq').mono (σ' := σ.unmap p P j k f) ?_ rfl
      intro x hx
      apply hown
      intro ex
      rw [ex, hfo] at hx
      exact e (belongs_unique (belongs_self_user p) hx).symm

/-! ### Destroying an address space (`Drop for AddressSpace`)

`Drop` frees every frame of the address space and then the ASID
(`asid_free`, which flushes the ASID first). The two are separate steps
here: between them the ASID stays allocated but belongs to no live
address space. -/

def Sys.destroy (σ : Sys) (p : Nat) : Sys :=
  { σ with procs := upd σ.procs p .none,
           owner := fun x => if (σ.owner x).belongs p = true then .free else σ.owner x }

def Sys.freeAsid (σ : Sys) (a : Nat) : Sys := { σ with asidUsed := upd σ.asidUsed a false }

theorem destroy_inv {σ : Sys} {p : Nat} (hi : Inv σ) :
    Inv (σ.destroy p) := by
  have hown : ∀ x, ¬(σ.owner x).belongs p = true → (σ.destroy p).owner x = σ.owner x := fun x hx => if_neg hx
  have live : ∀ (q : Nat) (Q : Proc), (σ.destroy p).procs q = .some Q → q ≠ p ∧ σ.procs q = .some Q := by
    intro q Q hq
    by_cases e : q = p
    · have h : upd σ.procs p .none q = .some Q := hq
      rw [e, upd_eq] at h
      cases h
    · have h : upd σ.procs p .none q = .some Q := hq
      rw [upd_ne _ _ e] at h
      exact ⟨e, h⟩
  refine ⟨hi.kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hown σ.K.l1f (by rw [hi.kl1_own]; exact fun h => by cases h)).trans hi.kl1_own
  · exact (hown σ.K.l2f (by rw [hi.kl2_own]; exact fun h => by cases h)).trans hi.kl2_own
  · exact (hown σ.K.l3f (by rw [hi.kl3_own]; exact fun h => by cases h)).trans hi.kl3_own
  · intro x h1 h2
    exact (hown x (by rw [hi.text_own x h1 h2]; exact fun h => by cases h)).trans (hi.text_own x h1 h2)
  · intro q Q hq
    obtain ⟨e, hq'⟩ := live q Q hq
    apply (hi.procs q Q hq').mono
    · intro x hx
      apply hown
      intro h
      exact e (belongs_unique hx h)
    · rfl
  · intro q q' Q Q' hq hq' hae
    exact hi.asid_inj q q' Q Q' (live q Q hq).2 (live q' Q' hq').2 hae

theorem freeAsid_inv {σ : Sys} {a : Nat} (hi : Inv σ) (hfree : ∀ (p : Nat) (P : Proc), σ.procs p = .some P → P.asid ≠ a) :
    Inv (σ.freeAsid a) := by
  refine ⟨hi.kernel, hi.kl1_own, hi.kl2_own, hi.kl3_own, hi.text_own, ?_, hi.asid_inj⟩
  intro q Q hq
  exact (hi.procs q Q hq).mono (σ' := σ.freeAsid a) (fun _ _ => rfl) (upd_ne _ _ (hfree q Q hq))

end PtOs
