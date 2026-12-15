/-!
# Counting an address space's pages

`AddressSpace::pages` (`src/arch/mmu.rs:372`) counts the user pages
mapped: `map` adds one (`mmu.rs:483`), `unmap` takes one away
(`mmu.rs:502`). `pageCount P.pages` is that number in the model: the
pages `(j, k)` with `j, k < 512` that are mapped. It is at most
`512 * 512 = 2^18`, so neither `self.pages += 1` nor `self.pages -= 1`
can overflow while the counter agrees with the model
(`PtOs.Mmu.Handle.pages`).
-/

import PtOs.AddressSpace

namespace PtOs

/-- `f 0 + … + f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- 1 for a mapped page, 0 for an unmapped one. -/
def present (o : Option (Nat × Perms)) : Nat :=
  match o with
  | .some _ => 1
  | .none => 0

/-- The number of pages mapped through L2 index `j`. -/
def rowCount (pages : Nat → Nat → Option (Nat × Perms)) (j : Nat) : Nat := sumTo (fun k => present (pages j k)) 512

/-- The number of pages mapped in the user window. -/
def pageCount (pages : Nat → Nat → Option (Nat × Perms)) : Nat := sumTo (fun j => rowCount pages j) 512

theorem sumTo_congr {f g : Nat → Nat} : ∀ (n : Nat), (∀ i, i < n → f i = g i) → sumTo f n = sumTo g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show sumTo f n + f n = sumTo g n + g n
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Changing one term `i < n` changes the sum by the difference. -/
theorem sumTo_upd {f g : Nat → Nat} {i : Nat} :
    ∀ (n : Nat), i < n → (∀ x, x < n → x ≠ i → g x = f x) → sumTo g n + f i = sumTo f n + g i := by
  intro n
  induction n with
  | zero => intro h; cases h
  | succ n ih =>
    intro hi h
    show sumTo g n + g n + f i = sumTo f n + f n + g i
    by_cases e : i = n
    · rw [e]
      rw [sumTo_congr (g := f) n (fun x hx => h x (by omega) (by omega))]
      omega
    · have := ih (by omega) (fun x hx hne => h x (by omega) hne)
      rw [h n (by omega) (fun e2 => e e2.symm)]
      omega

theorem sumTo_le {f : Nat → Nat} {b : Nat} : ∀ (n : Nat), (∀ i, i < n → f i ≤ b) → sumTo f n ≤ n * b := by
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro h
    show sumTo f n + f n ≤ (n + 1) * b
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    rw [Nat.succ_mul]
    omega

theorem sumTo_zero {f : Nat → Nat} : ∀ (n : Nat), (∀ i, i < n → f i = 0) → sumTo f n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show sumTo f n + f n = 0
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem present_le (o : Option (Nat × Perms)) : present o ≤ 1 := by
  cases o with
  | none => exact Nat.zero_le _
  | some v => exact Nat.le_refl _

theorem rowCount_le (pages : Nat → Nat → Option (Nat × Perms)) (j : Nat) : rowCount pages j ≤ 512 :=
  sumTo_le (f := fun k => present (pages j k)) (b := 1) 512 (fun k _ => present_le (pages j k))

/-- At most `2^18` pages. -/
theorem pageCount_le (pages : Nat → Nat → Option (Nat × Perms)) : pageCount pages ≤ 262144 := by
  have h := sumTo_le (f := fun j => rowCount pages j) (b := 512) 512 (fun j _ => rowCount_le pages j)
  exact h

theorem pageCount_empty : pageCount (fun _ _ => .none) = 0 :=
  sumTo_zero 512 (fun _ _ => sumTo_zero 512 (fun _ _ => rfl))

/-- Setting page `(j, k)` changes the count by the difference of the two
entries. -/
theorem pageCount_upd2 (pages : Nat → Nat → Option (Nat × Perms)) {j k : Nat} (hj : j < 512) (hk : k < 512)
    (v : Option (Nat × Perms)) :
    pageCount (upd2 pages j k v) + present (pages j k) = pageCount pages + present v := by
  have hrow : rowCount (upd2 pages j k v) j + present (pages j k) = rowCount pages j + present v := by
    have h := sumTo_upd (f := fun k' => present (pages j k')) (g := fun k' => present (upd2 pages j k v j k')) (i := k)
      512 hk (fun x _ hx => by
        show present (upd2 pages j k v j x) = present (pages j x)
        rw [upd2_ne _ _ (fun e => hx e.2)])
    have e : present (upd2 pages j k v j k) = present v := by rw [upd2_eq]
    rw [← e]
    exact h
  have h := sumTo_upd (f := fun j' => rowCount pages j') (g := fun j' => rowCount (upd2 pages j k v) j') (i := j)
    512 hj (fun x _ hx => sumTo_congr 512 (fun k' _ => by
      show present (upd2 pages j k v x k') = present (pages x k')
      rw [upd2_ne _ _ (fun e => hx e.1)]))
  have h' : pageCount (upd2 pages j k v) + rowCount pages j = pageCount pages + rowCount (upd2 pages j k v) j := h
  omega

end PtOs
