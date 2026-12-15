-- `List.filter`, `take`, `drop`, `zipWith`/`zip`, `foldl`/`foldr`,
-- `reverse`, `any`/`all` and `find?` (Prelude), with Lean core's names.

open List

example : [1, 2, 3, 4].filter (fun n => Nat.ble 3 n) = [3, 4] := by decide
example : [1, 2, 3].take 2 = [1, 2] := rfl
example : [1, 2, 3].take 5 = [1, 2, 3] := rfl
example : [1, 2, 3].drop 1 = [2, 3] := rfl
example : List.zip [1, 2] ["a", "b", "c"] = [(1, "a"), (2, "b")] := rfl
example : List.zipWith (· * ·) [1, 2, 3] [4, 5, 6] = [4, 10, 18] := rfl
example : [1, 2, 3].foldr (fun a s => a :: s) [] = [1, 2, 3] := rfl
example : [1, 2, 3].foldl (fun s a => a :: s) [] = [3, 2, 1] := rfl
example : [1, 2, 3].reverse = [3, 2, 1] := rfl
example : [1, 2, 3].all (fun n => Nat.ble 1 n) = true := by decide
example : [1, 2, 3].any (fun n => Nat.beq n 2) = true := by decide
example : [1, 2, 3].find? (fun n => Nat.ble 2 n) = .some 2 := rfl
example : [1, 2, 3].find? (fun n => Nat.ble 5 n) = .none := rfl

-- The lemmas, by name and through `simp`.
theorem take_drop (n : Nat) (l : List Nat) : l.take n ++ l.drop n = l := take_append_drop n l

theorem len_take_drop (n : Nat) (l : List Nat) :
    (l.take n).length + (l.drop n).length = l.length := by
  rw [← length_append, take_append_drop]

theorem len_take (l : List Nat) : (l.take 2).length = Nat.min 2 l.length := by simp

theorem filter_app (p : Nat → Bool) (l l' : List Nat) :
    (l ++ l').filter p = l.filter p ++ l'.filter p := by simp

theorem filter_le (p : Nat → Bool) (l : List Nat) : (l.filter p).length ≤ l.length :=
  length_filter_le p l

theorem mem_filter_of (p : Nat → Bool) (x : Nat) (l : List Nat) (h : Mem x l) (hp : p x = true) :
    Mem x (l.filter p) := mem_filter.mpr ⟨h, hp⟩

theorem filter_true (l : List Nat) (h : Mem 3 (l.filter (fun n => Nat.beq n 3))) : Mem 3 l :=
  (mem_filter.mp h).1

theorem rev_rev (l : List Nat) : l.reverse.reverse = l := by simp

theorem rev_len (l : List Nat) : l.reverse.length = l.length := by simp

theorem rev_app (l l' : List Nat) : (l ++ l').reverse = l'.reverse ++ l.reverse := reverse_append l l'

theorem foldr_sum (l l' : List Nat) :
    (l ++ l').foldr (· + ·) 0 = l.foldr (· + ·) (l'.foldr (· + ·) 0) := by simp

theorem all_mem (p : Nat → Bool) (l : List Nat) (h : l.all p = true) (x : Nat) (hx : Mem x l) : p x = true :=
  all_eq_true.mp h x hx

theorem any_of_mem (p : Nat → Bool) (l : List Nat) (x : Nat) (hx : Mem x l) (hp : p x = true) : l.any p = true :=
  any_eq_true.mpr ⟨x, hx, hp⟩

theorem find_some (p : Nat → Bool) (l : List Nat) (a : Nat) (h : l.find? p = .some a) : p a = true ∧ Mem a l :=
  ⟨find?_some h, mem_of_find?_eq_some h⟩

theorem zip_len (l : List Nat) (l' : List Bool) : (List.zip l l').length = Nat.min l.length l'.length := by simp

theorem filter_cons_eq (p : Nat → Bool) (a : Nat) (l : List Nat) :
    (a :: l).filter p = if p a = true then a :: l.filter p else l.filter p := filter_cons a l p

theorem drop_len (n : Nat) (l : List Nat) : (l.drop n).length = l.length - n := by simp

theorem min_facts (n : Nat) : Nat.min n 0 = 0 ∧ Nat.min 0 n = 0 ∧ Nat.min n n = n :=
  ⟨Nat.min_zero n, Nat.zero_min n, Nat.min_eq_left (Nat.le_refl n)⟩
