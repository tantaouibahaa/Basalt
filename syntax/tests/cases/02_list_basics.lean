namespace MyList

universe u

variable {α : Type u}

def length : List α → Nat
  | [] => 0
  | _ :: xs => length xs + 1

def append : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: append xs ys

def reverse (xs : List α) : List α :=
  go xs []
where
  go : List α → List α → List α
    | [], acc => acc
    | x :: xs, acc => go xs (x :: acc)

theorem length_append (xs ys : List α) :
    length (append xs ys) = length xs + length ys := by
  induction xs with
  | nil => simp [append, length]
  | cons x xs ih =>
    simp [append, length, ih]
    omega

theorem append_nil (xs : List α) : append xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append, ih]

def map {β : Type u} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: map f xs

theorem map_id (xs : List α) : map id xs = xs := by
  induction xs <;> simp_all [map]

end MyList
