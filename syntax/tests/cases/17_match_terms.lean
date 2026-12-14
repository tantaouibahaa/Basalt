def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def classify (n : Nat) : String :=
  match n with
  | 0 => "zero"
  | 1 | 2 | 3 => "small"
  | _ => "large"

def zipWith' (f : α → β → γ) : List α → List β → List γ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => f a b :: zipWith' f as bs

def matchTwo (a b : Option Nat) : Nat :=
  match a, b with
  | some x, some y => x + y
  | some x, none => x
  | none, some y => y
  | none, none => 0

def matchHyp (n : Nat) : n = n :=
  match h : n with
  | 0 => rfl
  | k + 1 => rfl

def funMatch : Option Nat → Nat := fun
  | some n => n
  | none => 0

def nested (xs : List (Option Nat)) : Nat :=
  match xs with
  | [] => 0
  | x :: rest =>
    let v := match x with
      | some n => n
      | none => 0
    v + nested rest
