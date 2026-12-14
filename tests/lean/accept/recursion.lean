-- Pattern matching and structural recursion.

def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => ((fibPair n).2, (fibPair n).1 + (fibPair n).2)

def fib (n : Nat) : Nat := (fibPair n).1

example : fib 10 = 55 := rfl

def isZero : Nat → Bool
  | 0 => true
  | _ + 1 => false

def double : Nat → Nat
  | .zero => .zero
  | .succ n => .succ (.succ (double n))

example : double 21 = 42 := rfl

def ackStep : Nat → Nat → Nat
  | 0, m => m + 1
  | n + 1, 0 => n
  | n + 1, m + 1 => ackStep n m

def zipWith {α β γ : Type u} (f : α → β → γ) : List α → List β → List γ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => f a b :: zipWith f as bs

example : zipWith (· + ·) [1, 2, 3] [10, 20] = [11, 22] := rfl

def lastOr {α : Type u} (d : α) : List α → α
  | [] => d
  | a :: as => lastOr a as

example : lastOr 0 [1, 2, 3] = 3 := rfl

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

example : sum [1, 2, 3, 4] = 10 := rfl

def evenb : Nat → Bool
  | 0 => true
  | n + 1 => !(evenb n)

example : evenb 10 = true := rfl

def pairs : Nat × Nat → Nat
  | (a, b) => a + b

def optAdd : Option Nat → Option Nat → Option Nat
  | .some a, .some b => .some (a + b)
  | _, _ => .none

example : optAdd (.some 1) (.some 2) = .some 3 := rfl

def matchDemo (n : Nat) : Nat :=
  match n with
  | 0 => 100
  | k + 1 => k

def twoDiscr (a b : Nat) : Bool :=
  match a, b with
  | 0, 0 => true
  | _, _ => false
