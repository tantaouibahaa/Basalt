-- `do` notation for `Id` and `Option`: `let`, `←`, `return`, `if`,
-- `if let`, `unless`, `match`, `let mut`, `(← e)` and sequencing.

def addThree : Id Nat := do
  let x := 1
  let y ← pure 2
  return x + y

example : Id.run addThree = 3 := rfl

-- Early return from inside an `if`.
def safeSub (a b : Nat) : Option Nat := do
  if a < b then
    Option.none
  else
    return a - b

example : safeSub 5 3 = Option.some 2 := rfl
example : safeSub 3 5 = Option.none := rfl

def classify (n : Nat) : Id String := do
  if n = 0 then return "zero"
  if n < 10 then return "small"
  return "big"

example : Id.run (classify 0) = "zero" := rfl
example : Id.run (classify 4) = "small" := rfl
example : Id.run (classify 40) = "big" := rfl

-- Failure propagates through `←`.
def addOpts (a b : Option Nat) : Option Nat := do
  let x ← a
  let y ← b
  pure (x + y)

example : addOpts (Option.some 1) (Option.some 2) = Option.some 3 := rfl
example : addOpts Option.none (Option.some 2) = Option.none := rfl

-- Nested actions are lifted before their element.
def sumHeads (xs ys : List Nat) : Option Nat := do
  return (← xs.head?) + (← ys.head?)

example : sumHeads [1, 2] [10] = Option.some 11 := rfl
example : sumHeads [] [10] = Option.none := rfl

-- Mutable variables, updated in branches and seen after them.
def collatzStep (n : Nat) : Id Nat := do
  let mut m := n
  if m % 2 = 0 then
    m := m / 2
  else
    m := 3 * m + 1
  m := m + 0
  return m

example : Id.run (collatzStep 6) = 3 := rfl
example : Id.run (collatzStep 7) = 22 := rfl

def countSome (a b : Option Nat) : Id Nat := do
  let mut k := 0
  if let Option.some _ := a then
    k := k + 1
  if let Option.some _ := b then
    k := k + 1
  return k

example : Id.run (countSome (Option.some 1) Option.none) = 1 := rfl
example : Id.run (countSome (Option.some 1) (Option.some 2)) = 2 := rfl

-- Patterns in `let … ←`, `match`, `unless`.
def swapPair (p : Option (Nat × Nat)) : Option (Nat × Nat) := do
  let (a, b) ← p
  return (b, a)

example : swapPair (Option.some (1, 2)) = Option.some (2, 1) := rfl

def describe (xs : List Nat) : Id Nat := do
  unless xs.length > 0 do
    return 0
  match xs with
  | [] => return 1
  | x :: _ => return x + 100

example : Id.run (describe []) = 0 := rfl
example : Id.run (describe [5, 6]) = 105 := rfl

-- `bind` and `>>=` directly.
example : (Option.some 3 >>= fun x => Option.some (x + 1)) = Option.some 4 := rfl
example : Id.run (bind (pure 3) fun x => pure (x * 2)) = 6 := rfl

-- A proof about a `do` program, by structural recursion.
def find? (p : Nat → Bool) : List Nat → Option Nat
  | [] => Option.none
  | x :: xs => do
    if p x then return x
    find? p xs

theorem find?_nil (p : Nat → Bool) : find? p [] = Option.none := rfl

example : find? (fun n => Nat.beq n 3) [1, 2, 3, 4] = Option.some 3 := rfl
