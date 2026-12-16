/-! `for`, `break` and `continue` in `do` blocks, over lists and ranges, with
`let mut` updates and early `return` (compiled through `ForIn.forIn` and
`ForInStep`, as in Lean). -/

def sumTo (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    s := s + i
  return s

example : sumTo 5 = 10 := rfl

def f : Nat := Id.run do
  let mut s := 0
  for i in [0:10] do
    if i == 3 then continue
    if i == 7 then break
    s := s + i
  return s

example : f = 18 := rfl

def g (xs : List Nat) : Option Nat := do
  let mut acc := 0
  for x in xs do
    if x == 5 then return 100
    acc := acc + x
  return acc

example : g [1, 2, 3] = .some 6 := rfl
example : g [1, 5, 3] = .some 100 := rfl

def two (xs : List Nat) : Nat × Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for x in xs do
    a := a + x
    b := b * x
  return (a, b)

example : two [2, 3, 4] = (9, 24) := rfl

def nested : Nat := Id.run do
  let mut c := 0
  for i in [1:4] do
    for j in [0:i] do
      if j == 2 then break
      c := c + 1
  return c

example : nested = 5 := rfl

def nestedRet : Nat := Id.run do
  for i in [0:5] do
    for j in [0:5] do
      if i * j == 6 then return i * 10 + j
  return 0

example : nestedRet = 23 := rfl

def evens : List Nat := Id.run do
  let mut out := []
  for i in [0:10:2] do
    out := out ++ [i]
  return out

example : evens = [0, 2, 4, 6, 8] := rfl

def noMut (xs : List Nat) : Option Unit := do
  for x in xs do
    if x == 0 then Option.none
  pure ()

example : noMut [1, 0] = .none := rfl
example : noMut [1, 2] = .some () := rfl

def pairs : Nat := Id.run do
  let mut s := 0
  for (a, b) in [(1, 2), (3, 4)] do
    s := s + a * b
  return s

example : pairs = 14 := rfl

def upTo : Nat := Id.run do
  let mut s := 0
  for i in [:4] do
    s := s + i
  return s
example : upTo = 6 := rfl

-- A loop as the last element of a block of type `m PUnit`.
def check (xs : List Nat) : Option Unit := do
  for x in xs do
    unless x < 10 do Option.none

example : check [1, 2] = .some () := rfl
example : check [1, 20] = .none := rfl

-- `continue` and `break` inside `match` alternatives.
def firstSome (xs : List (Option Nat)) : Nat := Id.run do
  let mut r := 0
  for o in xs do
    match o with
    | .none => continue
    | .some v =>
      r := v
      break
  return r

example : firstSome [.none, .some 4, .some 5] = 4 := rfl

-- Properties of loops, by evaluation and by `decide`.
theorem sumTo_ten : sumTo 10 = 45 := by decide
