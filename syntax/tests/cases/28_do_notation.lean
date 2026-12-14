/-! `do` notation: bind, let, mutable reassignment, return, nested actions,
and control flow with nested blocks. -/

def readTwo : IO Nat := do
  let a ← IO.getNat
  let b : Nat ← IO.getNat
  let s := a + b
  IO.println (toString s)
  return s

def oneLine : Option Nat := do let a ← some 1; let b ← some 2; return a + b

def sumList (xs : List Nat) : Id Nat := do
  let mut acc := 0
  for x in xs do
    if x > 100 then
      break
    acc := acc + x
  return acc

def classify (n : Nat) : IO String := do
  if n = 0 then
    return "zero"
  else if n < 10 then
    pure "small"
  else
    let big := "big"
    pure big

def guarded (n : Nat) : Id Nat := do
  if h : n > 0 then return n
  unless n == 0 do
    pure ()
  match n with
  | 0 => return 1
  | k + 1 => return k

def nestedAction (f : Nat → IO Nat) : IO Nat := do
  let x ← f (← f 0)
  let y ← (do
    let z ← f x
    pure (z + 1))
  pure (x + y)

def optionPat (o : Option (Nat × Nat)) : Id Nat := do
  if let some (a, b) := o then
    return a + b
  let (c, d) ← pure (1, 2)
  have h : c = c := rfl
  let rec loop : Nat → Nat
    | 0 => 0
    | n + 1 => loop n
  pure (loop (c + d))

def nestedBlocks (xs ys : List Nat) (o : Option Nat) : IO Unit := do
  match o with
  | some n => do
    IO.println n
    pure ()
  | none => pure ()
  if xs.isEmpty then do
    IO.println "empty"
  for x in xs do for y in ys do
    IO.println (x + y)
  let e : List Nat := ∅
  return

def pureLoop (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs.map (· * 2) do
    s := s + x
  unless s > 0 do
    s := 1
  return s
