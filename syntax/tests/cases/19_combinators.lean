def safeDiv (a b : Nat) : Option Nat :=
  if b = 0 then none else some (a / b)

def chain (a b c : Nat) : Option Nat :=
  safeDiv a b >>= fun x => safeDiv x c

def mapped (o : Option Nat) : Option Nat := (· + 1) <$> o

def applied (f : Option (Nat → Nat)) (o : Option Nat) : Option Nat := f <*> o

def orElse (a b : Option Nat) : Option Nat := a <|> b

def seqThen (a b : Option Nat) : Option Nat := a >> b

def composeAll (fs : List (Nat → Nat)) : Nat → Nat := fs.foldr (· ∘ ·) id

def except (n : Nat) : Except String Nat :=
  if n > 10 then Except.error "too big" else Except.ok n

def appendStr (a b : String) : String := a ++ " " ++ b

def consAll (x : Nat) (xs : List Nat) : List Nat := x :: x :: xs

def setOps (s t : List Nat) (x : Nat) : Prop := x ∈ s ∧ x ∉ t

def divides (a b : Nat) : Prop := a ∣ b
