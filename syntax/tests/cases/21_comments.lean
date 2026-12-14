-- A file with many comments.

/- A block comment /- with a nested one -/ still in the outer comment -/

/-- Doc comment for `f`.
With several lines. -/
def f (n : Nat) : Nat := -- trailing comment
  n + 1 -- another

/-
  def notParsed : Nat := 0
-/

theorem f_pos (n : Nat) : 0 < f n := by
  -- unfold the definition
  unfold f
  /- the goal is now `0 < n + 1` -/
  omega -- done

inductive Shape where
  /-- A circle. -/
  | circle (r : Nat)
  /-- A rectangle. -/
  | rect (w h : Nat)

structure Config where
  /-- Verbosity level. -/
  verbose : Bool := false
  /-- Number of retries. -/
  retries : Nat := 3

/-! Module doc comments are trivia. -/

def g := 1 --no space after dashes
