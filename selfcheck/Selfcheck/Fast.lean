/-!
# Substitution that skips closed terms

`Expr.liftN` and `Expr.instN` walk the whole term, also the parts without
loose variables, which they return unchanged. Reading entry `i` of a table
of 512 numbers substitutes the rest of the table `i` times, so walking it
each time is quadratic. `liftF` and `instF` stop at closed subterms, as the
kernel does.

They are equal to the plain functions (`liftN_eq`, `instN_eq`). The checker
and its proofs use the plain ones; the extracted checker
(`extract/src/lib.rs`, `FAST`) runs these, because of the two theorems.
-/

import Selfcheck.Subst

namespace Selfcheck
namespace Expr

/-- `liftN`, without walking closed subterms. -/
def liftF (n : Nat) : Nat → Expr → Expr
  | k, bvar i => if i < k then bvar i else bvar (i + n)
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f a => if closedN 0 (app f a) = true then app f a else app (liftF n k f) (liftF n k a)
  | k, lam A b => if closedN 0 (lam A b) = true then lam A b else lam (liftF n k A) (liftF n (k + 1) b)
  | k, pi A b => if closedN 0 (pi A b) = true then pi A b else pi (liftF n k A) (liftF n (k + 1) b)
  | k, letE T v b =>
    if closedN 0 (letE T v b) = true then letE T v b
    else letE (liftF n k T) (liftF n k v) (liftF n (k + 1) b)
  | _, lit m => lit m
  | _, str t => str t
  | k, proj s i e => if closedN 0 (proj s i e) = true then proj s i e else proj s i (liftF n k e)

/-- `instN`, without walking closed subterms. -/
def instF (s : Expr) : Nat → Expr → Expr
  | k, bvar i => if i < k then bvar i else if i = k then liftF k 0 s else bvar (i - 1)
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f a => if closedN 0 (app f a) = true then app f a else app (instF s k f) (instF s k a)
  | k, lam A b => if closedN 0 (lam A b) = true then lam A b else lam (instF s k A) (instF s (k + 1) b)
  | k, pi A b => if closedN 0 (pi A b) = true then pi A b else pi (instF s k A) (instF s (k + 1) b)
  | k, letE T v b =>
    if closedN 0 (letE T v b) = true then letE T v b
    else letE (instF s k T) (instF s k v) (instF s (k + 1) b)
  | _, lit m => lit m
  | _, str t => str t
  | k, proj p i e => if closedN 0 (proj p i e) = true then proj p i e else proj p i (instF s k e)

/-- Skipping a closed term is right when the full walk returns it. -/
theorem skip_closed {e x y : Expr} (h : closedN 0 e = true → x = e) (hy : x = y) :
    x = if closedN 0 e = true then e else y := by
  by_cases hc : closedN 0 e = true
  · rw [if_pos hc]
    exact h hc
  · rw [if_neg hc]
    exact hy

theorem liftN_eq (n k : Nat) (e : Expr) : liftN n k e = liftF n k e := by
  revert k
  induction e with
  | bvar i => intro k; rfl
  | sort l => intro k; rfl
  | const c us => intro k; rfl
  | app f a ihf iha =>
    intro k
    exact skip_closed (fun h => liftN_closed n _ 0 k h (Nat.zero_le k))
      (show app (liftN n k f) (liftN n k a) = app (liftF n k f) (liftF n k a) by rw [ihf k, iha k])
  | lam A b ihA ihb =>
    intro k
    exact skip_closed (fun h => liftN_closed n _ 0 k h (Nat.zero_le k))
      (show lam (liftN n k A) (liftN n (k + 1) b) =
        lam (liftF n k A) (liftF n (k + 1) b) by rw [ihA k, ihb (k + 1)])
  | pi A b ihA ihb =>
    intro k
    exact skip_closed (fun h => liftN_closed n _ 0 k h (Nat.zero_le k))
      (show pi (liftN n k A) (liftN n (k + 1) b) =
        pi (liftF n k A) (liftF n (k + 1) b) by rw [ihA k, ihb (k + 1)])
  | letE T v b ihT ihv ihb =>
    intro k
    exact skip_closed (fun h => liftN_closed n _ 0 k h (Nat.zero_le k))
      (show letE (liftN n k T) (liftN n k v) (liftN n (k + 1) b) =
        letE (liftF n k T) (liftF n k v) (liftF n (k + 1) b) by rw [ihT k, ihv k, ihb (k + 1)])
  | lit m => intro k; rfl
  | str t => intro k; rfl
  | proj p i e ih =>
    intro k
    exact skip_closed (fun h => liftN_closed n _ 0 k h (Nat.zero_le k))
      (show proj p i (liftN n k e) = proj p i (liftF n k e) by rw [ih k])

theorem instN_eq (s : Expr) (k : Nat) (e : Expr) : instN s k e = instF s k e := by
  revert k
  induction e with
  | bvar i =>
    intro k
    show (if i < k then bvar i else if i = k then liftN k 0 s else bvar (i - 1)) = _
    rw [liftN_eq k 0 s]
    rfl
  | sort l => intro k; rfl
  | const c us => intro k; rfl
  | app f a ihf iha =>
    intro k
    exact skip_closed (fun h => instN_closed s _ 0 k h (Nat.zero_le k))
      (show app (instN s k f) (instN s k a) = app (instF s k f) (instF s k a) by rw [ihf k, iha k])
  | lam A b ihA ihb =>
    intro k
    exact skip_closed (fun h => instN_closed s _ 0 k h (Nat.zero_le k))
      (show lam (instN s k A) (instN s (k + 1) b) =
        lam (instF s k A) (instF s (k + 1) b) by rw [ihA k, ihb (k + 1)])
  | pi A b ihA ihb =>
    intro k
    exact skip_closed (fun h => instN_closed s _ 0 k h (Nat.zero_le k))
      (show pi (instN s k A) (instN s (k + 1) b) =
        pi (instF s k A) (instF s (k + 1) b) by rw [ihA k, ihb (k + 1)])
  | letE T v b ihT ihv ihb =>
    intro k
    exact skip_closed (fun h => instN_closed s _ 0 k h (Nat.zero_le k))
      (show letE (instN s k T) (instN s k v) (instN s (k + 1) b) =
        letE (instF s k T) (instF s k v) (instF s (k + 1) b) by rw [ihT k, ihv k, ihb (k + 1)])
  | lit m => intro k; rfl
  | str t => intro k; rfl
  | proj p i e ih =>
    intro k
    exact skip_closed (fun h => instN_closed s _ 0 k h (Nat.zero_le k))
      (show proj p i (instN s k e) = proj p i (instF s k e) by rw [ih k])

end Expr
end Selfcheck
