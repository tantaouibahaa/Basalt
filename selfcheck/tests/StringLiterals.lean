/-!
String literals (DESIGN.md §9b) for the reference checker, on
declarations in the formal syntax: the prerequisites of
`nat_accel_big.export` (`Nat`, `Bool`, `Eq`, the Nat operations;
`StrBase`, converted by the test), then `List`, `Nat.isValidChar`, `Char`
and `String` with the kernel's shapes (`Selfcheck.StrRef`).
-/

namespace StringLiterals

open Selfcheck

def noThm : List Decl → List Decl
  | .nil => .nil
  | .cons (.thm _ _ _ _) ds => noThm ds
  | .cons d ds => .cons d (noThm ds)

def base : List Decl := noThm StrBase.decls

def one : Level := .succ .zero
def strT : Expr := .const WK.string .nil
def eqS (a b : Expr) : Expr := Expr.apps (.const WK.eq (.cons one .nil)) [strT, a, b]
def reflS (a : Expr) : Expr := Expr.apps (.const WK.eqRefl (.cons one .nil)) [strT, a]
def listC : Expr := .app (.const WK.list (.cons .zero .nil)) (.const WK.char .nil)
def eqL (a b : Expr) : Expr := Expr.apps (.const WK.eq (.cons one .nil)) [listC, a, b]
def reflL (a : Expr) : Expr := Expr.apps (.const WK.eqRefl (.cons one .nil)) [listC, a]

/-- `List`, `Nat.isValidChar`, `Char`, `String` (recursors numbered 41–43). -/
def strDecls : List Decl := [
  .ind 1 1 [IndType.mk WK.list StrRef.listType [(WK.listNil, StrRef.nilType), (WK.listCons, StrRef.consType)] 41],
  .defn WK.natIsValidChar 0 StrRef.validType StrRef.validRef,
  .ind 0 0 [IndType.mk WK.char (StrRef.ty .zero) [(WK.charMk, StrRef.charMkType)] 42],
  .ind 0 0 [IndType.mk WK.string (StrRef.ty .zero) [(WK.stringMk, StrRef.stringMkType)] 43]]

/-- `"hi"` is its expansion, equal to itself through it, its `String.data`
is the list of characters, and the largest code point is a character. -/
def good : List Decl := base ++ strDecls ++ [
  .thm 44 0 (eqS (.str [104, 105]) (strExpand [104, 105])) (reflS (.str [104, 105])),
  .thm 45 0 (eqS (.str [104, 105]) (.str [104, 105])) (reflS (strExpand [104, 105])),
  .thm 46 0 (eqL (.proj WK.string 0 (.str [104, 105])) (charList [104, 105])) (reflL (charList [104, 105])),
  .thm 47 0 (eqS (.str [1114111]) (.str [1114111])) (reflS (.str [1114111]))]

/-- `"hi" = "hj"` is rejected. -/
def bad : List Decl := base ++ strDecls ++ [
  .thm 44 0 (eqS (.str [104, 105]) (.str [104, 106])) (reflS (.str [104, 105]))]

/-- A surrogate code point is not a character. -/
def surrogate : List Decl := base ++ strDecls ++ [
  .thm 44 0 (eqS (.str [55296]) (.str [55296])) (reflS (.str [55296]))]

/-- Without `String` and the rest, a literal has no type. -/
def missing : List Decl := base ++ [
  .thm 44 0 (eqS (.str [104]) (.str [104])) (reflS (.str [104]))]

theorem good_ok : accepts 1000000 .nil good = true := by decide
theorem good_valid : Replays .nil good (Option.getD (checkDecls 1000000 .nil good) .nil) :=
  checkDecls_valid good_ok
theorem bad_rejected : firstReject 1000000 .nil bad 0 = .some (List.length base + 4) := by decide
theorem surrogate_rejected : firstReject 1000000 .nil surrogate 0 = .some (List.length base + 4) := by decide
theorem missing_rejected : firstReject 1000000 .nil missing 0 = .some (List.length base) := by decide

end StringLiterals
