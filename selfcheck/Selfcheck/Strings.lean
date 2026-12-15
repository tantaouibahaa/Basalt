/-!
# String literals: the gate

DESIGN.md §9b: a string literal is typed (`: String`) and expanded only
once `Nat`, `Bool`, `Eq`, an accelerated `Nat.ble`, `List`,
`Nat.isValidChar`, `Char` and `String` exist with exactly the shapes
below (`kernel/src/string.rs`, `string_shape_ok`). The formal rules
(`HasType.str`, `IsDefEq.strLit`) treat a literal as an abbreviation of
its expansion; the reference checker types it as `String` under this gate
when every code point is a Unicode scalar value and it has checked that
the expansion has type `String` (that the gate alone implies this is not
proved).
-/

import Selfcheck.NatOps

namespace Selfcheck

namespace StrRef

def ty (u : Level) : Expr := .sort (.succ u)
def listOf (u : Level) (a : Expr) : Expr := .app (.const WK.list (.cons u .nil)) a

/-- `List.{u} : Type u → Type u`. -/
def listType : Expr := .pi (ty (.param 0)) (ty (.param 0))
/-- `List.nil.{u} : {α : Type u} → List α`. -/
def nilType : Expr := .pi (ty (.param 0)) (listOf (.param 0) (.bvar 0))
/-- `List.cons.{u} : {α : Type u} → α → List α → List α`. -/
def consType : Expr :=
  .pi (ty (.param 0)) (.pi (.bvar 0) (.pi (listOf (.param 0) (.bvar 1)) (listOf (.param 0) (.bvar 2))))
/-- `Nat.isValidChar : Nat → Prop`. -/
def validType : Expr := .pi NatRef.nat (.sort .zero)
/-- The body of `Nat.isValidChar` (DESIGN.md §9b): with the standard
`Bool.rec`, `n < 0xD800 ∨ (0xE000 ≤ n ∧ n < 0x110000)` as `true = …`. -/
def validInner (n : Expr) : Expr :=
  Expr.apps NatRef.boolRecC
    (.cons (.lam NatRef.bool NatRef.bool) (.cons NatRef.ff
      (.cons (NatRef.bin WK.natBle (NatRef.succ n) (.lit 1114112))
        (.cons (NatRef.bin WK.natBle (.lit 57344) n) .nil))))
def validOuter (n : Expr) : Expr :=
  Expr.apps NatRef.boolRecC
    (.cons (.lam NatRef.bool NatRef.bool) (.cons (validInner n)
      (.cons NatRef.tt (.cons (NatRef.bin WK.natBle (NatRef.succ n) (.lit 55296)) .nil))))
def validBody (n : Expr) : Expr :=
  Expr.apps (.const WK.eq (.cons NatRef.one .nil)) (.cons NatRef.bool (.cons (validOuter n) (.cons NatRef.tt .nil)))
def validRef : Expr := .lam NatRef.nat (validBody (.bvar 0))
/-- `Char.mk : (val : Nat) → Nat.isValidChar val → Char`. -/
def charMkType : Expr :=
  .pi NatRef.nat (.pi (.app (.const WK.natIsValidChar .nil) (.bvar 0)) (.const WK.char .nil))
/-- `String.mk : List.{0} Char → String`. -/
def stringMkType : Expr := .pi (listOf .zero (.const WK.char .nil)) (.const WK.string .nil)

end StrRef

/-- `I` is an inductive type alone in its block, with `L` universe
parameters, `np` parameters, no indices, type `T` and constructors `cs`. -/
def indIs (env : Env) (I L np : Nat) (T : Expr) (cs : List Nat) : Bool :=
  match Env.find env I with
  | .some ci =>
    Nat.beq ci.lparams L && Expr.beq ci.type T &&
      (match ci.kind with
       | .induct np' ni all cs' _ _ =>
         Nat.beq np' np && Nat.beq ni 0 && natsBeq all (.cons I .nil) && natsBeq cs' cs
       | _ => false)
  | .none => false

/-- `c` is a constructor of `I` with `L` universe parameters and type `T`. -/
def ctorIs (env : Env) (c I L : Nat) (T : Expr) : Bool :=
  match Env.find env c with
  | .some ci =>
    Nat.beq ci.lparams L && Expr.beq ci.type T &&
      (match ci.kind with
       | .ctor ind _ _ _ => Nat.beq ind I
       | _ => false)
  | .none => false

/-- `c` is a definition with no universe parameters, type `T` and value `v`. -/
def defIs (env : Env) (c : Nat) (T v : Expr) : Bool :=
  match Env.find env c with
  | .some ci =>
    Nat.beq ci.lparams 0 && Expr.beq ci.type T &&
      (match ci.kind with
       | .defn => true
       | _ => false) &&
      (match ci.value with
       | .some w => Expr.beq w v
       | .none => false)
  | .none => false

/-- String literals are available (DESIGN.md §9b, `string_shape_ok`). -/
def strOn (env : Env) : Bool :=
  natStd env && eqStd env && accelOn env .ble &&
    indIs env WK.list 1 1 StrRef.listType (.cons WK.listNil (.cons WK.listCons .nil)) &&
    ctorIs env WK.listNil WK.list 1 StrRef.nilType && ctorIs env WK.listCons WK.list 1 StrRef.consType &&
    defIs env WK.natIsValidChar StrRef.validType StrRef.validRef &&
    indIs env WK.char 0 0 (StrRef.ty .zero) (.cons WK.charMk .nil) &&
    ctorIs env WK.charMk WK.char 0 StrRef.charMkType &&
    indIs env WK.string 0 0 (StrRef.ty .zero) (.cons WK.stringMk .nil) &&
    ctorIs env WK.stringMk WK.string 0 StrRef.stringMkType

/-- A Unicode scalar value: `c < 0xD800 ∨ 0xE000 ≤ c < 0x110000` (the
kernel's literals are Rust strings, so every code point is one). -/
def validChar (c : Nat) : Bool :=
  Nat.ble (c + 1) 55296 || (Nat.ble 57344 c && Nat.ble (c + 1) 1114112)

end Selfcheck
