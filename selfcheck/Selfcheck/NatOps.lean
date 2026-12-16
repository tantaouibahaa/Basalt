/-!
# Nat literal acceleration: the operations and their gate

DESIGN.md §9a: sixteen operations on `Nat` are evaluated on numerals, each
only when the environment's definition of it is alpha-equal to a reference
body. This file has what the reference checker needs for that:

* the reference bodies (`NatOp.ref`), in the formal syntax, verbatim from
  DESIGN.md §9a (`kernel/src/nat.rs`, `checker2/src/nat.rs`);
* the gate (`accelOn`): exactly §9a's (a `DEF` with no universe
  parameters whose value is the reference body, the operations the body
  uses enabled too, `Nat` of the standard shape, and `Bool` of the
  standard shape when the body mentions it), plus conditions that hold
  in every environment a valid replay builds: `Nat.rec` and `Bool.rec` are
  the recursors the standard blocks generate, with their types and iota
  rules exactly as `BlockD.recType` and `BlockD.ruleOf` build them
  (`natRecStd`, `boolRecStd`), and the operation's constant has the
  reference type (`NatOp.type`). The soundness proof uses the iota rules,
  and, since beta is typed, the types to type every argument it
  contracts;
* the evaluation (`NatOp.eval`), which uses Basalt's own `Nat` functions:
  the Prelude defines `Nat.add` … `Nat.shiftRight` with the same reference
  bodies, so Basalt's kernel evaluates them with GMP when it runs the
  checker by `decide`.

`Selfcheck.NatSound` proves that the evaluation is derivable from delta,
beta, iota and the literal rules (`NatOp.eval_sound`).
-/

import Selfcheck.Nested

namespace Selfcheck

/-! ## Terms used by the reference bodies -/

namespace NatRef

def one : Level := .succ .zero
def nat : Expr := .const WK.nat .nil
def bool : Expr := .const WK.bool .nil
def zero : Expr := .const WK.natZero .nil
def tt : Expr := .const WK.boolTrue .nil
def ff : Expr := .const WK.boolFalse .nil
def succC : Expr := .const WK.natSucc .nil
/-- `Nat.succ e`. -/
def succ (e : Expr) : Expr := .app succC e
/-- `2`, written `Nat.succ (Nat.succ Nat.zero)` (never a literal). -/
def two : Expr := succ (succ zero)
def nn : Expr := .pi nat nat
def nnn : Expr := .pi nat nn
def nb : Expr := .pi nat bool
def recC : Expr := .const WK.natRec (.cons one .nil)
def boolRecC : Expr := .const WK.boolRec (.cons one .nil)
/-- `Nat.rec.{1} (fun _ => T) z s major`. -/
def rec (T z s major : Expr) : Expr := Expr.apps recC (.cons (.lam nat T) (.cons z (.cons s (.cons major .nil))))
/-- `if c then a else b`, i.e. `Bool.rec.{1} (fun _ => Nat) b a c`. -/
def ite (c a b : Expr) : Expr := Expr.apps boolRecC (.cons (.lam bool nat) (.cons b (.cons a (.cons c .nil))))
/-- `c x y`. -/
def bin (c : Nat) (x y : Expr) : Expr := .app (.app (.const c .nil) x) y
/-- `Bool.true` or `Bool.false`. -/
def boolLit : Bool → Expr
  | true => tt
  | false => ff

/-! ### The reference bodies (DESIGN.md §9a), in de Bruijn form -/

def addRef : Expr :=
  .lam nat (.lam nat (rec nat (.bvar 1) (.lam nat (.lam nat (succ (.bvar 0)))) (.bvar 0)))
def predRef : Expr :=
  .lam nat (rec nat zero (.lam nat (.lam nat (.bvar 1))) (.bvar 0))
def subRef : Expr :=
  .lam nat (.lam nat (rec nat (.bvar 1) (.lam nat (.lam nat (.app (.const WK.natPred .nil) (.bvar 0)))) (.bvar 0)))
def mulRef : Expr :=
  .lam nat (.lam nat (rec nat zero (.lam nat (.lam nat (bin WK.natAdd (.bvar 0) (.bvar 3)))) (.bvar 0)))
def powRef : Expr :=
  .lam nat (.lam nat (rec nat (succ zero) (.lam nat (.lam nat (bin WK.natMul (.bvar 0) (.bvar 3)))) (.bvar 0)))
/-- The step of `beq` and `ble`: `fun _ ih m => Nat.rec (fun _ => Bool) false (fun m' _ => ih m') m`. -/
def cmpStep : Expr :=
  .lam nat (.lam nb (.lam nat (rec bool ff (.lam nat (.lam bool (.app (.bvar 3) (.bvar 1)))) (.bvar 0))))
def cmpRef (z : Expr) : Expr :=
  .lam nat (.lam nat (Expr.apps recC (.cons (.lam nat nb) (.cons z (.cons cmpStep (.cons (.bvar 1) (.cons (.bvar 0) .nil)))))))
def beqZ : Expr := .lam nat (rec bool tt (.lam nat (.lam bool ff)) (.bvar 0))
def bleZ : Expr := .lam nat tt
def modStep : Expr :=
  .lam nat (.lam nat (ite (bin WK.natBle (.bvar 2) (.bvar 0)) (bin WK.natSub (.bvar 0) (.bvar 2)) (.bvar 0)))
def modRef : Expr := .lam nat (.lam nat (rec nat (.bvar 1) modStep (.bvar 1)))
def divStep : Expr :=
  .lam nat (.lam nat (ite (bin WK.natBle (bin WK.natMul (succ (.bvar 0)) (.bvar 2)) (.bvar 3)) (succ (.bvar 0)) (.bvar 0)))
def divRef : Expr :=
  .lam nat (.lam nat (ite (bin WK.natBeq (.bvar 0) zero) zero (rec nat zero divStep (.bvar 1))))
def gcdZ : Expr := .lam nat (.lam nat (.bvar 0))
def gcdStep : Expr :=
  .lam nat (.lam nnn (.lam nat (.lam nat
    (ite (bin WK.natBeq (.bvar 1) zero) (.bvar 0)
      (Expr.apps (.bvar 2) (.cons (bin WK.natMod (.bvar 0) (.bvar 1)) (.cons (.bvar 1) .nil)))))))
def gcdRef : Expr :=
  .lam nat (.lam nat (Expr.apps recC
    (.cons (.lam nat nnn) (.cons gcdZ (.cons gcdStep (.cons (.bvar 1) (.cons (.bvar 1) (.cons (.bvar 0) .nil))))))))
def log2Z : Expr := .lam nat zero
def log2Step : Expr :=
  .lam nat (.lam nn (.lam nat
    (ite (bin WK.natBle two (.bvar 0)) (succ (.app (.bvar 1) (bin WK.natDiv (.bvar 0) two))) zero)))
def log2Ref : Expr :=
  .lam nat (Expr.apps recC (.cons (.lam nat nn) (.cons log2Z (.cons log2Step (.cons (.bvar 0) (.cons (.bvar 0) .nil))))))
/-- `x % 2` and `y % 2` in the bitwise step (`x` is `bvar 1`, `y` is `bvar 0`). -/
def bitA : Expr := bin WK.natMod (.bvar 1) two
def bitB : Expr := bin WK.natMod (.bvar 0) two
def landBit : Expr := bin WK.natMul bitA bitB
def lorBit : Expr := bin WK.natSub (bin WK.natAdd bitA bitB) (bin WK.natMul bitA bitB)
def xorBit : Expr := bin WK.natMod (bin WK.natAdd bitA bitB) two
def bitZ : Expr := .lam nat (.lam nat zero)
/-- `fun _ r x y => 2 * r (x / 2) (y / 2) + bit`. -/
def bitStep (bit : Expr) : Expr :=
  .lam nat (.lam nnn (.lam nat (.lam nat
    (bin WK.natAdd
      (bin WK.natMul two (Expr.apps (.bvar 2) (.cons (bin WK.natDiv (.bvar 1) two) (.cons (bin WK.natDiv (.bvar 0) two) .nil))))
      bit))))
def bitRef (bit : Expr) : Expr :=
  .lam nat (.lam nat (Expr.apps recC
    (.cons (.lam nat nnn) (.cons bitZ (.cons (bitStep bit)
      (.cons (bin WK.natAdd (.bvar 1) (.bvar 0)) (.cons (.bvar 1) (.cons (.bvar 0) .nil))))))))
def shiftLeftRef : Expr := .lam nat (.lam nat (bin WK.natMul (.bvar 1) (bin WK.natPow two (.bvar 0))))
def shiftRightRef : Expr := .lam nat (.lam nat (bin WK.natDiv (.bvar 1) (bin WK.natPow two (.bvar 0))))

/-- The body of `Nat.rec`'s iota rule for `Nat.succ`, under its four
binders (motive, minors, field): `succ_minor n (Nat.rec motive z s n)`. -/
def natSuccRuleBody : Expr :=
  .app (.app (.bvar 1) (.bvar 0))
    (Expr.apps (.const WK.natRec (.cons (.param 0) .nil)) (.cons (.bvar 3) (.cons (.bvar 2) (.cons (.bvar 1) (.cons (.bvar 0) .nil)))))

/-! ### The recursors the standard blocks generate (`BlockD.recType`,
`BlockD.ruleOf`, EXPORT.md §7.1) -/

/-- `Nat.rec`'s motive, `Nat → Sort u`. -/
def natMotive : Expr := .pi nat (.sort (.param 0))
/-- `Nat.rec`'s minor for `Nat.zero`, under the motive. -/
def natZeroMinor : Expr := .app (.bvar 0) zero
/-- `Nat.rec`'s minor for `Nat.succ`, under the motive and the first minor:
`(n : Nat) → motive n → motive (Nat.succ n)`. -/
def natSuccMinor : Expr := .pi nat (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (succ (.bvar 1))))
/-- `Nat.rec : (motive : Nat → Sort u) → motive Nat.zero →
((n : Nat) → motive n → motive (Nat.succ n)) → (t : Nat) → motive t`. -/
def natRecType : Expr := .pi natMotive (.pi natZeroMinor (.pi natSuccMinor (.pi nat (.app (.bvar 3) (.bvar 0)))))
/-- The right-hand side of `Nat.rec`'s rule for `Nat.zero`. -/
def natZeroRhs : Expr := .lam natMotive (.lam natZeroMinor (.lam natSuccMinor (.bvar 1)))
/-- The right-hand side of `Nat.rec`'s rule for `Nat.succ`. -/
def natSuccRhs : Expr := .lam natMotive (.lam natZeroMinor (.lam natSuccMinor (.lam nat natSuccRuleBody)))
/-- `Bool.rec`'s motive, `Bool → Sort u`. -/
def boolMotive : Expr := .pi bool (.sort (.param 0))
def boolFalseMinor : Expr := .app (.bvar 0) ff
def boolTrueMinor : Expr := .app (.bvar 1) tt
/-- `Bool.rec : (motive : Bool → Sort u) → motive Bool.false → motive Bool.true → (t : Bool) → motive t`. -/
def boolRecType : Expr := .pi boolMotive (.pi boolFalseMinor (.pi boolTrueMinor (.pi bool (.app (.bvar 3) (.bvar 0)))))
def boolFalseRhs : Expr := .lam boolMotive (.lam boolFalseMinor (.lam boolTrueMinor (.bvar 1)))
def boolTrueRhs : Expr := .lam boolMotive (.lam boolFalseMinor (.lam boolTrueMinor (.bvar 0)))

end NatRef

/-! ## The operations -/

inductive NatOp where
  | add : NatOp
  | pred : NatOp
  | sub : NatOp
  | mul : NatOp
  | pow : NatOp
  | beq : NatOp
  | ble : NatOp
  | mod : NatOp
  | div : NatOp
  | gcd : NatOp
  | log2 : NatOp
  | land : NatOp
  | lor : NatOp
  | xor : NatOp
  | shiftLeft : NatOp
  | shiftRight : NatOp

namespace NatOp

/-- The constant (`Nat.add`, …) the operation is accelerated on. -/
def const : NatOp → Nat
  | add => WK.natAdd
  | pred => WK.natPred
  | sub => WK.natSub
  | mul => WK.natMul
  | pow => WK.natPow
  | beq => WK.natBeq
  | ble => WK.natBle
  | mod => WK.natMod
  | div => WK.natDiv
  | gcd => WK.natGcd
  | log2 => WK.natLog2
  | land => WK.natLand
  | lor => WK.natLor
  | xor => WK.natXor
  | shiftLeft => WK.natShiftLeft
  | shiftRight => WK.natShiftRight

/-- All sixteen operations. -/
def all : List NatOp :=
  [add, pred, sub, mul, pow, beq, ble, mod, div, gcd, log2, land, lor, xor, shiftLeft, shiftRight]

/-- The first operation of `ops` on the constant `c`. -/
def find (c : Nat) : List NatOp → Option NatOp
  | .nil => .none
  | .cons op ops => if Nat.beq (const op) c then .some op else find c ops

/-- The operation a constant names, if any (the converter gives the
sixteen names the numbers 14 to 29, `Selfcheck.WK`). -/
def ofConst (c : Nat) : Option NatOp :=
  if Nat.ble c 13 || Nat.ble 30 c then .none else find c all

/-- The reference body (DESIGN.md §9a). -/
def ref : NatOp → Expr
  | add => NatRef.addRef
  | pred => NatRef.predRef
  | sub => NatRef.subRef
  | mul => NatRef.mulRef
  | pow => NatRef.powRef
  | beq => NatRef.cmpRef NatRef.beqZ
  | ble => NatRef.cmpRef NatRef.bleZ
  | mod => NatRef.modRef
  | div => NatRef.divRef
  | gcd => NatRef.gcdRef
  | log2 => NatRef.log2Ref
  | land => NatRef.bitRef NatRef.landBit
  | lor => NatRef.bitRef NatRef.lorBit
  | xor => NatRef.bitRef NatRef.xorBit
  | shiftLeft => NatRef.shiftLeftRef
  | shiftRight => NatRef.shiftRightRef

/-- The type of the operation's constant: `Nat → Nat → Bool` for `beq`
and `ble`, `Nat → Nat` for `pred` and `log2`, `Nat → Nat → Nat` for the
others. -/
def type : NatOp → Expr
  | pred => NatRef.nn
  | log2 => NatRef.nn
  | beq => .pi NatRef.nat NatRef.nb
  | ble => .pi NatRef.nat NatRef.nb
  | _ => NatRef.nnn

/-- The body mentions `Bool` (DESIGN.md §9a: "Bool shape: beq, ble, mod,
div, gcd, log2"). -/
def usesBool : NatOp → Bool
  | beq => true
  | ble => true
  | mod => true
  | div => true
  | gcd => true
  | log2 => true
  | _ => false

/-- The operation and every operation its body uses, directly or not
(DESIGN.md §9a `NatOp::deps`, closed transitively). -/
def closure : NatOp → List NatOp
  | add => [add]
  | pred => [pred]
  | sub => [sub, pred]
  | mul => [mul, add]
  | pow => [pow, mul, add]
  | beq => [beq]
  | ble => [ble]
  | mod => [mod, ble, sub, pred]
  | div => [div, beq, ble, mul, add]
  | gcd => [gcd, beq, mod, ble, sub, pred]
  | log2 => [log2, ble, div, beq, mul, add]
  | land => [land, add, mul, div, beq, ble, mod, sub, pred]
  | lor => [lor, add, mul, div, beq, ble, mod, sub, pred]
  | xor => [xor, add, mul, div, beq, ble, mod, sub, pred]
  | shiftLeft => [shiftLeft, mul, add, pow]
  | shiftRight => [shiftRight, div, beq, ble, mul, add, pow]

/-- `Nat.pow` and `Nat.shiftLeft` are evaluated only up to this exponent
(DESIGN.md §9a: 2^24, inclusive). -/
def maxExp : Nat := 16777216

/-- The number of arguments. -/
def arity : NatOp → Nat
  | pred => 1
  | log2 => 1
  | _ => 2

/-- The value on numerals, with Basalt's own `Nat` functions (the Prelude's
are the reference bodies, so Basalt's kernel evaluates them with GMP).
`none` for the wrong number of arguments and beyond the exponent limit. -/
def eval : NatOp → List Nat → Option Expr
  | add, [a, b] => .some (.lit (Nat.add a b))
  | pred, [a] => .some (.lit (Nat.pred a))
  | sub, [a, b] => .some (.lit (Nat.sub a b))
  | mul, [a, b] => .some (.lit (Nat.mul a b))
  | pow, [a, b] => if Nat.ble b maxExp then .some (.lit (Nat.pow a b)) else .none
  | beq, [a, b] => .some (NatRef.boolLit (Nat.beq a b))
  | ble, [a, b] => .some (NatRef.boolLit (Nat.ble a b))
  | mod, [a, b] => .some (.lit (Nat.mod a b))
  | div, [a, b] => .some (.lit (Nat.div a b))
  | gcd, [a, b] => .some (.lit (Nat.gcd a b))
  | log2, [a] => .some (.lit (Nat.log2 a))
  | land, [a, b] => .some (.lit (Nat.land a b))
  | lor, [a, b] => .some (.lit (Nat.lor a b))
  | xor, [a, b] => .some (.lit (Nat.xor a b))
  | shiftLeft, [a, b] => if Nat.ble b maxExp then .some (.lit (Nat.shiftLeft a b)) else .none
  | shiftRight, [a, b] => .some (.lit (Nat.shiftRight a b))
  | _, _ => .none

end NatOp

/-! ## The gate -/

/-- An iota rule for constructor `c` with no parameters, `nf` fields and
right-hand side `rhs`. -/
def ruleIs (r : RecRule) (c nf : Nat) (rhs : Expr) : Bool :=
  Nat.beq r.ctor c && Nat.beq r.nparams 0 && Nat.beq r.nfields nf && Expr.beq r.rhs rhs

/-- A recursor of type `ty` with one universe parameter, no parameters or
indices, one motive and two minors, that is not a proposition's, with
rules `p`. -/
def recIs (env : Env) (rc : Nat) (ty : Expr) (p : List RecRule → Bool) : Bool :=
  match Env.find env rc with
  | .some ci =>
    Nat.beq ci.lparams 1 && Expr.beq ci.type ty &&
      (match ci.kind with
       | .recursor ri =>
         Nat.beq ri.nparams 0 && Nat.beq ri.nmotives 1 && Nat.beq ri.nminors 2 && Nat.beq ri.nindices 0 &&
           !ri.prop && p ri.rules
       | _ => false)
  | .none => false

/-- `Nat.rec` is the recursor the standard `Nat` block generates: its
rules are `Nat.rec m z s Nat.zero ↦ z` and
`Nat.rec m z s (Nat.succ n) ↦ s n (Nat.rec m z s n)` (EXPORT.md §7.1). -/
def natRecStd (env : Env) : Bool :=
  recIs env WK.natRec NatRef.natRecType (fun rules =>
    match rules with
    | .cons r0 (.cons r1 .nil) =>
      ruleIs r0 WK.natZero 0 NatRef.natZeroRhs && ruleIs r1 WK.natSucc 1 NatRef.natSuccRhs
    | _ => false)

/-- `Bool.rec` is the recursor the standard `Bool` block generates:
`Bool.rec m f t Bool.false ↦ f`, `Bool.rec m f t Bool.true ↦ t`. -/
def boolRecStd (env : Env) : Bool :=
  recIs env WK.boolRec NatRef.boolRecType (fun rules =>
    match rules with
    | .cons r0 (.cons r1 .nil) => ruleIs r0 WK.boolFalse 0 NatRef.boolFalseRhs && ruleIs r1 WK.boolTrue 0 NatRef.boolTrueRhs
    | _ => false)

/-- `Bool` has the standard shape (DESIGN.md §9a): `Bool : Type`, no
universe or ordinary parameters, no indices, alone in its block,
constructors exactly `[Bool.false, Bool.true]`, both of type `Bool`. -/
def boolStd (env : Env) : Bool :=
  match Env.find env WK.bool, Env.find env WK.boolFalse, Env.find env WK.boolTrue with
  | .some b, .some f, .some t =>
    (match b.kind, f.kind, t.kind with
     | .induct np ni all cs _ _, .ctor fi _ _ _, .ctor ti _ _ _ =>
       Nat.beq b.lparams 0 && Nat.beq np 0 && Nat.beq ni 0 &&
         Expr.beq b.type (.sort (.succ .zero)) &&
         (match all, cs with
          | .cons a .nil, .cons c₁ (.cons c₂ .nil) =>
            Nat.beq a WK.bool && Nat.beq c₁ WK.boolFalse && Nat.beq c₂ WK.boolTrue
          | _, _ => false) &&
         Nat.beq fi WK.bool && Nat.beq ti WK.bool &&
         Nat.beq f.lparams 0 && Nat.beq t.lparams 0 &&
         Expr.beq f.type (.const WK.bool .nil) && Expr.beq t.type (.const WK.bool .nil)
     | _, _, _ => false)
  | _, _, _ => false

/-- The operation's own condition (DESIGN.md §9a): `Nat` of the standard
shape (and `Nat.rec` the generated one), `Bool` too if the body mentions
it, and the constant a definition with no universe parameters whose value
is the reference body. -/
def refOK (env : Env) (op : NatOp) : Bool :=
  natStd env && natRecStd env && (!NatOp.usesBool op || (boolStd env && boolRecStd env)) &&
    (match Env.find env (NatOp.const op) with
     | .some ci =>
       Nat.beq ci.lparams 0 && Expr.beq ci.type (NatOp.type op) &&
         (match ci.kind with
          | .defn => true
          | _ => false) &&
         (match ci.value with
          | .some v => Expr.beq v (NatOp.ref op)
          | .none => false)
     | .none => false)

/-- The operation is accelerated: it and every operation its body uses
satisfy `refOK` (DESIGN.md §9a: "the operations that body uses are
already enabled"). -/
def accelOn (env : Env) (op : NatOp) : Bool := lall (refOK env) (NatOp.closure op)

end Selfcheck
