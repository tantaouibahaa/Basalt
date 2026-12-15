/-!
# The syntax of Basalt's type theory

Universe levels and terms, mirroring the export format (EXPORT.md §3–§4):

* level lines `LS`/`LM`/`LI`/`LP` and the predefined `zero` are the
  constructors of `Level`; a universe parameter is its *position* in the
  declaration's parameter list (EXPORT.md §4.2: "matched by position");
* expression lines `EV`/`ES`/`EC`/`EA`/`EL`/`EP`/`EZ`/`EN`/`EJ` are the
  constructors of `Expr`. Binder names and binder infos are dropped: they
  are irrelevant to checking (EXPORT.md §4.2, DESIGN.md §4). Constant names
  are natural numbers; the converter (`selfcheck/src/lib.rs`) numbers the
  names of an export.
* `str` is the kernel's string literal (DESIGN.md §9b), a list of code
  points. The export format's `ET` line has Lean 4's semantics instead
  (EXPORT.md §7.2), which both kernels report as `UNSUPPORTED`, so the
  converter never produces `str` (`tests/StringLiterals.lean` builds
  declarations with literals directly).

Terms use de Bruijn indices (`bvar 0` is the innermost binder), as in
the export format. The operations below are the ones the typing rules
mention: lifting, instantiation of the outermost bound variable, and
instantiation of universe parameters (DESIGN.md §4).
-/

namespace Selfcheck

/-- The first `n` elements. -/
def ltake {α : Type} : Nat → List α → List α
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | n + 1, .cons x xs => .cons x (ltake n xs)

/-- All but the first `n` elements. -/
def ldrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, .nil => .nil
  | n + 1, .cons _ xs => ldrop n xs

/-- Every element satisfies `p`. -/
def lall {α : Type} (p : α → Bool) : List α → Bool
  | .nil => true
  | .cons x xs => p x && lall p xs

/-- Some element satisfies `p`. -/
def lany {α : Type} (p : α → Bool) : List α → Bool
  | .nil => false
  | .cons x xs => p x || lany p xs

/-- `n` occurs in `ns`. -/
def memNat (n : Nat) : List Nat → Bool
  | .nil => false
  | .cons m ms => Nat.beq n m || memNat n ms

/-- The position of `n` in `ns`. -/
def indexOf (n : Nat) : List Nat → Option Nat
  | .nil => .none
  | .cons m ms =>
    if Nat.beq n m then .some 0
    else
      (match indexOf n ms with
       | .some i => .some (i + 1)
       | .none => .none)

/-- No number occurs twice. -/
def nodupNat : List Nat → Bool
  | .nil => true
  | .cons n ns => !memNat n ns && nodupNat ns

/-- `[0, 1, …, n-1]`, shifted by `k`. -/
def rangeFrom (k : Nat) : Nat → List Nat
  | 0 => .nil
  | n + 1 => .cons k (rangeFrom (k + 1) n)

/-! ## Universe levels (DESIGN.md §3) -/

inductive Level where
  | zero : Level
  | succ (l : Level) : Level
  | max (a b : Level) : Level
  | imax (a b : Level) : Level
  | param (i : Nat) : Level

namespace Level

/-- The value of a level when parameter `i` is `σ i`. `imax a b` is `0`
if `b` is `0`, else `max a b` (DESIGN.md §3). -/
def eval (σ : Nat → Nat) : Level → Nat
  | zero => 0
  | succ l => eval σ l + 1
  | max a b => Nat.max (eval σ a) (eval σ b)
  | imax a b => if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)
  | param i => σ i

/-- Level equivalence is equality of values under every assignment
(DESIGN.md §3: the kernel's decision procedure is complete for it). -/
def Equiv (l l' : Level) : Prop := ∀ σ : Nat → Nat, eval σ l = eval σ l'

/-- Every parameter of the level is one of the `U` parameters of the
declaration being checked (DESIGN.md §5: "every universe param used is
declared"). -/
def wf (U : Nat) : Level → Bool
  | zero => true
  | succ l => wf U l
  | max a b => wf U a && wf U b
  | imax a b => wf U a && wf U b
  | param i => Nat.ble (i + 1) U

/-- `wf` for every level of a list. -/
def allWf (U : Nat) : List Level → Bool
  | .nil => true
  | .cons l ls => wf U l && allWf U ls

/-- Pointwise equivalence of level lists of the same length. -/
inductive Equivs : List Level → List Level → Prop where
  | nil : Equivs .nil .nil
  | cons {a b : Level} {as bs : List Level} : Equiv a b → Equivs as bs → Equivs (a :: as) (b :: bs)

/-- Substitution of parameters by position: parameter `i` becomes the
`i`-th level of `ls` (`zero` if there is none, which well-formed levels
never need). -/
def inst (ls : List Level) : Level → Level
  | zero => zero
  | succ l => succ (inst ls l)
  | max a b => max (inst ls a) (inst ls b)
  | imax a b => imax (inst ls a) (inst ls b)
  | param i => (List.get? ls i).getD zero

/-- Structural equality. -/
def beq : Level → Level → Bool
  | zero, zero => true
  | succ a, succ b => beq a b
  | max a b, max c d => beq a c && beq b d
  | imax a b, imax c d => beq a c && beq b d
  | param i, param j => Nat.beq i j
  | _, _ => false

/-- `alwaysZero l` decides `l ≡ 0`: `max` is zero iff both sides are,
`imax a b` iff `b` is (DESIGN.md §3, "in Prop means provably zero"). -/
def alwaysZero : Level → Bool
  | zero => true
  | succ _ => false
  | max a b => alwaysZero a && alwaysZero b
  | imax _ b => alwaysZero b
  | param _ => false

/-- `l` is `≥ 1` under every assignment (Lean's `is_not_zero`; it is
complete, since levels are monotone in their parameters). -/
def neverZero : Level → Bool
  | zero => false
  | succ _ => true
  | max a b => neverZero a || neverZero b
  | imax _ b => neverZero b
  | param _ => false

/-- `l ≤ l'` under every assignment. -/
def Le (l l' : Level) : Prop := ∀ σ : Nat → Nat, eval σ l ≤ eval σ l'

end Level

/-- `[param k, …, param (k+n-1)]`: the universe parameters of a declaration
with `n` parameters, starting at position `k`. -/
def lvlsFrom (k : Nat) : Nat → List Level
  | 0 => .nil
  | n + 1 => .cons (Level.param k) (lvlsFrom (k + 1) n)

/-- Equality of lists of numbers. -/
def natsBeq : List Nat → List Nat → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => Nat.beq a b && natsBeq as bs
  | _, _ => false

/-- Pointwise structural equality of level lists. -/
def levelsBeq : List Level → List Level → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => Level.beq a b && levelsBeq as bs
  | _, _ => false

/-! ## Terms (DESIGN.md §4) -/

inductive Expr where
  /-- `EV`: a bound variable (de Bruijn index). -/
  | bvar (i : Nat) : Expr
  /-- `ES`: `Sort l`. -/
  | sort (l : Level) : Expr
  /-- `EC`: a constant with universe arguments. -/
  | const (c : Nat) (ls : List Level) : Expr
  /-- `EA`: application. -/
  | app (f a : Expr) : Expr
  /-- `EL`: `fun (x : A) => b`. -/
  | lam (A b : Expr) : Expr
  /-- `EP`: `(x : A) → b`. -/
  | pi (A b : Expr) : Expr
  /-- `EZ`: `let x : T := v; b`. -/
  | letE (T v b : Expr) : Expr
  /-- `EN`: a Nat literal. -/
  | lit (n : Nat) : Expr
  /-- A string literal (DESIGN.md §9b): its code points. -/
  | str (s : List Nat) : Expr
  /-- `EJ`: field `i` of `e`, a value of the structure `s`. -/
  | proj (s i : Nat) (e : Expr) : Expr

namespace Expr

/-- Add `n` to every bound variable `≥ k` (the loose ones under `k`
binders). -/
def liftN (n : Nat) : Nat → Expr → Expr
  | k, bvar i => if i < k then bvar i else bvar (i + n)
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f a => app (liftN n k f) (liftN n k a)
  | k, lam A b => lam (liftN n k A) (liftN n (k + 1) b)
  | k, pi A b => pi (liftN n k A) (liftN n (k + 1) b)
  | k, letE T v b => letE (liftN n k T) (liftN n k v) (liftN n (k + 1) b)
  | _, lit m => lit m
  | _, str t => str t
  | k, proj s i e => proj s i (liftN n k e)

/-- Replace bound variable `k` by `s` (lifted over the `k` binders it moves
under) and lower the variables above it. -/
def instN (s : Expr) : Nat → Expr → Expr
  | k, bvar i => if i < k then bvar i else if i = k then liftN k 0 s else bvar (i - 1)
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f a => app (instN s k f) (instN s k a)
  | k, lam A b => lam (instN s k A) (instN s (k + 1) b)
  | k, pi A b => pi (instN s k A) (instN s (k + 1) b)
  | k, letE T v b => letE (instN s k T) (instN s k v) (instN s (k + 1) b)
  | _, lit m => lit m
  | _, str t => str t
  | k, proj p i e => proj p i (instN s k e)

/-- `b[0 := s]`: the body of a binder instantiated with `s`. -/
def inst (b s : Expr) : Expr := instN s 0 b

/-- Instantiate universe parameters by position (DESIGN.md §5,
`instantiate_lparams`). -/
def instL (ls : List Level) : Expr → Expr
  | bvar i => bvar i
  | sort l => sort (Level.inst ls l)
  | const c us => const c (List.map (Level.inst ls) us)
  | app f a => app (instL ls f) (instL ls a)
  | lam A b => lam (instL ls A) (instL ls b)
  | pi A b => pi (instL ls A) (instL ls b)
  | letE T v b => letE (instL ls T) (instL ls v) (instL ls b)
  | lit m => lit m
  | str t => str t
  | proj s i e => proj s i (instL ls e)

/-- Structural equality (alpha-equivalence, since binder names are not
represented: DESIGN.md §4). -/
def beq : Expr → Expr → Bool
  | bvar i, bvar j => Nat.beq i j
  | sort l, sort l' => Level.beq l l'
  | const c ls, const c' ls' => Nat.beq c c' && levelsBeq ls ls'
  | app f a, app g b => beq f g && beq a b
  | lam A b, lam B c => beq A B && beq b c
  | pi A b, pi B c => beq A B && beq b c
  | letE T v b, letE T' v' b' => beq T T' && beq v v' && beq b b'
  | lit n, lit m => Nat.beq n m
  | str t, str t' => natsBeq t t'
  | proj s i e, proj s' i' e' => Nat.beq s s' && Nat.beq i i' && beq e e'
  | _, _ => false

/-- `f a₁ … aₙ`. -/
def apps (f : Expr) : List Expr → Expr
  | .nil => f
  | .cons a as => apps (app f a) as

/-- `(x₁ : A₁) → … → (xₙ : Aₙ) → b`, each `Aᵢ` under the binders before it. -/
def pis : List Expr → Expr → Expr
  | .nil, b => b
  | .cons A As, b => pi A (pis As b)

/-- `fun (x₁ : A₁) … (xₙ : Aₙ) => b`. -/
def lams : List Expr → Expr → Expr
  | .nil, b => b
  | .cons A As, b => lam A (lams As b)

/-- `[bvar (k+n-1), …, bvar k]`: `n` consecutive variables, outermost first,
seen from `k` binders further in. -/
def vars : Nat → Nat → List Expr
  | 0, _ => .nil
  | n + 1, k => .cons (bvar (k + n)) (vars n k)

/-- Lift a telescope: element `i` refers to the `i` elements before it, and
its other variables are lifted by `n`. -/
def liftTele (n : Nat) : Nat → List Expr → List Expr
  | _, .nil => .nil
  | k, .cons A As => .cons (liftN n k A) (liftTele n (k + 1) As)

/-- Instantiate universe parameters in every element. -/
def instLs (ls : List Level) : List Expr → List Expr
  | .nil => .nil
  | .cons e es => .cons (instL ls e) (instLs ls es)

/-- The term mentions one of the constants `cs`. -/
def mentions (cs : List Nat) : Expr → Bool
  | bvar _ => false
  | sort _ => false
  | const c _ => memNat c cs
  | app f a => mentions cs f || mentions cs a
  | lam A b => mentions cs A || mentions cs b
  | pi A b => mentions cs A || mentions cs b
  | letE T v b => mentions cs T || mentions cs v || mentions cs b
  | lit _ => false
  | str _ => false
  | proj _ _ e => mentions cs e

/-- The term has the loose bound variable `k`. -/
def looseBVar (k : Nat) : Expr → Bool
  | bvar i => Nat.beq i k
  | sort _ => false
  | const _ _ => false
  | app f a => looseBVar k f || looseBVar k a
  | lam A b => looseBVar k A || looseBVar (k + 1) b
  | pi A b => looseBVar k A || looseBVar (k + 1) b
  | letE T v b => looseBVar k T || looseBVar k v || looseBVar (k + 1) b
  | lit _ => false
  | str _ => false
  | proj _ _ e => looseBVar k e

/-- Head and arguments of an application spine, with an accumulator. -/
def spineAux : Expr → List Expr → Prod Expr (List Expr)
  | app f a, as => spineAux f (.cons a as)
  | e, as => (e, as)

/-- `e = apps h as` with `h` not an application. -/
def spine (e : Expr) : Prod Expr (List Expr) := spineAux e .nil

/-- `[proj s k e, …, proj s (k+n-1) e]`. -/
def projs (s : Nat) (e : Expr) : Nat → Nat → List Expr
  | _, 0 => .nil
  | k, n + 1 => .cons (proj s k e) (projs s e (k + 1) n)

end Expr

/-! ## Well-known constants

The export format names constants; the formal syntax numbers them. The
converter (`selfcheck/src/lib.rs`) gives the names below these fixed
numbers, so that the rules that depend on names (literals, quotients) can
refer to them. Every other name gets a number from 40 on. -/

namespace WK
def nat : Nat := 0
def natZero : Nat := 1
def natSucc : Nat := 2
def eq : Nat := 3
def eqRefl : Nat := 4
def quot : Nat := 5
def quotMk : Nat := 6
def quotLift : Nat := 7
def quotInd : Nat := 8
def bool : Nat := 9
def boolFalse : Nat := 10
def boolTrue : Nat := 11
def natRec : Nat := 12
def boolRec : Nat := 13
def natAdd : Nat := 14
def natSub : Nat := 15
def natMul : Nat := 16
def natPow : Nat := 17
def natPred : Nat := 18
def natBeq : Nat := 19
def natBle : Nat := 20
def natMod : Nat := 21
def natDiv : Nat := 22
def natGcd : Nat := 23
def natLog2 : Nat := 24
def natLand : Nat := 25
def natLor : Nat := 26
def natXor : Nat := 27
def natShiftLeft : Nat := 28
def natShiftRight : Nat := 29
def list : Nat := 30
def listNil : Nat := 31
def listCons : Nat := 32
def natIsValidChar : Nat := 33
def char : Nat := 34
def charMk : Nat := 35
def string : Nat := 36
def stringMk : Nat := 37
end WK

end Selfcheck
