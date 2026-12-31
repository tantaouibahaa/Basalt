/-!
# Nested inductive types (DESIGN.md §10 "Nested inductives")

A nested occurrence is an application `J.{ls} Ds is` in a constructor
type (after the constructor's parameters), where `J` is an inductive type
already in the environment and its parameter arguments `Ds` mention a type
of the block (`List Tree` in `Tree.node : List Tree → Tree`). The kernel
follows Lean 4's `elim_nested_inductive` / `restore_nested`
(`kernel/src/inductive/nested.rs`); this file states the same two
translations as functions:

* **Elimination** (`elimNested`): a work queue over the block's types.
  Each constructor type is rewritten top-down; the first nested occurrence
  `J Ds is` on a path is replaced by `aux params is`, where `aux` is an
  auxiliary type standing for `J Ds` (with the block's parameters
  abstracted, compared up to alpha-equivalence). The first time a `J Ds`
  is met, every type `J'` of `J`'s mutual block gets an auxiliary copy
  `Π params, (type of J')[Ds]` whose constructors are `J'`'s constructors
  with `J'`'s parameters instantiated by `Ds`; the copies join the queue,
  so deeper occurrences (`List (List T)`) get their own auxiliary types.
  The result is an ordinary mutual block (`Elim.types`).
* **Restoration** (`restore`): `aux As is` becomes `J Ds[As] is`,
  `aux.c As fields` becomes `J.c Ds[As] fields`, and the auxiliary
  recursors are renamed `T.rec_1`, `T.rec_2`, … in the order the
  auxiliary types were created. `nestedEnv` adds the original types, their
  constructors and every recursor of the eliminated block, translated
  (`restoreConsts`); no auxiliary constant survives.

`NestedOK` is the admission rule: the eliminated block satisfies the
mutual rule `IndOK` (with its own defense in depth), the user's
constructor types are the translation of the checked ones, the original
constructor types and occurrences are well typed as written, the new names
are fresh, no auxiliary constant survives the translation, and the
translated constants are well typed in the final environment (the kernel's
defense in depth after restoration). That the translation preserves the
iota rules is a theorem (`Selfcheck.restore_iota`, `NestedSound.lean`).
-/

import Selfcheck.Decls

namespace Selfcheck

/-! ## Syntax helpers -/

namespace Expr

/-- Subtract `n` from the bound variables `≥ k` (the inverse of
`liftN n k` on terms with no loose bound variable in `[k, k+n)`). -/
def lowerN (n : Nat) : Nat → Expr → Expr
  | k, bvar i => if i < k then bvar i else bvar (i - n)
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f a => app (lowerN n k f) (lowerN n k a)
  | k, lam A b => lam (lowerN n k A) (lowerN n (k + 1) b)
  | k, pi A b => pi (lowerN n k A) (lowerN n (k + 1) b)
  | k, letE T v b => letE (lowerN n k T) (lowerN n k v) (lowerN n (k + 1) b)
  | _, lit m => lit m
  | _, str t => str t
  | k, proj s i e => proj s i (lowerN n k e)

/-- The term has a loose bound variable in `[k, k + d)`. With `k = 0`, at
depth `d` in a constructor's body: a variable bound inside the body (a
field or another local), not a parameter. -/
def looseIn (d : Nat) : Nat → Expr → Bool
  | k, bvar i => Nat.ble k i && Nat.ble (i + 1) (k + d)
  | _, sort _ => false
  | _, const _ _ => false
  | k, app f a => looseIn d k f || looseIn d k a
  | k, lam A b => looseIn d k A || looseIn d (k + 1) b
  | k, pi A b => looseIn d k A || looseIn d (k + 1) b
  | k, letE T v b => looseIn d k T || looseIn d k v || looseIn d (k + 1) b
  | _, lit _ => false
  | _, str _ => false
  | k, proj _ _ e => looseIn d k e

/-- `e` under `n` binders (the outermost first), instantiated with `ps`
(`n` terms over the context outside the binders): the kernel's
`instantiate_rev`. -/
def instRev : List Expr → Expr → Expr
  | .nil, e => e
  | .cons p ps, e => instRev ps (instN p (List.length ps) e)

/-- The first `n` binders of a Pi type, syntactically, and the rest. -/
def peelN : Nat → Expr → Option (Prod (List Expr) Expr)
  | 0, e => .some (.nil, e)
  | n + 1, pi A b =>
    (match peelN n b with
     | .some p => .some (.cons A p.1, p.2)
     | .none => .none)
  | _ + 1, _ => .none

/-- The largest constant mentioned. -/
def maxConst : Expr → Nat
  | bvar _ => 0
  | sort _ => 0
  | const c _ => c
  | app f a => Nat.max (maxConst f) (maxConst a)
  | lam A b => Nat.max (maxConst A) (maxConst b)
  | pi A b => Nat.max (maxConst A) (maxConst b)
  | letE T v b => Nat.max (maxConst T) (Nat.max (maxConst v) (maxConst b))
  | lit _ => 0
  | str _ => 0
  | proj s _ e => Nat.max s (maxConst e)

end Expr

/-! ## Elimination -/

/-- The most auxiliary types one declaration may create (the kernel's
`MAX_AUX`; Lean has no bound). -/
def maxAux : Nat := 2048

/-- An auxiliary type: its name and its recursor's (internal) name; the
nested occurrence `J'.{lvls} ds` it copies (`ds` over the block's
parameters); its constructors with the constructors of `J'` they copy;
`fun params => J'.{lvls} ds`, which must be well typed in the final
environment (DESIGN.md §10 "Parameters that disappear"); and whether `J'`
may be a proposition (its `induct` flag). -/
structure AuxD where
  name : Nat
  recName : Nat
  induct : Nat
  lvls : List Level
  ds : List Expr
  ctors : List (Prod Nat Nat)
  closed : Expr
  prop : Bool

/-- `J'.{lvls} ds`. -/
def AuxD.occ (a : AuxD) : Expr := Expr.apps (.const a.induct a.lvls) a.ds

/-- The state of the work queue: the rewritten types, the types still to
rewrite, the auxiliary types so far, the next fresh name. -/
structure ElimSt where
  done : List IndType
  todo : List IndType
  aux : List AuxD
  next : Nat

/-- The eliminated block: the original types (constructors rewritten),
then the auxiliary types, and the auxiliary types' data. -/
structure Elim where
  types : List IndType
  aux : List AuxD

/-- The auxiliary type standing for `key`. -/
def findAux (key : Expr) : List AuxD → Option AuxD
  | .nil => .none
  | .cons a as => if Expr.beq a.occ key then .some a else findAux key as

/-- The copies of `J'`'s constructors: their types with the parameters
instantiated by `ds` and the block's parameter binders `pbs` in front. -/
def copyCtors (env : Env) (ls : List Level) (ds pbs : List Expr) : List Nat → Option (List Expr)
  | .nil => .some .nil
  | .cons jc jcs =>
    (match Env.find env jc with
     | .some cc =>
       (match cc.kind with
        | .ctor _ _ _ _ =>
          if Nat.beq (List.length ls) cc.lparams then
            (match instParams (Expr.instL ls cc.type) ds, copyCtors env ls ds pbs jcs with
             | .some t, .some r => .some (.cons (Expr.pis pbs t) r)
             | _, _ => .none)
          else .none
        | _ => .none)
     | .none => .none)

/-- `[(base, c₀), (base+1, c₁), …]`. -/
def numberFrom (base : Nat) : List Nat → List (Prod Nat Nat)
  | .nil => .nil
  | .cons c cs => .cons (base, c) (numberFrom (base + 1) cs)

/-- Pair two lists. -/
def zipWith' {α β : Type} : List α → List β → List (Prod α β)
  | .cons a as, .cons b bs => .cons (a, b) (zipWith' as bs)
  | _, _ => .nil

/-- Add the auxiliary copy of `J'` (a type of `J`'s block) for the
occurrence with levels `ls` and parameters `ds`, created by a constructor
with parameter binders `pbs`. -/
def addAux (env : Env) (ls : List Level) (jnp nlp : Nat) (ds pbs : List Expr) (st : ElimSt) (j : Nat) :
    Option ElimSt :=
  if Nat.ble maxAux (List.length st.aux) then .none
  else
    (match Env.find env j with
     | .some cj =>
       (match cj.kind with
        | .induct jnp' _ _ jcs _ jp =>
          if Nat.beq jnp' jnp && Nat.beq cj.lparams nlp then
            (match instParams (Expr.instL ls cj.type) ds, copyCtors env ls ds pbs jcs with
             | .some ty, .some ctys =>
               .some (ElimSt.mk st.done
                 (st.todo ++ .cons (IndType.mk st.next (Expr.pis pbs ty)
                   (zipWith' (List.map Prod.fst (numberFrom (st.next + 2) jcs)) ctys) (st.next + 1)) .nil)
                 (st.aux ++ .cons (AuxD.mk st.next (st.next + 1) j ls ds (numberFrom (st.next + 2) jcs)
                   (Expr.lams pbs (Expr.apps (.const j ls) ds)) jp) .nil)
                 (st.next + 2 + List.length jcs))
             | _, _ => .none)
          else .none
        | _ => .none)
     | .none => .none)

/-- Copy every type of `J`'s block (`js`). -/
def addAuxs (env : Env) (ls : List Level) (jnp nlp : Nat) (ds pbs : List Expr) : List Nat → ElimSt → Option ElimSt
  | .nil, st => .some st
  | .cons j js, st =>
    (match addAux env ls jnp nlp ds pbs st j with
     | .some st' => addAuxs env ls jnp nlp ds pbs js st'
     | .none => .none)

/-- The node `e` at depth `d` in a constructor's body (`np` parameters
with binders `pbs` above it, the block's types `ns` and levels `lv`): an
error (`none`), not a nested occurrence (`some none`), or its replacement
`aux params is` and the new state. -/
def occAt (env : Env) (ns : List Nat) (np : Nat) (lv : List Level) (pbs : List Expr) (d : Nat) (e : Expr)
    (st : ElimSt) : Option (Option (Prod Expr ElimSt)) :=
  match (Expr.spine e).1 with
  | .const j ls =>
    (match Env.find env j with
     | .some ci =>
       (match ci.kind with
        | .induct jnp _ jall _ _ _ =>
          if Nat.ble jnp (List.length (Expr.spine e).2) &&
              lany (Expr.mentions ns) (ltake jnp (Expr.spine e).2) then
            (if lany (Expr.looseIn d 0) (ltake jnp (Expr.spine e).2) || !Nat.beq (List.length ls) ci.lparams then .none
             else
               (match findAux (Expr.apps (.const j ls) (List.map (Expr.lowerN d 0) (ltake jnp (Expr.spine e).2))) st.aux with
                | .some a =>
                  .some (.some (Expr.apps (.const a.name lv) (Expr.vars np d ++ ldrop jnp (Expr.spine e).2), st))
                | .none =>
                  (match addAuxs env ls jnp ci.lparams (List.map (Expr.lowerN d 0) (ltake jnp (Expr.spine e).2)) pbs
                      jall st with
                   | .some st' =>
                     (match findAux (Expr.apps (.const j ls) (List.map (Expr.lowerN d 0) (ltake jnp (Expr.spine e).2)))
                         st'.aux with
                      | .some a =>
                        .some (.some (Expr.apps (.const a.name lv) (Expr.vars np d ++ ldrop jnp (Expr.spine e).2), st'))
                      | .none => .none)
                   | .none => .none)))
          else .some .none
        | _ => .some .none)
     | .none => .some .none)
  | _ => .some .none

/-- Rewrite the nested occurrences of a constructor's body, top-down
(application function before argument, binder domain before body), at
depth `d`. Only applications can be nested occurrences. -/
def repl (env : Env) (ns : List Nat) (np : Nat) (lv : List Level) (pbs : List Expr) :
    Nat → Expr → ElimSt → Option (Prod Expr ElimSt)
  | d, .app f a, st =>
    (match occAt env ns np lv pbs d (.app f a) st with
     | .none => .none
     | .some (.some p) => .some p
     | .some .none =>
       (match repl env ns np lv pbs d f st with
        | .some p =>
          (match repl env ns np lv pbs d a p.2 with
           | .some q => .some (.app p.1 q.1, q.2)
           | .none => .none)
        | .none => .none))
  | d, .lam A b, st =>
    (match repl env ns np lv pbs d A st with
     | .some p =>
       (match repl env ns np lv pbs (d + 1) b p.2 with
        | .some q => .some (.lam p.1 q.1, q.2)
        | .none => .none)
     | .none => .none)
  | d, .pi A b, st =>
    (match repl env ns np lv pbs d A st with
     | .some p =>
       (match repl env ns np lv pbs (d + 1) b p.2 with
        | .some q => .some (.pi p.1 q.1, q.2)
        | .none => .none)
     | .none => .none)
  | d, .letE T v b, st =>
    (match repl env ns np lv pbs d T st with
     | .some p =>
       (match repl env ns np lv pbs d v p.2 with
        | .some q =>
          (match repl env ns np lv pbs (d + 1) b q.2 with
           | .some r => .some (.letE p.1 q.1 r.1, r.2)
           | .none => .none)
        | .none => .none)
     | .none => .none)
  | d, .proj s i e, st =>
    (match repl env ns np lv pbs d e st with
     | .some p => .some (.proj s i p.1, p.2)
     | .none => .none)
  | _, e, st => .some (e, st)

/-- Rewrite each constructor type: the parameter binders are kept (a
constructor with fewer than `np` binders is an error), the rest is
rewritten. -/
def elimCtors (env : Env) (ns : List Nat) (np : Nat) (lv : List Level) :
    List (Prod Nat Expr) → ElimSt → Option (Prod (List (Prod Nat Expr)) ElimSt)
  | .nil, st => .some (.nil, st)
  | .cons c cs, st =>
    (match Expr.peelN np c.2 with
     | .some p =>
       (match repl env ns np lv p.1 0 p.2 st with
        | .some q =>
          (match elimCtors env ns np lv cs q.2 with
           | .some r => .some (.cons (c.1, Expr.pis p.1 q.1) r.1, r.2)
           | .none => .none)
        | .none => .none)
     | .none => .none)

/-- The work queue: rewrite the next type's constructors (the auxiliary
types they create join the queue). The fuel never runs out before the
`maxAux` bound does. -/
def elimLoop (env : Env) (ns : List Nat) (np : Nat) (lv : List Level) : Nat → ElimSt → Option ElimSt
  | 0, _ => .none
  | fuel + 1, st =>
    (match st.todo with
     | .nil => .some st
     | .cons t rest =>
       (match elimCtors env ns np lv t.ctors (ElimSt.mk st.done rest st.aux st.next) with
        | .some p =>
          elimLoop env ns np lv fuel
            (ElimSt.mk (st.done ++ .cons (IndType.mk t.name t.type p.1 t.recName) .nil) p.2.todo p.2.aux p.2.next)
        | .none => .none))

/-- The largest name of an environment. -/
def Env.maxName : Env → Nat
  | .nil => 0
  | .cons p env => Nat.max p.1 (Env.maxName env)

/-- The largest name of a block line, including the constants its types
mention. -/
def maxNameTypes : List IndType → Nat
  | .nil => 0
  | .cons t ts =>
    Nat.max (Nat.max t.name (Nat.max t.recName (Expr.maxConst t.type)))
      (Nat.max (maxNameCtors t.ctors) (maxNameTypes ts))
where
  maxNameCtors : List (Prod Nat Expr) → Nat
    | .nil => 0
    | .cons c cs => Nat.max c.1 (Nat.max (Expr.maxConst c.2) (maxNameCtors cs))

/-- Eliminate the nested occurrences of the block `ts` (`L` universe
parameters, `np` parameters) in `env`. The auxiliary names are numbers
above every name of `env` and of the line. -/
def elimNested (env : Env) (L np : Nat) (ts : List IndType) : Option Elim :=
  match elimLoop env (List.map IndType.name ts) np (lvlsFrom 0 L) (List.length ts + maxAux + 1)
      (ElimSt.mk .nil ts .nil (Nat.max (Env.maxName env) (maxNameTypes ts) + 1)) with
  | .some st => .some (Elim.mk st.done st.aux)
  | .none => .none

/-! ## Restoration -/

/-- What an auxiliary type or constructor stands for: `tpl`, which is
`J'.{lvls} ds` or `J'.c.{lvls} ds` (over the block's parameters), whose
head is `target`, with `jnp` parameters; `prop` is set when `J'` may be a
proposition. -/
structure AuxName where
  name : Nat
  tpl : Expr
  target : Nat
  jnp : Nat
  prop : Bool

/-- The auxiliary types and constructors. -/
def auxTable : List AuxD → List AuxName
  | .nil => .nil
  | .cons a as =>
    .cons (AuxName.mk a.name a.occ a.induct (List.length a.ds) a.prop)
      (List.map (fun (p : Prod Nat Nat) =>
          AuxName.mk p.1 (Expr.apps (.const p.2 a.lvls) a.ds) p.2 (List.length a.ds) a.prop) a.ctors ++
        auxTable as)

/-- Internal names of the auxiliary recursors and their final names. -/
def recTable : List AuxD → List Nat → List (Prod Nat Nat)
  | .cons a as, .cons r rs => .cons (a.recName, r) (recTable as rs)
  | _, _ => .nil

/-- The translation back: the auxiliary types and constructors, the
recursor names, and the block's number of parameters. -/
structure Restorer where
  table : List AuxName
  recs : List (Prod Nat Nat)
  np : Nat

def restorerOf (E : Elim) (rs : List Nat) (np : Nat) : Restorer :=
  Restorer.mk (auxTable E.aux) (recTable E.aux rs) np

def lookupAux (c : Nat) : List AuxName → Option AuxName
  | .nil => .none
  | .cons a as => if Nat.beq a.name c then .some a else lookupAux c as

def renameRec (c : Nat) : List (Prod Nat Nat) → Nat
  | .nil => c
  | .cons p ps => if Nat.beq p.1 c then p.2 else renameRec c ps

/-- `c.{ls} args`, `args` already translated: an auxiliary type or
constructor applied to the parameters `As` becomes its template with the
parameters instantiated by `As` (and the levels by `ls`); an auxiliary
recursor is renamed. -/
def restoreHead (R : Restorer) (c : Nat) (ls : List Level) (args : List Expr) : Expr :=
  match lookupAux c R.table with
  | .some a =>
    if Nat.ble R.np (List.length args) then
      Expr.apps (Expr.instRev (ltake R.np args) (Expr.instL ls a.tpl)) (ldrop R.np args)
    else Expr.apps (.const c ls) args
  | .none => Expr.apps (.const (renameRec c R.recs) ls) args

/-- The translation of `e` applied to the (translated) `args`. -/
def restoreSp (R : Restorer) : Expr → List Expr → Expr
  | .app f a, args => restoreSp R f (.cons (restoreSp R a .nil) args)
  | .const c ls, args => restoreHead R c ls args
  | .lam A b, args => Expr.apps (.lam (restoreSp R A .nil) (restoreSp R b .nil)) args
  | .pi A b, args => Expr.apps (.pi (restoreSp R A .nil) (restoreSp R b .nil)) args
  | .letE T v b, args =>
    Expr.apps (.letE (restoreSp R T .nil) (restoreSp R v .nil) (restoreSp R b .nil)) args
  | .proj s i e, args => Expr.apps (.proj s i (restoreSp R e .nil)) args
  | e, args => Expr.apps e args

/-- The translation (Lean's `restore_nested`). -/
def restore (R : Restorer) (e : Expr) : Expr := restoreSp R e .nil

/-- An iota rule of the eliminated block: a rule for an auxiliary
constructor becomes a rule for the constructor of `J'` it copies, whose
parameters are `J'`'s. -/
def restoreRule (R : Restorer) (r : RecRule) : RecRule :=
  match lookupAux r.ctor R.table with
  | .some a => RecRule.mk a.target a.jnp r.nfields (restore R r.rhs)
  | .none => RecRule.mk r.ctor r.nparams r.nfields (restore R r.rhs)

/-- Whether the inductive type `c` of a recursor of the eliminated block
stands for an external inductive type that may be a proposition: `J'`'s
flag for an auxiliary type, `false` for a type of the block. -/
def auxProp (R : Restorer) (c : Nat) : Bool :=
  match lookupAux c R.table with
  | .some a => a.prop
  | .none => false

/-- A constant's kind: the original types' blocks list the original types
only; an auxiliary recursor's inductive type is `J'`, and it may be a
proposition when the block or `J'` may be one. Its rules fire on `J'`'s
constructors at any levels, so when `J'` may be a proposition the major
premise may be a proof even though the block is not. When iota was typed
only for a recursor with this flag, the block's flag alone made the
judgment inconsistent; iota is now typed for every recursor
(`tests/NestedCollapse.lean`). -/
def restoreKind (R : Restorer) (orig : List Nat) : ConstKind → ConstKind
  | .induct np ni _ cs r p => .induct np ni orig cs r p
  | .recursor ri =>
    .recursor (RecInfo.mk
      (match lookupAux ri.induct R.table with
       | .some a => a.target
       | .none => ri.induct)
      ri.nparams ri.nmotives ri.nminors ri.nindices ri.k (ri.prop || auxProp R ri.induct)
      (List.map (restoreRule R) ri.rules))
  | k => k

/-- The constants of the eliminated block, translated: auxiliary types
and constructors are dropped, recursors renamed. -/
def restoreConsts (R : Restorer) (orig : List Nat) : List (Prod Nat ConstInfo) → List (Prod Nat ConstInfo)
  | .nil => .nil
  | .cons p ps =>
    (match lookupAux p.1 R.table with
     | .some _ => restoreConsts R orig ps
     | .none =>
       .cons (renameRec p.1 R.recs,
           ConstInfo.mk p.2.lparams (restore R p.2.type) p.2.value (restoreKind R orig p.2.kind))
         (restoreConsts R orig ps))

/-- The constants of the eliminated block (types, constructors, recursors). -/
def blockConsts (b : BlockD) (L : Nat) : List (Prod Nat ConstInfo) :=
  BlockD.typeConsts b L ++ BlockD.ctorConsts b L b.types ++ BlockD.recConstsFrom b L 0 b.types

/-- The constants a nested block adds. -/
def nestedConsts (ts : List IndType) (rs : List Nat) (E : Elim) (b : BlockD) (L : Nat) : List (Prod Nat ConstInfo) :=
  restoreConsts (restorerOf E rs (List.length b.params)) (List.map IndType.name ts) (blockConsts b L)

/-- The environment after a nested block. -/
def nestedEnv (ts : List IndType) (rs : List Nat) (E : Elim) (b : BlockD) (L : Nat) (env : Env) : Env :=
  BlockD.pushAll env (nestedConsts ts rs E b L)

/-! ## The admission rule -/

/-- The constructor types of a block line, translated. -/
def restoreInput (R : Restorer) (ts : List IndType) : List IndType :=
  List.map (fun (t : IndType) =>
    IndType.mk t.name t.type (List.map (fun (c : Prod Nat Expr) => (c.1, restore R c.2)) t.ctors) t.recName) ts

/-- The constructor names of a block line. -/
def lineCtorNames : List IndType → List Nat
  | .nil => .nil
  | .cons t ts => List.map Prod.fst t.ctors ++ lineCtorNames ts

/-- The names a nested block adds: its types, constructors, recursors and
auxiliary recursors. -/
def nestedNames (ts : List IndType) (rs : List Nat) (E : Elim) : List Nat :=
  List.map IndType.name ts ++ lineCtorNames ts ++ List.map IndType.recName ts ++ ltake (List.length E.aux) rs

/-- Every name of an auxiliary constant (types, constructors, internal
recursor names). -/
def auxAllNames (R : Restorer) : List Nat := List.map AuxName.name R.table ++ List.map Prod.fst R.recs

/-- No auxiliary constant is left in a translated constant (the kernel's
internal check after restoration). -/
def noAuxLeft (cs : List Nat) (ps : List (Prod Nat ConstInfo)) : Bool :=
  lall (fun (p : Prod Nat ConstInfo) =>
    !Expr.mentions cs p.2.type &&
      (match p.2.kind with
       | .recursor ri => lall (fun (r : RecRule) => !Expr.mentions cs r.rhs) ri.rules
       | _ => true)) ps

/-- Defense in depth after restoration (DESIGN.md §10): in the final
environment, each translated recursor type is a type, each translated
iota rule's left-hand side and reduct have a common type, each
constructor type as written is a type, and each nested occurrence
`fun params => J' Ds` is well typed. -/
structure NestedGenOK (env' : Env) (L : Nat) (R : Restorer) (ts : List IndType) (E : Elim) (b : BlockD) : Prop where
  recTypes : ∀ (dj : Nat) (t : TypeD), List.get? b.types dj = .some t →
    ∃ s, HasType env' (BlockD.recL b L) .nil (restore R (BlockD.recType b L dj t)) (.sort s)
  rules : ∀ (q dj : Nat) (c : CtorD) (t : TypeD), List.get? (BlockD.ctors b) q = .some (dj, c) →
    List.get? b.types dj = .some t →
    ∃ T, HasType env' (BlockD.recL b L)
        (pushTele .nil (List.map (restore R) (BlockD.prefixOf b L ++ BlockD.ruleFields b L c)))
        (restore R (BlockD.ruleLhs b L t c)) T ∧
      HasType env' (BlockD.recL b L)
        (pushTele .nil (List.map (restore R) (BlockD.prefixOf b L ++ BlockD.ruleFields b L c)))
        (restore R (BlockD.ruleBody b L q c)) T
  ctorTypes : ∀ (j k : Nat) (t : IndType) (c : Prod Nat Expr), List.get? ts j = .some t →
    List.get? t.ctors k = .some c → ∃ s, HasType env' L .nil c.2 (.sort s)
  occs : ∀ (k : Nat) (a : AuxD), List.get? E.aux k = .some a → ∃ T, HasType env' L .nil a.closed T

/-- A nested block is admissible (DESIGN.md §10 "Nested inductives"),
with elimination `E` and witnesses `b` for the eliminated block, and adds
`nestedConsts` (`nestedEnv`):

* `elim`, `nested`: `E` is the elimination, and it found nested
  occurrences;
* `uniform`, `ctorsTyped`: every occurrence of the block in the
  constructor types as written is uniform (Lean's
  `check_uniform_ind_occs`), and each constructor type as written is a
  type with the block's types as axioms (the parameters `Ds` of a nested
  occurrence need not survive in the eliminated block);
* `block`: the eliminated block is an admissible mutual block
  (`IndOK`, including its own defense in depth);
* `restored`: the user's constructor types are the translation of the
  checked ones;
* `names`, `fresh`, `noAux`: there are enough auxiliary recursor names,
  every new name is fresh and distinct, and no auxiliary constant
  survives the translation;
* `gen`: the translated constants are well typed in the final
  environment (`NestedGenOK`). -/
structure NestedOK (env : Env) (L np : Nat) (ts : List IndType) (rs : List Nat) (E : Elim) (b : BlockD) : Prop where
  elim : elimNested env L np ts = .some E
  nested : 0 < List.length E.aux
  names : List.length E.aux ≤ List.length rs
  uniform : lall (fun (t : IndType) =>
      lall (fun (c : Prod Nat Expr) => uniformOK (List.map IndType.name ts) np (BlockD.lv L) 0 0 c.2) t.ctors) ts = true
  ctorsTyped : ∀ (j k : Nat) (t : IndType) (c : Prod Nat Expr), List.get? ts j = .some t →
    List.get? t.ctors k = .some c → ∃ s, HasType (BlockD.axEnv ts L env) L .nil c.2 (.sort s)
  block : IndOK env L np E.types b
  restored : restoreInput (restorerOf E rs (List.length b.params)) (ltake (List.length ts) E.types) = ts
  fresh : freshNames env (nestedNames ts rs E) = true
  noAux : noAuxLeft (auxAllNames (restorerOf E rs (List.length b.params))) (nestedConsts ts rs E b L) = true
  gen : NestedGenOK (nestedEnv ts rs E b L env) L (restorerOf E rs (List.length b.params)) ts E b

/-! ## Replay -/

/-- What replay checks for each declaration (DESIGN.md §5,
per-declaration checks; §10; §10a) and the environment it builds. For
`AX`…`OPQ`: the name is fresh, the type is a type, the value has the
type, and a theorem's type is a proposition. (Distinct universe
parameters are automatic: parameters are positions.) An `IND` line under
`FEAT nested-inductive` is an ordinary block when the elimination finds no
nested occurrence, and a nested block (`NestedOK`) otherwise. -/
inductive DeclOK (env : Env) : Decl → Env → Prop where
  | ax {c U : Nat} {T : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) →
      DeclOK env (.ax c U T) (.cons (c, ConstInfo.mk U T .none .ax) env)
  | defn {c U : Nat} {T v : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) → HasType env U .nil v T →
      DeclOK env (.defn c U T v) (.cons (c, ConstInfo.mk U T (.some v) .defn) env)
  | thm {c U : Nat} {T v : Expr} :
      Env.find env c = .none → HasType env U .nil T (.sort .zero) → HasType env U .nil v T →
      DeclOK env (.thm c U T v) (.cons (c, ConstInfo.mk U T (.some v) .thm) env)
  | opq {c U : Nat} {T v : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) → HasType env U .nil v T →
      DeclOK env (.opq c U T v) (.cons (c, ConstInfo.mk U T .none .opq) env)
  | ind {L np : Nat} {ts : List IndType} {b : BlockD} :
      IndOK env L np ts b → DeclOK env (.ind L np ts) (BlockD.blockEnv b L env)
  | nindMutual {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD} :
      elimNested env L np ts = .some E → E.aux = .nil → IndOK env L np ts b →
      DeclOK env (.nind L np ts rs) (BlockD.blockEnv b L env)
  | nind {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD} :
      NestedOK env L np ts rs E b → DeclOK env (.nind L np ts rs) (nestedEnv ts rs E b L env)
  | quot : QuotOK env → DeclOK env .quot (BlockD.pushAll env quotConsts)

/-- Replaying a list of declarations, in order, from `env`: every
declaration is checked in the environment built by the ones before it. -/
inductive Replays : Env → List Decl → Env → Prop where
  | nil {env : Env} : Replays env .nil env
  | cons {env env' env'' : Env} {d : Decl} {ds : List Decl} :
      DeclOK env d env' → Replays env' ds env'' → Replays env (.cons d ds) env''

end Selfcheck
