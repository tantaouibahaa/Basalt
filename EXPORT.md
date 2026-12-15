# The environment export format, version 1.0

This document specifies a stable, line-based textual format for kernel
environments. A file in this format holds a sequence of **user-level
declarations**: axioms, definitions, theorems, opaques, inductive blocks and the
quotient initialisation. It also holds the hash-consed tables of names, levels
and expressions that those declarations refer to.

Any checker must be able to **replay** a file: start from the empty
environment, add every declaration in file order, re-check each one from
scratch, and reach a verdict. Two checkers that implement this document must
reach the same verdict on every file. The two in this repository are `kernel/`
and the independently written `checker2/`. Section 9 says exactly what "the
same verdict" means.

The data model is the one in `kernel/src/{name,level,expr,env}.rs`. The type
theory, meaning the typing, conversion and inductive rules, is Lean 4's as the
kernel implements it. This document fixes the *syntax*, the *replay
procedure*, and the few pieces of semantics that every checker must agree on
because later declarations depend on them: derived constant names and shapes,
literal rules, and the quotient types.

The key words MUST, MUST NOT, SHOULD and MAY are used as in RFC 2119.

---

## 1. Overview

```
PROVER-EXPORT 1 0            header: magic, major, minor
NS 1 0 "Nat"                 name table entry
LS 1 0                       level table entry
ES 0 1                       expression table entry
...
IND 0 0 1 1 0 2 2 1 3 2      declaration
...
EXPECTED                     optional, untrusted: derived constants for comparison
XREC ...
END                          end marker
```

* **One record per line.** A line holds tokens separated by exactly one space
  (U+0020). The first token is the line's *kind*.
* **Three hash-consed tables.** These are names, levels and expressions. Each
  entry has an explicit numeric id, and ids are dense and sequential per table.
  Every reference points to an entry defined on an *earlier* line, so a reader
  needs exactly one pass and one growable array per table.
* **Declarations reference table ids.** A declaration line contains no inline
  terms.
* **Recursors are not in the trusted part.** An `IND` line carries the
  inductive block as the user declared it. The checker generates the types,
  constructors and recursors itself. The generated constants MAY also appear in
  the untrusted `EXPECTED` section, which is used for differential testing.

The recommended file extension is `.pexp`. The encoding is UTF-8.

---

## 2. Lexical rules

1. The file MUST be valid UTF-8 and MUST NOT start with a byte-order mark.
2. Lines end with a single LF (U+000A). CR is not allowed anywhere outside an
   escape. The last line (`END`) MUST end with LF, and nothing may follow it.
3. Tokens are separated by **exactly one** space. Leading spaces, trailing
   spaces, doubled spaces and tabs are not allowed. Blank lines are not
   allowed.
4. A **comment line** is a line whose first character is `#`. It is allowed
   anywhere after the header line, including in the `EXPECTED` section, and
   readers ignore it entirely. Comments cannot appear at the end of other
   lines.
5. Kinds are case-sensitive ASCII upper-case words.
6. **Natural numbers** (`nat`) are written in decimal: `0`, or a non-zero digit
   followed by digits. There is no sign, no leading zero, no `_` and no
   exponent. Each field has a range (see 2.1). A value outside its range makes
   the line malformed.
7. **Strings** are a single token: `"`, then the escaped contents, then `"`.
   The contents contain no raw space, `"`, `\` or control character, so a line
   can always be split on spaces before strings are decoded. Escapes:

   | Character                                   | Written as                     |
   |---------------------------------------------|--------------------------------|
   | `\` (U+005C)                                | `\\`                           |
   | `"` (U+0022)                                | `\"`                           |
   | space (U+0020)                              | `\s`                           |
   | LF (U+000A)                                 | `\n`                           |
   | TAB (U+0009)                                | `\t`                           |
   | CR (U+000D)                                 | `\r`                           |
   | other U+0000–U+001F, U+007F, U+0080–U+009F  | `\u{h}`: lower-case hex, no leading zeros, e.g. `\u{0}`, `\u{1b}`, `\u{7f}` |
   | any other Unicode scalar value              | itself, raw UTF-8 (e.g. `α`, `→`) |

   This escaping is **canonical**: each character has exactly one
   representation. A reader MUST reject any other backslash sequence, including
   a `\u{...}` that names a character outside the three control ranges above,
   and any raw character that should have been escaped. Because of this rule,
   string equality is byte equality of the encoded tokens.

### 2.1 Field ranges

| Field                                                                | Range           |
|----------------------------------------------------------------------|-----------------|
| table ids, list counts                                               | 0 … 2³²−1       |
| numeric name parts (`NI`)                                            | 0 … 2⁶⁴−1       |
| de Bruijn indices (`EV`)                                             | 0 … 2³²−2 (Changelog 3) |
| projection indices (`EJ`), `nparams` and the `X…` counts            | 0 … 2³²−1       |
| Nat literals (`EN`)                                                  | unbounded       |

If a table grows beyond what an implementation can hold, that is a resource
failure (`RESOURCE`, §9), not a malformed file.

---

## 3. Grammar

ISO-14977-style EBNF. `SP` is one U+0020 and `NL` is one U+000A. `list(x)`
is a count followed by that many `x`. Lists are the only variable-length
construct, so every line can be parsed without lookahead.

```ebnf
file          = header , { feature-line | comment-line } , body , [ expected ] , end-line ;

header        = "PROVER-EXPORT" , SP , major , SP , minor , NL ;
major         = nat ;                         (* this document: 1 *)
minor         = nat ;                         (* this document: 0 *)
feature-line  = "FEAT" , SP , feature , NL ;
feature       = lower , { lower | digit | "-" } ;

body          = { table-line | decl-line | comment-line } ;
expected      = "EXPECTED" , NL , { table-line | expected-line | comment-line } ;
end-line      = "END" , NL ;
comment-line  = "#" , { any-char-except-NL } , NL ;

(* ---- tables ---- *)
table-line    = ( name-line | level-line | expr-line ) , NL ;

name-line     = "NS" , SP , nid , SP , nid , SP , string        (* id, prefix, string part *)
              | "NI" , SP , nid , SP , nid , SP , nat ;          (* id, prefix, numeric part *)

level-line    = "LS" , SP , lid , SP , lid                       (* succ *)
              | "LM" , SP , lid , SP , lid , SP , lid            (* max *)
              | "LI" , SP , lid , SP , lid , SP , lid            (* imax *)
              | "LP" , SP , lid , SP , nid ;                     (* param *)

expr-line     = "EV" , SP , eid , SP , nat                       (* bvar (de Bruijn index) *)
              | "ES" , SP , eid , SP , lid                       (* sort *)
              | "EC" , SP , eid , SP , nid , SP , list(lid)      (* const name levels *)
              | "EA" , SP , eid , SP , eid , SP , eid            (* app fn arg *)
              | "EL" , SP , eid , SP , binfo , SP , nid , SP , eid , SP , eid
                                                                 (* lam binfo binder-name type body *)
              | "EP" , SP , eid , SP , binfo , SP , nid , SP , eid , SP , eid
                                                                 (* pi  binfo binder-name type body *)
              | "EZ" , SP , eid , SP , nid , SP , eid , SP , eid , SP , eid
                                                                 (* let binder-name type value body *)
              | "EN" , SP , eid , SP , nat                       (* Nat literal *)
              | "ET" , SP , eid , SP , string                    (* String literal *)
              | "EJ" , SP , eid , SP , nid , SP , nat , SP , eid ;
                                                                 (* proj struct-name field-index expr *)
binfo         = "d" | "i" | "s" | "c" ;  (* default, implicit, strict implicit, inst implicit *)

(* ---- declarations ---- *)
decl-line     = ( axiom | definition | theorem | opaque | inductive | quot ) , NL ;
axiom         = "AX"  , SP , nid , SP , list(nid) , SP , eid ;                    (* name lparams type *)
definition    = "DEF" , SP , nid , SP , list(nid) , SP , eid , SP , eid , SP , hint ;
                                                              (* name lparams type value hint *)
theorem       = "THM" , SP , nid , SP , list(nid) , SP , eid , SP , eid ;         (* name lparams type value *)
opaque        = "OPQ" , SP , nid , SP , list(nid) , SP , eid , SP , eid ;         (* name lparams type value *)
inductive     = "IND" , SP , list(nid) , SP , nat , SP , list(ind-type) ;          (* lparams nparams types *)
ind-type      = nid , SP , eid , SP , list(ctor) ;                                 (* name type ctors *)
ctor          = nid , SP , eid ;                                                   (* name type *)
quot          = "QUOT" ;
hint          = "R" | "A" | "O" ;        (* regular, abbrev, opaque *)

(* ---- expected section (untrusted) ---- *)
expected-line = ( xind | xctor | xrec | xquot ) , NL ;
xind          = "XIND" , SP , nid , SP , list(nid) , SP , eid , SP , nat , SP , nat ,
                SP , list(nid) , SP , list(nid) , SP , flag , SP , flag , SP , flag ;
                (* name lparams type nparams nindices all ctors is-rec is-reflexive is-prop *)
xctor         = "XCTOR" , SP , nid , SP , list(nid) , SP , eid , SP , nid , SP , nat ,
                SP , nat , SP , nat ;
                (* name lparams type induct cidx nparams nfields *)
xrec          = "XREC" , SP , nid , SP , list(nid) , SP , eid , SP , list(nid) , SP , nid ,
                SP , nat , SP , nat , SP , nat , SP , nat , SP , flag , SP , list(rule) ;
                (* name lparams type all induct nparams nindices nmotives nminors k rules *)
rule          = nid , SP , nat , SP , eid ;                (* ctor nfields rhs *)
xquot         = "XQUOT" , SP , nid , SP , list(nid) , SP , eid , SP , qkind ;
qkind         = "type" | "mk" | "lift" | "ind" ;
flag          = "0" | "1" ;

(* ---- terminals ---- *)
list(x)       = nat , { SP , x } ;     (* the count, then exactly that many x *)
nid           = nat ;  lid = nat ;  eid = nat ;
nat           = "0" | nzdigit , { digit } ;
string        = '"' , { schar | escape } , '"' ;
schar         = ? any Unicode scalar value except '"', '\', U+0020,
                  U+0000–U+001F, U+007F–U+009F ? ;
escape        = "\\" , ( "\\" | '"' | "s" | "n" | "t" | "r" | "u{" , hex , { hex } , "}" ) ;
hex           = digit | "a" | "b" | "c" | "d" | "e" | "f" ;
lower         = "a" | … | "z" ;  digit = "0" | … | "9" ;  nzdigit = "1" | … | "9" ;
```

---

## 4. Tables

### 4.1 Ids

* **Names:** id `0` is predefined as the anonymous name. The first `NS`/`NI`
  line defines id `1`, the next defines `2`, and so on.
* **Levels:** id `0` is predefined as `zero`. The first `L*` line defines id
  `1`, and so on.
* **Expressions:** there is no predefined entry. The first `E*` line defines id
  `0`, and so on.

The id on a defining line MUST equal the next free id of its table. It is
written out anyway so that files are readable and so that a reader can detect a
lost or duplicated line. Every id a line *references* MUST already be defined.
A forward or self reference makes the line malformed. Because of these two
rules, the tables are acyclic and a reader can store them as plain arrays.

The three tables share no ids, and table lines may be interleaved freely with
each other and with declaration lines.

**Hash-consing.** A reader MUST NOT assume that structurally equal entries
have equal ids. An exporter SHOULD emit each distinct entry exactly once.
"Distinct" here compares binder names and binder infos too, because those are
part of the written line. Unused table entries are allowed but SHOULD NOT be
emitted.

### 4.2 Line kinds

| Kind  | Meaning                                         | Example                    | Reads as |
|-------|-------------------------------------------------|----------------------------|----------|
| `NS`  | `prefix.str`                                    | `NS 3 1 "succ"`            | name 3 = name 1 + `"succ"` |
| `NI`  | `prefix.num`                                    | `NI 9 8 2`                 | name 9 = name 8 + `2` (e.g. `_private.2`) |
| `LS`  | `succ l`                                        | `LS 1 0`                   | level 1 = `succ zero` = 1 |
| `LM`  | `max a b`                                       | `LM 4 2 3`                 | level 4 = `max l2 l3` |
| `LI`  | `imax a b`                                      | `LI 5 2 3`                 | level 5 = `imax l2 l3` |
| `LP`  | universe parameter                              | `LP 2 11`                  | level 2 = param named by name 11 (`u`) |
| `EV`  | bound variable (de Bruijn index, 0 = innermost) | `EV 11 0`                  | expr 11 = `#0` |
| `ES`  | `Sort l`                                        | `ES 0 1`                   | expr 0 = `Sort 1` (= `Type`) |
| `EC`  | constant with universe arguments                | `EC 24 12 1 2`             | expr 24 = `Eq.{u}` |
| `EA`  | application                                     | `EA 25 24 8`               | expr 25 = `(e24 e8)` |
| `EL`  | `fun (x : t) => b`                              | `EL 6 d 8 1 1`             | expr 6 = `fun (t : Nat) => Nat` |
| `EP`  | `(x : t) → b`                                   | `EP 23 i 13 19 22`         | expr 23 = `{α : Sort u} → e22` |
| `EZ`  | `let x : t := v; b`                             | `EZ 50 4 1 33 11`          | expr 50 = `let n : Nat := 2; #0` |
| `EN`  | Nat literal                                     | `EN 33 2`                  | expr 33 = `2` |
| `ET`  | String literal                                  | `ET 60 "hi\sthere\n"`      | expr 60 = `"hi there⏎"` |
| `EJ`  | projection: field *i* (0-based) of a structure  | `EJ 61 30 0 45`            | expr 61 = first field (index 0) of e45, whose type is the structure named by name 30 |

Notes:

* **No free variables.** Free variables (`fvar`) are checker-internal and are
  never exported. Lean's `mdata` is stripped by the exporter, and so is Lean's
  `nondep` flag on `let`.
* **Binder info** (`d`/`i`/`s`/`c`) and **binder names** (the `nid` in
  `EL`/`EP`/`EZ`) are carried only for display and round-tripping. **They are
  irrelevant to checking.** Expression equality is alpha-equivalence, which
  ignores both. A checker MUST NOT accept or reject a file because of them,
  except that an unknown binder-info letter makes the line malformed.
* **Binder names may be anonymous** (`0`). Constant names, declaration names
  and level-parameter names MUST NOT be anonymous.
* **Universe arguments.** The universe argument list of `EC` and the level
  parameters of a declaration are matched **by position**. Level-parameter
  *names* matter only within one declaration, to connect `LP` levels with that
  declaration's `lparams`.
* **Constant references.** An `EC` or `EJ` line may name a constant that does
  not exist yet. Constants are resolved when a declaration that uses the
  expression is checked (§6), not when the table line is read.

---

## 5. Declarations

Every declaration line is checked against the environment built from all
*preceding* declaration lines. If the check succeeds, the declaration's
constants are added to that environment. If it fails, replay stops (§9).

| Kind   | Fields                                   | Example                       | Adds |
|--------|------------------------------------------|-------------------------------|------|
| `AX`   | name, lparams, type                      | `AX 22 0 20`                  | axiom |
| `DEF`  | name, lparams, type, value, hint         | `DEF 5 0 4 18 R`              | definition |
| `THM`  | name, lparams, type, value               | `THM 17 0 38 41`              | theorem (type must be a `Prop`) |
| `OPQ`  | name, lparams, type, value               | `OPQ 23 0 1 33`               | opaque (value checked, never unfolded) |
| `IND`  | lparams, nparams, list of (type name, type, list of (ctor name, ctor type)) | `IND 0 0 1 1 0 2 2 1 3 2` | the types, constructors and recursors of the block |
| `QUOT` | (none)                                   | `QUOT`                        | `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` |

* **Reducibility hints** for `DEF` are `R` (regular), `A` (abbrev) and `O`
  (opaque). A regular definition's height is computed by the checker and is not
  exported. Hints guide the conversion heuristics only. A checker MAY ignore
  them, and they MUST NOT change the verdict. If a checker runs out of
  resources where another would not, it reports `RESOURCE`, not `REJECT`.
* **`IND` blocks.** An `IND` line describes one (possibly mutual) inductive
  block exactly as the user declared it. All types share `lparams` and the
  first `nparams` Pi binders. The checker validates the block (well-formedness,
  strict positivity, universe constraints) and then adds, in this order: every
  type of the block, every constructor in declaration order, and the
  recursor(s) described in §7.1. Generated recursors and auxiliary constants
  are **never** written as declaration lines. A file that contains, for
  example, a `DEF` named `Nat.rec` after the `Nat` block fails with
  "already declared".
* **Elaborator-generated constants** such as `casesOn`, `recOn`, `below`,
  `noConfusion` and structure projection functions are ordinary
  definitions or theorems. They are exported as `DEF`/`THM` lines like any
  other declaration.
* **Unsafe and partial declarations do not exist in the format.** An exporter
  MUST NOT emit Lean `unsafe` declarations. It emits a Lean `partial def` as the
  `OPQ` the Lean kernel itself sees.
* **`QUOT`** may appear at most once. It requires `Eq` to be present with the
  reference shape of §8.2. It adds exactly the four constants of §7.3. It does
  **not** add `Quot.sound`, which is an `AX` line (§8).

---

## 6. Ordering constraints

1. The header is the first line. All `FEAT` lines come directly after it.
2. Table ids are dense and sequential, and every referenced id is defined on an
   earlier line (§4.1).
3. **Declarations refer only to earlier declarations.** Every constant a
   declaration mentions must, when that declaration is checked, have been added
   by an earlier declaration line. "Added" includes the derived constants
   generated by earlier `IND` and `QUOT` lines. The only exception is inside an
   `IND` line: its constructor types may mention the types of the same block.
   Nothing can refer to itself or to later declarations, because the kernel has
   no recursive definitions. An exporter therefore emits declarations in a
   topological order. The canonical exporter (§10) uses the order in which the
   source environment added them.
4. Declaration names, including derived names, are unique across the whole
   file.
5. The declaration section ends at the first `EXPECTED` or `END` line. After
   `EXPECTED`, only table lines, `X…` lines and comments may appear, up to
   `END`. Table numbering continues across the `EXPECTED` line.
6. `END` is the last line. A file without `END` is truncated and therefore
   malformed. Because of this rule, a reader can tell a complete file from a cut
   one even if it never reads the `EXPECTED` section.

---

## 7. Semantics that every checker must share

### 7.1 Derived constants of an inductive block

Later declarations refer to generated constants by name, by universe position
and by argument position. Every checker MUST therefore generate them with
identical shapes, up to alpha-equivalence and renaming of level parameters.
The normative reference is the Lean 4 kernel (`src/kernel/inductive.cpp`). The
conventions are:

* For each type `T` of the block the checker adds `T : type`, each
  constructor `T.c`, and the recursor **`T.rec`**: all types first, then all
  constructors, then all recursors, each in block order (as in §5; Changelog 6).
  No other constants are added. `casesOn` and the rest are definitions in the file.
* **Recursor universe parameters:** if `T` eliminates into any sort ("large
  elimination"), the recursor's level parameters are `[u] ++ lparams`. Here
  `u` is a fresh motive universe, written first; its name is irrelevant. If `T`
  eliminates only into `Prop`, they are `lparams`. Large elimination is
  decided by Lean 4's rule: a type not in `Prop` always eliminates into any
  sort. A `Prop` type does if its block has a single type and that type either
  has no constructors, or has exactly one constructor each of whose fields is either itself a proof or appears among
  the indices of that constructor's result type (syntactic subsingleton
  elimination).
* **Recursor arguments, in order:** parameters; one motive per type of the
  block, in block order; one minor premise per constructor, all constructors of
  the first type, then of the second, and so on; the indices of `T`; the major
  premise `(t : T params indices)`. The result is `motive_T indices t`.
* **Motive** for type `Tj`: `(indices of Tj) → (t : Tj params indices) → Sort u`,
  or `→ Prop` without large elimination. Motive binders are implicit; this is
  display only.
* **Minor premise** for constructor `c`: first the fields of `c`. Then one
  inductive hypothesis per recursive field, in field order. A recursive field
  whose type is `(ys) → Tk params idx` gets the hypothesis
  `(ys) → motive_Tk idx (field ys)`. The result is
  `motive_T idx (c params fields)`.
* **Iota rules:** one per constructor, with `nfields` and a closed right-hand
  side `fun params motives minors fields => minor_c fields ihs`, where each
  `ih` is the recursor applied to the recursive field. This is the
  `RecursorRule` of `kernel/src/env.rs`.
* **K-like reduction** applies when `T` is in `Prop` and has exactly one
  constructor with zero fields.
* Derived metadata (`nindices`, `is_rec`, `is_reflexive`, `is_prop`, `cidx`,
  `nfields`, `nmotives`, `nminors`) is defined exactly as in
  `kernel/src/env.rs`.

### 7.2 Literals

* **Nat literals** (`EN`). A Nat literal can be typed only once the
  environment holds an inductive `Nat` of the **standard shape**: no level
  parameters, `nparams = 0`, no indices, alone in its block, type exactly
  `Sort (succ zero)`, and constructors exactly `[Nat.zero, Nat.succ]` with
  types `Nat` and `Nat → Nat`, compared up to alpha-equivalence. Before that, a
  declaration that uses a Nat literal is invalid. After that, `0` is
  definitionally `Nat.zero` and `n+1` is `Nat.succ n`. A checker MAY add
  big-number acceleration, but the results MUST agree with unfolding.
* **String literals** (`ET`) have the Lean 4 semantics: `"s"` is
  `String.mk [c₁, …]` with `Char.ofNat` code points. This requires `String`,
  `Char` and `List` of the standard Lean shapes. The kernel's string literals
  use a simpler `Char` (DESIGN.md §9b), not Lean's, so its replay treats `ET`
  as unsupported. A checker that does not implement them MUST
  report `UNSUPPORTED` for the first declaration that uses one, not `REJECT`.

### 7.3 Quotients

`QUOT` adds these constants. Binder infos are shown, but as everywhere they
are irrelevant.

```lean
Quot.{u}      : {α : Sort u} → (r : α → α → Prop) → Sort (max 1 u)   -- Changelog 1
Quot.mk.{u}   : {α : Sort u} → (r : α → α → Prop) → (a : α) → @Quot.{u} α r
Quot.lift.{u,v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
                  (∀ (a b : α), r a b → @Eq.{v} β (f a) (f b)) → @Quot.{u} α r → β
Quot.ind.{u}  : {α : Sort u} → {r : α → α → Prop} → {β : @Quot.{u} α r → Prop} →
                (mk : ∀ (a : α), β (@Quot.mk.{u} α r a)) → ∀ (q : @Quot.{u} α r), β q
```

It also enables the reduction `Quot.lift f h (Quot.mk r a) ⟶ f a`, and
likewise for `Quot.ind`.

---

## 8. Trust model

### 8.1 What the file is trusted for: nothing

* The checker **re-checks everything**: every table entry, every declaration
  type and value, every inductive block. It generates all derived constants
  itself. Nothing in the file is taken on faith. This includes the `EXPECTED`
  section, the reducibility hints, binder infos and the claimed relation
  between names.
* **What an `ACCEPT` verdict means:** every declaration in the file is
  well-typed in the environment built from the declarations before it, and the
  only assumptions are the axioms listed in the final summary.
* **What it does not mean:** that a theorem *named* `Fermat` states Fermat's
  theorem. Names and statements are whatever the file says. A user who relies
  on a result should look at the statement the checker prints for it. A
  checker SHOULD offer to print the type of any named constant after replay.

### 8.2 Axioms

Exactly three axioms are **standard**. They are allowed silently, but only if
their name *and* statement match the reference below, and only if the
constants their statements use were declared with the reference shapes:

| Axiom              | Reference statement |
|--------------------|---------------------|
| `propext`          | `∀ {a b : Prop}, Iff a b → @Eq.{1} Prop a b` |
| `Classical.choice` | `.{u} : {α : Sort u} → Nonempty.{u} α → α` |
| `Quot.sound`       | `.{u} : ∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → @Eq.{max 1 u} (@Quot.{u} α r) (@Quot.mk.{u} α r a) (@Quot.mk.{u} α r b)`, where `max 1 u` is exactly `LM` of `succ zero` and `u`, in that order (Changelog 1). This axiom is allowed only after `QUOT`. |

The reference inductives are:

| Inductive       | Reference declaration |
|-----------------|-----------------------|
| `Eq.{u}`        | `nparams = 2`. Type `{α : Sort u} → α → α → Prop`. Constructors `[Eq.refl : {α : Sort u} → (a : α) → @Eq.{u} α a a]` |
| `Iff`           | No level parameters, `nparams = 2`. Type `Prop → Prop → Prop`. Constructors `[Iff.intro : {a b : Prop} → (a → b) → (b → a) → Iff a b]` |
| `Nonempty.{u}`  | `nparams = 1`. Type `Sort u → Prop`. Constructors `[Nonempty.intro : {α : Sort u} → α → Nonempty.{u} α]` |

"Match" means alpha-equivalence after renaming level parameters by position,
with the same number of level parameters.

**Every other `AX` line is a non-standard axiom.** This includes an axiom with
a standard name but a different statement, and `sorryAx`. A non-standard
axiom is checked like any other declaration: its type must be a type. It does
**not** make the verdict `REJECT`. Instead, the checker MUST list every
non-standard axiom, by name and statement, in its **final summary**, so that
the user sees each extra assumption. A checker SHOULD offer a strict mode in
which any non-standard axiom turns the verdict into `REJECT`.

`OPQ` declarations are not axioms, because their values are checked.

---

## 9. Replay, verdicts and forward compatibility

### 9.1 Verdicts

| Verdict       | When |
|---------------|------|
| `ACCEPT`      | Every line was read and every declaration checked. The summary lists the number of declarations and every non-standard axiom. |
| `REJECT`      | The first offending line is **malformed** (it violates §2–§6) or is a declaration that is **invalid** (it fails type checking). The report gives the line number, the declaration name if there is one, and an error code. |
| `UNSUPPORTED` | A version, feature, line kind or construct this checker does not implement. See 9.2. |
| `RESOURCE`    | A time, memory or implementation-size limit was hit. |

The first offending line determines the verdict. A checker that parses or
checks out of order, for example in parallel, MUST still report the earliest
offending line in file order. Replay never skips a line and never continues
after an offence.

**"Same verdict"** across checkers means the same class (`ACCEPT` or
`REJECT`), and for `REJECT` the same line number. Error codes and messages may
differ. `UNSUPPORTED` and `RESOURCE` are not verdicts about the file, so
differential testing ignores runs that end in them.

### 9.2 Unknown things are fatal

* **Unknown line kind:** the checker MUST stop with `UNSUPPORTED` at that line.
  A reader MUST NOT skip lines it does not understand. A skipped line could be
  an `AX` of a future syntax, or a declaration that later lines depend on. This
  rule applies in the `EXPECTED` section too, for every reader that reads that
  section.
* **Header:** a different magic string is `REJECT` (malformed). A `major`
  version the checker does not implement is `UNSUPPORTED`. A `minor` version
  newer than the checker's is allowed: the checker proceeds, and the
  unknown-kind rule catches anything it cannot handle.
* **`FEAT` lines** announce features that reuse existing line kinds with new
  meaning. A checker that does not recognise a feature word MUST report
  `UNSUPPORTED` before checking anything. If a file uses a feature-gated
  construct without the matching `FEAT` line, it is invalid **for every
  checker**, including checkers that implement the feature. Because of this
  rule, old and new checkers never return opposite verdicts. Version 1.0
  defines no feature words. Registered so far: `nested-inductive` (§9.3).
* **Known but unimplemented** constructs, such as `ET` or `QUOT` in a checker
  that lacks them, give `UNSUPPORTED` at the first declaration that needs them,
  never `REJECT`.

### 9.3 Evolving the format

* **Within a major version, the meaning of an existing line kind never
  changes.** New capabilities arrive as a **minor** bump that adds either a new
  line kind or a new `FEAT` word. Anything that changes or removes the meaning
  of an existing line requires a new **major** version.
* **Quotients** are already part of 1.0: the line kind `QUOT` is defined in §7.3.
  A checker that does not implement it reports `UNSUPPORTED` on it. `kernel/`
  implements it (Changelog 2).
* **Nested inductives** (for example, a constructor field of type `List T`) are
  planned for **1.1**. They reuse the `IND` line unchanged, because the user's
  declaration looks the same. A file containing a nested block must therefore
  start with `FEAT nested-inductive`. A 1.0 checker reports `UNSUPPORTED`.
  Without the `FEAT` line, a nested occurrence is a strict-positivity failure
  for every checker. Version 1.1 will also fix the names of the auxiliary
  recursors (`T.rec_1`, `T.rec_2`, … in Lean 4's order) as additional derived
  constants under §7.1.
* New `X…` kinds may be added to the expected section in a minor version.

---

## 10. The `EXPECTED` section (optional, untrusted)

After the declarations, an exporter MAY write `EXPECTED` and then the derived
constants that *its* kernel generated. The constant kinds are `XIND` for
inductive types, `XCTOR` for constructors, `XREC` for recursors and `XQUOT`
for quotient constants. The section may also contain new table lines for the
terms these constants need. This section exists for **differential testing**
of two kernels.

* A checker MAY ignore the section. It still has to see `END` (§6.6), and if it
  does read the section it MUST apply the unknown-kind rule there.
* A checker that compares MUST compare each `X…` line against the constant of
  that name in its own replayed environment. Terms are compared by
  alpha-equivalence after renaming level parameters by position. All other
  fields must be equal. A missing constant or any difference is reported as an
  **expected-mismatch**. An expected-mismatch is a disagreement between two
  kernels that needs investigating. It is not by itself a verdict about the
  user's declarations, and it MUST NOT turn `REJECT` into `ACCEPT`.
* The exporter SHOULD list every derived constant of every `IND` and `QUOT`
  line, in declaration order: for each block, the `XIND` lines, then the
  `XCTOR` lines, then the `XREC` lines. A checker MAY report derived constants
  that have no `X…` line.

### Canonical exporter output (SHOULD)

The canonical output makes files byte-for-byte reproducible:

1. Emit the header, then `FEAT` lines in lexicographic order.
2. Emit declarations in the order the source environment added them.
3. Before each declaration line, emit every name, level and expression it needs
   that has not been emitted yet. Use a **post-order, left-to-right** walk in
   the order the fields appear on the line. Each sub-entry is emitted before
   the entry that uses it. A name's prefix comes before the name, and children
   come in field order. For example, `EP` walks binder name, then type, then
   body, and `EC` walks the name, then its levels in order.
4. Emit `EXPECTED` entries in the same way, then `END`.
5. Emit no comments.

The example below is in canonical order, apart from its comments.

---

## 11. Worked example: `Nat`, `Nat.add`, `Eq`, and a theorem

The source, in Lean notation:

```lean
inductive Nat : Type
  | zero : Nat
  | succ (n : Nat) : Nat

def Nat.add : (n : Nat) → (m : Nat) → Nat :=
  fun n m => Nat.rec.{1} (fun t => Nat) n (fun k ih => Nat.succ ih) m

inductive Eq.{u} : {α : Sort u} → (a : α) → (b : α) → Prop      -- nparams = 2
  | refl : {α : Sort u} → (a : α) → @Eq α a a

theorem two_add_two : @Eq.{1} Nat (Nat.add 2 2) 4 := @Eq.refl.{1} Nat 4
```

`Nat.add` uses `Nat.rec`, which never appears as a declaration: the checker
generated it when it checked the `IND` line for `Nat`. The theorem checks by
unfolding `Nat.add`, by iota reduction on literals, and by the conversion
`2 ≡ Nat.succ 1` of §7.2.

```text
PROVER-EXPORT 1 0
# ---- inductive Nat ----
NS 1 0 "Nat"
LS 1 0
ES 0 1
NS 2 1 "zero"
EC 1 1 0
NS 3 1 "succ"
NS 4 0 "n"
EP 2 d 4 1 1
IND 0 0 1 1 0 2 2 1 3 2
# ---- def Nat.add ----
NS 5 1 "add"
NS 6 0 "m"
EP 3 d 6 1 1
EP 4 d 4 1 3
NS 7 1 "rec"
EC 5 7 1 1
NS 8 0 "t"
EL 6 d 8 1 1
EA 7 5 6
EV 8 1
EA 9 7 8
NS 9 0 "k"
NS 10 0 "ih"
EC 10 3 0
EV 11 0
EA 12 10 11
EL 13 d 10 1 12
EL 14 d 9 1 13
EA 15 9 14
EA 16 15 11
EL 17 d 6 1 16
EL 18 d 4 1 17
DEF 5 0 4 18 R
# ---- inductive Eq ----
NS 11 0 "u"
NS 12 0 "Eq"
NS 13 0 "α"
LP 2 11
ES 19 2
NS 14 0 "a"
NS 15 0 "b"
ES 20 0
EP 21 d 15 8 20
EP 22 d 14 11 21
EP 23 i 13 19 22
NS 16 12 "refl"
EC 24 12 1 2
EA 25 24 8
EA 26 25 11
EA 27 26 11
EP 28 d 14 11 27
EP 29 i 13 19 28
IND 1 11 2 1 12 23 1 16 29
# ---- theorem two_add_two ----
NS 17 0 "two_add_two"
EC 30 12 1 1
EA 31 30 1
EC 32 5 0
EN 33 2
EA 34 32 33
EA 35 34 33
EA 36 31 35
EN 37 4
EA 38 36 37
EC 39 16 1 1
EA 40 39 1
EA 41 40 37
THM 17 0 38 41
EXPECTED
# ---- derived constants of Nat (those of Eq omitted here for brevity) ----
XIND 1 0 0 0 0 1 1 2 2 3 1 0 0
XCTOR 2 0 1 1 0 0 0
XCTOR 3 0 2 1 1 0 1
NS 18 0 "motive"
EP 42 d 8 1 19
NS 19 0 "zero"
EC 43 2 0
EA 44 11 43
NS 20 0 "succ"
NS 21 0 "n_ih"
EV 45 2
EA 46 45 11
EV 47 3
EA 48 10 8
EA 49 47 48
EP 50 d 21 46 49
EP 51 d 4 1 50
EA 52 47 11
EP 53 d 8 1 52
EP 54 d 20 51 53
EP 55 d 19 44 54
EP 56 i 18 42 55
EL 57 d 20 51 8
EL 58 d 19 44 57
EL 59 i 18 42 58
EA 60 8 11
EC 61 7 1 2
EA 62 61 47
EA 63 62 45
EA 64 63 8
EA 65 64 11
EA 66 60 65
EL 67 d 4 1 66
EL 68 d 20 51 67
EL 69 d 19 44 68
EL 70 i 18 42 69
XREC 7 1 11 56 1 1 1 0 0 1 2 0 2 2 0 59 3 1 70
END
```

### Key to the example

Names: 1 `Nat`, 2 `Nat.zero`, 3 `Nat.succ`, 4 `n`, 5 `Nat.add`, 6 `m`,
7 `Nat.rec`, 8 `t`, 9 `k`, 10 `ih`, 11 `u`, 12 `Eq`, 13 `α`, 14 `a`, 15 `b`,
16 `Eq.refl`, 17 `two_add_two`, 18 `motive`, 19 `zero`, 20 `succ`, 21 `n_ih`.
Levels: 0 `zero` (predefined), 1 `succ zero`, 2 `u`.

Expressions:

| Expr | Term |
|------|------|
| 0  | `Sort 1` |
| 1  | `Nat` |
| 2  | `(n : Nat) → Nat` |
| 4  | `(n : Nat) → (m : Nat) → Nat` |
| 5  | `Nat.rec.{1}` |
| 6  | `fun t => Nat` (the motive) |
| 8  | `#1` |
| 11 | `#0` |
| 14 | `fun k ih => Nat.succ ih` |
| 18 | the body of `Nat.add` |
| 19 | `Sort u` |
| 20 | `Prop` |
| 23 | `{α : Sort u} → α → α → Prop` |
| 29 | `{α : Sort u} → (a : α) → @Eq α a a` |
| 38 | `@Eq.{1} Nat (Nat.add 2 2) 4` |
| 41 | `@Eq.refl.{1} Nat 4` |

Note the reuse that hash-consing gives: in expr 16, the `m` (`#0` under two
binders) is the same entry, 11, as the `ih` in expr 12, and as the `α` that is
the type of `a` in `Eq`'s type (expr 22).

How some of the declaration lines decode:

* `IND 0 0 1 1 0 2 2 1 3 2`: no level parameters; `nparams = 0`; one type,
  named 1 with type expr 0; two constructors, (name 2, type 1) and
  (name 3, type 2).
* `IND 1 11 2 1 12 23 1 16 29`: level parameters `[u]`; `nparams = 2`; one
  type, `Eq` with type 23; one constructor, `Eq.refl` with type 29.
* `XREC 7 1 11 56 1 1 1 0 0 1 2 0 2 2 0 59 3 1 70`:
  `Nat.rec.{u} : {motive : Nat → Sort u} → motive Nat.zero →
  ((n : Nat) → motive n → motive (Nat.succ n)) → (t : Nat) → motive t`.
  The remaining fields are `all = [Nat]`, `induct = Nat`, `nparams = 0`,
  `nindices = 0`, `nmotives = 1`, `nminors = 2` and `k = 0`. There are two
  rules:
  * `Nat.zero`: 0 fields, rhs 59 = `fun motive zero succ => zero`.
  * `Nat.succ`: 1 field, rhs 70 =
    `fun motive zero succ n => succ n (Nat.rec.{u} motive zero succ n)`.

Replaying this file gives `ACCEPT`. The summary lists 4 declarations and no
non-standard axioms. Suppose the `EXPECTED` section were dropped and
`NS 18 0 "cheat"` and `AX 18 0 20` were inserted just before `END` (Changelog 4).
They declare `axiom cheat : Prop`. The file would still be accepted, and the
summary would then report `non-standard axiom: cheat : Prop`.

---

## Changelog

Changes made while implementing `export/` against the kernel. Each is
referenced from the text it changes. The format version stays 1.0.

1. **`Quot` lives in `Sort (max 1 u)`** (§7.3, §8.2). The kernel
   (`kernel/src/quot.rs`) gives `Quot.{u}` the type
   `{α : Sort u} → (α → α → Prop) → Sort (max 1 u)`, not Lean 4's `Sort u`.
   The data model is authoritative here, so §7.3 now says so. As a
   consequence, the reference statement of `Quot.sound` uses `@Eq.{max 1 u}`:
   with `@Eq.{u}` it would not type-check. The other quotient constants are
   unchanged. The kernel's `Declaration::QuotInit` (no arguments) is exactly
   the `QUOT` line.
2. **`QUOT` is implemented** (§9.3): the sentence saying both checkers report
   `UNSUPPORTED` on it was out of date for `kernel/`.
3. **`EV` indices range over 0 … 2³²−2** (§2.1). The kernel caches each
   term's loose-bound-variable range (`index + 1`) in a `u32`, so the index
   2³²−1 cannot be represented. `EV n 4294967295` is malformed.
4. **Worked example** (§11): `NS 22 0 "cheat"` could not be inserted before
   `EXPECTED`, because names 18–21 are defined inside the `EXPECTED` section,
   so the next free name id there is 18 (§4.1). The example now drops the
   section and uses id 18.
5. **Clarifications** of the reader rules (no change for well-formed files):
   * A first token of the form `[A-Z][A-Z0-9-]*` that is not a kind known to
     the reader is an *unknown line kind* (`UNSUPPORTED`, §9.2). Any other
     first token is malformed. A known kind in the wrong place (a declaration
     after `EXPECTED`, an `X…` line before it, `FEAT` after the first body
     line, a second `EXPECTED`) is malformed.
   * "MUST NOT be anonymous" (§4.2) is a syntactic rule: an `EC`, `EJ` or
     `LP` line, a declaration name, a level-parameter list, an inductive type
     or constructor name, or a name field of an `X…` line that references
     name `0` is malformed. Binder names may still be `0`.
   * A raw CR is malformed in comment lines too (§2 rule 2). Comments may
     contain any other character, including TAB.
   * A missing `END` is reported on the line after the last line. A last
     line without its LF is malformed on that line.
   * A `REJECT` for an `IND` line names the block's first type; for `QUOT`,
     `Quot`.
   * Implementation limits of the reference reader (`RESOURCE`, §9.1):
     names deeper than 1 000 components, levels nested deeper than 1 000 and
     expressions nested deeper than 10 000. The kernel recurses on term
     structure, so unbounded nesting would exhaust the stack.
6. **Order of derived constants** (§7.1): the first bullet of §7.1 read as if
   each type were followed by its own constructors and recursor. §5, the
   `EXPECTED` order of §10 and the kernel all use "all types, then all
   constructors, then all recursors"; §7.1 now says the same. Names are unique,
   so the order affects nothing else.

* **Changelog 7 — nested inductives implemented by `kernel/`.** `FEAT
  nested-inductive` is accepted by the `export/` reader. The writer emits it
  whenever a block contains a constructor-field application of an outside
  constant to a block type (a syntactic over-approximation). Replay rejects a
  nested block with code `NonPositive` when the `FEAT` line is missing, as
  §9.3 requires. (`checker2/` now implements the feature too: Changelog 9.)
* **Changelog 8 — kernel resource limits.** The kernel now reports
  pathologically deep terms with the error code `DeepRecursion` (a
  recursion-depth budget, and universe levels nested deeper than 512) instead
  of exhausting the stack; replay maps it to `RESOURCE` (§9.1), not `REJECT`.
* **Changelog 9 — nested inductives implemented by `checker2/`.** It
  accepts `FEAT nested-inductive` (repeated `FEAT` lines are allowed) and
  checks nested blocks as DESIGN.md §10 describes, with the auxiliary
  recursors `T.rec_1`, `T.rec_2`, … (`T` the first type of the block,
  numbered in the order the auxiliary types are created; nesting through a
  type of a mutual block `J` creates one auxiliary type per type of `J`'s
  block, in that block's order). Its verdicts agree with the kernel's on
  the case files `checker2/tests/cases/{nested,lean_nested}_*.export`.
