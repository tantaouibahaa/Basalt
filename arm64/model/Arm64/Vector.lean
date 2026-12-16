/-!
# The test-vector evaluator

`runVector : Vector → Bool` evaluates one test vector in the format of
`arm64/VECTORS.md` (version 1.0; vectors with the `Q` items of 1.1 are
evaluated by `FpVector.lean`) against the model: it builds the pre-state
(§6.1), runs the vector's instructions with `execWord` (the words are
given, not fetched, §4), stops after the last one, at an exception or at
an `ERET` (§5), and compares the result with the expected post-state (§6.2) on every specified item that is not `UNCHECKED`.

Conventions of the evaluator (where VECTORS.md leaves a choice):

* Unspecified pre-state items are 0 (EL0, SPSel 0, PC 0, system
  registers 0, memory 0). A vector whose correct execution reads one of
  them is not applicable (§6.1); `EL` 2 or 3 makes `runVector` false.
* Without `SYS TTBR0_EL1` in the pre-state, memory is flat
  (`flatTranslator`); with it, accesses use the model's own translation
  (`translate`).
* With translation on, if the last instruction branched (the PC is not
  the old PC + 4), the instruction fetch at the target is performed for
  its faults: the recorded runs continue to the branch target, so a
  non-executable or unmapped target shows up as an Instruction Abort in
  the post-state.
* Memory is compared at every byte the pre- or post-state lists. Writes
  outside those bytes are not detected (the memory is a function).
-/

import Arm64.Exec

namespace Arm64

/-- The system registers the vector format names. -/
inductive SysName where
  | TPIDR_EL1
  | ELR_EL1
  | SPSR_EL1
  | ESR_EL1
  | FAR_EL1
  | VBAR_EL1
  | SCTLR_EL1
  | TCR_EL1
  | MAIR_EL1
  | TTBR0_EL1

def SysName.idx : SysName → Nat
  | .TPIDR_EL1 => 0
  | .ELR_EL1 => 1
  | .SPSR_EL1 => 2
  | .ESR_EL1 => 3
  | .FAR_EL1 => 4
  | .VBAR_EL1 => 5
  | .SCTLR_EL1 => 6
  | .TCR_EL1 => 7
  | .MAIR_EL1 => 8
  | .TTBR0_EL1 => 9

def SysName.get (r : SysRegs) : SysName → BitVec 64
  | .TPIDR_EL1 => r.TPIDR_EL1
  | .ELR_EL1 => r.ELR_EL1
  | .SPSR_EL1 => r.SPSR_EL1
  | .ESR_EL1 => r.ESR_EL1
  | .FAR_EL1 => r.FAR_EL1
  | .VBAR_EL1 => r.VBAR_EL1
  | .SCTLR_EL1 => r.SCTLR_EL1
  | .TCR_EL1 => r.TCR_EL1
  | .MAIR_EL1 => r.MAIR_EL1
  | .TTBR0_EL1 => r.TTBR0_EL1

def SysName.set (r : SysRegs) (v : BitVec 64) : SysName → SysRegs
  | .TPIDR_EL1 => { r with TPIDR_EL1 := v }
  | .ELR_EL1 => { r with ELR_EL1 := v }
  | .SPSR_EL1 => { r with SPSR_EL1 := v }
  | .ESR_EL1 => { r with ESR_EL1 := v }
  | .FAR_EL1 => { r with FAR_EL1 := v }
  | .VBAR_EL1 => { r with VBAR_EL1 := v }
  | .SCTLR_EL1 => { r with SCTLR_EL1 := v }
  | .TCR_EL1 => { r with TCR_EL1 := v }
  | .MAIR_EL1 => { r with MAIR_EL1 := v }
  | .TTBR0_EL1 => { r with TTBR0_EL1 := v }

/-- A `PRE`/`POST` item. -/
inductive Item where
  | X (n : Nat) (v : BitVec 64)
  | NZCV (v : Nat)
  | DAIF (v : Nat)
  | EL (v : Nat)
  | SPSEL (v : Nat)
  | PC (v : BitVec 64)
  | SYS (r : SysName) (v : BitVec 64)
  | MEM (a : BitVec 64) (bytes : List Nat)

/-- The name of an `UNCHECKED` item. -/
inductive ItemName where
  | X (n : Nat)
  | NZCV
  | DAIF
  | EL
  | SPSEL
  | PC
  | SYS (r : SysName)

structure Vector where
  insns : List (BitVec 32)
  /-- The reserved X registers (SP is always reserved). -/
  reserved : List Nat
  pre : List Item
  post : List Item
  unchecked : List ItemName

/-! ## Lookups -/

def findX (n : Nat) : List Item → Option (BitVec 64)
  | [] => .none
  | .X m v :: l => if m == n then .some v else findX n l
  | _ :: l => findX n l

/-- The value of a scalar item kind (`k`: 0 NZCV, 1 DAIF, 2 EL, 3 SPSEL). -/
def findScalar (k : Nat) : List Item → Option Nat
  | [] => .none
  | .NZCV v :: l => if k == 0 then .some v else findScalar k l
  | .DAIF v :: l => if k == 1 then .some v else findScalar k l
  | .EL v :: l => if k == 2 then .some v else findScalar k l
  | .SPSEL v :: l => if k == 3 then .some v else findScalar k l
  | _ :: l => findScalar k l

def findPC : List Item → Option (BitVec 64)
  | [] => .none
  | .PC v :: l => .some v
  | _ :: l => findPC l

def findSys (r : SysName) : List Item → Option (BitVec 64)
  | [] => .none
  | .SYS q v :: l => if q.idx == r.idx then .some v else findSys r l
  | _ :: l => findSys r l

/-- The `k`-th element of a list, if there is one. -/
def nthOpt : List Nat → Nat → Option Nat
  | [], _ => .none
  | x :: _, 0 => .some x
  | _ :: xs, k + 1 => nthOpt xs k

/-- The byte at `a` if a `MEM` item covers it. -/
def findMem (a : BitVec 64) : List Item → Option Nat
  | [] => .none
  | .MEM b bytes :: l =>
    (match nthOpt bytes (a - b).toNat with
     | .some x => .some x
     | .none => findMem a l)
  | _ :: l => findMem a l

def memIn (l : List Nat) (n : Nat) : Bool := match l with
  | [] => false
  | x :: xs => x == n || memIn xs n

def isUnchecked (k : ItemName) : List ItemName → Bool
  | [] => false
  | j :: l =>
    (match k, j with
     | .X a, .X b => a == b
     | .NZCV, .NZCV => true
     | .DAIF, .DAIF => true
     | .EL, .EL => true
     | .SPSEL, .SPSEL => true
     | .PC, .PC => true
     | .SYS a, .SYS b => a.idx == b.idx
     | _, _ => false) || isUnchecked k l

/-- `fill(n)`, the default of an unlisted general register. -/
def fill (n : Nat) : BitVec 64 := BitVec.ofNat 64 (0x5a5a5a5a5a5a5a00 + n)

/-! ## The pre-state -/

def zeroSys : SysRegs :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def preSys (pre : List Item) : List SysName → SysRegs
  | [] => zeroSys
  | r :: rs => match findSys r pre with
    | .some v => r.set (preSys pre rs) v
    | .none => preSys pre rs

def allSys : List SysName :=
  [.TPIDR_EL1, .ELR_EL1, .SPSR_EL1, .ESR_EL1, .FAR_EL1, .VBAR_EL1, .SCTLR_EL1, .TCR_EL1, .MAIR_EL1, .TTBR0_EL1]

def optD {α : Type} (o : Option α) (d : α) : α := match o with
  | .some a => a
  | .none => d

def preState (v : Vector) : State :=
  let p := v.pre
  { R := fun i => optD (findX i.val p) (fill i.val)
    SP_EL0 := 0
    SP_EL1 := 0
    PC := optD (findPC p) 0
    PSTATE := { N := nbit (optD (findScalar 0 p) 0) 3, Z := nbit (optD (findScalar 0 p) 0) 2,
                C := nbit (optD (findScalar 0 p) 0) 1, V := nbit (optD (findScalar 0 p) 0) 0,
                D := nbit (optD (findScalar 1 p) 0) 3, A := nbit (optD (findScalar 1 p) 0) 2,
                I := nbit (optD (findScalar 1 p) 0) 1, F := nbit (optD (findScalar 1 p) 0) 0,
                EL := if optD (findScalar 2 p) 0 == 1 then .EL1 else .EL0,
                SPSel := optD (findScalar 3 p) 0 == 1, IL := false }
    sys := preSys p allSys
    mem := fun a => BitVec.ofNat 8 (optD (findMem a p) 0)
    excl := .none
    tlb := [] }

/-- The translator of a vector: the model's walk if the pre-state lists
`TTBR0_EL1`, else flat memory. -/
def vecTranslator (translated : Bool) (s : State) : Translator :=
  if translated then translate s else flatTranslator

def isEret (w : BitVec 32) : Bool := match decode w with
  | .ERET => true
  | _ => false

/-- Run the instructions; the final state. -/
def runInsns (translated : Bool) : List (BitVec 32) → State → State
  | [], s => s
  | w :: ws, s =>
    match execWord false (vecTranslator translated s) w s with
    | .exception _ s' => s'
    | .normal s' =>
      if isEret w then s'
      else match ws with
        | [] =>
          if translated && s'.PC != s.PC + 4 then
            (match fetch (vecTranslator translated s') s' with
             | .exc e => takeException s' e
             | .ok _ => s')
          else s'
        | _ :: _ => runInsns translated ws s'

/-! ## Comparison -/

/-- Compare a specified item: expected `post`, else `pre`, else `dflt`
(`none`: unspecified, not compared). -/
def cmpOpt {α : Type} [BEq α] (post pre dflt : Option α) (actual : α) : Bool :=
  match post with
  | .some e => e == actual
  | .none => match pre with
    | .some e => e == actual
    | .none => match dflt with
      | .some e => e == actual
      | .none => true

def checkXs (v : Vector) (s : State) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let n := k
    let ok := memIn v.reserved n || isUnchecked (.X n) v.unchecked ||
      cmpOpt (findX n v.post) (findX n v.pre) (.some (fill n)) (s.rX n)
    ok && checkXs v s k

def checkSys (v : Vector) (s : State) : List SysName → Bool
  | [] => true
  | r :: rs =>
    (isUnchecked (.SYS r) v.unchecked || cmpOpt (findSys r v.post) (findSys r v.pre) .none (r.get s.sys)) &&
      checkSys v s rs

/-- The bytes of a pre-state `MEM` item, from address `a` on: each holds
its `POST` value if the post-state lists one, else its pre-state value
(`MEM` items of one list do not overlap, VECTORS.md §3, so the item is
the byte's only pre-state value). -/
def checkPreBytes (v : Vector) (s : State) (a : BitVec 64) : List Nat → Bool
  | [] => true
  | x :: xs => optD (findMem a v.post) x == (s.mem a).toNat && checkPreBytes v s (a + 1) xs

/-- The bytes of a post-state `MEM` item hold their values. -/
def checkPostBytes (s : State) (a : BitVec 64) : List Nat → Bool
  | [] => true
  | x :: xs => x == (s.mem a).toNat && checkPostBytes s (a + 1) xs

/-- Every byte listed in a `MEM` item of `items` has its expected value
(`post`: the items are the post-state's). -/
def checkMemItems (v : Vector) (s : State) (post : Bool) : List Item → Bool
  | [] => true
  | .MEM a bytes :: l =>
    (if post then checkPostBytes s a bytes else checkPreBytes v s a bytes) && checkMemItems v s post l
  | _ :: l => checkMemItems v s post l

def checkState (v : Vector) (s : State) : Bool :=
  let sc (k : Nat) (nm : ItemName) (actual : Nat) (dflt : Option Nat) : Bool :=
    isUnchecked nm v.unchecked || cmpOpt (findScalar k v.post) (findScalar k v.pre) dflt actual
  checkXs v s 31 &&
  sc 0 .NZCV s.nzcvBits (.some 0) &&
  sc 1 .DAIF s.daifBits .none &&
  sc 2 .EL s.elNat .none &&
  sc 3 .SPSEL (b2n s.PSTATE.SPSel) .none &&
  (isUnchecked .PC v.unchecked || cmpOpt (findPC v.post) (findPC v.pre) .none s.PC) &&
  checkSys v s allSys &&
  checkMemItems v s false v.pre &&
  checkMemItems v s true v.post

/-- Run a vector and compare with its expected post-state. -/
def runVector (v : Vector) : Bool :=
  let el := optD (findScalar 2 v.pre) 0
  if 2 ≤ el then false else
  let translated := (findSys .TTBR0_EL1 v.pre).isSome
  checkState v (runInsns translated v.insns (preState v))

/-! ## Diagnostics -/

/-- The items on which the model disagrees with a vector, as codes:
`n < 31` for `Xn`, 31 NZCV, 32 DAIF, 33 EL, 34 SPSEL, 35 PC,
`40 + SysName.idx` for system registers, 100 for memory. Empty iff
`runVector` is true (for EL 0 or 1). -/
def vectorDiffs (v : Vector) : List Nat :=
  let s := runInsns (findSys .TTBR0_EL1 v.pre).isSome v.insns (preState v)
  let sc (k : Nat) (nm : ItemName) (actual : Nat) (dflt : Option Nat) : Bool :=
    isUnchecked nm v.unchecked || cmpOpt (findScalar k v.post) (findScalar k v.pre) dflt actual
  let xs := xsBad v s 31
  let rest : List Nat :=
    (if sc 0 .NZCV s.nzcvBits (.some 0) then [] else [31]) ++
    (if sc 1 .DAIF s.daifBits .none then [] else [32]) ++
    (if sc 2 .EL s.elNat .none then [] else [33]) ++
    (if sc 3 .SPSEL (b2n s.PSTATE.SPSel) .none then [] else [34]) ++
    (if isUnchecked .PC v.unchecked || cmpOpt (findPC v.post) (findPC v.pre) .none s.PC then [] else [35]) ++
    sysBad v s allSys ++
    (if checkMemItems v s false v.pre && checkMemItems v s true v.post then [] else [100])
  xs ++ rest
where
  xsBad (v : Vector) (s : State) : Nat → List Nat
    | 0 => []
    | k + 1 =>
      let ok := memIn v.reserved k || isUnchecked (.X k) v.unchecked ||
        cmpOpt (findX k v.post) (findX k v.pre) (.some (fill k)) (s.rX k)
      (if ok then [] else [k]) ++ xsBad v s k
  sysBad (v : Vector) (s : State) : List SysName → List Nat
    | [] => []
    | r :: rs =>
      (if isUnchecked (.SYS r) v.unchecked || cmpOpt (findSys r v.post) (findSys r v.pre) .none (r.get s.sys)
       then [] else [40 + r.idx]) ++ sysBad v s rs

/-- The final state of a vector's run (for inspection with `#reduce`). -/
def vectorFinal (v : Vector) : State :=
  runInsns (findSys .TTBR0_EL1 v.pre).isSome v.insns (preState v)

end Arm64
