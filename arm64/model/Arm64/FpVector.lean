/-!
# The test-vector evaluator for the SIMD&FP pair extension

`runFpVector` evaluates a vector of the `fppair` class and of the SIMD&FP
classes `simdq`, `simddup`, `fppost` and `fppre` (`arm64/VECTORS.md`
version 1.1, recorded under QEMU) against the extensions of `FpExt.lean`:
`STP`/`LDP Dt1, Dt2` and `Qt1, Qt2` with a signed offset, and
`decodeSimd`'s forms. A vector is the
core `Vector` of `Vector.lean` plus its `Q<n>` items.

The words are executed by `xexec`, which is `xstep` after the fetch
(`xstep_of_fetch_ok`): an `FpPair` word runs `execFpPair`, a `SimdOp` word
`execSimd`, every other word the core model's `execWord`. The core state is compared with `checkState`
(the core evaluator's comparison), and the vector registers with
`checkQs`: every `Q<n>` the vector lists in PRE or POST must hold its
expected value. Unlisted vector registers are unspecified (0 in the
pre-state, never compared). `fppair` vectors use flat memory; a vector
that lists `TTBR0_EL1` makes `runFpVector` false.
-/

import Arm64.Vector
import Arm64.FpExt

namespace Arm64

/-- A vector with SIMD&FP registers: `(n, value)` for each `Q<n>` item. -/
structure FpVector where
  base : Vector
  preQ : List (Nat × BitVec 128)
  postQ : List (Nat × BitVec 128)

def findQ (n : Nat) : List (Nat × BitVec 128) → Option (BitVec 128)
  | [] => .none
  | (m, v) :: l => if m == n then .some v else findQ n l

def fpPreState (v : FpVector) : XState :=
  { core := preState v.base, V := fun i => optD (findQ i.val v.preQ) 0 }

/-- One fetched word, as `xstep` executes it. -/
def xexec (tr : Translator) (w : BitVec 32) (x : XState) : XStepResult :=
  match decodeFpPair w with
  | .none =>
    (match decodeSimd w with
    | .none => XStepResult.ofCore (execWord false tr w x.core) x.V
    | .some j =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execSimd tr j x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩)
  | .some i =>
    if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
    else match execFpPair tr i x with
      | .ok x' => .normal x'
      | .exc e => .exception e ⟨takeException x.core e, x.V⟩

/-- `xstep` is the fetch followed by `xexec`. -/
theorem xstep_of_fetch_ok (x : XState) (w : BitVec 32) (hf : fetch (translate x.core) x.core = .ok w) :
    xstep x = xexec (translate x.core) w x := by
  unfold xstep
  rw [hf]
  rfl

/-- Run the words over flat memory; stop at an exception or an `ERET`. -/
def xrunInsns : List (BitVec 32) → XState → XState
  | [], x => x
  | w :: ws, x =>
    match xexec flatTranslator w x with
    | .exception _ x' => x'
    | .normal x' => if isEret w then x' else xrunInsns ws x'

/-- Every listed vector register below `k` has its expected value. -/
def checkQs (v : FpVector) (x : XState) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (if h : k < 32 then cmpOpt (findQ k v.postQ) (findQ k v.preQ) .none (x.V ⟨k, h⟩) else true) &&
      checkQs v x k

/-- Run an `fppair` vector and compare with its expected post-state. -/
def runFpVector (v : FpVector) : Bool :=
  let el := optD (findScalar 2 v.base.pre) 0
  if 2 ≤ el then false else
  if (findSys .TTBR0_EL1 v.base.pre).isSome then false else
  let x := xrunInsns v.base.insns (fpPreState v)
  checkState v.base x.core && checkQs v x 32

end Arm64
