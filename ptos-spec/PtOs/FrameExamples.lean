/-!
# The translated frame allocator, run

Concrete runs of `PtOs.Generated.Frame` on the `virt` board with overflow
checks on, evaluated by the kernel: a check of the translation against
what the Rust code is expected to do, independent of the proofs. The
kernel image ends at `0x4100_0000` and its code at `0x4010_0000`
(made-up but plausible values), so the pool starts at `0x4100_0000`.
-/

import PtOs.Generated.Frame

namespace PtOs.Frame.Examples

open PtOs.Frame

def C : Ctx := Ctx.virt .panic

/-- The value a call returned, if it returned. -/
def res {α : Type} (x : Rust.Out (α × St)) : Option α :=
  match x with
  | .ok a => Option.some a.1
  | _ => Option.none

/-- The state after a call (the initial state if it did not return). -/
def stOf {α : Type} (x : Rust.Out (α × St)) : St :=
  match x with
  | .ok a => a.2
  | _ => St.init C (fun _ => 0)

def got (x : Option (Option UInt64)) (v : UInt64) : Bool :=
  match x with
  | .some (.some a) => decide (a = v)
  | _ => false

def s0 : St := St.init C (fun _ => 0)
def s1 : St := stOf (init C (0x40080000, 0x41000000) (0x40080000, 0x40100000) 0x60000000 s0)
def s2 : St := stOf (alloc_frame C s1)
def s3 : St := stOf (alloc_frame C s2)
def s4 : St := stOf (try_free_frame C 0x41000000 s3)

theorem bit_second_frame : Pool.bit C 0x40001000 = .ok (0, 2) := rfl
theorem init_start : s1.POOL.start = 0x41000000 := by decide
theorem init_end : s1.POOL.«end» = 0x60000000 := by decide
/-- The first two frames come from the bump pointer. -/
theorem alloc_first : got (res (alloc_frame C s1)) 0x41000000 = true := by decide
theorem alloc_second : got (res (alloc_frame C s2)) 0x41001000 = true := by decide
theorem free_ok : (match try_free_frame C 0x41000000 s3 with | .ok (.ok _, _) => true | _ => false) = true := by decide
theorem free_double :
    (match try_free_frame C 0x41000000 s4 with | .ok (.err .DoubleFree, _) => true | _ => false) = true := by decide
theorem free_misaligned :
    (match try_free_frame C 0x41000008 s4 with | .ok (.err .BadFrame, _) => true | _ => false) = true := by decide
theorem free_never_allocated :
    (match try_free_frame C 0x41002000 s4 with | .ok (.err .BadFrame, _) => true | _ => false) = true := by decide
theorem free_below_pool :
    (match try_free_frame C 0x40000000 s4 with | .ok (.err .BadFrame, _) => true | _ => false) = true := by decide
/-- A freed frame comes back from the free list (its link read from memory). -/
theorem alloc_reuses : got (res (alloc_frame C s4)) 0x41000000 = true := by decide
theorem free_frame_double_panics : (match free_frame C 0x41000000 s4 with | .panic => true | _ => false) = true := by decide

/-- A stray write makes the free list's link point at a frame in use
(`0x4100_1000`)… -/
def s5 : St := { s4 with mem := fun x => if x = 0x41000001 then 0x10 else if x = 0x41000003 then 0x41 else 0 }
def s6 : St := stOf (alloc_frame C s5)
theorem corrupt_first : got (res (alloc_frame C s5)) 0x41000000 = true := by decide
/-- …and the next `alloc_frame` refuses it (the `assert!`) instead of
handing out the frame twice. -/
theorem corrupt_panics : (match alloc_frame C s6 with | .panic => true | _ => false) = true := by decide

end PtOs.Frame.Examples
