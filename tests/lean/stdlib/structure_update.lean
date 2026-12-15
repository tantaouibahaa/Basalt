-- Fields of a structure update that the update does not touch are
-- unchanged by `rfl`, however expensive the updated field is to compare.
-- The kernel's same-head shortcut used to run out of depth comparing
-- `p.a + 4096` with `p.a` (through `UInt64`, `BitVec` and unary `Nat`)
-- instead of unfolding the projection (DESIGN.md §8).
import UInt

structure P where
  a : UInt64
  b : UInt64

def P.getB (p : P) : UInt64 := p.b

example (p : P) : ({ p with a := p.a + 4096 }).b = p.b := rfl
example (p : P) : ({ p with a := p.a + 4096 }).b = p.b := by rfl
example (p : P) : P.getB { p with a := p.a + 4096 } = P.getB p := rfl
example (p : P) : ({ p with a := p.a * 3 + 4096 }).b = ({ p with a := p.a - 4096 }).b := rfl

-- The shape from pt-os's frame allocator (`ptos-spec/PtOs/Generated/Frame.lean`).
structure Ctx where
  ov : Bool
  RAM_START : UInt64

def FRAME_SIZE (_c : Ctx) : UInt64 := (4096 : UInt64)

structure Pool where
  start : UInt64
  «end» : UInt64
  bump : UInt64
  free_list : UInt64
  free : UInt64
  used : Nat → UInt64

example (c : Ctx) (p : Pool) : ({ p with bump := p.bump + FRAME_SIZE c }).free = p.free := rfl
example (c : Ctx) (p : Pool) : ({ p with bump := p.bump + FRAME_SIZE c }).used = p.used := rfl
example (c : Ctx) (p : Pool) :
    ({ { p with bump := p.bump + FRAME_SIZE c } with free := p.free + 1 }).free_list = p.free_list := rfl

-- `decide` with a free variable whose instance still reduces.
example (c : Ctx) : ¬(FRAME_SIZE c).toNat = 0 := by decide
