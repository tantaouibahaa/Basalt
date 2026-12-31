/-
The driver of the differential test of `PtOs.Generated.Frame`
(`rust/validate`): it runs a list of calls on the translation and reports
what `harness/frame.rs` reports for the compiled code. It reads memory byte
by byte itself, without the semantics under test (`Rust.le64`, ...).
-/

namespace PtOs.Frame.Test

open PtOs.Frame

inductive Op where
  | init (k0 k1 t0 t1 e : UInt64)
  | alloc
  | tryFree (pa : UInt64)
  | free (pa : UInt64)
  | stats
  | poke (a v : Nat)

/-- A call, and the addresses of the memory words to report after it. -/
structure Step where
  op : Op
  look : List Nat

def mem0 : Rust.Mem := fun x => UInt8.ofNat (x * 37 + x / 4096 + 11)

def poke (m : Rust.Mem) (a v : Nat) : Rust.Mem :=
  fun x => if a ≤ x ∧ x < a + 8 then UInt8.ofNat (v / 256 ^ (x - a)) else m x

def word (m : Rust.Mem) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (m a).toNat + 256 * word m (a + 1) k

def state (words : List Nat) (st : St) : List Nat :=
  st.POOL.start.toNat :: st.POOL.«end».toNat :: st.POOL.bump.toNat :: st.POOL.free_list.toNat
    :: st.POOL.free.toNat :: List.map (fun w => (st.POOL.used w).toNat) words

/-- What a call reports (`0 :: result`, `[1]` for a panic, `[2]` for
undefined behaviour) and the state after it, if it returned. -/
def outcome {α : Type} (show_ : α → List Nat) (x : Rust.Out (α × St)) : List Nat × Option St :=
  match x with
  | .ok r => (0 :: show_ r.1, .some r.2)
  | .panic => ([1], .none)
  | .ub => ([2], .none)

def step (c : Ctx) (o : Op) (st : St) : List Nat × Option St :=
  match o with
  | .init k0 k1 t0 t1 e => outcome (fun _ => []) (init c (k0, k1) (t0, t1) e st)
  | .alloc => outcome (fun r => match r with | .none => [0] | .some pa => [1, pa.toNat]) (alloc_frame c st)
  | .tryFree pa => outcome (fun r => match r with
      | .ok _ => [0] | .err .BadFrame => [1] | .err .DoubleFree => [2]) (try_free_frame c pa st)
  | .free pa => outcome (fun _ => []) (free_frame c pa st)
  | .stats => outcome (fun (r : FrameStats) => [r.total.toNat, r.free.toNat]) (frame_stats c st)
  | .poke a v => ([0], .some { st with mem := poke st.mem a v })

def runFrom (c : Ctx) (words : List Nat) : List Step → St → List (List Nat)
  | [], _ => []
  | s :: rest, st =>
    match step c s.op st with
    | (r, .none) => [r]
    | (r, .some st') =>
      (r ++ (state words st' ++ List.map (fun a => word st'.mem a 8) s.look)) :: runFrom c words rest st'

/-- One line per call, up to the first that does not return. -/
def run (ov : Rust.Overflow) (ramStart ramEnd : UInt64) (words : List Nat) (steps : List Step) : List (List Nat) :=
  let c : Ctx := { ov := ov, RAM_START := ramStart, RAM_END := ramEnd }
  runFrom c words steps (St.init c mem0)

def sameRow : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && sameRow s t
  | _, _ => false

def same : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: s, b :: t => sameRow a b && same s t
  | _, _ => false

end PtOs.Frame.Test
