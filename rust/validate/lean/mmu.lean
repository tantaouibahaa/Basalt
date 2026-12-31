/-
The driver of the differential test of `PtOs.Generated.Mmu`
(`rust/validate`): it runs a list of calls on the translation and reports
what `harness/mmu.rs` reports for the compiled code.
-/

namespace PtOs.Mmu.Test

open PtOs.Mmu

inductive Op where
  | init (kernelEnd ramEnd : UInt64)
  | setAsids (u0 u1 u2 u3 free next : UInt64)
  | asidsFree
  | setTtbr0 (v : UInt64)
  | flushAsid (a : UInt8)
  | flushPage (a : UInt8) (va : UInt64)
  | icache (start len : UInt64)
  | blocks (start stop : UInt64)
  | consts (a : UInt64)
  | new (k : Nat)
  | drop (k : Nat)
  | map (k : Nat) (va : UInt64) (w x : Bool)
  | unmap (k : Nat) (va : UInt64)
  | translate (k : Nat) (va : UInt64)
  | info (k : Nat)

/-- A call, and the memory words and `BOOT_L2` entries to report after it. -/
structure Step where
  op : Op
  look : List Nat
  l2 : List Nat

/-! ## Memory

Reading memory after `n` writes takes `n` steps, and a new address space
writes 512 entries. After a call that makes or drops one, the pool's first
frames are put in a tree, which the evaluator fills in as it is read. It is
the same memory. -/

inductive Tree where
  | leaf (v : UInt8)
  | node (l r : Tree)

def Tree.of (m : Nat → UInt8) : Nat → Nat → Tree
  | 0, a => .leaf (m a)
  | d + 1, a => .node (Tree.of m d a) (Tree.of m d (a + 2 ^ d))

def Tree.get : Tree → Nat → Nat → UInt8
  | .leaf v, _, _ => v
  | .node l r, half, x =>
    @Bool.rec (fun _ => UInt8) (l.get (half / 2) x) (r.get (half / 2) (x - half)) (Nat.ble half x)

/-- `m`, with the `2 ^ 16` bytes from `base` in a tree. -/
def cache (m : Rust.Mem) (base : Nat) : Rust.Mem :=
  let t := Tree.of m 16 base
  fun x => @Bool.rec (fun _ => UInt8) (m x)
    (@Bool.rec (fun _ => UInt8) (t.get 32768 (x - base)) (m x) (Nat.ble (base + 65536) x)) (Nat.ble base x)

/-- The memory a run starts with: the initializers of `BOOT_L1` and
`BOOT_L2`, and the harness's pattern elsewhere. -/
def mem0 (l1 l2 : Nat) : Rust.Mem := fun x =>
  let entry := fun (table odd : Nat) =>
    UInt8.ofNat ((((x - table) / 8 + 1) * odd % 2 ^ 64) / 256 ^ ((x - table) % 8))
  if l1 ≤ x ∧ x < l1 + 4096 then entry l1 0x9e3779b97f4a7c15
  else if l2 ≤ x ∧ x < l2 + 4096 then entry l2 0xd6e8feb86659fd93
  else UInt8.ofNat (x * 37 + x / 4096 + 11)

def word (m : Rust.Mem) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (m a).toNat + 256 * word m (a + 1) k

/-! ## Calls -/

/-- The state, and the address spaces the calls use. -/
structure World where
  st : St
  s0 : Option AddressSpace
  s1 : Option AddressSpace
  s2 : Option AddressSpace

def World.get (w : World) : Nat → Option AddressSpace
  | 0 => w.s0
  | 1 => w.s1
  | _ => w.s2

def World.set (w : World) (k : Nat) (s : Option AddressSpace) : World :=
  match k with
  | 0 => { w with s0 := s }
  | 1 => { w with s1 := s }
  | _ => { w with s2 := s }

def bit (b : Bool) : Nat := if b = true then 1 else 0

def error (e : VmError) : Nat :=
  match e with
  | .OutOfMemory => 2
  | .NoAsid => 3
  | .BadAddress => 4
  | .AlreadyMapped => 5
  | .WriteExec => 6

/-- What a call reports (`0 :: result`, `[1]` for a panic, `[2]` for
undefined behaviour) and the state after it, if it returned. -/
def outcome {α : Type} (x : Rust.Out α) (f : α → List Nat × World) : List Nat × Option World :=
  match x with
  | .ok r => (0 :: (f r).1, .some (f r).2)
  | .panic => ([1], .none)
  | .ub => ([2], .none)

def unit (w : World) (x : Rust.Out (Unit × St)) : List Nat × Option World :=
  outcome x (fun r => ([], { w with st := r.2 }))

def value (w : World) (x : Rust.Out UInt64) : List Nat × Option World :=
  outcome x (fun r => ([r.toNat], w))

def onSpace (c : Ctx) (w : World) (k : Nat) (s : AddressSpace) (o : Op) : List Nat × Option World :=
  match o with
  | .drop _ => outcome (AddressSpace.drop c s w.st) (fun r => ([], { w with st := r.2.2 }.set k .none))
  | .map _ va wr ex => outcome (AddressSpace.map c s va { write := wr, exec := ex } w.st) (fun r =>
      ((match r.1 with | .ok pa => [0, pa.toNat] | .err e => [error e]), { w with st := r.2.2 }.set k (.some r.2.1)))
  | .unmap _ va => outcome (AddressSpace.unmap c s va w.st) (fun r =>
      ([bit r.1], { w with st := r.2.2 }.set k (.some r.2.1)))
  | .translate _ va => outcome (AddressSpace.translate c s va w.st) (fun r =>
      ((match r.1 with | .none => [0] | .some p => [1, p.1.toNat, bit p.2.write, bit p.2.exec]), { w with st := r.2 }))
  | .info _ => outcome (Rust.bind (AddressSpace.ttbr0 c s) (fun t => Rust.bind (AddressSpace.asid_ c s) (fun a =>
      Rust.bind (AddressSpace.mapped_pages c s) (fun n => Rust.Out.ok [t.toNat, a.toNat, n.toNat])))) (fun r => (r, w))
  | _ => ([0, 9], .some w)

def onSlot (c : Ctx) (w : World) (k : Nat) (o : Op) : List Nat × Option World :=
  match w.get k with
  | .none => ([0, 9], .some w)
  | .some s => onSpace c w k s o

def call (c : Ctx) (w : World) (o : Op) : List Nat × Option World :=
  match o with
  | .init k e =>
    outcome (PtOs.Frame.init c.frame (0, k) (0, c.frame.RAM_START) e { POOL := w.st.POOL, mem := w.st.mem }) (fun r =>
      ([], { w with st := { w.st with POOL := r.2.POOL, mem := r.2.mem } }))
  | .setAsids u0 u1 u2 u3 f n =>
    ([0], .some { w with st := { w.st with ASIDS := { used := Rust.Arr.ofList 0 [u0, u1, u2, u3], free := f, next := n } } })
  | .asidsFree => outcome (asids_free c w.st) (fun r => ([r.1.toNat], { w with st := r.2 }))
  | .setTtbr0 v => unit w (set_ttbr0 c v w.st)
  | .flushAsid a => unit w (tlb_flush_asid c a w.st)
  | .flushPage a va => unit w (tlb_flush_page c a va w.st)
  | .icache s l => unit w (sync_icache c s l w.st)
  | .blocks s e => unit w (unmap_boot_blocks c s e w.st)
  | .consts a => outcome (Rust.bind (normal_block c a) (fun n => Rust.bind (device_block c a) (fun d =>
      Rust.bind (kernel_ttbr0 c) (fun k => Rust.Out.ok (List.map UInt64.toNat [n, d, KERNEL_TEXT_PAGE c, KERNEL_DATA_PAGE c, MAIR c,
        TCR c, SCTLR_MMU_ON c, SCTLR_MMU_OFF c, USER_BASE c, USER_END c, PAGE_SIZE c, k]))))) (fun r => (r, w))
  | .new k =>
    (match w.get k with
    | .some _ => ([0, 9], .some w)
    | .none => outcome (AddressSpace.new c w.st) (fun r => match r.1 with
      | .ok s => ([0], { w with st := r.2 }.set k (.some s))
      | .err e => ([error e], { w with st := r.2 })))
  | .drop k => onSlot c w k o
  | .map k _ _ _ => onSlot c w k o
  | .unmap k _ => onSlot c w k o
  | .translate k _ => onSlot c w k o
  | .info k => onSlot c w k o

/-! ## Reports -/

def insn (i : Rust.Arm.Insn) : List Nat :=
  match i with
  | .dsbIshst => [0]
  | .dsbIsh => [1]
  | .isb => [2]
  | .tlbiVmalle1is => [3]
  | .icIalluis => [4]
  | .tlbiVae1is x => [10, x.toNat]
  | .tlbiAside1is x => [11, x.toNat]
  | .msrTtbr0 x => [12, x.toNat]
  | .dcCvau x => [13, x.toNat]
  | _ => [99]

def insns : List Rust.Arm.Insn → List Nat
  | [] => []
  | i :: l => insn i ++ insns l

def space (s : Option AddressSpace) : List Nat :=
  match s with
  | .none => [0]
  | .some a => [1, a.l1.toNat, a.asid.toNat, a.pages.toNat]

def report (c : Ctx) (words : List Nat) (s : Step) (w : World) : List Nat :=
  let log := insns w.st.asm
  let p := w.st.POOL
  let a := w.st.ASIDS
  log.length :: (log ++ (space w.s0 ++ (space w.s1 ++ (space w.s2 ++
    (List.map (fun i => (a.used i).toNat) [0, 1, 2, 3] ++ (List.map UInt64.toNat [a.free, a.next, p.start, p.«end», p.bump, p.free_list, p.free] ++
    (List.map (fun i => (p.used i).toNat) words ++ (List.map (fun x => word w.st.mem x 8) s.look ++
      List.map (fun i => word w.st.mem (c.BOOT_L2.toNat + 8 * i) 8) s.l2))))))))

def writesTables (o : Op) : Bool :=
  match o with
  | .new _ => true
  | .drop _ => true
  | _ => false

def runFrom (c : Ctx) (base : Nat) (words : List Nat) : List Step → World → List (List Nat)
  | [], _ => []
  | s :: rest, w =>
    match call c w s.op with
    | (r, .none) => [r]
    | (r, .some w1) =>
      let w2 : World := if writesTables s.op = true then { w1 with st := { w1.st with mem := cache w1.st.mem base } } else w1
      (r ++ report c words s w2) :: runFrom c base words rest { w2 with st := { w2.st with asm := [] } }

/-- One line per call, up to the first that does not return. -/
def run (ov : Rust.Overflow) (ramStart ramEnd l1 l2 l3 ctr : UInt64) (base : Nat) (words : List Nat) (steps : List Step) :
    List (List Nat) :=
  let c : Ctx := { ov := ov, BOOT_L1 := l1, BOOT_L2 := l2, BOOT_L3 := l3, CTR_EL0 := ctr,
                   frame := { ov := ov, RAM_START := ramStart, RAM_END := ramEnd } }
  runFrom c base words steps { st := St.init c (cache (mem0 l1.toNat l2.toNat) base), s0 := .none, s1 := .none, s2 := .none }

end PtOs.Mmu.Test
