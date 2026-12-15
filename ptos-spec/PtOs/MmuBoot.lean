/-!
# `Rel` at boot

`rel_boot` gives the refinement relation `Rel` for the state boot leaves,
from the facts about that state that the proofs here do not derive from
code (`ptos-spec/ASSUMPTIONS.md`, "Rust code vs. the model", item 2):

* the model state and the machine are `Good` (`init_good` in
  `Isolation.lean` derives this from `cpu_setup`'s register values, the
  boot tables in memory and an empty TLB);
* the translated memory is the machine's (`s.mem = armMem st.mem`);
* the ASID allocator is in its initial state (`ASIDS.init`, as
  `St.init` has it) and no ASID is in use in the model;
* the frame allocator's state satisfies `PoolInv` (`Frame.init_inv`
  proves this of the state `frame::init` leaves) and every frame of its
  pool is `free` in the model (the pool lies past the kernel image and the
  boot tables: a fact of the memory layout);
* no frame belongs to an address space (there is none yet);
* `BOOT_L1` is the model's kernel L1 frame.
-/

import PtOs.MmuRefine

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-- In `ASIDS.init` only ASID 0 (the kernel's) is marked. -/
theorem asidBit_init (c : Ctx) {id : Nat} (h0 : 0 < id) (h1 : id < 256) : asidBit (ASIDS.init c) id = false := by
  unfold asidBit
  rcases (show id / 64 = 0 ∨ id / 64 = 1 ∨ id / 64 = 2 ∨ id / 64 = 3 by omega) with e | e | e | e
  · rw [e]
    show Nat.testBit 1 (id % 64) = false
    have e1 : (1 : Nat) = 2 ^ 0 := rfl
    rw [e1, PtOs.FrameBits.testBit_two_pow]
    exact decide_eq_false (by omega)
  · rw [e]
    exact PtOs.FrameBits.testBit_zero_left _
  · rw [e]
    exact PtOs.FrameBits.testBit_zero_left _
  · rw [e]
    exact PtOs.FrameBits.testBit_zero_left _

theorem rel_boot {c : Ctx} {σ : Sys} {st : St} {s : State} (hg : Good σ s) (hmem : s.mem = armMem st.mem)
    (hA : st.ASIDS = ASIDS.init c) (hused : ∀ a, 0 < a → a < 256 → σ.asidUsed a = false)
    (hp : Frame.PoolInv c.frame st.POOL) (hpool : ∀ b, Frame.InPool st.POOL b → σ.owner (b / 4096) = .free)
    (hown : ∀ x q, (σ.owner x).belongs q = false) (hboot : c.BOOT_L1.toNat = σ.K.l1f * 4096) :
    Rel c σ st s := by
  refine ⟨hg, hmem, hp, fun b hb => hpool b hb.1, fun x q hx => ?_, fun id h0 h1 => ?_, hboot⟩
  · rw [hown x q] at hx
    cases hx
  · rw [hA, asidBit_init c h0 h1, hused id h0 h1]

/-- Live address spaces have distinct ASIDs: two handles with the same
`asid` are the same process's (`Inv.asid_inj`, which every step keeps;
`asid_alloc` hands out only an ASID whose bit is clear, which `AsidsOk`
makes one no live address space has). -/
theorem handle_asid_inj {c : Ctx} {σ : Sys} {st : St} {s : State} {p q : Nat} {P Q : Proc} {a b : AddressSpace}
    (hr : Rel c σ st s) (ha : Handle σ p P a) (hb : Handle σ q Q b) (e : a.asid = b.asid) : p = q :=
  hr.good.inv.asid_inj p q P Q ha.live hb.live (by rw [← ha.asid, ← hb.asid, e])

end PtOs.Mmu
