/-
What the drivers share: a memory write that is faster to evaluate, and the
comparison of two reports, for the kernel.
-/

import Rust.Core

namespace RustValidate

/-! ## Writes

A read looks through every write made before it. `Rust.writeUsize` decides
two propositions for each; `writeUsize` tests two Booleans, and is the same
function (`writeUsize_eq`). The page tables' test runs a copy of the
translation that calls it, since a new table is 512 writes. -/

/-- Where a write of 8 bytes at `a` leaves memory: `new` in it, `old`
elsewhere. -/
def within {α : Type} (a x : Nat) (new old : α) : α :=
  @Bool.rec (fun _ => α) old (@Bool.rec (fun _ => α) new old (Nat.ble (a + 8) x)) (Nat.ble a x)

theorem within_eq {α : Type} (a x : Nat) (new old : α) :
    within a x new old = if a ≤ x ∧ x < a + 8 then new else old := by
  unfold within
  cases h : Nat.ble a x with
  | false =>
    rw [if_neg (fun (hc : a ≤ x ∧ x < a + 8) => by rw [Nat.ble_eq_true_of_le _ _ hc.1] at h; cases h)]
  | true =>
    cases h2 : Nat.ble (a + 8) x with
    | true => rw [if_neg (fun (hc : a ≤ x ∧ x < a + 8) => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hc.2 (Nat.le_of_ble_eq_true _ _ h2)))]
    | false =>
      have hc : a ≤ x ∧ x < a + 8 := ⟨Nat.le_of_ble_eq_true _ _ h,
        Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le _ _ hle] at h2; cases h2)⟩
      rw [if_pos hc]

/-- `Rust.writeUsize`, faster to evaluate. -/
def writeUsize (m : Rust.Mem) (a v : UInt64) : Rust.Out Rust.Mem :=
  if a.toNat = 0 then .ub
  else if a.toNat % 8 = 0 then
    let n := a.toNat
    .ok (fun x => within n x (Rust.byteOf v (x - n)) (m x))
  else .ub

theorem writeUsize_eq : writeUsize = Rust.writeUsize := by
  funext m a v
  unfold writeUsize Rust.writeUsize
  have h : (fun x => within a.toNat x (Rust.byteOf v (x - a.toNat)) (m x))
      = (fun x => if a.toNat ≤ x ∧ x < a.toNat + 8 then Rust.byteOf v (x - a.toNat) else m x) :=
    funext (fun x => within_eq _ _ _ _)
  show (if a.toNat = 0 then _ else if a.toNat % 8 = 0 then Rust.Out.ok (fun x => within a.toNat x (Rust.byteOf v (x - a.toNat)) (m x)) else _) = _
  rw [h]
  rfl

/-! ## Reports -/

def sameRow : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && sameRow s t
  | _, _ => false

def same : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: s, b :: t => sameRow a b && same s t
  | _, _ => false

end RustValidate
