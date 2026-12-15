-- `rfl`, `decide` and `cases` on propositions about numerals that mention a
-- local only where it does not matter. Both kernels evaluate `Nat`
-- operations with big integers only on terms without free variables
-- (DESIGN.md §9a), so `(PAGE_SIZE c - 1).toNat = 4095`, with `c` an
-- ignored argument, used to be evaluated in unary by the elaborator (and
-- would have been by the kernel). The tactics now close such subterms
-- first (unfold `PAGE_SIZE c` to `4096`, reduce `(Perms.mk w x).write` to
-- `w`) and evaluate the closed proposition.
import UInt

structure Ctx where
  ov : Bool
  base : UInt64

def PAGE_SIZE (_ : Ctx) : UInt64 := (4096 : UInt64)
def UXN (_ : Ctx) : UInt64 := ((1 : UInt64) <<< (54 : UInt64))
def PXN (c : Ctx) : UInt64 := UXN c >>> (1 : UInt64)

-- Closed: these always worked.
theorem closed_sub : (4096 - 1 : UInt64).toNat = 4095 := rfl
theorem closed_shl : ((1 : UInt64) <<< 54).toNat = 2 ^ 54 := by decide

theorem page_mask (c : Ctx) : (PAGE_SIZE c - 1).toNat = 4095 := by rfl
theorem page_mask' (c : Ctx) : (PAGE_SIZE c - 1).toNat = 4095 := by decide
theorem uxn (c : Ctx) : (UXN c).toNat = 18014398509481984 := by decide
theorem uxn' (c : Ctx) : (UXN c).toNat = 2 ^ 54 := by decide
theorem pxn (c : Ctx) : (PXN c).toNat = 2 ^ 53 := by decide
theorem not_mask (c : Ctx) : (~~~(PAGE_SIZE c - 1)).toNat = 18446744073709547520 := by decide
theorem in_conj (c : Ctx) (x : UInt64) : (PAGE_SIZE c - 1).toNat = 4095 ∧ x = x := ⟨by decide, rfl⟩

-- Bit lists whose value ignores one field of a structure.
structure Perms where
  write : Bool
  exec : Bool

def b2n (b : Bool) : Nat := if b then 1 else 0

def bitsVal : List Bool → Nat
  | [] => 0
  | b :: l => 2 * bitsVal l + b2n b

def pageLo (p : Perms) : List Bool :=
  [true, true, true, false, false, false, true, !p.write, true, true, true, true]

theorem pageLo_valid (r : Perms) : bitsVal (pageLo r) &&& 1 = 1 := by
  cases r with
  | mk w x => cases w <;> rfl

theorem pageLo_valid' (r : Perms) : bitsVal (pageLo r) &&& 1 = 1 := by
  cases r with
  | mk w x => cases w <;> decide

theorem pageLo_valid_cases (w x : Bool) (h : bitsVal (pageLo ⟨w, x⟩) &&& 1 = 0) : False := by
  cases w <;> cases h

theorem pageLo_ne (x : Bool) (h : bitsVal (pageLo ⟨true, x⟩) ||| 4096 = 0) : False := by
  cases h

theorem pageLo_absurd (x : Bool) (h : bitsVal (pageLo ⟨true, x⟩) &&& 1 = 0) : False :=
  absurd h (by decide)
