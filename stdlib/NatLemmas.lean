/-!
# Nat lemmas

Order, multiplication, division and modulus, powers of two, shifts and the
bitwise operations, as needed by `Fin`, `BitVec`, `UInt*` and `Int`.

`Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor` and `Nat.xor` are the kernel's
fuelled reference loops (DESIGN.md §9a). Division and modulus are
characterized once by `Nat.div_add_mod`/`Nat.mod_lt` (Prelude) and the
uniqueness lemma `Nat.div_mod_unique`; every other division fact follows
from those. The three bitwise operations are instances of one loop,
`Nat.bitwiseLoop f`, whose lemmas are proved once for any bit function `f`.
-/

namespace Nat

/-! ## Order -/

theorem le_antisymm {a b : Nat} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by omega
theorem lt_of_lt_of_le {a b c : Nat} (h₁ : a < b) (h₂ : b ≤ c) : a < c := by omega
theorem lt_of_le_of_lt {a b c : Nat} (h₁ : a ≤ b) (h₂ : b < c) : a < c := by omega
theorem lt_trans {a b c : Nat} (h₁ : a < b) (h₂ : b < c) : a < c := by omega
theorem le_of_lt {a b : Nat} (h : a < b) : a ≤ b := by omega
theorem lt_succ_self (n : Nat) : n < n + 1 := by omega
theorem pos_of_ne_zero {n : Nat} (h : n ≠ 0) : 0 < n := by omega
theorem ne_of_gt {a b : Nat} (h : b < a) : a ≠ b := by omega
theorem ne_of_lt {a b : Nat} (h : a < b) : a ≠ b := by omega
theorem pos_of_lt {a b : Nat} (h : a < b) : 0 < b := by omega
theorem eq_zero_or_pos (n : Nat) : n = 0 ∨ 0 < n := by omega
theorem le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by omega
theorem lt_or_eq_of_le {a b : Nat} (h : a ≤ b) : a < b ∨ a = b := by omega
theorem sub_zero (n : Nat) : n - 0 = n := rfl
theorem add_sub_cancel_left (n m : Nat) : n + m - n = m := by omega
theorem sub_add_cancel' {n m : Nat} (h : m ≤ n) : m + (n - m) = n := by omega
theorem sub_lt_self {a b : Nat} (h₁ : 0 < a) (h₂ : a ≤ b) : b - a < b := by omega
theorem sub_le (a b : Nat) : a - b ≤ a := by omega
theorem le_succ_of_le {a b : Nat} (h : a ≤ b) : a ≤ b + 1 := by omega
theorem le_of_lt_succ {a b : Nat} (h : a < b + 1) : a ≤ b := by omega
theorem lt_succ_of_le {a b : Nat} (h : a ≤ b) : a < succ b := succ_le_succ h
theorem succ_pos (n : Nat) : 0 < n + 1 := by omega
theorem lt_add_one_iff {a b : Nat} : a < b + 1 ↔ a ≤ b := ⟨fun h => by omega, fun h => by omega⟩

/-! ## Multiplication -/

theorem mul_le_mul_right {n m : Nat} (k : Nat) (h : n ≤ m) : n * k ≤ m * k := by
  rw [mul_comm n k, mul_comm m k]
  exact mul_le_mul_left k h

theorem mul_le_mul {a b c d : Nat} (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d :=
  le_trans (mul_le_mul_right c h₁) (mul_le_mul_left b h₂)

theorem two_mul (n : Nat) : 2 * n = n + n := by omega

theorem mul_two (n : Nat) : n * 2 = n + n := by omega

-- `mul_left_comm` is in the Prelude (`ring` uses it).

theorem mul_right_comm (a b c : Nat) : a * b * c = a * c * b := by
  rw [mul_assoc, mul_assoc, mul_comm b c]

theorem le_mul_of_pos_left {m : Nat} (n : Nat) (h : 0 < m) : n ≤ m * n := by
  have e : m * n = (m - 1) * n + n := by
    have e1 : m = (m - 1) + 1 := by omega
    rw [e1, succ_mul]
    simp
  rw [e]
  omega

theorem le_mul_of_pos_right {m : Nat} (n : Nat) (h : 0 < m) : n ≤ n * m := by
  rw [mul_comm]
  exact le_mul_of_pos_left n h

theorem mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_lt_of_le ha (le_mul_of_pos_right a hb)

theorem eq_zero_of_mul_eq_zero {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
    cases b with
    | zero => exact Or.inr rfl
    | succ b =>
      have := mul_pos (succ_le_succ (zero_le a)) (succ_le_succ (zero_le b))
      omega

theorem mul_lt_mul_of_lt_left {a b : Nat} (k : Nat) (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := mul_le_mul_left k h
  have h2 : k * (a + 1) = k * a + k := mul_succ k a
  omega

theorem lt_of_mul_lt_mul_left {a b k : Nat} (h : k * a < k * b) : a < b := by
  cases lt_or_ge a b with
  | inl h' => exact h'
  | inr h' =>
    have := mul_le_mul_left k h'
    omega

theorem le_of_mul_le_mul_left {a b k : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases lt_or_ge b a with
  | inl h' =>
    have := mul_lt_mul_of_lt_left k hk h'
    omega
  | inr h' => exact h'

theorem eq_of_mul_eq_mul_left {a b k : Nat} (hk : 0 < k) (h : k * a = k * b) : a = b :=
  le_antisymm (le_of_mul_le_mul_left hk (le_of_eq h)) (le_of_mul_le_mul_left hk (le_of_eq (Eq.symm h)))

theorem mul_sub (n m k : Nat) : n * (m - k) = n * m - n * k := by
  cases le_total k m with
  | inl h =>
    have e : n * (m - k) + n * k = n * m := by
      rw [← left_distrib]
      have : m - k + k = m := by omega
      rw [this]
    omega
  | inr h =>
    have e1 : m - k = 0 := by omega
    have e2 : n * m ≤ n * k := mul_le_mul_left n h
    rw [e1]
    omega

theorem sub_mul (n m k : Nat) : (n - m) * k = n * k - m * k := by
  rw [mul_comm, mul_sub, mul_comm k n, mul_comm k m]

/-! ## Division and modulus -/

theorem mod_zero (n : Nat) : n % 0 = n := by
  have h : ∀ k, modLoop n 0 k = n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show modStep 0 (modLoop n 0 k) = n
      rw [modStep_of_le (zero_le _), ih]
      rfl
  exact h n

theorem div_zero (n : Nat) : n / 0 = 0 := rfl

theorem zero_mod (n : Nat) : 0 % n = 0 := rfl

theorem zero_div (n : Nat) : 0 / n = 0 := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- Division and modulus are determined by `n = m * q + r` with `r < m`. -/
theorem div_mod_unique {n m q r : Nat} (h : r < m) (e : m * q + r = n) : n / m = q ∧ n % m = r := by
  have hm : 0 < m := pos_of_lt h
  have d := div_add_mod n m hm
  have l := mod_lt n hm
  have hq : n / m = q := by
    cases lt_or_ge (n / m) q with
    | inl hlt =>
      have h1 : m * (n / m + 1) ≤ m * q := mul_le_mul_left m hlt
      have h2 : m * (n / m + 1) = m * (n / m) + m := mul_succ m (n / m)
      omega
    | inr hge =>
      cases lt_or_eq_of_le hge with
      | inl hlt =>
        have h1 : m * (q + 1) ≤ m * (n / m) := mul_le_mul_left m hlt
        have h2 : m * (q + 1) = m * q + m := mul_succ m q
        omega
      | inr heq => exact Eq.symm heq
  refine ⟨hq, ?_⟩
  rw [hq] at d
  omega

theorem div_eq_of_lt_le {n m q : Nat} (h₁ : m * q ≤ n) (h₂ : n < m * (q + 1)) : n / m = q := by
  have e : m * (q + 1) = m * q + m := mul_succ m q
  exact (div_mod_unique (r := n - m * q) (by omega) (by omega)).1

theorem mod_eq_of_lt {a b : Nat} (h : a < b) : a % b = a :=
  (div_mod_unique (q := 0) h (by simp)).2

theorem div_eq_of_lt {a b : Nat} (h : a < b) : a / b = 0 :=
  (div_mod_unique (q := 0) h (by simp)).1

theorem mod_add_div (n m : Nat) : n % m + m * (n / m) = n := by
  cases eq_zero_or_pos m with
  | inl h =>
    subst h
    rw [mod_zero, div_zero]
    rfl
  | inr h =>
    have := div_add_mod n m h
    omega

theorem div_mul_cancel_of_mod_eq_zero {a b : Nat} (h : a % b = 0) : a / b * b = a := by
  have := mod_add_div a b
  rw [h, Nat.zero_add, mul_comm] at this
  exact this

theorem mod_le (n m : Nat) : n % m ≤ n := by
  have := mod_add_div n m
  omega

theorem mod_self (n : Nat) : n % n = 0 := by
  cases eq_zero_or_pos n with
  | inl h => subst h; rfl
  | inr h => exact (div_mod_unique (q := 1) h (by simp)).2

theorem mod_one (n : Nat) : n % 1 = 0 := (div_mod_unique (q := n) (r := 0) (by decide) (by simp)).2

theorem div_one (n : Nat) : n / 1 = n := (div_mod_unique (q := n) (r := 0) (by decide) (by simp)).1

theorem mod_mod (n m : Nat) : n % m % m = n % m := by
  cases eq_zero_or_pos m with
  | inl h => subst h; rw [mod_zero, mod_zero]
  | inr h => exact mod_eq_of_lt (mod_lt n h)

theorem add_mul_mod_self_left (a b n : Nat) : (a + n * b) % n = a % n := by
  cases eq_zero_or_pos n with
  | inl h => subst h; simp
  | inr h =>
    have d := div_add_mod a n h
    have l := mod_lt a h
    have e : n * (a / n + b) = n * (a / n) + n * b := left_distrib _ _ _
    exact (div_mod_unique (q := a / n + b) l (by omega)).2

theorem add_mul_div_left (a b : Nat) {n : Nat} (h : 0 < n) : (a + n * b) / n = a / n + b := by
  have d := div_add_mod a n h
  have l := mod_lt a h
  have e : n * (a / n + b) = n * (a / n) + n * b := left_distrib _ _ _
  exact (div_mod_unique (q := a / n + b) l (by omega)).1

theorem add_mul_mod_self_right (a b n : Nat) : (a + b * n) % n = a % n := by
  rw [mul_comm]; exact add_mul_mod_self_left a b n

theorem mul_mod_right (n k : Nat) : (n * k) % n = 0 := by
  have := add_mul_mod_self_left 0 k n
  rw [zero_add] at this
  rw [this]
  rfl

theorem mul_mod_left (n k : Nat) : (k * n) % n = 0 := by
  rw [mul_comm]; exact mul_mod_right n k

theorem mul_div_right (k : Nat) {n : Nat} (h : 0 < n) : (n * k) / n = k := by
  have := add_mul_div_left 0 k h
  rw [zero_add, zero_div, zero_add] at this
  exact this

theorem mul_div_left (k : Nat) {n : Nat} (h : 0 < n) : (k * n) / n = k := by
  rw [mul_comm]; exact mul_div_right k h

theorem add_mod (a b n : Nat) : (a + b) % n = (a % n + b % n) % n := by
  have da := mod_add_div a n
  have db := mod_add_div b n
  have e : a + b = (a % n + b % n) + n * (a / n + b / n) := by
    rw [left_distrib]
    omega
  rw [e, add_mul_mod_self_left]

theorem add_mod_mod (a b n : Nat) : (a + b % n) % n = (a + b) % n := by
  rw [add_mod, mod_mod, ← add_mod]

theorem mod_add_mod (a b n : Nat) : (a % n + b) % n = (a + b) % n := by
  rw [add_mod, mod_mod, ← add_mod]

theorem mod_mul_mod (a b n : Nat) : (a % n * b) % n = (a * b) % n := by
  have da := mod_add_div a n
  have e : a * b = a % n * b + n * (a / n * b) := by
    rw [← mul_assoc, ← right_distrib, da]
  rw [e, add_mul_mod_self_left]

theorem mul_mod_mod (a b n : Nat) : (a * (b % n)) % n = (a * b) % n := by
  rw [mul_comm a, mod_mul_mod, mul_comm]

theorem mul_mod (a b n : Nat) : (a * b) % n = (a % n) * (b % n) % n := by
  rw [mod_mul_mod, mul_mod_mod]

theorem div_le_self (n k : Nat) : n / k ≤ n := by
  cases eq_zero_or_pos k with
  | inl h => subst h; rw [div_zero]; exact zero_le n
  | inr h =>
    have d := div_add_mod n k h
    have := le_mul_of_pos_left (n / k) h
    omega

theorem div_mul_le_self (n k : Nat) : k * (n / k) ≤ n := by
  have := mod_add_div n k
  omega

theorem lt_mul_div_succ (n : Nat) {k : Nat} (h : 0 < k) : n < k * (n / k + 1) := by
  have d := div_add_mod n k h
  have l := mod_lt n h
  have e : k * (n / k + 1) = k * (n / k) + k := mul_succ _ _
  omega

theorem div_lt_iff_lt_mul {x y k : Nat} (h : 0 < k) : x / k < y ↔ x < k * y := by
  constructor
  · intro hl
    have h1 := lt_mul_div_succ x h
    have h2 : k * (x / k + 1) ≤ k * y := mul_le_mul_left k hl
    omega
  · intro hl
    have h1 := div_mul_le_self x k
    cases lt_or_ge (x / k) y with
    | inl h' => exact h'
    | inr h' =>
      have := mul_le_mul_left k h'
      omega

theorem le_div_iff_mul_le {x y k : Nat} (h : 0 < k) : y ≤ x / k ↔ k * y ≤ x := by
  have := div_lt_iff_lt_mul (x := x) (y := y) h
  constructor
  · intro hl
    cases lt_or_ge x (k * y) with
    | inl h' => have := this.2 h'; omega
    | inr h' => exact h'
  · intro hl
    cases lt_or_ge (x / k) y with
    | inl h' => have := this.1 h'; omega
    | inr h' => exact h'

theorem div_lt_of_lt_mul {x y k : Nat} (h : x < k * y) : x / k < y := by
  cases eq_zero_or_pos k with
  | inl hk => subst hk; rw [zero_mul] at h; omega
  | inr hk => exact (div_lt_iff_lt_mul hk).2 h

theorem div_le_div_right {a b : Nat} (k : Nat) (h : a ≤ b) : a / k ≤ b / k := by
  cases eq_zero_or_pos k with
  | inl hk => subst hk; rw [div_zero, div_zero]
  | inr hk =>
    apply (le_div_iff_mul_le hk).2
    have := div_mul_le_self a k
    omega

theorem div_div_eq_div_mul (m n k : Nat) : m / n / k = m / (n * k) := by
  cases eq_zero_or_pos n with
  | inl hn => subst hn; rw [div_zero, zero_div, zero_mul, div_zero]
  | inr hn =>
    cases eq_zero_or_pos k with
    | inl hk => subst hk; rw [div_zero, mul_zero, div_zero]
    | inr hk =>
      have d1 := div_add_mod m n hn
      have l1 := mod_lt m hn
      have d2 := div_add_mod (m / n) k hk
      have l2 := mod_lt (m / n) hk
      -- m = n * k * q + (n * r₂ + r₁) with n * r₂ + r₁ < n * k
      have e1 : n * (k * (m / n / k) + m / n % k) = n * k * (m / n / k) + n * (m / n % k) := by
        rw [left_distrib, mul_assoc]
      have e2 : n * (m / n % k + 1) ≤ n * k := mul_le_mul_left n l2
      have e3 : n * (m / n % k + 1) = n * (m / n % k) + n := mul_succ _ _
      rw [d2] at e1
      exact Eq.symm (div_mod_unique (q := m / n / k) (r := n * (m / n % k) + m % n) (by omega) (by omega)).1

theorem mod_mul_right_mod (m n k : Nat) : m % (n * k) % n = m % n := by
  cases eq_zero_or_pos n with
  | inl hn => subst hn; rw [zero_mul, mod_zero]
  | inr hn =>
    have d := mod_add_div m (n * k)
    have e : m = m % (n * k) + n * (k * (m / (n * k))) := by
      rw [← mul_assoc]; omega
    have e2 : m % n = (m % (n * k) + n * (k * (m / (n * k)))) % n := congrArg (fun x => x % n) e
    rw [e2, add_mul_mod_self_left]

theorem mod_mul_left_mod (m n k : Nat) : m % (k * n) % n = m % n := by
  rw [mul_comm]; exact mod_mul_right_mod m n k

theorem mod_mul_div (m n k : Nat) : m % (n * k) / n = m / n % k := by
  cases eq_zero_or_pos n with
  | inl hn => subst hn; rw [div_zero, div_zero, zero_mod]
  | inr hn =>
    have d := mod_add_div m (n * k)
    -- m / n = m % (n*k) / n + k * (m / (n*k))
    have e : m = m % (n * k) + n * (k * (m / (n * k))) := by rw [← mul_assoc]; omega
    have e2 : m / n = m % (n * k) / n + k * (m / (n * k)) := by
      have : m / n = (m % (n * k) + n * (k * (m / (n * k)))) / n := congrArg (fun x => x / n) e
      rw [this, add_mul_div_left _ _ hn]
    cases eq_zero_or_pos k with
    | inl hk => subst hk; rw [mul_zero, mod_zero, mod_zero]
    | inr hk =>
      have l : m % (n * k) / n < k := div_lt_of_lt_mul (mod_lt m (mul_pos hn hk))
      rw [e2, add_mul_mod_self_left, mod_eq_of_lt l]

/-! ## Powers -/

theorem pow_zero (b : Nat) : b ^ 0 = 1 := rfl

theorem pow_succ (b n : Nat) : b ^ (n + 1) = b ^ n * b := rfl

theorem pow_add (b m n : Nat) : b ^ (m + n) = b ^ m * b ^ n := by
  induction n with
  | zero => rw [add_zero, pow_zero, mul_one]
  | succ n ih =>
    show b ^ (m + n) * b = b ^ m * (b ^ n * b)
    rw [ih, mul_assoc]

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    show 0 < 2 ^ n * 2
    omega

theorem one_le_two_pow (n : Nat) : 1 ≤ 2 ^ n := two_pow_pos n

theorem two_pow_succ (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  show 2 ^ n * 2 = 2 * 2 ^ n
  omega

theorem pow_le_pow_right {m n : Nat} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  obtain ⟨k, e⟩ := exists_eq_add_of_le h
  subst e
  rw [pow_add]
  exact le_mul_of_pos_right _ (two_pow_pos k)

theorem pow_lt_pow_right {m n : Nat} (h : m < n) : 2 ^ m < 2 ^ n := by
  have h1 : 2 ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right h
  have h2 := two_pow_succ m
  have h3 := two_pow_pos m
  omega

theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [two_pow_succ]
    have := one_le_two_pow n
    omega

theorem two_pow_sub_add {m n : Nat} (h : m ≤ n) : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
  rw [← pow_add]
  have : m + (n - m) = n := by omega
  rw [this]

theorem mod_two_pow_mod_two_pow {m n : Nat} (x : Nat) (h : m ≤ n) : x % 2 ^ n % 2 ^ m = x % 2 ^ m := by
  rw [two_pow_sub_add h, mod_mul_right_mod]

theorem mod_two_pow_lt (x n : Nat) : x % 2 ^ n < 2 ^ n := mod_lt x (two_pow_pos n)

/-- Bits `s` to `s + l` of `x` do not depend on the bits from `v ≥ s + l` on. -/
theorem mod_two_pow_shiftRight_mod {s l v : Nat} (x : Nat) (h : s + l ≤ v) :
    x % 2 ^ v / 2 ^ s % 2 ^ l = x / 2 ^ s % 2 ^ l := by
  have d := mod_add_div x (2 ^ v)
  have e1 : 2 ^ v = 2 ^ s * (2 ^ l * 2 ^ (v - s - l)) := by
    rw [← pow_add, ← pow_add]
    have : s + (l + (v - s - l)) = v := by omega
    rw [this]
  have e2 : x = x % 2 ^ v + 2 ^ s * (2 ^ l * (2 ^ (v - s - l) * (x / 2 ^ v))) := by
    rw [← mul_assoc (2 ^ l), ← mul_assoc (2 ^ s), ← e1]
    omega
  have e3 : x / 2 ^ s = x % 2 ^ v / 2 ^ s + 2 ^ l * (2 ^ (v - s - l) * (x / 2 ^ v)) := by
    have : x / 2 ^ s = (x % 2 ^ v + 2 ^ s * (2 ^ l * (2 ^ (v - s - l) * (x / 2 ^ v)))) / 2 ^ s :=
      congrArg (fun y => y / 2 ^ s) e2
    rw [this, add_mul_div_left _ _ (two_pow_pos s)]
  rw [e3, add_mul_mod_self_left]

/-- `decide` respects `↔`. -/
theorem decide_eq_decide {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) : decide p = decide q := by
  cases dp with
  | isFalse hp =>
    cases dq with
    | isFalse hq => rfl
    | isTrue hq => exact absurd (h.2 hq) hp
  | isTrue hp =>
    cases dq with
    | isFalse hq => exact absurd (h.1 hp) hq
    | isTrue hq => rfl

/-! ## Shifts -/

theorem shiftLeft_eq (a b : Nat) : a <<< b = a * 2 ^ b := rfl

theorem shiftRight_eq (a b : Nat) : a >>> b = a / 2 ^ b := rfl

theorem shiftRight_le (a b : Nat) : a >>> b ≤ a := div_le_self a (2 ^ b)

theorem shiftRight_zero (a : Nat) : a >>> 0 = a := by
  rw [shiftRight_eq, pow_zero, div_one]

theorem shiftLeft_zero (a : Nat) : a <<< 0 = a := by
  rw [shiftLeft_eq, pow_zero, mul_one]

theorem shiftRight_add (a m n : Nat) : a >>> (m + n) = a >>> m >>> n := by
  rw [shiftRight_eq, shiftRight_eq, shiftRight_eq, div_div_eq_div_mul, pow_add]

theorem shiftRight_lt {a n w : Nat} (h : a < 2 ^ w) : a >>> n < 2 ^ w :=
  lt_of_le_of_lt (shiftRight_le a n) h

theorem shiftRight_succ (a i : Nat) : a >>> (i + 1) = (a / 2) >>> i := by
  rw [shiftRight_eq, shiftRight_eq, div_div_eq_div_mul, two_pow_succ]

theorem shiftRight_one (a : Nat) : a >>> 1 = a / 2 := by
  rw [shiftRight_succ, shiftRight_zero]

theorem shiftRight_eq_zero {a n : Nat} (h : a < 2 ^ n) : a >>> n = 0 := by
  rw [shiftRight_eq]; exact div_eq_of_lt h

/-! ## Bits -/

theorem mod_two_le (x : Nat) : x % 2 ≤ 1 := by omega

theorem mod_two_cases (x : Nat) : x % 2 = 0 ∨ x % 2 = 1 := by omega

theorem two_mul_add_div_two {r b : Nat} (h : b ≤ 1) : (2 * r + b) / 2 = r := by omega

theorem two_mul_add_mod_two {r b : Nat} (h : b ≤ 1) : (2 * r + b) % 2 = b := by
  rw [add_comm, add_mul_mod_self_left]
  exact mod_eq_of_lt (by omega)

theorem bit_cases {a : Nat} (h : a ≤ 1) : a = 0 ∨ a = 1 := by omega

/-- Bit `i` of `m` (Lean's `Nat.testBit`, up to the spelling of the bit). -/
def testBit (m i : Nat) : Bool := decide ((m >>> i) % 2 = 1)

theorem testBit_zero (m : Nat) : testBit m 0 = decide (m % 2 = 1) := by
  unfold testBit; rw [shiftRight_zero]

theorem testBit_succ (m i : Nat) : testBit m (i + 1) = testBit (m / 2) i := by
  unfold testBit; rw [shiftRight_succ]

theorem testBit_lt_two_pow {m i : Nat} (h : m < 2 ^ i) : testBit m i = false := by
  unfold testBit; rw [shiftRight_eq_zero h]; rfl

/-! ## Bitwise operations

`Nat.land`, `Nat.lor` and `Nat.xor` are `bitwiseLoop f (x + y) x y` for the
bit functions `a * b`, `a + b - a * b` and `(a + b) % 2`. The fuel does not
matter once both arguments are below `2 ^ fuel` (`bitwiseLoop_fuel`). -/

/-- The fuelled loop shared by `land`, `lor` and `xor`, with bit function `f`. -/
def bitwiseLoop (f : Nat → Nat → Nat) (k x y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ r x y => 2 * r (x / 2) (y / 2) + f (x % 2) (y % 2)) k x y

theorem land_eq_loop (x y : Nat) : x &&& y = bitwiseLoop (fun a b => a * b) (x + y) x y := rfl

theorem lor_eq_loop (x y : Nat) : x ||| y = bitwiseLoop (fun a b => a + b - a * b) (x + y) x y := rfl

theorem xor_eq_loop (x y : Nat) : x ^^^ y = bitwiseLoop (fun a b => (a + b) % 2) (x + y) x y := rfl

section Loop

variable (f : Nat → Nat → Nat)

theorem bitwiseLoop_zero (x y : Nat) : bitwiseLoop f 0 x y = 0 := rfl

theorem bitwiseLoop_succ (k x y : Nat) :
    bitwiseLoop f (k + 1) x y = 2 * bitwiseLoop f k (x / 2) (y / 2) + f (x % 2) (y % 2) := rfl

theorem bitwiseLoop_lt (hf : ∀ a b, a ≤ 1 → b ≤ 1 → f a b ≤ 1) : ∀ k x y, bitwiseLoop f k x y < 2 ^ k := by
  intro k
  induction k with
  | zero => intro x y; exact Nat.lt_succ_self 0
  | succ k ih =>
    intro x y
    rw [bitwiseLoop_succ, two_pow_succ]
    have h1 := ih (x / 2) (y / 2)
    have h2 := hf (x % 2) (y % 2) (mod_two_le x) (mod_two_le y)
    omega

theorem bitwiseLoop_fuel_succ (hf0 : f 0 0 = 0) :
    ∀ k x y, x < 2 ^ k → y < 2 ^ k → bitwiseLoop f (k + 1) x y = bitwiseLoop f k x y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hy
    have ex : x = 0 := by rw [pow_zero] at hx; omega
    have ey : y = 0 := by rw [pow_zero] at hy; omega
    subst ex
    subst ey
    show 2 * bitwiseLoop f 0 0 0 + f 0 0 = 0
    rw [hf0]
    rfl
  | succ k ih =>
    intro x y hx hy
    rw [bitwiseLoop_succ f (k + 1) x y, bitwiseLoop_succ f k x y]
    rw [two_pow_succ] at hx hy
    rw [ih (x / 2) (y / 2) (by omega) (by omega)]

theorem bitwiseLoop_fuel_add (hf0 : f 0 0 = 0) {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    ∀ j, bitwiseLoop f (k + j) x y = bitwiseLoop f k x y := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have p := pow_le_pow_right (le_add_right k j)
    show bitwiseLoop f (k + j + 1) x y = bitwiseLoop f k x y
    rw [bitwiseLoop_fuel_succ f hf0 (k + j) x y (by omega) (by omega), ih]

theorem bitwiseLoop_fuel (hf0 : f 0 0 = 0) {a b x y : Nat} (hxa : x < 2 ^ a) (hya : y < 2 ^ a)
    (hxb : x < 2 ^ b) (hyb : y < 2 ^ b) : bitwiseLoop f a x y = bitwiseLoop f b x y := by
  cases le_total a b with
  | inl h =>
    obtain ⟨j, e⟩ := exists_eq_add_of_le h
    subst e
    exact Eq.symm (bitwiseLoop_fuel_add f hf0 hxa hya j)
  | inr h =>
    obtain ⟨j, e⟩ := exists_eq_add_of_le h
    subst e
    exact bitwiseLoop_fuel_add f hf0 hxb hyb j

/-- The operation with its own fuel `x + y` equals the loop with any
sufficient fuel. -/
theorem bitwiseLoop_self_fuel (hf0 : f 0 0 = 0) {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    bitwiseLoop f (x + y) x y = bitwiseLoop f k x y := by
  have h1 : x < 2 ^ (x + y) := lt_of_lt_of_le (lt_two_pow x) (pow_le_pow_right (le_add_right x y))
  have h2 : y < 2 ^ (x + y) := lt_of_lt_of_le (lt_two_pow y) (pow_le_pow_right (by omega))
  exact bitwiseLoop_fuel f hf0 h1 h2 hx hy

theorem bitwiseLoop_comm (hf : ∀ a b, f a b = f b a) : ∀ k x y, bitwiseLoop f k x y = bitwiseLoop f k y x := by
  intro k
  induction k with
  | zero => intro x y; rfl
  | succ k ih =>
    intro x y
    rw [bitwiseLoop_succ, bitwiseLoop_succ, ih, hf]

theorem bitwiseLoop_assoc (hf : ∀ a b, a ≤ 1 → b ≤ 1 → f a b ≤ 1)
    (ha : ∀ a b c, a ≤ 1 → b ≤ 1 → c ≤ 1 → f (f a b) c = f a (f b c)) :
    ∀ k x y z, bitwiseLoop f k (bitwiseLoop f k x y) z = bitwiseLoop f k x (bitwiseLoop f k y z) := by
  intro k
  induction k with
  | zero => intro x y z; rfl
  | succ k ih =>
    intro x y z
    rw [bitwiseLoop_succ f k (bitwiseLoop f (k + 1) x y) z, bitwiseLoop_succ f k x (bitwiseLoop f (k + 1) y z)]
    rw [bitwiseLoop_succ f k x y, bitwiseLoop_succ f k y z]
    rw [two_mul_add_div_two (hf _ _ (mod_two_le x) (mod_two_le y)),
      two_mul_add_mod_two (hf _ _ (mod_two_le x) (mod_two_le y))]
    rw [two_mul_add_div_two (hf _ _ (mod_two_le y) (mod_two_le z)),
      two_mul_add_mod_two (hf _ _ (mod_two_le y) (mod_two_le z))]
    rw [ih, ha _ _ _ (mod_two_le x) (mod_two_le y) (mod_two_le z)]

theorem bitwiseLoop_zero_right (hf : ∀ a, f a 0 = 0) : ∀ k x, bitwiseLoop f k x 0 = 0 := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    show 2 * bitwiseLoop f k (x / 2) 0 + f (x % 2) 0 = 0
    rw [ih, hf]

theorem bitwiseLoop_zero_right_id (hf : ∀ a, a ≤ 1 → f a 0 = a) :
    ∀ k x, x < 2 ^ k → bitwiseLoop f k x 0 = x := by
  intro k
  induction k with
  | zero => intro x hx; rw [pow_zero] at hx; show 0 = x; omega
  | succ k ih =>
    intro x hx
    show 2 * bitwiseLoop f k (x / 2) 0 + f (x % 2) 0 = x
    rw [two_pow_succ] at hx
    rw [ih (x / 2) (by omega), hf _ (mod_two_le x)]
    omega

theorem bitwiseLoop_self (hf : ∀ a, f a a = 0) : ∀ k x, bitwiseLoop f k x x = 0 := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [bitwiseLoop_succ, ih, hf]

theorem bitwiseLoop_testBit (hf : ∀ a b, a ≤ 1 → b ≤ 1 → f a b ≤ 1) :
    ∀ i k x y, i < k → bitwiseLoop f k x y >>> i % 2 = f (x >>> i % 2) (y >>> i % 2) := by
  intro i
  induction i with
  | zero =>
    intro k x y hk
    cases k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ k =>
      rw [shiftRight_zero, shiftRight_zero, shiftRight_zero, bitwiseLoop_succ,
        two_mul_add_mod_two (hf _ _ (mod_two_le x) (mod_two_le y))]
  | succ i ih =>
    intro k x y hk
    cases k with
    | zero => exact absurd hk (not_succ_le_zero _)
    | succ k =>
      rw [shiftRight_succ, shiftRight_succ x, shiftRight_succ y, bitwiseLoop_succ,
        two_mul_add_div_two (hf _ _ (mod_two_le x) (mod_two_le y))]
      exact ih k (x / 2) (y / 2) (by omega)

end Loop

/-! ### The three operations -/

/-- Facts about the three bit functions, on bits. -/
theorem andBit_le (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  cases bit_cases ha with
  | inl h => subst h; rw [zero_mul]; omega
  | inr h => subst h; rw [one_mul]; exact hb

theorem orBit_le (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) : a + b - a * b ≤ 1 := by
  cases bit_cases ha with
  | inl h => subst h; rw [zero_mul]; omega
  | inr h => subst h; rw [one_mul]; omega

theorem xorBit_le (a b : Nat) (_ : a ≤ 1) (_ : b ≤ 1) : (a + b) % 2 ≤ 1 := mod_two_le _

theorem andBit_assoc (a b c : Nat) (_ : a ≤ 1) (_ : b ≤ 1) (_ : c ≤ 1) : a * b * c = a * (b * c) :=
  mul_assoc a b c

theorem orBit_assoc (a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (a + b - a * b) + c - (a + b - a * b) * c = a + (b + c - b * c) - a * (b + c - b * c) := by
  rcases bit_cases ha with rfl | rfl <;> rcases bit_cases hb with rfl | rfl <;>
    rcases bit_cases hc with rfl | rfl <;> rfl

theorem xorBit_assoc (a b c : Nat) (_ : a ≤ 1) (_ : b ≤ 1) (_ : c ≤ 1) :
    ((a + b) % 2 + c) % 2 = (a + (b + c) % 2) % 2 := by
  rw [mod_add_mod, add_mod_mod, add_assoc]

theorem orBit_comm (a b : Nat) : a + b - a * b = b + a - b * a := by rw [add_comm, mul_comm]

theorem xorBit_comm (a b : Nat) : (a + b) % 2 = (b + a) % 2 := by rw [add_comm]

theorem land_lt_two_pow {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x &&& y < 2 ^ n := by
  rw [land_eq_loop, bitwiseLoop_self_fuel (fun a b => a * b) rfl hx hy]
  exact bitwiseLoop_lt _ andBit_le n x y

theorem lor_lt_two_pow {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ||| y < 2 ^ n := by
  rw [lor_eq_loop, bitwiseLoop_self_fuel (fun a b => a + b - a * b) rfl hx hy]
  exact bitwiseLoop_lt _ orBit_le n x y

theorem xor_lt_two_pow {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n := by
  rw [xor_eq_loop, bitwiseLoop_self_fuel (fun a b => (a + b) % 2) rfl hx hy]
  exact bitwiseLoop_lt _ xorBit_le n x y

theorem land_comm (x y : Nat) : x &&& y = y &&& x := by
  rw [land_eq_loop, land_eq_loop y x, add_comm y x]
  exact bitwiseLoop_comm _ mul_comm _ x y

theorem lor_comm (x y : Nat) : x ||| y = y ||| x := by
  rw [lor_eq_loop, lor_eq_loop y x, add_comm y x]
  exact bitwiseLoop_comm _ orBit_comm _ x y

theorem xor_comm (x y : Nat) : x ^^^ y = y ^^^ x := by
  rw [xor_eq_loop, xor_eq_loop y x, add_comm y x]
  exact bitwiseLoop_comm _ xorBit_comm _ x y

/-- A fuel that works for three numbers. -/
theorem lt_two_pow_add3 (x y z : Nat) : x < 2 ^ (x + y + z) ∧ y < 2 ^ (x + y + z) ∧ z < 2 ^ (x + y + z) := by
  have hx := lt_of_lt_of_le (lt_two_pow x) (pow_le_pow_right (n := x + y + z) (by omega))
  have hy := lt_of_lt_of_le (lt_two_pow y) (pow_le_pow_right (n := x + y + z) (by omega))
  have hz := lt_of_lt_of_le (lt_two_pow z) (pow_le_pow_right (n := x + y + z) (by omega))
  exact ⟨hx, hy, hz⟩

theorem land_assoc (x y z : Nat) : x &&& y &&& z = x &&& (y &&& z) := by
  obtain ⟨hx, hy, hz⟩ := lt_two_pow_add3 x y z
  have hxy := land_lt_two_pow hx hy
  have hyz := land_lt_two_pow hy hz
  rw [land_eq_loop (x &&& y) z, bitwiseLoop_self_fuel (fun a b => a * b) rfl hxy hz, land_eq_loop x y,
    bitwiseLoop_self_fuel (fun a b => a * b) rfl hx hy]
  rw [land_eq_loop x (y &&& z), bitwiseLoop_self_fuel (fun a b => a * b) rfl hx hyz, land_eq_loop y z,
    bitwiseLoop_self_fuel (fun a b => a * b) rfl hy hz]
  exact bitwiseLoop_assoc _ andBit_le andBit_assoc _ x y z

theorem lor_assoc (x y z : Nat) : x ||| y ||| z = x ||| (y ||| z) := by
  obtain ⟨hx, hy, hz⟩ := lt_two_pow_add3 x y z
  have hxy := lor_lt_two_pow hx hy
  have hyz := lor_lt_two_pow hy hz
  rw [lor_eq_loop (x ||| y) z, bitwiseLoop_self_fuel (fun a b => a + b - a * b) rfl hxy hz, lor_eq_loop x y,
    bitwiseLoop_self_fuel (fun a b => a + b - a * b) rfl hx hy]
  rw [lor_eq_loop x (y ||| z), bitwiseLoop_self_fuel (fun a b => a + b - a * b) rfl hx hyz, lor_eq_loop y z,
    bitwiseLoop_self_fuel (fun a b => a + b - a * b) rfl hy hz]
  exact bitwiseLoop_assoc _ orBit_le orBit_assoc _ x y z

theorem xor_assoc (x y z : Nat) : x ^^^ y ^^^ z = x ^^^ (y ^^^ z) := by
  obtain ⟨hx, hy, hz⟩ := lt_two_pow_add3 x y z
  have hxy := xor_lt_two_pow hx hy
  have hyz := xor_lt_two_pow hy hz
  rw [xor_eq_loop (x ^^^ y) z, bitwiseLoop_self_fuel (fun a b => (a + b) % 2) rfl hxy hz, xor_eq_loop x y,
    bitwiseLoop_self_fuel (fun a b => (a + b) % 2) rfl hx hy]
  rw [xor_eq_loop x (y ^^^ z), bitwiseLoop_self_fuel (fun a b => (a + b) % 2) rfl hx hyz, xor_eq_loop y z,
    bitwiseLoop_self_fuel (fun a b => (a + b) % 2) rfl hy hz]
  exact bitwiseLoop_assoc _ xorBit_le xorBit_assoc _ x y z

theorem land_zero (x : Nat) : x &&& 0 = 0 := by
  rw [land_eq_loop]
  exact bitwiseLoop_zero_right _ mul_zero _ x

theorem zero_land (x : Nat) : 0 &&& x = 0 := by rw [land_comm]; exact land_zero x

theorem lor_zero (x : Nat) : x ||| 0 = x := by
  rw [lor_eq_loop]
  exact bitwiseLoop_zero_right_id _ (fun a _ => by rw [mul_zero]; rfl) _ x (lt_two_pow x)

theorem zero_lor (x : Nat) : 0 ||| x = x := by rw [lor_comm]; exact lor_zero x

theorem xor_zero (x : Nat) : x ^^^ 0 = x := by
  rw [xor_eq_loop]
  exact bitwiseLoop_zero_right_id _ (fun a ha => mod_eq_of_lt (by omega)) _ x (lt_two_pow x)

theorem zero_xor (x : Nat) : 0 ^^^ x = x := by rw [xor_comm]; exact xor_zero x

theorem xor_self (x : Nat) : x ^^^ x = 0 := by
  rw [xor_eq_loop]
  refine bitwiseLoop_self _ (fun a => ?_) _ x
  have e : a + a = 0 + 2 * a := by omega
  rw [e, add_mul_mod_self_left]

/-! ### Bits of the bitwise operations -/

theorem testBit_bitwise (f : Nat → Nat → Nat) (hf0 : f 0 0 = 0) (hf : ∀ a b, a ≤ 1 → b ≤ 1 → f a b ≤ 1)
    (x y i : Nat) : testBit (bitwiseLoop f (x + y) x y) i = decide (f (x >>> i % 2) (y >>> i % 2) = 1) := by
  obtain ⟨hx, hy, _⟩ := lt_two_pow_add3 x y (i + 1)
  rw [bitwiseLoop_self_fuel f hf0 hx hy]
  unfold testBit
  rw [bitwiseLoop_testBit f hf i (x + y + (i + 1)) x y (by omega)]

theorem testBit_land (x y i : Nat) : testBit (x &&& y) i = (testBit x i && testBit y i) := by
  rw [land_eq_loop, testBit_bitwise _ rfl andBit_le]
  unfold testBit
  rcases mod_two_cases (x >>> i) with h | h <;> rcases mod_two_cases (y >>> i) with h' | h' <;>
    rw [h, h'] <;> rfl

theorem testBit_lor (x y i : Nat) : testBit (x ||| y) i = (testBit x i || testBit y i) := by
  rw [lor_eq_loop, testBit_bitwise _ rfl orBit_le]
  unfold testBit
  rcases mod_two_cases (x >>> i) with h | h <;> rcases mod_two_cases (y >>> i) with h' | h' <;>
    rw [h, h'] <;> rfl

theorem testBit_xor (x y i : Nat) : testBit (x ^^^ y) i = _root_.xor (testBit x i) (testBit y i) := by
  rw [xor_eq_loop, testBit_bitwise _ rfl xorBit_le]
  unfold testBit
  rcases mod_two_cases (x >>> i) with h | h <;> rcases mod_two_cases (y >>> i) with h' | h' <;>
    rw [h, h'] <;> rfl

end Nat
