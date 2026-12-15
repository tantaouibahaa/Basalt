-- `omega` with literals of a few thousand and more: every step of the proof
-- is about the literals only through closed arithmetic (which both kernels
-- evaluate with big integers). An atom `x` was normalized to `1 * x + 0`
-- by definition, and the kernel decided `1 * x ≡ 1 * x + 0` by unfolding
-- `Nat.mul` first, which put `x` in weak head normal form: for
-- `x = y - 5000` that is 5000 unary `Nat.pred` steps (DeepRecursion).

theorem a1 (x : Nat) (h : 1 ≤ x) : x - 1 + 1 = x := by omega
theorem a2 (x : Nat) (h : 100 ≤ x) : x - 100 + 100 = x := by omega
theorem a3 (x : Nat) (h : 5000 ≤ x) : x - 5000 + 5000 = x := by omega
theorem a4 (x y : Nat) (h : y ≤ x) (hy : y = 274877906944) : x - y + y = x := by omega
theorem m1 (x : Nat) (h : 274877906944 ≤ x) : x - 274877906944 + 274877906944 = x := by omega
theorem m2 (x : Nat) : x / 2097152 = x / 4096 / 512 := by omega
theorem m3 (x : Nat) : (x - 4096) / 4096 = x / 4096 - 1 := by omega
theorem m4 (x : Nat) : (x - 8192) / 4096 = x / 4096 - 2 := by omega
theorem m5 (x : Nat) : (x - 65536) / 4096 = x / 4096 - 16 := by omega
theorem m6 (x : Nat) : (x - 1048576) / 4096 = x / 4096 - 256 := by omega
theorem t1 (va : Nat) : (va - 274877906944) / 4096 = va / 4096 - 67108864 := by omega
theorem t3 (x : Nat) : (4096 * (x / 4096)) / 4096 = x / 4096 := by omega
theorem t4 (x : Nat) : (x - 274877906944) / 2097152 = (x - 274877906944) / 4096 / 512 := by omega
theorem t5 (x : Nat) : (4096 * (x / 4096) - 274877906944) / 4096 = (x - 274877906944) / 4096 := by omega
theorem t6 (x : Nat) : (4096 * (x / 4096) - 274877906944) / 2097152 % 512 = (x - 274877906944) / 2097152 % 512 := by
  omega
theorem t7 (x : Nat) (h : x < 2 ^ 30) : (x / 4096) % 512 + 512 * (x / 2097152) = x / 4096 := by omega
-- A large literal in an unrelated hypothesis.
theorem t8 (x y : Nat) (_ : y - 18446744073709551615 = 3) (h : x ≤ 2) : x < 3 := by omega
