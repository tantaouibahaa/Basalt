/-!
# The system call layer, translated from Rust: `wait_child` and `sys_wait`
-/

import PtOs.SyscallInfo
import PtOs.ProcDrop

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-- The join point of `sys_wait` after the `check`. -/
theorem sys_wait_j_1_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {wait_child : UInt32 → Option UInt32 → Bool → Bool → Mm.St →
      Rust.Out (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (hwait_child : ∀ a b d e, KOnly σ (wait_child a b d e)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {status flags : UInt64} {target : Option UInt32} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait.j_1 c wait_child Process_pid p status flags target cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_wait.j_1 at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly k (hProcess_pid _) h0
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 (hwait_child _ _ _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  rcases opt_ok h with ⟨y, _, hy⟩ | ⟨_, hy⟩
  · rcases ite_ok hy with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
      obtain ⟨k2, _, _⟩ := uk_placeBytes E k1 h2
      obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
      have k3 := copy_out_uk E k2 h3
      refine res_cases h (fun e h => by cases h; exact k3) (fun _ h => by cases h; exact k3)
    · cases h
      exact k1
  · cases hy
    exact k1

theorem sys_wait_j_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {wait_child : UInt32 → Option UInt32 → Bool → Bool → Mm.St →
      Rust.Out (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (hwait_child : ∀ a b d e, KOnly σ (wait_child a b d e)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {status flags : UInt64} {x : Option UInt32} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait.j c wait_child Process_pid p status flags x cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_wait.j at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := uk_check k h4
    refine res_cases h (fun e h => by cases h; exact k4) (fun _ h => ?_)
    exact sys_wait_j_1_uk E k4 hwait_child hProcess_pid h
  · exact sys_wait_j_1_uk E k hwait_child hProcess_pid h

/-- **`sys_wait`** (`syscall.rs:390-408`): the process table, and the exit
code `copy_out` to the caller. -/
theorem sys_wait_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {wait_child : UInt32 → Option UInt32 → Bool → Bool → Mm.St →
      Rust.Out (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st)
    (hwait_child : ∀ a b d e, KOnly σ (wait_child a b d e)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {pid status flags : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait c wait_child Process_pid p pid status flags st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_wait at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_wait_j_uk E (uk_refl σ q st) hwait_child hProcess_pid h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_wait_j_uk E (uk_refl σ q st) hwait_child hProcess_pid h
  · cases h
    exact uk_refl σ q st

end PtOs.MmRust
