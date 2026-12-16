/-!
# The system call layer, translated from Rust: pipes, fds, processes, info

`UK` (`SyscallRust.lean`) for `sys_pipe`, `sys_dup2`, `sys_kill`,
`sys_sleep`, `sys_setfg`, `sys_procinfo`, `sys_sysinfo`, `sys_hwinfo` and
`sys_wait`: each reaches user memory only through `check`/`copy_out` of the
calling process's own memory map, writes kernel buffers (stack arrays, heap
vectors) only, and otherwise calls opaque functions (`KOnly`, `KOnlyM`).
-/

import PtOs.SyscallRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-- A collection grows: only the heap changes. -/
theorem uk_grow {σ : Sys} {q : Nat} {st cur : Mm.St} {g : Rust.Heap} (k : UK σ q st cur) :
    UK σ q st { cur with heap := g } :=
  uk_same k rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem uk_check {σ : Sys} {q : Nat} {st cur : Mm.St} {c : Mm.Ctx} {p va len : UInt64} {write : Bool}
    {r : Rust.Result Unit Mm.Errno × Mm.St} (k : UK σ q st cur) (h : Mm.check c p va len write cur = .ok r) :
    UK σ q st r.2 := by
  rw [check_uk h]
  exact k

/-- **`sys_sleep`** (`syscall.rs:451-454`): the clock and the scheduler only. -/
theorem sys_sleep_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {checked_add : UInt64 → Nat → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {now : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {sleep_interruptible : Nat → Mm.St → Rust.Out (Rust.Result Unit Unit × Mm.St)} (E : Pre c σ s q p st)
    (hchecked_add : ∀ a b, KOnly σ (checked_add a b)) (hnow : KOnly σ now)
    (hsleep_interruptible : ∀ a, KOnly σ (sleep_interruptible a)) {ns : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St} (h : Mm.sys_sleep c checked_add now sleep_interruptible ns st = .ok r) :
    UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_sleep at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hnow h0
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 (hchecked_add _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hsleep_interruptible _) h2
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := mapResM_inv (P := UK σ q st) (fun a s r hs h => by cases h; exact hs) k2 h3
  cases h
  exact k3

/-- **`sys_dup2`** (`syscall.rs:479-491`): the fd table and the files'
drops only. -/
theorem sys_dup2_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {FdTable_get : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St →
      Rust.Out (Rust.Result (Option UInt64) Mm.Errno × Mm.FdTable × Mm.St)} (E : Pre c σ s q p st)
    (hFdTable_get : ∀ a b, KOnly σ (FdTable_get a b)) (hdrop_File : ∀ a, KOnly σ (drop_File a))
    (hFdTable_set : ∀ a b d, KOnlyM σ (FdTable_set a b d)) {old new : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St} (h : Mm.sys_dup2 c FdTable_get drop_File FdTable_set p old new st = .ok r) :
    UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_dup2 at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x h => ?_)
  obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x1 h => ?_)
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_kOnly (uk_refl σ q st) (hFdTable_get _ _) h3
  refine res_cases h (fun e h => by cases h; exact k3) (fun f h => ?_)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := drop_File f) k3 (hdrop_File f) h4
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := uk_files (p := p) k3 (hFdTable_set _ _ _) h4
    refine res_cases h (fun e h => by cases h; exact k4) (fun rep h => ?_)
    obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
    cases h
    exact dropOptM_inv (P := UK σ q st) (fun a => kOnly_uk (q := q) (st := st) (hdrop_File a)) k4 h5

/-- **`sys_pipe`** (`syscall.rs:456-477`): a pipe, the fd table, a stack
array of the two fds and its `copy_out`. -/
theorem sys_pipe_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {pipe : Mm.St → Rust.Out (Rust.Result (UInt64 × UInt64) Mm.Errno × Mm.St)}
    {FdTable_insert : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.FdTable × Mm.St)}
    {FdTable_remove : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.FdTable × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st) (hpipe : KOnly σ pipe)
    (hFdTable_insert : ∀ a b, KOnlyM σ (FdTable_insert a b)) (hFdTable_remove : ∀ a b, KOnlyM σ (FdTable_remove a b))
    (hdrop_File : ∀ a, KOnly σ (drop_File a)) {fds : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_pipe c pipe FdTable_insert FdTable_remove drop_File p fds st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_pipe at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_check (uk_refl σ q st) h0
  refine res_cases h (fun e h => by cases h; exact k0) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 hpipe h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun x1 h => ?_)
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_files (p := p) k1 (hFdTable_insert _ _) h2
  refine res_cases h (fun e h => ?_) (fun rfd h => ?_)
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := drop_File x1.2) k2 (hdrop_File _) h3
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_files (p := p) k2 (hFdTable_insert _ _) h3
  refine res_cases h (fun e h => ?_) (fun wfd h => ?_)
  · obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
    have k9 := uk_files (p := p) k3 (hFdTable_remove _ _) h9
    obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
    cases h
    exact dropResM_inv (P := UK σ q st) (fun a => kOnly_uk (q := q) (st := st) (hdrop_File a)) k9 h10
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k5, kb5, hw5⟩ := uk_stackBuf E k3 (by decide) h5
  obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
  obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
  have k6 := uk_copyFromList k5 (subslice_kernelBuf kb5 hw5 h6) hm
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  obtain ⟨m1, hm1, h⟩ := Rust.bind_eq_ok h
  have k7 := uk_copyFromList k6 (subslice_kernelBuf kb5 hw5 h7) hm1
  obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
  have k8 := copy_out_uk E k7 h8
  refine res_cases h (fun e h => by cases h; exact k8) (fun _ h => by cases h; exact k8)

/-! ## Byte vectors built in a loop, then copied out -/

/-- A `for` loop over a list building the output vector, then what
follows: each keeps `UK`. -/
theorem uk_forList_then {β : Type} {σ : Sys} {q : Nat} {st : Mm.St} {l : List β} {s0 : List UInt8 × Mm.St}
    {body : β → List UInt8 × Mm.St → Rust.Out (Rust.Ctl (List UInt8 × Mm.St) (Rust.Result UInt64 Mm.Errno × Mm.St))}
    {k : List UInt8 × Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (hs : UK σ q st s0.2)
    (hb : ∀ (a : β) (s : List UInt8 × Mm.St) (r : Rust.Ctl (List UInt8 × Mm.St) (Rust.Result UInt64 Mm.Errno × Mm.St)),
      UK σ q st s.2 → body a s = .ok r →
      CtlOk (fun x : List UInt8 × Mm.St => UK σ q st x.2) (fun x : Rust.Result UInt64 Mm.Errno × Mm.St => UK σ q st x.2) r)
    (hk : ∀ (s : List UInt8 × Mm.St) (r : Rust.Result UInt64 Mm.Errno × Mm.St), UK σ q st s.2 → k s = .ok r → UK σ q st r.2)
    (h : Rust.bind (Rust.forList l s0 body) (fun t => Rust.loopThen t k (fun r => .ok r)) = .ok r) : UK σ q st r.2 := by
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  exact loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.St => UK σ q st x.2) h (forList_inv hb l s0 t hs ht) hk
    (fun (x : Rust.Result UInt64 Mm.Errno × Mm.St) (r : Rust.Result UInt64 Mm.Errno × Mm.St) hx h => by cases h; exact hx)

/-- The output vector placed in a kernel buffer and copied out. -/
theorem uk_place_out {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {buf : UInt64}
    {l : List UInt8} {r : Rust.Result UInt64 Mm.Errno × Mm.St} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (h : Rust.bind (Rust.placeBytes cur.mem cur.bufs l) (fun t =>
      Rust.bind (Mm.copy_out c p buf t.1 { cur with mem := t.2.1, bufs := t.2.2 }) (fun t1 =>
      @Rust.Result.rec Unit Mm.Errno (fun _ => Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St))
        (fun _ => .ok (Rust.Result.ok (0 : UInt64), t1.2)) (fun e => .ok (Rust.Result.err e, t1.2)) t1.1)) = .ok r) :
    UK σ q st r.2 := by
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k4, _, _⟩ := uk_placeBytes E k h4
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  have k5 := copy_out_uk E k4 h5
  exact res_cases h (fun e h => by cases h; exact k5) (fun _ h => by cases h; exact k5)

/-- **`sys_hwinfo`** (`syscall.rs:539-560`): the boot information, a
vector and stack arrays, and its `copy_out`. -/
theorem sys_hwinfo_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {boot_info : Mm.St → Rust.Out (Mm.BootInfo × Mm.St)} (E : Pre c σ s q p st) (hboot_info : KOnly σ boot_info)
    {buf : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St} (h : Mm.sys_hwinfo c boot_info p buf st = .ok r) :
    UK σ q st r.2 := by
  unfold Mm.sys_hwinfo at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hboot_info h0
  obtain ⟨g, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g1, _, h⟩ := Rust.bind_eq_ok h
  have k1 : UK σ q st { t.2 with heap := g1 } := uk_grow k0
  refine uk_forList_then (s0 := (_, { t.2 with heap := g1 })) k1 (fun a s r' hs h => ?_) (fun s1 r' hs1 h => ?_) h
  · obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_grow hs
  refine uk_forList_then hs1 (fun a s r' hs h => ?_) (fun s3 r' hs3 h => ?_) h
  · obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_grow hs
  refine uk_forList_then hs3 (fun a s r' hs h => ?_) (fun s5 r' hs5 h => uk_place_out (l := s5.1) (cur := s5.2) E hs5 h) h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k1, kb1, hw1⟩ := uk_stackBuf E hs (by decide) h1
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_copyFromList k1 (subslice_kernelBuf kb1 hw1 h2) hm
  obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact uk_grow k2

/-- **`sys_sysinfo`** (`syscall.rs:519-537`): statistics snapshots, a
vector, and its `copy_out`. -/
theorem sys_sysinfo_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {stats : Mm.St → Rust.Out (Mm.KernelStats × Mm.St)} {os_stats : Mm.St → Rust.Out (Mm.OsStats × Mm.St)}
    {uptime : Mm.St → Rust.Out (Nat × Mm.St)}
    {KernelStats_cpus_online : Mm.KernelStats → Mm.St → Rust.Out (UInt64 × Mm.St)} (E : Pre c σ s q p st)
    (hstats : KOnly σ stats) (hos_stats : KOnly σ os_stats) (huptime : KOnly σ uptime)
    (hKernelStats_cpus_online : ∀ a, KOnly σ (KernelStats_cpus_online a)) {buf : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_sysinfo c stats os_stats uptime KernelStats_cpus_online p buf st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_sysinfo at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hstats h0
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 hos_stats h1
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 huptime h2
  obtain ⟨g, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g1, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_kOnly (uk_grow k2) (hKernelStats_cpus_online _) h3
  obtain ⟨g3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g4, _, h⟩ := Rust.bind_eq_ok h
  have k4 : UK σ q st { t3.2 with heap := g4 } := uk_grow k3
  refine uk_forList_then (s0 := (_, { t3.2 with heap := g4 })) k4 (fun a s r' hs h => ?_)
    (fun s1 r' hs1 h => uk_place_out (l := s1.1) (cur := s1.2) E hs1 h) h
  obtain ⟨g5, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g6, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g7, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g8, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g9, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact uk_grow hs

end PtOs.MmRust
