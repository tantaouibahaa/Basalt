/-!
# `syscall::dispatch`, translated from Rust

`PtOs.Mm.dispatch` is `os/src/syscall.rs:161-203` as `basalt-rust`
translates it: the match on `x8` of the trap frame, each arm a `sys_*`
function (proved in `SyscallRust.lean`, `SyscallFs.lean`,
`SyscallInfo.lean`, `SyscallSpawn.lean`), `sbrk` on the calling process's
memory map (`MmRust.sbrk_reach`), and the conversion of the result.

* `Done c σ s st'`: the run from `s` (related to `σ`) is a run of accepted
  `Steps` to a state related to `st'` by `Mmu.Rel`.
* `MmRust.spawn_done` (`SpawnRust.lean`): `process::spawn`, translated,
  from a state in `Mmu.Rel` with kernel-owned buffers and an unused
  process id, is a run of accepted `Steps` keeping `Mmu.Rel`.
* **`dispatch_done`**: every run of `dispatch` that returns, from a state
  in `Mmu.Rel` with the calling process's memory map the handle of its live
  address space, is `Done`: an accepted step sequence keeping `Mmu.Rel`.
  Every arm but `sbrk` and `spawn` is `UK` (no page table changes; the only
  user bytes written are the calling process's, through its `Mm`); `sbrk`
  is `MmRust.Reach` on the calling process's address space; `spawn` is `UK`
  up to the call of `process::spawn`, then `MmRust.spawn_done`.
-/

import PtOs.SyscallFs
import PtOs.SyscallInfo
import PtOs.SyscallSpawn
import PtOs.SyscallProc
import PtOs.WaitRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits


theorem done_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} (E : Pre c σ s q p st)
    (k : UK σ q st st') : Done c σ s st' :=
  ⟨σ, _, (uk_steps E.rel k.w).1, (uk_steps E.rel k.w).2⟩

theorem done_ukw {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} (E : Pre c σ s q p st)
    (k : UKW σ q st st') : Done c σ s st' :=
  ⟨σ, _, (uk_steps E.rel k).1, (uk_steps E.rel k).2⟩

/-- `StatusOk` gives the opaque functions' contract. -/
theorem kOnly_of_statusOk {σ : Sys} {status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)} (h : StatusOk σ status)
    (a : UInt64) : KOnly σ (status a) :=
  fun st r e => (h a st r e).1

/-- `dispatch`'s join point (the result as `Action::Return`) keeps the state. -/
theorem dispatch_j_st {c : Mm.Ctx} {x : Rust.Result UInt64 Mm.Errno} {st1 : Mm.St} {r : Mm.Action × Mm.St}
    (h : Mm.dispatch.j c x st1 = .ok r) : r.2 = st1 := by
  unfold Mm.dispatch.j at h
  cases x with
  | ok v =>
    cases h
    rfl
  | err e =>
    obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
    cases h
    rfl

/-- The `sbrk` arm: `Mm::sbrk` on the calling process's memory map, written
back (`MmRust.sbrk_reach`): only that address space changes. -/
theorem sbrk_done {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {mpp : Mm.St → Rust.Out (UInt64 × Mm.St)} {ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    (hmpp : ∀ x q, mpp x = .ok q → mmuSt q.2 = mmuSt x) (hufa : ∀ n x q, ufa n x = .ok q → mmuSt q.2 = mmuSt x)
    (E : Pre c σ s q p st) {m : Mm.Mm} (hm : st.Process_mm p = .some m) {incr : UInt64}
    {r1 : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St} (h : Mm.Mm.sbrk c mpp ufa m incr st = .ok r1) :
    Done c σ s { r1.2.2 with Process_mm := Rust.Field.set r1.2.2.Process_mm p (Option.some r1.2.1) } := by
  obtain ⟨P, hh⟩ := E.mm m hm
  obtain ⟨σ', P', l, _, _, hs, hr, _, _⟩ := sbrk_reach hc hmpp hufa E.rel hh h
  exact ⟨σ', _, hs, hr⟩

/-- **`dispatch`** (`syscall.rs:161-203`): every run that returns is a run of
accepted `Steps` keeping `Mmu.Rel`, under the opaque functions' contracts
(`KOnly`, `KOnlyM`, `KOnlyR`, ...; `process::spawn` is translated) and `sbrk`'s
policy functions' (they change no page-table state). -/
theorem dispatch_done {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_fd : UInt64 → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {File_write : UInt64 → Rust.Slice → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {File_read_as : UInt64 → Rust.Slice → (Option UInt32) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {normalize : (List UInt8) → (List UInt8) → Mm.St → Rust.Out ((Rust.Result (List UInt8) Mm.Errno) × Mm.St)}
    {lookup : (List UInt8) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)}
    {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {is_read_only : (List UInt8) → Mm.St → Rust.Out (Bool × Mm.St)}
    {«open» : (List UInt8) → UInt32 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {FdTable_insert : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.FdTable × Mm.St)}
    {FdTable_remove : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.FdTable × Mm.St)}
    {File_readdir_peek : UInt64 → Mm.St → Rust.Out ((Rust.Result (Option (UInt64 × Mm.Kind × (List UInt8))) Mm.Errno) × Mm.St)}
    {File_readdir_advance : UInt64 → UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {clone_FdTable : Mm.FdTable → Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
    {FdTable_new : Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
    {FdTable_get : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St → Rust.Out ((Rust.Result (Option UInt64) Mm.Errno) × Mm.FdTable × Mm.St)}
    {group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {drop_SpawnOptions : Mm.SpawnOptions → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {alloc_pid : (List (UInt32 × UInt64)) → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_killed : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out ((Option UInt32) × Mm.St)}
    {FdTable_clear : Mm.FdTable → Mm.St → Rust.Out ((List UInt64) × Mm.FdTable × Mm.St)}
    {builder_stack_size : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_name : Nat → (List UInt8) → Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_new : Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_cpu : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Builder_spawn_process_main : Nat → UInt64 → Mm.TrapFrame → Mm.St → Rust.Out ((Rust.Result Nat Unit) × Mm.St)}
    {join_handle_thread : Nat → Mm.St → Rust.Out (Nat × Mm.St)}
    {set_session : UInt32 → Mm.St → Rust.Out (Unit × Mm.St)}
    {Output_file : Mm.Output → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {File_console : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {resolve_program : (List UInt8) → (List UInt8) → Mm.St → Rust.Out ((Rust.Result ((List UInt8) × UInt64) Mm.Errno) × Mm.St)}
    {Inode_with_data : UInt64 → Mm.St → Rust.Out ((Rust.Result Rust.Slice Mm.Errno) × Mm.St)}
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt16 Mm.Errno) × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt32 Mm.Errno) × Mm.St)}
    {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)}
    {find : UInt32 → Mm.St → Rust.Out ((Option UInt64) × Mm.St)}
    {kill : UInt32 → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)}
    {checked_add : UInt64 → Nat → Mm.St → Rust.Out ((Option UInt64) × Mm.St)}
    {now : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {sleep_interruptible : Nat → Mm.St → Rust.Out ((Rust.Result Unit Unit) × Mm.St)}
    {yield_now : Mm.St → Rust.Out (Unit × Mm.St)}
    {max_process_pages : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {pipe : Mm.St → Rust.Out ((Rust.Result (UInt64 × UInt64) Mm.Errno) × Mm.St)}
    {uptime : Mm.St → Rust.Out (Nat × Mm.St)}
    {list : Mm.St → Rust.Out ((List UInt64) × Mm.St)}
    {Process_state : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)}
    {Process_cpu : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_cpus_ran : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)}
    {Process_syscall : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_cpu_time : UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Process_open_fds : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_name : UInt64 → Mm.St → Rust.Out ((List UInt8) × Mm.St)}
    {current_cpu : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {session : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {foreground : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {foreground_setter : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {stats : Mm.St → Rust.Out (Mm.KernelStats × Mm.St)}
    {os_stats : Mm.St → Rust.Out (Mm.OsStats × Mm.St)}
    {KernelStats_cpus_online : Mm.KernelStats → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {unlink : (List UInt8) → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)}
    {mkdir : (List UInt8) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {Inode_size : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {File_kind : UInt64 → Mm.St → Rust.Out (Mm.FileKind × Mm.St)}
    {set_raw_as : Bool → UInt32 → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)}
    {File_available : UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {boot_info : Mm.St → Rust.Out (Mm.BootInfo × Mm.St)}
    (E : Pre c σ s q p st) (hself : 2 ≤ st.Process_strong p) (hkeys : KeysNodup st.TABLE)
    (hProcess_fd : ∀ a0 a1, KOnly σ (Process_fd a0 a1))
    (hFile_write : ∀ a0 a1, KOnly σ (File_write a0 a1))
    (hdrop_File : ∀ a0, KOnly σ (drop_File a0))
    (hFile_read_as : ∀ a0 a1 a2, KOnly σ (File_read_as a0 a1 a2))
    (hProcess_pgid : ∀ a0, KOnly σ (Process_pgid a0))
    (hnormalize : ∀ a0 a1, KOnly σ (normalize a0 a1))
    (hlookup : ∀ a0, KOnly σ (lookup a0))
    (hInode_kind : ∀ a0, KOnly σ (Inode_kind a0))
    (hdrop_Inode : ∀ a0, KOnly σ (drop_Inode a0))
    (his_read_only : ∀ a0, KOnly σ (is_read_only a0))
    (hopen : ∀ a0 a1, KOnly σ («open» a0 a1))
    (hFdTable_insert : ∀ a0 a1, KOnlyM σ (FdTable_insert a0 a1))
    (hFdTable_remove : ∀ a0 a1, KOnlyM σ (FdTable_remove a0 a1))
    (hFile_readdir_peek : ∀ a0, KOnly σ (File_readdir_peek a0))
    (hFile_readdir_advance : ∀ a0 a1, KOnly σ (File_readdir_advance a0 a1))
    (hclone_FdTable : ∀ a0, KOnly σ (clone_FdTable a0))
    (hdrop_FdTable : ∀ a0, KOnly σ (drop_FdTable a0))
    (hFdTable_new : KOnly σ (FdTable_new))
    (hFdTable_get : ∀ a0 a1, KOnly σ (FdTable_get a0 a1))
    (hFdTable_set : ∀ a0 a1 a2, KOnlyM σ (FdTable_set a0 a1 a2))
    (hgroup_in_session : ∀ a0 a1, KOnly σ (group_in_session a0 a1))
    (hProcess_sid : ∀ a0, KOnly σ (Process_sid a0))
    (huser_frames_available' : ∀ n x q, user_frames_available n x = .ok q → mmuSt q.2 = mmuSt x)
    (huser_frames_available : ∀ a0, KOnly σ (user_frames_available a0))
    (hProcess_pid : ∀ a0, KOnly σ (Process_pid a0))
    (hProcess_parent : ∀ a0, KOnly σ (Process_parent a0))
    (hProcess_status : StatusOk σ Process_status)
    (hdrop_SpawnOptions : ∀ a, KOnlyR c (drop_SpawnOptions a)) (hclone_FdTableR : ∀ a, KOnlyR c (clone_FdTable a))
    (hdrop_FdTableR : ∀ a, KOnlyR c (drop_FdTable a)) (hProcess_parentR : ∀ a, KOnlyR c (Process_parent a))
    (halloc_pid : AllocOkR c alloc_pid) (hProcess_killed : ∀ a, KOnlyR c (Process_killed a))
    (hProcess_pgidR : ∀ a, KOnlyR c (Process_pgid a)) (hProcess_statusR : ∀ a, KOnlyR c (Process_status a))
    (hFdTable_clear : ∀ a, KOnlyRM c (FdTable_clear a)) (hdrop_FileR : ∀ a, KOnlyR c (drop_File a))
    (hbuilder_stack_size : ∀ a b, KOnlyR c (builder_stack_size a b)) (hbuilder_name : ∀ a b, KOnlyR c (builder_name a b))
    (hbuilder_new : KOnlyR c builder_new) (hbuilder_cpu : ∀ a b, KOnlyR c (builder_cpu a b))
    (hBuilder_spawn_process_main : ∀ a b d, KOnlyR c (Builder_spawn_process_main a b d))
    (hjoin_handle_thread : ∀ a, KOnlyR c (join_handle_thread a)) (hset_session : ∀ a, KOnlyR c (set_session a))
    (hFdTable_newR : KOnlyR c FdTable_new) (hOutput_file : ∀ a, KOnlyR c (Output_file a))
    (hFdTable_setR : ∀ a b d, KOnlyRM c (FdTable_set a b d)) (hFile_console : KOnlyR c File_console)
    (hresolve_program : ∀ a b, KOnlyR c (resolve_program a b)) (hInode_with_data : ∀ a, KOnlyR c (Inode_with_data a))
    (hdrop_InodeR : ∀ a, KOnlyR c (drop_Inode a)) (hu16_at : PureB u16_at) (hu64_at : PureB u64_at)
    (hu32_at : PureB u32_at)
    (hEXITED_block : KOnly σ EXITED_block) (hEXITED_interrupted : KOnly σ EXITED_interrupted)
    (hfind : FindOk σ find)
    (hkill : ∀ a0, KOnly σ (kill a0))
    (hchecked_add : ∀ a0 a1, KOnly σ (checked_add a0 a1))
    (hnow : KOnly σ (now))
    (hsleep_interruptible : ∀ a0, KOnly σ (sleep_interruptible a0))
    (hyield_now : KOnly σ (yield_now))
    (hmax_process_pages : ∀ x q, max_process_pages x = .ok q → mmuSt q.2 = mmuSt x)
    (hpipe : KOnly σ (pipe))
    (huptime : KOnly σ (uptime))
    (hlist : ListOk σ list)
    (hProcess_state : ∀ a0, KOnly σ (Process_state a0))
    (hProcess_cpu : ∀ a0, KOnly σ (Process_cpu a0))
    (hProcess_cpus_ran : ∀ a0, KOnly σ (Process_cpus_ran a0))
    (hProcess_syscall : ∀ a0, KOnly σ (Process_syscall a0))
    (hProcess_cpu_time : ∀ a0, KOnly σ (Process_cpu_time a0))
    (hProcess_open_fds : ∀ a0, KOnly σ (Process_open_fds a0))
    (hProcess_name : ∀ a0, KOnly σ (Process_name a0))
    (hcurrent_cpu : KOnly σ (current_cpu))
    (hsession : KOnly σ (session))
    (hforeground : KOnly σ (foreground))
    (hforeground_setter : KOnly σ (foreground_setter))
    (hset_foreground_by : ∀ a0 a1, KOnly σ (set_foreground_by a0 a1))
    (hstats : KOnly σ (stats))
    (hos_stats : KOnly σ (os_stats))
    (hKernelStats_cpus_online : ∀ a0, KOnly σ (KernelStats_cpus_online a0))
    (hunlink : ∀ a0, KOnly σ (unlink a0))
    (hmkdir : ∀ a0, KOnly σ (mkdir a0))
    (hInode_size : ∀ a0, KOnly σ (Inode_size a0))
    (hFile_kind : ∀ a0, KOnly σ (File_kind a0))
    (hset_raw_as : ∀ a0 a1, KOnly σ (set_raw_as a0 a1))
    (hFile_available : ∀ a0, KOnly σ (File_available a0))
    (hboot_info : KOnly σ (boot_info))
    {f : UInt64} {r : Mm.Action × Mm.St}
    (h : Mm.dispatch c Process_fd File_write drop_File File_read_as Process_pgid normalize lookup Inode_kind drop_Inode is_read_only «open» FdTable_insert FdTable_remove File_readdir_peek File_readdir_advance clone_FdTable drop_FdTable FdTable_new FdTable_get FdTable_set group_in_session Process_sid user_frames_available Process_pid drop_SpawnOptions Process_parent alloc_pid Process_killed Process_status FdTable_clear builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main join_handle_thread set_session Output_file File_console resolve_program Inode_with_data u16_at u64_at u32_at EXITED_block EXITED_interrupted find kill checked_add now sleep_interruptible yield_now max_process_pages pipe uptime list Process_state Process_cpu Process_cpus_ran Process_syscall Process_cpu_time Process_open_fds Process_name current_cpu session foreground foreground_setter set_foreground_by stats os_stats KernelStats_cpus_online unlink mkdir Inode_size File_kind set_raw_as File_available boot_info p f st = .ok r) : Done c σ s r.2 := by
  unfold Mm.dispatch at h
  obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact done_uk E (uk_refl σ q st)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_write_uk E (hProcess_fd := hProcess_fd) (hFile_write := hFile_write) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_read_uk E (hProcess_fd := hProcess_fd) (hFile_read_as := hFile_read_as) (hProcess_pgid := hProcess_pgid) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_open_uk E (hnormalize := hnormalize) (hlookup := hlookup) (hInode_kind := hInode_kind) (hdrop_Inode := hdrop_Inode) (his_read_only := his_read_only) (hopen := hopen) (hFdTable_insert := hFdTable_insert) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_close_uk E (hFdTable_remove := hFdTable_remove) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_readdir_uk E (hProcess_fd := hProcess_fd) (hFile_readdir_peek := hFile_readdir_peek) (hdrop_File := hdrop_File) (hFile_readdir_advance := hFile_readdir_advance) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact sys_spawn_done hc E (hclone_FdTable := hclone_FdTable) (hdrop_FdTable := hdrop_FdTable) (hFdTable_new := hFdTable_new) (hFdTable_get := hFdTable_get) (hFdTable_set := hFdTable_set) (hdrop_File := hdrop_File) (hProcess_pgid := hProcess_pgid) (hgroup_in_session := hgroup_in_session) (hProcess_sid := hProcess_sid) (huser_frames_available := huser_frames_available) (hProcess_pid := hProcess_pid) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hclone_FdTableR := hclone_FdTableR) (hdrop_FdTableR := hdrop_FdTableR) (hProcess_parent := hProcess_parentR) (halloc_pid := halloc_pid) (hProcess_killed := hProcess_killed) (hProcess_pgidR := hProcess_pgidR) (hProcess_status := hProcess_statusR) (hFdTable_clear := hFdTable_clear) (hdrop_FileR := hdrop_FileR) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hjoin_handle_thread := hjoin_handle_thread) (hset_session := hset_session) (hFdTable_newR := hFdTable_newR) (hOutput_file := hOutput_file) (hFdTable_setR := hFdTable_setR) (hFile_console := hFile_console) (hresolve_program := hresolve_program) (hInode_with_data := hInode_with_data) (hdrop_Inode := hdrop_InodeR) (hu16_at := hu16_at) (hu64_at := hu64_at) (hu32_at := hu32_at) ht
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_ukw E (sys_wait_uk E hkeys hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted hProcess_pid ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_ran (sys_kill_ran hc E hself hfind hProcess_pid hProcess_parent hdrop_FdTable (fun a => kOnly_of_statusOk hProcess_status a) hkill ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (uk_kOnly (f := Process_pid p) (uk_refl σ q st) (hProcess_pid p) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_sleep_uk E (hchecked_add := hchecked_add) (hnow := hnow) (hsleep_interruptible := hsleep_interruptible) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (uk_kOnly (f := yield_now) (uk_refl σ q st) (hyield_now) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    rw [mapResM_inv (P := fun x => x = t.2) (fun a s r hs hr => by cases hr; exact hs) rfl ht2]
    cases hm : st.Process_mm p with
    | none =>
      rw [hm] at ht
      cases ht
      exact done_uk E (uk_refl σ q st)
    | some m =>
      rw [hm] at ht
      obtain ⟨_, _, ht⟩ := Rust.bind_eq_ok ht
      obtain ⟨r1, hr1, ht⟩ := Rust.bind_eq_ok ht
      cases ht
      exact sbrk_done hc hmax_process_pages huser_frames_available' E hm hr1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_pipe_uk E (hpipe := hpipe) (hFdTable_insert := hFdTable_insert) (hFdTable_remove := hFdTable_remove) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_dup2_uk E (hFdTable_get := hFdTable_get) (hdrop_File := hdrop_File) (hFdTable_set := hFdTable_set) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (uk_kOnly (f := uptime) (uk_refl σ q st) (huptime) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_ran (sys_procinfo_ran hc E hself (hlist := hlist) (hProcess_pid := hProcess_pid) (hProcess_parent := hProcess_parent) (hProcess_pgid := hProcess_pgid) (hProcess_state := hProcess_state) (hProcess_cpu := hProcess_cpu) (hProcess_cpus_ran := hProcess_cpus_ran) (hProcess_syscall := hProcess_syscall) (hProcess_cpu_time := hProcess_cpu_time) (hProcess_open_fds := hProcess_open_fds) (hProcess_name := hProcess_name) (hdrop_FdTable := hdrop_FdTable) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (uk_kOnly (f := current_cpu) (uk_refl σ q st) (hcurrent_cpu) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_ran (sys_setfg_ran hc E hself (hsession := hsession) (hProcess_sid := hProcess_sid) (hProcess_pid := hProcess_pid) (hforeground := hforeground) (hProcess_pgid := hProcess_pgid) (hforeground_setter := hforeground_setter) (hset_foreground_by := hset_foreground_by) (hgroup_in_session := hgroup_in_session) (hfind := hfind) (hProcess_parent := hProcess_parent) (hdrop_FdTable := hdrop_FdTable) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_sysinfo_uk E (hstats := hstats) (hos_stats := hos_stats) (huptime := huptime) (hKernelStats_cpus_online := hKernelStats_cpus_online) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have k1 := writable_path_arg_uk E (uk_refl σ q st) hnormalize hlookup hInode_kind hdrop_Inode his_read_only ht
    obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
    have k2 := andThenM_inv (P := UK σ q st) (fun a s r hs hr => by
      obtain ⟨u, hu, hr⟩ := Rust.bind_eq_ok hr
      have k := uk_kOnly (f := unlink a) hs (hunlink a) hu
      cases hr
      exact k) k1 ht2
    obtain ⟨t3, ht3, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (mapResM_inv (P := UK σ q st) (fun a s r hs hr => by cases hr; exact hs) k2 ht3)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have k1 := writable_path_arg_uk E (uk_refl σ q st) hnormalize hlookup hInode_kind hdrop_Inode his_read_only ht
    obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
    have k2 := andThenM_inv (P := UK σ q st) (fun a s r hs hr => by
      obtain ⟨u, hu, hr⟩ := Rust.bind_eq_ok hr
      have k := uk_kOnly (f := mkdir a) hs (hmkdir a) hu
      cases hr
      exact k) k1 ht2
    obtain ⟨t3, ht3, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (mapResM_inv (P := UK σ q st) (fun a s r hs hr => by
      obtain ⟨u, hu, hr⟩ := Rust.bind_eq_ok hr
      cases hu
      obtain ⟨u2, hu2, hr⟩ := Rust.bind_eq_ok hr
      have k := uk_kOnly (f := drop_Inode a) hs (hdrop_Inode a) hu2
      cases hr
      exact k) k2 ht3)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_chdir_uk E (hnormalize := hnormalize) (hlookup := hlookup) (hInode_kind := hInode_kind) (hdrop_Inode := hdrop_Inode) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_getcwd_uk E  ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_stat_uk E (hnormalize := hnormalize) (hlookup := hlookup) (hInode_kind := hInode_kind) (hdrop_Inode := hdrop_Inode) (hInode_size := hInode_size) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_ioctl_uk E (hProcess_fd := hProcess_fd) (hdrop_File := hdrop_File) (hFile_kind := hFile_kind) (hset_raw_as := hset_raw_as) (hProcess_pgid := hProcess_pgid) (hFile_available := hFile_available) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact done_uk E (sys_hwinfo_uk E (hboot_info := hboot_info) ht)
  rw [dispatch_j_st h]
  exact done_uk E (uk_refl σ q st)


end PtOs.MmRust
