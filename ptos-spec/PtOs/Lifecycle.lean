/-!
# The process lifecycle on the translation, and pt-os's v1 isolation theorem

This file composes the system call layer's proofs into one theorem about
the whole of pt-os's process lifecycle on the translation (pt-os 95dd5b8),
replacing the hypotheses `dispatch_done` took about the calling process
(`Objs`, `TtbrQ`, `hself`, `hkeys`) by an invariant of every reachable state.

* `Ops`, `OpsOk`: the untranslated functions `process_main` calls (through
  `dispatch` and itself), and the contracts `dispatch_life` takes of them;
  `MainOk`: those of `process_main`'s and `exit_process`'s own calls
  (`run_user` writes only frames of the process's address space;
  `set_address_space` loads the tables it is given, `SetAsOk`; the rest
  `KOnly`).
* `W`, `Inv`: a configuration (model `σ`, machine `s`, Rust state `st`,
  each process object's thread's phase `ph`, the process thread on the
  core) and its invariant: `Mmu.Rel` and the free list (so `Mmu.RelF`),
  every memory map the handle of a live address space and no two the same
  (`ObjOk`), the table's keys distinct and each its process's pid, every
  strong count the table's references plus its thread's, a process whose
  thread lives has its memory map and is in the table, and `TTBR0_EL1` the
  kernel's tables or those of the process on the core.
* The steps, each proved to keep `Inv`: `pre_life` (`process_main`'s
  prologue), `iter_life` and `inv_life` (one iteration of its run loop: the
  user code, then `dispatch` through `dispatch_life`, or a fault or an
  interrupt), `post_life` (`exit_process`: the kernel's tables loaded, the
  address space destroyed with `Mmu.drop_refines`, the children orphaned,
  the exited orphans reaped, then the thread's reference dropped),
  `spawnK_life` and `waitK_life` (the kernel's own `spawn` and `wait`,
  `os/src/main.rs`), `inv_kernel` (other kernel code: interrupts, the
  scheduler, kernel threads, which write no protected or free frame and no
  `TTBR0_EL1`), `inv_switch` (a switch to a kernel thread or a process's).
* `Reach`, `reach_inv`: the invariant holds in every reachable state;
  `reach_pre`: so `dispatch_done`'s hypotheses hold whenever a process
  thread is on the core.
* **`ptos_v1_isolation`**: from reset, through boot and the Rust boot path
  (`KernelFree.reset_to_relF`), every reachable state is `Mmu.RelF`-related
  to a state of the isolation model reached by accepted `Steps`, so
  satisfies `Good`.

Each step is one atomic step of the model: a whole system call, a whole
iteration, a whole `spawn`. Preemption inside them is covered only by the
contracts' reading of the untranslated functions (`OK`: "as the calling
thread sees it").
-/

import PtOs.SyscallLife
import PtOs.KernelFree
import PtOs.BufLayout

namespace PtOs.Life

open Arm64
open PtOs.MmuBits
open PtOs.MmRust

/-- The functions `process_main` calls that are not translated (dispatch's,
`spawn`'s and `wait_child`'s among them), as one value. -/
structure Ops where
  current : Mm.St → Rust.Out (Nat × Mm.St)
  set_address_space : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)
  Process_killed : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)
  run_user : Mm.TrapFrame → Mm.St → Rust.Out ((Mm.UserExit × Mm.TrapFrame) × Mm.St)
  classify : UInt64 → UInt64 → UInt64 → Mm.St → Rust.Out (Mm.UserTrap × Mm.St)
  Process_fd : UInt64 → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  File_write : UInt64 → Rust.Slice → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)
  File_read_as : UInt64 → Rust.Slice → (Option UInt32) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)
  normalize : (List UInt8) → (List UInt8) → Mm.St → Rust.Out ((Rust.Result (List UInt8) Mm.Errno) × Mm.St)
  lookup : (List UInt8) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)
  drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)
  is_read_only : (List UInt8) → Mm.St → Rust.Out (Bool × Mm.St)
  «open» : (List UInt8) → UInt32 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  FdTable_insert : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.FdTable × Mm.St)
  FdTable_remove : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.FdTable × Mm.St)
  File_readdir_peek : UInt64 → Mm.St → Rust.Out ((Rust.Result (Option (UInt64 × Mm.Kind × (List UInt8))) Mm.Errno) × Mm.St)
  File_readdir_advance : UInt64 → UInt64 → Mm.St → Rust.Out (Unit × Mm.St)
  clone_FdTable : Mm.FdTable → Mm.St → Rust.Out (Mm.FdTable × Mm.St)
  drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)
  FdTable_new : Mm.St → Rust.Out (Mm.FdTable × Mm.St)
  FdTable_get : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St → Rust.Out ((Rust.Result (Option UInt64) Mm.Errno) × Mm.FdTable × Mm.St)
  group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)
  Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)
  user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)
  Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)
  drop_SpawnOptions : Mm.SpawnOptions → Mm.St → Rust.Out (Unit × Mm.St)
  Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)
  alloc_pid : (List (UInt32 × UInt64)) → Mm.St → Rust.Out (UInt32 × Mm.St)
  Process_status : UInt64 → Mm.St → Rust.Out ((Option UInt32) × Mm.St)
  FdTable_clear : Mm.FdTable → Mm.St → Rust.Out ((List UInt64) × Mm.FdTable × Mm.St)
  builder_stack_size : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)
  builder_name : Nat → (List UInt8) → Mm.St → Rust.Out (Nat × Mm.St)
  builder_new : Mm.St → Rust.Out (Nat × Mm.St)
  builder_cpu : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)
  Builder_spawn_process_main : Nat → UInt64 → Mm.TrapFrame → Mm.St → Rust.Out ((Rust.Result Nat Unit) × Mm.St)
  join_handle_thread : Nat → Mm.St → Rust.Out (Nat × Mm.St)
  set_session : UInt32 → Mm.St → Rust.Out (Unit × Mm.St)
  Output_file : Mm.Output → Mm.St → Rust.Out (UInt64 × Mm.St)
  File_console : Mm.St → Rust.Out (UInt64 × Mm.St)
  resolve_program : (List UInt8) → (List UInt8) → Mm.St → Rust.Out ((Rust.Result ((List UInt8) × UInt64) Mm.Errno) × Mm.St)
  Inode_with_data : UInt64 → Mm.St → Rust.Out ((Rust.Result Rust.Slice Mm.Errno) × Mm.St)
  u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt16 Mm.Errno) × Mm.St)
  u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt32 Mm.Errno) × Mm.St)
  EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)
  EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)
  find : UInt32 → Mm.St → Rust.Out ((Option UInt64) × Mm.St)
  kill : UInt32 → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)
  checked_add : UInt64 → Nat → Mm.St → Rust.Out ((Option UInt64) × Mm.St)
  now : Mm.St → Rust.Out (UInt64 × Mm.St)
  sleep_interruptible : Nat → Mm.St → Rust.Out ((Rust.Result Unit Unit) × Mm.St)
  yield_now : Mm.St → Rust.Out (Unit × Mm.St)
  max_process_pages : Mm.St → Rust.Out (UInt64 × Mm.St)
  pipe : Mm.St → Rust.Out ((Rust.Result (UInt64 × UInt64) Mm.Errno) × Mm.St)
  uptime : Mm.St → Rust.Out (Nat × Mm.St)
  list : Mm.St → Rust.Out ((List UInt64) × Mm.St)
  Process_state : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)
  Process_cpu : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)
  Process_cpus_ran : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)
  Process_syscall : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)
  Process_cpu_time : UInt64 → Mm.St → Rust.Out (Nat × Mm.St)
  Process_open_fds : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)
  Process_name : UInt64 → Mm.St → Rust.Out ((List UInt8) × Mm.St)
  current_cpu : Mm.St → Rust.Out (UInt64 × Mm.St)
  session : Mm.St → Rust.Out (UInt32 × Mm.St)
  foreground : Mm.St → Rust.Out (UInt32 × Mm.St)
  foreground_setter : Mm.St → Rust.Out (UInt32 × Mm.St)
  set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)
  stats : Mm.St → Rust.Out (Mm.KernelStats × Mm.St)
  os_stats : Mm.St → Rust.Out (Mm.OsStats × Mm.St)
  KernelStats_cpus_online : Mm.KernelStats → Mm.St → Rust.Out (UInt64 × Mm.St)
  unlink : (List UInt8) → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)
  mkdir : (List UInt8) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  Inode_size : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)
  File_kind : UInt64 → Mm.St → Rust.Out (Mm.FileKind × Mm.St)
  set_raw_as : Bool → UInt32 → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)
  File_available : UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)
  boot_info : Mm.St → Rust.Out (Mm.BootInfo × Mm.St)
  FaultKind_fmt : Mm.FaultKind → Mm.St → Rust.Out ((List UInt8) × Mm.St)
  write : Rust.Slice → Mm.St → Rust.Out (Unit × Mm.St)
  session_ended : UInt32 → Mm.St → Rust.Out (Unit × Mm.St)
  EXITED_wake_all : Mm.St → Rust.Out (Unit × Mm.St)

def Ops.dispatch (c : Mm.Ctx) (o : Ops) (p f : UInt64) (st : Mm.St) : Rust.Out (Mm.Action × Mm.St) :=
  Mm.dispatch c o.Process_fd o.File_write o.drop_File o.File_read_as o.Process_pgid o.normalize o.lookup o.Inode_kind o.drop_Inode o.is_read_only o.«open» o.FdTable_insert o.FdTable_remove o.File_readdir_peek o.File_readdir_advance o.clone_FdTable o.drop_FdTable o.FdTable_new o.FdTable_get o.FdTable_set o.group_in_session o.Process_sid o.user_frames_available o.Process_pid o.drop_SpawnOptions o.Process_parent o.alloc_pid o.Process_killed o.Process_status o.FdTable_clear o.builder_stack_size o.builder_name o.builder_new o.builder_cpu o.Builder_spawn_process_main o.join_handle_thread o.set_session o.Output_file o.File_console o.resolve_program o.Inode_with_data o.u16_at o.u64_at o.u32_at o.EXITED_block o.EXITED_interrupted o.find o.kill o.checked_add o.now o.sleep_interruptible o.yield_now o.max_process_pages o.pipe o.uptime o.list o.Process_state o.Process_cpu o.Process_cpus_ran o.Process_syscall o.Process_cpu_time o.Process_open_fds o.Process_name o.current_cpu o.session o.foreground o.foreground_setter o.set_foreground_by o.stats o.os_stats o.KernelStats_cpus_online o.unlink o.mkdir o.Inode_size o.File_kind o.set_raw_as o.File_available o.boot_info p f st

def Ops.spawn (c : Mm.Ctx) (o : Ops) (image : Mm.Image) (argv : List Rust.Slice) (opts : Mm.SpawnOptions) (st : Mm.St) :
    Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St) :=
  Mm.spawn c o.drop_SpawnOptions o.clone_FdTable o.drop_FdTable o.Process_parent o.alloc_pid o.Process_killed o.Process_pgid o.Process_status o.FdTable_clear o.drop_File o.builder_stack_size o.builder_name o.builder_new o.builder_cpu o.Builder_spawn_process_main o.join_handle_thread o.set_session o.FdTable_new o.Output_file o.FdTable_set o.File_console o.resolve_program o.Inode_with_data o.drop_Inode o.u16_at o.u64_at o.u32_at image argv opts st

def Ops.wait (c : Mm.Ctx) (o : Ops) (parent : UInt32) (target : Option UInt32) (interruptible nohang : Bool) (st : Mm.St) :
    Rust.Out (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St) :=
  Mm.wait_child c o.Process_parent o.Process_status o.drop_FdTable o.EXITED_block o.EXITED_interrupted parent target interruptible nohang st

def Ops.pre (c : Mm.Ctx) (o : Ops) (p : UInt64) (frame : Mm.TrapFrame) (st : Mm.St) : Rust.Out (Mm.TrapFrame × UInt32 × Mm.St) :=
  Mm.process_main.pre c o.current o.set_address_space o.Process_killed o.run_user o.classify o.Process_fd o.File_write o.drop_File o.File_read_as o.Process_pgid o.normalize o.lookup o.Inode_kind o.drop_Inode o.is_read_only o.«open» o.FdTable_insert o.FdTable_remove o.File_readdir_peek o.File_readdir_advance o.clone_FdTable o.drop_FdTable o.FdTable_new o.FdTable_get o.FdTable_set o.group_in_session o.Process_sid o.user_frames_available o.Process_pid o.drop_SpawnOptions o.Process_parent o.alloc_pid o.Process_status o.FdTable_clear o.builder_stack_size o.builder_name o.builder_new o.builder_cpu o.Builder_spawn_process_main o.join_handle_thread o.set_session o.Output_file o.File_console o.resolve_program o.Inode_with_data o.u16_at o.u64_at o.u32_at o.EXITED_block o.EXITED_interrupted o.find o.kill o.checked_add o.now o.sleep_interruptible o.yield_now o.max_process_pages o.pipe o.uptime o.list o.Process_state o.Process_cpu o.Process_cpus_ran o.Process_syscall o.Process_cpu_time o.Process_open_fds o.Process_name o.current_cpu o.session o.foreground o.foreground_setter o.set_foreground_by o.stats o.os_stats o.KernelStats_cpus_online o.unlink o.mkdir o.Inode_size o.File_kind o.set_raw_as o.File_available o.boot_info o.FaultKind_fmt o.write o.session_ended o.EXITED_wake_all p frame st

def Ops.iter (c : Mm.Ctx) (o : Ops) (p : UInt64) (frame : Mm.TrapFrame) (s : Mm.TrapFrame × UInt32 × Mm.St) :
    Rust.Out (Rust.Ctl (Mm.TrapFrame × UInt32 × Mm.St) (Unit × Mm.St)) :=
  Mm.process_main.loop_1 c o.current o.set_address_space o.Process_killed o.run_user o.classify o.Process_fd o.File_write o.drop_File o.File_read_as o.Process_pgid o.normalize o.lookup o.Inode_kind o.drop_Inode o.is_read_only o.«open» o.FdTable_insert o.FdTable_remove o.File_readdir_peek o.File_readdir_advance o.clone_FdTable o.drop_FdTable o.FdTable_new o.FdTable_get o.FdTable_set o.group_in_session o.Process_sid o.user_frames_available o.Process_pid o.drop_SpawnOptions o.Process_parent o.alloc_pid o.Process_status o.FdTable_clear o.builder_stack_size o.builder_name o.builder_new o.builder_cpu o.Builder_spawn_process_main o.join_handle_thread o.set_session o.Output_file o.File_console o.resolve_program o.Inode_with_data o.u16_at o.u64_at o.u32_at o.EXITED_block o.EXITED_interrupted o.find o.kill o.checked_add o.now o.sleep_interruptible o.yield_now o.max_process_pages o.pipe o.uptime o.list o.Process_state o.Process_cpu o.Process_cpus_ran o.Process_syscall o.Process_cpu_time o.Process_open_fds o.Process_name o.current_cpu o.session o.foreground o.foreground_setter o.set_foreground_by o.stats o.os_stats o.KernelStats_cpus_online o.unlink o.mkdir o.Inode_size o.File_kind o.set_raw_as o.File_available o.boot_info o.FaultKind_fmt o.write o.session_ended o.EXITED_wake_all p frame s

def Ops.post (c : Mm.Ctx) (o : Ops) (p : UInt64) (frame : Mm.TrapFrame) (s_1 : Mm.TrapFrame × UInt32 × Mm.St) :
    Rust.Out (Unit × Mm.St) :=
  Mm.process_main.post c o.current o.set_address_space o.Process_killed o.run_user o.classify o.Process_fd o.File_write o.drop_File o.File_read_as o.Process_pgid o.normalize o.lookup o.Inode_kind o.drop_Inode o.is_read_only o.«open» o.FdTable_insert o.FdTable_remove o.File_readdir_peek o.File_readdir_advance o.clone_FdTable o.drop_FdTable o.FdTable_new o.FdTable_get o.FdTable_set o.group_in_session o.Process_sid o.user_frames_available o.Process_pid o.drop_SpawnOptions o.Process_parent o.alloc_pid o.Process_status o.FdTable_clear o.builder_stack_size o.builder_name o.builder_new o.builder_cpu o.Builder_spawn_process_main o.join_handle_thread o.set_session o.Output_file o.File_console o.resolve_program o.Inode_with_data o.u16_at o.u64_at o.u32_at o.EXITED_block o.EXITED_interrupted o.find o.kill o.checked_add o.now o.sleep_interruptible o.yield_now o.max_process_pages o.pipe o.uptime o.list o.Process_state o.Process_cpu o.Process_cpus_ran o.Process_syscall o.Process_cpu_time o.Process_open_fds o.Process_name o.current_cpu o.session o.foreground o.foreground_setter o.set_foreground_by o.stats o.os_stats o.KernelStats_cpus_online o.unlink o.mkdir o.Inode_size o.File_kind o.set_raw_as o.File_available o.boot_info o.FaultKind_fmt o.write o.session_ended o.EXITED_wake_all p frame s_1

/-- The contracts of `Ops` in the system `σ` the call is made in: those
`dispatch_life` takes. -/
structure OpsOk (c : Mm.Ctx) (σ : Sys) (o : Ops) : Prop where
  hmax_process_pagesK : KOnly σ o.max_process_pages
  hProcess_fd : ∀ a0 a1, KOnly σ (o.Process_fd a0 a1)
  hFile_write : ∀ a0 a1, KOnly σ (o.File_write a0 a1)
  hdrop_File : ∀ a0, KOnly σ (o.drop_File a0)
  hFile_read_as : ∀ a0 a1 a2, KOnly σ (o.File_read_as a0 a1 a2)
  hProcess_pgid : ∀ a0, KOnly σ (o.Process_pgid a0)
  hnormalize : ∀ a0 a1, KOnly σ (o.normalize a0 a1)
  hlookup : ∀ a0, KOnly σ (o.lookup a0)
  hInode_kind : ∀ a0, KOnly σ (o.Inode_kind a0)
  hdrop_Inode : ∀ a0, KOnly σ (o.drop_Inode a0)
  his_read_only : ∀ a0, KOnly σ (o.is_read_only a0)
  hopen : ∀ a0 a1, KOnly σ (o.«open» a0 a1)
  hFdTable_insert : ∀ a0 a1, KOnlyM σ (o.FdTable_insert a0 a1)
  hFdTable_remove : ∀ a0 a1, KOnlyM σ (o.FdTable_remove a0 a1)
  hFile_readdir_peek : ∀ a0, KOnly σ (o.File_readdir_peek a0)
  hFile_readdir_advance : ∀ a0 a1, KOnly σ (o.File_readdir_advance a0 a1)
  hclone_FdTable : ∀ a0, KOnly σ (o.clone_FdTable a0)
  hdrop_FdTable : ∀ a0, KOnly σ (o.drop_FdTable a0)
  hFdTable_new : KOnly σ (o.FdTable_new)
  hFdTable_get : ∀ a0 a1, KOnly σ (o.FdTable_get a0 a1)
  hFdTable_set : ∀ a0 a1 a2, KOnlyM σ (o.FdTable_set a0 a1 a2)
  hgroup_in_session : ∀ a0 a1, KOnly σ (o.group_in_session a0 a1)
  hProcess_sid : ∀ a0, KOnly σ (o.Process_sid a0)
  huser_frames_available' : ∀ n x q, o.user_frames_available n x = .ok q → mmuSt q.2 = mmuSt x
  huser_frames_available : ∀ a0, KOnly σ (o.user_frames_available a0)
  hProcess_pid : ∀ a0, KOnly σ (o.Process_pid a0)
  hProcess_parent : ∀ a0, KOnly σ (o.Process_parent a0)
  hProcess_status : StatusOk σ o.Process_status
  hdrop_SpawnOptions : ∀ a, KOnlyR c (o.drop_SpawnOptions a)
  hclone_FdTableR : ∀ a, KOnlyR c (o.clone_FdTable a)
  hdrop_FdTableR : ∀ a, KOnlyR c (o.drop_FdTable a)
  hProcess_parentR : ∀ a, KOnlyR c (o.Process_parent a)
  halloc_pid : AllocOkR c o.alloc_pid
  hProcess_killed : ∀ a, KOnlyR c (o.Process_killed a)
  hProcess_pgidR : ∀ a, KOnlyR c (o.Process_pgid a)
  hProcess_statusR : ∀ a, KOnlyR c (o.Process_status a)
  hFdTable_clear : ∀ a, KOnlyRM c (o.FdTable_clear a)
  hdrop_FileR : ∀ a, KOnlyR c (o.drop_File a)
  hbuilder_stack_size : ∀ a b, KOnlyR c (o.builder_stack_size a b)
  hbuilder_name : ∀ a b, KOnlyR c (o.builder_name a b)
  hbuilder_new : KOnlyR c o.builder_new
  hbuilder_cpu : ∀ a b, KOnlyR c (o.builder_cpu a b)
  hBuilder_spawn_process_main : ∀ a b d, KOnlyR c (o.Builder_spawn_process_main a b d)
  hjoin_handle_thread : ∀ a, KOnlyR c (o.join_handle_thread a)
  hset_session : ∀ a, KOnlyR c (o.set_session a)
  hFdTable_newR : KOnlyR c o.FdTable_new
  hOutput_file : ∀ a, KOnlyR c (o.Output_file a)
  hFdTable_setR : ∀ a b d, KOnlyRM c (o.FdTable_set a b d)
  hFile_console : KOnlyR c o.File_console
  hresolve_program : ∀ a b, KOnlyR c (o.resolve_program a b)
  hInode_with_data : ∀ a, KOnlyR c (o.Inode_with_data a)
  hdrop_InodeR : ∀ a, KOnlyR c (o.drop_Inode a)
  hu16_at : PureB o.u16_at
  hu64_at : PureB o.u64_at
  hu32_at : PureB o.u32_at
  hEXITED_block : KOnly σ o.EXITED_block
  hEXITED_interrupted : KOnly σ o.EXITED_interrupted
  hfind : FindOk σ o.find
  hkill : ∀ a0, KOnly σ (o.kill a0)
  hchecked_add : ∀ a0 a1, KOnly σ (o.checked_add a0 a1)
  hnow : KOnly σ (o.now)
  hsleep_interruptible : ∀ a0, KOnly σ (o.sleep_interruptible a0)
  hyield_now : KOnly σ (o.yield_now)
  hmax_process_pages : ∀ x q, o.max_process_pages x = .ok q → mmuSt q.2 = mmuSt x
  hpipe : KOnly σ (o.pipe)
  huptime : KOnly σ (o.uptime)
  hlist : ListOk σ o.list
  hProcess_state : ∀ a0, KOnly σ (o.Process_state a0)
  hProcess_cpu : ∀ a0, KOnly σ (o.Process_cpu a0)
  hProcess_cpus_ran : ∀ a0, KOnly σ (o.Process_cpus_ran a0)
  hProcess_syscall : ∀ a0, KOnly σ (o.Process_syscall a0)
  hProcess_cpu_time : ∀ a0, KOnly σ (o.Process_cpu_time a0)
  hProcess_open_fds : ∀ a0, KOnly σ (o.Process_open_fds a0)
  hProcess_name : ∀ a0, KOnly σ (o.Process_name a0)
  hcurrent_cpu : KOnly σ (o.current_cpu)
  hsession : KOnly σ (o.session)
  hforeground : KOnly σ (o.foreground)
  hforeground_setter : KOnly σ (o.foreground_setter)
  hset_foreground_by : ∀ a0 a1, KOnly σ (o.set_foreground_by a0 a1)
  hstats : KOnly σ (o.stats)
  hos_stats : KOnly σ (o.os_stats)
  hKernelStats_cpus_online : ∀ a0, KOnly σ (o.KernelStats_cpus_online a0)
  hunlink : ∀ a0, KOnly σ (o.unlink a0)
  hmkdir : ∀ a0, KOnly σ (o.mkdir a0)
  hInode_size : ∀ a0, KOnly σ (o.Inode_size a0)
  hFile_kind : ∀ a0, KOnly σ (o.File_kind a0)
  hset_raw_as : ∀ a0 a1, KOnly σ (o.set_raw_as a0 a1)
  hFile_available : ∀ a0, KOnly σ (o.File_available a0)
  hboot_info : KOnly σ (o.boot_info)

/-- `dispatch_life` for `Ops`. -/
theorem ops_dispatch_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) (hb : c.mmu.BOOT_L1.toNat ≠ 0) {σ : Sys} {s : State}
    {q : Nat} {p : UInt64} {st : Mm.St} {o : Ops} (ok : OpsOk c σ o) (E : Pre c σ s q p st)
    (hself : 2 ≤ st.Process_strong p) (hkeys : KeysNodup st.TABLE) (hmmp : ∃ m, st.Process_mm p = .some m) {f : UInt64}
    {r : Mm.Action × Mm.St} (h : o.dispatch c p f st = .ok r) :
    ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p r.2 ∧ LifeW p st r.2 new :=
  dispatch_life hc hb E hself hkeys hmmp (hmax_process_pagesK := ok.hmax_process_pagesK) (hProcess_fd := ok.hProcess_fd) (hFile_write := ok.hFile_write) (hdrop_File := ok.hdrop_File) (hFile_read_as := ok.hFile_read_as) (hProcess_pgid := ok.hProcess_pgid) (hnormalize := ok.hnormalize) (hlookup := ok.hlookup) (hInode_kind := ok.hInode_kind) (hdrop_Inode := ok.hdrop_Inode) (his_read_only := ok.his_read_only) (hopen := ok.hopen) (hFdTable_insert := ok.hFdTable_insert) (hFdTable_remove := ok.hFdTable_remove) (hFile_readdir_peek := ok.hFile_readdir_peek) (hFile_readdir_advance := ok.hFile_readdir_advance) (hclone_FdTable := ok.hclone_FdTable) (hdrop_FdTable := ok.hdrop_FdTable) (hFdTable_new := ok.hFdTable_new) (hFdTable_get := ok.hFdTable_get) (hFdTable_set := ok.hFdTable_set) (hgroup_in_session := ok.hgroup_in_session) (hProcess_sid := ok.hProcess_sid) (huser_frames_available' := ok.huser_frames_available') (huser_frames_available := ok.huser_frames_available) (hProcess_pid := ok.hProcess_pid) (hProcess_parent := ok.hProcess_parent) (hProcess_status := ok.hProcess_status) (hdrop_SpawnOptions := ok.hdrop_SpawnOptions) (hclone_FdTableR := ok.hclone_FdTableR) (hdrop_FdTableR := ok.hdrop_FdTableR) (hProcess_parentR := ok.hProcess_parentR) (halloc_pid := ok.halloc_pid) (hProcess_killed := ok.hProcess_killed) (hProcess_pgidR := ok.hProcess_pgidR) (hProcess_statusR := ok.hProcess_statusR) (hFdTable_clear := ok.hFdTable_clear) (hdrop_FileR := ok.hdrop_FileR) (hbuilder_stack_size := ok.hbuilder_stack_size) (hbuilder_name := ok.hbuilder_name) (hbuilder_new := ok.hbuilder_new) (hbuilder_cpu := ok.hbuilder_cpu) (hBuilder_spawn_process_main := ok.hBuilder_spawn_process_main) (hjoin_handle_thread := ok.hjoin_handle_thread) (hset_session := ok.hset_session) (hFdTable_newR := ok.hFdTable_newR) (hOutput_file := ok.hOutput_file) (hFdTable_setR := ok.hFdTable_setR) (hFile_console := ok.hFile_console) (hresolve_program := ok.hresolve_program) (hInode_with_data := ok.hInode_with_data) (hdrop_InodeR := ok.hdrop_InodeR) (hu16_at := ok.hu16_at) (hu64_at := ok.hu64_at) (hu32_at := ok.hu32_at) (hEXITED_block := ok.hEXITED_block) (hEXITED_interrupted := ok.hEXITED_interrupted) (hfind := ok.hfind) (hkill := ok.hkill) (hchecked_add := ok.hchecked_add) (hnow := ok.hnow) (hsleep_interruptible := ok.hsleep_interruptible) (hyield_now := ok.hyield_now) (hmax_process_pages := ok.hmax_process_pages) (hpipe := ok.hpipe) (huptime := ok.huptime) (hlist := ok.hlist) (hProcess_state := ok.hProcess_state) (hProcess_cpu := ok.hProcess_cpu) (hProcess_cpus_ran := ok.hProcess_cpus_ran) (hProcess_syscall := ok.hProcess_syscall) (hProcess_cpu_time := ok.hProcess_cpu_time) (hProcess_open_fds := ok.hProcess_open_fds) (hProcess_name := ok.hProcess_name) (hcurrent_cpu := ok.hcurrent_cpu) (hsession := ok.hsession) (hforeground := ok.hforeground) (hforeground_setter := ok.hforeground_setter) (hset_foreground_by := ok.hset_foreground_by) (hstats := ok.hstats) (hos_stats := ok.hos_stats) (hKernelStats_cpus_online := ok.hKernelStats_cpus_online) (hunlink := ok.hunlink) (hmkdir := ok.hmkdir) (hInode_size := ok.hInode_size) (hFile_kind := ok.hFile_kind) (hset_raw_as := ok.hset_raw_as) (hFile_available := ok.hFile_available) (hboot_info := ok.hboot_info) h

/-! ## The world: the model, the machine, the Rust state, the threads -/

/-- Where a process's thread is: none (no thread holds the object), made
but not started (`Builder::spawn` returned), in its run loop, or out of it
(before `exit_process`). -/
inductive Ph where
  | none
  | start
  | loop
  | exit

/-- The reference a phase's thread holds. -/
def thr : Ph → Nat
  | .none => 0
  | _ => 1

/-- A reachable configuration: the isolation model's abstract state `σ`,
the machine state `s`, the Rust state `st` of the `os` crate (with the page
tables' and the allocators' part), the phase of each process object's
thread, and the process thread on the core (`none`: a kernel thread). -/
structure W where
  σ : Sys
  s : State
  st : Mm.St
  ph : UInt64 → Ph
  cur : Option UInt64

/-- Every memory map is the handle of a live address space, no two of the
same. -/
structure ObjOk (σ : Sys) (st : Mm.St) : Prop where
  live : ∀ a m, st.Process_mm a = .some m → ∃ r P, Mmu.Handle σ r P m.space
  inj : ∀ a b ma mb r P R, a ≠ b → st.Process_mm a = .some ma → st.Process_mm b = .some mb →
    Mmu.Handle σ r P ma.space → Mmu.Handle σ r R mb.space → False

/-- **The invariant of every reachable configuration.** -/
structure Inv (c : Mm.Ctx) (w : W) : Prop where
  rel : Mmu.Rel c.mmu w.σ (mmuSt w.st) w.s
  fl : FL c w.st
  obj : ObjOk w.σ w.st
  keys : KeysNodup w.st.TABLE
  /-- The table's keys are its processes' pids. -/
  pidk : ∀ k a, Rust.mapGet k w.st.TABLE = .some a → w.st.Process_pid a = k
  /-- A process's references: the table's entries and its thread's. -/
  cnt : ∀ a, w.st.Process_strong a = occ a (Rust.mapValues w.st.TABLE) + thr (w.ph a)
  /-- A process whose thread lives has its memory map and is in the table. -/
  live : ∀ a, w.ph a ≠ .none → (∃ m, w.st.Process_mm a = .some m) ∧ 1 ≤ occ a (Rust.mapValues w.st.TABLE)
  /-- `TTBR0_EL1`: the kernel's tables, or those of the process on the core. -/
  ttbr : w.s.sys.TTBR0_EL1 = kernelTtbr w.σ.K ∨ ∃ p m r P, w.cur = .some p ∧ w.ph p ≠ .none ∧ w.st.Process_mm p = .some m ∧
    Mmu.Handle w.σ r P m.space ∧ w.s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid

theorem Inv.relF {c : Mm.Ctx} {w : W} (hI : Inv c w) : Mmu.RelF c.mmu w.σ (mmuSt w.st) w.s := ⟨hI.rel, hI.fl.1, hI.fl.2⟩

theorem occ_of_get (k : UInt32) (a : UInt64) : ∀ (l : List (UInt32 × UInt64)), Rust.mapGet k l = .some a →
    1 ≤ occ a (Rust.mapValues l)
  | [], h => by cases h
  | ⟨k', v⟩ :: l, h => by
    by_cases e : decide (k' = k) = true
    · have e2 : Rust.mapGet k ((k', v) :: l) = .some v := if_pos e
      rw [e2] at h
      injection h with h
      show 1 ≤ (if v = a then 1 else 0) + occ a (Rust.mapValues l)
      rw [if_pos h]
      omega
    · have e2 : Rust.mapGet k ((k', v) :: l) = Rust.mapGet k l := if_neg e
      rw [e2] at h
      have := occ_of_get k a l h
      show 1 ≤ (if v = a then 1 else 0) + occ a (Rust.mapValues l)
      omega

/-- The calling process's invariants from the configuration's. -/
theorem pre_of_inv {c : Mm.Ctx} {w : W} {p : UInt64} (hI : Inv c w) (hcur : w.cur = .some p) (hph : w.ph p ≠ .none)
    (hstack : StackOk w.σ w.st.stack) (hbufs : BufsK w.σ w.st.bufs) :
    ∃ q m P, w.st.Process_mm p = .some m ∧ Mmu.Handle w.σ q P m.space ∧ Pre c w.σ w.s q p w.st ∧
      2 ≤ w.st.Process_strong p := by
  obtain ⟨⟨m, hm⟩, hocc⟩ := hI.live p hph
  obtain ⟨q, P, hh⟩ := hI.obj.live p m hm
  refine ⟨q, m, P, hm, hh, ⟨hI.rel, fun m' hm' => ?_, hstack, hbufs, ⟨fun a ma ha hma => ?_, fun a b ma mb r P R hab ha hb h1 h2 =>
    hI.obj.inj a b ma mb r P R hab ha hb h1 h2⟩, ?_, hI.fl⟩, ?_⟩
  · rw [hm] at hm'
    injection hm' with e
    subst e
    exact ⟨P, hh⟩
  · obtain ⟨r, R, hr⟩ := hI.obj.live a ma hma
    refine ⟨r, R, fun e => ?_, hr⟩
    subst e
    exact hI.obj.inj a p ma m r R P ha hma hm hr hh
  · rcases hI.ttbr with hk | ⟨p', m', r, P', hc', _, hm', hh', ht⟩
    · exact Or.inl hk
    · rw [hcur] at hc'
      injection hc' with e
      subst e
      rw [hm] at hm'
      injection hm' with e2
      subst e2
      have e3 : r = q := Mmu.handle_asid_inj hI.rel hh' hh rfl
      subst e3
      have e4 : P' = P := by
        have h1 := hh'.live
        rw [hh.live] at h1
        injection h1 with e
        exact e.symm
      subst e4
      exact Or.inr ⟨P', hh.live, ht⟩
  · rw [hI.cnt p]
    have : thr (w.ph p) = 1 := by
      cases e : w.ph p with
      | none => exact absurd e hph
      | start => rfl
      | loop => rfl
      | exit => rfl
    omega

/-- The phases after a step: `p`'s set to `v`, the new process's thread made. -/
def phAfter (ph : UInt64 → Ph) (p : UInt64) (v : Ph) (new : Option UInt64) : UInt64 → Ph :=
  fun a => if a = p then v else match new with
    | .some n => if a = n then .start else ph a
    | .none => ph a

theorem thr_ne {x : Ph} (h : x ≠ .none) : thr x = 1 := by
  cases x with
  | none => exact absurd rfl h
  | start => rfl
  | loop => rfl
  | exit => rfl

theorem thr_le (x : Ph) : thr x ≤ 1 := by
  cases x with
  | none => exact Nat.zero_le 1
  | start => exact Nat.le_refl 1
  | loop => exact Nat.le_refl 1
  | exit => exact Nat.le_refl 1

theorem phAfter_cases (ph : UInt64 → Ph) (p : UInt64) (v : Ph) (new : Option UInt64) (a : UInt64) :
    (a = p ∧ phAfter ph p v new a = v) ∨ (a ≠ p ∧ new = .some a ∧ phAfter ph p v new a = .start) ∨
      (a ≠ p ∧ new ≠ .some a ∧ phAfter ph p v new a = ph a) := by
  by_cases e : a = p
  · exact Or.inl ⟨e, if_pos e⟩
  · cases hn : new with
    | none =>
      refine Or.inr (Or.inr ⟨e, fun h => by cases h, ?_⟩)
      show (if a = p then v else ph a) = ph a
      rw [if_neg e]
    | some n =>
      by_cases e2 : a = n
      · refine Or.inr (Or.inl ⟨e, by rw [e2], ?_⟩)
        show (if a = p then v else (if a = n then Ph.start else ph a)) = _
        rw [if_neg e, if_pos e2]
      · refine Or.inr (Or.inr ⟨e, fun h => e2 (Option.some.inj h).symm, ?_⟩)
        show (if a = p then v else (if a = n then Ph.start else ph a)) = _
        rw [if_neg e, if_neg e2]

/-- **A step of process `p` that ran `dispatch`** (or less) keeps the
invariant: `Post` for `p` and `LifeW` give it back, `p`'s thread in phase
`v`, the new process's (if any) made. -/
theorem inv_life {c : Mm.Ctx} {w : W} {p : UInt64} {q : Nat} {σ' : Sys} {s' : State} {st' : Mm.St} {new : Option UInt64}
    {v : Ph} (hI : Inv c w) (hcur : w.cur = .some p) (hph : w.ph p ≠ .none) (hv : v ≠ .none)
    (hP : Post c σ' s' q p st') (hL : LifeW p w.st st' new) :
    Inv c ⟨σ', s', st', phAfter w.ph p v new, w.cur⟩ := by
  obtain ⟨⟨m0, hm0⟩, hocc0⟩ := hI.live p hph
  have hstrong : ∀ a, w.ph a ≠ .none → 1 ≤ w.st.Process_strong a := fun a h => by
    rw [hI.cnt a, thr_ne h]
    omega
  have hnp : new ≠ .some p := fun e => by
    have := hL.fresh p e
    have := hstrong p hph
    omega
  obtain ⟨mp, hmp⟩ := hL.self ⟨m0, hm0⟩
  -- no live object leaves the table
  have hstay : ∀ a, (∃ m, w.st.Process_mm a = .some m) →
      occ a (Rust.mapValues w.st.TABLE) ≤ occ a (Rust.mapValues st'.TABLE) := fun a ⟨m, hm⟩ => by
    by_cases e : occ a (Rust.mapValues st'.TABLE) < occ a (Rust.mapValues w.st.TABLE)
    · rw [hL.gone a e] at hm
      cases hm
    · omega
  -- the counts
  have hc : ∀ a, st'.Process_strong a = occ a (Rust.mapValues st'.TABLE) + thr (phAfter w.ph p v new a) := by
    intro a
    have h1 := hL.cnt a
    have h2 := hI.cnt a
    rcases phAfter_cases w.ph p v new a with ⟨e, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩
    · subst e
      rw [e2, thr_ne hv]
      rw [thr_ne hph] at h2
      have e3 : (if new = Option.some a then 1 else 0) = 0 := if_neg hnp
      rw [e3] at h1
      omega
    · rw [e2]
      have e3 : (if new = Option.some a then 1 else 0) = 1 := if_pos e1
      rw [e3] at h1
      have h0 := hL.fresh a e1
      show _ = _ + 1
      have := thr_le (w.ph a)
      omega
    · rw [e2]
      have e3 : (if new = Option.some a then 1 else 0) = 0 := if_neg e1
      rw [e3] at h1
      omega
  refine ⟨hP.rel, hP.fl, ⟨fun a m hm => ?_, fun a b ma mb r P R hab ha hb h1 h2 => hP.objs.inj a b ma mb r P R hab ha hb h1 h2⟩,
    hL.keys hI.keys, fun k a hk => ?_, hc, fun a ha => ?_, ?_⟩
  · by_cases e : a = p
    · subst e
      obtain ⟨P, hh⟩ := hP.mm m hm
      exact ⟨q, P, hh⟩
    · obtain ⟨r, P, _, hh⟩ := hP.objs.other a m e hm
      exact ⟨r, P, hh⟩
  · rcases hL.tab hI.keys k a hk with h | ⟨_, h⟩
    · have h1 := occ_of_get k a _ h
      have h2 : w.st.Process_strong a ≠ 0 := by
        rw [hI.cnt a]
        omega
      rw [hL.pid a h2]
      exact hI.pidk k a h
    · exact h
  · rcases phAfter_cases w.ph p v new a with ⟨e, _⟩ | ⟨_, e1, _⟩ | ⟨e, e1, e2⟩
    · subst e
      exact ⟨⟨mp, hmp⟩, Nat.le_trans hocc0 (hstay a ⟨m0, hm0⟩)⟩
    · exact ⟨(hL.newin a e1).2, (hL.newin a e1).1⟩
    · have ha' : phAfter w.ph p v new a ≠ .none := ha
      rw [e2] at ha'
      obtain ⟨⟨m, hm⟩, hocc⟩ := hI.live a ha'
      have hocc' := Nat.le_trans hocc (hstay a ⟨m, hm⟩)
      refine ⟨?_, hocc'⟩
      rcases hL.mm a e e1 with h | ⟨_, h⟩
      · exact ⟨m, by rw [h]; exact hm⟩
      · have := hc a
        rw [e2, thr_ne ha', h] at this
        omega
  · rcases hP.ttbr with hk | ⟨Q, hQ, ht⟩
    · exact Or.inl hk
    · obtain ⟨P, hh⟩ := hP.mm mp hmp
      have e : P = Q := by
        have := hh.live
        rw [hQ] at this
        injection this with e
        exact e.symm
      subst e
      exact Or.inr ⟨p, mp, q, P, hcur, by
        have e : phAfter w.ph p v new p = v := if_pos rfl
        show phAfter w.ph p v new p ≠ .none
        rw [e]
        exact hv, hmp, hh, ht⟩

/-! ## `process_main`: one iteration of the run loop -/

/-- `set_address_space(v)` (the core crate's, not translated): it logs
`load_ttbr0`'s `TTBR0_EL1` write of `v`'s tables (the kernel's for 0),
and changes nothing else of this unit's state. -/
def SetAsOk (c : Mm.Ctx) (f : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)) : Prop :=
  ∀ v st r, f v st = .ok r →
    r.2 = { st with asm := st.asm ++ [.dsbIshst, .msrTtbr0 (if v = 0 then c.mmu.BOOT_L1 else v), .isb] }

/-- The contracts of `process_main`'s and `exit_process`'s own untranslated
calls, for the thread of process object `p` in the system `σ`: `run_user`
runs the process's user code, which writes only frames of its address space
(`UK`, as `el0_step_confined` proves of each EL0 instruction), the others
are kernel-only (`KOnly`), `set_address_space` loads the tables it is given
(`SetAsOk`). -/
structure MainOk (c : Mm.Ctx) (σ : Sys) (p : UInt64) (o : Ops) : Prop where
  current : KOnly σ o.current
  killed : ∀ a, KOnly σ (o.Process_killed a)
  run : ∀ (fr : Mm.TrapFrame) (st : Mm.St) (r : (Mm.UserExit × Mm.TrapFrame) × Mm.St) (m : Mm.Mm) (q : Nat) (P : Proc),
    st.Process_mm p = .some m → Mmu.Handle σ q P m.space → o.run_user fr st = .ok r → UK σ q st r.2
  classify : ∀ a b d, KOnly σ (o.classify a b d)
  fmt : ∀ k, KOnly σ (o.FaultKind_fmt k)
  write : ∀ b, KOnly σ (o.write b)
  setas : SetAsOk c o.set_address_space
  session_ended : ∀ a, KOnly σ (o.session_ended a)
  wake : KOnly σ o.EXITED_wake_all

/-- The state at the end of an iteration. -/
def ctlSt : Rust.Ctl (Mm.TrapFrame × UInt32 × Mm.St) (Unit × Mm.St) → Mm.St
  | .next x => x.2.2
  | .brk x => x.2.2
  | .ret x => x.2

theorem lifeW_pre {σ : Sys} {q : Nat} {p : UInt64} {st st1 st2 : Mm.St} {new : Option UInt64} (k : UK σ q st st1)
    (h : LifeW p st1 st2 new) : LifeW p st st2 new := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [k.table] at h1 h2 h3 h8
  rw [k.strong] at h2 h4 h7
  rw [k.mm] at h3 h5 h6
  rw [k.pid] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem post_congr {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} (h : Post c σ s q p st)
    (e : mmuSt st' = mmuSt st) (em : st'.Process_mm = st.Process_mm) : Post c σ s q p st' := by
  refine ⟨by rw [e]; exact h.rel, fun m hm => h.mm m (by rw [← em]; exact hm), ⟨fun a m ha hm => h.objs.other a m ha
    (by rw [← em]; exact hm), fun a b ma mb r P R hab ha hb => h.objs.inj a b ma mb r P R hab (by rw [← em]; exact ha)
    (by rw [← em]; exact hb)⟩, h.ttbr, fl_congr h.fl e⟩

theorem lifeW_post {p : UInt64} {st st1 st2 : Mm.St} {new : Option UInt64} (h : LifeW p st st1 new)
    (ht : st2.TABLE = st1.TABLE) (hs : st2.Process_strong = st1.Process_strong) (hm : st2.Process_mm = st1.Process_mm)
    (hp : st2.Process_pid = st1.Process_pid) : LifeW p st st2 new := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [← ht] at h1 h2 h3 h8 h9
  rw [← hs] at h2 h5
  rw [← hm] at h5 h6 h9
  rw [← hp] at h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **One iteration of `process_main`'s run loop** (`process.rs:439-470`):
the kill check, the user code until it traps (`run_user`), and the trap's
handling: a system call is `dispatch` (`dispatch_life`), the rest touches
kernel objects and the process's fault record only. -/
theorem iter_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) (hb : c.mmu.BOOT_L1.toNat ≠ 0) {σ : Sys} {s : State}
    {q : Nat} {p : UInt64} {st : Mm.St} {o : Ops} (ok : OpsOk c σ o) (mo : MainOk c σ p o) (E : Pre c σ s q p st)
    (hself : 2 ≤ st.Process_strong p) (hkeys : KeysNodup st.TABLE) (hmmp : ∃ m, st.Process_mm p = .some m)
    {frame fr : Mm.TrapFrame} {b : UInt32} {r : Rust.Ctl (Mm.TrapFrame × UInt32 × Mm.St) (Unit × Mm.St)}
    (h : o.iter c p frame (fr, b, st) = .ok r) :
    ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p (ctlSt r) ∧ LifeW p st (ctlSt r) new := by
  unfold Ops.iter Mm.process_main.loop_1 at h
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  have k5 := uk_kOnly (uk_refl σ q st) (mo.killed p) h5
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact life_uk E k5
  obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
  have hmmp' := hmmp
  obtain ⟨m0, hm0⟩ := hmmp'
  obtain ⟨P0, hP0⟩ := E.mm m0 hm0
  have k6 := uk_trans k5 (mo.run _ _ _ m0 q P0 (by rw [k5.mm]; exact hm0) hP0 h6)
  cases hx : t6.1.1 with
  | Interrupted =>
    rw [hx] at h
    cases h
    exact life_uk E k6
  | Exception esr far =>
    rw [hx] at h
    obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
    have k8 := uk_kOnly k6 (mo.classify _ _ _) h8
    cases hy : t8.1 with
    | Syscall x =>
      rw [hy] at h
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨t9, _, h⟩ := Rust.bind_eq_ok h
        obtain ⟨t10, _, h⟩ := Rust.bind_eq_ok h
        obtain ⟨ob, hob, h⟩ := Rust.bind_eq_ok h
        have eob : ob.2.addr = t8.2.stack.addr := by
          unfold Rust.stackObj at hob
          rcases ite_ok hob with ⟨_, hob⟩ | ⟨_, hob⟩
          · cases hob
          · cases hob
            rfl
        have k11 : UK σ q st { { t8.2 with Process_in_syscall := Rust.Field.set t8.2.Process_in_syscall p (Rust.trunc32 (Rust.min t9 t10)) } with stack := ob.2, TrapFrame_x := Rust.Field.set t8.2.TrapFrame_x ob.1 t6.1.2.x } :=
          uk_step k8 rfl rfl rfl eob rfl rfl rfl rfl rfl (fun _ _ hne => absurd rfl hne)
        obtain ⟨t11, h11, h⟩ := Rust.bind_eq_ok h
        have E11 := pre_uk E k11.w
        obtain ⟨σ', s', new, hs, hP, hL⟩ := ops_dispatch_life hc hb ok E11 (by rw [k11.strong]; exact hself)
          (by rw [k11.table]; exact hkeys) (by rw [k11.mm]; exact hmmp) h11
        have hs0 := (uk_steps E.rel k11.w).1
        have fin : ∃ σ' s' new, Steps σ s σ' s' ∧
            Post c σ' s' q p { t11.2 with Process_in_syscall := Rust.Field.set t11.2.Process_in_syscall p (Mm.NO_SYSCALL c) } ∧
            LifeW p st { t11.2 with Process_in_syscall := Rust.Field.set t11.2.Process_in_syscall p (Mm.NO_SYSCALL c) } new :=
          ⟨σ', s', new, Mmu.steps_trans hs0 hs, post_congr hP rfl rfl, lifeW_post (lifeW_pre k11 hL) rfl rfl rfl rfl⟩
        cases ha : t11.1 with
        | Return v =>
          rw [ha] at h
          obtain ⟨a, _, h⟩ := Rust.bind_eq_ok h
          cases h
          exact fin
        | Exit code =>
          rw [ha] at h
          cases h
          exact fin
      · obtain ⟨t12, _, h⟩ := Rust.bind_eq_ok h
        obtain ⟨a1, _, h⟩ := Rust.bind_eq_ok h
        cases h
        exact life_uk E k8
    | WaitForInterrupt =>
      rw [hy] at h
      obtain ⟨t13, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t14, h14, h⟩ := Rust.bind_eq_ok h
      cases h
      exact life_uk E (uk_kOnly k8 ok.hyield_now h14)
    | Fault x1 x2 =>
      rw [hy] at h
      obtain ⟨t15, h15, h⟩ := Rust.bind_eq_ok h
      have k15 := uk_kOnly k8 (mo.fmt _) h15
      obtain ⟨t16, h16, h⟩ := Rust.bind_eq_ok h
      obtain ⟨k16, _, _⟩ := uk_placeBytes E k15 h16
      obtain ⟨t17, h17, h⟩ := Rust.bind_eq_ok h
      have k17 := uk_kOnly k16 (mo.write _) h17
      obtain ⟨t18, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t19, _, h⟩ := Rust.bind_eq_ok h
      cases h
      exact life_uk E (uk_same k17 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-! ## `process_main`'s prologue: its tables loaded -/

theorem bv_boot {σ : Sys} {c : Mmu.Ctx} (hb : c.BOOT_L1.toNat = σ.K.l1f * 4096) : Rust.Arm.bv c.BOOT_L1 = kernelTtbr σ.K := by
  show BitVec.ofNat 64 c.BOOT_L1.toNat = BitVec.ofNat 64 (σ.K.l1f * 4096 + 2 ^ 48 * 0)
  rw [hb, Nat.mul_zero, Nat.add_zero]

/-- `AddressSpace::ttbr0()` of a live address space's handle is its TTBR0. -/
theorem ttbr0_eq {σ : Sys} {c : Mmu.Ctx} {self : Mmu.AddressSpace} {p : Nat} {P : Proc} {v : UInt64}
    (hh : Mmu.Handle σ p P self) (hl1 : P.l1 < 2 ^ 36) (h : Mmu.AddressSpace.ttbr0 c self = .ok v) :
    Rust.Arm.bv v = ttbrOf P.l1 P.asid := by
  have hv := (Rust.ok_inj h).symm
  subst hv
  show BitVec.ofNat 64 (self.l1 ||| (Rust.u8ToU64 self.asid <<< (48 : UInt64))).toNat = BitVec.ofNat 64 (P.l1 * 4096 + 2 ^ 48 * P.asid)
  have hlt8 : self.asid.toNat < 256 := self.asid.toNat_lt
  have ha : (Rust.u8ToU64 self.asid).toNat = P.asid := by
    show self.asid.toNat % UInt64.size = P.asid
    rw [Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega), hh.asid]
  have hlt : P.asid < 256 := by
    rw [← hh.asid]
    exact hlt8
  have e : (Rust.u8ToU64 self.asid <<< (48 : UInt64)).toNat = 2 ^ 48 * P.asid := by
    rw [UInt64.toNat_shiftLeft, ha, Nat.shiftLeft_eq]
    show P.asid * 2 ^ 48 % 2 ^ 64 = 2 ^ 48 * P.asid
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have k : 2 ^ 12 * P.l1 ||| (0 + 2 ^ 12 * (2 ^ 36 * P.asid)) = 0 + 2 ^ 12 * (P.l1 + 2 ^ 36 * P.asid) := or_desc hl1 (by decide)
  have e1 : self.l1.toNat = 2 ^ 12 * P.l1 := by
    rw [hh.l1]
    omega
  have e2 : 2 ^ 48 * P.asid = 0 + 2 ^ 12 * (2 ^ 36 * P.asid) := by omega
  have key : self.l1.toNat ||| (Rust.u8ToU64 self.asid <<< (48 : UInt64)).toNat = P.l1 * 4096 + 2 ^ 48 * P.asid := by
    rw [e, e1, e2, k]
    omega
  rw [UInt64.toNat_or, key]

/-- The `TTBR0_EL1` write `set_address_space` logs: accepted when the
value is the kernel's tables or a live address space's, and memory unchanged. -/
theorem setas_steps {c : Mm.Ctx} {σ : Sys} {s : State} {st : Mm.St} {x : UInt64} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (hx : TtbrOk σ (Rust.Arm.bv x)) :
    Steps σ s σ (Mmu.after [.dsbIshst, .msrTtbr0 x, .isb] s (mmuSt st)) ∧
      Mmu.Rel c.mmu σ (mmuSt { st with asm := st.asm ++ [.dsbIshst, .msrTtbr0 x, .isb] })
        (Mmu.after [.dsbIshst, .msrTtbr0 x, .isb] s (mmuSt st)) ∧
      (Mmu.after [.dsbIshst, .msrTtbr0 x, .isb] s (mmuSt st)).sys.TTBR0_EL1 = Rust.Arm.bv x := by
  have hs : Steps σ s σ (Rust.Arm.run [.dsbIshst, .msrTtbr0 x, .isb] s) :=
    El1Rust.run_steps _ s (by
      show El1Rust.InsOk σ .dsbIshst ∧ El1Rust.InsOk σ (.msrTtbr0 x) ∧ El1Rust.InsOk σ .isb ∧ True
      exact ⟨True.intro, hx, True.intro, True.intro⟩)
  have e : Mmu.after [.dsbIshst, .msrTtbr0 x, .isb] s (mmuSt st) = Rust.Arm.run [.dsbIshst, .msrTtbr0 x, .isb] s := by
    have hm : armMem (mmuSt st).mem = (Rust.Arm.run [.dsbIshst, .msrTtbr0 x, .isb] s).mem := by
      rw [El1Rust.run_mem]
      exact hr.mem.symm
    show { Rust.Arm.run [.dsbIshst, .msrTtbr0 x, .isb] s with mem := armMem (mmuSt st).mem } = _
    rw [hm]
  rw [e]
  exact ⟨hs, ⟨steps_good hr.good hs, by rw [El1Rust.run_mem]; exact hr.mem, hr.pool, hr.coupled, hr.live,
    hr.asids, hr.boot⟩, rfl⟩

/-- A kernel-only run (`OK`: no guarded byte, nor the allocators, the
memory maps, the table, the counts or the pids changed) keeps the
invariant, the phases' references the same. -/
theorem inv_ok {c : Mm.Ctx} {w : W} {st' : Mm.St} {ph : UInt64 → Ph} (hI : Inv c w) (o : OK w.σ w.st st')
    (hph : ∀ a, ph a ≠ .none → w.ph a ≠ .none) (hthr : ∀ a, thr (ph a) = thr (w.ph a)) :
    ∃ s', Steps w.σ w.s w.σ s' ∧ s'.sys.TTBR0_EL1 = w.s.sys.TTBR0_EL1 ∧ Inv c ⟨w.σ, s', st', ph, w.cur⟩ := by
  obtain ⟨hs, hr⟩ := rel_mem (m' := mmuSt st') hI.rel o.pool o.asids (fun x hx => o.mem x (Or.inl hx))
  refine ⟨_, hs, rfl, ⟨hr, fl_mem hI.rel hI.fl o.pool o.asids (fun x hx => o.mem x (Or.inr (Or.inr hx))),
    ⟨fun a m hm => hI.obj.live a m (by rw [← o.mm]; exact hm), fun a b ma mb r P R hab ha hb =>
      hI.obj.inj a b ma mb r P R hab (by rw [← o.mm]; exact ha) (by rw [← o.mm]; exact hb)⟩,
    by show KeysNodup st'.TABLE; rw [o.table]; exact hI.keys,
    fun k a hk => by show st'.Process_pid a = k; rw [o.pid]; exact hI.pidk k a (by rw [← o.table]; exact hk),
    fun a => by show st'.Process_strong a = _; rw [o.strong, o.table, hthr a]; exact hI.cnt a,
    fun a ha => by
      show (∃ m, st'.Process_mm a = .some m) ∧ 1 ≤ occ a (Rust.mapValues st'.TABLE)
      rw [o.mm, o.table]
      exact hI.live a (hph a ha), ?_⟩⟩
  rcases hI.ttbr with hk | ⟨p, m, r, P, hc, hp, hm, hh, ht⟩
  · exact Or.inl hk
  · refine Or.inr ⟨p, m, r, P, hc, fun e => ?_, by show st'.Process_mm p = _; rw [o.mm]; exact hm, hh, ht⟩
    have e' : ph p = .none := e
    have h1 := hthr p
    have h2 : thr (ph p) = 0 := by rw [e']; rfl
    rw [h2, thr_ne hp] at h1
    cases h1

/-- `set_address_space(v)` for the kernel's tables or the current
process's keeps the invariant. -/
theorem inv_setas {c : Mm.Ctx} {w : W} {x : UInt64} (hI : Inv c w)
    (hx : Rust.Arm.bv x = kernelTtbr w.σ.K ∨ ∃ p m r P, w.cur = .some p ∧ w.ph p ≠ .none ∧ w.st.Process_mm p = .some m ∧
      Mmu.Handle w.σ r P m.space ∧ Rust.Arm.bv x = ttbrOf P.l1 P.asid) :
    ∃ s', Steps w.σ w.s w.σ s' ∧ s'.sys.TTBR0_EL1 = Rust.Arm.bv x ∧
      Inv c ⟨w.σ, s', { w.st with asm := w.st.asm ++ [.dsbIshst, .msrTtbr0 x, .isb] }, w.ph, w.cur⟩ := by
  have hok : TtbrOk w.σ (Rust.Arm.bv x) := by
    rcases hx with hk | ⟨p, m, r, P, _, _, _, hh, ht⟩
    · exact Or.inl hk
    · exact Or.inr ⟨r, P, hh.live, ht⟩
  obtain ⟨hs, hr, ht⟩ := setas_steps (st := w.st) hI.rel hok
  refine ⟨_, hs, ht, ⟨hr, hI.fl, ⟨hI.obj.live, hI.obj.inj⟩, hI.keys, hI.pidk, hI.cnt, hI.live, ?_⟩⟩
  show (Mmu.after [.dsbIshst, .msrTtbr0 x, .isb] w.s (mmuSt w.st)).sys.TTBR0_EL1 = _ ∨ _
  rw [ht]
  exact hx

/-- **`process_main`'s prologue** (`process.rs:430-436`): the thread
published, the process's tables loaded (`set_address_space`), nothing else
that the invariant constrains changed; the thread enters its run loop. -/
theorem pre_life {c : Mm.Ctx} {w : W} {p : UInt64} {o : Ops} (hI : Inv c w) (hcur : w.cur = .some p)
    (hph : w.ph p ≠ .none) (mo : MainOk c w.σ p o) {frame : Mm.TrapFrame} {r : Mm.TrapFrame × UInt32 × Mm.St}
    (h : o.pre c p frame w.st = .ok r) :
    ∃ s', Steps w.σ w.s w.σ s' ∧ Inv c ⟨w.σ, s', r.2.2, w.ph, w.cur⟩ := by
  obtain ⟨⟨m, hm⟩, _⟩ := hI.live p hph
  obtain ⟨q', P, hh⟩ := hI.obj.live p m hm
  unfold Ops.pre Mm.process_main.pre at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have o1 := mo.current w.st t ht
  have o2 : OK w.σ w.st { t.2 with Process_thread := Rust.Field.set t.2.Process_thread p (Option.some t.1) } :=
    ⟨o1.asids, o1.pool, o1.asm, o1.stack, o1.bufs, o1.mm, o1.mem, o1.strong, o1.table, o1.pid⟩
  obtain ⟨s1, hs1, _, hI1⟩ := inv_ok (ph := w.ph) hI o2 (fun _ h => h) (fun _ => rfl)
  have hm2 : (t.2).Process_mm p = .some m := by rw [o1.mm]; exact hm
  rw [hm2] at h
  obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
  obtain ⟨v, hv, ht2'⟩ := Rust.bind_eq_ok ht2
  have e2 := (Rust.ok_inj ht2').symm
  subst e2
  obtain ⟨v', hv', hvv⟩ := Rust.bind_eq_ok hv
  have e3 := (Rust.ok_inj hvv).symm
  subst e3
  obtain ⟨t3, ht3, h⟩ := Rust.bind_eq_ok h
  have e4 := Rust.ok_inj ht3
  subst e4
  obtain ⟨t4, ht4, h⟩ := Rust.bind_eq_ok h
  have e5 := (Rust.ok_inj h).symm
  subst e5
  have hset := mo.setas _ _ _ ht4
  have hl1 := (hI.rel.good.inv.procs q' P hh.live).l1_lt
  obtain ⟨v'', hv'', ev⟩ := Rust.bind_eq_ok hv'
  have ev' := Rust.ok_inj ev
  subst ev'
  have hbv := ttbr0_eq hh hl1 hv''
  let w1 : W := ⟨w.σ, s1, { t.2 with Process_thread := Rust.Field.set t.2.Process_thread p (Option.some t.1) }, w.ph, w.cur⟩
  have hx : Rust.Arm.bv (if v'' = 0 then c.mmu.BOOT_L1 else v'') = kernelTtbr w1.σ.K ∨ ∃ p m r P, w1.cur = .some p ∧ w1.ph p ≠ .none ∧
      w1.st.Process_mm p = .some m ∧ Mmu.Handle w1.σ r P m.space ∧ Rust.Arm.bv (if v'' = 0 then c.mmu.BOOT_L1 else v'') = ttbrOf P.l1 P.asid := by
    by_cases e : v'' = 0
    · rw [if_pos e]
      exact Or.inl (bv_boot hI.rel.boot)
    · rw [if_neg e]
      exact Or.inr ⟨p, m, q', P, hcur, hph, hm2, hh, hbv⟩
  obtain ⟨s2, hs2, _, hI2⟩ := inv_setas (w := w1) hI1 hx
  refine ⟨s2, Mmu.steps_trans hs1 hs2, ?_⟩
  show Inv c ⟨w.σ, s2, t4.2, w.ph, w.cur⟩
  rw [hset]
  exact hI2

/-! ## `exit_process` and the end of `process_main` -/

/-- What the rest of `exit_process` keeps, after the address space's drop:
the allocators, the log, the memory maps, the pids, and every byte guarded
in the system `σ`. -/
structure Tl (σ : Sys) (st cur : Mm.St) : Prop where
  asids : cur.ASIDS = st.ASIDS
  pool : cur.POOL = st.POOL
  asm : cur.asm = st.asm
  mm : cur.Process_mm = st.Process_mm
  pid : cur.Process_pid = st.Process_pid
  mem : ∀ x, Guarded σ x → cur.mem x = st.mem x

theorem tl_refl (σ : Sys) (st : Mm.St) : Tl σ st st := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem tl_trans {σ : Sys} {a b d : Mm.St} (h1 : Tl σ a b) (h2 : Tl σ b d) : Tl σ a d :=
  ⟨h2.asids.trans h1.asids, h2.pool.trans h1.pool, h2.asm.trans h1.asm, h2.mm.trans h1.mm, h2.pid.trans h1.pid,
    fun x hx => (h2.mem x hx).trans (h1.mem x hx)⟩

theorem tl_ok {σ : Sys} {a b d : Mm.St} (h : Tl σ a b) (o : OK σ b d) : Tl σ a d :=
  tl_trans h ⟨o.asids, o.pool, o.asm, o.mm, o.pid, o.mem⟩

theorem tl_same {σ : Sys} {a b d : Mm.St} (h : Tl σ a b) (ha : d.ASIDS = b.ASIDS) (hp : d.POOL = b.POOL)
    (hs : d.asm = b.asm) (hm : d.Process_mm = b.Process_mm) (hpid : d.Process_pid = b.Process_pid) (hme : d.mem = b.mem) :
    Tl σ a d :=
  tl_trans h ⟨ha, hp, hs, hm, hpid, fun x _ => by rw [hme]⟩

/-- `Tl` with the table and the counts unchanged. -/
def TA (σ : Sys) (st cur : Mm.St) : Prop := Tl σ st cur ∧ cur.TABLE = st.TABLE ∧ cur.Process_strong = st.Process_strong

theorem ta_ok {σ : Sys} {a b d : Mm.St} (h : TA σ a b) (o : OK σ b d) : TA σ a d :=
  ⟨tl_ok h.1 o, o.table.trans h.2.1, o.strong.trans h.2.2⟩

theorem ta_same {σ : Sys} {a b d : Mm.St} (h : TA σ a b) (ha : d.ASIDS = b.ASIDS) (hp : d.POOL = b.POOL)
    (hs : d.asm = b.asm) (hm : d.Process_mm = b.Process_mm) (hpid : d.Process_pid = b.Process_pid) (hme : d.mem = b.mem)
    (ht : d.TABLE = b.TABLE) (hst : d.Process_strong = b.Process_strong) : TA σ a d :=
  ⟨tl_same h.1 ha hp hs hm hpid hme, ht.trans h.2.1, hst.trans h.2.2⟩

/-- The model after destroying an address space: every byte it guards was
guarded before. -/
theorem sub_any {σ : Sys} (r A : Nat) : MmRust.Sub ((σ.destroy r).freeAsid A) σ (r + 1) :=
  sub_destroy (by omega) A

theorem ok_sub {σ' σ : Sys} {q : Nat} {a b : Mm.St} (h : MmRust.Sub σ' σ q) (o : OK σ a b) : OK σ' a b :=
  ⟨o.asids, o.pool, o.asm, o.stack, o.bufs, o.mm, fun x hx => o.mem x (guarded_sub h hx), o.strong, o.table, o.pid⟩

theorem allL_imp {β : Type} {P Q : β → Prop} (h : ∀ x, P x → Q x) : ∀ (l : List β), AllL P l → AllL Q l
  | [], _ => True.intro
  | x :: l, ⟨hx, hl⟩ => ⟨h x hx, allL_imp h l hl⟩

theorem allL_append {β : Type} {P : β → Prop} : ∀ (l m : List β), AllL P l → AllL P m → AllL P (l ++ m)
  | [], _, _, hm => hm
  | x :: l, m, ⟨hx, hl⟩, hm => ⟨hx, allL_append l m hl hm⟩

theorem occ_append' (a : UInt64) : ∀ (l m : List UInt64), occ a (l ++ m) = occ a l + occ a m
  | [], m => by show occ a m = 0 + occ a m; omega
  | x :: l, m => by
    show (if x = a then 1 else 0) + occ a (l ++ m) = ((if x = a then 1 else 0) + occ a l) + occ a m
    rw [occ_append' a l m]
    omega

theorem occ_opt (a : UInt64) (o : Option UInt64) : occ a (Rust.optToList o) = if o = .some a then 1 else 0 := by
  cases o with
  | none => rfl
  | some b =>
    show (if b = a then 1 else 0) + 0 = _
    by_cases e : b = a
    · rw [if_pos e, if_pos (by rw [e])]
    · rw [if_neg e, if_neg (fun h => e (Option.some.inj h))]

theorem occ_none_of {P : UInt64 → Prop} {a : UInt64} (ha : ¬ P a) : ∀ (l : List UInt64), AllL P l → occ a l = 0
  | [], _ => rfl
  | x :: l, ⟨hx, hl⟩ => by
    show (if x = a then 1 else 0) + occ a l = 0
    rw [occ_none_of ha l hl]
    by_cases e : x = a
    · rw [e] at hx
      exact absurd hx ha
    · rw [if_neg e]

/-- A key's value is the object whose pid it is: in a table whose keys are
distinct and are their objects' pids, an object in it is at its pid. -/
theorem get_of_val (P : UInt64 → UInt32) : ∀ (l : List (UInt32 × UInt64)), KeysNodup l →
    (∀ k a, Rust.mapGet k l = .some a → P a = k) → ∀ a, 1 ≤ occ a (Rust.mapValues l) → Rust.mapGet (P a) l = .some a
  | [], _, _, a, h => absurd h (by show ¬ 1 ≤ 0; omega)
  | ⟨k', v⟩ :: l, hn, hp, a, h => by
    obtain ⟨h1, h2⟩ := hn
    have h1' : Rust.mapGet k' l = .none := h1
    have hv : P v = k' := hp k' v (if_pos (decide_eq_true rfl))
    by_cases e : v = a
    · rw [← e, hv]
      exact if_pos (decide_eq_true rfl)
    · have h' : 1 ≤ occ a (Rust.mapValues l) := by
        have e2 : occ a (Rust.mapValues ((k', v) :: l)) = (if v = a then 1 else 0) + occ a (Rust.mapValues l) := rfl
        rw [e2, if_neg e] at h
        omega
      have hp' : ∀ k b, Rust.mapGet k l = .some b → P b = k := fun k b hb => by
        by_cases ek : decide (k' = k) = true
        · have e3 : k' = k := of_decide_eq_true ek
          rw [← e3, h1'] at hb
          cases hb
        · exact hp k b (by
            show (if decide (k' = k) = true then Option.some v else Rust.mapGet k l) = .some b
            rw [if_neg ek]
            exact hb)
      have ih := get_of_val P l h2 hp' a h'
      show (if decide (k' = P a) = true then Option.some v else Rust.mapGet (P a) l) = .some a
      by_cases ek : decide (k' = P a) = true
      · have e3 : k' = P a := of_decide_eq_true ek
        rw [← e3, h1'] at ih
        cases ih
      · rw [if_neg ek]
        exact ih

/-- `filter(..).map(..).collect()` over objects: each value the map gives
is `G` of an object of the list that passed the filter (`F`). -/
theorem filterMap_gone {S : Type} {f : UInt64 → S → Rust.Out (Bool × S)} {g : UInt64 → S → Rust.Out (UInt32 × S)}
    {I : S → Prop} {F : UInt64 → Prop} {G : UInt64 → UInt32 → Prop}
    (hf : ∀ a s r, I s → f a s = .ok r → I r.2 ∧ (r.1 = true → F a))
    (hg : ∀ a s r, I s → F a → g a s = .ok r → I r.2 ∧ G a r.1) :
    ∀ (l : List UInt64) (s : S) (r : List UInt32 × S), I s → Rust.filterMapM f g l s = .ok r →
      I r.2 ∧ AllL (fun y => ∃ a, 1 ≤ occ a l ∧ F a ∧ G a y) r.1
  | [], s, r, hs, e => by
    cases e
    exact ⟨hs, True.intro⟩
  | a :: l, s, r, hs, e => by
    have mono : ∀ y, (∃ b, 1 ≤ occ b l ∧ F b ∧ G b y) → ∃ b, 1 ≤ occ b (a :: l) ∧ F b ∧ G b y :=
      fun y ⟨b, hb, fb, gb⟩ => ⟨b, by show 1 ≤ (if a = b then 1 else 0) + occ b l; omega, fb, gb⟩
    obtain ⟨r1, h1, e⟩ := Rust.bind_eq_ok e
    obtain ⟨i1, f1⟩ := hf a s r1 hs h1
    by_cases hb : r1.1 = true
    · rw [if_pos hb] at e
      obtain ⟨q, hq, e⟩ := Rust.bind_eq_ok e
      obtain ⟨i2, g2⟩ := hg a r1.2 q i1 (f1 hb) hq
      obtain ⟨t, ht, e⟩ := Rust.bind_eq_ok e
      have e' := Rust.ok_inj e
      rw [← e']
      obtain ⟨i3, a3⟩ := filterMap_gone hf hg l q.2 t i2 ht
      exact ⟨i3, ⟨⟨a, by show 1 ≤ (if a = a then 1 else 0) + occ a l; rw [if_pos rfl]; omega, f1 hb, g2⟩,
        allL_imp mono _ a3⟩⟩
    · rw [if_neg hb] at e
      obtain ⟨i3, a3⟩ := filterMap_gone hf hg l r1.2 r i1 e
      exact ⟨i3, allL_imp mono _ a3⟩

/-- Dropping a reference to an object with no memory map: `Tl`, the
table unchanged, its count one less. -/
theorem dropArc_tl {c : Mm.Ctx} {σ : Sys} {st cur : Mm.St} {a : UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St} (hfd : ∀ x, KOnly σ (drop_FdTable x))
    (ht : Tl σ st cur) (hm : cur.Process_mm a = .none) (e : Mm.Process.dropArc c drop_FdTable a cur = .ok r) :
    Tl σ st r.2 ∧ r.2.TABLE = cur.TABLE ∧ r.2.Process_strong = Rust.Field.set cur.Process_strong a (cur.Process_strong a - 1) ∧
      cur.Process_strong a ≠ 0 := by
  obtain ⟨t1, s1, _, n1, _⟩ := dropArc_nomm hfd hm e
  refine ⟨?_, t1, s1, n1⟩
  unfold Mm.Process.dropArc at e
  rw [if_neg n1] at e
  by_cases h1 : cur.Process_strong a = 1
  · rw [if_pos h1] at e
    obtain ⟨r0, h0', e⟩ := Rust.bind_eq_ok e
    obtain ⟨r1, h1', e⟩ := Rust.bind_eq_ok e
    cases e
    rw [hm] at h0'
    cases h0'
    have eq : { cur with Process_mm := Rust.Field.set cur.Process_mm a .none } = cur := by
      rw [← hm, field_set_self]
    rw [eq] at h1'
    exact tl_same (tl_ok ht (hfd _ _ r1 h1')) rfl rfl rfl rfl rfl rfl
  · rw [if_neg h1] at e
    cases e
    exact tl_same ht rfl rfl rfl rfl rfl rfl

/-- Dropping the reaped processes' references. -/
theorem dropReaped {c : Mm.Ctx} {σ : Sys} {st : Mm.St}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} (hfd : ∀ x, KOnly σ (drop_FdTable x)) :
    ∀ (l : List UInt64) (cur : Mm.St) (r : Unit × Mm.St), Tl σ st cur → AllL (fun b => cur.Process_mm b = .none) l →
      Rust.dropListM (Mm.Process.dropArc c drop_FdTable) l cur = .ok r →
      Tl σ st r.2 ∧ r.2.TABLE = cur.TABLE ∧ ∀ a, r.2.Process_strong a + occ a l = cur.Process_strong a
  | [], cur, r, ht, _, e => by
    cases e
    exact ⟨ht, rfl, fun a => rfl⟩
  | b :: l, cur, r, ht, hl, e => by
    obtain ⟨hb, hl⟩ := hl
    obtain ⟨u, hu, e⟩ := Rust.bind_eq_ok e
    obtain ⟨t1, e1, s1, n1⟩ := dropArc_tl hfd ht hb hu
    have em : u.2.Process_mm = cur.Process_mm := t1.mm.trans ht.mm.symm
    have hl' : AllL (fun b => u.2.Process_mm b = .none) l := by
      rw [em]
      exact hl
    obtain ⟨t2, e2, s2⟩ := dropReaped hfd l u.2 r t1 hl' e
    refine ⟨t2, e2.trans e1, fun a => ?_⟩
    have h2 := s2 a
    rw [s1] at h2
    show r.2.Process_strong a + ((if b = a then 1 else 0) + occ a l) = cur.Process_strong a
    by_cases eb : b = a
    · subst eb
      have e3 : Rust.Field.set cur.Process_strong b (cur.Process_strong b - 1) b = cur.Process_strong b - 1 := if_pos rfl
      rw [e3] at h2
      rw [if_pos rfl]
      omega
    · have e3 : Rust.Field.set cur.Process_strong b (cur.Process_strong b - 1) a = cur.Process_strong a :=
        if_neg (Ne.symm eb)
      rw [e3] at h2
      rw [if_neg eb]
      omega

theorem loopThen_next {σ ρ β : Type} {I : σ → Prop} {c : Rust.Ctl σ ρ} {k : σ → Rust.Out β} {ret : ρ → Rust.Out β}
    {res : β} (hc : MmRust.CtlOk I (fun _ => False) c) (h : Rust.loopThen c k ret = .ok res) : ∃ s, I s ∧ k s = .ok res := by
  cases c with
  | next s => exact ⟨s, hc, h⟩
  | brk s => exact ⟨s, hc, h⟩
  | ret x => exact absurd hc (fun f => f)

/-- What the loop that takes the exited orphans out of the table keeps:
the entries taken out are in `reaped`, each an object with no memory map. -/
def RemI (σ : Sys) (st : Mm.St) (x : List UInt64 × Mm.St) : Prop :=
  Tl σ st x.2 ∧ x.2.Process_strong = st.Process_strong ∧
  (∀ a, occ a (Rust.mapValues x.2.TABLE) + occ a x.1 = occ a (Rust.mapValues st.TABLE)) ∧ KeysNodup x.2.TABLE ∧
  (∀ k b, Rust.mapGet k x.2.TABLE = .some b → Rust.mapGet k st.TABLE = .some b) ∧
  AllL (fun b => st.Process_mm b = .none) x.1

/-- The phases after `p`'s thread ends. -/
def phEnd (ph : UInt64 → Ph) (p : UInt64) : UInt64 → Ph := fun a => if a = p then .none else ph a

/-- **The end of `process_main`** (`process.rs:471-472`): `exit_process`
(`process.rs:357-411`: the kernel's tables loaded, the address space
dropped, the files closed, the children orphaned, the exit status set, the
orphans that have exited reaped) and the drop of the thread's reference.
The invariant holds after it, with the process's thread gone and a kernel
thread on the core. -/
theorem post_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {w : W} {p : UInt64} {o : Ops} (hI : Inv c w)
    (hph : w.ph p ≠ .none) (ok : OpsOk c w.σ o) (mo : MainOk c w.σ p o) {frame fr : Mm.TrapFrame} {b : UInt32}
    {r : Unit × Mm.St} (h : o.post c p frame (fr, b, w.st) = .ok r) :
    ∃ σ' s', Steps w.σ w.s σ' s' ∧ Inv c ⟨σ', s', r.2, phEnd w.ph p, .none⟩ := by
  obtain ⟨⟨m, hm⟩, _⟩ := hI.live p hph
  obtain ⟨rq, P, hh⟩ := hI.obj.live p m hm
  unfold Ops.post Mm.process_main.post at h
  obtain ⟨t20, h20, h⟩ := Rust.bind_eq_ok h
  obtain ⟨r21, h21, h⟩ := Rust.bind_eq_ok h
  have er := (Rust.ok_inj h).symm
  subst er
  unfold Mm.exit_process at h20
  -- `set_address_space(0)`
  obtain ⟨t, ht, h20⟩ := Rust.bind_eq_ok h20
  have hset := mo.setas _ _ _ ht
  obtain ⟨s1, hs1, ht1, hI1⟩ := inv_setas (x := if (0 : UInt64) = 0 then c.mmu.BOOT_L1 else 0) hI
    (Or.inl (by rw [if_pos rfl]; exact bv_boot hI.rel.boot))
  have hI1' : Inv c ⟨w.σ, s1, t.2, w.ph, w.cur⟩ := by
    rw [hset]
    exact hI1
  have hk1 : s1.sys.TTBR0_EL1 = kernelTtbr w.σ.K := by
    rw [ht1, if_pos rfl]
    exact bv_boot hI.rel.boot
  have tT : t.2.TABLE = w.st.TABLE := by rw [hset]
  have tS : t.2.Process_strong = w.st.Process_strong := by rw [hset]
  have tM : t.2.Process_mm = w.st.Process_mm := by rw [hset]
  have tP : t.2.Process_pid = w.st.Process_pid := by rw [hset]
  have hm1 : t.2.Process_mm p = .some m := by rw [tM]; exact hm
  rw [hm1] at h20
  -- the address space's drop
  obtain ⟨rd, hrd, h20⟩ := Rust.bind_eq_ok h20
  have hd0 : Mm.Mm.drop c m { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } = .ok rd := hrd
  unfold Mm.Mm.drop at hd0
  obtain ⟨d1, hd1, hd0⟩ := Rust.bind_eq_ok hd0
  obtain ⟨d2, hd2, hd1⟩ := Rust.bind_eq_ok hd1
  have ed1 := (Rust.ok_inj hd1).symm
  subst ed1
  have ed0 := (Rust.ok_inj hd0).symm
  subst ed0
  have hd : Mmu.AddressSpace.drop c.mmu m.space (mmuSt t.2) = .ok d2 := hd2
  obtain ⟨d2a, d2b, d2c⟩ := d2
  have hnl : s1.sys.TTBR0_EL1 ≠ ttbrOf P.l1 P.asid := by
    rw [hk1]
    exact kernelTtbr_ne hI.rel.good.inv hh.live
  obtain ⟨_, hsd, hrd2, _, _, _, _⟩ := Mmu.drop_refines hc hI1'.rel hh hnl hd
  obtain ⟨hfl, _, hac⟩ := Mmu.drop_keeps hc ⟨hI1'.rel, hI1'.fl.1, hI1'.fl.2⟩ hh hd
  have hsub := sub_any (σ := w.σ) rq P.asid
  have hk2 : (Mmu.after (Mmu.flushAsidIns m.space.asid ++ Mmu.flushAsidIns m.space.asid) s1 d2c).sys.TTBR0_EL1 =
      kernelTtbr w.σ.K := by
    have hn : NoTtbr (Mmu.flushAsidIns m.space.asid ++ Mmu.flushAsidIns m.space.asid) := True.intro
    rw [← hk1]
    exact noTtbr_ttbr0 _ s1 hn
  have hrel3 : Mmu.Rel c.mmu ((w.σ.destroy rq).freeAsid P.asid)
      (mmuSt (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c))
      (Mmu.after (Mmu.flushAsidIns m.space.asid ++ Mmu.flushAsidIns m.space.asid) s1 d2c) := hrd2
  have hfl3 : FL c (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c) := ⟨hfl, hac⟩
  -- the files
  obtain ⟨t1, h1, h20⟩ := Rust.bind_eq_ok h20
  have A1 := ta_ok (σ := (w.σ.destroy rq).freeAsid P.asid)
    (a := wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c) ⟨tl_refl _ _, rfl, rfl⟩
    (ok.hFdTable_clear _ _ _ _ _ hrel3 h1).ok
  obtain ⟨r1, hr1, h20⟩ := Rust.bind_eq_ok h20
  have A2 := dropListM_inv (d := o.drop_File) (P := TA ((w.σ.destroy rq).freeAsid P.asid) (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c)) (fun a s r hs e => ta_ok hs (kOnly_sub hsub (ok.hdrop_File a) s r e)) _ _ _
    (ta_same (d := { t1.2.2 with Process_files := Rust.Field.set t1.2.2.Process_files p t1.2.1 }) A1 rfl rfl rfl rfl rfl rfl
      rfl rfl) hr1
  -- the children orphaned
  obtain ⟨t9, h9, h20⟩ := Rust.bind_eq_ok h20
  have A3 := forList_inv (I := TA ((w.σ.destroy rq).freeAsid P.asid) (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c)) (J := fun _ => False) (fun x s r hs e => by
    obtain ⟨u, hu, e⟩ := Rust.bind_eq_ok e
    have Au := ta_ok hs (kOnly_sub hsub (ok.hProcess_parent x) s u hu)
    rcases ite_ok e with ⟨_, e⟩ | ⟨_, e⟩
    · have er := (Rust.ok_inj e).symm
      subst er
      exact ta_same Au rfl rfl rfl rfl rfl rfl rfl rfl
    · have er := (Rust.ok_inj e).symm
      subst er
      exact Au) _ _ _ A2 h9
  obtain ⟨s9, A9, h20⟩ := loopThen_next A3 h20
  -- the status, `session_ended`
  obtain ⟨t3, h3, h20⟩ := Rust.bind_eq_ok h20
  have A4 := ta_ok (ta_same (d := { s9 with Process_status := Rust.Field.set s9.Process_status p (Option.some b) }) A9
    rfl rfl rfl rfl rfl rfl rfl rfl) (kOnly_sub hsub (mo.session_ended _) _ _ h3)
  -- the exited orphans
  obtain ⟨t6, h6, h20⟩ := Rust.bind_eq_ok h20
  obtain ⟨r2, hr2, h6⟩ := Rust.bind_eq_ok h6
  obtain ⟨hp2, _, h6⟩ := Rust.bind_eq_ok h6
  have e6 := (Rust.ok_inj h6).symm
  subst e6
  obtain ⟨A5, gone⟩ := filterMap_gone (I := TA ((w.σ.destroy rq).freeAsid P.asid) (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c))
    (F := fun a => (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_mm a = .none)
    (G := fun a y => y = (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_pid a)
    (fun a s r hs e => by
      obtain ⟨u, hu, e⟩ := Rust.bind_eq_ok e
      have er := (Rust.ok_inj e).symm
      subst er
      rcases ite_ok hu with ⟨_, hu⟩ | ⟨_, hu⟩
      · obtain ⟨v, hv, hu⟩ := Rust.bind_eq_ok hu
        have eu := (Rust.ok_inj hu).symm
        subst eu
        obtain ⟨ov, hmv⟩ := ok.hProcess_status a s v hv
        exact ⟨ta_ok hs (ok_sub hsub ov), fun hb => by rw [← hs.1.mm]; exact hmv hb⟩
      · have eu := (Rust.ok_inj hu).symm
        subst eu
        exact ⟨hs, fun hb => by cases hb⟩)
    (fun a s r hs _ e => by
      have er := (Rust.ok_inj e).symm
      subst er
      exact ⟨hs, by show s.Process_pid a = _; rw [hs.1.pid]⟩) _ _ _ A4 hr2
  have T3 : (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).TABLE = w.st.TABLE := tT
  have S3 : (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_strong = w.st.Process_strong := tS
  have P3 : (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_pid = w.st.Process_pid := tP
  have M3 : (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_mm = Rust.Field.set w.st.Process_mm p .none := by
    show Rust.Field.set t.2.Process_mm p .none = _
    rw [tM]
  have hk3 : KeysNodup (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).TABLE := by rw [T3]; exact hI.keys
  have hp3 : ∀ k a, Rust.mapGet k (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).TABLE = .some a → (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_pid a = k := fun k a e => by
    rw [P3]
    exact hI.pidk k a (by rw [← T3]; exact e)
  have hQ : AllL (fun y => ∀ b, Rust.mapGet y (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).TABLE = .some b → (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_mm b = .none) r2.1 :=
    allL_imp (Q := fun y => ∀ b, Rust.mapGet y (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).TABLE = .some b → (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_mm b = .none) (fun y hy' b hb => by
      obtain ⟨a, ha, hma, hy⟩ := hy'
      rw [A4.2.1] at ha
      have hg := get_of_val (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_pid _ hk3 hp3 a ha
      rw [← hy, hb] at hg
      have e := Option.some.inj hg
      rw [e]
      exact hma) _ gone
  -- the exited orphans taken out of the table
  obtain ⟨t8, h8, h20⟩ := Rust.bind_eq_ok h20
  have A6 := forList_inv2 (I := RemI ((w.σ.destroy rq).freeAsid P.asid) (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c)) (J := fun _ => False) (fun y x r hy hx e => by
    obtain ⟨hh1, _, e⟩ := Rust.bind_eq_ok e
    have er := (Rust.ok_inj e).symm
    subst er
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
    refine ⟨tl_same x1 rfl rfl rfl rfl rfl rfl, x2, fun a => ?_, keysNodup_remove y _ x4,
      fun k b hb => x5 k b (mapGet_remove_some k y b _ x4 hb), allL_append _ _ x6 ?_⟩
    · show occ a (Rust.mapValues (Rust.mapRemove y x.2.TABLE).2) + occ a (x.1 ++ Rust.optToList (Rust.mapRemove y x.2.TABLE).1) = _
      rw [occ_append', occ_opt, ← x3 a]
      have := occ_remove a y x.2.TABLE
      omega
    · show AllL _ (Rust.optToList (Rust.mapRemove y x.2.TABLE).1)
      cases hrm : (Rust.mapRemove y x.2.TABLE).1 with
      | none => exact True.intro
      | some b => exact ⟨hy b (x5 y b (by rw [← mapRemove_fst_w]; exact hrm)), True.intro⟩) _ hQ
    (([] : List UInt64), { r2.2 with heap := hp2 }) _
    ⟨tl_same A5.1 rfl rfl rfl rfl rfl rfl, A5.2.2, fun a => by
      show occ a (Rust.mapValues r2.2.TABLE) + 0 = _
      rw [A5.2.1, Nat.add_zero], by rw [A5.2.1]; exact hk3,
      fun k b e => by rw [← A5.2.1]; exact e, True.intro⟩ h8
  obtain ⟨x8, I8, h20⟩ := loopThen_next A6 h20
  -- their references dropped
  obtain ⟨r3, hr3, h20⟩ := Rust.bind_eq_ok h20
  obtain ⟨T9, tab9, str9⟩ := dropReaped (fun a => kOnly_sub hsub (ok.hdrop_FdTable a)) x8.1 x8.2 r3 I8.1
    (by rw [I8.1.mm]; exact I8.2.2.2.2.2) hr3
  obtain ⟨t7, h7, h20⟩ := Rust.bind_eq_ok h20
  have o7 := kOnly_sub hsub mo.wake _ _ h7
  have e20 := (Rust.ok_inj h20).symm
  subst e20
  -- the thread's own reference
  have hmp : t7.2.Process_mm p = .none := by
    rw [o7.mm, T9.mm, M3]
    exact if_pos rfl
  obtain ⟨Tf, tabf, strf, _⟩ := dropArc_tl (fun a => kOnly_sub hsub (ok.hdrop_FdTable a)) (tl_ok T9 o7) hmp h21
  -- the invariant after
  obtain ⟨hs3, hr3'⟩ := rel_mem (m' := mmuSt r21.2) hrel3 Tf.pool Tf.asids (fun x hx => Tf.mem x (Or.inl hx))
  have FT : r21.2.TABLE = x8.2.TABLE := tabf.trans (o7.table.trans tab9)
  have FM : r21.2.Process_mm = Rust.Field.set w.st.Process_mm p .none := Tf.mm.trans M3
  have FP : r21.2.Process_pid = w.st.Process_pid := Tf.pid.trans P3
  have getw : ∀ a mx, r21.2.Process_mm a = .some mx → w.st.Process_mm a = .some mx ∧ a ≠ p := by
    intro a mx hx
    rw [FM] at hx
    by_cases e : a = p
    · have e2 : Rust.Field.set w.st.Process_mm p .none a = .none := if_pos e
      rw [e2] at hx
      cases hx
    · have e2 : Rust.Field.set w.st.Process_mm p .none a = w.st.Process_mm a := if_neg e
      rw [e2] at hx
      exact ⟨hx, e⟩
  refine ⟨_, _, Mmu.steps_trans hs1 (Mmu.steps_trans hsd hs3), ⟨hr3', fl_mem hrel3 hfl3 Tf.pool Tf.asids
    (fun x hx => Tf.mem x (Or.inr (Or.inr hx))), ⟨fun a m' hm' => ?_, fun a b' ma mb r' P' R' hab ha hb' h1 h2 =>
      hI.obj.inj a b' ma mb r' P' R' hab (getw a ma ha).1 (getw b' mb hb').1 (handle_sub hsub h1) (handle_sub hsub h2)⟩,
    by show KeysNodup r21.2.TABLE; rw [FT]; exact I8.2.2.2.1,
    fun k a hk => by
      show r21.2.Process_pid a = k
      rw [FP]
      exact hI.pidk k a (by rw [← T3]; exact I8.2.2.2.2.1 k a (by rw [← FT]; exact hk)),
    fun a => ?_, fun a ha => ?_, Or.inl hk2⟩⟩
  · obtain ⟨hw, e⟩ := getw a m' hm'
    obtain ⟨r', P', hh'⟩ := hI.obj.live a m' hw
    have hne : r' ≠ rq := fun e' => hI.obj.inj a p m' m r' P' P e hw hm hh' (by rw [e']; exact hh)
    exact ⟨r', P', ⟨by show upd w.σ.procs rq .none r' = .some P'; rw [upd_ne _ _ hne]; exact hh'.live, hh'.l1, hh'.asid,
      hh'.pages⟩⟩
  · show r21.2.Process_strong a = occ a (Rust.mapValues r21.2.TABLE) + thr (phEnd w.ph p a)
    have h1 := str9 a
    have h2 := I8.2.2.1 a
    rw [T3] at h2
    have h3 : x8.2.Process_strong a = w.st.Process_strong a := by rw [I8.2.1, S3]
    have h4 := hI.cnt a
    have h5 : r21.2.Process_strong a = if a = p then r3.2.Process_strong p - 1 else r3.2.Process_strong a := by
      rw [strf, o7.strong]
      rfl
    rw [FT, h5]
    by_cases e : a = p
    · have e2 : phEnd w.ph p a = .none := if_pos e
      rw [if_pos e, e2]
      rw [e] at h1 h2 h3 h4 ⊢
      have e3 := thr_ne hph
      show _ = _ + 0
      omega
    · have e2 : phEnd w.ph p a = w.ph a := if_neg e
      rw [if_neg e, e2]
      omega
  · have ha' : phEnd w.ph p a ≠ .none := ha
    by_cases e : a = p
    · have e2 : phEnd w.ph p a = .none := if_pos e
      rw [e2] at ha'
      exact absurd rfl ha'
    have e2 : phEnd w.ph p a = w.ph a := if_neg e
    rw [e2] at ha'
    obtain ⟨⟨ma, hma⟩, hocc⟩ := hI.live a ha'
    have hma' : r21.2.Process_mm a = .some ma := by
      rw [FM]
      show (if a = p then Option.none else w.st.Process_mm a) = _
      rw [if_neg e, hma]
    refine ⟨⟨ma, hma'⟩, ?_⟩
    show 1 ≤ occ a (Rust.mapValues r21.2.TABLE)
    rw [FT]
    have h2 := I8.2.2.1 a
    rw [T3] at h2
    have h0 : occ a x8.1 = 0 := occ_none_of (P := fun b => (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_mm b = .none) (by
      show ¬ (wb { t.2 with Process_mm := Rust.Field.set t.2.Process_mm p .none } d2c).Process_mm a = .none
      rw [M3]
      show ¬ (if a = p then Option.none else w.st.Process_mm a) = .none
      rw [if_neg e, hma]
      exact fun h => by cases h) _ I8.2.2.2.2.2
    omega

/-! ## The kernel's own calls: `spawn` and `wait_child` from a kernel thread -/

/-- The phases after a `spawn`: the new process's thread made. -/
def phNew (ph : UInt64 → Ph) (new : Option UInt64) : UInt64 → Ph :=
  fun a => if new = .some a then .start else ph a

/-- **`process::spawn` from a kernel thread** (`os/src/main.rs:35`: the
console's shell) keeps the invariant, the new process's thread made. -/
theorem spawnK_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) (hb : c.mmu.BOOT_L1.toNat ≠ 0) {w : W} {o : Ops}
    (hI : Inv c w) (ok : OpsOk c w.σ o) (hB : BufsK w.σ w.st.bufs) {image : Mm.Image} {argv : List Rust.Slice}
    {opts : Mm.SpawnOptions} {r : Rust.Result UInt32 Mm.Errno × Mm.St} (h : o.spawn c image argv opts w.st = .ok r) :
    ∃ σ' s' new, Steps w.σ w.s σ' s' ∧ Inv c ⟨σ', s', r.2, phNew w.ph new, w.cur⟩ ∧ SpFr w.st new r.2 := by
  obtain ⟨pn, hfresh⟩ := free_pn hI.rel.good.inv
  have hend := spawn_end hc ok.hdrop_SpawnOptions ok.hclone_FdTableR ok.hdrop_FdTableR ok.hProcess_parentR ok.halloc_pid
    ok.hProcess_killed ok.hProcess_pgidR ok.hProcess_statusR ok.hFdTable_clear ok.hdrop_FileR ok.hbuilder_stack_size
    ok.hbuilder_name ok.hbuilder_new ok.hbuilder_cpu ok.hBuilder_spawn_process_main ok.hjoin_handle_thread ok.hset_session
    ok.hFdTable_newR ok.hOutput_file ok.hFdTable_setR ok.hFile_console ok.hresolve_program ok.hInode_with_data
    ok.hdrop_InodeR ok.hu16_at ok.hu64_at ok.hu32_at hI.rel hfresh hB h
  obtain ⟨new, fr, hcase⟩ := hend
  obtain ⟨hk, hcn, hg, hfz, hm, hpd, htb, hin⟩ := fr
  have run : ∃ σ' s', Steps w.σ w.s σ' s' ∧ Mmu.Rel c.mmu σ' (mmuSt r.2) s' ∧ s'.sys.TTBR0_EL1 = w.s.sys.TTBR0_EL1 ∧
      Grow w.σ σ' pn ∧ (c.mmu.BOOT_L1.toNat ≠ 0 → FL c w.st → FL c r.2) ∧
      (∀ a m, new = .some a → r.2.Process_mm a = .some m → ∃ P, Mmu.Handle σ' pn P m.space) ∧
      (∀ a, new = .some a → ∃ m, r.2.Process_mm a = .some m) := by
    rcases hcase with ⟨en, σ', s', hs, hr, ht, hgr, hf⟩ | ⟨a, m, en, hma, hl⟩
    · exact ⟨σ', s', hs, hr, ht, hgr, hf, fun a m e => by rw [en] at e; cases e, fun a e => by rw [en] at e; cases e⟩
    · obtain ⟨σ', s', P, hs, hr, ht, hgr, hf, hh⟩ := live_doneH hl
      refine ⟨σ', s', hs, hr, ht, hgr, hf, fun a' m' e hm' => ?_, fun a' e => ?_⟩
      · rw [en] at e
        have e' : a = a' := Option.some.inj e
        rw [← e', hma] at hm'
        have e2 : m = m' := Option.some.inj hm'
        rw [← e2]
        exact ⟨P, hh⟩
      · rw [en] at e
        have e' : a = a' := Option.some.inj e
        rw [← e']
        exact ⟨m, hma⟩
  obtain ⟨σ', s', hs, hr, ht, hgr, hf, hnew, hnm⟩ := run
  have hold : ∀ r P a, Mmu.Handle w.σ r P a → Mmu.Handle σ' r P a := fun r P a h => by
    have hr' : r ≠ pn := fun e => by
      have := h.live
      rw [e, hfresh] at this
      cases this
    exact ⟨by rw [hgr.procs r hr']; exact h.live, h.l1, h.asid, h.pages⟩
  have hmold : ∀ b mb, new ≠ .some b → r.2.Process_mm b = .some mb → w.st.Process_mm b = .some mb := by
    intro b mb hb e
    rcases hm b hb with e1 | ⟨e1, _⟩
    · rw [← e1]
      exact e
    · rw [e1] at e
      cases e
  have hany : ∀ b mb, r.2.Process_mm b = .some mb → (∃ r P, r ≠ pn ∧ Mmu.Handle w.σ r P mb.space ∧
      w.st.Process_mm b = .some mb) ∨ (new = .some b ∧ ∃ P, Mmu.Handle σ' pn P mb.space) := by
    intro b mb e
    by_cases eb : new = .some b
    · exact Or.inr ⟨eb, hnew b mb eb e⟩
    · have e' := hmold b mb eb e
      obtain ⟨r, P, hh⟩ := hI.obj.live b mb e'
      have hr' : r ≠ pn := fun e3 => by
        have := hh.live
        rw [e3, hfresh] at this
        cases this
      exact Or.inl ⟨r, P, hr', hh, e'⟩
  have hc : ∀ b, r.2.Process_strong b = occ b (Rust.mapValues r.2.TABLE) + thr (phNew w.ph new b) := by
    intro b
    have h1 := hcn b
    have h2 := hI.cnt b
    by_cases e : new = .some b
    · have e2 : phNew w.ph new b = .start := if_pos e
      rw [if_pos e] at h1
      rw [e2]
      have h0 := hfz b e
      have h3 := thr_le (w.ph b)
      show _ = _ + 1
      omega
    · have e2 : phNew w.ph new b = w.ph b := if_neg e
      rw [if_neg e] at h1
      rw [e2]
      omega
  refine ⟨σ', s', new, hs, ⟨hr, hf hb hI.fl, ⟨fun a ma hma => ?_, fun a b ma mb r' P R hab ha hb' h1 h2 => ?_⟩,
    hk hI.keys, fun k a ha => ?_, hc, fun a ha => ?_, ?_⟩, ⟨hk, hcn, hg, hfz, hm, hpd, htb, hin⟩⟩
  · rcases hany a ma hma with ⟨r', P, _, hh, _⟩ | ⟨_, P, hh⟩
    · exact ⟨r', P, hold r' P _ hh⟩
    · exact ⟨pn, P, hh⟩
  · rcases hany a ma ha with ⟨ra, Pa, hra, hha, ea⟩ | ⟨ena, Pa, hha⟩ <;>
      rcases hany b mb hb' with ⟨rb, Pb, hrb, hhb, eb⟩ | ⟨enb, Pb, hhb⟩
    · have e1 : r' = ra := handle_uniq hr h1 (hold ra Pa _ hha)
      have e2 : r' = rb := handle_uniq hr h2 (hold rb Pb _ hhb)
      have e3 : rb = ra := e2.symm.trans e1
      rw [e3] at hhb
      exact hI.obj.inj a b ma mb ra Pa Pb hab ea eb hha hhb
    · have e1 : r' = ra := handle_uniq hr h1 (hold ra Pa _ hha)
      have e2 : r' = pn := handle_uniq hr h2 hhb
      exact hra (e1.symm.trans e2)
    · have e1 : r' = pn := handle_uniq hr h1 hha
      have e2 : r' = rb := handle_uniq hr h2 (hold rb Pb _ hhb)
      exact hrb (e2.symm.trans e1)
    · rw [ena] at enb
      exact hab (Option.some.inj enb)
  · rcases htb hI.keys k a ha with e | ⟨_, e⟩
    · have h1 := occ_of_get k a _ e
      have h2 : w.st.Process_strong a ≠ 0 := by
        rw [hI.cnt a]
        omega
      show r.2.Process_pid a = k
      rw [hpd a h2]
      exact hI.pidk k a e
    · exact e
  · have ha' : phNew w.ph new a ≠ .none := ha
    by_cases e : new = .some a
    · exact ⟨hnm a e, hin a e⟩
    · have e2 : phNew w.ph new a = w.ph a := if_neg e
      rw [e2] at ha'
      obtain ⟨⟨ma, hma⟩, hocc⟩ := hI.live a ha'
      refine ⟨?_, Nat.le_trans hocc (hg a)⟩
      rcases hm a e with e3 | ⟨_, e3⟩
      · exact ⟨ma, by rw [e3]; exact hma⟩
      · have := hc a
        rw [e2, thr_ne ha', e3] at this
        omega
  · show s'.sys.TTBR0_EL1 = kernelTtbr σ'.K ∨ _
    rw [ht]
    rcases hI.ttbr with hk' | ⟨p, mp, rp, Pp, hcur, hpp, hmp, hhp, htp⟩
    · exact Or.inl (by rw [hk', hgr.K])
    · have hnp : new ≠ .some p := fun e => by
        have h0 := hfz p e
        rw [hI.cnt p, thr_ne hpp] at h0
        omega
      have hmp' : r.2.Process_mm p = .some mp := by
        rcases hm p hnp with e3 | ⟨_, e3⟩
        · rw [e3]
          exact hmp
        · have h3 := hc p
          have e4 : phNew w.ph new p = w.ph p := if_neg hnp
          rw [e4, thr_ne hpp, e3] at h3
          omega
      refine Or.inr ⟨p, mp, rp, Pp, hcur, ?_, hmp', hold rp Pp _ hhp, htp⟩
      have e4 : phNew w.ph new p = w.ph p := if_neg hnp
      show phNew w.ph new p ≠ .none
      rw [e4]
      exact hpp

/-- **`process::wait` from a kernel thread** (`os/src/main.rs:37`) keeps the
invariant: it reaps at most one zombie, which has no memory map. -/
theorem waitK_life {c : Mm.Ctx} {w : W} {o : Ops} (hI : Inv c w) (ok : OpsOk c w.σ o) {parent : UInt32}
    {target : Option UInt32} {interruptible nohang : Bool} {r : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St}
    (h : o.wait c parent target interruptible nohang w.st = .ok r) :
    ∃ s', Steps w.σ w.s w.σ s' ∧ Inv c ⟨w.σ, s', r.2, w.ph, w.cur⟩ := by
  have k := wait_child_uk (q := 0) (ukw_refl w.σ 0 w.st) hI.keys ok.hProcess_parent ok.hProcess_status ok.hdrop_FdTable
    ok.hEXITED_block ok.hEXITED_interrupted h
  have wr := wait_child_life hI.keys ok.hProcess_parent ok.hProcess_status ok.hdrop_FdTable ok.hEXITED_block
    ok.hEXITED_interrupted h
  obtain ⟨hs, hr⟩ := uk_steps hI.rel k
  have hm : r.2.Process_mm = w.st.Process_mm := k.mm
  refine ⟨_, hs, ⟨hr, fl_ukw hI.rel hI.fl k, ⟨fun a m e => hI.obj.live a m (by rw [← hm]; exact e),
    fun a b ma mb r' P R hab ha hb h1 h2 => hI.obj.inj a b ma mb r' P R hab (by rw [← hm]; exact ha)
      (by rw [← hm]; exact hb) h1 h2⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rcases wr with ⟨ht, _, _, _⟩ | ⟨pid, z, _, ht, _, _, _, _, _⟩
    · show KeysNodup r.2.TABLE
      rw [ht]
      exact hI.keys
    · show KeysNodup r.2.TABLE
      rw [ht]
      exact keysNodup_remove pid _ hI.keys
  · intro k' a hk
    have hp : r.2.Process_pid = w.st.Process_pid := by
      rcases wr with ⟨_, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ <;> exact e
    show r.2.Process_pid a = k'
    rw [hp]
    rcases wr with ⟨ht, _, _, _⟩ | ⟨pid, z, _, ht, _, _, _, _, _⟩
    · exact hI.pidk k' a (by rw [← ht]; exact hk)
    · exact hI.pidk k' a (mapGet_remove_some k' pid a _ hI.keys (by rw [← ht]; exact hk))
  · intro a
    show r.2.Process_strong a = occ a (Rust.mapValues r.2.TABLE) + thr (w.ph a)
    rcases wr with ⟨ht, hs', _, _⟩ | ⟨pid, z, hz, ht, hs', hn, _, hmz, _⟩
    · rw [ht, hs']
      exact hI.cnt a
    · have ho := occ_remove a pid w.st.TABLE
      rw [hz] at ho
      rw [ht, hs']
      have h4 := hI.cnt a
      show (if a = z then w.st.Process_strong z - 1 else w.st.Process_strong a) = _
      by_cases e : a = z
      · rw [if_pos e]
        rw [e] at ho h4 ⊢
        rw [if_pos rfl] at ho
        omega
      · rw [if_neg e]
        rw [if_neg (fun h => e (Option.some.inj h).symm)] at ho
        omega
  · intro a ha
    obtain ⟨⟨ma, hma⟩, hocc⟩ := hI.live a ha
    refine ⟨⟨ma, by show r.2.Process_mm a = _; rw [hm]; exact hma⟩, ?_⟩
    show 1 ≤ occ a (Rust.mapValues r.2.TABLE)
    rcases wr with ⟨ht, _, _, _⟩ | ⟨pid, z, hz, ht, _, _, _, hmz, _⟩
    · rw [ht]
      exact hocc
    · have ho := occ_remove a pid w.st.TABLE
      rw [hz] at ho
      rw [ht]
      have hne : z ≠ a := fun e => by
        rw [e, hma] at hmz
        cases hmz
      rw [if_neg (fun h => hne (Option.some.inj h))] at ho
      omega
  · show ({ w.s with mem := armMem r.2.mem } : State).sys.TTBR0_EL1 = _ ∨ _
    rcases hI.ttbr with hk' | ⟨p, mp, rp, Pp, hcur, hpp, hmp, hhp, htp⟩
    · exact Or.inl hk'
    · exact Or.inr ⟨p, mp, rp, Pp, hcur, hpp, by show r.2.Process_mm p = _; rw [hm]; exact hmp, hhp, htp⟩

/-! ## The kernel between process steps: other kernel code, and switches -/

theorem allOk_noTtbr (σ : Sys) : ∀ (ins : List Rust.Arm.Insn), NoTtbr ins → El1Rust.AllOk σ ins
  | [], _ => True.intro
  | .msrTtbr0 _ :: _, h => absurd h id
  | .dsbIshst :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .dsbIsh :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .isb :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .tlbiVae1is _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .tlbiAside1is _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .tlbiVmalle1is :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .dcCvau _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .icIalluis :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .daifSet _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .daifClr _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .msrDaif _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .msrCntpCval _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .msrCntpCtl _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩
  | .msrTpidr _ :: is, h => ⟨True.intro, allOk_noTtbr σ is h⟩

/-- **Kernel code that runs between process steps** (the scheduler, other
kernel threads, the interrupt handlers): its instructions do not write
`TTBR0_EL1`, it leaves both allocators and the process objects alone, and
it writes no byte of a protected frame or of a frame the model has free (as
`KernelFree.irq_dispatch_exit_relF`'s switch contract for `guardFree σ`
says of the code the core runs while a thread is switched out). -/
theorem inv_kernel {c : Mm.Ctx} {w : W} {st' : Mm.St} {ins : List Rust.Arm.Insn} (hI : Inv c w)
    (ha : st'.asm = w.st.asm ++ ins) (hn : NoTtbr ins) (hp : st'.POOL = w.st.POOL) (has : st'.ASIDS = w.st.ASIDS)
    (hm : st'.Process_mm = w.st.Process_mm) (ht : st'.TABLE = w.st.TABLE) (hs : st'.Process_strong = w.st.Process_strong)
    (hpid : st'.Process_pid = w.st.Process_pid)
    (hmem : ∀ x, (Protected w.σ (x / 4096) ∨ w.σ.owner (x / 4096) = .free) → st'.mem x = w.st.mem x) :
    ∃ s', Steps w.σ w.s w.σ s' ∧ Inv c ⟨w.σ, s', st', w.ph, w.cur⟩ := by
  obtain ⟨hs1, hr1⟩ := rel_mem (m' := mmuSt st') hI.rel hp has (fun x hx => hmem x (Or.inl hx))
  have hs2 := El1Rust.run_steps ins { w.s with mem := armMem st'.mem } (allOk_noTtbr w.σ ins hn)
  have hr2 : Mmu.Rel c.mmu w.σ (mmuSt st') (Rust.Arm.run ins { w.s with mem := armMem st'.mem }) :=
    ⟨steps_good hr1.good hs2, by rw [El1Rust.run_mem]; exact hr1.mem, hr1.pool, hr1.coupled, hr1.live, hr1.asids,
      hr1.boot⟩
  have htt : (Rust.Arm.run ins { w.s with mem := armMem st'.mem }).sys.TTBR0_EL1 = w.s.sys.TTBR0_EL1 :=
    noTtbr_ttbr0 ins _ hn
  refine ⟨_, Mmu.steps_trans hs1 hs2, ⟨hr2, fl_mem hI.rel hI.fl hp has (fun x hx => hmem x (Or.inr hx)),
    ⟨fun a m e => hI.obj.live a m (by rw [← hm]; exact e), fun a b ma mb r P R hab h1 h2 =>
      hI.obj.inj a b ma mb r P R hab (by rw [← hm]; exact h1) (by rw [← hm]; exact h2)⟩,
    by show KeysNodup st'.TABLE; rw [ht]; exact hI.keys,
    fun k a e => by show st'.Process_pid a = k; rw [hpid]; exact hI.pidk k a (by rw [← ht]; exact e),
    fun a => by show st'.Process_strong a = _; rw [hs, ht]; exact hI.cnt a,
    fun a e => by
      show (∃ m, st'.Process_mm a = .some m) ∧ 1 ≤ occ a (Rust.mapValues st'.TABLE)
      rw [hm, ht]
      exact hI.live a e, ?_⟩⟩
  show (Rust.Arm.run ins { w.s with mem := armMem st'.mem }).sys.TTBR0_EL1 = _ ∨ _
  rw [htt]
  rcases hI.ttbr with hk | ⟨p, m, r, P, hc, hp', hmp, hh, htp⟩
  · exact Or.inl hk
  · exact Or.inr ⟨p, m, r, P, hc, hp', by show st'.Process_mm p = _; rw [hm]; exact hmp, hh, htp⟩

/-- **A switch**: the core goes over to another thread and loads the
kernel's tables (a kernel thread's, or a process thread's before
`process_main` loads its own) or the tables of the incoming thread's
process (`load_ttbr0`'s `TTBR0_EL1` write, `sched/mod.rs:695-705`). -/
theorem inv_switch {c : Mm.Ctx} {w : W} {cur' : Option UInt64} {x : UInt64} (hI : Inv c w)
    (hx : x = c.mmu.BOOT_L1 ∨ ∃ p m, cur' = .some p ∧ w.ph p ≠ .none ∧ w.st.Process_mm p = .some m ∧
      Mm.Mm.ttbr0 c m = .ok x) :
    ∃ s', Steps w.σ w.s w.σ s' ∧
      Inv c ⟨w.σ, s', { w.st with asm := w.st.asm ++ [.dsbIshst, .msrTtbr0 x, .isb] }, w.ph, cur'⟩ := by
  have hx' : Rust.Arm.bv x = kernelTtbr w.σ.K ∨ ∃ p m r P, cur' = .some p ∧ w.ph p ≠ .none ∧
      w.st.Process_mm p = .some m ∧ Mmu.Handle w.σ r P m.space ∧ Rust.Arm.bv x = ttbrOf P.l1 P.asid := by
    rcases hx with e | ⟨p, m, hc, hp, hm, hv⟩
    · rw [e]
      exact Or.inl (bv_boot hI.rel.boot)
    · obtain ⟨r, P, hh⟩ := hI.obj.live p m hm
      obtain ⟨v, hv1, hv2⟩ := Rust.bind_eq_ok hv
      have ev := Rust.ok_inj hv2
      subst ev
      exact Or.inr ⟨p, m, r, P, hc, hp, hm, hh, ttbr0_eq hh (hI.rel.good.inv.procs r P hh.live).l1_lt hv1⟩
  have hok : TtbrOk w.σ (Rust.Arm.bv x) := by
    rcases hx' with hk | ⟨p, m, r, P, _, _, _, hh, ht⟩
    · exact Or.inl hk
    · exact Or.inr ⟨r, P, hh.live, ht⟩
  obtain ⟨hs, hr, ht⟩ := setas_steps (st := w.st) hI.rel hok
  refine ⟨_, hs, ⟨hr, hI.fl, ⟨hI.obj.live, hI.obj.inj⟩, hI.keys, hI.pidk, hI.cnt, hI.live, ?_⟩⟩
  show (Mmu.after [.dsbIshst, .msrTtbr0 x, .isb] w.s (mmuSt w.st)).sys.TTBR0_EL1 = _ ∨ _
  rw [ht]
  exact hx'

/-! ## Threads' phases -/

theorem thr_zero {x : Ph} (h : thr x = 0) : x = .none := by
  cases x with
  | none => rfl
  | start => cases h
  | loop => cases h
  | exit => cases h

/-- The invariant sees the phases only through `thr`. -/
theorem inv_thr {c : Mm.Ctx} {w : W} {ph : UInt64 → Ph} (hI : Inv c w) (h : ∀ a, thr (ph a) = thr (w.ph a)) :
    Inv c ⟨w.σ, w.s, w.st, ph, w.cur⟩ := by
  have hne : ∀ a, ph a ≠ .none → w.ph a ≠ .none := fun a ha e => by
    have h1 := h a
    rw [e, thr_ne ha] at h1
    cases h1
  refine ⟨hI.rel, hI.fl, hI.obj, hI.keys, hI.pidk, fun a => ?_, fun a ha => hI.live a (hne a ha), ?_⟩
  · show w.st.Process_strong a = _ + thr (ph a)
    rw [h a]
    exact hI.cnt a
  · rcases hI.ttbr with hk | ⟨p, m, r, P, hc, hp, hm, hh, ht⟩
    · exact Or.inl hk
    · refine Or.inr ⟨p, m, r, P, hc, fun e => ?_, hm, hh, ht⟩
      have e' : ph p = .none := e
      have h1 := h p
      rw [e', thr_ne hp] at h1
      cases h1

/-- The phases after a step of process `p` (`.some p`) or of a kernel
thread (`.none`): `p`'s set to `v`, and an object that had no reference and
has one now is a new process, whose thread was made. -/
def phStep (ph : UInt64 → Ph) (p : Option UInt64) (v : Ph) (st st' : Mm.St) : UInt64 → Ph :=
  fun a => if p = .some a then v else if st.Process_strong a = 0 ∧ st'.Process_strong a ≠ 0 then .start else ph a

/-- An object in a table with distinct keys is at some key. -/
theorem occ_get : ∀ (l : List (UInt32 × UInt64)), KeysNodup l → ∀ b, 1 ≤ occ b (Rust.mapValues l) →
    ∃ k, Rust.mapGet k l = .some b
  | [], _, b, h => absurd h (by show ¬ 1 ≤ 0; omega)
  | ⟨k', v⟩ :: l, hn, b, h => by
    obtain ⟨h1, h2⟩ := hn
    have h1' : Rust.mapGet k' l = .none := h1
    by_cases e : v = b
    · rw [← e]
      exact ⟨k', if_pos (decide_eq_true rfl)⟩
    · have h' : 1 ≤ occ b (Rust.mapValues l) := by
        have e2 : occ b (Rust.mapValues ((k', v) :: l)) = (if v = b then 1 else 0) + occ b (Rust.mapValues l) := rfl
        rw [e2, if_neg e] at h
        omega
      obtain ⟨k, hk⟩ := occ_get l h2 b h'
      refine ⟨k, ?_⟩
      show (if decide (k' = k) = true then Option.some v else Rust.mapGet k l) = .some b
      by_cases ek : decide (k' = k) = true
      · have e3 : k' = k := of_decide_eq_true ek
        rw [← e3, h1'] at hk
        cases hk
      · rw [if_neg ek]
        exact hk

/-- The new process of a step is the object that had no reference and has
one now. -/
theorem new_char {st st' : Mm.St} {ph : UInt64 → Ph} {new : Option UInt64}
    (h0 : ∀ a, st.Process_strong a = occ a (Rust.mapValues st.TABLE) + thr (ph a)) (hk' : KeysNodup st'.TABLE)
    (hcnt : ∀ a, st'.Process_strong a + occ a (Rust.mapValues st.TABLE) =
      st.Process_strong a + occ a (Rust.mapValues st'.TABLE) + (if new = .some a then 1 else 0))
    (hfresh : ∀ a, new = .some a → st.Process_strong a = 0)
    (htab : ∀ k a, Rust.mapGet k st'.TABLE = .some a → Rust.mapGet k st.TABLE = .some a ∨ new = .some a)
    (a : UInt64) : new = .some a ↔ (st.Process_strong a = 0 ∧ st'.Process_strong a ≠ 0) := by
  constructor
  · intro e
    have f := hfresh a e
    have c := hcnt a
    rw [if_pos e] at c
    have z := h0 a
    exact ⟨f, by omega⟩
  · intro ⟨f, nz⟩
    by_cases e : new = .some a
    · exact e
    · have c := hcnt a
      rw [if_neg e] at c
      have z := h0 a
      have ho : 1 ≤ occ a (Rust.mapValues st'.TABLE) := by omega
      obtain ⟨k, hk⟩ := occ_get _ hk' a ho
      rcases htab k a hk with e2 | e2
      · have := occ_of_get k a _ e2
        omega
      · exact absurd e2 e

theorem phAfter_step {c : Mm.Ctx} {w : W} {p : UInt64} {st' : Mm.St} {new : Option UInt64} {v : Ph} (hI : Inv c w)
    (hk' : KeysNodup st'.TABLE) (hL : LifeW p w.st st' new) (hnp : new ≠ .some p) :
    phAfter w.ph p v new = phStep w.ph (.some p) v w.st st' := by
  have hch := new_char hI.cnt hk' hL.cnt hL.fresh (fun k a e => by
    rcases hL.tab hI.keys k a e with e2 | ⟨e2, _⟩
    · exact Or.inl e2
    · exact Or.inr e2)
  funext a
  rcases phAfter_cases w.ph p v new a with ⟨e, e2⟩ | ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩
  · rw [e2]
    show v = if Option.some p = Option.some a then v else _
    rw [if_pos (by rw [e])]
  · rw [e2]
    show Ph.start = if Option.some p = Option.some a then v else _
    rw [if_neg (fun h => e (Option.some.inj h).symm), if_pos ((hch a).1 e1)]
  · rw [e2]
    show w.ph a = if Option.some p = Option.some a then v else _
    rw [if_neg (fun h => e (Option.some.inj h).symm), if_neg (fun h => e1 ((hch a).2 h))]

theorem phNew_step {c : Mm.Ctx} {w : W} {st' : Mm.St} {new : Option UInt64} {v : Ph} (hI : Inv c w)
    (hk' : KeysNodup st'.TABLE) (fr : SpFr w.st new st') : phNew w.ph new = phStep w.ph .none v w.st st' := by
  obtain ⟨_, hcn, _, hfz, _, _, htb, _⟩ := fr
  have hch := new_char hI.cnt hk' hcn hfz (fun k a e => by
    rcases htb hI.keys k a e with e2 | ⟨e2, _⟩
    · exact Or.inl e2
    · exact Or.inr e2)
  funext a
  show (if new = .some a then Ph.start else w.ph a) = if (Option.none : Option UInt64) = Option.some a then v else _
  rw [if_neg (show ¬((Option.none : Option UInt64) = Option.some a) from fun h => by cases h)]
  by_cases e : new = .some a
  · rw [if_pos e, if_pos ((hch a).1 e)]
  · rw [if_neg e, if_neg (fun h => e ((hch a).2 h))]

/-! ## Every reachable state -/

/-- **The reachable states** of pt-os's process lifecycle on the
translation, from the `os` crate's state `st0` at `kernel_main`: the Rust
state, each process object's thread's phase, and the process thread on the
core. A step is

* `start`, `next`, `brk`, `exit`: the process thread on the core runs
  `process_main`'s prologue, one iteration of its run loop (which ends the
  loop, `brk`, or not, `next`), or its end (`exit_process`, then the drop
  of its reference);
* `spawnK`, `waitK`: a kernel thread calls `process::spawn` or
  `process::wait` (`os/src/main.rs`);
* `kernel`: other kernel code (the scheduler, kernel threads, interrupt
  handlers), which writes no protected frame, no frame the model has free,
  no `TTBR0_EL1`, and neither allocator nor any process object;
* `switch`: the core goes over to another thread, loading the kernel's
  tables or those of the incoming process thread's process.

Each step's untranslated calls meet their contracts (`OpsOk`, `MainOk`) in
every system the state is related to by `Mmu.Rel`, and the buffers the
translated code uses lie in the heap or on the boot stacks
(`StackLayout`, `BufsLayout`). -/
inductive Reach (c : Mm.Ctx) (o : Ops) (st0 : Mm.St) : Mm.St → (UInt64 → Ph) → Option UInt64 → Prop where
  | init : Reach c o st0 st0 (fun _ => .none) .none
  | start (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (p : UInt64) (frame : Mm.TrapFrame)
      (r : Mm.TrapFrame × UInt32 × Mm.St) :
      Reach c o st0 st ph cur → cur = .some p → ph p = .start →
      (∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → MainOk c σ p o) → o.pre c p frame st = .ok r →
      Reach c o st0 r.2.2 (fun a => if a = p then .loop else ph a) cur
  | next (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (p : UInt64) (frame fr : Mm.TrapFrame) (b : UInt32)
      (x : Mm.TrapFrame × UInt32 × Mm.St) :
      Reach c o st0 st ph cur → cur = .some p → ph p = .loop →
      (∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OpsOk c σ o ∧ MainOk c σ p o) → StackLayout st.stack →
      BufsLayout st.bufs → o.iter c p frame (fr, b, st) = .ok (.next x) →
      Reach c o st0 x.2.2 (phStep ph (.some p) .loop st x.2.2) cur
  | brk (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (p : UInt64) (frame fr : Mm.TrapFrame) (b : UInt32)
      (x : Mm.TrapFrame × UInt32 × Mm.St) :
      Reach c o st0 st ph cur → cur = .some p → ph p = .loop →
      (∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OpsOk c σ o ∧ MainOk c σ p o) → StackLayout st.stack →
      BufsLayout st.bufs → o.iter c p frame (fr, b, st) = .ok (.brk x) →
      Reach c o st0 x.2.2 (phStep ph (.some p) .exit st x.2.2) cur
  | exit (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (p : UInt64) (frame fr : Mm.TrapFrame) (b : UInt32)
      (r : Unit × Mm.St) :
      Reach c o st0 st ph cur → cur = .some p → ph p = .exit →
      (∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OpsOk c σ o ∧ MainOk c σ p o) → o.post c p frame (fr, b, st) = .ok r →
      Reach c o st0 r.2 (phEnd ph p) .none
  | spawnK (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (image : Mm.Image) (argv : List Rust.Slice)
      (opts : Mm.SpawnOptions) (r : Rust.Result UInt32 Mm.Errno × Mm.St) :
      Reach c o st0 st ph cur → (∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OpsOk c σ o) → BufsLayout st.bufs →
      o.spawn c image argv opts st = .ok r → Reach c o st0 r.2 (phStep ph .none .start st r.2) cur
  | waitK (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (parent : UInt32) (target : Option UInt32)
      (interruptible nohang : Bool) (r : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St) :
      Reach c o st0 st ph cur → (∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → OpsOk c σ o) →
      o.wait c parent target interruptible nohang st = .ok r → Reach c o st0 r.2 ph cur
  | kernel (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (st' : Mm.St) (ins : List Rust.Arm.Insn) :
      Reach c o st0 st ph cur → st'.asm = st.asm ++ ins → NoTtbr ins → st'.POOL = st.POOL → st'.ASIDS = st.ASIDS →
      st'.Process_mm = st.Process_mm → st'.TABLE = st.TABLE → st'.Process_strong = st.Process_strong →
      st'.Process_pid = st.Process_pid →
      (∀ σ s, Mmu.Rel c.mmu σ (mmuSt st) s → ∀ x, (Protected σ (x / 4096) ∨ σ.owner (x / 4096) = .free) →
        st'.mem x = st.mem x) →
      Reach c o st0 st' ph cur
  | switch (st : Mm.St) (ph : UInt64 → Ph) (cur : Option UInt64) (cur' : Option UInt64) (x : UInt64) :
      Reach c o st0 st ph cur →
      (x = c.mmu.BOOT_L1 ∨ ∃ p m, cur' = .some p ∧ ph p ≠ .none ∧ st.Process_mm p = .some m ∧
        Mm.Mm.ttbr0 c m = .ok x) →
      Reach c o st0 { st with asm := st.asm ++ [.dsbIshst, .msrTtbr0 x, .isb] } ph cur'

/-- **The invariant holds in every reachable state**, from a start where it
holds and the model is `σBoot` (as `Boot.boot_good` gives after boot). -/
theorem reach_inv {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) (hb : c.mmu.BOOT_L1.toNat ≠ 0) {o : Ops} {sB : State}
    {st0 : Mm.St} (hg : Good Boot.σBoot sB) (hI0 : Inv c ⟨Boot.σBoot, sB, st0, fun _ => .none, .none⟩)
    {st : Mm.St} {ph : UInt64 → Ph} {cur : Option UInt64} (h : Reach c o st0 st ph cur) :
    ∃ σ s, Steps Boot.σBoot sB σ s ∧ Inv c ⟨σ, s, st, ph, cur⟩ := by
  induction h with
  | init => exact ⟨_, _, Steps.refl _ _, hI0⟩
  | start st ph cur p frame r _ hcur hph hctr hpre ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    have hph' : ph p ≠ .none := by rw [hph]; exact fun e => by cases e
    obtain ⟨s', hs', hI'⟩ := pre_life (w := ⟨σ, s, _, _, _⟩) hI hcur hph' (hctr σ s hI.rel) hpre
    refine ⟨σ, s', Mmu.steps_trans hs hs', inv_thr (w := ⟨σ, s', _, _, _⟩) hI' (fun a => ?_)⟩
    show thr (if a = p then Ph.loop else ph a) = thr (ph a)
    by_cases e : a = p
    · rw [if_pos e, e, hph]
      rfl
    · rw [if_neg e]
  | next st ph cur p frame fr b x _ hcur hph hctr hst hbf hit ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    obtain ⟨ok, mo⟩ := hctr σ s hI.rel
    have hph' : ph p ≠ .none := by rw [hph]; exact fun e => by cases e
    obtain ⟨q, m, P, hm, _, E, hself⟩ := pre_of_inv (w := ⟨σ, s, st, ph, cur⟩) hI hcur hph'
      (stackOk_of_layout hg hs hst) (bufsK_of_layout hg hs hbf)
    obtain ⟨σ', s', new, hs', hP, hL⟩ := iter_life hc hb ok mo E hself hI.keys ⟨m, hm⟩ hit
    have hnp : new ≠ .some p := fun e => by
      have := hL.fresh p e
      omega
    have hI' := inv_life (w := ⟨σ, s, st, ph, cur⟩) (v := .loop) hI hcur hph' (fun e => by cases e) hP hL
    rw [phAfter_step (w := ⟨σ, s, st, ph, cur⟩) hI hI'.keys hL hnp] at hI'
    exact ⟨σ', s', Mmu.steps_trans hs hs', hI'⟩
  | brk st ph cur p frame fr b x _ hcur hph hctr hst hbf hit ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    obtain ⟨ok, mo⟩ := hctr σ s hI.rel
    have hph' : ph p ≠ .none := by rw [hph]; exact fun e => by cases e
    obtain ⟨q, m, P, hm, _, E, hself⟩ := pre_of_inv (w := ⟨σ, s, st, ph, cur⟩) hI hcur hph'
      (stackOk_of_layout hg hs hst) (bufsK_of_layout hg hs hbf)
    obtain ⟨σ', s', new, hs', hP, hL⟩ := iter_life hc hb ok mo E hself hI.keys ⟨m, hm⟩ hit
    have hnp : new ≠ .some p := fun e => by
      have := hL.fresh p e
      omega
    have hI' := inv_life (w := ⟨σ, s, st, ph, cur⟩) (v := .exit) hI hcur hph' (fun e => by cases e) hP hL
    rw [phAfter_step (w := ⟨σ, s, st, ph, cur⟩) hI hI'.keys hL hnp] at hI'
    exact ⟨σ', s', Mmu.steps_trans hs hs', hI'⟩
  | exit st ph cur p frame fr b r _ hcur hph hctr hpo ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    obtain ⟨ok, mo⟩ := hctr σ s hI.rel
    have hph' : ph p ≠ .none := by rw [hph]; exact fun e => by cases e
    obtain ⟨σ', s', hs', hI'⟩ := post_life (w := ⟨σ, s, st, ph, cur⟩) hc hI hph' ok mo hpo
    exact ⟨σ', s', Mmu.steps_trans hs hs', hI'⟩
  | spawnK st ph cur image argv opts r _ hctr hbf hsp ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    obtain ⟨σ', s', new, hs', hI', fr⟩ := spawnK_life (w := ⟨σ, s, st, ph, cur⟩) hc hb hI (hctr σ s hI.rel)
      (bufsK_of_layout hg hs hbf) hsp
    rw [phNew_step (w := ⟨σ, s, st, ph, cur⟩) (v := .start) hI hI'.keys fr] at hI'
    exact ⟨σ', s', Mmu.steps_trans hs hs', hI'⟩
  | waitK st ph cur parent target interruptible nohang r _ hctr hw ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    obtain ⟨s', hs', hI'⟩ := waitK_life (w := ⟨σ, s, st, ph, cur⟩) hI (hctr σ s hI.rel) hw
    exact ⟨σ, s', Mmu.steps_trans hs hs', hI'⟩
  | kernel st ph cur st' ins _ ha hn hp has hm ht hst hpid hmem ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    obtain ⟨s', hs', hI'⟩ := inv_kernel (w := ⟨σ, s, st, ph, cur⟩) hI ha hn hp has hm ht hst hpid (hmem σ s hI.rel)
    exact ⟨σ, s', Mmu.steps_trans hs hs', hI'⟩
  | switch st ph cur cur' x _ hx ih =>
    obtain ⟨σ, s, hs, hI⟩ := ih
    obtain ⟨s', hs', hI'⟩ := inv_switch (w := ⟨σ, s, st, ph, cur⟩) hI hx
    exact ⟨σ, s', Mmu.steps_trans hs hs', hI'⟩

/-- **`dispatch_done`'s hypotheses hold in every reachable state**: for
the process thread on the core, `Pre` (with `Objs` and `TtbrQ`), `hself`
and `hkeys`, in a system reached from `σBoot` by accepted `Steps`. -/
theorem reach_pre {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) (hb : c.mmu.BOOT_L1.toNat ≠ 0) {o : Ops} {sB : State}
    {st0 : Mm.St} (hg : Good Boot.σBoot sB) (hI0 : Inv c ⟨Boot.σBoot, sB, st0, fun _ => .none, .none⟩)
    {st : Mm.St} {ph : UInt64 → Ph} {cur : Option UInt64} {p : UInt64} (h : Reach c o st0 st ph cur)
    (hcur : cur = .some p) (hph : ph p ≠ .none) (hst : StackLayout st.stack) (hbf : BufsLayout st.bufs) :
    ∃ σ s q, Steps Boot.σBoot sB σ s ∧ Pre c σ s q p st ∧ 2 ≤ st.Process_strong p ∧ KeysNodup st.TABLE := by
  obtain ⟨σ, s, hs, hI⟩ := reach_inv hc hb hg hI0 h
  obtain ⟨q, _, _, _, _, E, hself⟩ := pre_of_inv (w := ⟨σ, s, st, ph, cur⟩) hI hcur hph (stackOk_of_layout hg hs hst)
    (bufsK_of_layout hg hs hbf)
  exact ⟨σ, s, q, hs, E, hself, hI.keys⟩

/-- The invariant at `kernel_main`: no process yet, `RelF`, the kernel's
tables loaded. -/
theorem inv_init {c : Mm.Ctx} {s : State} {st0 : Mm.St} (hr : Mmu.RelF c.mmu Boot.σBoot (mmuSt st0) s)
    (ht : s.sys.TTBR0_EL1 = kernelTtbr Boot.σBoot.K) (hT : st0.TABLE = []) (hS : ∀ a, st0.Process_strong a = 0)
    (hM : ∀ a, st0.Process_mm a = .none) : Inv c ⟨Boot.σBoot, s, st0, fun _ => .none, .none⟩ := by
  refine ⟨hr.rel, ⟨hr.flist, hr.asid⟩, ⟨fun a m e => ?_, fun a b ma mb r P R _ ha => ?_⟩, ?_, fun k a e => ?_,
    fun a => ?_, fun a ha => absurd rfl ha, Or.inl ht⟩
  · have e' : st0.Process_mm a = .some m := e
    rw [hM a] at e'
    cases e'
  · have e' : st0.Process_mm a = .some ma := ha
    rw [hM a] at e'
    cases e'
  · show KeysNodup st0.TABLE
    rw [hT]
    exact True.intro
  · have e' : Rust.mapGet k st0.TABLE = .some a := e
    rw [hT] at e'
    cases e'
  · show st0.Process_strong a = occ a (Rust.mapValues st0.TABLE) + 0
    rw [hS a, hT]
    rfl

/-- **pt-os's v1 isolation theorem.** From reset (`Boot.BootPre`), the
boot code runs to `boot_primary` (`Boot.boot_correct`) and the Rust boot
path to `kernel_main` (`KernelFree.reset_to_relF`), with `σBoot`. From
there, with the `os` crate's state `st0` holding the Rust boot path's page
allocator, ASID allocator and memory and no process yet, **every state
reachable by any sequence of system calls (`dispatch`, inside
`process_main`'s run loop), process starts and exits, the kernel's own
`spawn` and `wait`, other kernel code (interrupts, the scheduler, kernel
threads) and switches** (`Reach`), under the contracts of the untranslated
functions as `Reach` states them, is related by `Mmu.RelF` to a state of
the isolation model reached by accepted `Steps`, so satisfies the isolation
invariant `Good`. -/
theorem ptos_v1_isolation {s0 : State} (h : Boot.BootPre s0) {ci : Init.Ctx} {c : Mm.Ctx} {kr kt : UInt64 × UInt64}
    {re : UInt64} (hl : InitRust.Link ci kr kt re) (hcm : c.mmu.frame = ci.frame) (hb1 : c.mmu.BOOT_L1.toNat = Boot.L1A)
    (hc : Frame.CtxOk c.mmu.frame)
    {pcb : UInt8 → Init.St → Rust.Out (Unit × Init.St)} {hi pbi : Init.St → Rust.Out (Unit × Init.St)}
    {iit : UInt64 → Init.St → Rust.Out (Unit × Init.St)}
    (hpcb : ∀ b, InitRust.Calls InitRust.NoMem (pcb b)) (hhi : InitRust.Calls InitRust.InHeap hi)
    (hpbi : InitRust.Calls InitRust.NoMem pbi) (hiit : ∀ p, InitRust.Calls InitRust.NoMem (iit p)) (o : Ops) :
    ∃ n s, run n s0 = .normal s ∧ Boot.BootPost s0 s ∧
      ∀ st : Init.St, st.mem = InitRust.memOf s.mem → st.asm = [] →
        ∃ st1, (∀ km, Init.boot_primary ci pcb hi pbi iit km kr kt re (UInt64.ofNat (s.rX 0).toNat) st = km st1) ∧
          ∀ st0 : Mm.St, mmuSt st0 = InitRust.mmuOf c.mmu st1 → st0.TABLE = [] → (∀ a, st0.Process_strong a = 0) →
            (∀ a, st0.Process_mm a = .none) →
            ∀ st' ph cur, Reach c o st0 st' ph cur →
              ∃ σ s', Steps Boot.σBoot s σ s' ∧ Mmu.RelF c.mmu σ (mmuSt st') s' ∧ Good σ s' := by
  obtain ⟨n, s, r, hp⟩ := Boot.boot_correct h
  refine ⟨n, s, r, hp, fun st hm ha => ?_⟩
  obtain ⟨st1, heq, hs1, _, hsame, _⟩ := InitRust.init_rel hp hl hcm hb1 hpcb hhi hpbi hiit st hm ha
  obtain ⟨st1', heq', _, hrf⟩ := KernelFree.init_relF hp hl hcm hb1 hpcb hhi hpbi hiit st hm ha
  have e1 := (heq (fun x => .ok ((), x))).symm.trans (heq' (fun x => .ok ((), x)))
  have est : st1 = st1' := congrArg Prod.snd (Rust.ok_inj e1)
  subst est
  refine ⟨st1, heq, fun st0 hmm hT hS hM st' ph cur hR => ?_⟩
  have hb : c.mmu.BOOT_L1.toNat ≠ 0 := by
    rw [hb1]
    decide
  have hrB : Mmu.RelF c.mmu Boot.σBoot (mmuSt st0) (Mmu.after st1.asm s (InitRust.mmuOf c.mmu st1)) := by
    rw [hmm]
    exact hrf
  have htB : (Mmu.after st1.asm s (InitRust.mmuOf c.mmu st1)).sys.TTBR0_EL1 = kernelTtbr Boot.σBoot.K := by
    rw [hsame.ttbr]
    exact hp.ttbr
  obtain ⟨σ, s', hs, hI⟩ := reach_inv hc hb hrB.rel.good (inv_init hrB htB hT hS hM) hR
  exact ⟨σ, s', Mmu.steps_trans hs1 hs, hI.relF, hI.rel.good⟩

end PtOs.Life
