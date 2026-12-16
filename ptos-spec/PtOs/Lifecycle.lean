/-!
# The process lifecycle on the translation, and pt-os's v1 isolation theorem

PLACEHOLDER_DOC
-/

import PtOs.SyscallLife
import PtOs.KernelFree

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

end PtOs.Life
