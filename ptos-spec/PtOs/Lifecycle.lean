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
  ttbr : w.s.sys.TTBR0_EL1 = kernelTtbr w.σ.K ∨ ∃ p m r P, w.cur = .some p ∧ w.st.Process_mm p = .some m ∧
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
  · rcases hI.ttbr with hk | ⟨p', m', r, P', hc', hm', hh', ht⟩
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
      exact Or.inr ⟨p, mp, q, P, hcur, hmp, hh, ht⟩

/-! ## `process_main`: one iteration of the run loop -/

/-- `set_address_space(v)` (the core crate's, not translated): it logs
`load_ttbr0`'s `TTBR0_EL1` write of `v`'s tables (the kernel's for 0),
and changes nothing else of this unit's state. -/
def SetAsOk (c : Mm.Ctx) (f : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)) : Prop :=
  ∀ v st r, f v st = .ok r →
    r.2 = { st with asm := st.asm ++ [.dsbIshst, .msrTtbr0 (if v = 0 then c.mmu.BOOT_L1 else v), .isb] }

/-- The contracts of `process_main`'s and `exit_process`'s own untranslated
calls, for process `q`'s thread in the system `σ`: `run_user` runs `q`'s
user code (it writes only `q`'s frames: `UK`, as `el0_step_confined`
proves of each EL0 instruction), the others are kernel-only (`KOnly`). -/
structure MainOk (c : Mm.Ctx) (σ : Sys) (q : Nat) (o : Ops) : Prop where
  current : KOnly σ o.current
  killed : ∀ a, KOnly σ (o.Process_killed a)
  run : ∀ fr st r, o.run_user fr st = .ok r → UK σ q st r.2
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

theorem life_uk' {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} (E : Pre c σ s q p st)
    (k : UK σ q st st') : ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p st' ∧ LifeW p st st' new :=
  life_uk E k

/-- **One iteration of `process_main`'s run loop** (`process.rs:439-470`):
the kill check, the user code until it traps (`run_user`), and the trap's
handling: a system call is `dispatch` (`dispatch_life`), the rest touches
kernel objects and the process's fault record only. -/
theorem iter_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) (hb : c.mmu.BOOT_L1.toNat ≠ 0) {σ : Sys} {s : State}
    {q : Nat} {p : UInt64} {st : Mm.St} {o : Ops} (ok : OpsOk c σ o) (mo : MainOk c σ q o) (E : Pre c σ s q p st)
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
  have k6 := uk_trans k5 (mo.run _ _ _ h6)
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
  rcases hI.ttbr with hk | ⟨p, m, r, P, hc, hm, hh, ht⟩
  · exact Or.inl hk
  · exact Or.inr ⟨p, m, r, P, hc, by show st'.Process_mm p = _; rw [o.mm]; exact hm, hh, ht⟩

/-- `set_address_space(v)` for the kernel's tables or the current
process's keeps the invariant. -/
theorem inv_setas {c : Mm.Ctx} {w : W} {x : UInt64} (hI : Inv c w)
    (hx : Rust.Arm.bv x = kernelTtbr w.σ.K ∨ ∃ p m r P, w.cur = .some p ∧ w.st.Process_mm p = .some m ∧
      Mmu.Handle w.σ r P m.space ∧ Rust.Arm.bv x = ttbrOf P.l1 P.asid) :
    ∃ s', Steps w.σ w.s w.σ s' ∧ s'.sys.TTBR0_EL1 = Rust.Arm.bv x ∧
      Inv c ⟨w.σ, s', { w.st with asm := w.st.asm ++ [.dsbIshst, .msrTtbr0 x, .isb] }, w.ph, w.cur⟩ := by
  have hok : TtbrOk w.σ (Rust.Arm.bv x) := by
    rcases hx with hk | ⟨p, m, r, P, _, _, hh, ht⟩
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
    (hph : w.ph p ≠ .none) {q : Nat} (mo : MainOk c w.σ q o) {frame : Mm.TrapFrame} {r : Mm.TrapFrame × UInt32 × Mm.St}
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
  have hx : Rust.Arm.bv (if v'' = 0 then c.mmu.BOOT_L1 else v'') = kernelTtbr w1.σ.K ∨ ∃ p m r P, w1.cur = .some p ∧
      w1.st.Process_mm p = .some m ∧ Mmu.Handle w1.σ r P m.space ∧ Rust.Arm.bv (if v'' = 0 then c.mmu.BOOT_L1 else v'') = ttbrOf P.l1 P.asid := by
    by_cases e : v'' = 0
    · rw [if_pos e]
      exact Or.inl (bv_boot hI.rel.boot)
    · rw [if_neg e]
      exact Or.inr ⟨p, m, q', P, hcur, hm2, hh, hbv⟩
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

end PtOs.Life
