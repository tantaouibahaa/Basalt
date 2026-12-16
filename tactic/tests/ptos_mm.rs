//! A pt-os process's memory map, `os/src/mm.rs` with the error numbers of
//! `os/src/errno.rs`, as `basalt-rust` translates it
//! (`ptos-spec/PtOs/Generated/Mm.lean`), changes page tables only through
//! the proved `AddressSpace` operations and copies only to and from the
//! process's own frames (`ptos-spec/PtOs/MmRust.lean`: `map_region` and
//! `sbrk` as runs of `map`/`unmap` steps of one address space, the user
//! copies through the process's own tables, `Mm::new`, and the exit
//! sequence with `drop_refines` and `TcbTtbrOk`, `spawn`'s rollback
//! through `drop_refines` under the spawning thread's tables, and the ELF
//! loader `os/src/elf.rs` in `ptos-spec/PtOs/ElfRust.lean`, `read_u64` and
//! `read_cstr` in `ArgsRust.lean`), and the system call layer
//! `os/src/syscall.rs` (`PtOs/Syscall*.lean`: every `sys_*` reaches user
//! memory only through the calling process's memory map, and `dispatch`
//! is a run of accepted steps keeping `Mmu.Rel`): every module elaborates,
//! every declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 11] = [
    "Rust.Std",
    "PtOs.Generated.Mm",
    "PtOs.El1Rust",
    "PtOs.MmRust",
    "PtOs.ElfRust",
    "PtOs.ArgsRust",
    "PtOs.SyscallRust",
    "PtOs.SyscallFs",
    "PtOs.SyscallInfo",
    "PtOs.SyscallSpawn",
    "PtOs.SyscallDispatch",
];

const THEOREMS: [&str; 62] = [
    "PtOs.MmRust.reach_map",
    "PtOs.MmRust.reach_unmap",
    "PtOs.MmRust.map_region_reach",
    "PtOs.MmRust.sbrk_reach",
    "PtOs.MmRust.reach_ttbr0",
    "PtOs.MmRust.reach_owner",
    "PtOs.MmRust.translate_spec",
    "PtOs.MmRust.check_spec",
    "PtOs.MmRust.check_vmas",
    "PtOs.MmRust.copy_raw_spec",
    "PtOs.MmRust.write_unchecked_spec",
    "PtOs.MmRust.copy_to_user_spec",
    "PtOs.MmRust.copy_from_user_spec",
    "PtOs.MmRust.new_spec",
    "PtOs.MmRust.fresh_user_frame",
    "PtOs.MmRust.exit_mm_steps",
    "PtOs.MmRust.exit_tcb",
    "PtOs.MmRust.noTtbr_ttbr0",
    "PtOs.MmRust.local_trans",
    "PtOs.MmRust.local_map_region",
    "PtOs.MmRust.local_write_unchecked",
    "PtOs.MmRust.fresh_not_loaded",
    "PtOs.MmRust.spawn_rollback",
    "PtOs.MmRust.destroy_unused",
    "PtOs.destroy_of_kernel",
    "PtOs.MmRust.sync_icache_any",
    "PtOs.MmRust.load_reach",
    "PtOs.MmRust.load_local",
    "PtOs.MmRust.spawn_load",
    "PtOs.MmRust.init_heap_spec",
    "PtOs.MmRust.steps_kernel_owner",
    "PtOs.MmRust.kernelBuf_of_kernel",
    "PtOs.MmRust.reach_kernelBuf",
    "PtOs.MmRust.read_u64_spec",
    "PtOs.MmRust.read_cstr_spec",
    "PtOs.MmRust.uk_steps",
    "PtOs.MmRust.copy_in_uk",
    "PtOs.MmRust.copy_out_uk",
    "PtOs.MmRust.check_uk",
    "PtOs.MmRust.read_cstr_uk",
    "PtOs.MmRust.path_arg_dir_uk",
    "PtOs.MmRust.writable_path_arg_uk",
    "PtOs.MmRust.sys_close_uk",
    "PtOs.MmRust.sys_write_uk",
    "PtOs.MmRust.sys_read_uk",
    "PtOs.MmRust.sys_open_uk",
    "PtOs.MmRust.sys_readdir_uk",
    "PtOs.MmRust.sys_chdir_uk",
    "PtOs.MmRust.sys_getcwd_uk",
    "PtOs.MmRust.sys_stat_uk",
    "PtOs.MmRust.sys_ioctl_uk",
    "PtOs.MmRust.sys_pipe_uk",
    "PtOs.MmRust.sys_dup2_uk",
    "PtOs.MmRust.sys_kill_uk",
    "PtOs.MmRust.sys_sleep_uk",
    "PtOs.MmRust.sys_setfg_uk",
    "PtOs.MmRust.sys_wait_uk",
    "PtOs.MmRust.sys_procinfo_uk",
    "PtOs.MmRust.sys_sysinfo_uk",
    "PtOs.MmRust.sys_hwinfo_uk",
    "PtOs.MmRust.sys_spawn_split",
    "PtOs.MmRust.dispatch_done",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_mm_round_trip() {
    big_stack(|| {
        let mut fe = with_stdlib();
        fe.search_path.push(root().join("rust"));
        fe.search_path.push(root().join("arm64/model"));
        fe.search_path.push(root().join("ptos-spec"));
        for m in MODULES {
            let t = std::time::Instant::now();
            load(&mut fe, m);
            println!("{m}: {:?}", t.elapsed());
        }
        for n in THEOREMS {
            assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
        }
        let t = std::time::Instant::now();
        round_trip(&fe, "ptos_mm");
        println!("round trip: {:?}", t.elapsed());
    });
}
