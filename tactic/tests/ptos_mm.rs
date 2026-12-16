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
//! `read_cstr` in `ArgsRust.lean`): every module elaborates,
//! every declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 6] = ["Rust.Std", "PtOs.Generated.Mm", "PtOs.El1Rust", "PtOs.MmRust", "PtOs.ElfRust", "PtOs.ArgsRust"];

const THEOREMS: [&str; 35] = [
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
