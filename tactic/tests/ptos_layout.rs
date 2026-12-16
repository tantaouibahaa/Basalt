//! Where pt-os's kernel buffers lie (`ptos-spec/PtOs/BufLayout.lean`): from
//! the pinned ELF's link-time symbols, a byte range in the heap
//! `[__heap_start, __heap_end)` or the boot stacks is a kernel buffer
//! (`KernelBuf`) in every state reached from `σBoot`, so the stack arrays
//! and heap buffers of a run laid out there satisfy `StackOk`, `BufsOkW`
//! and `BufsK` (in frames the kernel owns): every module elaborates, every declaration is kernel-checked,
//! and the export round trips through `export::replay` and `checker2` with
//! the standard axioms only.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;

/// In dependency order.
const MODULES: [&str; 3] = ["PtOs.SyscallRust", "PtOs.InitMain", "PtOs.BufLayout"];

const THEOREMS: [&str; 11] = [
    "PtOs.MmRust.heap_kdata",
    "PtOs.MmRust.bootStacks_kdata",
    "PtOs.MmRust.kdata_kernelBuf",
    "PtOs.MmRust.heap_kernelBuf",
    "PtOs.MmRust.bootStacks_kernelBuf",
    "PtOs.MmRust.stackOk_of_layout",
    "PtOs.MmRust.bufsOkW_of_bufsOk",
    "PtOs.MmRust.bufsOkW_of_layout",
    "PtOs.MmRust.uk_heapBuf_w",
    "PtOs.MmRust.uk_placeBytes_w",
    "PtOs.MmRust.bufsK_of_layout",
];

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

#[test]
fn ptos_layout_round_trip() {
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
        round_trip(&fe, "ptos_layout");
        println!("round trip: {:?}", t.elapsed());
    });
}
