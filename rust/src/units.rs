//! The pt-os translation units.

use crate::translate::{Board, Dep, ExternConst, ExternFn, Skip, Unit};

/// pt-os's physical frame allocator, `src/mem/frame.rs`.
pub const PTOS_FRAME: Unit = Unit {
    name: "ptos-frame",
    file: "src/mem/frame.rs",
    namespace: "PtOs.Frame",
    output: "ptos-spec/PtOs/Generated/Frame.lean",
    extern_consts: &[
        ExternConst { path: "crate::platform::memory_map::RAM_START", ty: "usize" },
        ExternConst { path: "crate::platform::memory_map::RAM_END", ty: "usize" },
    ],
    extern_fns: &[
        ExternFn { path: "crate::arch::boot::kernel_region", ret: "(usize, usize)" },
        ExternFn { path: "crate::arch::boot::kernel_text", ret: "(usize, usize)" },
        ExternFn { path: "crate::platform::ram_end", ret: "usize" },
    ],
    boards: &[
        Board { name: "virt", file: "src/platform/virt.rs", module: "memory_map" },
        Board { name: "rpi", file: "src/platform/rpi.rs", module: "memory_map" },
    ],
    lock_type: "crate::sync::IrqSpinLock",
    revision: "pt-os 057160f (`main`, PR #2 merged)",
    copies: "rust/tests/ptos-src",
    module: "PtOs.Generated.Frame",
    test: "rust/tests/ptos_frame.rs",
    deps: &[],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
};

/// pt-os's page tables, ASIDs and TLB maintenance, `src/arch/mmu.rs`.
pub const PTOS_MMU: Unit = Unit {
    name: "ptos-mmu",
    file: "src/arch/mmu.rs",
    namespace: "PtOs.Mmu",
    output: "ptos-spec/PtOs/Generated/Mmu.lean",
    extern_consts: &[],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::IrqSpinLock",
    revision: "pt-os 057160f (`main`, PR #2 merged)",
    copies: "rust/tests/ptos-src",
    module: "PtOs.Generated.Mmu",
    test: "rust/tests/ptos_mmu.rs",
    deps: &[Dep { path: "crate::mem::frame", unit: &PTOS_FRAME, field: "frame" }],
    // Only the initializers of the `static mut` boot tables use them.
    ignored_imports: &["crate::platform::memory_map::L1_ENTRIES", "crate::platform::memory_map::L2_ENTRIES"],
    skip: &[
        Skip {
            name: "is_mapped",
            reason: "an `AT S1E1R` probe read back from `PAR_EL1` (an `asm!` output operand) between \
                     `super::irq_save`/`irq_restore`; neither is in the subset",
        },
        Skip {
            name: "el1_executable",
            reason: "`let mut shift = 30;` has the type rustc infers from its uses (`i32`), which the \
                     translator does not infer",
        },
        Skip {
            name: "sync_icache",
            reason: "cache maintenance (`mrs ctr_el0`, `dc cvau`, `ic ialluis`), which the model does not \
                     have (`ptos-spec/ASSUMPTIONS.md`, hardware assumption 3), in a `while` loop",
        },
    ],
    loop_hints: &[],
};

/// Every unit, by command-line name.
pub const UNITS: &[&Unit] = &[&PTOS_FRAME, &PTOS_MMU];
