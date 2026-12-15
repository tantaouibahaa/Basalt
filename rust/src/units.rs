//! The pt-os translation units.

use crate::translate::{Board, ExternConst, ExternFn, Unit};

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
};

/// Every unit, by command-line name.
pub const UNITS: &[&Unit] = &[&PTOS_FRAME];
