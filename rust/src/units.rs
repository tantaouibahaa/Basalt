//! The pt-os translation units.

use crate::translate::{Board, Dep, ExternConst, ExternFn, LoopHint, Object, Opaque, Skip, SysReg, Unit};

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
    sys_regs: &[],
    rust_module: "",
    only: &[],
    objects: &[],
    opaque: &[],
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
            reason: "an `AT S1E1R` probe read back from `PAR_EL1`: the model has no address translation \
                     instruction and `PAR_EL1` is not a fixed register; and `super::irq_save`/`irq_restore`, \
                     which are not in the subset",
        },
        Skip {
            name: "el1_executable",
            reason: "`let mut shift = 30;` is an `i32` (no use fixes its type, so rustc defaults it), and the \
                     subset has no signed integers",
        },
    ],
    // `a` rises by `line` (at least 4) while it is below `start + len`.
    loop_hints: &[LoopHint { func: "sync_icache", measure: "start + len - a.min(start + len)" }],
    // `sync_icache` reads the cache line size from `CTR_EL0`.
    sys_regs: &[SysReg { reg: "ctr_el0", field: "CTR_EL0" }],
    rust_module: "",
    only: &[],
    objects: &[],
    opaque: &[],
};

/// The units below translate a few items of larger files (`Unit::only`).
const REVISION: &str = "pt-os 057160f (`main`, PR #2 merged)";

/// Masking IRQs, `src/arch/mod.rs`: `irq_save`, `irq_restore`.
pub const PTOS_ARCH: Unit = Unit {
    name: "ptos-arch",
    file: "src/arch/mod.rs",
    namespace: "PtOs.Arch",
    output: "ptos-spec/PtOs/Generated/Arch.lean",
    extern_consts: &[],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::IrqSpinLock",
    revision: REVISION,
    copies: "rust/tests/ptos-src",
    module: "PtOs.Generated.Arch",
    test: "rust/tests/ptos_kernel.rs",
    deps: &[],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
    sys_regs: &[],
    rust_module: "crate::arch",
    only: &["IrqState", "irq_save", "irq_restore"],
    objects: &[],
    opaque: &[],
};

/// The per-core state, `src/sched/percpu.rs`: `this_cpu`, `irq_stack_top`.
pub const PTOS_PERCPU: Unit = Unit {
    name: "ptos-percpu",
    file: "src/sched/percpu.rs",
    namespace: "PtOs.Percpu",
    output: "ptos-spec/PtOs/Generated/Percpu.lean",
    extern_consts: &[ExternConst { path: "crate::platform::MAX_CPUS", ty: "usize" }],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::spin::IrqSpinLock",
    revision: REVISION,
    copies: "rust/tests/ptos-src",
    module: "PtOs.Generated.Percpu",
    test: "rust/tests/ptos_kernel.rs",
    deps: &[],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
    // `this_cpu` reads the core's `PerCpu` address, set once at boot.
    sys_regs: &[SysReg { reg: "tpidr_el1", field: "TPIDR_EL1" }],
    rust_module: "crate::sched::percpu",
    only: &["IRQ_STACK_SIZE", "IrqStacks", "IRQ_STACKS", "this_cpu", "irq_stack_top"],
    objects: &[Object { name: "PerCpu", fields: &["id", "current", "need_resched", "ttbr0"] }],
    opaque: &[],
};

/// The scheduler's entry points on the exception paths, `src/sched/mod.rs`.
pub const PTOS_SCHED: Unit = Unit {
    name: "ptos-sched",
    file: "src/sched/mod.rs",
    namespace: "PtOs.Sched",
    output: "ptos-spec/PtOs/Generated/Sched.lean",
    extern_consts: &[],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::IrqSpinLock",
    revision: REVISION,
    copies: "rust/tests/ptos-src",
    module: "PtOs.Generated.Sched",
    test: "rust/tests/ptos_kernel.rs",
    deps: &[
        Dep { path: "crate::arch", unit: &PTOS_ARCH, field: "arch" },
        Dep { path: "crate::sched::percpu", unit: &PTOS_PERCPU, field: "percpu" },
        Dep { path: "crate::arch::mmu", unit: &PTOS_MMU, field: "mmu" },
    ],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
    sys_regs: &[],
    rust_module: "crate::sched",
    only: &["with_current", "take_user_interrupt", "irq_exit", "load_ttbr0", "set_address_space"],
    objects: &[Object { name: "Tcb", fields: &["user_interrupt", "ttbr0"] }],
    opaque: &[Opaque {
        name: "schedule_impl",
        reason: "the context switch: run queues and `Arc<Tcb>` reference counts, the stack canary, \
                 `switch_context` (assembly), reaping dead threads and IPIs",
    }],
};

/// `el0_irq_leave`, called by the EL0 IRQ vector, `src/arch/user.rs`.
pub const PTOS_USER: Unit = Unit {
    name: "ptos-user",
    file: "src/arch/user.rs",
    namespace: "PtOs.User",
    output: "ptos-spec/PtOs/Generated/User.lean",
    extern_consts: &[],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::IrqSpinLock",
    revision: REVISION,
    copies: "rust/tests/ptos-src",
    module: "PtOs.Generated.User",
    test: "rust/tests/ptos_kernel.rs",
    deps: &[Dep { path: "crate::sched", unit: &PTOS_SCHED, field: "sched" }],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
    sys_regs: &[],
    rust_module: "crate::arch::user",
    only: &["el0_irq_leave"],
    objects: &[],
    opaque: &[],
};

/// `irq_exit`, called by the IRQ vectors, `src/kernel.rs`.
pub const PTOS_KERNEL: Unit = Unit {
    name: "ptos-kernel",
    file: "src/kernel.rs",
    namespace: "PtOs.Kernel",
    output: "ptos-spec/PtOs/Generated/Kernel.lean",
    extern_consts: &[],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::IrqSpinLock",
    revision: REVISION,
    copies: "rust/tests/ptos-src",
    module: "PtOs.Generated.Kernel",
    test: "rust/tests/ptos_kernel.rs",
    deps: &[Dep { path: "crate::sched", unit: &PTOS_SCHED, field: "sched" }],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
    sys_regs: &[],
    rust_module: "crate::kernel",
    only: &["irq_exit"],
    objects: &[],
    opaque: &[],
};

/// Every unit, by command-line name.
pub const UNITS: &[&Unit] = &[&PTOS_FRAME, &PTOS_MMU, &PTOS_ARCH, &PTOS_PERCPU, &PTOS_SCHED, &PTOS_USER, &PTOS_KERNEL];
