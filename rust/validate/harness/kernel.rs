//! What pt-os's sources need around them to run in a process, and the memory
//! they run on. `src/compiled.rs` of `rust/validate` puts this file before
//! `frame.rs` or `mmu.rs`, replaces `@RAM_START@` and `@RAM_END@`, and
//! compiles it next to copies of the sources.

use std::io::{BufRead, Write};

/// Stands in for pt-os's lock: one thread, and a second `lock` while the
/// first is held (a deadlock on the kernel) panics.
mod sync {
    use std::cell::{Cell, UnsafeCell};
    use std::ops::{Deref, DerefMut};
    pub struct IrqSpinLock<T> {
        held: Cell<bool>,
        value: UnsafeCell<T>,
    }
    unsafe impl<T> Sync for IrqSpinLock<T> {}
    pub struct Guard<'a, T>(&'a IrqSpinLock<T>);
    impl<T> IrqSpinLock<T> {
        pub const fn new(value: T) -> Self {
            IrqSpinLock { held: Cell::new(false), value: UnsafeCell::new(value) }
        }
        pub fn lock(&self) -> Guard<'_, T> {
            assert!(!self.held.replace(true), "deadlock");
            Guard(self)
        }
    }
    impl<T> Deref for Guard<'_, T> {
        type Target = T;
        fn deref(&self) -> &T {
            unsafe { &*self.0.value.get() }
        }
    }
    impl<T> DerefMut for Guard<'_, T> {
        fn deref_mut(&mut self) -> &mut T {
            unsafe { &mut *self.0.value.get() }
        }
    }
    impl<T> Drop for Guard<'_, T> {
        fn drop(&mut self) {
            self.0.held.set(false);
        }
    }
}

mod inputs {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    pub static IN: [AtomicUsize; 5] = [const { AtomicUsize::new(0) }; 5];
    pub fn get(i: usize) -> usize {
        IN[i].load(Relaxed)
    }
    pub fn set(v: &[usize]) {
        for (a, &x) in IN.iter().zip(v) {
            a.store(x, Relaxed);
        }
    }
}

mod platform {
    pub mod memory_map {
        pub const RAM_START: usize = @RAM_START@;
        pub const RAM_END: usize = @RAM_END@;
        const fn entries(odd: u64) -> [u64; 512] {
            let mut t = [0; 512];
            let mut i = 0;
            while i < 512 {
                t[i] = (i as u64 + 1).wrapping_mul(odd);
                i += 1;
            }
            t
        }
        /// Not the board's descriptors: every entry is different, so a
        /// wrong copy shows.
        pub const L1_ENTRIES: [u64; 512] = entries(0x9e37_79b9_7f4a_7c15);
        pub const L2_ENTRIES: [u64; 512] = entries(0xd6e8_feb8_6659_fd93);
    }
    pub fn ram_end() -> usize {
        crate::inputs::get(4)
    }
}

mod arch {
    #[cfg(mmu)]
    pub mod mmu;
    #[cfg(mmu)]
    pub fn irq_save() -> u64 {
        unreachable!("only `is_mapped` calls this")
    }
    #[cfg(mmu)]
    pub fn irq_restore(_: u64) {}
    pub mod boot {
        pub fn kernel_region() -> (usize, usize) {
            (crate::inputs::get(0), crate::inputs::get(1))
        }
        pub fn kernel_text() -> (usize, usize) {
            (crate::inputs::get(2), crate::inputs::get(3))
        }
    }
}

mod mem {
    pub mod frame;
}

use mem::frame;
use platform::memory_map::RAM_START;

unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
}

/// The memory backing the frames the calls can reach: the pool starts 2 MiB
/// or, if the code ends past that, 4 MiB after `RAM_START`.
const MAPPED: usize = 8 << 20;
/// The part that is compared: refilled before each sequence.
const WINDOW: std::ops::Range<usize> = RAM_START + (2 << 20) - 4096..RAM_START + (2 << 20) + 80 * 4096;

/// Fill the compared memory with a pattern no translation table holds.
fn fill_memory() {
    for x in WINDOW {
        unsafe { (x as *mut u8).write(x.wrapping_mul(37).wrapping_add(x / 4096).wrapping_add(11) as u8) };
    }
}

fn map_memory() {
    let anon = if cfg!(target_os = "macos") { 0x1000 } else { 0x20 };
    // No MAP_FIXED: the address is a hint, so nothing mapped is replaced.
    let p = unsafe { mmap(RAM_START as *mut u8, MAPPED, 3, 2 | anon, -1, 0) };
    if p as usize != RAM_START {
        eprintln!("cannot map memory at {RAM_START:#x} (got {p:?})");
        std::process::exit(3);
    }
}
