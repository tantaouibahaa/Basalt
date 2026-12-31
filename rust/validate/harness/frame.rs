//! Runs calls read from stdin on pt-os's `src/mem/frame.rs`, compiled by
//! rustc, and prints what `lean/frame.lean` prints for the translation.
//! `src/frame.rs` of `rust/validate` compiles this file next to a copy of
//! the source (`mem/frame.rs`) with `frame_probe.rs` appended, and replaces
//! `@RAM_START@` and `@RAM_END@`.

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
    }
    pub fn ram_end() -> usize {
        crate::inputs::get(4)
    }
}

mod arch {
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

fn map_memory() {
    let anon = if cfg!(target_os = "macos") { 0x1000 } else { 0x20 };
    // No MAP_FIXED: the address is a hint, so nothing mapped is replaced.
    let p = unsafe { mmap(RAM_START as *mut u8, MAPPED, 3, 2 | anon, -1, 0) };
    if p as usize != RAM_START {
        eprintln!("cannot map memory at {RAM_START:#x} (got {p:?})");
        std::process::exit(3);
    }
}

fn main() {
    map_memory();
    std::panic::set_hook(Box::new(|_| {}));
    let initial = frame::probe_save();
    let mut words: Vec<usize> = vec![];
    let mut stopped = false;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let (call, look) = line.split_once('|').unwrap_or((&line, ""));
        let nums = |s: &str| -> Vec<usize> { s.split_whitespace().map(|x| x.parse().unwrap()).collect() };
        let (name, args) = call.split_once(' ').unwrap_or((call, ""));
        let a = nums(args);
        if name == "words" {
            words = a;
            continue;
        }
        if name == "sequence" {
            frame::probe_restore(&initial);
            for x in WINDOW {
                unsafe { (x as *mut u8).write(x.wrapping_mul(37).wrapping_add(x / 4096).wrapping_add(11) as u8) };
            }
            stopped = false;
            writeln!(out, "sequence").unwrap();
            continue;
        }
        if stopped {
            continue;
        }
        let r = std::panic::catch_unwind(|| -> Vec<u64> {
            match name {
                "init" => {
                    inputs::set(&a);
                    frame::init();
                    vec![]
                }
                "alloc" => frame::alloc_frame().map_or(vec![0], |pa| vec![1, pa as u64]),
                "tryFree" => vec![match frame::try_free_frame(a[0]) {
                    Ok(()) => 0,
                    Err(frame::FreeError::BadFrame) => 1,
                    Err(frame::FreeError::DoubleFree) => 2,
                }],
                "free" => {
                    frame::free_frame(a[0]);
                    vec![]
                }
                "stats" => {
                    let s = frame::frame_stats();
                    vec![s.total as u64, s.free as u64]
                }
                "poke" => {
                    assert!(WINDOW.contains(&a[0]) && WINDOW.contains(&(a[0] + 7)));
                    unsafe { (a[0] as *mut u64).write(a[1] as u64) };
                    vec![]
                }
                _ => std::process::exit(4),
            }
        });
        match r {
            Err(_) => {
                stopped = true;
                writeln!(out, "1").unwrap();
            }
            Ok(vals) => {
                write!(out, "0").unwrap();
                for v in vals.into_iter().chain(frame::probe_state(&words)) {
                    write!(out, " {v}").unwrap();
                }
                for x in nums(look) {
                    assert!(WINDOW.contains(&x) && WINDOW.contains(&(x + 7)));
                    write!(out, " {}", unsafe { (x as *const u64).read() }).unwrap();
                }
                writeln!(out).unwrap();
            }
        }
    }
}
