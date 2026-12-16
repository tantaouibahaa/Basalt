//! Resource use on a pathological input: the minimized mutant
//! `nat_unfold_memory` (see `cases.rs`) must reach RESOURCE quickly and with
//! bounded memory. Heap use is measured by a counting allocator, which only
//! this test binary installs.

use checker2::{Verdict, check_export_report};
use std::alloc::{GlobalAlloc, Layout, System};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every call is forwarded to the system allocator unchanged; the
// counters are only statistics.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if !p.is_null() {
            let now = LIVE.fetch_add(l.size(), Relaxed) + l.size();
            PEAK.fetch_max(now, Relaxed);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) };
        LIVE.fetch_sub(l.size(), Relaxed);
    }
}

#[global_allocator]
static A: Counting = Counting;

#[test]
fn unfolding_a_huge_numeral_stops_quickly_in_bounded_memory() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/cases/nat_unfold_memory.export");
    let text = std::fs::read_to_string(path).unwrap();
    let before = LIVE.load(Relaxed);
    PEAK.store(before, Relaxed);
    let start = std::time::Instant::now();
    let r = check_export_report(&text);
    let secs = start.elapsed().as_secs_f64();
    let peak = PEAK.load(Relaxed) - before;
    assert!(matches!(&r.verdict, Verdict::Resource { msg, .. } if msg.contains("memory budget")), "{}", r.verdict);
    // About 0.2 GB and 3 s of CPU in a release build (6 GB and 100 s before
    // the memory budget); the time bound leaves room for a loaded machine.
    assert!(peak < 1 << 29, "peak heap {peak} bytes");
    if !cfg!(debug_assertions) {
        assert!(secs < 30.0, "{secs} s");
    }
    eprintln!("peak heap {} MB, {secs:.1} s", peak >> 20);
}
