
// Appended by `rust/validate` to a copy of pt-os's `src/mem/frame.rs`, to
// report the private state.

pub fn probe_state(words: &[usize]) -> Vec<u64> {
    let p = POOL.lock();
    let mut v = vec![p.start as u64, p.end as u64, p.bump as u64, p.free_list as u64, p.free as u64];
    v.extend(words.iter().map(|&w| p.used[w]));
    v
}

/// The pool as its `static` initializer left it.
pub struct Saved(Pool);

pub fn probe_save() -> Saved {
    let p = POOL.lock();
    Saved(unsafe { std::ptr::read(&*p) })
}

pub fn probe_restore(saved: &Saved) {
    let mut p = POOL.lock();
    unsafe { std::ptr::copy_nonoverlapping(&saved.0, &mut *p, 1) };
}
