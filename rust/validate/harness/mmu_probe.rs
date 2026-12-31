
// Appended by `rust/validate` to a copy of pt-os's `src/arch/mmu.rs`, to
// report and set the private state.

pub fn probe_fields(a: &AddressSpace) -> [u64; 3] {
    [a.l1 as u64, a.asid as u64, a.pages as u64]
}

pub fn probe_asids() -> [u64; 6] {
    let a = ASIDS.lock();
    [a.used[0], a.used[1], a.used[2], a.used[3], a.free as u64, a.next as u64]
}

pub fn probe_set_asids(v: &[usize]) {
    let mut a = ASIDS.lock();
    a.used = [v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64];
    a.free = v[4];
    a.next = v[5];
}

pub fn probe_l2(i: usize) -> u64 {
    unsafe { (core::ptr::addr_of!(BOOT_L2) as *const u64).add(i).read_volatile() }
}

pub fn probe_restore_l2() {
    unsafe { (core::ptr::addr_of_mut!(BOOT_L2)).write_volatile(PageTable(L2_ENTRIES)) };
}

pub fn probe_tables() -> [usize; 3] {
    [core::ptr::addr_of!(BOOT_L1) as usize, core::ptr::addr_of!(BOOT_L2) as usize, core::ptr::addr_of!(BOOT_L3) as usize]
}
