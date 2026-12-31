
// Runs calls read from stdin on pt-os's `src/arch/mmu.rs` (and the
// `src/mem/frame.rs` it calls), compiled by rustc, and prints what
// `lean/mmu.lean` prints for the translation.

/// Stands in for `core::arch::asm`: records the instructions instead of
/// executing them.
mod recorder {
    use std::cell::{Cell, RefCell};
    thread_local! {
        pub static LOG: RefCell<Vec<u64>> = const { RefCell::new(vec![]) };
        pub static CTR: Cell<u64> = const { Cell::new(0) };
    }
    /// One block: `{}` in a template line is the operand.
    pub fn record(template: &[&str], operand: Option<u64>) {
        const PLAIN: [&str; 5] = ["dsb ishst", "dsb ish", "isb", "tlbi vmalle1is", "ic ialluis"];
        const WITH: [&str; 4] = ["tlbi vae1is, {}", "tlbi aside1is, {}", "msr ttbr0_el1, {}", "dc cvau, {}"];
        LOG.with_borrow_mut(|log| {
            for t in template {
                if let Some(k) = PLAIN.iter().position(|p| p == t) {
                    log.push(k as u64);
                } else if let Some(k) = WITH.iter().position(|p| p == t) {
                    log.extend([10 + k as u64, operand.expect("an operand")]);
                } else {
                    eprintln!("unknown instruction {t}");
                    std::process::exit(5);
                }
            }
        });
    }
    macro_rules! asm {
        ("mrs {}, ctr_el0", out(reg) $v:ident, options($($o:tt)*)) => { $v = crate::recorder::CTR.get() };
        ("at s1e1r, {}", "isb", "mrs {}, par_el1", in(reg) $a:expr, out(reg) $v:ident, options($($o:tt)*)) => {{
            let _ = $a;
            $v = unreachable!("not translated")
        }};
        ($($t:literal),+, in(reg) $e:expr, options($($o:tt)*)) => {
            crate::recorder::record(&[$($t),+], Some($e as u64))
        };
        ($($t:literal),+, options($($o:tt)*)) => { crate::recorder::record(&[$($t),+], None) };
    }
    pub(crate) use asm;
}

use arch::mmu::{self, AddressSpace, PagePerms, VmError};

fn error(e: VmError) -> u64 {
    match e {
        VmError::OutOfMemory => 2,
        VmError::NoAsid => 3,
        VmError::BadAddress => 4,
        VmError::AlreadyMapped => 5,
        VmError::WriteExec => 6,
    }
}

fn run(name: &str, a: &[usize], spaces: &mut [Option<AddressSpace>; 3]) -> Vec<u64> {
    let perms = |w: usize, x: usize| PagePerms { write: w != 0, exec: x != 0 };
    match name {
        "init" => {
            inputs::set(&[0, a[0], 0, RAM_START, a[1]]);
            frame::init();
            vec![]
        }
        "setAsids" => {
            mmu::probe_set_asids(a);
            vec![]
        }
        "asidsFree" => vec![mmu::asids_free() as u64],
        "setTtbr0" => {
            unsafe { mmu::set_ttbr0(a[0] as u64) };
            vec![]
        }
        "flushAsid" => {
            mmu::tlb_flush_asid(a[0] as u8);
            vec![]
        }
        "flushPage" => {
            mmu::tlb_flush_page(a[0] as u8, a[1] as u64);
            vec![]
        }
        "icache" => {
            mmu::sync_icache(a[0], a[1]);
            vec![]
        }
        "blocks" => {
            unsafe { mmu::unmap_boot_blocks(a[0], a[1]) };
            vec![]
        }
        "consts" => vec![
            mmu::normal_block(a[0] as u64),
            mmu::device_block(a[0] as u64),
            mmu::KERNEL_TEXT_PAGE,
            mmu::KERNEL_DATA_PAGE,
            mmu::MAIR,
            mmu::TCR,
            mmu::SCTLR_MMU_ON,
            mmu::SCTLR_MMU_OFF,
            mmu::USER_BASE,
            mmu::USER_END,
            mmu::PAGE_SIZE,
            mmu::kernel_ttbr0(),
        ],
        // The others are on the address space in slot `a[0]`; `new` needs
        // the slot empty, the rest need it full.
        _ if spaces[a[0]].is_some() == (name == "new") => vec![9],
        "new" => match AddressSpace::new() {
            Ok(s) => {
                spaces[a[0]] = Some(s);
                vec![0]
            }
            Err(e) => vec![error(e)],
        },
        "drop" => {
            drop(spaces[a[0]].take());
            vec![]
        }
        _ => {
            let s = spaces[a[0]].as_mut().unwrap();
            match name {
                "map" => match s.map(a[1] as u64, perms(a[2], a[3])) {
                    Ok(pa) => vec![0, pa as u64],
                    Err(e) => vec![error(e)],
                },
                "unmap" => vec![s.unmap(a[1] as u64) as u64],
                "translate" => match s.translate(a[1] as u64) {
                    None => vec![0],
                    Some((pa, p)) => vec![1, pa as u64, p.write as u64, p.exec as u64],
                },
                "info" => vec![s.ttbr0(), s.asid() as u64, s.mapped_pages() as u64],
                _ => std::process::exit(4),
            }
        }
    }
}

fn main() {
    map_memory();
    std::panic::set_hook(Box::new(|_| {}));
    let pool = frame::probe_save();
    let asids = mmu::probe_asids().map(|x| x as usize);
    let mut spaces: [Option<AddressSpace>; 3] = [None, None, None];
    let mut words: Vec<usize> = vec![];
    let mut stopped = false;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let join = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(" ");
    writeln!(out, "tables {}", join(&mmu::probe_tables().map(|x| x as u64))).unwrap();
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split('|');
        let nums = |s: Option<&str>| -> Vec<usize> {
            s.unwrap_or("").split_whitespace().map(|x| x.parse().unwrap()).collect()
        };
        let call = parts.next().unwrap();
        let (name, args) = call.split_once(' ').unwrap_or((call, ""));
        let a = nums(Some(args));
        if name == "words" {
            words = a;
            continue;
        }
        if name == "sequence" {
            frame::probe_restore(&pool);
            mmu::probe_set_asids(&asids);
            mmu::probe_restore_l2();
            // Not dropped: that would run the code under test.
            spaces.iter_mut().for_each(|s| std::mem::forget(s.take()));
            fill_memory();
            recorder::CTR.set(a[0] as u64);
            stopped = false;
            writeln!(out, "sequence").unwrap();
            continue;
        }
        if stopped {
            continue;
        }
        recorder::LOG.take();
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(name, &a, &mut spaces)));
        let Ok(mut row) = r else {
            stopped = true;
            writeln!(out, "1").unwrap();
            continue;
        };
        row.insert(0, 0);
        let log = recorder::LOG.take();
        row.push(log.len() as u64);
        row.extend(log);
        for s in &spaces {
            match s {
                None => row.push(0),
                Some(s) => {
                    row.push(1);
                    row.extend(mmu::probe_fields(s));
                }
            }
        }
        row.extend(mmu::probe_asids());
        row.extend(frame::probe_state(&words));
        for x in nums(parts.next()) {
            assert!(WINDOW.contains(&x) && WINDOW.contains(&(x + 7)));
            row.push(unsafe { (x as *const u64).read() });
        }
        row.extend(nums(parts.next()).into_iter().map(mmu::probe_l2));
        writeln!(out, "{}", join(&row)).unwrap();
    }
    // At exit as well.
    spaces.iter_mut().for_each(|s| std::mem::forget(s.take()));
}
