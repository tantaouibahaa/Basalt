//! Orchestration used by the `arm64-oracle` binary and the tests:
//! generating vector files and checking them against refsim or a runner.

use crate::cases::{self, Case};
use crate::frame::*;
use crate::record;
use crate::refsim;
use crate::vectors::{State, VecFile};

/// Where a case batch runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runner {
    Native,
    Qemu,
}

/// Cases per native process.
pub const NATIVE_BATCH: usize = 4096;

/// Run integer cases on `runner`.
pub fn run_int(cases: &[Case], runner: Runner) -> Result<Vec<Frame>, String> {
    match runner {
        Runner::Native => crate::native::run(cases, NATIVE_BATCH),
        Runner::Qemu => crate::qemu::run_int(cases),
    }
}

pub fn source_tag(runner: Runner) -> String {
    match runner {
        Runner::Native => crate::native::source_tag(),
        Runner::Qemu => crate::qemu::source_tag(),
    }
}

/// Generate and run `count` cases of an integer class.
pub fn gen_int(class: &str, seed: u64, count: usize, runner: Runner) -> Result<VecFile, String> {
    let cases = cases::generate(class, seed, count)?;
    let frames = run_int(&cases, runner)?;
    let with_mem = record::class_uses_mem(class);
    let mut vectors = Vec::with_capacity(count);
    for (i, (c, f)) in cases.iter().zip(&frames).enumerate() {
        if f.get(P_STATUS) != STATUS_DONE {
            return Err(format!("case {i} ({}) did not complete (status {})", c.insns[0].text(), f.get(P_STATUS)));
        }
        vectors.push(record::int_vector(i, c, f, with_mem));
    }
    Ok(VecFile {
        source: source_tag(runner),
        class: class.into(),
        seed: Some(seed),
        reserved: record::int_reserved(),
        vectors,
    })
}

/// Generate a vector file for any class: integer classes run on `runner`,
/// system classes need QEMU.
pub fn generate(class: &str, seed: u64, count: usize, runner: Runner) -> Result<VecFile, String> {
    if cases::INT_CLASSES.contains(&class) {
        gen_int(class, seed, count, runner)
    } else if crate::sys::all_classes().contains(&class) {
        if runner != Runner::Qemu {
            return Err(format!("class `{class}` runs at EL1 and needs --qemu"));
        }
        crate::sys::generate(class, seed, count)
    } else if crate::probe::CLASSES.contains(&class) {
        if runner != Runner::Qemu {
            return Err(format!("class `{class}` runs at EL1 and needs --qemu"));
        }
        crate::probe::generate(class, seed, count)
    } else if class == crate::fppair::CLASS {
        if runner != Runner::Qemu {
            return Err(format!("class `{class}` runs at EL1 and needs --qemu"));
        }
        crate::fppair::generate(seed, count)
    } else if crate::simd::CLASSES.contains(&class) {
        if runner != Runner::Qemu {
            return Err(format!("class `{class}` runs at EL1 and needs --qemu"));
        }
        crate::simd::generate(class, seed, count)
    } else {
        Err(format!("unknown class `{class}`"))
    }
}

/// Outcome of checking a file.
#[derive(Default, Debug)]
pub struct Report {
    pub checked: usize,
    pub skipped: usize,
    pub failures: Vec<String>,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.failures.is_empty()
    }
}

fn describe(f: &VecFile, i: usize) -> String {
    let v = &f.vectors[i];
    let insns: Vec<&str> = v.insns.iter().map(|(_, t)| t.as_str()).collect();
    format!("{} vector {} ({})", f.class, i, insns.join("; "))
}

/// Check every vector against refsim. Vectors refsim does not model are
/// counted as skipped (an error when `strict`).
pub fn check_refsim(f: &VecFile, strict: bool) -> Report {
    let mut r = Report::default();
    for (i, v) in f.vectors.iter().enumerate() {
        match refsim::check_vector(f, v) {
            Ok(None) => r.checked += 1,
            Ok(Some(d)) => {
                r.checked += 1;
                r.failures.push(format!("{}: {}", describe(f, i), d.join("; ")));
            }
            Err(refsim::SimError::Unsupported(_)) if !strict => r.skipped += 1,
            Err(e) => r.failures.push(format!("{}: refsim: {e:?}", describe(f, i))),
        }
    }
    r
}

/// Replay a vector file on a runner and compare with the recorded results.
pub fn check_replay(f: &VecFile, runner: Runner) -> Result<Report, String> {
    if crate::sys::all_classes().contains(&f.class.as_str()) {
        if runner != Runner::Qemu {
            return Err(format!("class `{}` replays only under QEMU", f.class));
        }
        return crate::sys::replay(f);
    }
    if crate::probe::CLASSES.contains(&f.class.as_str()) {
        if runner != Runner::Qemu {
            return Err(format!("class `{}` replays only under QEMU", f.class));
        }
        return crate::probe::replay(f);
    }
    if f.class == crate::fppair::CLASS {
        if runner != Runner::Qemu {
            return Err(format!("class `{}` replays only under QEMU", f.class));
        }
        return crate::fppair::replay(f);
    }
    if crate::simd::CLASSES.contains(&f.class.as_str()) {
        if runner != Runner::Qemu {
            return Err(format!("class `{}` replays only under QEMU", f.class));
        }
        return crate::simd::replay(f);
    }
    let cases: Vec<Case> = f.vectors.iter().map(|v| record::case_from_vector(f, v)).collect::<Result<_, _>>()?;
    let frames = run_int(&cases, runner)?;
    let mut r = Report::default();
    for (i, (v, out)) in f.vectors.iter().zip(&frames).enumerate() {
        let expected = v.post_state(&f.reserved);
        let mut actual = record::int_state(out, true, true);
        // Only memory the vector specifies or the step changed counts.
        let pre = record::int_state(&cases[i].frame, false, true);
        actual.mem.retain(|a, b| expected.mem.contains_key(a) || pre.mem.get(a) != Some(b));
        let d = expected.diff(&actual);
        r.checked += 1;
        if out.get(P_STATUS) != STATUS_DONE {
            r.failures.push(format!("{}: did not complete", describe(f, i)));
        } else if !d.is_empty() {
            r.failures.push(format!("{}: {}", describe(f, i), d.join("; ")));
        }
    }
    Ok(r)
}

/// The resolved state type, re-exported for callers comparing by hand.
pub type Resolved = State;
