//! Every generator class behind one interface, for runs at scale (the
//! validation bar of `arm64/VECTORS.md` §10, driven by `arm64/validate`): cases are
//! drawn one at a time from a class's seeded stream, recorded under QEMU in
//! batches, and turned into vectors exactly as `arm64-oracle gen --qemu`
//! does. Drawing `n` cases of a class from `seed` gives the same cases as
//! `arm64-oracle gen --class CLASS --seed SEED --count n`.

use crate::cases::{self, Case, Rng};
use crate::frame::{F_DAIF, F_MODE, Frame};
use crate::probe::{self, ProbeCase};
use crate::record;
use crate::sys::{self, SysCase};
use crate::vectors::Vector;

/// Every class, in the order of the full run.
pub fn classes() -> Vec<&'static str> {
    let mut out: Vec<&'static str> = cases::INT_CLASSES.to_vec();
    out.extend(sys::all_classes());
    out.push(crate::fppair::CLASS);
    out.extend(crate::simd::CLASSES);
    out.extend(probe::CLASSES);
    out
}

/// A case of any class.
pub enum AnyCase {
    Int(Case),
    Sys(SysCase),
    Fp(Case),
    Probe(ProbeCase),
}

impl AnyCase {
    pub fn case(&self) -> &Case {
        match self {
            AnyCase::Int(c) | AnyCase::Fp(c) => c,
            AnyCase::Sys(s) => &s.case,
            AnyCase::Probe(p) => &p.case,
        }
    }

    /// The encoding of the last instruction (the one a vector is counted
    /// for).
    pub fn last_word(&self) -> u32 {
        self.case().insns.last().map(|i| i.encode()).unwrap_or(0)
    }

    /// The case as the QEMU harness runs it.
    fn harness_case(&self) -> Case {
        let mut c = self.case().clone();
        if let AnyCase::Int(_) = self {
            // As `qemu::run_int`: at EL1, interrupts masked.
            c.frame.set(F_MODE, 0);
            c.frame.set(F_DAIF, 0xf << 6);
        }
        c
    }
}

/// A class's seeded case stream.
pub struct Stream {
    pub class: &'static str,
    rng: Rng,
}

impl Stream {
    pub fn new(class: &str, seed: u64) -> Result<Stream, String> {
        let class = classes().into_iter().find(|c| *c == class).ok_or_else(|| format!("unknown class `{class}`"))?;
        Ok(Stream { class, rng: Rng::new(seed ^ cases::class_salt(class)) })
    }

    pub fn next_case(&mut self) -> AnyCase {
        let class = self.class;
        if cases::INT_CLASSES.contains(&class) {
            AnyCase::Int(cases::gen_case(class, &mut self.rng).expect("integer class"))
        } else if class == crate::fppair::CLASS {
            AnyCase::Fp(crate::fppair::gen_case(&mut self.rng))
        } else if crate::simd::CLASSES.contains(&class) {
            AnyCase::Fp(crate::simd::gen_case(class, &mut self.rng))
        } else if probe::CLASSES.contains(&class) {
            AnyCase::Probe(probe::gen_case(class, &mut self.rng))
        } else {
            AnyCase::Sys(sys::gen_case(class, &mut self.rng))
        }
    }
}

/// Run cases of `class` under QEMU (one process per 4096 cases) and build
/// their vectors, indexed from `first`.
pub fn record(class: &str, cases: &[AnyCase], first: usize) -> Result<Vec<Vector>, String> {
    record_each(class, cases, first)?.into_iter().collect()
}

/// As [`record`], with an outcome per case: the outer error is a failed
/// QEMU run, an inner one a case whose run the harness could not turn into
/// a vector.
pub fn record_each(class: &str, cases: &[AnyCase], first: usize) -> Result<Vec<Result<Vector, String>>, String> {
    let mut frames: Vec<Frame> = Vec::with_capacity(cases.len());
    for chunk in cases.chunks(4096) {
        let plain: Vec<Case> = chunk.iter().map(AnyCase::harness_case).collect();
        frames.extend(crate::qemu::run(&plain)?);
    }
    let with_mem = record::class_uses_mem(class);
    let mut out = Vec::with_capacity(cases.len());
    for (k, (c, f)) in cases.iter().zip(&frames).enumerate() {
        let i = first + k;
        let what = || c.case().insns.iter().map(|x| x.text()).collect::<Vec<_>>().join("; ");
        let v = match c {
            AnyCase::Int(c) => {
                if f.get(crate::frame::P_STATUS) != crate::frame::STATUS_DONE {
                    Err("did not complete".to_string())
                } else {
                    Ok(record::int_vector(i, c, f, with_mem))
                }
            }
            AnyCase::Fp(c) if crate::simd::CLASSES.contains(&class) => crate::simd::vector(i, c, f),
            AnyCase::Fp(c) => crate::fppair::vector(i, c, f),
            AnyCase::Sys(s) => sys::sys_vector(class, i, s, f),
            AnyCase::Probe(p) => probe::probe_vector(i, p, f),
        };
        out.push(v.map_err(|e| format!("{class} case {i} ({}): {e}", what())));
    }
    Ok(out)
}
