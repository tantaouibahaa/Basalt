//! What the tests of each unit share.
#![allow(dead_code)]

use arm64_validate::model::{big_stack, load, process, root};
use eval::Evaluator;
use kernel::Environment;
use rust_validate::compiled::*;
use rust_validate::mutants::{BAD_CORE, Mutant};
use rust_validate::{difference, evaluate};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

fn read(p: &str) -> String {
    std::fs::read_to_string(root().join(p)).unwrap_or_else(|e| panic!("{p}: {e}"))
}

/// A translated unit: its namespace, module and driver.
pub struct Unit {
    pub ns: &'static str,
    pub module: &'static str,
    pub driver: &'static str,
}

impl Unit {
    /// The namespace of the copy of the translation the tests run.
    pub fn copy_ns(&self) -> String {
        format!("Copy.{}", self.ns)
    }

    /// The namespace of mutant `k`'s copy.
    pub fn mutant_ns(&self, k: usize) -> String {
        format!("Mutant{k}.{}", self.ns)
    }

    /// Copies of the translation with its driver: one as it is, and one for
    /// each mutant. They write memory with `RustValidate.writeUsize`, which
    /// `lean/common.lean` proves equal to `Rust.writeUsize`.
    pub fn load(&'static self, mutants: &'static [Mutant]) -> Environment {
        big_stack(|| {
            let mut fe = load().expect("the standard library loads");
            fe.search_path.extend([root().join("rust"), root().join("ptos-spec")]);
            process(&mut fe, &format!("import {}\n", self.module)).unwrap();
            process(&mut fe, &read("rust/validate/lean/common.lean")).unwrap();
            process(&mut fe, BAD_CORE).unwrap();
            let text = read(&format!("ptos-spec/{}.lean", self.module.replace('.', "/")));
            let driver = read(self.driver);
            let mut add = |what: &str, text: String, ns: String| {
                let copy: String = (text + &driver)
                    .lines()
                    .filter(|l| !l.starts_with("import "))
                    .flat_map(|l| [l, "\n"])
                    .collect::<String>()
                    .replace(self.ns, &ns)
                    .replace("(Rust.writeUsize ", "(RustValidate.writeUsize ");
                process(&mut fe, &copy).unwrap_or_else(|e| panic!("{what}: {e}"));
            };
            add("the translation", text.clone(), self.copy_ns());
            for (k, m) in mutants.iter().enumerate() {
                add(m.bug, m.apply(&text).unwrap(), self.mutant_ns(k));
            }
            fe.env.clone()
        })
    }
}

/// The boards this system can map the memory of.
pub fn boards() -> Vec<(&'static str, Board)> {
    let mut v = vec![("high", HIGH)];
    if cfg!(target_os = "linux") {
        v.push(("virt", VIRT));
    }
    v
}

/// `RUST_VALIDATE_SCALE` multiplies the number of sequences.
pub fn scale() -> usize {
    std::env::var("RUST_VALIDATE_SCALE").map_or(1, |s| s.parse().expect("a number"))
}

pub fn dir(test: &str, board: &str, ov: Overflow) -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{test}-{board}-{ov:?}"))
}

/// `f` on each of `xs`, on at most four threads with big stacks.
pub fn par<X: Sync, T: Send>(xs: &[X], f: impl Fn(usize, &X) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(2, |n| n.get()).min(4);
    let mut out: Vec<(usize, T)> = std::thread::scope(|s| {
        let work = || {
            let mut done = vec![];
            loop {
                let i = next.fetch_add(1, Relaxed);
                let Some(x) = xs.get(i) else { return done };
                done.push((i, f(i, x)));
            }
        };
        let hs: Vec<_> = (0..threads)
            .map(|_| std::thread::Builder::new().stack_size(512 << 20).spawn_scoped(s, work).unwrap())
            .collect();
        hs.into_iter().flat_map(|h| h.join().expect("a worker panicked")).collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}

/// A sequence, with its calls for a report, the compiled code's rows, and
/// the term that runs a copy of the translation (in a namespace) on it.
pub struct Case<'a> {
    pub ov: Overflow,
    pub calls: Vec<String>,
    pub rows: Rows,
    pub term: Box<dyn Fn(&str) -> kernel::Expr + Sync + 'a>,
}

/// Every case must agree with the translation.
pub fn all_agree(env: &Environment, unit: &Unit, name: &str, cases: &[Case]) {
    let ns = &unit.copy_ns();
    let bad = par(&cases.chunks(8).collect::<Vec<_>>(), |_, chunk| {
        let ev = Evaluator::new(env).unwrap();
        chunk.iter().find_map(|c| {
            let d = difference(&c.calls, &c.rows, &evaluate(&ev, &(c.term)(ns)).unwrap())?;
            Some(format!("{name}, {:?}: {d}", c.ov))
        })
    });
    if let Some(d) = bad.into_iter().flatten().next() {
        panic!("{d}");
    }
    let calls: usize = cases.iter().map(|c| c.rows.len()).sum();
    let panics = cases.iter().flat_map(|c| &c.rows).filter(|r| **r == [1]).count();
    println!("{name}: {} sequences, {calls} calls, {panics} panics: all agree", cases.len());
}

/// Every mutant must differ from the compiled code on some case.
pub fn all_caught(env: &Environment, unit: &Unit, mutants: &[Mutant], cases: &[Case]) {
    let caught = par(mutants, |k, m| {
        let ns = unit.mutant_ns(k);
        let at = cases.iter().position(|c| {
            // A new evaluator each time: it keeps every value it computed.
            let ev = Evaluator::new(env).unwrap();
            difference(&c.calls, &c.rows, &evaluate(&ev, &(c.term)(&ns)).unwrap()).is_some()
        });
        println!("{}: {}", m.bug, at.map_or("NOT CAUGHT".into(), |i| format!("caught by sequence {i}")));
        at
    });
    let missed: Vec<_> = mutants.iter().zip(&caught).filter(|(_, c)| c.is_none()).map(|(m, _)| m.bug).collect();
    assert!(missed.is_empty(), "planted bugs not caught: {missed:#?}");
}

/// The kernel itself evaluates these cases, and rejects them with one
/// number changed.
pub fn kernel_agrees(env: &Environment, unit: &Unit, cases: &[Case]) {
    let ns = &unit.copy_ns();
    use arm64_validate::check::{Verdict, kernel_bool};
    par(cases, |_, c| {
        let mut wrong = c.rows.clone();
        *wrong.last_mut().unwrap().last_mut().unwrap() ^= 1;
        for (rows, verdict) in [(&c.rows, Verdict::Agree), (&wrong, Verdict::Disagree)] {
            let t = rust_validate::same_term((c.term)(ns), rows);
            assert_eq!(kernel_bool(env, &t), verdict, "{:?}", c.calls);
        }
    });
}
