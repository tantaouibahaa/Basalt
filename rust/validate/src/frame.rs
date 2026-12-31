//! `src/mem/frame.rs` against `PtOs.Generated.Frame`.

use crate::{cnst, list, nat};
use basalt_arm64::cases::Rng;
use eval::Evaluator;
use kernel::{Expr, Level, Name};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const FRAME: u64 = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overflow {
    Panic,
    Wrap,
}

pub const PROFILES: [Overflow; 2] = [Overflow::Panic, Overflow::Wrap];

/// The bounds of RAM both sides are given.
#[derive(Clone, Copy, Debug)]
pub struct Board {
    pub ram_start: u64,
    pub ram_end: u64,
}

/// 16 MiB at an address every 64-bit system lets a process map.
pub const HIGH: Board = Board { ram_start: 0x100_0000_0000, ram_end: 0x100_0100_0000 };
/// pt-os's `virt` board. macOS keeps processes out of the first 4 GiB.
pub const VIRT: Board = Board { ram_start: 0x4000_0000, ram_end: 0x6000_0000 };

impl Board {
    /// The lowest frame the pool can start at.
    fn pool(&self) -> u64 {
        self.ram_start + (2 << 20)
    }

    /// The words of the `used` bitmap that are compared: every word the
    /// window's frames use, their neighbours, and the last one.
    fn words(&self) -> Vec<u64> {
        let last = (self.ram_end - self.ram_start) / FRAME / 64 - 1;
        (0..12).chain([last]).collect()
    }
}

#[derive(Clone, Debug)]
pub enum Op {
    Init([u64; 5]),
    Alloc,
    TryFree(u64),
    Free(u64),
    Stats,
    Poke(u64, u64),
}

/// A call, and the memory words compared after it.
#[derive(Clone, Debug)]
pub struct Step {
    pub op: Op,
    pub look: Vec<u64>,
}

pub type Rows = Vec<Vec<u64>>;

/// Where a sequence's calls are aimed: the board, and the frame its pool
/// usually starts at. Nothing is run to choose the calls, so valid and
/// invalid ones are both common.
#[derive(Clone, Copy)]
struct Aim {
    board: Board,
    base: u64,
}

/// A random sequence of about `len` calls at most.
pub fn sequence(rng: &mut Rng, board: Board, len: u64) -> Vec<Step> {
    // Later starts reach the high bits of a bitmap word, and the next word.
    let aim = Aim { board, base: board.pool() + rng.pick(&[0, 0, 0, 30, 61]) * FRAME };
    let mut ops = vec![];
    if !rng.chance(1, 20) {
        ops.push(aim.init(rng));
    }
    let n = 1 + rng.below(len);
    while (ops.len() as u64) < n {
        match rng.below(100) {
            0..45 => ops.push(Op::Alloc),
            45..68 => ops.push(Op::TryFree(aim.address(rng))),
            68..71 => ops.push(Op::Free(aim.address(rng))),
            71..76 => ops.push(Op::Stats),
            76..84 => ops.push(Op::Poke(aim.word(rng), aim.value(rng))),
            84..86 => ops.push(aim.init(rng)),
            // Situations that independent calls rarely build up.
            k => {
                let f = aim.frame(rng);
                match k {
                    // An owner's data is replaced by the free-list link.
                    86..90 => ops.extend([Op::Poke(f, rng.next_u64()), Op::TryFree(f)]),
                    // A double free through `free_frame`.
                    90..93 => ops.extend([Op::TryFree(f), Op::Free(f)]),
                    // A damaged link is followed.
                    _ => ops.extend([Op::TryFree(f), Op::Poke(f, aim.value(rng)), Op::Alloc, Op::Alloc]),
                }
            }
        }
    }
    let mut steps: Vec<Step> =
        ops.into_iter().map(|op| Step { op, look: (0..3).map(|_| aim.word(rng)).collect() }).collect();
    // Comparing every byte would be slow: look at the first and last word
    // of each of the first frames, and at their neighbours.
    let look = (0..9).flat_map(|k| [aim.base - FRAME + k * FRAME, aim.base + k * FRAME - 8]).collect();
    steps.push(Step { op: Op::Stats, look });
    steps
}

impl Aim {
    fn init(self, rng: &mut Rng) -> Op {
        let Aim { board: b, base } = self;
        let huge = |rng: &mut Rng| u64::MAX - rng.below(3 * FRAME);
        let kernel_end = match rng.below(20) {
            0 => huge(rng),
            1 => b.ram_start - rng.below(3 * FRAME),
            2..16 => base,
            _ => base + rng.below(3 * FRAME),
        };
        let text_end = match rng.below(20) {
            0 => huge(rng),
            1 => b.pool() + 1,
            2..6 => b.pool(),
            _ => b.ram_start + 1 + rng.below(2 << 20),
        };
        let ram_end = match rng.below(20) {
            0 => rng.next_u64(),
            1 => b.ram_end + rng.below(3 * FRAME),
            2 => base - rng.below(3 * FRAME),
            3..10 => base + rng.below(9) * FRAME,
            _ => base + rng.below(9 * FRAME),
        };
        Op::Init([rng.next_u64(), kernel_end, rng.next_u64(), text_end, ram_end])
    }

    /// One of the first frames, the very first ones more often.
    fn frame(self, rng: &mut Rng) -> u64 {
        let n = rng.pick(&[2, 4, 7]);
        self.base + rng.below(n) * FRAME
    }

    /// An argument for `free_frame`.
    fn address(self, rng: &mut Rng) -> u64 {
        let (b, f) = (self.board, self.frame(rng));
        match rng.below(20) {
            0 => f + 8 * (1 + rng.below(511)),
            1 => f + 1,
            2 => self.base - FRAME,
            3 => rng.next_u64(),
            4 => rng.pick(&[0, b.ram_start, b.ram_end, b.ram_end - FRAME]),
            _ => f,
        }
    }

    /// A value to write: often one that can pass for a free-list link.
    fn value(self, rng: &mut Rng) -> u64 {
        match rng.below(4) {
            0 => 0,
            1 | 2 => self.address(rng),
            _ => rng.next_u64(),
        }
    }

    /// An aligned word of the first frames, often a frame's first or last.
    fn word(self, rng: &mut Rng) -> u64 {
        let f = self.frame(rng);
        match rng.below(4) {
            0 | 1 => f,
            2 => f + FRAME - 8,
            _ => f + 8 * rng.below(512),
        }
    }
}

// ----------------------------------------------------------------------
// The compiled code

/// The source file, compiled by rustc into a program that runs sequences.
pub struct Compiled {
    exe: PathBuf,
    board: Board,
}

impl Compiled {
    /// Compile the copy of pt-os's `frame.rs` in `dir` (created if needed).
    pub fn build(dir: &Path, board: Board, ov: Overflow) -> Result<Compiled, String> {
        let root = arm64_validate::model::root();
        let read = |p: &str| std::fs::read_to_string(root.join(p)).map_err(|e| format!("{p}: {e}"));
        let write = |n: &str, s: String| std::fs::write(dir.join(n), s).map_err(|e| format!("{n}: {e}"));
        std::fs::create_dir_all(dir.join("mem")).map_err(|e| e.to_string())?;
        let src = read("rust/tests/ptos-src/src/mem/frame.rs")? + &read("rust/validate/harness/frame_probe.rs")?;
        write("mem/frame.rs", src)?;
        let main = read("rust/validate/harness/frame.rs")?
            .replace("@RAM_START@", &board.ram_start.to_string())
            .replace("@RAM_END@", &board.ram_end.to_string());
        write("main.rs", main)?;
        let flags: &[&str] = match ov {
            Overflow::Panic => &["-Copt-level=0", "-Coverflow-checks=on"],
            Overflow::Wrap => &["-Copt-level=3", "-Coverflow-checks=off"],
        };
        let exe = dir.join("frame");
        let out = Command::new(std::env::var_os("RUSTC").unwrap_or("rustc".into()))
            .args(["--edition=2024", "--cap-lints=allow", "-o"])
            .arg(&exe)
            .args(flags)
            .arg(dir.join("main.rs"))
            .output()
            .map_err(|e| format!("rustc: {e}"))?;
        if !out.status.success() {
            return Err(String::from_utf8_lossy(&out.stderr).into_owned());
        }
        Ok(Compiled { exe, board })
    }

    /// Run each sequence from the initial state: one row per call, `[1]`
    /// for a panic, which ends the sequence.
    pub fn run(&self, seqs: &[Vec<Step>]) -> Result<Vec<Rows>, String> {
        let join = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(" ");
        let mut input = format!("words {}\n", join(&self.board.words()));
        for s in seqs {
            input.push_str("sequence\n");
            for st in s {
                let call = match &st.op {
                    Op::Init(a) => format!("init {}", join(a)),
                    Op::Alloc => "alloc".into(),
                    Op::TryFree(a) => format!("tryFree {a}"),
                    Op::Free(a) => format!("free {a}"),
                    Op::Stats => "stats".into(),
                    Op::Poke(a, v) => format!("poke {a} {v}"),
                };
                input.push_str(&format!("{call}|{}\n", join(&st.look)));
            }
        }
        // Kept to replay a failure by hand.
        std::fs::write(self.exe.with_extension("input"), &input).map_err(|e| e.to_string())?;
        let mut child = Command::new(&self.exe)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("{}: {e}", self.exe.display()))?;
        let mut stdin = child.stdin.take().expect("piped");
        let feed = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        let fed = feed.join().expect("writer thread");
        if !out.status.success() {
            return Err(format!("the compiled code ended with {}", out.status));
        }
        fed.map_err(|e| e.to_string())?;
        let mut all: Vec<Rows> = vec![];
        for line in String::from_utf8(out.stdout).map_err(|e| e.to_string())?.lines() {
            if line == "sequence" {
                all.push(vec![]);
            } else {
                let row = line.split(' ').map(|x| x.parse().map_err(|_| format!("bad line {line}")));
                all.last_mut().ok_or("no sequence")?.push(row.collect::<Result<_, _>>()?);
            }
        }
        if all.len() != seqs.len() { Err("missing sequences".into()) } else { Ok(all) }
    }
}

// ----------------------------------------------------------------------
// The translation

/// `<ns>.Test.run ov ramStart ramEnd words steps`, for a copy of the
/// translation in namespace `ns`.
pub fn run_term(ns: &str, b: Board, ov: Overflow, steps: &[Step]) -> Expr {
    let u = |v: u64| Expr::app(cnst("UInt64.ofNat"), nat(v));
    let nats = |v: &[u64]| list(cnst("Nat"), v.iter().map(|&x| nat(x)).collect());
    let step = |s: &Step| {
        let (name, args) = match &s.op {
            Op::Init(a) => ("init", a.iter().map(|&x| u(x)).collect()),
            Op::Alloc => ("alloc", vec![]),
            Op::TryFree(a) => ("tryFree", vec![u(*a)]),
            Op::Free(a) => ("free", vec![u(*a)]),
            Op::Stats => ("stats", vec![]),
            Op::Poke(a, v) => ("poke", vec![nat(*a), nat(*v)]),
        };
        let op = Expr::apps(cnst(&format!("{ns}.Test.Op.{name}")), args);
        Expr::apps(cnst(&format!("{ns}.Test.Step.mk")), [op, nats(&s.look)])
    };
    let ov = match ov {
        Overflow::Panic => "Rust.Overflow.panic",
        Overflow::Wrap => "Rust.Overflow.wrap",
    };
    let steps = list(cnst(&format!("{ns}.Test.Step")), steps.iter().map(step).collect());
    Expr::apps(cnst(&format!("{ns}.Test.run")), [cnst(ov), u(b.ram_start), u(b.ram_end), nats(&b.words()), steps])
}

/// `<ns>.Test.same (run …) rows : Bool`, for the kernel.
pub fn same_term(ns: &str, b: Board, ov: Overflow, steps: &[Step], rows: &Rows) -> Expr {
    let row = |r: &Vec<u64>| list(cnst("Nat"), r.iter().map(|&x| nat(x)).collect());
    let ty = Expr::app(Expr::cnst(Name::from("List"), vec![Level::zero()]), cnst("Nat"));
    let rows = list(ty, rows.iter().map(row).collect());
    Expr::apps(cnst(&format!("{ns}.Test.same")), [run_term(ns, b, ov, steps), rows])
}

/// Run a sequence on the translation. A last row `[2]` is undefined
/// behaviour.
pub fn evaluate(ev: &Evaluator, ns: &str, b: Board, ov: Overflow, steps: &[Step]) -> Result<Rows, String> {
    let text = |e: eval::EvalError| e.to_string();
    let rows = ev.eval(&run_term(ns, b, ov, steps)).map_err(text)?;
    let mut out = vec![];
    for r in ev.list(&rows).map_err(text)? {
        let mut row = vec![];
        for x in ev.list(&r).map_err(text)? {
            let n = Evaluator::as_nat(&x).ok_or("not a number")?;
            row.push(n.try_into().map_err(|_| "a number over 64 bits")?);
        }
        out.push(row);
    }
    Ok(out)
}

/// The first call on which the two runs differ, described.
pub fn difference(steps: &[Step], compiled: &Rows, translated: &Rows) -> Option<String> {
    if compiled == translated {
        return None;
    }
    let i = (0..).find(|&i| compiled.get(i) != translated.get(i)).expect("they differ");
    Some(format!(
        "call {i} of {:x?}\n  compiled:   {:x?}\n  translated: {:x?}",
        steps.iter().take(i + 1).map(|s| &s.op).collect::<Vec<_>>(),
        compiled.get(i),
        translated.get(i)
    ))
}
