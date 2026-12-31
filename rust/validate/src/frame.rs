//! `src/mem/frame.rs` against `PtOs.Generated.Frame`.

use crate::compiled::{Board, Compiled, FRAME, FRAME_RS, Overflow, Rows, join};
use crate::{board_args, cnst, list, nat, nats, u64_};
use basalt_arm64::cases::Rng;
use kernel::Expr;
use std::path::Path;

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

pub fn build(dir: &Path, b: Board, ov: Overflow) -> Result<Compiled, String> {
    Compiled::build(dir, "frame", &[FRAME_RS], b, ov)
}

/// Run each sequence on the compiled code, from the initial state.
pub fn run(exe: &Compiled, b: Board, seqs: &[Vec<Step>]) -> Result<Vec<Rows>, String> {
    let mut input = format!("words {}\n", join(&b.words()));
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
    Ok(exe.run(input)?.1)
}

/// `<ns>.Test.run ov ramStart ramEnd words steps`, for a copy of the
/// translation in namespace `ns`.
pub fn run_term(ns: &str, b: Board, ov: Overflow, steps: &[Step]) -> Expr {
    let step = |s: &Step| {
        let (name, args) = match &s.op {
            Op::Init(a) => ("init", a.iter().map(|&x| u64_(x)).collect()),
            Op::Alloc => ("alloc", vec![]),
            Op::TryFree(a) => ("tryFree", vec![u64_(*a)]),
            Op::Free(a) => ("free", vec![u64_(*a)]),
            Op::Stats => ("stats", vec![]),
            Op::Poke(a, v) => ("poke", vec![nat(*a), nat(*v)]),
        };
        let op = Expr::apps(cnst(&format!("{ns}.Test.Op.{name}")), args);
        Expr::apps(cnst(&format!("{ns}.Test.Step.mk")), [op, nats(&s.look)])
    };
    let steps = list(cnst(&format!("{ns}.Test.Step")), steps.iter().map(step).collect());
    let args = board_args(b, ov).into_iter().chain([nats(&b.words()), steps]);
    Expr::apps(cnst(&format!("{ns}.Test.run")), args)
}
