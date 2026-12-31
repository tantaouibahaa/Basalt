//! `src/arch/mmu.rs` against `PtOs.Generated.Mmu`.

use crate::compiled::{Board, Compiled, FRAME, FRAME_RS, MMU_RS, Overflow, Rows, join};
use crate::{board_args, cnst, list, nat, nats, u64_};
use basalt_arm64::cases::Rng;
use kernel::Expr;
use std::path::Path;

/// The first user address, and one past the last.
const USER: std::ops::Range<u64> = 256 << 30..257 << 30;

#[derive(Clone, Debug)]
pub enum Op {
    Init(u64, u64),
    SetAsids([u64; 6]),
    AsidsFree,
    SetTtbr0(u64),
    FlushAsid(u8),
    FlushPage(u8, u64),
    Icache(u64, u64),
    Blocks(u64, u64),
    Consts(u64),
    New(u64),
    Drop(u64),
    Map(u64, u64, bool, bool),
    Unmap(u64, u64),
    Translate(u64, u64),
    Info(u64),
}

/// A call, and the memory words and `BOOT_L2` entries compared after it.
#[derive(Clone, Debug)]
pub struct Step {
    pub op: Op,
    pub look: Vec<u64>,
    pub l2: Vec<u64>,
}

/// Calls from the initial state, with a value of `CTR_EL0`.
#[derive(Clone, Debug)]
pub struct Sequence {
    pub ctr: u64,
    pub steps: Vec<Step>,
}

/// Where the program has `BOOT_L1`, `BOOT_L2` and `BOOT_L3`.
#[derive(Clone, Copy, Debug)]
pub struct Tables([u64; 3]);

/// Calls that use no address space: cheap, so there can be many.
pub fn small_sequence(rng: &mut Rng, b: Board, ov: Overflow) -> Sequence {
    let ops = (0..1 + rng.below(4)).map(|_| plain(rng, ov)).collect();
    finish(rng, b, ops)
}

/// Calls on up to three address spaces, in a pool of few frames. A new
/// address space writes 512 entries, and dropping one reads as many.
pub fn space_sequence(rng: &mut Rng, b: Board, ov: Overflow) -> Sequence {
    let frames = rng.pick(&[1, 2, 3, 4, 5, 7, 9, 12]);
    let mut ops = vec![Op::Init(b.pool(), b.pool() + frames * FRAME)];
    if rng.chance(1, 3) {
        ops.push(asids(rng));
    }
    ops.push(Op::New(0));
    // Few addresses, so that pages are mapped twice and unmapped.
    let vas: Vec<u64> = (0..3).map(|_| page(rng)).collect();
    let va = |rng: &mut Rng| match rng.below(12) {
        0 => rng.pick(&[0, USER.start - FRAME, USER.end, USER.end - 1, u64::MAX, u64::MAX - FRAME + 1]),
        1 => rng.next_u64(),
        2 => rng.pick(&vas) + 1 + rng.below(FRAME - 1),
        3 => page(rng),
        _ => rng.pick(&vas),
    };
    let (mut news, mut drops) = (1, 0);
    for _ in 0..4 + rng.below(12) {
        let k = rng.pick(&[0, 0, 0, 0, 1, 2]);
        ops.push(match rng.below(100) {
            0..42 => {
                let (w, x) = rng.pick(&[(false, false), (true, false), (false, true), (true, false), (true, true)]);
                Op::Map(k, va(rng), w, x)
            }
            42..60 => Op::Unmap(k, va(rng)),
            60..78 => Op::Translate(k, va(rng)),
            78..84 => Op::Info(k),
            84..90 if news < 3 => {
                news += 1;
                Op::New(rng.below(3))
            }
            90..94 if drops < 2 => {
                drops += 1;
                Op::Drop(k)
            }
            94..96 => asids(rng),
            _ => plain(rng, ov),
        });
    }
    if rng.chance(2, 3) {
        ops.extend([Op::Drop(0), Op::AsidsFree]);
    }
    if rng.chance(1, 4) {
        ops.push(Op::New(0));
    }
    finish(rng, b, ops)
}

/// Calls that together reach every branch of the address-space code, the
/// expensive ones last.
pub fn directed(b: Board) -> Vec<Sequence> {
    use Op::*;
    let pool = |frames: u64| Init(b.pool(), b.pool() + frames * FRAME);
    let va = |l2: u64, l3: u64| USER.start + (l2 << 21) + (l3 << 12);
    let full = [u64::MAX; 4];
    let asids = |used: [u64; 4], free, next| SetAsids([used[0], used[1], used[2], used[3], free, next]);
    let scripts = vec![
        // No frame for the level-1 table, for the level-2 table; no ASID.
        vec![pool(0), New(0), AsidsFree],
        vec![pool(1), New(0), New(0), AsidsFree],
        vec![pool(4), asids(full, 0, 7), New(0)],
        vec![pool(4), asids(full, 3, 7), New(0)],
        // The search for an ASID wraps around, and skips 0.
        vec![pool(3), asids([!2, !0, !0, !0], 1, 200), New(0), Info(0), Map(0, va(0, 1), true, false), Translate(0, va(0, 1))],
        vec![pool(3), asids([!0, !0, !0, !(1 << 63)], 1, 256), New(0), Info(0)],
        // No frame for the level-3 table.
        vec![pool(2), New(0), Map(0, va(0, 1), true, false), Info(0)],
        // Every result of `map`, `unmap` and `translate`.
        vec![
            pool(9),
            New(0),
            Map(0, va(1, 1), true, true),
            Map(0, va(1, 1) + 8, true, true),
            Map(0, va(1, 1) + 8, true, false),
            Map(0, USER.start - FRAME, true, false),
            Map(0, USER.end, true, false),
            Translate(0, va(1, 1)),
            Unmap(0, va(1, 1)),
            Map(0, va(1, 1), true, false),
            Map(0, va(1, 1), false, true),
            Map(0, va(1, 511), false, true),
            Map(0, va(1, 0), false, false),
            Info(0),
            Translate(0, va(1, 1) + 5),
            Translate(0, va(1, 511) + 4095),
            Translate(0, va(1, 0)),
            Translate(0, va(1, 2)),
            Translate(0, USER.end),
            Unmap(0, va(1, 511) + 77),
            Unmap(0, va(1, 511)),
            Unmap(0, USER.start - 1),
            Map(0, va(511, 511), true, false),
            Info(0),
        ],
        // The ASID is no longer marked used: `debug_assert!` in `drop`.
        vec![pool(3), New(0), asids([1, 0, 0, 0], 254, 2), Drop(0)],
        // `drop` returns the pages at both ends of both tables.
        vec![
            pool(9),
            New(0),
            Map(0, va(0, 0), true, false),
            Map(0, va(0, 511), true, false),
            Map(0, va(511, 0), true, false),
            Map(0, va(511, 511), true, false),
            Drop(0),
            AsidsFree,
        ],
    ];
    let mut rng = Rng::new(1);
    scripts.into_iter().map(|ops| finish(&mut rng, b, ops)).collect()
}

fn finish(rng: &mut Rng, b: Board, ops: Vec<Op>) -> Sequence {
    // Entries that calls write, their neighbours, and some others.
    let entry = |rng: &mut Rng| match rng.below(3) {
        0 => rng.below(512),
        _ => rng.pick(&[0, 1, 2, 255, 256, 257, 510, 511]),
    };
    let mut steps: Vec<Step> = ops
        .into_iter()
        .map(|op| {
            let look = (0..5).map(|_| b.pool() + rng.below(9) * FRAME + 8 * entry(rng)).collect();
            let l2 = match op {
                Op::Blocks(s, e) => {
                    let (s, e) = ((s >> 21) & 511, (e >> 21) & 511);
                    vec![s.saturating_sub(1), s, e.saturating_sub(1), e]
                }
                _ => vec![],
            };
            Step { op, look, l2 }
        })
        .collect();
    let look = (0..12).flat_map(|k| [0, 1, 255, 256, 511].map(|e| b.pool() + k * FRAME + 8 * e)).collect();
    steps.push(Step { op: Op::AsidsFree, look, l2: vec![] });
    // `sync_icache` uses `DminLine`, bits 19 to 16.
    Sequence { ctr: rng.next_u64(), steps }
}

/// A page of the user window, often the first or last of a table.
fn page(rng: &mut Rng) -> u64 {
    let i = |rng: &mut Rng| if rng.chance(1, 4) { rng.below(512) } else { rng.pick(&[0, 1, 511]) };
    USER.start + (i(rng) << 21) + (i(rng) << 12)
}

/// The ASID allocator nearly or fully used, or in a state it never reaches
/// by itself.
fn asids(rng: &mut Rng) -> Op {
    let mut used = [u64::MAX; 4];
    let n = rng.pick(&[0, 1, 1, 2]);
    for _ in 0..n {
        used[rng.below(4) as usize] &= !(1 << rng.below(64));
    }
    if rng.chance(1, 5) {
        used = [rng.next_u64(), rng.next_u64(), 0, u64::MAX];
    }
    let free = if rng.chance(1, 5) { rng.pick(&[1, u64::MAX]) } else { n };
    let next = if rng.chance(1, 12) { u64::MAX - rng.below(300) } else { rng.below(257) };
    Op::SetAsids([used[0], used[1], used[2], used[3], free, next])
}

fn plain(rng: &mut Rng, ov: Overflow) -> Op {
    match rng.below(20) {
        0..2 => Op::AsidsFree,
        2..4 => Op::SetTtbr0(rng.val64()),
        4..6 => Op::FlushAsid(rng.next_u64() as u8),
        6..9 => Op::FlushPage(rng.next_u64() as u8, if rng.bool() { page(rng) } else { rng.val64() }),
        9..14 => {
            let start = match rng.below(4) {
                0 => u64::MAX - rng.below(300),
                1 => rng.next_u64(),
                _ => (rng.next_u64() >> 16) & !63,
            };
            let len = if start > u64::MAX - 300 { rng.next_u64() } else { rng.below(200) };
            Op::Icache(start, len)
        }
        14..18 => {
            // Its safety condition: the range is in the first GiB. With
            // `debug_assert!` on, anything else panics.
            let s = rng.below(513);
            let e = if rng.chance(1, 4) { 512 } else { (s + rng.below(8)).min(512) };
            let (s, e) = ((s.max(e.saturating_sub(8))) << 21, e << 21);
            match rng.below(8) {
                0 => Op::Blocks(s | 1 << rng.below(21), e),
                1 if ov == Overflow::Panic => Op::Blocks(s, e + (1 << rng.below(22))),
                2 => Op::Blocks(e, s),
                _ => Op::Blocks(s, e),
            }
        }
        _ => Op::Consts(rng.val64()),
    }
}

pub fn build(dir: &Path, b: Board, ov: Overflow) -> Result<Compiled, String> {
    Compiled::build(dir, "mmu", &[FRAME_RS, MMU_RS], b, ov)
}

/// Run each sequence on the compiled code, from the initial state.
pub fn run(exe: &Compiled, b: Board, seqs: &[Sequence]) -> Result<(Tables, Vec<Rows>), String> {
    let mut input = format!("words {}\n", join(&b.words()));
    for s in seqs {
        input.push_str(&format!("sequence {}\n", s.ctr));
        for st in &s.steps {
            let call = match &st.op {
                Op::Init(k, e) => format!("init {k} {e}"),
                Op::SetAsids(a) => format!("setAsids {}", join(a)),
                Op::AsidsFree => "asidsFree".into(),
                Op::SetTtbr0(v) => format!("setTtbr0 {v}"),
                Op::FlushAsid(a) => format!("flushAsid {a}"),
                Op::FlushPage(a, va) => format!("flushPage {a} {va}"),
                Op::Icache(s, l) => format!("icache {s} {l}"),
                Op::Blocks(s, e) => format!("blocks {s} {e}"),
                Op::Consts(a) => format!("consts {a}"),
                Op::New(k) => format!("new {k}"),
                Op::Drop(k) => format!("drop {k}"),
                Op::Map(k, va, w, x) => format!("map {k} {va} {} {}", *w as u8, *x as u8),
                Op::Unmap(k, va) => format!("unmap {k} {va}"),
                Op::Translate(k, va) => format!("translate {k} {va}"),
                Op::Info(k) => format!("info {k}"),
            };
            input.push_str(&format!("{call}|{}|{}\n", join(&st.look), join(&st.l2)));
        }
    }
    let (head, rows) = exe.run(input)?;
    let t: Option<Vec<u64>> =
        head.first().and_then(|l| l.strip_prefix("tables "))
            .and_then(|l| l.split(' ').map(|x| x.parse().ok()).collect());
    let t = t.and_then(|t| t.try_into().ok()).ok_or("the harness did not print its tables")?;
    Ok((Tables(t), rows))
}

/// `<ns>.Test.run …` for a copy of the translation in namespace `ns`.
pub fn run_term(ns: &str, b: Board, ov: Overflow, t: Tables, s: &Sequence) -> Expr {
    let u8_ = |v: u8| Expr::app(cnst("UInt8.ofNat"), nat(v as u64));
    let bool_ = |v: bool| cnst(if v { "Bool.true" } else { "Bool.false" });
    let step = |s: &Step| {
        let (name, args) = match &s.op {
            Op::Init(k, e) => ("init", vec![u64_(*k), u64_(*e)]),
            Op::SetAsids(a) => ("setAsids", a.iter().map(|&x| u64_(x)).collect()),
            Op::AsidsFree => ("asidsFree", vec![]),
            Op::SetTtbr0(v) => ("setTtbr0", vec![u64_(*v)]),
            Op::FlushAsid(a) => ("flushAsid", vec![u8_(*a)]),
            Op::FlushPage(a, va) => ("flushPage", vec![u8_(*a), u64_(*va)]),
            Op::Icache(s, l) => ("icache", vec![u64_(*s), u64_(*l)]),
            Op::Blocks(s, e) => ("blocks", vec![u64_(*s), u64_(*e)]),
            Op::Consts(a) => ("consts", vec![u64_(*a)]),
            Op::New(k) => ("new", vec![nat(*k)]),
            Op::Drop(k) => ("drop", vec![nat(*k)]),
            Op::Map(k, va, w, x) => ("map", vec![nat(*k), u64_(*va), bool_(*w), bool_(*x)]),
            Op::Unmap(k, va) => ("unmap", vec![nat(*k), u64_(*va)]),
            Op::Translate(k, va) => ("translate", vec![nat(*k), u64_(*va)]),
            Op::Info(k) => ("info", vec![nat(*k)]),
        };
        let op = Expr::apps(cnst(&format!("{ns}.Test.Op.{name}")), args);
        Expr::apps(cnst(&format!("{ns}.Test.Step.mk")), [op, nats(&s.look), nats(&s.l2)])
    };
    let steps = list(cnst(&format!("{ns}.Test.Step")), s.steps.iter().map(step).collect());
    let args = board_args(b, ov)
        .into_iter()
        .chain(t.0.map(u64_))
        .chain([u64_(s.ctr), nat(b.pool()), nats(&b.words()), steps]);
    Expr::apps(cnst(&format!("{ns}.Test.run")), args)
}
