//! The full validation run ("the model matches QEMU on 10^5 random
//! instruction executions per opcode"); VECTORS.md §10.
//!
//! For every opcode of the inventory (`basalt_arm64::opcodes`), `per_opcode`
//! vectors are drawn from the generator classes that produce it, recorded
//! under QEMU and checked against the Lean model by the fast path. A vector
//! counts for the opcode of its last instruction. Each class's cases come
//! from its seeded stream (`basalt_arm64::suite`); a case is kept if its
//! opcode still needs vectors from that class, so the run is a
//! deterministic function of the seed and the per-opcode target.
//!
//! Alongside, every instruction word is decoded by the Lean decoder
//! (evaluated) and compared with the inventory's classifier; a sample of
//! vectors is also checked by the kernel path (the term type-checked and
//! reduced by the kernel), which must give the same verdict; and the same
//! sample, with one expected register value changed, must be rejected
//! (a negative control).

use crate::{check, term};
use basalt_arm64::opcodes::{self, Opcode};
use basalt_arm64::suite::{self, AnyCase, Stream};
use basalt_arm64::vectors::{Item, VecFile, Vector};
use eval::Evaluator;
use kernel::Environment;
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, mpsc};
use std::time::{Duration, Instant};

/// Cases per batch (one QEMU process).
pub const BATCH: usize = 1024;

/// Settings of a run.
#[derive(Clone, Debug)]
pub struct Config {
    pub seed: u64,
    /// Vectors per opcode.
    pub per_opcode: usize,
    pub threads: usize,
    /// Restrict the run to these classes (all if empty).
    pub classes: Vec<String>,
    /// Kernel cross-check and negative control: every `kernel_every`-th
    /// vector of a batch, and the first `kernel_first` of every opcode.
    pub kernel_every: usize,
    pub kernel_first: u64,
    /// Cases drawn per class to see which opcodes it produces.
    pub sample_draws: usize,
    /// Most cases drawn from one class.
    pub max_draws: u64,
    /// Mismatching vectors kept per opcode.
    pub keep_mismatches: usize,
    /// If set, the report so far is rendered to this file every few
    /// minutes, so that a run that dies leaves its partial results.
    pub snapshot: Option<std::path::PathBuf>,
    /// If set, the state of the run is written to this file after every
    /// class (once all of its vectors are checked), and a run started with
    /// `resume` continues from it.
    pub checkpoint: Option<std::path::PathBuf>,
    pub resume: bool,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            seed: 1,
            per_opcode: 100_000,
            threads: std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).saturating_sub(1).max(1),
            classes: vec![],
            kernel_every: 1024,
            kernel_first: 4,
            sample_draws: 20_000,
            max_draws: 60_000_000,
            keep_mismatches: 50,
            snapshot: None,
            checkpoint: None,
            resume: false,
        }
    }
}

/// Per-opcode results.
#[derive(Clone, Debug, Default)]
pub struct OpStats {
    pub vectors: u64,
    pub agree: u64,
    pub disagree: u64,
    pub error: u64,
    /// Cases the harness could not turn into a vector (counted in
    /// `vectors`, never checked).
    pub harness: u64,
    /// Evaluation time (fast path), summed over threads.
    pub eval: Duration,
    pub kernel_checked: u64,
    /// Kernel verdicts that differ from the fast path's.
    pub kernel_differs: u64,
    pub controls: u64,
    /// Negative controls the model wrongly accepted.
    pub controls_accepted: u64,
    pub by_class: BTreeMap<String, u64>,
}

/// A vector the model disagreed with (or could not evaluate).
#[derive(Clone, Debug)]
pub struct Mismatch {
    pub class: String,
    pub opcode: &'static str,
    pub vector: Vector,
    pub detail: String,
}

/// Results of a run.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub ops: BTreeMap<&'static str, OpStats>,
    pub mismatches: Vec<Mismatch>,
    /// Words where the classifier and the Lean decoder disagree.
    pub decode_mismatches: Vec<(u32, String, String)>,
    pub words_decoded: u64,
    /// (class, opcode, message) of cases without a vector.
    pub harness_errors: Vec<(String, &'static str, String)>,
    pub classes: BTreeMap<String, ClassStats>,
    pub wall: Duration,
    pub qemu: Duration,
    pub shortfall: Vec<(&'static str, u64)>,
    /// Classes taken from a checkpoint (a resumed run).
    pub resumed: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct ClassStats {
    pub drawn: u64,
    pub kept: u64,
}

impl Report {
    pub fn total_vectors(&self) -> u64 {
        self.ops.values().map(|s| s.vectors).sum()
    }
    pub fn ok(&self) -> bool {
        self.mismatches.is_empty()
            && self.decode_mismatches.is_empty()
            && self.harness_errors.is_empty()
            && self.shortfall.is_empty()
            && self.ops.values().all(|s| {
                s.kernel_differs == 0 && s.controls_accepted == 0 && s.error == 0 && s.disagree == 0 && s.harness == 0
            })
    }
}

struct Batch {
    class: &'static str,
    first: usize,
    cases: Vec<AnyCase>,
}

/// The Lean decoder's verdict on a word: `FpPair` if `decodeFpPair`
/// accepts it, `SimdOp.<ctor>` if `decodeSimd` does, else the constructor
/// of `decode`.
pub fn lean_ctor(ev: &Evaluator, w: u32) -> Result<String, String> {
    let fp = ev.eval(&term::decode_fp_term(w)).map_err(|e| e.to_string())?;
    let name = ev.ctor_name(&fp).ok_or("decodeFpPair: not a constructor")?;
    if name.to_string() == "Option.some" {
        return Ok("FpPair".into());
    }
    let sd = ev.eval(&term::decode_simd_ctor_term(w)).map_err(|e| e.to_string())?;
    let name = ev.ctor_name(&sd).ok_or("decodeSimd: not a constructor")?;
    if name.to_string() == "Option.some" {
        let op = ev.eval(&term::simd_op_term(w)).map_err(|e| e.to_string())?;
        let name = ev.ctor_name(&op).ok_or("decodeSimd: not a constructor")?;
        let s = name.to_string();
        return Ok(s.strip_prefix("Arm64.").unwrap_or(&s).to_string());
    }
    let d = ev.eval(&term::decode_term(w)).map_err(|e| e.to_string())?;
    let name = ev.ctor_name(&d).ok_or("decode: not a constructor")?;
    let s = name.to_string();
    Ok(s.strip_prefix("Arm64.Instr.").unwrap_or(&s).to_string())
}

/// The vector with the expected value of one general register changed:
/// the model must reject it. `None` if every register is unchecked.
pub fn negative_control(v: &Vector, reserved: &[String]) -> Option<Vector> {
    let post = v.post_state(reserved);
    let n = (0..31).find(|&n| post.x[n].is_some() && !v.unchecked.iter().any(|(i, _)| *i == format!("X{n}")))?;
    let bad = post.x[n]? ^ 1;
    let mut m = v.clone();
    m.post.retain(|i| !matches!(i, Item::X(r, _) if *r as usize == n));
    m.post.push(Item::X(n as u8, bad));
    m.canonicalize();
    Some(m)
}

struct Shared<'a> {
    cfg: &'a Config,
    env: &'a Environment,
    kernel_seen: HashMap<&'static str, AtomicU64>,
    report: Mutex<Report>,
    qemu_ns: AtomicU64,
    done: AtomicU64,
}

fn worker(sh: &Shared, rx: &Mutex<mpsc::Receiver<Batch>>) {
    let ev = Evaluator::new(sh.env).expect("evaluator");
    let reserved = basalt_arm64::record::int_reserved();
    let mut decoded: HashMap<u32, String> = HashMap::new();
    let mut ops: BTreeMap<&'static str, OpStats> = BTreeMap::new();
    let mut mismatches: Vec<Mismatch> = vec![];
    let mut kept: HashMap<&'static str, usize> = HashMap::new();
    let mut decode_bad: Vec<(u32, String, String)> = vec![];
    let mut words = 0u64;
    let mut harness_errors: Vec<(String, &'static str, String)> = vec![];
    loop {
        let batch = match rx.lock().unwrap().recv() {
            Ok(b) => b,
            Err(_) => break,
        };
        let t = Instant::now();
        // A failed QEMU run (assembling, linking or running the batch; not
        // a single case) is usually the machine, e.g. a full disk: it is
        // retried for up to half an hour, and then every case of the
        // batch is a harness error.
        let mut tries = 0;
        let mut slept = Duration::ZERO;
        let outcomes = loop {
            match suite::record_each(batch.class, &batch.cases, batch.first) {
                Ok(o) => break o,
                Err(e) if tries < 60 => {
                    tries += 1;
                    if tries == 1 || tries % 10 == 0 {
                        use std::io::Write as _;
                        let _ = writeln!(std::io::stderr(), "QEMU run of a {} batch failed ({tries}), retrying: {e}", batch.class);
                    }
                    std::thread::sleep(Duration::from_secs(30));
                    slept += Duration::from_secs(30);
                }
                Err(e) => break batch.cases.iter().map(|_| Err(format!("QEMU run failed: {e}"))).collect(),
            }
        };
        sh.qemu_ns.fetch_add(t.elapsed().saturating_sub(slept).as_nanos() as u64, Ordering::Relaxed);
        let mut vectors = Vec::with_capacity(outcomes.len());
        for (c, o) in batch.cases.iter().zip(outcomes) {
            match o {
                Ok(v) => vectors.push(v),
                Err(e) => {
                    let op = opcodes::classify(c.last_word()).name;
                    let st = ops.entry(op).or_default();
                    st.vectors += 1;
                    st.harness += 1;
                    if harness_errors.len() < 200 {
                        harness_errors.push((batch.class.to_string(), op, e));
                    }
                }
            }
        }
        for (k, v) in vectors.iter().enumerate() {
            for (w, _) in &v.insns {
                if decoded.contains_key(w) {
                    continue;
                }
                words += 1;
                let ours = opcodes::classify(*w).ctor;
                let lean = lean_ctor(&ev, *w).unwrap_or_else(|e| format!("error: {e}"));
                if lean != ours {
                    decode_bad.push((*w, ours.to_string(), lean.clone()));
                }
                decoded.insert(*w, lean);
            }
            let op: Opcode = opcodes::classify(v.insns.last().map(|i| i.0).unwrap_or(0));
            let st = ops.entry(op.name).or_default();
            st.vectors += 1;
            *st.by_class.entry(batch.class.to_string()).or_default() += 1;
            let t = Instant::now();
            let verdict = check::fast_verdict(&ev, v, &reserved);
            st.eval += t.elapsed();
            let detail = match &verdict {
                check::Verdict::Agree => {
                    st.agree += 1;
                    None
                }
                check::Verdict::Disagree => {
                    st.disagree += 1;
                    Some(match check::diffs(&ev, v, &reserved) {
                        Ok(d) => format!("differs at {}", d.join(", ")),
                        Err(e) => format!("differs ({e})"),
                    })
                }
                check::Verdict::Error(e) => {
                    st.error += 1;
                    Some(format!("error: {e}"))
                }
            };
            if let Some(detail) = detail {
                let n = kept.entry(op.name).or_default();
                if *n < sh.cfg.keep_mismatches {
                    *n += 1;
                    mismatches.push(Mismatch { class: batch.class.into(), opcode: op.name, vector: v.clone(), detail });
                }
            }
            let seen = sh.kernel_seen.get(op.name).map(|c| c.fetch_add(1, Ordering::Relaxed)).unwrap_or(u64::MAX);
            if k % sh.cfg.kernel_every == 0 || seen < sh.cfg.kernel_first {
                st.kernel_checked += 1;
                if check::kernel_verdict(sh.env, v, &reserved) != verdict {
                    st.kernel_differs += 1;
                    mismatches.push(Mismatch {
                        class: batch.class.into(),
                        opcode: op.name,
                        vector: v.clone(),
                        detail: format!("kernel and fast path differ (fast: {verdict:?})"),
                    });
                }
                if let Some(m) = negative_control(v, &reserved) {
                    st.controls += 1;
                    if check::fast_verdict(&ev, &m, &reserved) != check::Verdict::Disagree {
                        st.controls_accepted += 1;
                        mismatches.push(Mismatch {
                            class: batch.class.into(),
                            opcode: op.name,
                            vector: m,
                            detail: "negative control accepted".into(),
                        });
                    }
                }
            }
        }
        // Merge into the shared report after every batch, so that a
        // snapshot (and a run that dies) has everything checked so far.
        merge(
            &mut sh.report.lock().unwrap(),
            std::mem::take(&mut ops),
            std::mem::take(&mut mismatches),
            std::mem::take(&mut decode_bad),
            std::mem::take(&mut harness_errors),
            std::mem::take(&mut words),
        );
        sh.done.fetch_add(batch.cases.len() as u64, Ordering::Relaxed);
    }
}

fn merge(
    r: &mut Report,
    ops: BTreeMap<&'static str, OpStats>,
    mismatches: Vec<Mismatch>,
    decode_bad: Vec<(u32, String, String)>,
    harness_errors: Vec<(String, &'static str, String)>,
    words: u64,
) {
    for (name, s) in ops {
        let t = r.ops.entry(name).or_default();
        t.vectors += s.vectors;
        t.agree += s.agree;
        t.disagree += s.disagree;
        t.error += s.error;
        t.harness += s.harness;
        t.eval += s.eval;
        t.kernel_checked += s.kernel_checked;
        t.kernel_differs += s.kernel_differs;
        t.controls += s.controls;
        t.controls_accepted += s.controls_accepted;
        for (c, n) in s.by_class {
            *t.by_class.entry(c).or_default() += n;
        }
    }
    r.mismatches.extend(mismatches);
    r.decode_mismatches.extend(decode_bad);
    if r.harness_errors.len() < 1000 {
        r.harness_errors.extend(harness_errors);
    }
    r.words_decoded += words;
}

/// Opcode counts of `draws` cases of `class` (from a stream separate from
/// the run's).
fn sample(class: &str, seed: u64, draws: usize) -> BTreeMap<&'static str, u64> {
    let mut s = Stream::new(class, seed ^ 0x5341_4d50_4c45).expect("class");
    let mut out = BTreeMap::new();
    for _ in 0..draws {
        *out.entry(opcodes::classify(s.next_case().last_word()).name).or_default() += 1;
    }
    out
}

/// The state of a run after its first `done` classes: what every later
/// class needs to draw the same cases as an uninterrupted run, and the
/// results so far. Only counts are kept, so a run with mismatches, harness
/// errors or decoder disagreements is not checkpointed (it fails anyway and
/// must be rerun to keep its vectors).
struct Checkpoint {
    done: usize,
    needed: BTreeMap<&'static str, u64>,
    class_stats: BTreeMap<String, ClassStats>,
    report: Report,
}

fn op_name(name: &str) -> Result<&'static str, String> {
    opcodes::ALL.iter().find(|o| o.name == name).map(|o| o.name).ok_or_else(|| format!("unknown opcode {name}"))
}

fn write_checkpoint(path: &std::path::Path, cfg: &Config, c: &Checkpoint) -> std::io::Result<()> {
    use std::fmt::Write as _;
    let mut s = String::new();
    let _ = writeln!(s, "seed\t{}\nper_opcode\t{}\nclasses\t{}", cfg.seed, cfg.per_opcode, cfg.classes.join(","));
    let r = &c.report;
    let _ = writeln!(s, "done\t{}\nwall\t{}\nqemu\t{}\nwords\t{}", c.done, r.wall.as_nanos(), r.qemu.as_nanos(), r.words_decoded);
    for (op, n) in &c.needed {
        let _ = writeln!(s, "needed\t{op}\t{n}");
    }
    for (cl, st) in &c.class_stats {
        let _ = writeln!(s, "class\t{cl}\t{}\t{}", st.drawn, st.kept);
    }
    for (op, t) in &r.ops {
        let by: Vec<String> = t.by_class.iter().map(|(c, n)| format!("{c}={n}")).collect();
        let _ = writeln!(
            s,
            "op\t{op}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            t.vectors,
            t.agree,
            t.disagree,
            t.error,
            t.harness,
            t.eval.as_nanos(),
            t.kernel_checked,
            t.kernel_differs,
            t.controls,
            t.controls_accepted,
            by.join(",")
        );
    }
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, s)?;
    std::fs::rename(&tmp, path)
}

fn read_checkpoint(path: &std::path::Path, cfg: &Config) -> Result<Checkpoint, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut c = Checkpoint { done: 0, needed: BTreeMap::new(), class_stats: BTreeMap::new(), report: Report::default() };
    let num = |x: &str| x.parse::<u64>().map_err(|e| format!("checkpoint: {x}: {e}"));
    let nanos = |x: &str| x.parse::<u128>().map(|n| Duration::from_nanos(n as u64)).map_err(|e| format!("checkpoint: {x}: {e}"));
    for line in text.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        match f.as_slice() {
            ["seed", v] => {
                if num(v)? != cfg.seed {
                    return Err("checkpoint is for another seed".into());
                }
            }
            ["per_opcode", v] => {
                if num(v)? != cfg.per_opcode as u64 {
                    return Err("checkpoint is for another per-opcode target".into());
                }
            }
            ["classes", v] => {
                if *v != cfg.classes.join(",") {
                    return Err("checkpoint is for other classes".into());
                }
            }
            ["done", v] => c.done = num(v)? as usize,
            ["wall", v] => c.report.wall = nanos(v)?,
            ["qemu", v] => c.report.qemu = nanos(v)?,
            ["words", v] => c.report.words_decoded = num(v)?,
            ["needed", op, n] => {
                c.needed.insert(op_name(op)?, num(n)?);
            }
            ["class", cl, d, k] => {
                c.class_stats.insert(cl.to_string(), ClassStats { drawn: num(d)?, kept: num(k)? });
            }
            ["op", op, v, a, d, e, h, ev, kc, kd, co, ca, by] => {
                let mut t = OpStats {
                    vectors: num(v)?,
                    agree: num(a)?,
                    disagree: num(d)?,
                    error: num(e)?,
                    harness: num(h)?,
                    eval: nanos(ev)?,
                    kernel_checked: num(kc)?,
                    kernel_differs: num(kd)?,
                    controls: num(co)?,
                    controls_accepted: num(ca)?,
                    by_class: BTreeMap::new(),
                };
                for p in by.split(',').filter(|p| !p.is_empty()) {
                    let (cl, n) = p.split_once('=').ok_or("checkpoint: bad class count")?;
                    t.by_class.insert(cl.to_string(), num(n)?);
                }
                c.report.ops.insert(op_name(op)?, t);
            }
            _ => return Err(format!("checkpoint: bad line {line:?}")),
        }
    }
    Ok(c)
}

/// Run the full validation. `progress` gets a line now and then.
pub fn run(env: &Environment, cfg: &Config, progress: &(dyn Fn(String) + Sync)) -> Result<Report, String> {
    let start = Instant::now();
    let classes: Vec<&'static str> =
        suite::classes().into_iter().filter(|c| cfg.classes.is_empty() || cfg.classes.iter().any(|x| x == c)).collect();
    // Which classes produce which opcodes, and how often (per draw).
    let mut producers: BTreeMap<&'static str, Vec<(&'static str, f64)>> = BTreeMap::new();
    for &c in &classes {
        for (op, n) in sample(c, cfg.seed, cfg.sample_draws) {
            if n >= 2 {
                producers.entry(op).or_default().push((c, n as f64 / cfg.sample_draws as f64));
            }
        }
    }
    let mut needed: BTreeMap<&'static str, u64> = producers.keys().map(|op| (*op, cfg.per_opcode as u64)).collect();
    let mut class_stats: BTreeMap<String, ClassStats> = BTreeMap::new();
    let mut report = Report::default();
    let mut first_class = 0;
    if let Some(path) = cfg.checkpoint.as_ref().filter(|p| cfg.resume && p.exists()) {
        let c = read_checkpoint(path, cfg)?;
        progress(format!("resuming after {} of {} classes", c.done, classes.len()));
        needed = c.needed;
        class_stats = c.class_stats;
        report = c.report;
        report.resumed = classes[..c.done].iter().map(|c| c.to_string()).collect();
        first_class = c.done;
    }
    let (prior_wall, prior_qemu) = (report.wall, report.qemu);
    let sh = Shared {
        cfg,
        env,
        kernel_seen: opcodes::ALL
            .iter()
            .map(|o| (o.name, AtomicU64::new(report.ops.get(o.name).map(|t| t.vectors).unwrap_or(0))))
            .collect(),
        report: Mutex::new(report),
        qemu_ns: AtomicU64::new(0),
        done: AtomicU64::new(0),
    };
    let target: u64 = needed.values().sum();
    let (tx, rx) = mpsc::sync_channel::<Batch>(cfg.threads * 2);
    let rx = Mutex::new(rx);
    let finished = std::sync::atomic::AtomicBool::new(false);
    let mut panicked = 0usize;
    std::thread::scope(|s| {
        if let Some(path) = &cfg.snapshot {
            let (sh, finished) = (&sh, &finished);
            s.spawn(move || {
                let mut last = Instant::now();
                while !finished.load(Ordering::Relaxed) {
                    std::thread::sleep(Duration::from_millis(500));
                    if last.elapsed() < Duration::from_secs(300) {
                        continue;
                    }
                    last = Instant::now();
                    let mut r = sh.report.lock().unwrap().clone();
                    r.wall = prior_wall + start.elapsed();
                    r.qemu = prior_qemu + Duration::from_nanos(sh.qemu_ns.load(Ordering::Relaxed));
                    let text = format!(
                        "PARTIAL: {} of {target} vectors checked\n\n{}",
                        sh.done.load(Ordering::Relaxed),
                        render(&r, cfg)
                    );
                    let _ = std::fs::write(path, text);
                }
            });
        }
        let mut handles = vec![];
        for _ in 0..cfg.threads {
            let (sh, rx) = (&sh, &rx);
            handles.push(
                std::thread::Builder::new()
                    .stack_size(512 << 20)
                    .spawn_scoped(s, move || worker(sh, rx))
                    .expect("spawn worker"),
            );
        }
        let mut last = Instant::now();
        let mut sent = 0u64;
        for (ci, &class) in classes.iter().enumerate().skip(first_class) {
            // This class's share of what is still needed, in proportion to
            // how often it produces the opcode among the classes left.
            let mut quota: BTreeMap<&'static str, u64> = BTreeMap::new();
            for (op, ps) in &producers {
                let Some(&(_, w)) = ps.iter().find(|(c, _)| *c == class) else { continue };
                let left: f64 = ps.iter().filter(|(c, _)| classes[ci..].contains(c)).map(|(_, w)| w).sum();
                let need = needed[op];
                quota.insert(op, ((need as f64 * w / left).ceil() as u64).min(need));
            }
            let mut open: u64 = quota.values().sum();
            let mut stream = Stream::new(class, cfg.seed).expect("class");
            let cs = class_stats.entry(class.to_string()).or_default();
            let mut batch = vec![];
            let mut first = 0usize;
            while open > 0 && cs.drawn < cfg.max_draws {
                let c = stream.next_case();
                cs.drawn += 1;
                let op = opcodes::classify(c.last_word()).name;
                let Some(q) = quota.get_mut(op) else { continue };
                if *q == 0 {
                    continue;
                }
                *q -= 1;
                open -= 1;
                *needed.get_mut(op).unwrap() -= 1;
                cs.kept += 1;
                batch.push(c);
                if batch.len() == BATCH {
                    let n = batch.len();
                    sent += n as u64;
                    if tx.send(Batch { class, first, cases: std::mem::take(&mut batch) }).is_err() {
                        break;
                    }
                    first += n;
                }
                if last.elapsed() > Duration::from_secs(30) {
                    last = Instant::now();
                    let done = sh.done.load(Ordering::Relaxed);
                    progress(format!(
                        "{:?}: class {class} ({}/{}), {done}/{target} vectors checked",
                        start.elapsed(),
                        ci + 1,
                        classes.len()
                    ));
                }
            }
            if !batch.is_empty() {
                sent += batch.len() as u64;
                let _ = tx.send(Batch { class, first, cases: batch });
            }
            progress(format!("{:?}: class {class}: drew {}, kept {}", start.elapsed(), cs.drawn, cs.kept));
            if let Some(path) = &cfg.checkpoint {
                // Wait until the class is checked, then save the run.
                while sh.done.load(Ordering::Relaxed) < sent && !handles.iter().all(|h| h.is_finished()) {
                    std::thread::sleep(Duration::from_millis(200));
                }
                let mut r = sh.report.lock().unwrap().clone();
                if r.mismatches.is_empty() && r.decode_mismatches.is_empty() && r.harness_errors.is_empty() {
                    r.wall = prior_wall + start.elapsed();
                    r.qemu = prior_qemu + Duration::from_nanos(sh.qemu_ns.load(Ordering::Relaxed));
                    let c = Checkpoint { done: ci + 1, needed: needed.clone(), class_stats: class_stats.clone(), report: r };
                    if let Err(e) = write_checkpoint(path, cfg, &c) {
                        progress(format!("writing the checkpoint {}: {e}", path.display()));
                    }
                }
            }
        }
        drop(tx);
        for h in handles {
            if h.join().is_err() {
                panicked += 1;
            }
        }
        finished.store(true, Ordering::Relaxed);
    });
    if panicked > 0 {
        return Err(format!("{panicked} worker thread(s) panicked; their batches are not counted"));
    }
    let mut r = sh.report.into_inner().unwrap();
    r.classes = class_stats;
    r.qemu = prior_qemu + Duration::from_nanos(sh.qemu_ns.load(Ordering::Relaxed));
    r.wall = prior_wall + start.elapsed();
    r.shortfall = needed.into_iter().filter(|(_, n)| *n > 0).collect();
    for o in opcodes::ALL {
        if !r.ops.contains_key(o.name) && cfg.classes.is_empty() {
            r.shortfall.push((o.name, cfg.per_opcode as u64));
        }
    }
    Ok(r)
}

/// The report as Markdown (`report.md`; VECTORS.md §10.4 summarizes the full run's).
pub fn render(r: &Report, cfg: &Config) -> String {
    use std::fmt::Write as _;
    let mut s = String::new();
    let _ = writeln!(
        s,
        "seed {}, {} vectors per opcode, {} threads: {} vectors over {} opcodes in {:.0?} wall ({:.0?} in QEMU, summed over threads)\n",
        cfg.seed,
        cfg.per_opcode,
        cfg.threads,
        r.total_vectors(),
        r.ops.len(),
        r.wall,
        r.qemu
    );
    if !r.resumed.is_empty() {
        let _ = writeln!(
            s,
            "Resumed from a checkpoint taken after the classes {} (the same cases; the times add both runs).\n",
            r.resumed.join(", ")
        );
    }
    let _ = writeln!(s, "| opcode | decoder | vectors | agree | mismatch | error | harness | kernel checks | controls | eval time | classes |");
    let _ = writeln!(s, "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|");
    for o in opcodes::ALL {
        let Some(st) = r.ops.get(o.name) else {
            let _ = writeln!(s, "| {} | {} | 0 | | | | | | | | |", o.name, o.ctor);
            continue;
        };
        let classes: Vec<String> = st.by_class.iter().map(|(c, n)| format!("{c} {n}")).collect();
        let _ = writeln!(
            s,
            "| {} | {} | {} | {} | {} | {} | {} | {}{} | {}{} | {:.1} s | {} |",
            o.name,
            o.ctor,
            st.vectors,
            st.agree,
            st.disagree,
            st.error,
            st.harness,
            st.kernel_checked,
            if st.kernel_differs > 0 { format!(" ({} differ)", st.kernel_differs) } else { String::new() },
            st.controls,
            if st.controls_accepted > 0 { format!(" ({} accepted)", st.controls_accepted) } else { String::new() },
            st.eval.as_secs_f64(),
            classes.join(", ")
        );
    }
    let _ = writeln!(s, "\n| class | drawn | kept |\n|---|---:|---:|");
    for (c, st) in &r.classes {
        let _ = writeln!(s, "| {c} | {} | {} |", st.drawn, st.kept);
    }
    let _ = writeln!(s, "\n{} instruction words decoded by the Lean decoder (each thread decodes each distinct word once); {} disagree with the classifier.", r.words_decoded, r.decode_mismatches.len());
    for (w, ours, lean) in r.decode_mismatches.iter().take(50) {
        let _ = writeln!(s, "- {w:08x}: classifier {ours}, Lean decoder {lean}");
    }
    let _ = writeln!(s, "\n{} harness errors kept.", r.harness_errors.len());
    for (c, op, e) in r.harness_errors.iter().take(100) {
        let _ = writeln!(s, "- {op} ({c}): {e}");
    }
    let _ = writeln!(s, "\n{} mismatches kept.", r.mismatches.len());
    for m in r.mismatches.iter().take(200) {
        let insns: Vec<&str> = m.vector.insns.iter().map(|i| i.1.as_str()).collect();
        let _ = writeln!(s, "- {} ({} vector {}): `{}`: {}", m.opcode, m.class, m.vector.index, insns.join("; "), m.detail);
    }
    if !r.shortfall.is_empty() {
        let _ = writeln!(s, "\nShort of the target:");
        for (op, n) in &r.shortfall {
            let _ = writeln!(s, "- {op}: {n} missing");
        }
    }
    s
}

/// The mismatching vectors, one file per class.
pub fn mismatch_files(r: &Report) -> Vec<VecFile> {
    let mut by: BTreeMap<&str, Vec<Vector>> = BTreeMap::new();
    for m in &r.mismatches {
        by.entry(m.class.as_str()).or_default().push(m.vector.clone());
    }
    by.into_iter()
        .map(|(c, vectors)| VecFile {
            source: basalt_arm64::qemu::source_tag(),
            class: c.to_string(),
            seed: None,
            reserved: basalt_arm64::record::int_reserved(),
            vectors,
        })
        .collect()
}
