//! Reader and writer for the test-vector format specified in
//! `arm64/VECTORS.md`, and the resolved machine states vectors denote.

use crate::frame::fill;
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub const MAGIC: &str = "ARM64-VECTORS";
pub const MAJOR: u32 = 1;
pub const MINOR: u32 = 0;
/// The minor version that added the `Q<n>` items (SIMD&FP registers);
/// files that use them are written with it.
pub const MINOR_Q: u32 = 1;

/// Reasons an `UNCHECKED` line may give.
pub const REASONS: [&str; 2] = ["unobservable", "qemu-deviation"];

/// System registers a vector may mention, in canonical order.
pub const SYSREGS: [&str; 10] = [
    "TPIDR_EL1",
    "ELR_EL1",
    "SPSR_EL1",
    "ESR_EL1",
    "FAR_EL1",
    "VBAR_EL1",
    "SCTLR_EL1",
    "TCR_EL1",
    "MAIR_EL1",
    "TTBR0_EL1",
];

/// One state item of a `PRE` or `POST` line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    X(u8, u64),
    Nzcv(u8),
    Daif(u8),
    El(u8),
    SpSel(u8),
    Pc(u64),
    Sys(String, u64),
    Mem(u64, Vec<u8>),
    /// The 128-bit SIMD&FP register Vn (`Q<n>`), n in 0..31 (minor 1).
    Q(u8, u128),
}

impl Item {
    /// Sort key giving the canonical order.
    fn key(&self) -> (u8, u64) {
        match self {
            Item::X(n, _) => (0, *n as u64),
            Item::Nzcv(_) => (1, 0),
            Item::Daif(_) => (2, 0),
            Item::El(_) => (3, 0),
            Item::SpSel(_) => (4, 0),
            Item::Pc(_) => (5, 0),
            Item::Sys(n, _) => (6, SYSREGS.iter().position(|s| s == n).unwrap_or(99) as u64),
            Item::Mem(a, _) => (7, *a),
            Item::Q(n, _) => (8, *n as u64),
        }
    }

    /// The item's name: `X3`, `NZCV`, `SYS ELR_EL1`, `MEM <addr>`, ...
    pub fn name(&self) -> String {
        match self {
            Item::X(n, _) => format!("X{n}"),
            Item::Nzcv(_) => "NZCV".into(),
            Item::Daif(_) => "DAIF".into(),
            Item::El(_) => "EL".into(),
            Item::SpSel(_) => "SPSEL".into(),
            Item::Pc(_) => "PC".into(),
            Item::Sys(n, _) => format!("SYS {n}"),
            Item::Mem(a, _) => format!("MEM {a:016x}"),
            Item::Q(n, _) => format!("Q{n}"),
        }
    }

    fn render(&self) -> String {
        match self {
            Item::X(n, v) => format!("X{n} {v:016x}"),
            Item::Nzcv(v) => format!("NZCV {v:x}"),
            Item::Daif(v) => format!("DAIF {v:x}"),
            Item::El(v) => format!("EL {v}"),
            Item::SpSel(v) => format!("SPSEL {v}"),
            Item::Pc(v) => format!("PC {v:016x}"),
            Item::Sys(n, v) => format!("SYS {n} {v:016x}"),
            Item::Q(n, v) => format!("Q{n} {v:032x}"),
            Item::Mem(a, bytes) => {
                let mut s = format!("MEM {a:016x} ");
                for b in bytes {
                    let _ = write!(s, "{b:02x}");
                }
                s
            }
        }
    }

    fn parse(toks: &[&str]) -> Result<Item, String> {
        let hex64 = |t: &str| -> Result<u64, String> {
            if t.len() != 16 || !t.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
                return Err(format!("expected 16 lower-case hex digits, got `{t}`"));
            }
            u64::from_str_radix(t, 16).map_err(|e| e.to_string())
        };
        let nib = |t: &str| -> Result<u8, String> {
            if t.len() != 1 {
                return Err(format!("expected one hex digit, got `{t}`"));
            }
            u8::from_str_radix(t, 16).map_err(|e| e.to_string())
        };
        let bit = |t: &str, max: u8| -> Result<u8, String> {
            match t.parse::<u8>() {
                Ok(v) if v <= max && t.len() == 1 => Ok(v),
                _ => Err(format!("expected a digit 0..={max}, got `{t}`")),
            }
        };
        let arity = |n: usize| -> Result<(), String> {
            if toks.len() != n {
                Err(format!("`{}` takes {} fields", toks[0], n - 1))
            } else {
                Ok(())
            }
        };
        let k = toks[0];
        match k {
            "NZCV" => arity(2).and_then(|_| Ok(Item::Nzcv(nib(toks[1])?))),
            "DAIF" => arity(2).and_then(|_| Ok(Item::Daif(nib(toks[1])?))),
            "EL" => arity(2).and_then(|_| Ok(Item::El(bit(toks[1], 3)?))),
            "SPSEL" => arity(2).and_then(|_| Ok(Item::SpSel(bit(toks[1], 1)?))),
            "PC" => arity(2).and_then(|_| Ok(Item::Pc(hex64(toks[1])?))),
            "SYS" => {
                arity(3)?;
                if !SYSREGS.contains(&toks[1]) {
                    return Err(format!("unknown system register `{}`", toks[1]));
                }
                Ok(Item::Sys(toks[1].to_string(), hex64(toks[2])?))
            }
            "MEM" => {
                arity(3)?;
                let a = hex64(toks[1])?;
                let h = toks[2];
                if h.is_empty() || !h.len().is_multiple_of(2) || !h.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
                    return Err("MEM bytes must be a non-empty even run of lower-case hex digits".into());
                }
                let bytes = (0..h.len()).step_by(2).map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap()).collect();
                Ok(Item::Mem(a, bytes))
            }
            _ if k.starts_with('Q') => {
                arity(2)?;
                let digits = &k[1..];
                let canonical = !digits.is_empty()
                    && digits.len() <= 2
                    && digits.bytes().all(|c| c.is_ascii_digit())
                    && !(digits.len() == 2 && digits.starts_with('0'));
                let n: u8 = digits.parse().unwrap_or(99);
                if !canonical || n > 31 {
                    return Err(format!("bad register `{k}`"));
                }
                let t = toks[1];
                if t.len() != 32 || !t.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
                    return Err(format!("expected 32 lower-case hex digits, got `{t}`"));
                }
                Ok(Item::Q(n, u128::from_str_radix(t, 16).map_err(|e| e.to_string())?))
            }
            _ if k.starts_with('X') => {
                arity(2)?;
                let digits = &k[1..];
                let canonical = !digits.is_empty()
                    && digits.len() <= 2
                    && digits.bytes().all(|c| c.is_ascii_digit())
                    && !(digits.len() == 2 && digits.starts_with('0'));
                let n: u8 = digits.parse().unwrap_or(99);
                if !canonical || n > 30 {
                    return Err(format!("bad register `{k}`"));
                }
                Ok(Item::X(n, hex64(toks[1])?))
            }
            _ => Err(format!("unknown item `{k}`")),
        }
    }
}

/// One test vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vector {
    pub index: usize,
    /// (encoding, assembler text)
    pub insns: Vec<(u32, String)>,
    pub pre: Vec<Item>,
    pub post: Vec<Item>,
    /// Items whose post value is not recorded (`UNCHECKED` lines), as
    /// (item name, reason): evaluators must not compare them.
    pub unchecked: Vec<(String, String)>,
}

/// A vector file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VecFile {
    pub source: String,
    pub class: String,
    pub seed: Option<u64>,
    pub reserved: Vec<String>,
    pub vectors: Vec<Vector>,
}

/// A resolved machine state: what a vector's `PRE` lines (or `PRE` plus
/// `POST`) denote. `None`/absent means unspecified.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    pub x: [Option<u64>; 31],
    pub nzcv: Option<u8>,
    pub daif: Option<u8>,
    pub el: Option<u8>,
    pub spsel: Option<u8>,
    pub pc: Option<u64>,
    pub sys: BTreeMap<String, u64>,
    pub mem: BTreeMap<u64, u8>,
    /// The SIMD&FP registers V0..V31.
    pub q: [Option<u128>; 32],
}

impl State {
    fn apply(&mut self, items: &[Item]) {
        for it in items {
            match it {
                Item::X(n, v) => self.x[*n as usize] = Some(*v),
                Item::Nzcv(v) => self.nzcv = Some(*v),
                Item::Daif(v) => self.daif = Some(*v),
                Item::El(v) => self.el = Some(*v),
                Item::SpSel(v) => self.spsel = Some(*v),
                Item::Pc(v) => self.pc = Some(*v),
                Item::Sys(n, v) => {
                    self.sys.insert(n.clone(), *v);
                }
                Item::Mem(a, bytes) => {
                    for (i, b) in bytes.iter().enumerate() {
                        self.mem.insert(a.wrapping_add(i as u64), *b);
                    }
                }
                Item::Q(n, v) => self.q[*n as usize] = Some(*v),
            }
        }
    }

    /// The differences between `self` (expected) and `actual`, over the
    /// items `self` specifies.
    pub fn diff(&self, actual: &State) -> Vec<String> {
        let mut d = vec![];
        for n in 0..31 {
            if let Some(e) = self.x[n]
                && actual.x[n] != Some(e)
            {
                d.push(format!("X{n}: expected {e:016x}, got {}", opt_hex(actual.x[n])));
            }
        }
        let small = |name: &str, e: Option<u8>, a: Option<u8>, d: &mut Vec<String>| {
            if let Some(e) = e
                && a != Some(e)
            {
                d.push(format!("{name}: expected {e:x}, got {}", a.map(|v| format!("{v:x}")).unwrap_or("?".into())));
            }
        };
        small("NZCV", self.nzcv, actual.nzcv, &mut d);
        small("DAIF", self.daif, actual.daif, &mut d);
        small("EL", self.el, actual.el, &mut d);
        small("SPSEL", self.spsel, actual.spsel, &mut d);
        if let Some(e) = self.pc
            && actual.pc != Some(e)
        {
            d.push(format!("PC: expected {e:016x}, got {}", opt_hex(actual.pc)));
        }
        for (n, e) in &self.sys {
            if actual.sys.get(n) != Some(e) {
                d.push(format!("{n}: expected {e:016x}, got {}", opt_hex(actual.sys.get(n).copied())));
            }
        }
        for (a, e) in &self.mem {
            if actual.mem.get(a) != Some(e) {
                d.push(format!(
                    "MEM[{a:016x}]: expected {e:02x}, got {}",
                    actual.mem.get(a).map(|v| format!("{v:02x}")).unwrap_or("?".into())
                ));
            }
        }
        for n in 0..32 {
            if let Some(e) = self.q[n]
                && actual.q[n] != Some(e)
            {
                d.push(format!(
                    "Q{n}: expected {e:032x}, got {}",
                    actual.q[n].map(|v| format!("{v:032x}")).unwrap_or("?".into())
                ));
            }
        }
        // Writes outside the specified memory.
        for (a, v) in &actual.mem {
            if !self.mem.contains_key(a) {
                d.push(format!("MEM[{a:016x}]: unexpected write of {v:02x}"));
            }
        }
        d
    }
}

fn opt_hex(v: Option<u64>) -> String {
    v.map(|v| format!("{v:016x}")).unwrap_or("?".into())
}

impl Vector {
    /// The pre-state, with the defaults of VECTORS.md applied: unlisted
    /// general registers hold `fill(n)` (reserved ones are unspecified) and
    /// unlisted NZCV is 0.
    pub fn pre_state(&self, reserved: &[String]) -> State {
        let mut s = State::default();
        for n in 0..31 {
            if !reserved.iter().any(|r| *r == format!("X{n}")) {
                s.x[n] = Some(fill(n));
            }
        }
        s.nzcv = Some(0);
        s.apply(&self.pre);
        s
    }

    /// The expected post-state: the pre-state updated by the POST lines.
    pub fn post_state(&self, reserved: &[String]) -> State {
        let mut s = self.pre_state(reserved);
        s.apply(&self.post);
        for (u, _) in &self.unchecked {
            match u.as_str() {
                "NZCV" => s.nzcv = None,
                "DAIF" => s.daif = None,
                "EL" => s.el = None,
                "SPSEL" => s.spsel = None,
                "PC" => s.pc = None,
                _ if u.starts_with("SYS ") => {
                    s.sys.remove(&u[4..]);
                }
                _ if u.starts_with('X') => {
                    if let Ok(n) = u[1..].parse::<usize>() {
                        s.x[n] = None;
                    }
                }
                _ => {}
            }
        }
        s
    }

    /// Put the items in canonical order.
    pub fn canonicalize(&mut self) {
        self.pre.sort_by_key(|i| i.key());
        self.post.sort_by_key(|i| i.key());
    }
}

/// POST items describing `actual` relative to `pre`: every specified item
/// whose value differs, plus items `pre` leaves unspecified. Memory is
/// reported as runs of changed bytes.
pub fn post_items(pre: &State, actual: &State) -> Vec<Item> {
    let mut out = vec![];
    for n in 0..31 {
        if let Some(v) = actual.x[n]
            && pre.x[n] != Some(v)
            && pre.x[n].is_some()
        {
            out.push(Item::X(n as u8, v));
        }
    }
    if let Some(v) = actual.nzcv
        && pre.nzcv != Some(v)
    {
        out.push(Item::Nzcv(v));
    }
    if let Some(v) = actual.daif
        && pre.daif != Some(v)
    {
        out.push(Item::Daif(v));
    }
    if let Some(v) = actual.el
        && pre.el != Some(v)
    {
        out.push(Item::El(v));
    }
    if let Some(v) = actual.spsel
        && pre.spsel != Some(v)
    {
        out.push(Item::SpSel(v));
    }
    if let Some(v) = actual.pc
        && pre.pc != Some(v)
    {
        out.push(Item::Pc(v));
    }
    for (n, v) in &actual.sys {
        if pre.sys.get(n) != Some(v) {
            out.push(Item::Sys(n.clone(), *v));
        }
    }
    let mut run: Option<(u64, Vec<u8>)> = None;
    for (a, v) in &actual.mem {
        if pre.mem.get(a) == Some(v) {
            continue;
        }
        match &mut run {
            Some((start, bytes)) if start.wrapping_add(bytes.len() as u64) == *a => bytes.push(*v),
            _ => {
                if let Some((s, b)) = run.take() {
                    out.push(Item::Mem(s, b));
                }
                run = Some((*a, vec![*v]));
            }
        }
    }
    if let Some((s, b)) = run {
        out.push(Item::Mem(s, b));
    }
    for n in 0..32 {
        if let Some(v) = actual.q[n]
            && pre.q[n] != Some(v)
        {
            out.push(Item::Q(n as u8, v));
        }
    }
    out.sort_by_key(|i| i.key());
    out
}

impl VecFile {
    pub fn write(&self) -> String {
        let mut s = String::new();
        let uses_q = self.vectors.iter().flat_map(|v| v.pre.iter().chain(&v.post)).any(|i| matches!(i, Item::Q(..)));
        let _ = writeln!(s, "{MAGIC} {MAJOR} {}", if uses_q { MINOR_Q } else { MINOR });
        let _ = writeln!(s, "SOURCE {}", self.source);
        let _ = writeln!(s, "CLASS {}", self.class);
        if let Some(seed) = self.seed {
            let _ = writeln!(s, "SEED {seed}");
        }
        if !self.reserved.is_empty() {
            let _ = writeln!(s, "RESERVED {}", self.reserved.join(" "));
        }
        for v in &self.vectors {
            let _ = writeln!(s, "VECTOR {}", v.index);
            for (e, t) in &v.insns {
                let _ = writeln!(s, "INSN {e:08x} {t}");
            }
            for it in &v.pre {
                let _ = writeln!(s, "PRE {}", it.render());
            }
            for it in &v.post {
                let _ = writeln!(s, "POST {}", it.render());
            }
            for (u, why) in &v.unchecked {
                let _ = writeln!(s, "UNCHECKED {u} {why}");
            }
        }
        let _ = writeln!(s, "END {}", self.vectors.len());
        s
    }

    pub fn parse(text: &str) -> Result<VecFile, String> {
        let mut lines = text.split('\n').enumerate().peekable();
        if !text.ends_with('\n') {
            return Err("file must end with a newline".into());
        }
        let err = |ln: usize, m: String| format!("line {}: {m}", ln + 1);
        let (ln, first) = lines.next().ok_or("empty file")?;
        let hdr: Vec<&str> = first.split(' ').collect();
        if hdr.len() != 3 || hdr[0] != MAGIC {
            return Err(err(ln, format!("expected `{MAGIC} <major> <minor>`")));
        }
        if hdr[1] != MAJOR.to_string() {
            return Err(err(ln, format!("unsupported major version {}", hdr[1])));
        }
        let mut f = VecFile { source: String::new(), class: String::new(), seed: None, reserved: vec![], vectors: vec![] };
        let mut ended = false;
        let mut in_header = true;
        for (ln, line) in lines {
            if ended {
                if line.is_empty() {
                    continue; // the split after the final newline
                }
                return Err(err(ln, "content after END".into()));
            }
            if line.starts_with('#') {
                continue;
            }
            if line.is_empty() || line.contains("  ") || line.ends_with(' ') || line.contains('\t') || line.contains('\r') {
                return Err(err(ln, "blank line, doubled/trailing space, tab or CR".into()));
            }
            let toks: Vec<&str> = line.split(' ').collect();
            match toks[0] {
                "SOURCE" | "CLASS" | "SEED" | "RESERVED" if in_header => match toks[0] {
                    "SOURCE" if toks.len() == 2 => f.source = toks[1].into(),
                    "CLASS" if toks.len() == 2 => f.class = toks[1].into(),
                    "SEED" if toks.len() == 2 => f.seed = Some(toks[1].parse().map_err(|_| err(ln, "bad seed".into()))?),
                    "RESERVED" => f.reserved = toks[1..].iter().map(|s| s.to_string()).collect(),
                    _ => return Err(err(ln, format!("bad `{}` line", toks[0]))),
                },
                "VECTOR" => {
                    in_header = false;
                    let idx: usize = toks.get(1).and_then(|t| t.parse().ok()).ok_or_else(|| err(ln, "bad VECTOR".into()))?;
                    if toks.len() != 2 || idx != f.vectors.len() {
                        return Err(err(ln, format!("expected `VECTOR {}`", f.vectors.len())));
                    }
                    f.vectors.push(Vector { index: idx, insns: vec![], pre: vec![], post: vec![], unchecked: vec![] });
                }
                "INSN" => {
                    let v = f.vectors.last_mut().ok_or_else(|| err(ln, "INSN outside a vector".into()))?;
                    if !v.pre.is_empty() || !v.post.is_empty() || !v.unchecked.is_empty() {
                        return Err(err(ln, "INSN after PRE/POST".into()));
                    }
                    if toks.len() < 3 || toks[1].len() != 8 {
                        return Err(err(ln, "expected `INSN <8 hex digits> <text>`".into()));
                    }
                    let e = u32::from_str_radix(toks[1], 16).map_err(|_| err(ln, "bad encoding".into()))?;
                    v.insns.push((e, toks[2..].join(" ")));
                }
                "PRE" | "POST" => {
                    let v = f.vectors.last_mut().ok_or_else(|| err(ln, "PRE/POST outside a vector".into()))?;
                    if v.insns.is_empty() {
                        return Err(err(ln, "vector without INSN".into()));
                    }
                    if toks.len() < 2 {
                        return Err(err(ln, "empty item".into()));
                    }
                    let it = Item::parse(&toks[1..]).map_err(|m| err(ln, m))?;
                    let post = toks[0] == "POST";
                    if (!post && !v.post.is_empty()) || !v.unchecked.is_empty() {
                        return Err(err(ln, "PRE/POST out of order".into()));
                    }
                    let list = if post { &mut v.post } else { &mut v.pre };
                    let dup = list.iter().any(|o| match (o, &it) {
                        (Item::Mem(a, x), Item::Mem(b, y)) => {
                            let (a, b) = (*a as u128, *b as u128);
                            a < b + y.len() as u128 && b < a + x.len() as u128
                        }
                        _ => o.key() == it.key(),
                    });
                    if dup {
                        return Err(err(ln, "duplicate item or overlapping memory".into()));
                    }
                    list.push(it);
                }
                "UNCHECKED" => {
                    let v = f.vectors.last_mut().ok_or_else(|| err(ln, "UNCHECKED outside a vector".into()))?;
                    let (why, name) = match toks.split_last() {
                        Some((why, rest)) if rest.len() >= 2 => (why.to_string(), rest[1..].join(" ")),
                        _ => return Err(err(ln, "expected `UNCHECKED <item> <reason>`".into())),
                    };
                    let known = matches!(name.as_str(), "NZCV" | "DAIF" | "EL" | "SPSEL" | "PC")
                        || name.strip_prefix("SYS ").is_some_and(|r| SYSREGS.contains(&r))
                        || Item::parse(&[toks[1], "0000000000000000"]).is_ok_and(|i| matches!(i, Item::X(..)));
                    let dup = v.unchecked.iter().any(|(n, _)| *n == name) || v.post.iter().any(|i| i.name() == name);
                    if !known || dup || !REASONS.contains(&why.as_str()) {
                        return Err(err(ln, format!("bad UNCHECKED item `{name}` ({why})")));
                    }
                    v.unchecked.push((name, why));
                }
                "END" => {
                    let n: usize = toks.get(1).and_then(|t| t.parse().ok()).ok_or_else(|| err(ln, "bad END".into()))?;
                    if n != f.vectors.len() || toks.len() != 2 {
                        return Err(err(ln, format!("END says {n} vectors, file has {}", f.vectors.len())));
                    }
                    ended = true;
                }
                _ => return Err(err(ln, format!("unknown line kind `{}`", toks[0]))),
            }
        }
        if !ended {
            return Err("missing END line".into());
        }
        if f.source.is_empty() || f.class.is_empty() {
            return Err("missing SOURCE or CLASS".into());
        }
        if let Some(v) = f.vectors.iter().find(|v| v.insns.is_empty()) {
            return Err(format!("vector {} has no INSN", v.index));
        }
        Ok(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> VecFile {
        VecFile {
            source: "native-test".into(),
            class: "alu".into(),
            seed: Some(1),
            reserved: vec!["X18".into(), "SP".into()],
            vectors: vec![
                Vector {
                    index: 0,
                    insns: vec![(0x8b020020, "add x0, x1, x2".into())],
                    pre: vec![Item::X(1, 1), Item::X(2, u64::MAX), Item::Nzcv(6)],
                    post: vec![Item::X(0, 0)],
                    unchecked: vec![],
                },
                Vector {
                    index: 1,
                    insns: vec![(0xf9400020, "ldr x0, [x1]".into()), (0xd503201f, "nop".into())],
                    pre: vec![Item::X(1, 0x8_0000_0000), Item::Mem(0x8_0000_0000, vec![1, 2, 3, 4, 5, 6, 7, 8])],
                    post: vec![
                        Item::X(0, 0x0807060504030201),
                        Item::Sys("ESR_EL1".into(), 0x5600_0000),
                        Item::El(1),
                        Item::Daif(0xf),
                        Item::SpSel(1),
                        Item::Pc(0x4020_0400),
                    ],
                    unchecked: vec![("SYS SPSR_EL1".into(), "unobservable".into()), ("NZCV".into(), "qemu-deviation".into())],
                },
            ],
        }
    }

    #[test]
    fn round_trip() {
        let f = sample();
        let text = f.write();
        assert_eq!(VecFile::parse(&text).unwrap(), f);
        assert!(text.contains("PRE X2 ffffffffffffffff\n"));
        assert!(text.contains("PRE MEM 0000000800000000 0102030405060708\n"));
    }

    #[test]
    fn q_items_round_trip_with_minor_1() {
        let mut f = sample();
        f.vectors[0].pre.push(Item::Q(31, 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210));
        f.vectors[0].post.push(Item::Q(3, 1));
        let text = f.write();
        assert!(text.starts_with("ARM64-VECTORS 1 1\n"));
        assert!(text.contains("PRE Q31 0123456789abcdeffedcba9876543210\n"));
        assert!(text.contains("POST Q3 00000000000000000000000000000001\n"));
        assert_eq!(VecFile::parse(&text).unwrap(), f);
        assert!(sample().write().starts_with("ARM64-VECTORS 1 0\n"));
        for bad in ["PRE Q32 00000000000000000000000000000000", "PRE Q01 00000000000000000000000000000000", "PRE Q1 0000"] {
            let t = text.replace("PRE Q31 0123456789abcdeffedcba9876543210", bad);
            assert!(VecFile::parse(&t).is_err(), "{bad}");
        }
        let pre = f.vectors[0].pre_state(&[]);
        let mut post = pre.clone();
        post.q[3] = Some(1);
        assert_eq!(post_items(&pre, &post), vec![Item::Q(3, 1)]);
        assert_eq!(post.diff(&pre), vec!["Q3: expected 00000000000000000000000000000001, got ?".to_string()]);
    }

    #[test]
    fn rejects_malformed() {
        let good = sample().write();
        let bad = [
            good.replace("ARM64-VECTORS 1 0", "ARM64-VECTORS 2 0"),
            good.replace("END 2", "END 3"),
            good.replace("END 2\n", ""),
            good.replace("PRE X1 0000000000000001", "PRE X1 1"),
            good.replace("PRE X1 0000000000000001", "PRE X31 0000000000000001"),
            good.replace("PRE X1 0000000000000001", "PRE X01 0000000000000001"),
            good.replace("PRE NZCV 6", "PRE NZCV 6\nPRE NZCV 7"),
            good.replace("PRE MEM 0000000800000000 0102030405060708", "PRE MEM 0000000800000000 0102030405060708\nPRE MEM 0000000800000007 00"),
            good.replace("VECTOR 1", "VECTOR 2"),
            good.replace("POST X0", "POST  X0"),
            good.replace("SYS ESR_EL1", "SYS ESR_EL9"),
            good.replace("MEM 0000000800000000 0102030405060708", "MEM 0000000800000000 010"),
            good.replace("POST X0 0000000000000000", "POST X0 0000000000000000\nPRE X3 0000000000000000"),
            good.clone() + "trailing\n",
            good.replace("UNCHECKED SYS SPSR_EL1 unobservable", "UNCHECKED SYS FOO unobservable"),
            good.replace("UNCHECKED SYS SPSR_EL1 unobservable", "UNCHECKED SYS SPSR_EL1 because"),
            good.replace("UNCHECKED SYS SPSR_EL1 unobservable", "UNCHECKED SYS ESR_EL1 unobservable"),
            good.replace("UNCHECKED SYS SPSR_EL1 unobservable", "UNCHECKED SYS SPSR_EL1 unobservable\nPOST X5 0000000000000000"),
        ];
        for (i, b) in bad.iter().enumerate() {
            assert!(VecFile::parse(b).is_err(), "case {i} parsed:\n{b}");
        }
    }

    #[test]
    fn states_and_diff() {
        let f = sample();
        let v = &f.vectors[1];
        let pre = v.pre_state(&f.reserved);
        assert_eq!(pre.x[18], None);
        assert_eq!(pre.x[3], Some(fill(3)));
        assert_eq!(pre.nzcv, Some(0));
        assert_eq!(pre.mem.len(), 8);
        let post = v.post_state(&f.reserved);
        assert_eq!(post.x[0], Some(0x0807060504030201));
        assert!(post.diff(&post).is_empty());
        let mut wrong = post.clone();
        wrong.x[0] = Some(0);
        wrong.mem.insert(0x10, 0);
        assert_eq!(post.diff(&wrong).len(), 2);
        // post_items recovers the POST lines from the two states.
        let mut items = v.post.clone();
        items.sort_by_key(|i| i.key());
        assert_eq!(post_items(&pre, &post), items);
    }
}
