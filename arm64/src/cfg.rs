//! Control flow of compiled functions and the call closure of a function in
//! an ELF image, for binary-level proofs of whole functions with their
//! callees (`arm64-oracle closure`).
//!
//! [`flow`] classifies a word by how it leaves the instruction (fall
//! through, branch, conditional branch, call, return, indirect branch or
//! call, or no successor: `BRK`, `UDF`, `ERET`). [`cfg`] splits a function
//! into the basic blocks reachable from its first word: a block ends at
//! every branch, call and return, and starts at every branch target; a call
//! is followed by its return point unless the callee is a sink (a function
//! that does not return, such as the panic functions). [`closure`] collects
//! a function and every function it reaches by `BL` or by a branch out of
//! its body (a tail call), stopping at sinks and at listed external
//! functions (proved or assumed separately), and records the indirect calls
//! (`BLR`), whose targets the ELF does not determine.
//!
//! [`render_cfg`] writes the closure as text: one `func` line per function
//! (base name, symbol, address, number of words), then one `block` line per
//! reachable basic block (first word, number of words, successors). It is
//! what `ptos-spec/tools/gen_disc.py` reads; `arm64/tests/extract.rs`
//! re-extracts it from the pinned ELF and compares.

use crate::elf::Elf;

/// How control leaves an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// To the next word.
    Next,
    /// `B`: to the target.
    Jump(u64),
    /// `B.cond` (not `AL`/`NV`), `CBZ`/`CBNZ`, `TBZ`/`TBNZ`: to the target or
    /// the next word.
    Cond(u64),
    /// `BL`: a call of the target, returning to the next word.
    Call(u64),
    /// `BLR Xn`: an indirect call, returning to the next word.
    CallReg(u32),
    /// `BR Xn`: an indirect branch.
    JumpReg(u32),
    /// `RET Xn`.
    Ret(u32),
    /// No successor in the function: `ERET`, `BRK`, `HLT`, `UDF`.
    Stop,
}

fn sext(v: u32, bits: u32) -> i64 {
    let s = 64 - bits;
    ((u64::from(v) << s) as i64) >> s
}

/// The control flow of the word `w` at `pc`.
pub fn flow(w: u32, pc: u64) -> Flow {
    let bits = |lo: u32, len: u32| (w >> lo) & ((1u32 << len) - 1);
    let rel = |imm: u32, n: u32| pc.wrapping_add((sext(imm, n) << 2) as u64);
    if bits(26, 5) == 0b00101 {
        let t = rel(bits(0, 26), 26);
        return if bits(31, 1) == 1 { Flow::Call(t) } else { Flow::Jump(t) };
    }
    if w & 0xff00_0010 == 0x5400_0000 {
        let t = rel(bits(5, 19), 19);
        return if bits(0, 4) >= 0xe { Flow::Jump(t) } else { Flow::Cond(t) };
    }
    if bits(25, 6) == 0b011010 {
        return Flow::Cond(rel(bits(5, 19), 19));
    }
    if bits(25, 6) == 0b011011 {
        return Flow::Cond(rel(bits(5, 14), 14));
    }
    match w & 0xffff_fc1f {
        0xd61f_0000 => return Flow::JumpReg(bits(5, 5)),
        0xd63f_0000 => return Flow::CallReg(bits(5, 5)),
        0xd65f_0000 => return Flow::Ret(bits(5, 5)),
        _ => {}
    }
    if w == 0xd69f_03e0 || w >> 16 == 0 || w & 0xffe0_001f == 0xd420_0000 || w & 0xffe0_001f == 0xd440_0000 {
        return Flow::Stop;
    }
    Flow::Next
}

/// Where a basic block goes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Edge {
    /// To the block starting at this word of the same function.
    To(usize),
    /// A call of `target` returning to the block at word `ret`, or not
    /// returning (`None`: a sink).
    Call { target: u64, ret: Option<usize> },
    /// An indirect call through `Xn`, returning to the block at word `ret`.
    CallReg { reg: u32, ret: usize },
    /// A branch out of the function (a tail call).
    Out(u64),
    /// An indirect branch through `Xn`.
    JumpReg(u32),
    /// A return (`RET Xn`).
    Ret(u32),
    /// No successor.
    Stop,
}

/// A basic block: `len` words from word `start`, and its successors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub start: usize,
    pub len: usize,
    pub succ: Vec<Edge>,
}

/// The basic blocks of the function of `words` at `start` reachable from
/// its first word, in address order. `noreturn(target)` says that a call of
/// `target` does not return. A branch that leaves the words is an `Out`
/// edge; a block running off the end of the words is an error.
pub fn cfg(start: u64, words: &[u32], noreturn: &dyn Fn(u64) -> bool) -> Result<Vec<Block>, String> {
    let n = words.len();
    let end = start + 4 * n as u64;
    let idx = |a: u64| if a >= start && a < end && (a - start).is_multiple_of(4) { Some(((a - start) / 4) as usize) } else { None };
    // Successors of each word, as word indices for the edges within.
    let succs = |i: usize| -> Vec<Edge> {
        let pc = start + 4 * i as u64;
        let next = |e: &mut Vec<Edge>| {
            if i + 1 < n {
                e.push(Edge::To(i + 1))
            } else {
                e.push(Edge::Out(pc + 4))
            }
        };
        let to = |t: u64| idx(t).map(Edge::To).unwrap_or(Edge::Out(t));
        let mut e = Vec::new();
        match flow(words[i], pc) {
            Flow::Next => next(&mut e),
            Flow::Jump(t) => e.push(to(t)),
            Flow::Cond(t) => {
                e.push(to(t));
                next(&mut e);
            }
            Flow::Call(t) => {
                let ret = if noreturn(t) || i + 1 >= n { None } else { Some(i + 1) };
                e.push(Edge::Call { target: t, ret });
            }
            Flow::CallReg(r) => e.push(Edge::CallReg { reg: r, ret: i + 1 }),
            Flow::JumpReg(r) => e.push(Edge::JumpReg(r)),
            Flow::Ret(r) => e.push(Edge::Ret(r)),
            Flow::Stop => e.push(Edge::Stop),
        }
        e
    };
    // Reachable words and leaders.
    let mut reach = vec![false; n];
    let mut leader = vec![false; n];
    let mut todo = vec![0usize];
    leader[0] = true;
    while let Some(i) = todo.pop() {
        if i >= n || reach[i] {
            continue;
        }
        reach[i] = true;
        let s = succs(i);
        let f = flow(words[i], start + 4 * i as u64);
        if i + 1 >= n && matches!(f, Flow::Next | Flow::Cond(_)) {
            return Err(format!("{:#x}: runs off the end of the function", start + 4 * i as u64));
        }
        let ends = !matches!(f, Flow::Next);
        for e in &s {
            match e {
                Edge::To(j) => {
                    if ends {
                        leader[*j] = true;
                    }
                    todo.push(*j);
                }
                Edge::Call { ret: Some(j), .. } | Edge::CallReg { ret: j, .. } => {
                    leader[*j] = true;
                    todo.push(*j);
                }
                _ => {}
            }
        }
    }
    let mut blocks = Vec::new();
    let mut i = 0;
    while i < n {
        if !reach[i] {
            i += 1;
            continue;
        }
        let b = i;
        loop {
            let ends = !matches!(flow(words[i], start + 4 * i as u64), Flow::Next);
            if ends || i + 1 >= n || leader[i + 1] || !reach[i + 1] {
                break;
            }
            i += 1;
        }
        blocks.push(Block { start: b, len: i + 1 - b, succ: succs(i) });
        i += 1;
    }
    Ok(blocks)
}

/// A function of a closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Func {
    pub symbol: String,
    /// The Lean base name (`irqDispatch`).
    pub base: String,
    pub start: u64,
    pub words: Vec<u32>,
    pub blocks: Vec<Block>,
}

/// The call closure of a function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Closure {
    /// The root first, then the callees in the order they were found.
    pub funcs: Vec<Func>,
    /// Called functions not expanded: sinks (do not return) and listed
    /// external functions, with their addresses.
    pub sinks: Vec<(String, u64)>,
    pub externs: Vec<(String, u64)>,
}

/// The identifiers of a Rust v0-mangled symbol (`_RNvNtCs…_5crate6module4name`
/// gives `crate`, `module`, `name`), or the symbol itself if it is not one.
pub fn mangled_idents(sym: &str) -> Vec<String> {
    let Some(rest) = sym.strip_prefix("_R") else { return vec![sym.to_string()] };
    let b = rest.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        // A back reference (`B<base-62>_`) or a disambiguator (`s<base-62>_`):
        // skip it.
        if (b[i] == b'B' || b[i] == b's')
            && i + 1 < b.len()
            && (b[i + 1].is_ascii_alphanumeric() || b[i + 1] == b'_')
            && let Some(k) = rest[i + 1..].find('_')
        {
            let tok = &rest[i + 1..i + 1 + k];
            if tok.chars().all(|c| c.is_ascii_alphanumeric())
                && (b[i] == b'B' || i > 0 && matches!(b[i - 1], b'C' | b'M' | b'N' | b'v' | b't'))
            {
                i += k + 2;
                continue;
            }
        }
        if b[i].is_ascii_digit() && (i == 0 || !b[i - 1].is_ascii_digit()) {
            let mut j = i;
            let mut len = 0usize;
            while j < b.len() && b[j].is_ascii_digit() {
                len = len * 10 + usize::from(b[j] - b'0');
                j += 1;
            }
            if j < b.len() && b[j] == b'_' {
                j += 1;
            }
            if len > 0 && j + len <= b.len() {
                let id = &rest[j..j + len];
                // An identifier is followed by the next one (its length), a
                // tag (upper case), a `_` or the end; not by a lower-case
                // letter (the digits were part of a base-62 disambiguator).
                let follow_ok = b.get(j + len).is_none_or(|c| c.is_ascii_digit() || c.is_ascii_uppercase() || *c == b'_');
                if follow_ok
                    && id.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    && !id.chars().next().unwrap().is_ascii_digit()
                {
                    out.push(id.to_string());
                    i = j + len;
                    continue;
                }
            }
        }
        i += 1;
    }
    // A generic function instantiated in another crate ends with that
    // crate's name: drop it.
    const CRATES: [&str; 7] = ["preemptive_threads", "pt_os", "core", "alloc", "std", "compiler_builtins", "linked_list_allocator"];
    while out.len() > 1 && CRATES.contains(&out[out.len() - 1].as_str()) {
        out.pop();
    }
    if out.is_empty() { vec![sym.to_string()] } else { out }
}

fn camel(parts: &[String]) -> String {
    let mut out = String::new();
    for p in parts {
        for (k, w) in p.split('_').filter(|w| !w.is_empty()).enumerate() {
            let mut c = w.chars();
            if let Some(f) = c.next() {
                if out.is_empty() && k == 0 {
                    out.extend(f.to_lowercase());
                } else {
                    out.extend(f.to_uppercase());
                }
                out.push_str(c.as_str());
            }
        }
    }
    out
}

/// A Lean base name for a symbol: the camel-cased last identifier, with as
/// many earlier identifiers as it takes to differ from the names in `taken`.
pub fn base_name(sym: &str, taken: &[String]) -> String {
    let ids = mangled_idents(sym);
    for k in 1..=ids.len() {
        let b = camel(&ids[ids.len() - k..]);
        if !taken.contains(&b) {
            return b;
        }
    }
    let mut b = camel(&ids);
    while taken.contains(&b) {
        b.push('X');
    }
    b
}

/// The function symbol at `addr`: a `FUNC` symbol starting there, else any
/// named symbol starting there (a `global_asm!` label).
fn symbol_at<'e>(elf: &'e Elf, addr: u64) -> Option<&'e crate::elf::Symbol> {
    let named = |s: &&crate::elf::Symbol| s.value == addr && !s.name.is_empty() && !s.name.starts_with('$');
    elf.symbols.iter().filter(named).find(|s| s.kind == 2).or_else(|| elf.symbols.iter().find(named))
}

/// The closure of the `roots` in `elf`: `sink(name)` says that a function does
/// not return (it is recorded, not expanded); `external(name)` says that it
/// is proved or assumed separately (recorded, not expanded).
pub fn closure(elf: &Elf, roots: &[String], sink: &dyn Fn(&str) -> bool, external: &dyn Fn(&str) -> bool) -> Result<Closure, String> {
    let mut todo = Vec::new();
    for root in roots {
        todo.push(elf.symbol(root).ok_or_else(|| format!("no symbol `{root}`"))?.value);
    }
    let mut seen: Vec<u64> = Vec::new();
    let (mut funcs, mut sinks, mut externs) = (Vec::new(), Vec::new(), Vec::new());
    let mut taken: Vec<String> = Vec::new();
    while let Some(a) = todo.first().copied() {
        todo.remove(0);
        if seen.contains(&a) {
            continue;
        }
        seen.push(a);
        let sym = symbol_at(elf, a).ok_or_else(|| format!("no symbol at {a:#x}"))?;
        if sink(&sym.name) {
            sinks.push((sym.name.clone(), a));
            continue;
        }
        if external(&sym.name) {
            externs.push((sym.name.clone(), a));
            continue;
        }
        let (start, end, _) = elf.symbol_range(sym)?;
        let bytes = elf.bytes_at(start, end - start)?;
        let words: Vec<u32> = bytes.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c)).collect();
        let noreturn = |t: u64| symbol_at(elf, t).is_some_and(|s| sink(&s.name));
        let blocks = cfg(start, &words, &noreturn).map_err(|e| format!("{}: {e}", sym.name))?;
        for b in &blocks {
            for e in &b.succ {
                match e {
                    Edge::Call { target, .. } | Edge::Out(target) => todo.push(*target),
                    _ => {}
                }
            }
        }
        let base = base_name(&sym.name, &taken);
        taken.push(base.clone());
        funcs.push(Func { symbol: sym.name.clone(), base, start, words, blocks });
    }
    Ok(Closure { funcs, sinks, externs })
}

fn edge_text(e: &Edge, start: u64) -> String {
    let w = |i: usize| format!("{:x}", start + 4 * i as u64);
    match e {
        Edge::To(i) => w(*i),
        Edge::Call { target, ret: Some(r) } => format!("call:{target:x}:{}", w(*r)),
        Edge::Call { target, ret: None } => format!("call:{target:x}:-"),
        Edge::CallReg { reg, ret } => format!("callx{reg}:{}", w(*ret)),
        Edge::Out(t) => format!("out:{t:x}"),
        Edge::JumpReg(r) => format!("brx{r}"),
        Edge::Ret(r) => format!("retx{r}"),
        Edge::Stop => "stop".into(),
    }
}

/// The closure as text (see the module documentation), with a header
/// recording the ELF.
pub fn render_cfg(c: &Closure, elf_path: &str, sha256: &str, roots: &[String]) -> String {
    let mut s = String::new();
    s.push_str(&format!("# The call closure of `{}` (`arm64-oracle closure`); do not edit.\n", roots.join("`, `")));
    s.push_str(&format!("# ELF: {elf_path}\n# SHA-256: {sha256}\n"));
    s.push_str("# func <base> <symbol> <address> <words>\n# block <first word address> <words> <successors>\n");
    s.push_str("#   successors: an address (a block), call:<target>:<return block or ->, callx<n>:<return block>,\n");
    s.push_str("#   out:<target> (tail call), brx<n>, retx<n>, stop\n");
    for (name, a) in &c.sinks {
        s.push_str(&format!("sink {name} {a:x}\n"));
    }
    for (name, a) in &c.externs {
        s.push_str(&format!("extern {name} {a:x}\n"));
    }
    for f in &c.funcs {
        s.push_str(&format!("func {} {} {:x} {}\n", f.base, f.symbol, f.start, f.words.len()));
        for b in &f.blocks {
            let succ: Vec<String> = b.succ.iter().map(|e| edge_text(e, f.start)).collect();
            s.push_str(&format!("block {:x} {} {}\n", f.start + 4 * b.start as u64, b.len, succ.join(" ")));
        }
    }
    s
}

/// The closure, the `.lean` files (name, text) and the closure as text.
pub type ClosureFiles = (Closure, Vec<(String, String)>, String);

/// The files `arm64-oracle closure` writes for the closure of `roots` in the
/// ELF image `data` (recorded as `elf_path`): one `.lean` file per function
/// (`extract::render_lean` in namespace `ns`, named `<Base>.lean`), and the
/// closure as text (`render_cfg`). `sinks` are substrings of the symbols
/// that do not return; `externs` the symbols not expanded.
pub fn closure_files(
    data: &[u8],
    elf_path: &str,
    roots: &[String],
    ns: &str,
    sinks: &[String],
    externs: &[String],
) -> Result<ClosureFiles, String> {
    let elf = Elf::parse(data)?;
    let sink = |n: &str| sinks.iter().any(|p| n.contains(p.as_str()));
    let ext = |n: &str| externs.iter().any(|e| e == n);
    let c = closure(&elf, roots, &sink, &ext)?;
    let mut files = Vec::new();
    for f in &c.funcs {
        let x = crate::extract::extract(data, &f.symbol)?;
        let mut file = f.base.clone();
        if let Some(h) = file.get_mut(0..1) {
            h.make_ascii_uppercase();
        }
        files.push((format!("{file}.lean"), crate::extract::render_lean(&x, elf_path, ns, &f.base)));
    }
    let sha = crate::sha256::sha256_hex(data);
    let text = render_cfg(&c, elf_path, &sha, roots);
    Ok((c, files, text))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flows() {
        assert_eq!(flow(0xd65f03c0, 0), Flow::Ret(30));
        assert_eq!(flow(0x94003114, 0x40081ce0), Flow::Call(0x4008e130));
        assert_eq!(flow(0x17ffff6c, 0x40081cec), Flow::Jump(0x40081a9c));
        assert_eq!(flow(0x35000060, 0x40081ce4), Flow::Cond(0x40081cf0));
        assert_eq!(flow(0x540000c8, 0x4008bb58), Flow::Cond(0x4008bb70));
        assert_eq!(flow(0xd63f0260, 0), Flow::CallReg(19));
        assert_eq!(flow(0xd4200020, 0), Flow::Stop);
        assert_eq!(flow(0x00000000, 0), Flow::Stop);
        assert_eq!(flow(0xd503201f, 0), Flow::Next);
        // tbz w9, #0, +0x4c
        assert_eq!(flow(0x36000269, 0x1000), Flow::Cond(0x104c));
    }

    #[test]
    fn blocks_of_irq_stack_top() {
        // `irq_stack_top`: a bounds check branching to a panic call.
        let words = [
            0xf9400000, 0xf1000c1f, 0x540000c8, 0xd503201f, 0x104a2688, 0x8b003908, 0x91401100, 0xd65f03c0, 0xf81f0ffe,
            0xd503201f, 0x1010dd02, 0x52800081, 0x97ffeb00,
        ];
        let b = cfg(0x4008bb50, &words, &|t| t == 0x40086780).unwrap();
        assert_eq!(b.len(), 3);
        assert_eq!(b[0], Block { start: 0, len: 3, succ: vec![Edge::To(8), Edge::To(3)] });
        assert_eq!(b[1], Block { start: 3, len: 5, succ: vec![Edge::Ret(30)] });
        assert_eq!(b[2], Block { start: 8, len: 5, succ: vec![Edge::Call { target: 0x40086780, ret: None }] });
    }

    #[test]
    fn names() {
        let s = "_RNvNtCsqYqTX1usE1_18preemptive_threads6kernel12irq_dispatch";
        assert_eq!(mangled_idents(s), vec!["preemptive_threads", "kernel", "irq_dispatch"]);
        assert_eq!(base_name(s, &[]), "irqDispatch");
        assert_eq!(base_name(s, &["irqDispatch".into()]), "kernelIrqDispatch");
        assert_eq!(base_name("memmove", &[]), "memmove");
        let g = "_RNvMs4_NtNtCs6lxYl50UG33_5alloc11collections9vec_dequeINtB5_8VecDequeINtNtB9_4sync3ArcNtNtCsqYqTX1usE1_18preemptive_threads5sched3TcbEE4growB1q_";
        assert_eq!(base_name(g, &[]), "grow");
        let f = "_RNvMs8_NtCs6lxYl50UG33_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsqYqTX1usE1_18preemptive_threads";
        assert_eq!(base_name(f, &[]), "finishGrow");
    }
}
