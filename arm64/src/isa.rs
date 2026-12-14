//! The pt-os instruction subset, as reported by `tools/isa-subset.sh`, and
//! which oracle classes exercise each mnemonic.
//!
//! `arm64/isa/ptos-subset.txt` is the parsed list annotated with coverage
//! (`arm64-oracle subset` regenerates it from the script's output).

use std::fmt::Write as _;

/// Parsed `tools/isa-subset.sh` output.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Subset {
    pub instructions: u64,
    /// (count, mnemonic), as listed (most frequent first).
    pub mnemonics: Vec<(u64, String)>,
    /// (count, operation, register), e.g. (511, "msr", "DAIF").
    pub sysregs: Vec<(u64, String, String)>,
}

/// Parse the script's output.
pub fn parse_script_output(text: &str) -> Result<Subset, String> {
    let mut s = Subset::default();
    let mut section = 0;
    for line in text.lines() {
        let line = line.trim();
        if let Some(n) = line.strip_prefix("# instructions:") {
            s.instructions = n.trim().parse().map_err(|_| format!("bad count line `{line}`"))?;
        } else if line == "# mnemonics" {
            section = 1;
        } else if line.starts_with("# system registers") {
            section = 2;
        } else if !line.is_empty() {
            let toks: Vec<&str> = line.split_whitespace().collect();
            let count: u64 = toks[0].parse().map_err(|_| format!("bad line `{line}`"))?;
            match (section, toks.len()) {
                (1, 2) => s.mnemonics.push((count, toks[1].to_string())),
                (2, 3) => s.sysregs.push((count, toks[1].to_string(), toks[2].to_string())),
                _ => return Err(format!("unexpected line `{line}`")),
            }
        }
    }
    if s.mnemonics.is_empty() {
        return Err("no mnemonics found".into());
    }
    Ok(s)
}

/// The vector classes whose generated instructions include `mnemonic`
/// (empty: not covered by the oracle yet).
pub fn classes_for(mnemonic: &str) -> &'static [&'static str] {
    match mnemonic {
        "mov" => &["logic"],
        "add" | "sub" | "adds" | "subs" | "cmp" | "cmn" | "neg" | "negs" | "adc" | "adcs" | "sbc" | "sbcs" | "ngc"
        | "ngcs" => &["alu"],
        "and" | "orr" | "eor" | "ands" | "bic" | "bics" | "tst" | "mvn" | "orn" | "eon" => &["logic"],
        "lsl" | "lsr" | "asr" | "ror" => &["shift", "bitfield"],
        "csel" | "cset" | "csetm" | "cinc" | "cinv" | "cneg" | "csinc" | "csinv" | "csneg" | "ccmp" | "ccmn" => {
            &["cond"]
        }
        "madd" | "msub" | "mul" | "mneg" | "umulh" | "smulh" | "umaddl" | "smaddl" | "umsubl" | "smsubl" | "umull"
        | "smull" | "udiv" | "sdiv" => &["muldiv"],
        "ubfx" | "sbfx" | "bfi" | "bfxil" | "ubfiz" | "sbfiz" | "sxtb" | "sxth" | "sxtw" | "uxtb" | "uxth" | "extr"
        | "clz" | "cls" | "rbit" | "rev" | "rev16" | "rev32" | "bfc" => &["bitfield"],
        "movz" | "movn" | "movk" => &["movw"],
        "ldr" | "str" | "ldrb" | "strb" | "ldrh" | "strh" | "ldrsb" | "ldrsh" | "ldrsw" | "ldp" | "stp" | "ldpsw"
        | "ldur" | "stur" | "ldurb" | "sturb" | "ldurh" | "sturh" | "ldursb" | "ldursh" | "ldursw" => &["ldst"],
        "ldxr" | "ldxrb" | "ldxrh" | "ldaxr" | "ldaxrb" | "ldaxrh" | "stxr" | "stxrb" | "stxrh" | "stlxr" | "stlxrb"
        | "stlxrh" | "ldar" | "ldarb" | "ldarh" | "stlr" | "stlrb" | "stlrh" | "clrex" => &["excl"],
        "mrs" | "msr" => &["sysreg"],
        "svc" | "brk" | "udf" | "eret" | "hvc" => &["exc"],
        _ => &[],
    }
}

/// System-register accesses the `sysreg`/`exc` classes cover.
pub fn sysreg_covered(op: &str, reg: &str) -> bool {
    matches!(
        (op, reg),
        ("mrs" | "msr", "DAIF" | "TPIDR_EL1" | "ELR_EL1" | "SPSR_EL1" | "NZCV")
            | ("msr", "DAIFSet" | "DAIFClr")
            | ("mrs", "CurrentEL")
    )
}

/// Render the annotated subset file.
pub fn render(s: &Subset, source: &str) -> String {
    let mut o = String::new();
    let _ = writeln!(o, "# pt-os instruction subset: tools/isa-subset.sh {source}");
    let _ = writeln!(o, "# Each line: count, mnemonic (or op and system register), and the oracle");
    let _ = writeln!(o, "# vector classes that exercise it (`-`: not covered yet).");
    let _ = writeln!(o, "instructions {}", s.instructions);
    for (n, m) in &s.mnemonics {
        let c = classes_for(m);
        let c = if c.is_empty() { "-".to_string() } else { c.join(",") };
        let _ = writeln!(o, "mnemonic {n} {m} {c}");
    }
    for (n, op, r) in &s.sysregs {
        let c = if sysreg_covered(op, r) { "sysreg" } else { "-" };
        let _ = writeln!(o, "sysreg {n} {op} {r} {c}");
    }
    o
}

/// Parse the annotated subset file back.
pub fn parse_rendered(text: &str) -> Result<Subset, String> {
    let mut s = Subset::default();
    for line in text.lines() {
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        let t: Vec<&str> = line.split(' ').collect();
        let num = |x: &str| x.parse::<u64>().map_err(|_| format!("bad number in `{line}`"));
        match (t[0], t.len()) {
            ("instructions", 2) => s.instructions = num(t[1])?,
            ("mnemonic", 4) => s.mnemonics.push((num(t[1])?, t[2].into())),
            ("sysreg", 5) => s.sysregs.push((num(t[1])?, t[2].into(), t[3].into())),
            _ => return Err(format!("bad line `{line}`")),
        }
    }
    Ok(s)
}
