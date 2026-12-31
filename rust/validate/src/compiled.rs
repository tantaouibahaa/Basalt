//! The compiled side: pt-os's sources and a harness, built by rustc into a
//! program that runs the calls it reads.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// What a run reports: a row per call (`[1]` for a panic, which ends the
/// run).
pub type Rows = Vec<Vec<u64>>;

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

pub const FRAME: u64 = 4096;

impl Board {
    /// The lowest frame the pool can start at.
    pub fn pool(&self) -> u64 {
        self.ram_start + (2 << 20)
    }

    /// The words of the pool's `used` bitmap that are compared: every word
    /// the first frames use, their neighbours, and the last one.
    pub fn words(&self) -> Vec<u64> {
        let last = (self.ram_end - self.ram_start) / FRAME / 64 - 1;
        (0..12).chain([last]).collect()
    }
}

/// A source of pt-os: its path in `src/`, the lines that cannot be compiled
/// for the machine the test runs on with their replacements (each must
/// occur once), and the file of `harness/` appended to it.
pub struct Source {
    pub path: &'static str,
    pub replace: &'static [(&'static str, &'static str)],
    pub probe: &'static str,
}

pub const FRAME_RS: Source = Source { path: "mem/frame.rs", replace: &[], probe: "frame_probe.rs" };

pub const MMU_RS: Source = Source {
    path: "arch/mmu.rs",
    replace: &[
        ("use core::arch::asm;\n", "use crate::recorder::asm;\n"),
        // An ELF section name, which macOS refuses.
        ("#[link_section = \".data.pt_boot_l3\"]\n", "\n"),
    ],
    probe: "mmu_probe.rs",
};

pub struct Compiled {
    exe: PathBuf,
}

/// Numbers separated by spaces.
pub fn join(v: &[u64]) -> String {
    v.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")
}

impl Compiled {
    /// Compile `sources` and the harness `main` in `dir` (created if
    /// needed).
    pub fn build(dir: &Path, main: &str, sources: &[Source], b: Board, ov: Overflow) -> Result<Compiled, String> {
        let root = arm64_validate::model::root();
        let read = |p: &str| std::fs::read_to_string(root.join(p)).map_err(|e| format!("{p}: {e}"));
        let write = |n: &str, s: String| {
            let p = dir.join(n);
            std::fs::create_dir_all(p.parent().expect("in `dir`")).map_err(|e| e.to_string())?;
            std::fs::write(p, s).map_err(|e| format!("{n}: {e}"))
        };
        for s in sources {
            let mut text = read(&format!("rust/tests/ptos-src/src/{}", s.path))?;
            for (from, to) in s.replace {
                if text.matches(from).count() != 1 {
                    return Err(format!("{}: expected `{}` once", s.path, from.trim()));
                }
                text = text.replace(from, to);
            }
            write(s.path, text + &read(&format!("rust/validate/harness/{}", s.probe))?)?;
        }
        let text = read("rust/validate/harness/kernel.rs")? + &read(&format!("rust/validate/harness/{main}.rs"))?;
        let text = text
            .replace("@RAM_START@", &b.ram_start.to_string())
            .replace("@RAM_END@", &b.ram_end.to_string());
        write("main.rs", text)?;
        // `debug_assert!` follows the overflow checks, as in Cargo's
        // profiles and in the translation.
        let flags: &[&str] = match ov {
            Overflow::Panic => &["-Copt-level=0", "-Coverflow-checks=on", "-Cdebug-assertions=on"],
            Overflow::Wrap => &["-Copt-level=3", "-Coverflow-checks=off", "-Cdebug-assertions=off"],
        };
        let exe = dir.join(main);
        let out = Command::new(std::env::var_os("RUSTC").unwrap_or("rustc".into()))
            .args(["--edition=2021", "--cap-lints=allow", "--cfg", main, "-o"])
            .arg(&exe)
            .args(flags)
            .arg(dir.join("main.rs"))
            .output()
            .map_err(|e| format!("rustc: {e}"))?;
        if !out.status.success() {
            return Err(String::from_utf8_lossy(&out.stderr).into_owned());
        }
        Ok(Compiled { exe })
    }

    /// Run the harness on `input`: the rows of each sequence, and the lines
    /// printed before the first.
    pub fn run(&self, input: String) -> Result<(Vec<String>, Vec<Rows>), String> {
        // Kept to replay a failure by hand.
        std::fs::write(self.exe.with_extension("input"), &input).map_err(|e| e.to_string())?;
        let mut child = Command::new(&self.exe)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("{}: {e}", self.exe.display()))?;
        let mut stdin = child.stdin.take().expect("piped");
        let expected = input.lines().filter(|l| l.starts_with("sequence")).count();
        let feed = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        let fed = feed.join().expect("writer thread");
        if !out.status.success() {
            return Err(format!("the compiled code ended with {}", out.status));
        }
        fed.map_err(|e| e.to_string())?;
        let (mut head, mut all): (Vec<String>, Vec<Rows>) = (vec![], vec![]);
        for line in String::from_utf8(out.stdout).map_err(|e| e.to_string())?.lines() {
            if line == "sequence" {
                all.push(vec![]);
            } else if let Some(rows) = all.last_mut() {
                let row = line.split(' ').map(|x| x.parse().map_err(|_| format!("bad line {line}")));
                rows.push(row.collect::<Result<_, _>>()?);
            } else {
                head.push(line.into());
            }
        }
        if all.len() != expected { Err("missing sequences".into()) } else { Ok((head, all)) }
    }
}
