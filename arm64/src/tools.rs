//! Locating and running the external tools the oracle uses (`llvm-mc`,
//! `clang`, `qemu-system-aarch64`).

use std::path::PathBuf;
use std::process::{Command, Stdio};

/// Find `name`: `$ARM64_<NAME>` (upper-cased, `-` as `_`), then `PATH`, then
/// the Homebrew LLVM and QEMU locations.
pub fn find(name: &str) -> Option<PathBuf> {
    let var = format!("ARM64_{}", name.to_uppercase().replace('-', "_"));
    if let Ok(p) = std::env::var(&var) {
        return Some(PathBuf::from(p));
    }
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let p = dir.join(name);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    for dir in ["/opt/homebrew/opt/llvm/bin", "/opt/homebrew/bin", "/usr/local/opt/llvm/bin", "/usr/local/bin"] {
        let p = PathBuf::from(dir).join(name);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

/// Assemble `src` (one instruction per line) with `llvm-mc --show-encoding`
/// and return the encodings in order.
pub fn llvm_mc_encode(llvm_mc: &std::path::Path, src: &str) -> Result<Vec<u32>, String> {
    use std::io::Write;
    let mut child = Command::new(llvm_mc)
        .args(["-triple=aarch64", "-mattr=+v8a", "--show-encoding"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawning llvm-mc: {e}"))?;
    let mut stdin = child.stdin.take().unwrap();
    let src = src.to_string();
    let writer = std::thread::spawn(move || stdin.write_all(src.as_bytes()));
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    writer.join().unwrap().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("llvm-mc failed:\n{}", String::from_utf8_lossy(&out.stderr)));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut encs = vec![];
    for line in text.lines() {
        if let Some(i) = line.find("encoding: [") {
            let bytes: Vec<u8> = line[i + 11..]
                .trim_end_matches(']')
                .split(',')
                .map(|b| u8::from_str_radix(b.trim().trim_start_matches("0x"), 16).unwrap())
                .collect();
            encs.push(u32::from_le_bytes(bytes.try_into().map_err(|_| format!("bad encoding line: {line}"))?));
        }
    }
    Ok(encs)
}

/// The C compiler used to assemble and link the native runner (Mach-O):
/// `$ARM64_CLANG`, else Xcode's `/usr/bin/clang`, else any `clang`.
pub fn find_clang() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("ARM64_CLANG") {
        return Some(PathBuf::from(p));
    }
    let xcode = PathBuf::from("/usr/bin/clang");
    if xcode.is_file() {
        return Some(xcode);
    }
    find("clang")
}
