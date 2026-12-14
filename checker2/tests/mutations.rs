//! Robustness: random token-level mutations of the case files never make
//! the checker panic (a panic would surface as the thread-failure RESOURCE).

use checker2::{Verdict, check_export};
use std::path::PathBuf;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

#[test]
fn mutated_files_never_crash() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/cases");
    let mut files: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    let mut rng = Rng(7);
    let mut runs = 0;
    for path in files {
        let Ok(text) = std::fs::read_to_string(&path) else { continue };
        let lines: Vec<&str> = text.lines().collect();
        for _ in 0..40 {
            let mut ls: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
            let i = 2 + (rng.next() as usize) % (ls.len() - 2);
            let mut toks: Vec<String> = ls[i].split(' ').map(String::from).collect();
            if toks.len() > 1 {
                let j = 1 + (rng.next() as usize) % (toks.len() - 1);
                match rng.next() % 3 {
                    0 => toks[j] = (rng.next() % 40).to_string(),
                    1 => toks[j] = ["d", "R", "0", "1", "\"x\""][(rng.next() % 5) as usize].to_string(),
                    _ => {
                        toks.remove(j);
                    }
                }
            }
            ls[i] = toks.join(" ");
            let mutated = ls.join("\n") + "\n";
            let v = check_export(&mutated);
            assert!(
                !matches!(&v, Verdict::Resource { line: 0, .. }),
                "{}: line {} mutated to {:?} crashed the checker",
                path.display(),
                i + 1,
                ls[i]
            );
            runs += 1;
        }
    }
    assert!(runs > 1000);
}
