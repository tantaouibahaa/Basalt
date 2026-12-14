//! Mutation fuzzing: random mutations of valid exports must give `Ok` or
//! `Err` from the reader (and a verdict from replay), never a panic or a hang.

mod common;
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// xorshift64*: small, seeded, reproducible.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

const SNIPPETS: &[&str] = &[
    " ", "  ", "\n", "\r", "\t", "\"", "\\", "\\u{", "}", "0", "1", "9", "4294967295", "4294967296",
    "18446744073709551616", "#", "END", "EXPECTED", "QUOT", "FEAT x", "IND", "EV", "XREC", "α", "\u{feff}", "\u{0}",
    "-", "d", "i", "R", "type",
];

fn mutate(rng: &mut Rng, text: &str) -> String {
    let mut lines: Vec<String> = text.split_inclusive('\n').map(str::to_string).collect();
    let rounds = 1 + rng.below(3);
    for _ in 0..rounds {
        if lines.is_empty() {
            lines.push(String::new());
        }
        let i = rng.below(lines.len());
        match rng.below(10) {
            0 => {
                lines.remove(i);
            }
            1 => {
                let l = lines[i].clone();
                lines.insert(rng.below(lines.len() + 1), l);
            }
            2 => {
                let j = rng.below(lines.len());
                lines.swap(i, j);
            }
            3 | 4 => {
                // Change one token to a nearby or random number.
                let mut toks: Vec<String> = lines[i].trim_end_matches('\n').split(' ').map(str::to_string).collect();
                let t = rng.below(toks.len());
                toks[t] = match (toks[t].parse::<u64>(), rng.below(3)) {
                    (Ok(v), 0) => v.wrapping_add(1).to_string(),
                    (Ok(v), 1) => v.saturating_sub(1).to_string(),
                    _ => rng.below(64).to_string(),
                };
                lines[i] = toks.join(" ") + "\n";
            }
            5 => {
                // Insert a snippet at a random character boundary.
                let l = &mut lines[i];
                let b: Vec<usize> = l.char_indices().map(|(k, _)| k).chain([l.len()]).collect();
                let at = *rng.pick(&b);
                l.insert_str(at, rng.pick(SNIPPETS));
            }
            6 => {
                // Delete a character.
                let l = &mut lines[i];
                if let Some((k, _)) = l.char_indices().nth(rng.below(l.chars().count())) {
                    l.remove(k);
                }
            }
            7 => {
                // Drop the last token.
                let l = lines[i].trim_end_matches('\n');
                if let Some(k) = l.rfind(' ') {
                    lines[i] = format!("{}\n", &l[..k]);
                }
            }
            8 => {
                // Truncate the file.
                lines.truncate(i);
            }
            _ => {
                // Duplicate a token.
                let l = lines[i].trim_end_matches('\n').to_string();
                let toks: Vec<&str> = l.split(' ').collect();
                let t = rng.below(toks.len());
                let mut v = toks.clone();
                v.insert(t, toks[t]);
                lines[i] = v.join(" ") + "\n";
            }
        }
    }
    lines.concat()
}

fn corpus() -> Vec<String> {
    let lib = library();
    let env = kernel_env(&lib);
    let we = worked_example();
    vec![golden(), export::write(&lib, Some(&env)), export::write(&we, None)]
}

/// `n`, scaled by the `FUZZ_SCALE` environment variable (default 1).
fn iters(n: usize) -> usize {
    n * std::env::var("FUZZ_SCALE").ok().and_then(|s| s.parse().ok()).unwrap_or(1)
}

fn check<T>(what: &str, input: &str, f: impl FnOnce() -> T) -> T {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(v) => v,
        Err(_) => panic!("{what} panicked on input:\n{input}"),
    }
}

#[test]
fn fuzz_read() {
    let corpus = corpus();
    let mut rng = Rng(0x5eed_1234_abcd_0001 ^ iters(1) as u64);
    let (mut ok, mut err) = (0, 0);
    for _ in 0..iters(20_000) {
        let base = rng.pick(&corpus).clone();
        let m = mutate(&mut rng, &base);
        match check("read", &m, || export::read(&m)) {
            Ok(e) => {
                ok += 1;
                // Whatever reads must write back and read again identically.
                let infos: Vec<_> = e.expected.iter().map(|x| x.info.clone()).collect();
                let w = export::write_parts(&e.decls, e.has_expected.then_some(&infos[..])).unwrap();
                let e2 = export::read(&w).unwrap();
                assert!(decls_identical(&e.decls, &e2.decls));
            }
            Err(_) => err += 1,
        }
        let bytes = m.as_bytes();
        let mut bytes = bytes.to_vec();
        if !bytes.is_empty() {
            let k = rng.below(bytes.len());
            bytes[k] = rng.next() as u8;
            let _ = check("read_bytes", &m, || export::read_bytes(&bytes));
        }
    }
    assert!(ok > 100 && err > 1000, "ok {ok}, err {err}");
}

#[test]
fn fuzz_replay() {
    let corpus = corpus();
    let mut rng = Rng(0x5eed_1234_abcd_0002 ^ iters(1) as u64);
    let mut accepts = 0;
    for _ in 0..iters(1_500) {
        let base = rng.pick(&corpus).clone();
        let m = mutate(&mut rng, &base);
        let v = check("replay", &m, || export::replay(&m));
        accepts += v.is_accept() as usize;
    }
    assert!(accepts > 10, "accepts {accepts}");
}
