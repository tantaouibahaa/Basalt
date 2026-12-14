//! Corpus tests: good files parse cleanly and round-trip through the
//! printer; broken files produce the expected diagnostics and still recover
//! the following declarations; random mutations never panic or hang.

use std::path::Path;
use std::time::{Duration, Instant};

use syntax::{LineIndex, Module, lex, parse_file, parse_file_with_tokens, parse_term, printer};

fn read_dir(dir: &str) -> Vec<(String, String)> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(dir);
    let mut out: Vec<(String, String)> = std::fs::read_dir(&path)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "lean"))
        .map(|p| {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            (name, std::fs::read_to_string(&p).unwrap())
        })
        .collect();
    out.sort();
    out
}

/// Removes `@start..end` span annotations from a Debug rendering.
fn strip_spans(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '@' && chars.peek().is_some_and(|d| d.is_ascii_digit()) {
            while chars
                .peek()
                .is_some_and(|d| d.is_ascii_digit() || *d == '.')
            {
                chars.next();
            }
            out.push('@');
        } else {
            out.push(c);
        }
    }
    out
}

fn ast_key(m: &Module) -> String {
    strip_spans(&format!("{:#?}", m.commands))
}

fn render_diags(src: &str, diags: &[syntax::Diagnostic]) -> String {
    let index = LineIndex::new(src);
    diags
        .iter()
        .map(|d| d.render(&index))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn good_corpus_parses_without_diagnostics() {
    let files = read_dir("cases");
    assert!(
        files.len() >= 25,
        "expected at least 25 good files, found {}",
        files.len()
    );
    for (name, src) in &files {
        let (m, diags) = parse_file(src);
        assert!(diags.is_empty(), "{name}:\n{}", render_diags(src, &diags));
        assert!(!m.commands.is_empty(), "{name}: no commands");
    }
}

#[test]
fn good_corpus_round_trips() {
    for (name, src) in read_dir("cases") {
        let (m1, _) = parse_file(&src);
        let printed = printer::print_module(&m1);
        let (m2, diags) = parse_file(&printed);
        assert!(
            diags.is_empty(),
            "{name}: printed form has diagnostics:\n{}\n---\n{printed}",
            render_diags(&printed, &diags)
        );
        let (k1, k2) = (ast_key(&m1), ast_key(&m2));
        if k1 != k2 {
            let line = k1
                .lines()
                .zip(k2.lines())
                .position(|(a, b)| a != b)
                .unwrap_or(0);
            let ctx = |k: &str| {
                k.lines()
                    .skip(line.saturating_sub(8))
                    .take(16)
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            panic!(
                "{name}: AST changed after printing (line {line} of debug output)\n--- original:\n{}\n--- reparsed:\n{}\n--- printed:\n{printed}",
                ctx(&k1),
                ctx(&k2)
            );
        }
        assert_eq!(
            printer::print_module(&m2),
            printed,
            "{name}: printing is not idempotent"
        );
    }
}

#[test]
fn token_stream_is_lossless() {
    for dir in ["cases", "broken"] {
        for (name, src) in read_dir(dir) {
            for tokens in [lex(&src).0, parse_file_with_tokens(&src).1] {
                let mut pos = 0;
                let mut rebuilt = String::new();
                for t in &tokens {
                    assert_eq!(t.span.start, pos, "{name}: gap before token {t:?}");
                    rebuilt.push_str(t.span.text(&src));
                    pos = t.span.end;
                }
                assert_eq!(rebuilt, src, "{name}");
            }
        }
    }
}

#[test]
fn broken_corpus_recovers() {
    let files = read_dir("broken");
    assert!(
        files.len() >= 12,
        "expected at least 12 broken files, found {}",
        files.len()
    );
    for (name, src) in &files {
        let mut expected_errors = Vec::new();
        let mut expected_decls = Vec::new();
        for line in src.lines() {
            if let Some(rest) = line.strip_prefix("-- expect-error:") {
                expected_errors.push(rest.trim().to_string());
            } else if let Some(rest) = line.strip_prefix("-- expect-decls:") {
                expected_decls.extend(rest.split_whitespace().map(str::to_string));
            }
        }
        assert!(
            !expected_errors.is_empty(),
            "{name}: missing expect-error header"
        );
        let (m, diags) = parse_file(src);
        let index = LineIndex::new(src);
        let mut got: Vec<String> = diags
            .iter()
            .map(|d| index.line_col(d.span.start).to_string())
            .collect();
        got.dedup();
        assert_eq!(
            got,
            expected_errors,
            "{name}: diagnostics:\n{}",
            render_diags(src, &diags)
        );
        assert_eq!(
            m.decl_names(),
            expected_decls,
            "{name}: recovered declarations"
        );
    }
}

/// A small xorshift generator, so that the fuzz test is reproducible
/// without extra dependencies.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next() % n as u64) as usize
        }
    }
}

const SNIPPETS: &[&str] = &[
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    "⟨",
    "⟩",
    "⦃",
    "‹",
    "«",
    ":=",
    ":",
    "|",
    "=>",
    "by",
    "fun",
    "λ",
    "∀",
    "∃",
    "def ",
    "theorem ",
    "\n",
    "\n  ",
    " ",
    "--",
    "/-",
    "-/",
    "/--",
    "\"",
    "'",
    "@[",
    "·",
    ".",
    ",",
    ";",
    "<;>",
    "match ",
    "with",
    "let ",
    "have ",
    "calc",
    "where",
    "_",
    "?",
    "@",
    "#check",
    "→",
    "+",
    "*",
    "=",
    "end",
    "infixl:65 \" ⊕ \" => f\n",
    "notation \"‖\" x \"‖\" => f x\n",
    "mutual\n",
    "induction n with\n  | a => b",
    "\\",
    "¤",
    "0x",
    "Type*",
    ".{",
    "⁻¹",
    "`",
    "do ",
    "\n  let x ← ",
    "←",
    "(← ",
    " in\n",
    "macro_rules\n  | ",
    "syntax \"⊞\" term : term\n",
    "Σ ",
    "×",
    "∀ x ∈ s, ",
    "{x | ",
    "1_0",
    "_",
    "if let ",
    "let rec ",
    "(motive := ",
    "open X (",
    "export ",
    ".1",
    "return ",
    "else ",
    "!",
    "-",
];

fn mutate(rng: &mut Rng, src: &str) -> String {
    let mut s = src.to_string();
    for _ in 0..1 + rng.below(3) {
        let chars: Vec<char> = s.chars().collect();
        let n = chars.len();
        let i = rng.below(n + 1);
        let mut out: Vec<char> = Vec::with_capacity(n + 16);
        match rng.below(7) {
            0 => {
                let j = (i + 1 + rng.below(20)).min(n);
                out.extend(&chars[..i]);
                out.extend(&chars[j..]);
            }
            1 => {
                out.extend(&chars[..i]);
                out.extend(SNIPPETS[rng.below(SNIPPETS.len())].chars());
                out.extend(&chars[i..]);
            }
            2 => {
                let j = (i + rng.below(40)).min(n);
                out.extend(&chars[..j]);
                out.extend(&chars[i..j]);
                out.extend(&chars[j..]);
            }
            3 => {
                // Replace a character with a random byte value (as a char).
                out.extend(&chars[..i]);
                out.push(char::from((rng.next() % 128) as u8));
                if i < n {
                    out.extend(&chars[i + 1..]);
                }
            }
            4 => {
                out.extend(&chars[..i]);
            }
            _ => {
                // Token-level: delete or duplicate a significant token.
                let toks: Vec<_> = lex(&s)
                    .0
                    .into_iter()
                    .filter(|t| !t.kind.is_trivia())
                    .collect();
                if toks.is_empty() {
                    out.extend(&chars);
                } else {
                    let t = toks[rng.below(toks.len())];
                    let (a, b) = (t.span.start as usize, t.span.end as usize);
                    let text = &s[a..b];
                    let mut r = String::new();
                    r.push_str(&s[..a]);
                    if rng.below(2) == 0 {
                        r.push_str(text);
                        r.push(' ');
                        r.push_str(text);
                    }
                    r.push_str(&s[b..]);
                    out.extend(r.chars());
                }
            }
        }
        s = out.into_iter().collect();
    }
    s
}

fn check_parse(src: &str) {
    let start = Instant::now();
    let (m, diags) = parse_file(src);
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_secs(2),
        "parse took {elapsed:?} on:\n{src}"
    );
    let index = LineIndex::new(src);
    for d in &diags {
        assert!(
            d.span.start <= d.span.end && d.span.end as usize <= src.len(),
            "bad span {d:?}"
        );
        assert!(
            src.is_char_boundary(d.span.start as usize),
            "span not on a char boundary: {d:?}"
        );
        let _ = index.line_col(d.span.start);
    }
    let printed = printer::print_module(&m);
    // Whatever parses cleanly must also round-trip through the printer.
    if diags.is_empty() {
        let (m2, d2) = parse_file(&printed);
        if let Ok(path) = std::env::var("FUZZ_DUMP")
            && (!d2.is_empty() || ast_key(&m) != ast_key(&m2))
        {
            std::fs::write(path, src).unwrap();
        }
        assert!(
            d2.is_empty() && ast_key(&m) == ast_key(&m2),
            "mutated input does not round-trip:\n{src}\n--- printed:\n{printed}\n--- diagnostics: {d2:?}"
        );
    }
}

#[test]
fn fuzzed_corpus_never_panics() {
    // `FUZZ_ITERS` and `FUZZ_SEED` allow longer or different runs locally.
    let iters: usize = std::env::var("FUZZ_ITERS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(40);
    let seed: u64 = std::env::var("FUZZ_SEED")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0x9e37_79b9_7f4a_7c15);
    let mut rng = Rng(seed.max(1));
    let files = read_dir("cases");
    for (_, src) in &files {
        for _ in 0..iters {
            let mutated = mutate(&mut rng, src);
            check_parse(&mutated);
            // Also feed a random slice to the term parser.
            let chars: Vec<char> = mutated.chars().collect();
            let a = rng.below(chars.len() + 1);
            let b = (a + rng.below(200)).min(chars.len());
            let slice: String = chars[a..b].iter().collect();
            let _ = parse_term(&slice);
        }
    }
}

#[test]
fn pathological_inputs_terminate() {
    let deep_parens = "def x := ".to_string() + &"(".repeat(5000) + &")".repeat(5000);
    let deep_brackets = "#check ".to_string() + &"⟨[{".repeat(2000);
    let deep_fun = "def x := ".to_string() + &"fun x => ".repeat(3000) + "x";
    let deep_by = "theorem t : p := by\n".to_string() + &"  · ".repeat(2000) + "rfl";
    let deep_ops = "def x := ".to_string() + &"1 + ".repeat(20000) + "1";
    let deep_neg = "def x := ".to_string() + &"¬".repeat(5000) + "p";
    let long_line = "def x := ".to_string() + &"a ".repeat(50000);
    let unclosed = "def x := (".repeat(2000);
    for src in [
        deep_parens,
        deep_brackets,
        deep_fun,
        deep_by,
        deep_ops,
        deep_neg,
        long_line,
        unclosed,
    ] {
        check_parse(&src);
    }
    for src in [
        "",
        "(",
        ")",
        "def",
        "by",
        ":=",
        "|",
        "end",
        "/-",
        "\"",
        "'",
        "«",
        "@[",
        "mutual",
        "⟨",
        "· ·",
        "infixl:65",
    ] {
        check_parse(src);
        let _ = parse_term(src);
    }
}
