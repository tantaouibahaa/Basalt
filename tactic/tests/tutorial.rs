//! The tutorial `docs/tutorial.md` is checked.
//!
//! - Every ```` ```lean ```` block is elaborated as a file of its own, after
//!   the standard library built into `basalt` (as `basalt FILE` does). The
//!   info string may name the file (```` ```lean first.lean ````) and add
//!   flags:
//!   - no flag: the block has no errors, and its export (the Prelude's
//!     declarations included, as `basalt --export` writes it) is accepted
//!     by `export::replay` and by `checker2`, with standard axioms only;
//!   - `nonstandard-axiom`: the same, but the export has a non-standard
//!     axiom;
//!   - `error`: the block has errors. It must be named, and a ```` ```console ````
//!     block must run `basalt` on it, so that the tutorial states the error.
//! - Every ```` ```console ```` block is a session: each `$ ` line runs
//!   `basalt FILE [--export OUT]`, `basalt-replay [--strict] OUT` or
//!   `checker2 OUT` on the named blocks and the exports written earlier in
//!   the tutorial, and the lines after it must be what the tool prints. In
//!   the expected output, a line `...` stands for any number of lines, and
//!   `...` within a line for any text.
//! - The `cargo install` commands in ```` ```sh ```` blocks name packages
//!   and directories of this workspace.

mod common;

use common::{big_stack, root};
use std::collections::HashMap;

struct Block {
    /// 1-based line of the opening fence in `docs/tutorial.md`.
    line: usize,
    lang: String,
    args: Vec<String>,
    body: String,
}

fn blocks(md: &str) -> Vec<Block> {
    let mut out = Vec::new();
    let mut lines = md.lines().enumerate();
    while let Some((i, l)) = lines.next() {
        let Some(info) = l.strip_prefix("```") else { continue };
        let mut words = info.split_whitespace().map(str::to_string);
        let lang = words.next().unwrap_or_default();
        let args: Vec<String> = words.collect();
        let mut body = String::new();
        let mut closed = false;
        for (_, l) in lines.by_ref() {
            if l.starts_with("```") {
                closed = true;
                break;
            }
            body.push_str(l);
            body.push('\n');
        }
        assert!(closed, "docs/tutorial.md:{}: unclosed code block", i + 1);
        out.push(Block { line: i + 1, lang, args, body });
    }
    out
}

/// A Lean block elaborated as `basalt` does: the rendered messages (as
/// `basalt` prints them, `name:line:col: …`), whether there were errors,
/// and the export.
struct Elaborated {
    lines: Vec<String>,
    has_errors: bool,
    export: String,
    decls: usize,
}

fn elaborate(name: &str, src: &str) -> Elaborated {
    let mut fe = tactic::frontend();
    fe.embedded_modules = tactic::stdlib::embedded_modules();
    fe.imported.insert("Prelude".to_string());
    let prelude = fe.process_source(tactic::stdlib::PRELUDE);
    assert!(prelude.iter().all(|m| !m.is_error()), "the built-in Prelude has errors");
    let msgs = fe.process_source(src);
    let idx = syntax::LineIndex::new(src);
    let lines = msgs
        .iter()
        .flat_map(|m| format!("{name}:{}", m.render(&idx)).lines().map(str::to_string).collect::<Vec<_>>())
        .collect();
    let has_errors = msgs.iter().any(|m| m.is_error());
    let export = if has_errors { String::new() } else { export::try_write(&fe.decls, Some(&fe.env)).expect("export") };
    Elaborated { lines, has_errors, export, decls: fe.decls.len() }
}

/// What `basalt-replay [--strict] FILE` prints (`export/src/main.rs`).
fn basalt_replay(text: &str, strict: bool) -> Vec<String> {
    let opts = export::Options { strict_axioms: strict, ..Default::default() };
    let v = export::replay_bytes(text.as_bytes(), &opts).0;
    let mut out = vec![v.outcome.to_string()];
    if v.is_accept() {
        out.push(format!("declarations: {}", v.decls_checked));
    }
    out.push(format!("axioms: {} ({} non-standard)", v.axioms.len(), v.nonstandard_axioms().count()));
    for a in &v.axioms {
        let tag = if a.standard { "standard" } else { "NON-STANDARD" };
        out.push(format!("  {tag} axiom: {} : {}", a.name, a.ty));
    }
    for m in &v.mismatches {
        out.push(format!("expected-mismatch line {}: `{}`: {}", m.line, m.name, m.msg));
    }
    out
}

/// What `checker2 FILE` prints (`checker2/src/main.rs`).
fn checker2(text: &str) -> Vec<String> {
    let r = checker2::check_export_bytes(text.as_bytes());
    let mut out = vec![r.verdict.to_string()];
    if r.verdict == checker2::Verdict::Accept {
        out.push(format!("declarations: {}", r.declarations));
        out.extend(r.nonstandard_axioms.iter().map(|a| format!("non-standard axiom: {a}")));
    }
    out.extend(r.expected_mismatches.iter().map(|m| format!("expected-mismatch: {m}")));
    out
}

/// `pat` with `...` matching any text.
fn line_matches(pat: &str, s: &str) -> bool {
    let parts: Vec<&str> = pat.split("...").collect();
    if parts.len() == 1 {
        return pat == s;
    }
    let (first, last) = (parts[0], parts[parts.len() - 1]);
    if !s.starts_with(first) || s.len() < first.len() + last.len() || !s.ends_with(last) {
        return false;
    }
    let mut rest = &s[first.len()..s.len() - last.len()];
    for p in &parts[1..parts.len() - 1] {
        match rest.find(p) {
            Some(i) => rest = &rest[i + p.len()..],
            None => return false,
        }
    }
    true
}

/// `pats` against `lines`, a pattern line `...` matching any number of lines.
fn lines_match(pats: &[String], lines: &[String]) -> bool {
    match pats.split_first() {
        None => lines.is_empty(),
        Some((p, rest)) if p == "..." => (0..=lines.len()).any(|k| lines_match(rest, &lines[k..])),
        Some((p, rest)) => lines.split_first().is_some_and(|(l, ls)| line_matches(p, l) && lines_match(rest, ls)),
    }
}

/// Run a console session's command; its output lines.
fn run_command(
    at: &str,
    cmd: &str,
    files: &HashMap<String, Elaborated>,
    exports: &mut HashMap<String, String>,
) -> Vec<String> {
    let words: Vec<&str> = cmd.split_whitespace().collect();
    match words.as_slice() {
        ["basalt", file, rest @ ..] => {
            let e = files.get(*file).unwrap_or_else(|| panic!("{at}: no ```lean {file} block before this command"));
            let mut out = e.lines.clone();
            match rest {
                [] => {}
                ["--export", target] => {
                    if e.has_errors {
                        out.push("basalt: not exporting because of errors".to_string());
                    } else {
                        exports.insert(target.to_string(), e.export.clone());
                    }
                }
                _ => panic!("{at}: unsupported basalt arguments in `{cmd}`"),
            }
            out
        }
        ["basalt-replay", args @ .., file] => {
            let strict = match args {
                [] => false,
                ["--strict"] => true,
                _ => panic!("{at}: unsupported basalt-replay arguments in `{cmd}`"),
            };
            let text = exports.get(*file).unwrap_or_else(|| panic!("{at}: {file} was not exported before this command"));
            basalt_replay(text, strict)
        }
        ["checker2", file] => {
            let text = exports.get(*file).unwrap_or_else(|| panic!("{at}: {file} was not exported before this command"));
            checker2(text)
        }
        _ => panic!("{at}: unsupported command `{cmd}`"),
    }
}

#[test]
fn tutorial_examples_and_outputs() {
    let md = std::fs::read_to_string(root().join("docs/tutorial.md")).expect("docs/tutorial.md");
    big_stack(move || {
        let blocks = blocks(&md);
        let mut files: HashMap<String, Elaborated> = HashMap::new();
        let mut exports: HashMap<String, String> = HashMap::new();
        let mut error_blocks: Vec<String> = Vec::new();
        let mut run_files: Vec<String> = Vec::new();
        let mut failures: Vec<String> = Vec::new();
        let (mut nlean, mut ncommands) = (0, 0);
        for b in &blocks {
            let at = format!("docs/tutorial.md:{}", b.line);
            match b.lang.as_str() {
                "lean" => {
                    nlean += 1;
                    let (mut name, mut error, mut nonstandard) = (None, false, false);
                    for a in &b.args {
                        match a.as_str() {
                            "error" => error = true,
                            "nonstandard-axiom" => nonstandard = true,
                            f if f.ends_with(".lean") && name.is_none() => name = Some(f.to_string()),
                            _ => panic!("{at}: unknown block argument `{a}`"),
                        }
                    }
                    let shown = name.clone().unwrap_or_else(|| format!("block at line {}", b.line));
                    let e = elaborate(&shown, &b.body);
                    if error {
                        let n = name.clone().unwrap_or_else(|| panic!("{at}: an `error` block must be named"));
                        if !e.has_errors {
                            failures.push(format!("{at}: {n} is marked `error` but is accepted"));
                        }
                        error_blocks.push(n);
                    } else if e.has_errors {
                        failures.push(format!("{at}: {shown} has errors:\n  {}", e.lines.join("\n  ")));
                    } else {
                        let v = export::replay(&e.export);
                        if !v.is_accept() {
                            failures.push(format!("{at}: export::replay: {}", v.outcome));
                        }
                        assert_eq!(v.decls_checked, e.decls, "{at}");
                        let r = checker2::check_export_report(&e.export);
                        if r.verdict != checker2::Verdict::Accept {
                            failures.push(format!("{at}: checker2: {}", r.verdict));
                        }
                        let nonstd = v.nonstandard_axioms().count();
                        if nonstandard != (nonstd > 0) || nonstandard != !r.nonstandard_axioms.is_empty() {
                            failures.push(format!(
                                "{at}: non-standard axioms: export::replay {nonstd}, checker2 {:?}, block marked {nonstandard}",
                                r.nonstandard_axioms
                            ));
                        }
                    }
                    if let Some(n) = name {
                        assert!(files.insert(n.clone(), e).is_none(), "{at}: a second block named {n}");
                    }
                }
                "console" => {
                    let mut lines = b.body.lines().enumerate().peekable();
                    while let Some((i, l)) = lines.next() {
                        let at = format!("docs/tutorial.md:{}", b.line + 1 + i);
                        let cmd = l.strip_prefix("$ ").unwrap_or_else(|| panic!("{at}: expected a `$ ` command"));
                        let mut expected = Vec::new();
                        while let Some((_, l)) = lines.next_if(|(_, l)| !l.starts_with("$ ")) {
                            expected.push(l.to_string());
                        }
                        ncommands += 1;
                        if let Some(f) = cmd.strip_prefix("basalt ").and_then(|r| r.split_whitespace().next()) {
                            run_files.push(f.to_string());
                        }
                        let actual = run_command(&at, cmd, &files, &mut exports);
                        if !lines_match(&expected, &actual) {
                            failures.push(format!(
                                "{at}: `{cmd}` printed\n  {}\nbut the tutorial shows\n  {}",
                                actual.join("\n  "),
                                expected.join("\n  ")
                            ));
                        }
                    }
                }
                "sh" => {
                    for l in b.body.lines() {
                        let Some(rest) = l.strip_prefix("cargo install ") else { continue };
                        let words: Vec<&str> = rest.split_whitespace().collect();
                        for (i, w) in words.iter().enumerate() {
                            if words.get(i.wrapping_sub(1)) == Some(&"--path") {
                                assert!(root().join(w).join("Cargo.toml").is_file(), "{at}: no crate at `{w}`");
                            } else if w.starts_with("basalt-") {
                                let found = ["tactic", "export", "checker2", "lsp"].iter().any(|d| {
                                    std::fs::read_to_string(root().join(d).join("Cargo.toml"))
                                        .is_ok_and(|t| t.contains(&format!("name = \"{w}\"")))
                                });
                                assert!(found, "{at}: no package `{w}`");
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        for n in &error_blocks {
            if !run_files.contains(n) {
                failures.push(format!("{n} is marked `error`, but no console block shows its error"));
            }
        }
        assert!(nlean >= 8 && ncommands >= 8, "too few examples found: {nlean} Lean blocks, {ncommands} commands");
        assert!(failures.is_empty(), "docs/tutorial.md:\n{}", failures.join("\n\n"));
    });
}

#[test]
fn output_patterns() {
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    assert!(line_matches("declarations: ...", "declarations: 520"));
    assert!(line_matches("a ... c ... e", "a b c d e"));
    assert!(!line_matches("a ... c", "a b"));
    assert!(!line_matches("ab...ba", "aba"));
    assert!(lines_match(&s(&["x", "...", "z"]), &s(&["x", "z"])));
    assert!(lines_match(&s(&["x", "...", "z"]), &s(&["x", "y", "y", "z"])));
    assert!(!lines_match(&s(&["x", "z"]), &s(&["x", "y", "z"])));
    assert!(!lines_match(&s(&["x"]), &s(&["x", "y"])));
}
