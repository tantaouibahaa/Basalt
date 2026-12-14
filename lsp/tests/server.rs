//! End-to-end test: spawn `prover-lsp`, speak JSON-RPC over its pipes.

use prover_lsp::json::{Value, obj};
use prover_lsp::rpc::{self, Frame};
use std::io::{BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::{Duration, Instant};

const TIMEOUT: Duration = Duration::from_secs(120);

struct Client {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Value>,
    /// Messages received but not consumed yet.
    backlog: Vec<Value>,
    next_id: i64,
}

impl Client {
    fn spawn() -> Client {
        let mut child = Command::new(env!("CARGO_BIN_EXE_prover-lsp"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .env_remove("PROVER_PRELUDE")
            .spawn()
            .expect("spawn prover-lsp");
        let stdin = child.stdin.take().expect("stdin");
        let stdout = child.stdout.take().expect("stdout");
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let mut r = BufReader::new(stdout);
            while let Ok(Frame::Body(b)) = rpc::read_frame(&mut r) {
                let v = Value::parse(std::str::from_utf8(&b).expect("utf8")).expect("server sent valid JSON");
                if tx.send(v).is_err() {
                    return;
                }
            }
        });
        Client { child, stdin, rx, backlog: Vec::new(), next_id: 1 }
    }

    fn send_raw(&mut self, body: &str) {
        write!(self.stdin, "Content-Length: {}\r\n\r\n{body}", body.len()).expect("write");
        self.stdin.flush().expect("flush");
    }

    fn send(&mut self, v: &Value) {
        rpc::write_frame(&mut self.stdin, v).expect("write");
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&rpc::notification(method, params));
    }

    fn request_async(&mut self, method: &str, params: Value) -> i64 {
        let id = self.next_id;
        self.next_id += 1;
        let msg = obj([
            ("jsonrpc", Value::from("2.0")),
            ("id", Value::from(id)),
            ("method", Value::from(method)),
            ("params", params),
        ]);
        self.send(&msg);
        id
    }

    /// The first message (in arrival order) satisfying `pred`.
    fn wait_for(&mut self, what: &str, pred: impl Fn(&Value) -> bool) -> Value {
        if let Some(i) = self.backlog.iter().position(&pred) {
            return self.backlog.remove(i);
        }
        let deadline = Instant::now() + TIMEOUT;
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            let v = self.rx.recv_timeout(left).unwrap_or_else(|_| panic!("timed out waiting for {what}"));
            if pred(&v) {
                return v;
            }
            self.backlog.push(v);
        }
    }

    fn response(&mut self, id: i64) -> Value {
        self.wait_for(&format!("response {id}"), |v| v.get("id").and_then(Value::as_i64) == Some(id))
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.request_async(method, params);
        let r = self.response(id);
        assert!(r.get("error").is_none(), "{method} failed: {r}");
        r.get("result").cloned().expect("result")
    }

    fn diagnostics(&mut self, uri: &str, version: i64) -> Vec<Value> {
        let v = self.wait_for(&format!("diagnostics v{version}"), |v| {
            v.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
                && v.path(&["params", "uri"]).and_then(Value::as_str) == Some(uri)
                && v.path(&["params", "version"]).and_then(Value::as_i64) == Some(version)
        });
        v.path(&["params", "diagnostics"]).and_then(Value::as_array).expect("diagnostics").to_vec()
    }
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn pos(line: u32, character: u32) -> Value {
    obj([("line", Value::from(line)), ("character", Value::from(character))])
}

fn doc_pos(uri: &str, line: u32, character: u32) -> Value {
    obj([("textDocument", obj([("uri", Value::from(uri))])), ("position", pos(line, character))])
}

/// `(line, UTF-16 column)` of the first occurrence of `needle`.
fn find(src: &str, needle: &str) -> (u32, u32) {
    let off = src.find(needle).unwrap_or_else(|| panic!("{needle} not found"));
    let line_start = src[..off].rfind('\n').map_or(0, |i| i + 1);
    let line = src[..off].matches('\n').count() as u32;
    let col = src[line_start..off].encode_utf16().count() as u32;
    (line, col)
}

fn hover_text(r: &Value) -> String {
    r.path(&["contents", "value"]).and_then(Value::as_str).unwrap_or_else(|| panic!("no hover: {r}")).to_string()
}

const SRC: &str = "/-- Doubles a number. -/
def double (n : Nat) : Nat := n + n

theorem double_zero : double 0 = 0 := rfl

theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor
  · exact h.2
  · exact h.1

def bad : Nat := /- 𝕏 -/ undefinedThing
";

#[test]
fn session() {
    let mut c = Client::spawn();
    let prelude = root().join("stdlib/Prelude.lean");
    let uri = "file:///nonexistent/dir/Test.lean";

    // Requests before `initialize` are rejected.
    let id = c.request_async("textDocument/hover", doc_pos(uri, 0, 0));
    let r = c.response(id);
    assert_eq!(r.path(&["error", "code"]).and_then(Value::as_i64), Some(rpc::code::SERVER_NOT_INITIALIZED));

    let init = c.request(
        "initialize",
        obj([
            ("processId", Value::Null),
            ("rootUri", Value::Null),
            ("capabilities", obj::<&str>([])),
            (
                "initializationOptions",
                obj([
                    ("preludePath", Value::from(prelude.to_string_lossy().to_string())),
                    ("debounceMs", Value::from(30i64)),
                ]),
            ),
        ]),
    );
    let caps = init.get("capabilities").expect("capabilities");
    assert_eq!(caps.path(&["textDocumentSync", "change"]).and_then(Value::as_i64), Some(1));
    assert_eq!(caps.get("hoverProvider"), Some(&Value::Bool(true)));
    c.notify("initialized", obj::<&str>([]));

    c.notify(
        "textDocument/didOpen",
        obj([(
            "textDocument",
            obj([
                ("uri", Value::from(uri)),
                ("languageId", Value::from("lean")),
                ("version", Value::from(1i64)),
                ("text", Value::from(SRC)),
            ]),
        )]),
    );

    // Diagnostics: exactly the unknown identifier, with a UTF-16 range
    // (the line contains `𝕏`, two UTF-16 units but four bytes).
    let diags = c.diagnostics(uri, 1);
    assert_eq!(diags.len(), 1, "{diags:?}");
    let d = &diags[0];
    assert!(d.get("message").and_then(Value::as_str).expect("message").contains("unknown identifier"));
    assert_eq!(d.get("severity").and_then(Value::as_i64), Some(1));
    let (l, col) = find(SRC, "undefinedThing");
    assert_eq!(d.path(&["range", "start"]), Some(&pos(l, col)));
    assert_eq!(d.path(&["range", "end"]), Some(&pos(l, col + "undefinedThing".len() as u32)));
    assert_eq!(col, 26);

    // Hover: a global constant with its docstring, and a binder.
    let (l, col) = find(SRC, "double 0");
    let h = hover_text(&c.request("textDocument/hover", doc_pos(uri, l, col + 2)));
    assert!(h.contains("double : Nat → Nat"), "{h}");
    assert!(h.contains("Doubles a number."), "{h}");
    let (l, col) = find(SRC, "n + n");
    let h = hover_text(&c.request("textDocument/hover", doc_pos(uri, l, col)));
    assert!(h.contains("n : Nat"), "{h}");
    // A Prelude constant.
    let (l, col) = find(SRC, "Nat :=");
    let h = hover_text(&c.request("textDocument/hover", doc_pos(uri, l, col)));
    assert!(h.contains("Nat : Type"), "{h}");

    // Goals before/after `constructor`, and inside a bullet.
    let (l, col) = find(SRC, "constructor");
    let g = c.request("$/prover/goals", doc_pos(uri, l, col + 3));
    assert_eq!(g.get("tactic").and_then(Value::as_str), Some("constructor"));
    let before = g.get("goalsBefore").and_then(Value::as_array).expect("before");
    assert_eq!(before.len(), 1);
    let rendered = before[0].get("rendered").and_then(Value::as_str).expect("rendered");
    assert_eq!(rendered, "p q : Prop\nh : p ∧ q\n⊢ q ∧ p");
    let after = g.get("goalsAfter").and_then(Value::as_array).expect("after");
    assert_eq!(after.len(), 2, "{g}");
    assert_eq!(after[0].get("target").and_then(Value::as_str), Some("q"));
    let (l, col) = find(SRC, "exact h.1");
    let g = c.request("$/prover/goals", doc_pos(uri, l, col + 9));
    assert_eq!(g.get("rendered").and_then(Value::as_str), Some("no goals"));
    // Outside tactic blocks: null.
    assert!(c.request("$/prover/goals", doc_pos(uri, 1, 5)).is_null());
    // Hover on a tactic shows the tactic state.
    let (l, col) = find(SRC, "constructor");
    let h = hover_text(&c.request("textDocument/hover", doc_pos(uri, l, col + 1)));
    assert!(h.contains("Tactic state") && h.contains("⊢ q"), "{h}");

    // Go to definition: in this file, and in the Prelude.
    let (l, col) = find(SRC, "double 0");
    let d = c.request("textDocument/definition", doc_pos(uri, l, col));
    assert_eq!(d.get("uri").and_then(Value::as_str), Some(uri));
    let (dl, dc) = find(SRC, "double (n");
    assert_eq!(d.path(&["range", "start"]), Some(&pos(dl, dc)));
    let (l, col) = find(SRC, "Nat :=");
    let d = c.request("textDocument/definition", doc_pos(uri, l, col));
    assert!(d.get("uri").and_then(Value::as_str).expect("uri").ends_with("stdlib/Prelude.lean"), "{d}");

    // Document symbols.
    let syms = c.request("textDocument/documentSymbol", obj([("textDocument", obj([("uri", Value::from(uri))]))]));
    let names: Vec<&str> =
        syms.as_array().expect("symbols").iter().filter_map(|s| s.get("name").and_then(Value::as_str)).collect();
    assert_eq!(names, vec!["double", "double_zero", "and_swap", "bad"]);

    // Robustness: malformed JSON, unknown methods, bad params, a cancel
    // for an unknown request, an unknown notification.
    c.send_raw("{\"jsonrpc\":\"2.0\",\"id\":1000,");
    let e = c.wait_for("parse error", |v| v.path(&["error", "code"]).and_then(Value::as_i64) == Some(-32700));
    assert!(e.get("id").expect("id").is_null());
    let id = c.request_async("workspace/frobnicate", obj::<&str>([]));
    assert_eq!(c.response(id).path(&["error", "code"]).and_then(Value::as_i64), Some(-32601));
    let id = c.request_async("textDocument/hover", obj([("textDocument", obj([("uri", Value::from(uri))]))]));
    assert_eq!(c.response(id).path(&["error", "code"]).and_then(Value::as_i64), Some(-32602));
    c.send_raw("[1,2,3]");
    c.wait_for("invalid request", |v| v.path(&["error", "code"]).and_then(Value::as_i64) == Some(-32600));
    c.notify("$/cancelRequest", obj([("id", Value::from(12345i64))]));
    c.notify("$/somethingElse", Value::Null);
    c.notify("textDocument/didChange", Value::from("garbage"));

    // Fix the error: diagnostics are cleared.
    let fixed = SRC.replace("undefinedThing", "double 2");
    c.notify(
        "textDocument/didChange",
        obj([
            ("textDocument", obj([("uri", Value::from(uri)), ("version", Value::from(2i64))])),
            ("contentChanges", Value::Array(vec![obj([("text", Value::from(fixed.as_str()))])])),
        ]),
    );
    assert_eq!(c.diagnostics(uri, 2), Vec::<Value>::new());

    // Two rapid edits: the last one wins, and a request sent right away
    // is answered from its analysis.
    for (v, text) in [(3i64, format!("{fixed}def a : Nat := oops1\n")), (4, format!("{fixed}def b : Nat := oops2\n"))] {
        c.notify(
            "textDocument/didChange",
            obj([
                ("textDocument", obj([("uri", Value::from(uri)), ("version", Value::from(v))])),
                ("contentChanges", Value::Array(vec![obj([("text", Value::from(text))])])),
            ]),
        );
    }
    let syms = c.request("textDocument/documentSymbol", obj([("textDocument", obj([("uri", Value::from(uri))]))]));
    let last = syms.as_array().expect("symbols").last().and_then(|s| s.get("name")).and_then(Value::as_str);
    assert_eq!(last, Some("b"));
    let diags = c.diagnostics(uri, 4);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].get("message").and_then(Value::as_str).expect("message").contains("oops2"));
    assert_eq!(diags[0].path(&["range", "start", "line"]).and_then(Value::as_i64), Some(11));

    // Close: diagnostics are cleared.
    c.notify("textDocument/didClose", obj([("textDocument", obj([("uri", Value::from(uri))]))]));
    let v = c.wait_for("cleared diagnostics", |v| {
        v.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
            && v.path(&["params", "diagnostics"]).and_then(Value::as_array).is_some_and(|d| d.is_empty())
            && v.path(&["params", "version"]).is_none()
    });
    assert_eq!(v.path(&["params", "uri"]).and_then(Value::as_str), Some(uri));

    // Shutdown and exit cleanly.
    assert!(c.request("shutdown", Value::Null).is_null());
    let id = c.request_async("textDocument/hover", doc_pos(uri, 0, 0));
    assert_eq!(c.response(id).path(&["error", "code"]).and_then(Value::as_i64), Some(-32600));
    c.notify("exit", Value::Null);
    let status = wait_exit(&mut c.child);
    assert_eq!(status, Some(0));
    // The analysis of version 3 was stale by the time it finished (or was
    // skipped): its diagnostics were never published.
    assert!(!c.backlog.iter().any(|v| v.path(&["params", "version"]).and_then(Value::as_i64) == Some(3)));
}

fn wait_exit(child: &mut Child) -> Option<i32> {
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        if let Some(s) = child.try_wait().expect("wait") {
            return s.code();
        }
        if Instant::now() > deadline {
            let _ = child.kill();
            panic!("server did not exit");
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn exit_without_shutdown_and_eof() {
    // `exit` before `shutdown`: exit code 1.
    let mut c = Client::spawn();
    c.request("initialize", obj([("capabilities", obj::<&str>([]))]));
    c.notify("exit", Value::Null);
    assert_eq!(wait_exit(&mut c.child), Some(1));

    // End of input: the server stops.
    let mut c = Client::spawn();
    c.request("initialize", obj([("capabilities", obj::<&str>([]))]));
    drop(c.stdin);
    assert_eq!(wait_exit(&mut c.child), Some(1));
}

#[test]
fn prelude_found_by_searching_upward() {
    // A document under the repository finds `stdlib/Prelude.lean` itself.
    let mut c = Client::spawn();
    c.request("initialize", obj([("capabilities", obj::<&str>([])), ("initializationOptions", obj([("debounceMs", Value::from(0i64))]))]));
    let uri = prover_lsp::text::path_to_uri(&std::fs::canonicalize(root()).expect("root").join("tests/Scratch.lean"));
    let text = "theorem t (a b : Nat) : a + b = b + a := Nat.add_comm a b\n";
    c.notify(
        "textDocument/didOpen",
        obj([(
            "textDocument",
            obj([
                ("uri", Value::from(uri.as_str())),
                ("languageId", Value::from("lean")),
                ("version", Value::from(7i64)),
                ("text", Value::from(text)),
            ]),
        )]),
    );
    assert_eq!(c.diagnostics(&uri, 7), Vec::<Value>::new());
    c.request("shutdown", Value::Null);
    c.notify("exit", Value::Null);
    assert_eq!(wait_exit(&mut c.child), Some(0));
}
