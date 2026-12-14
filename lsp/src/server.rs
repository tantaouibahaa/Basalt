//! The server: a reader thread (framing), the main loop (documents,
//! requests, notifications) and an elaboration worker thread.
//!
//! ```text
//! stdin -> reader thread --Event::Frame--> main loop -> stdout
//!                                           |    ^
//!                              WorkerMsg::Job    Event::Analyzed
//!                                           v    |
//!                                      worker thread (256 MiB stack)
//! ```
//!
//! Only the main loop writes to the output. The worker debounces bursts of
//! edits (it waits until no new job arrived for the debounce interval),
//! keeps only the latest job per document, and the main loop drops results
//! whose version is not the document's current one. Requests about a
//! document whose current version is not analysed yet are queued and
//! answered when its analysis arrives.

use crate::analysis::{Analysis, Analyzer, GoalsView, Job, Symbol, Target};
use crate::json::{Value, obj};
use crate::rpc::{self, Frame, Incoming, code};
use crate::text::{Position, apply_change, uri_to_path};
use std::collections::HashMap;
use std::io::{BufReader, Read, Write};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::time::Duration;
use syntax::Span;
use tactic::info::{Goal, render_goals};

/// Stack size of the elaboration thread (as the `prover` CLI).
pub const WORKER_STACK: usize = 256 << 20;
pub const DEFAULT_DEBOUNCE_MS: u64 = 200;

enum Event {
    Frame(Frame),
    ReadError(String),
    Analyzed(Box<Analysis>),
}

enum WorkerMsg {
    Configure { prelude: Option<PathBuf>, debounce: Duration },
    Job(Job),
    Close(String),
}

struct Pending {
    id: Value,
    method: String,
    params: Value,
}

struct Doc {
    text: String,
    version: i64,
    path: Option<PathBuf>,
    analysis: Option<Arc<Analysis>>,
    /// Requests waiting for the analysis of the current version.
    pending: Vec<Pending>,
}

impl Doc {
    fn fresh(&self) -> Option<&Arc<Analysis>> {
        self.analysis.as_ref().filter(|a| a.version == self.version)
    }
}

struct Server<W: Write> {
    out: W,
    worker: Sender<WorkerMsg>,
    initialized: bool,
    shutdown: bool,
    exit: Option<i32>,
    docs: HashMap<String, Doc>,
}

/// Run the server until `exit` (or end of input). Returns the process
/// exit code: 0 after `shutdown` + `exit`, 1 otherwise.
pub fn run(input: impl Read + Send + 'static, output: impl Write) -> i32 {
    let (tx, rx) = mpsc::channel::<Event>();
    let reader_tx = tx.clone();
    let reader = std::thread::Builder::new().name("lsp-reader".into()).spawn(move || {
        let mut r = BufReader::new(input);
        loop {
            match rpc::read_frame(&mut r) {
                Ok(Frame::Eof) => {
                    let _ = reader_tx.send(Event::Frame(Frame::Eof));
                    return;
                }
                Ok(f) => {
                    if reader_tx.send(Event::Frame(f)).is_err() {
                        return;
                    }
                }
                Err(e) => {
                    let _ = reader_tx.send(Event::ReadError(e.to_string()));
                    return;
                }
            }
        }
    });
    if reader.is_err() {
        eprintln!("prover-lsp: cannot start the reader thread");
        return 1;
    }
    let (wtx, wrx) = mpsc::channel::<WorkerMsg>();
    let worker_tx = tx;
    let worker = std::thread::Builder::new()
        .name("lsp-elab".into())
        .stack_size(WORKER_STACK)
        .spawn(move || worker_loop(wrx, worker_tx));
    if worker.is_err() {
        eprintln!("prover-lsp: cannot start the elaboration thread");
        return 1;
    }
    let mut s = Server { out: output, worker: wtx, initialized: false, shutdown: false, exit: None, docs: HashMap::new() };
    for ev in rx {
        match ev {
            Event::Frame(Frame::Body(b)) => s.on_message(rpc::parse_message(&b)),
            Event::Frame(Frame::BadHeader(m)) => {
                eprintln!("prover-lsp: {m}");
                s.send(rpc::error_response(Value::Null, code::PARSE_ERROR, &m));
            }
            Event::Frame(Frame::Eof) => break,
            Event::ReadError(e) => {
                eprintln!("prover-lsp: read error: {e}");
                break;
            }
            Event::Analyzed(a) => s.on_analysis(Arc::from(a)),
        }
        if s.exit.is_some() {
            break;
        }
    }
    // Dropping the server closes the worker channel; the worker exits after
    // its current job (it is not joined, so a long elaboration cannot hold
    // up the exit).
    s.exit.unwrap_or(if s.shutdown { 0 } else { 1 })
}

fn apply(m: WorkerMsg, queue: &mut Vec<Job>, analyzer: &mut Analyzer, debounce: &mut Duration) {
    match m {
        WorkerMsg::Configure { prelude, debounce: d } => {
            analyzer.prelude_path = prelude;
            *debounce = d;
        }
        WorkerMsg::Job(j) => {
            queue.retain(|q| q.uri != j.uri);
            queue.push(j);
        }
        WorkerMsg::Close(uri) => queue.retain(|q| q.uri != uri),
    }
}

fn worker_loop(rx: Receiver<WorkerMsg>, tx: Sender<Event>) {
    let mut analyzer = Analyzer::new(None);
    let mut debounce = Duration::from_millis(DEFAULT_DEBOUNCE_MS);
    let mut queue: Vec<Job> = Vec::new();
    loop {
        if queue.is_empty() {
            match rx.recv() {
                Ok(m) => apply(m, &mut queue, &mut analyzer, &mut debounce),
                Err(_) => return,
            }
            continue;
        }
        // Debounce: wait for a quiet period.
        match rx.recv_timeout(debounce) {
            Ok(m) => {
                apply(m, &mut queue, &mut analyzer, &mut debounce);
                continue;
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => return,
        }
        let job = queue.remove(0);
        let a = analyzer.analyze(job);
        if tx.send(Event::Analyzed(Box::new(a))).is_err() {
            return;
        }
    }
}

fn invalid_params(m: &str) -> (i64, String) {
    (code::INVALID_PARAMS, m.to_string())
}

fn uri_of(params: &Value) -> Result<String, (i64, String)> {
    params
        .path(&["textDocument", "uri"])
        .and_then(Value::as_str)
        .map(str::to_string)
        .ok_or_else(|| invalid_params("missing textDocument.uri"))
}

fn position_of(params: &Value) -> Result<Position, (i64, String)> {
    let p = params.get("position").ok_or_else(|| invalid_params("missing position"))?;
    let line = p.get("line").and_then(Value::as_u64);
    let character = p.get("character").and_then(Value::as_u64);
    match (line, character) {
        (Some(l), Some(c)) => Ok(Position::new(l.min(u32::MAX as u64) as u32, c.min(u32::MAX as u64) as u32)),
        _ => Err(invalid_params("invalid position")),
    }
}

fn pos_json(p: Position) -> Value {
    obj([("line", Value::from(p.line)), ("character", Value::from(p.character))])
}

fn range_json(start: Position, end: Position) -> Value {
    obj([("start", pos_json(start)), ("end", pos_json(end))])
}

fn span_range(a: &Analysis, s: Span) -> Value {
    range_json(a.position(s.start as usize), a.position(s.end as usize))
}

impl<W: Write> Server<W> {
    fn send(&mut self, msg: Value) {
        if let Err(e) = rpc::write_frame(&mut self.out, &msg) {
            eprintln!("prover-lsp: write error: {e}");
            self.exit = Some(1);
        }
    }

    fn reply(&mut self, id: Value, r: Result<Value, (i64, String)>) {
        let msg = match r {
            Ok(v) => rpc::response(id, v),
            Err((c, m)) => rpc::error_response(id, c, &m),
        };
        self.send(msg);
    }

    fn on_message(&mut self, m: Incoming) {
        match m {
            Incoming::Invalid { id, code, message } => self.send(rpc::error_response(id, code, &message)),
            Incoming::Response { .. } => {}
            Incoming::Notification { method, params } => self.on_notification(&method, params),
            Incoming::Request { id, method, params } => {
                if method == "initialize" {
                    let r = self.initialize(&params);
                    return self.reply(id, r);
                }
                if !self.initialized {
                    return self.reply(id, Err((code::SERVER_NOT_INITIALIZED, "server not initialized".into())));
                }
                if self.shutdown {
                    return self.reply(id, Err((code::INVALID_REQUEST, "server is shutting down".into())));
                }
                if method == "shutdown" {
                    self.shutdown = true;
                    return self.reply(id, Ok(Value::Null));
                }
                self.on_request(id, method, params);
            }
        }
    }

    fn initialize(&mut self, params: &Value) -> Result<Value, (i64, String)> {
        if self.initialized {
            return Err((code::INVALID_REQUEST, "initialize may only be sent once".into()));
        }
        self.initialized = true;
        let opts = params.get("initializationOptions");
        let root = params
            .get("rootUri")
            .and_then(Value::as_str)
            .and_then(uri_to_path)
            .or_else(|| params.get("rootPath").and_then(Value::as_str).map(PathBuf::from));
        let prelude = opts.and_then(|o| o.get("preludePath")).and_then(Value::as_str).map(|p| {
            let p = PathBuf::from(p);
            match &root {
                Some(r) if p.is_relative() => r.join(p),
                _ => p,
            }
        });
        let debounce = opts
            .and_then(|o| o.get("debounceMs"))
            .and_then(Value::as_u64)
            .map(|d| Duration::from_millis(d.min(10_000)))
            .unwrap_or(Duration::from_millis(DEFAULT_DEBOUNCE_MS));
        let _ = self.worker.send(WorkerMsg::Configure { prelude, debounce });
        Ok(obj([
            (
                "capabilities",
                obj([
                    ("positionEncoding", Value::from("utf-16")),
                    (
                        "textDocumentSync",
                        obj([("openClose", Value::Bool(true)), ("change", Value::from(1i64))]),
                    ),
                    ("hoverProvider", Value::Bool(true)),
                    ("definitionProvider", Value::Bool(true)),
                    ("documentSymbolProvider", Value::Bool(true)),
                    ("experimental", obj([("goalsRequest", Value::from("$/prover/goals"))])),
                ]),
            ),
            (
                "serverInfo",
                obj([("name", Value::from("prover-lsp")), ("version", Value::from(env!("CARGO_PKG_VERSION")))]),
            ),
        ]))
    }

    fn on_notification(&mut self, method: &str, params: Value) {
        if method == "exit" {
            self.exit = Some(if self.shutdown { 0 } else { 1 });
            return;
        }
        if !self.initialized || self.shutdown {
            return;
        }
        let r = match method {
            "initialized" => Ok(()),
            "textDocument/didOpen" => self.did_open(&params),
            "textDocument/didChange" => self.did_change(&params),
            "textDocument/didClose" => self.did_close(&params),
            "$/cancelRequest" => {
                self.cancel(&params);
                Ok(())
            }
            // Other notifications (`$/setTrace`, `textDocument/didSave`,
            // `workspace/didChangeConfiguration`, ...) are ignored.
            _ => Ok(()),
        };
        if let Err((_, m)) = r {
            eprintln!("prover-lsp: {method}: {m}");
        }
    }

    fn schedule(&mut self, uri: &str) {
        if let Some(d) = self.docs.get(uri) {
            let job = Job { uri: uri.to_string(), version: d.version, text: d.text.clone(), path: d.path.clone() };
            let _ = self.worker.send(WorkerMsg::Job(job));
        }
    }

    fn did_open(&mut self, params: &Value) -> Result<(), (i64, String)> {
        let td = params.get("textDocument").ok_or_else(|| invalid_params("missing textDocument"))?;
        let uri = td.get("uri").and_then(Value::as_str).ok_or_else(|| invalid_params("missing uri"))?;
        let text = td.get("text").and_then(Value::as_str).ok_or_else(|| invalid_params("missing text"))?;
        let version = td.get("version").and_then(Value::as_i64).unwrap_or(0);
        let old = self.docs.insert(
            uri.to_string(),
            Doc { text: text.to_string(), version, path: uri_to_path(uri), analysis: None, pending: Vec::new() },
        );
        if let Some(old) = old {
            // Re-opened without a close: keep waiting requests.
            self.docs.get_mut(uri).expect("inserted").pending = old.pending;
        }
        self.schedule(uri);
        Ok(())
    }

    fn did_change(&mut self, params: &Value) -> Result<(), (i64, String)> {
        let uri = uri_of(params)?;
        let changes = params.get("contentChanges").and_then(Value::as_array).ok_or_else(|| invalid_params("missing contentChanges"))?;
        let version = params.path(&["textDocument", "version"]).and_then(Value::as_i64);
        let Some(doc) = self.docs.get_mut(&uri) else { return Err(invalid_params("document is not open")) };
        for c in changes {
            let Some(text) = c.get("text").and_then(Value::as_str) else { continue };
            match c.get("range") {
                Some(r) if !r.is_null() => {
                    let p = |k: &str| {
                        let v = r.get(k)?;
                        Some(Position::new(v.get("line")?.as_u64()? as u32, v.get("character")?.as_u64()? as u32))
                    };
                    if let (Some(s), Some(e)) = (p("start"), p("end")) {
                        apply_change(&mut doc.text, s, e, text);
                    }
                }
                _ => doc.text = text.to_string(),
            }
        }
        doc.version = version.unwrap_or(doc.version + 1);
        self.schedule(&uri);
        Ok(())
    }

    fn did_close(&mut self, params: &Value) -> Result<(), (i64, String)> {
        let uri = uri_of(params)?;
        let _ = self.worker.send(WorkerMsg::Close(uri.clone()));
        if let Some(doc) = self.docs.remove(&uri) {
            for p in doc.pending {
                self.reply(p.id, Ok(Value::Null));
            }
        }
        // Clear the document's diagnostics.
        self.send(rpc::notification(
            "textDocument/publishDiagnostics",
            obj([("uri", Value::from(uri)), ("diagnostics", Value::Array(Vec::new()))]),
        ));
        Ok(())
    }

    fn cancel(&mut self, params: &Value) {
        let Some(id) = params.get("id") else { return };
        let mut cancelled = None;
        for d in self.docs.values_mut() {
            if let Some(i) = d.pending.iter().position(|p| &p.id == id) {
                cancelled = Some(d.pending.remove(i));
                break;
            }
        }
        if let Some(p) = cancelled {
            self.reply(p.id, Err((code::REQUEST_CANCELLED, "request cancelled".into())));
        }
    }

    fn on_analysis(&mut self, a: Arc<Analysis>) {
        let Some(doc) = self.docs.get_mut(&a.uri) else { return };
        if doc.version != a.version {
            return; // stale
        }
        doc.analysis = Some(a.clone());
        let pending = std::mem::take(&mut doc.pending);
        let diags: Vec<Value> = a
            .diags
            .iter()
            .map(|d| {
                obj([
                    ("range", span_range(&a, d.span)),
                    ("severity", Value::from(d.severity)),
                    ("source", Value::from("prover")),
                    ("message", Value::from(d.message.as_str())),
                ])
            })
            .collect();
        self.send(rpc::notification(
            "textDocument/publishDiagnostics",
            obj([
                ("uri", Value::from(a.uri.as_str())),
                ("version", Value::from(a.version)),
                ("diagnostics", Value::Array(diags)),
            ]),
        ));
        for p in pending {
            let r = answer(&a, &p.method, &p.params);
            self.reply(p.id, r);
        }
    }

    fn on_request(&mut self, id: Value, method: String, params: Value) {
        if !matches!(
            method.as_str(),
            "textDocument/hover" | "textDocument/definition" | "textDocument/documentSymbol" | "$/prover/goals"
        ) {
            return self.reply(id, Err((code::METHOD_NOT_FOUND, format!("method not found: {method}"))));
        }
        let uri = match uri_of(&params) {
            Ok(u) => u,
            Err(e) => return self.reply(id, Err(e)),
        };
        let Some(doc) = self.docs.get_mut(&uri) else {
            return self.reply(id, Err(invalid_params(&format!("document is not open: {uri}"))));
        };
        match doc.fresh() {
            Some(a) => {
                let a = a.clone();
                let r = answer(&a, &method, &params);
                self.reply(id, r);
            }
            None => doc.pending.push(Pending { id, method, params }),
        }
    }
}

/// Answer a document request from an up-to-date analysis.
fn answer(a: &Analysis, method: &str, params: &Value) -> Result<Value, (i64, String)> {
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| answer_inner(a, method, params)));
    r.unwrap_or_else(|_| Err((code::INTERNAL_ERROR, "internal error".into())))
}

fn answer_inner(a: &Analysis, method: &str, params: &Value) -> Result<Value, (i64, String)> {
    match method {
        "textDocument/documentSymbol" => Ok(Value::Array(a.symbols.iter().map(|s| symbol_json(a, s)).collect())),
        "textDocument/hover" => {
            let off = a.offset(position_of(params)?);
            Ok(hover(a, off))
        }
        "textDocument/definition" => {
            let off = a.offset(position_of(params)?);
            Ok(match a.hover_at(off).and_then(|h| h.def.clone()) {
                Some(Target::Here(s)) => obj([("uri", Value::from(a.uri.as_str())), ("range", span_range(a, s))]),
                Some(Target::Other { uri, start, end }) => {
                    obj([("uri", Value::from(uri)), ("range", range_json(start, end))])
                }
                None => Value::Null,
            })
        }
        "$/prover/goals" => {
            let off = a.offset(position_of(params)?);
            Ok(a.goals_at(off).map_or(Value::Null, |g| goals_json(a, &g)))
        }
        _ => Err((code::METHOD_NOT_FOUND, format!("method not found: {method}"))),
    }
}

fn hover(a: &Analysis, off: usize) -> Value {
    let (md, span) = if let Some(h) = a.hover_at(off) {
        (h.markdown.clone(), h.span)
    } else if let Some(g) = a.goals_at(off) {
        let mut md = String::new();
        match &g.tactic {
            Some((name, _)) => md.push_str(&format!("**Tactic state** (`{name}`)\n")),
            None => md.push_str("**Tactic state**\n"),
        }
        md.push_str(&format!("```lean\n{}\n```", render_goals(&g.goals)));
        if let Some(e) = &g.error {
            md.push_str(&format!("\n\n**Error:**\n```\n{e}\n```"));
        }
        let span = g.tactic.as_ref().map_or(Span::point(off as u32), |t| t.1);
        (md, span)
    } else {
        return Value::Null;
    };
    obj([
        ("contents", obj([("kind", Value::from("markdown")), ("value", Value::from(md))])),
        ("range", span_range(a, span)),
    ])
}

fn goal_json(g: &Goal) -> Value {
    let hyps: Vec<Value> = g
        .hyps
        .iter()
        .map(|h| {
            obj([
                ("names", Value::from(h.names.clone())),
                ("type", Value::from(h.ty.as_str())),
                ("value", Value::from(h.value.clone())),
            ])
        })
        .collect();
    obj([
        ("tag", Value::from(g.tag.clone())),
        ("hypotheses", Value::Array(hyps)),
        ("target", Value::from(g.target.as_str())),
        ("rendered", Value::from(g.render())),
    ])
}

fn goals_json(a: &Analysis, g: &GoalsView) -> Value {
    let list = |gs: &[Goal]| Value::Array(gs.iter().map(goal_json).collect());
    obj([
        ("rendered", Value::from(render_goals(&g.goals))),
        ("goals", list(&g.goals)),
        ("goalsBefore", list(&g.before)),
        ("goalsAfter", list(&g.after)),
        ("tactic", Value::from(g.tactic.as_ref().map(|t| t.0.clone()))),
        ("range", g.tactic.as_ref().map_or(Value::Null, |t| span_range(a, t.1))),
        ("error", Value::from(g.error.clone())),
    ])
}

fn symbol_json(a: &Analysis, s: &Symbol) -> Value {
    obj([
        ("name", Value::from(s.name.as_str())),
        ("detail", Value::from(s.detail.as_str())),
        ("kind", Value::from(s.kind)),
        ("range", span_range(a, s.span)),
        ("selectionRange", span_range(a, s.selection)),
        ("children", Value::Array(s.children.iter().map(|c| symbol_json(a, c)).collect())),
    ])
}
