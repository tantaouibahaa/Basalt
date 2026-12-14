//! JSON-RPC 2.0 over the LSP base protocol: `Content-Length` framed
//! messages, and helpers to build responses and notifications.

use crate::json::{Value, obj};
use std::io::{self, BufRead, Write};

/// JSON-RPC error codes.
pub mod code {
    pub const PARSE_ERROR: i64 = -32700;
    pub const INVALID_REQUEST: i64 = -32600;
    pub const METHOD_NOT_FOUND: i64 = -32601;
    pub const INVALID_PARAMS: i64 = -32602;
    pub const INTERNAL_ERROR: i64 = -32603;
    pub const SERVER_NOT_INITIALIZED: i64 = -32002;
    pub const REQUEST_CANCELLED: i64 = -32800;
}

/// Largest accepted message body (guards against absurd headers).
pub const MAX_BODY: usize = 256 << 20;

/// Outcome of reading one frame.
#[derive(Debug)]
pub enum Frame {
    /// A complete message body (not yet parsed).
    Body(Vec<u8>),
    /// The header had no usable `Content-Length`; it was skipped.
    BadHeader(String),
    /// End of input.
    Eof,
}

/// Read one `Content-Length` framed message.
pub fn read_frame(r: &mut impl BufRead) -> io::Result<Frame> {
    let mut len: Option<usize> = None;
    let mut bad: Option<String> = None;
    let mut saw_header = false;
    loop {
        let mut line = Vec::new();
        if r.read_until(b'\n', &mut line)? == 0 {
            return Ok(Frame::Eof);
        }
        let text = String::from_utf8_lossy(&line);
        let text = text.trim_end_matches(['\r', '\n']);
        if text.is_empty() {
            if !saw_header {
                // Stray blank line between messages.
                continue;
            }
            break;
        }
        saw_header = true;
        match text.split_once(':') {
            Some((k, v)) if k.trim().eq_ignore_ascii_case("content-length") => match v.trim().parse::<usize>() {
                Ok(n) if n <= MAX_BODY => len = Some(n),
                _ => bad = Some(format!("invalid Content-Length `{}`", v.trim())),
            },
            Some(_) => {}
            None => bad = Some(format!("malformed header line `{text}`")),
        }
    }
    // Other malformed header lines are tolerated when the length is known.
    let Some(n) = len else {
        return Ok(Frame::BadHeader(bad.unwrap_or_else(|| "missing Content-Length header".into())));
    };
    let mut body = vec![0u8; n];
    match r.read_exact(&mut body) {
        Ok(()) => Ok(Frame::Body(body)),
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Ok(Frame::Eof),
        Err(e) => Err(e),
    }
}

/// Write one framed message.
pub fn write_frame(w: &mut impl Write, msg: &Value) -> io::Result<()> {
    let body = msg.to_string();
    write!(w, "Content-Length: {}\r\n\r\n", body.len())?;
    w.write_all(body.as_bytes())?;
    w.flush()
}

/// A parsed incoming message.
#[derive(Clone, Debug, PartialEq)]
pub enum Incoming {
    Request { id: Value, method: String, params: Value },
    Notification { method: String, params: Value },
    /// A response to a request we sent (ignored by this server).
    Response { id: Value },
    /// Not a valid JSON-RPC message; reply with this error (to `id`, or
    /// `null` if unknown).
    Invalid { id: Value, code: i64, message: String },
}

/// Classify a message body.
pub fn parse_message(body: &[u8]) -> Incoming {
    let text = match std::str::from_utf8(body) {
        Ok(t) => t,
        Err(_) => {
            return Incoming::Invalid { id: Value::Null, code: code::PARSE_ERROR, message: "body is not UTF-8".into() };
        }
    };
    let v = match Value::parse(text) {
        Ok(v) => v,
        Err(e) => return Incoming::Invalid { id: Value::Null, code: code::PARSE_ERROR, message: e.to_string() },
    };
    classify(v)
}

fn classify(v: Value) -> Incoming {
    let invalid = |id: Value, m: &str| Incoming::Invalid { id, code: code::INVALID_REQUEST, message: m.into() };
    if !matches!(v, Value::Object(_)) {
        return invalid(Value::Null, "message is not an object");
    }
    let id = match v.get("id") {
        None => None,
        Some(id @ (Value::Number(_) | Value::String(_))) => Some(id.clone()),
        Some(Value::Null) => Some(Value::Null),
        Some(_) => return invalid(Value::Null, "invalid id"),
    };
    let params = v.get("params").cloned().unwrap_or(Value::Null);
    match v.get("method") {
        Some(Value::String(m)) => match id {
            Some(id) => Incoming::Request { id, method: m.clone(), params },
            None => Incoming::Notification { method: m.clone(), params },
        },
        Some(_) => invalid(id.unwrap_or(Value::Null), "method is not a string"),
        None => match id {
            Some(id) if v.get("result").is_some() || v.get("error").is_some() => Incoming::Response { id },
            id => invalid(id.unwrap_or(Value::Null), "missing method"),
        },
    }
}

pub fn response(id: Value, result: Value) -> Value {
    obj([("jsonrpc", Value::from("2.0")), ("id", id), ("result", result)])
}

pub fn error_response(id: Value, code: i64, message: &str) -> Value {
    obj([
        ("jsonrpc", Value::from("2.0")),
        ("id", id),
        ("error", obj([("code", Value::from(code)), ("message", Value::from(message))])),
    ])
}

pub fn notification(method: &str, params: Value) -> Value {
    obj([("jsonrpc", Value::from("2.0")), ("method", Value::from(method)), ("params", params)])
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn frames(input: &str) -> Vec<String> {
        let mut r = Cursor::new(input.as_bytes().to_vec());
        let mut out = Vec::new();
        loop {
            match read_frame(&mut r).expect("io") {
                Frame::Body(b) => out.push(String::from_utf8(b).expect("utf8")),
                Frame::BadHeader(m) => out.push(format!("BAD {m}")),
                Frame::Eof => return out,
            }
        }
    }

    #[test]
    fn framing() {
        let msg = "{\"a\":\"λ\"}";
        let input = format!("Content-Length: {}\r\n\r\n{msg}content-length:2\r\nContent-Type: x\r\n\r\n{{}}", msg.len());
        assert_eq!(frames(&input), vec![msg.to_string(), "{}".to_string()]);
    }

    #[test]
    fn bad_headers_and_truncation() {
        assert_eq!(frames("X-Foo: 1\r\n\r\n"), vec!["BAD missing Content-Length header"]);
        assert_eq!(frames("Content-Length: zz\r\n\r\n"), vec!["BAD invalid Content-Length `zz`"]);
        assert_eq!(frames("Content-Length: 10\r\n\r\n{}"), Vec::<String>::new());
        assert_eq!(frames(""), Vec::<String>::new());
    }

    #[test]
    fn write_then_read() {
        let mut buf = Vec::new();
        let v = notification("x/y", obj([("s", Value::from("∀ 𝕏"))]));
        write_frame(&mut buf, &v).expect("write");
        let mut r = Cursor::new(buf);
        match read_frame(&mut r).expect("read") {
            Frame::Body(b) => assert_eq!(parse_message(&b), Incoming::Notification {
                method: "x/y".into(),
                params: obj([("s", Value::from("∀ 𝕏"))])
            }),
            f => panic!("{f:?}"),
        }
    }

    #[test]
    fn classification() {
        let m = |s: &str| parse_message(s.as_bytes());
        assert!(matches!(m(r#"{"jsonrpc":"2.0","id":1,"method":"m"}"#), Incoming::Request { .. }));
        assert!(matches!(m(r#"{"jsonrpc":"2.0","method":"m"}"#), Incoming::Notification { .. }));
        assert!(matches!(m(r#"{"jsonrpc":"2.0","id":"a","result":null}"#), Incoming::Response { .. }));
        assert!(matches!(m("{oops"), Incoming::Invalid { code: code::PARSE_ERROR, .. }));
        assert!(matches!(m("[1]"), Incoming::Invalid { code: code::INVALID_REQUEST, .. }));
        assert!(matches!(m(r#"{"id":{},"method":"m"}"#), Incoming::Invalid { code: code::INVALID_REQUEST, .. }));
        assert_eq!(m(r#"{"id":3,"method":7}"#), Incoming::Invalid {
            id: Value::from(3i64),
            code: code::INVALID_REQUEST,
            message: "method is not a string".into()
        });
        assert!(matches!(parse_message(&[0xff, 0xfe]), Incoming::Invalid { code: code::PARSE_ERROR, .. }));
    }
}
