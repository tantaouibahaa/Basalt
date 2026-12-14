//! Lexical helpers shared by the writer and the reader (EXPORT.md §2).

use num_bigint::BigUint;

/// Characters written as `\u{h}`: U+0000–U+001F (except those with a short
/// escape), U+007F and U+0080–U+009F.
fn needs_hex_escape(c: char) -> bool {
    let c = c as u32;
    c <= 0x1f || c == 0x7f || (0x80..=0x9f).contains(&c)
}

/// Encode a string as one canonical string token, quotes included.
pub fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            ' ' => out.push_str("\\s"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if needs_hex_escape(c) => {
                out.push_str(&format!("\\u{{{:x}}}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Decode a string token, rejecting every non-canonical encoding.
pub fn unescape(tok: &str) -> Result<String, String> {
    let inner = tok
        .strip_prefix('"')
        .and_then(|t| t.strip_suffix('"'))
        .filter(|_| tok.len() >= 2)
        .ok_or_else(|| format!("expected a string token, found `{}`", shorten(tok)))?;
    let mut out = String::with_capacity(inner.len());
    let mut it = inner.chars();
    while let Some(c) = it.next() {
        match c {
            '"' => return Err("raw `\"` inside a string".into()),
            ' ' => return Err("raw space inside a string".into()),
            '\\' => {
                let e = it.next().ok_or("unterminated escape at end of string")?;
                match e {
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    's' => out.push(' '),
                    'n' => out.push('\n'),
                    't' => out.push('\t'),
                    'r' => out.push('\r'),
                    'u' => {
                        if it.next() != Some('{') {
                            return Err("`\\u` must be followed by `{`".into());
                        }
                        let mut hex = String::new();
                        loop {
                            match it.next() {
                                Some('}') => break,
                                Some(h @ ('0'..='9' | 'a'..='f')) if hex.len() < 2 => hex.push(h),
                                Some(h @ ('0'..='9' | 'a'..='f')) => {
                                    hex.push(h);
                                    return Err(format!("`\\u{{{hex}...}}` is out of the escapable ranges"));
                                }
                                _ => return Err("malformed `\\u{...}` escape (lower-case hex digits only)".into()),
                            }
                        }
                        if hex.is_empty() {
                            return Err("empty `\\u{}` escape".into());
                        }
                        if hex.len() > 1 && hex.starts_with('0') {
                            return Err(format!("leading zero in `\\u{{{hex}}}`"));
                        }
                        let v = u32::from_str_radix(&hex, 16).map_err(|_| "bad hex escape".to_string())?;
                        let ch = char::from_u32(v).ok_or("bad hex escape")?;
                        if !needs_hex_escape(ch) || matches!(ch, '\n' | '\t' | '\r') {
                            return Err(format!("non-canonical escape `\\u{{{hex}}}`"));
                        }
                        out.push(ch);
                    }
                    other => return Err(format!("unknown escape `\\{}`", other.escape_debug())),
                }
            }
            c if needs_hex_escape(c) => {
                return Err(format!("raw control character U+{:04X} inside a string", c as u32));
            }
            c => out.push(c),
        }
    }
    Ok(out)
}

fn is_canonical_nat(tok: &str) -> bool {
    !tok.is_empty() && tok.bytes().all(|b| b.is_ascii_digit()) && (tok == "0" || !tok.starts_with('0'))
}

pub fn parse_u64(tok: &str) -> Result<u64, String> {
    if !is_canonical_nat(tok) {
        return Err(format!("expected a natural number, found `{}`", shorten(tok)));
    }
    tok.parse::<u64>().map_err(|_| format!("number `{}` out of range", shorten(tok)))
}

pub fn parse_u32(tok: &str) -> Result<u32, String> {
    let v = parse_u64(tok)?;
    u32::try_from(v).map_err(|_| format!("number `{tok}` out of range (max 2^32-1)"))
}

pub fn parse_big(tok: &str) -> Result<BigUint, String> {
    if !is_canonical_nat(tok) {
        return Err(format!("expected a natural number, found `{}`", shorten(tok)));
    }
    BigUint::parse_bytes(tok.as_bytes(), 10).ok_or_else(|| "bad number".to_string())
}

/// `[A-Z][A-Z0-9-]*`: a token that has the shape of a line kind.
pub fn is_kind_word(tok: &str) -> bool {
    let mut b = tok.bytes();
    matches!(b.next(), Some(b'A'..=b'Z')) && b.all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == b'-')
}

/// `lower { lower | digit | "-" }`.
pub fn is_feature_word(tok: &str) -> bool {
    let mut b = tok.bytes();
    matches!(b.next(), Some(b'a'..=b'z')) && b.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
}

/// Truncate a token for an error message.
pub fn shorten(tok: &str) -> String {
    const MAX: usize = 40;
    if tok.chars().count() <= MAX {
        tok.escape_debug().to_string()
    } else {
        let s: String = tok.chars().take(MAX).collect();
        format!("{}...", s.escape_debug())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escape_roundtrip() {
        for s in ["", "Nat", "hi there\n", "α→β", "\\\"", "\u{0}\u{1b}\u{7f}\u{85}\t\r", "a.b"] {
            let e = escape(s);
            assert!(!e[1..e.len() - 1].contains(' '));
            assert_eq!(unescape(&e).unwrap(), s, "{e}");
        }
        assert_eq!(escape("hi there\n"), r#""hi\sthere\n""#);
        assert_eq!(escape("\u{1b}"), r#""\u{1b}""#);
    }

    #[test]
    fn non_canonical_rejected() {
        for bad in [
            r#""\u{a}""#,   // LF has a short escape
            r#""\u{01}""#,  // leading zero
            r#""\u{41}""#,  // 'A' is not escapable
            r#""\u{1B}""#,  // upper-case hex
            r#""\u{}""#,    // empty
            r#""\x""#,      // unknown escape
            r#""\""#,       // unterminated
            r#""a"b""#,     // raw quote
            "\"\u{7}\"",    // raw control
            "\"\u{85}\"",   // raw C1 control
            "\"",           // lone quote
            "abc",          // not a string
            r#""\u{100}""#, // too long
        ] {
            assert!(unescape(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn nats() {
        assert_eq!(parse_u64("0").unwrap(), 0);
        assert_eq!(parse_u64("18446744073709551615").unwrap(), u64::MAX);
        assert!(parse_u64("18446744073709551616").is_err());
        assert!(parse_u64("01").is_err());
        assert!(parse_u64("-1").is_err());
        assert!(parse_u64("").is_err());
        assert!(parse_u64("1_0").is_err());
        assert!(parse_u32("4294967296").is_err());
        assert_eq!(parse_big("123456789012345678901234567890").unwrap().to_string(), "123456789012345678901234567890");
        assert!(parse_big("00").is_err());
    }
}
