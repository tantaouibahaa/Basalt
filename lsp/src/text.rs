//! LSP positions: conversion between byte offsets and `(line, character)`
//! pairs where `character` counts UTF-16 code units, and URI/path helpers.
//!
//! Lines end at `\n`, `\r\n` or a lone `\r`, as in the LSP specification.
//! Out-of-range positions are clamped: a character past the end of its
//! line means the end of the line, a line past the last one means the end
//! of the text, and a position inside a surrogate pair rounds down to the
//! start of the character.

use std::path::{Path, PathBuf};

/// A zero-based LSP position (UTF-16 columns).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Position {
    pub line: u32,
    pub character: u32,
}

impl Position {
    pub fn new(line: u32, character: u32) -> Position {
        Position { line, character }
    }
}

/// Line starts of a text, for offset/position conversion.
#[derive(Clone, Debug)]
pub struct LineMap {
    /// Byte offset of the start of each line.
    starts: Vec<usize>,
    /// Byte offset of the end of each line's content (before its terminator).
    ends: Vec<usize>,
}

impl LineMap {
    pub fn new(text: &str) -> LineMap {
        let b = text.as_bytes();
        let mut starts = vec![0];
        let mut ends = Vec::new();
        let mut i = 0;
        while i < b.len() {
            match b[i] {
                b'\n' => {
                    ends.push(i);
                    starts.push(i + 1);
                }
                b'\r' => {
                    ends.push(i);
                    if b.get(i + 1) == Some(&b'\n') {
                        i += 1;
                    }
                    starts.push(i + 1);
                }
                _ => {}
            }
            i += 1;
        }
        ends.push(b.len());
        LineMap { starts, ends }
    }

    pub fn line_count(&self) -> usize {
        self.starts.len()
    }

    /// The position of byte `offset` (clamped to the text; an offset inside
    /// a character or a line terminator rounds down).
    pub fn position(&self, text: &str, offset: usize) -> Position {
        let offset = offset.min(text.len());
        let line = match self.starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        let start = self.starts[line];
        let mut end = offset.min(self.ends[line]);
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        let character: usize = text[start..end].chars().map(char::len_utf16).sum();
        Position { line: line as u32, character: character as u32 }
    }

    /// The byte offset of `pos` (clamped, see the module documentation).
    pub fn offset(&self, text: &str, pos: Position) -> usize {
        let line = pos.line as usize;
        if line >= self.starts.len() {
            return text.len();
        }
        let start = self.starts[line];
        let end = self.ends[line];
        let mut units = 0usize;
        for (i, c) in text[start..end].char_indices() {
            let next = units + c.len_utf16();
            if next > pos.character as usize {
                return start + i;
            }
            units = next;
        }
        end
    }
}

/// Byte offset -> position, without a precomputed map.
pub fn offset_to_position(text: &str, offset: usize) -> Position {
    LineMap::new(text).position(text, offset)
}

/// Position -> byte offset, without a precomputed map.
pub fn position_to_offset(text: &str, pos: Position) -> usize {
    LineMap::new(text).offset(text, pos)
}

/// Replace the text between two positions (an incremental `didChange`).
pub fn apply_change(text: &mut String, start: Position, end: Position, new: &str) {
    let map = LineMap::new(text);
    let a = map.offset(text, start);
    let b = map.offset(text, end).max(a);
    text.replace_range(a..b, new);
}

/// The local path of a `file://` URI (percent-decoded), if it is one.
pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    // `file://host/path` with a non-empty host other than localhost is
    // not a local path.
    let path = if rest.starts_with('/') {
        rest
    } else {
        let slash = rest.find('/')?;
        if &rest[..slash] != "localhost" {
            return None;
        }
        &rest[slash..]
    };
    let bytes = path.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && let Some(h) = path.get(i + 1..i + 3)
            && let Ok(v) = u8::from_str_radix(h, 16)
        {
            out.push(v);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    let s = String::from_utf8(out).ok()?;
    // Windows drive paths: `file:///C:/x` -> `C:/x`.
    let s = match s.as_bytes() {
        [b'/', d, b':', ..] if d.is_ascii_alphabetic() && cfg!(windows) => s[1..].to_string(),
        _ => s,
    };
    Some(PathBuf::from(s))
}

/// The `file://` URI of an absolute path (percent-encoding everything
/// except unreserved characters and `/`).
pub fn path_to_uri(path: &Path) -> String {
    let s = path.to_string_lossy().replace('\\', "/");
    let mut out = String::from("file://");
    if !s.starts_with('/') {
        out.push('/');
    }
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~' | b'/') || (b == b':' && cfg!(windows))
        {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pos(l: u32, c: u32) -> Position {
        Position::new(l, c)
    }

    #[test]
    fn ascii() {
        let t = "ab\ncd\n";
        let m = LineMap::new(t);
        assert_eq!(m.line_count(), 3);
        assert_eq!(m.position(t, 0), pos(0, 0));
        assert_eq!(m.position(t, 2), pos(0, 2));
        assert_eq!(m.position(t, 3), pos(1, 0));
        assert_eq!(m.position(t, 5), pos(1, 2));
        assert_eq!(m.position(t, 6), pos(2, 0));
        assert_eq!(m.position(t, 100), pos(2, 0));
        assert_eq!(m.offset(t, pos(1, 1)), 4);
        assert_eq!(m.offset(t, pos(2, 0)), 6);
    }

    #[test]
    fn utf16_columns() {
        // `∀` is 3 bytes / 1 unit, `𝕏` is 4 bytes / 2 units, `é` 2 bytes / 1 unit.
        let t = "∀x 𝕏é y\nz";
        let m = LineMap::new(t);
        let y = t.find('y').expect("y");
        assert_eq!(m.position(t, y), pos(0, 7));
        assert_eq!(m.offset(t, pos(0, 7)), y);
        let x2 = t.find('𝕏').expect("𝕏");
        assert_eq!(m.position(t, x2), pos(0, 3));
        assert_eq!(m.position(t, x2 + 4), pos(0, 5));
        assert_eq!(m.offset(t, pos(0, 3)), x2);
        // Inside the surrogate pair: rounds down to the character start.
        assert_eq!(m.offset(t, pos(0, 4)), x2);
        assert_eq!(m.offset(t, pos(0, 5)), x2 + 4);
        // A byte offset inside a multi-byte character rounds down.
        assert_eq!(m.position(t, 1), pos(0, 0));
        assert_eq!(m.position(t, x2 + 2), pos(0, 3));
        assert_eq!(m.offset(t, pos(1, 0)), t.find('z').expect("z"));
    }

    #[test]
    fn round_trip_all_boundaries() {
        let t = "def f (α : Type) : α → α := fun 𝕩 => 𝕩\r\n-- ok ⊢\rend\n\nλ";
        let m = LineMap::new(t);
        for (i, _) in t.char_indices() {
            if matches!(t.as_bytes()[i], b'\r' | b'\n') {
                continue;
            }
            assert_eq!(m.offset(t, m.position(t, i)), i, "offset {i}");
        }
        assert_eq!(m.offset(t, m.position(t, t.len())), t.len());
    }

    #[test]
    fn line_terminators_and_clamping() {
        let t = "a\r\nbc\rd\n";
        let m = LineMap::new(t);
        assert_eq!(m.line_count(), 4);
        assert_eq!(m.offset(t, pos(1, 0)), 3);
        assert_eq!(m.offset(t, pos(2, 0)), 6);
        // Past the end of a line: the end of its content, not the terminator.
        assert_eq!(m.offset(t, pos(0, 99)), 1);
        assert_eq!(m.offset(t, pos(1, 99)), 5);
        // Past the last line: the end of the text.
        assert_eq!(m.offset(t, pos(9, 0)), t.len());
        // An offset on a terminator maps to the end of the line.
        assert_eq!(m.position(t, 2), pos(0, 1));
        assert_eq!(offset_to_position(t, 7), pos(2, 1));
        assert_eq!(position_to_offset(t, pos(2, 1)), 7);
    }

    #[test]
    fn empty_text() {
        let m = LineMap::new("");
        assert_eq!(m.position("", 0), pos(0, 0));
        assert_eq!(m.offset("", pos(0, 5)), 0);
        assert_eq!(m.offset("", pos(3, 5)), 0);
    }

    #[test]
    fn incremental_change() {
        let mut t = String::from("theorem 𝕏 : True := trivial\n");
        apply_change(&mut t, pos(0, 8), pos(0, 10), "foo");
        assert_eq!(t, "theorem foo : True := trivial\n");
        apply_change(&mut t, pos(1, 0), pos(1, 0), "#check foo\n");
        assert_eq!(t, "theorem foo : True := trivial\n#check foo\n");
        apply_change(&mut t, pos(0, 0), pos(9, 0), "");
        assert_eq!(t, "");
    }

    #[test]
    fn uris() {
        assert_eq!(uri_to_path("file:///tmp/a%20b/%CE%BB.lean"), Some(PathBuf::from("/tmp/a b/λ.lean")));
        assert_eq!(uri_to_path("file://localhost/tmp/x.lean"), Some(PathBuf::from("/tmp/x.lean")));
        assert_eq!(uri_to_path("untitled:Untitled-1"), None);
        assert_eq!(uri_to_path("file://server/share/x"), None);
        if !cfg!(windows) {
            let p = PathBuf::from("/tmp/a b/λ#.lean");
            let u = path_to_uri(&p);
            assert_eq!(u, "file:///tmp/a%20b/%CE%BB%23.lean");
            assert_eq!(uri_to_path(&u), Some(p));
        }
    }
}
