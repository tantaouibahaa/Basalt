//! Hierarchical names such as `Nat.rec` or `_private.3.foo`.
//!
//! Names are immutable and shared via `Arc`; every node caches its hash so
//! hashing is O(1) and equality has a pointer fast path.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum NamePart {
    Str(Arc<str>),
    Num(u64),
}

#[derive(Debug)]
struct NameNode {
    prefix: Name,
    part: NamePart,
    hash: u64,
}

/// A hierarchical name. `Name::anon()` is the empty (anonymous) name.
#[derive(Clone)]
pub struct Name(Option<Arc<NameNode>>);

const ANON_HASH: u64 = 1723;

fn mix(a: u64, b: u64) -> u64 {
    // splitmix-style combiner; deterministic across runs and platforms.
    let mut z = a ^ b.wrapping_add(0x9e37_79b9_7f4a_7c15).wrapping_add(a << 6).wrapping_add(a >> 2);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn str_hash(s: &str) -> u64 {
    // FNV-1a: stable, no dependency on std's randomized hasher.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

impl Name {
    pub fn anon() -> Name {
        Name(None)
    }

    pub fn is_anon(&self) -> bool {
        self.0.is_none()
    }

    pub fn str(&self, s: &str) -> Name {
        let hash = mix(self.hash_val(), str_hash(s));
        Name(Some(Arc::new(NameNode { prefix: self.clone(), part: NamePart::Str(s.into()), hash })))
    }

    pub fn num(&self, n: u64) -> Name {
        let hash = mix(self.hash_val(), n.wrapping_mul(0x2545_f491_4f6c_dd1d) ^ 0x55);
        Name(Some(Arc::new(NameNode { prefix: self.clone(), part: NamePart::Num(n), hash })))
    }

    /// Parse a dotted name like `Nat.rec`. Components that are all digits
    /// become numeric parts.
    pub fn from_dotted(s: &str) -> Name {
        let mut n = Name::anon();
        if s.is_empty() {
            return n;
        }
        for part in s.split('.') {
            n = match part.parse::<u64>() {
                Ok(k) if !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()) => n.num(k),
                _ => n.str(part),
            };
        }
        n
    }

    pub fn hash_val(&self) -> u64 {
        match &self.0 {
            None => ANON_HASH,
            Some(n) => n.hash,
        }
    }

    pub fn prefix(&self) -> Name {
        match &self.0 {
            None => Name::anon(),
            Some(n) => n.prefix.clone(),
        }
    }

    pub fn last(&self) -> Option<&NamePart> {
        self.0.as_ref().map(|n| &n.part)
    }

    /// Components from root to leaf.
    pub fn components(&self) -> Vec<NamePart> {
        let mut v = Vec::new();
        let mut cur = self;
        while let Some(n) = &cur.0 {
            v.push(n.part.clone());
            cur = &n.prefix;
        }
        v.reverse();
        v
    }

    /// `self ++ other`, i.e. append all components of `other`.
    pub fn append(&self, other: &Name) -> Name {
        let mut n = self.clone();
        for c in other.components() {
            n = match c {
                NamePart::Str(s) => n.str(&s),
                NamePart::Num(k) => n.num(k),
            };
        }
        n
    }
}

/// Iterative, so a name with very many components cannot exhaust the stack.
impl PartialEq for Name {
    fn eq(&self, other: &Name) -> bool {
        let (mut x, mut y) = (self, other);
        loop {
            match (&x.0, &y.0) {
                (None, None) => return true,
                (Some(a), Some(b)) => {
                    if Arc::ptr_eq(a, b) {
                        return true;
                    }
                    if a.hash != b.hash || a.part != b.part {
                        return false;
                    }
                    x = &a.prefix;
                    y = &b.prefix;
                }
                _ => return false,
            }
        }
    }
}

/// Dropped iteratively: a long chain of prefixes must not be freed by
/// recursive `Drop`.
impl Drop for Name {
    fn drop(&mut self) {
        match &self.0 {
            Some(a) if Arc::strong_count(a) == 1 && a.prefix.0.is_some() => {}
            _ => return,
        }
        let mut next = self.0.take();
        while let Some(mut arc) = next {
            next = match Arc::get_mut(&mut arc) {
                Some(node) => node.prefix.0.take(),
                None => None,
            };
        }
    }
}
impl Eq for Name {}

impl Hash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash_val());
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Name {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.components().cmp(&other.components())
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_anon() {
            return write!(f, "[anonymous]");
        }
        let mut first = true;
        for c in self.components() {
            if !first {
                write!(f, ".")?;
            }
            first = false;
            match c {
                NamePart::Str(s) => write!(f, "{s}")?,
                NamePart::Num(k) => write!(f, "{k}")?,
            }
        }
        Ok(())
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{self}")
    }
}

impl From<&str> for Name {
    fn from(s: &str) -> Name {
        Name::from_dotted(s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dotted_roundtrip() {
        let n = Name::from_dotted("Nat.rec");
        assert_eq!(n.to_string(), "Nat.rec");
        assert_eq!(n, Name::anon().str("Nat").str("rec"));
        assert_ne!(n, Name::from_dotted("Nat.recOn"));
        assert_eq!(Name::from_dotted("a.1.b").components()[1], NamePart::Num(1));
        assert_eq!(Name::from_dotted("Nat").str("succ").prefix(), Name::from("Nat"));
    }
}
