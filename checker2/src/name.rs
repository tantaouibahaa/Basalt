//! Hierarchical names. Equality is structural.

use std::fmt;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Str(Rc<str>),
    Num(u64),
}

/// A name is a list of components; the empty list is the anonymous name.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Name(pub Rc<Vec<Part>>);

impl Name {
    pub fn anon() -> Name {
        Name::default()
    }

    /// Parse a dotted name of string components (for built-in names only).
    pub fn of(s: &str) -> Name {
        Name(Rc::new(s.split('.').map(|p| Part::Str(p.into())).collect()))
    }

    pub fn extend(&self, p: Part) -> Name {
        let mut v = (*self.0).clone();
        v.push(p);
        Name(Rc::new(v))
    }

    pub fn str(&self, s: &str) -> Name {
        self.extend(Part::Str(s.into()))
    }

    pub fn is_anon(&self) -> bool {
        self.0.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return write!(f, "[anonymous]");
        }
        for (i, p) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, ".")?;
            }
            match p {
                Part::Str(s) => write!(f, "{s}")?,
                Part::Num(n) => write!(f, "{n}")?,
            }
        }
        Ok(())
    }
}
