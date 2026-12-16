//! Terms in pure de Bruijn form. There are no free variables: under a binder
//! the checker extends an explicit context, and terms valid in a context of
//! depth `d` refer to its entries by index. Binder names and binder infos are
//! not stored at all, so structural equality *is* alpha-equivalence.

use crate::level::Level;
use crate::name::Name;
use num_bigint::BigUint;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::rc::Rc;

pub type Expr = Rc<Node>;

#[derive(Debug)]
pub struct Node {
    pub kind: Kind,
    /// Loose bound-variable range: every loose `BVar(i)` has `i < lbr`.
    pub lbr: u32,
    pub has_param: bool,
    pub has_str: bool,
    /// Structural hash (binder data is not stored, so alpha-equivalent terms
    /// hash alike). Only used to find cache entries; equality is `eq`.
    pub hash: u64,
}

#[derive(Debug)]
pub enum Kind {
    BVar(u32),
    Sort(Level),
    Const(Name, Rc<[Level]>),
    App(Expr, Expr),
    Lam(Expr, Expr),
    Pi(Expr, Expr),
    Let(Expr, Expr, Expr),
    Nat(Rc<BigUint>),
    Str(Rc<str>),
    Proj(Name, u32, Expr),
}

use Kind::*;

/// A small multiplicative hasher (FxHash-like) for structural hashes and
/// cache tables keyed by them.
#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);

const K: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl Hasher for FxHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut b = [0u8; 8];
            b[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(b));
        }
    }
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(K);
    }
}

pub type FxBuild = BuildHasherDefault<FxHasher>;
pub type FxHashMap<K, V> = std::collections::HashMap<K, V, FxBuild>;
pub type FxHashSet<K> = std::collections::HashSet<K, FxBuild>;

fn hash_of<T: Hash + ?Sized>(tag: u64, x: &T) -> u64 {
    let mut h = FxHasher(tag);
    x.hash(&mut h);
    h.finish()
}

fn mix(tag: u64, a: u64, b: u64) -> u64 {
    let mut h = FxHasher(tag);
    h.write_u64(a);
    h.write_u64(b);
    h.finish()
}

/// A term as a hash-table key: structural hash and alpha-equivalence.
#[derive(Clone, Debug)]
pub struct Key(pub Expr);

impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.hash)
    }
}

impl PartialEq for Key {
    fn eq(&self, o: &Key) -> bool {
        eq(&self.0, &o.0)
    }
}

impl Eq for Key {}

fn node(kind: Kind) -> Expr {
    let hash = match &kind {
        BVar(i) => hash_of(1, i),
        Sort(l) => hash_of(2, l),
        Const(n, ls) => hash_of(3, &(n, &**ls)),
        App(f, a) => mix(4, f.hash, a.hash),
        Lam(d, b) => mix(5, d.hash, b.hash),
        Pi(d, b) => mix(6, d.hash, b.hash),
        Let(t, v, b) => mix(7, mix(7, t.hash, v.hash), b.hash),
        Nat(n) => hash_of(8, &**n),
        Str(s) => hash_of(9, &**s),
        Proj(s, i, e) => mix(10, hash_of(10, &(s, i)), e.hash),
    };
    let (lbr, has_param, has_str) = match &kind {
        BVar(i) => (i + 1, false, false),
        Sort(l) => (0, l.has_param(), false),
        Const(_, ls) => (0, ls.iter().any(|l| l.has_param()), false),
        App(f, a) => (f.lbr.max(a.lbr), f.has_param || a.has_param, f.has_str || a.has_str),
        Lam(d, b) | Pi(d, b) => {
            (d.lbr.max(b.lbr.saturating_sub(1)), d.has_param || b.has_param, d.has_str || b.has_str)
        }
        Let(t, v, b) => (
            t.lbr.max(v.lbr).max(b.lbr.saturating_sub(1)),
            t.has_param || v.has_param || b.has_param,
            t.has_str || v.has_str || b.has_str,
        ),
        Nat(_) => (0, false, false),
        Str(_) => (0, false, true),
        Proj(_, _, e) => (e.lbr, e.has_param, e.has_str),
    };
    Rc::new(Node { kind, lbr, has_param, has_str, hash })
}

pub fn bvar(i: u32) -> Expr {
    node(BVar(i))
}
pub fn sort(l: Level) -> Expr {
    node(Sort(l))
}
pub fn cnst(n: Name, ls: Vec<Level>) -> Expr {
    node(Const(n, ls.into()))
}
pub fn app(f: Expr, a: Expr) -> Expr {
    node(App(f, a))
}
pub fn lam(d: Expr, b: Expr) -> Expr {
    node(Lam(d, b))
}
pub fn pi(d: Expr, b: Expr) -> Expr {
    node(Pi(d, b))
}
pub fn let_(t: Expr, v: Expr, b: Expr) -> Expr {
    node(Let(t, v, b))
}
pub fn nat(n: BigUint) -> Expr {
    node(Nat(Rc::new(n)))
}
pub fn str_lit(s: &str) -> Expr {
    node(Str(s.into()))
}
pub fn proj(s: Name, i: u32, e: Expr) -> Expr {
    node(Proj(s, i, e))
}

pub fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, app)
}

/// Fold Pis: `doms[0]` is outermost; each domain is valid at its own depth.
pub fn pis(doms: Vec<Expr>, body: Expr) -> Expr {
    doms.into_iter().rev().fold(body, |b, d| pi(d, b))
}

pub fn lams(doms: Vec<Expr>, body: Expr) -> Expr {
    doms.into_iter().rev().fold(body, |b, d| lam(d, b))
}

/// The variable at de Bruijn *level* `lvl` seen from depth `depth`.
pub fn var(depth: usize, lvl: usize) -> Expr {
    bvar((depth - 1 - lvl) as u32)
}

pub fn head_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e.clone();
    while let App(g, a) = &f.kind {
        args.push(a.clone());
        let g = g.clone();
        f = g;
    }
    args.reverse();
    (f, args)
}

pub fn head(e: &Expr) -> &Expr {
    let mut f = e;
    while let App(g, _) = &f.kind {
        f = g;
    }
    f
}

pub fn const_name(e: &Expr) -> Option<&Name> {
    match &e.kind {
        Const(n, _) => Some(n),
        _ => None,
    }
}

/// Results remembered by node address for the rest of one traversal, once
/// it has visited `MEMO_AFTER` nodes (small terms are not worth the table;
/// until then a revisited node is just traversed again).
struct Memo<K, V> {
    visits: u32,
    seen: FxHashMap<K, V>,
}

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Memo { visits: 0, seen: FxHashMap::default() }
    }
}

const MEMO_AFTER: u32 = 64;

impl<K, V> Memo<K, V> {
    /// Count a visit; is the table in use?
    fn visit(&mut self) -> bool {
        self.visits = self.visits.saturating_add(1);
        self.visits > MEMO_AFTER
    }
}

/// Alpha-equivalence (= structural equality, binder data is not stored).
///
/// Pairs of nodes with more than one reference that were found equal are
/// remembered for the rest of the call, so two equal terms that are small
/// as graphs but not physically shared are compared in time linear in the
/// graphs, not in their trees (see `map_vars`). Only equal pairs are
/// remembered: the first unequal pair decides the whole comparison.
pub fn eq(a: &Expr, b: &Expr) -> bool {
    eq_shared(a, b, &mut Memo::default())
}

fn eq_shared(a: &Expr, b: &Expr, memo: &mut Memo<(*const Node, *const Node), ()>) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    if a.hash != b.hash || a.lbr != b.lbr || a.has_param != b.has_param {
        return false;
    }
    // Both inputs are borrowed for the whole call, so these addresses stay valid.
    let shared = matches!(a.kind, App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..))
        && memo.visit()
        && Rc::strong_count(a) > 1
        && Rc::strong_count(b) > 1;
    let key = (Rc::as_ptr(a), Rc::as_ptr(b));
    if shared && memo.seen.contains_key(&key) {
        return true;
    }
    let mut go = |x: &Expr, y: &Expr| eq_shared(x, y, memo);
    let r = match (&a.kind, &b.kind) {
        (BVar(i), BVar(j)) => i == j,
        (Sort(l), Sort(m)) => l == m,
        (Const(n, ls), Const(m, ms)) => n == m && ls == ms,
        (App(f, x), App(g, y)) => go(f, g) && go(x, y),
        (Lam(d, b), Lam(e, c)) | (Pi(d, b), Pi(e, c)) => go(d, e) && go(b, c),
        (Let(t, v, b), Let(s, w, c)) => go(t, s) && go(v, w) && go(b, c),
        (Nat(n), Nat(m)) => n == m,
        (Str(s), Str(t)) => s == t,
        (Proj(s, i, x), Proj(t, j, y)) => s == t && i == j && go(x, y),
        _ => false,
    };
    if r && shared {
        memo.seen.insert(key, ());
    }
    r
}

/// Rebuild `e` with `f` applied to variable occurrences. `f(i, off)` gets a
/// loose index `i >= off` (at binder offset `off`) and returns the new term.
/// Subterms with no variable at or above the offset are shared.
///
/// Sharing is preserved: a node with more than one reference may be reached
/// again by another path, so its result is remembered per offset for the
/// rest of this call (as Lean's `replace` does). Without this, a term that
/// is small as a graph but large as a tree (an exported proof, or one built
/// by substituting a term for a variable that occurs several times) is
/// rebuilt as the tree, exponentially in the nesting.
fn map_vars(e: &Expr, off: u32, f: &dyn Fn(u32, u32) -> Expr) -> Expr {
    map_vars_shared(e, off, f, &mut Memo::default())
}

fn map_vars_shared(
    e: &Expr,
    off: u32,
    f: &dyn Fn(u32, u32) -> Expr,
    memo: &mut Memo<(*const Node, u32), Expr>,
) -> Expr {
    if e.lbr <= off {
        return e.clone();
    }
    // The input is borrowed for the whole call, so these addresses stay valid.
    let shared = memo.visit() && Rc::strong_count(e) > 1;
    if shared && let Some(r) = memo.seen.get(&(Rc::as_ptr(e), off)) {
        return r.clone();
    }
    let mut go = |x: &Expr, off: u32| map_vars_shared(x, off, f, memo);
    let r = match &e.kind {
        BVar(i) => f(*i, off),
        App(g, a) => app(go(g, off), go(a, off)),
        Lam(d, b) => lam(go(d, off), go(b, off + 1)),
        Pi(d, b) => pi(go(d, off), go(b, off + 1)),
        Let(t, v, b) => let_(go(t, off), go(v, off), go(b, off + 1)),
        Proj(s, i, x) => proj(s.clone(), *i, go(x, off)),
        _ => e.clone(),
    };
    if shared {
        memo.seen.insert((Rc::as_ptr(e), off), r.clone());
    }
    r
}

/// Shift loose variables `>= cutoff` up by `n`.
pub fn lift(e: &Expr, cutoff: u32, n: u32) -> Expr {
    if n == 0 {
        return e.clone();
    }
    map_vars(e, cutoff, &|i, _| bvar(i + n))
}

/// Substitute the outermost `vals.len()` loose variables of `body`:
/// `BVar(k)` (`k < n`) becomes `vals[n-1-k]`, and higher variables drop by `n`.
/// So `instantiate(b, [a1, a2])` is the body of `(λ x y. b) a1 a2`.
pub fn instantiate(body: &Expr, vals: &[Expr]) -> Expr {
    let n = vals.len() as u32;
    if n == 0 {
        return body.clone();
    }
    map_vars(body, 0, &|i, off| {
        let k = i - off;
        if k < n { lift(&vals[(n - 1 - k) as usize], 0, off) } else { bvar(i - n) }
    })
}

pub fn instantiate1(body: &Expr, v: &Expr) -> Expr {
    instantiate(body, std::slice::from_ref(v))
}

/// Re-express `e`, valid at depth `src`, at depth `tgt`, sending source level
/// `l` to target level `map(l)`.
pub fn remap(e: &Expr, src: usize, tgt: usize, map: &dyn Fn(usize) -> usize) -> Expr {
    map_vars(e, 0, &|i, off| {
        let lvl = src - 1 - (i - off) as usize;
        bvar((tgt - 1 - map(lvl)) as u32 + off)
    })
}

/// Instantiate universe parameters by position.
pub fn inst_params(e: &Expr, ps: &[Name], ls: &[Level]) -> Expr {
    if !e.has_param || ps.is_empty() {
        return e.clone();
    }
    match &e.kind {
        Sort(l) => sort(l.instantiate(ps, ls)),
        Const(n, us) => cnst(n.clone(), us.iter().map(|l| l.instantiate(ps, ls)).collect()),
        App(f, a) => app(inst_params(f, ps, ls), inst_params(a, ps, ls)),
        Lam(d, b) => lam(inst_params(d, ps, ls), inst_params(b, ps, ls)),
        Pi(d, b) => pi(inst_params(d, ps, ls), inst_params(b, ps, ls)),
        Let(t, v, b) => let_(inst_params(t, ps, ls), inst_params(v, ps, ls), inst_params(b, ps, ls)),
        Proj(s, i, x) => proj(s.clone(), *i, inst_params(x, ps, ls)),
        _ => e.clone(),
    }
}

/// Does any constant satisfying `p` occur in `e`?
pub fn mentions(e: &Expr, p: &dyn Fn(&Name) -> bool) -> bool {
    match &e.kind {
        Const(n, _) => p(n),
        App(f, a) => mentions(f, p) || mentions(a, p),
        Lam(d, b) | Pi(d, b) => mentions(d, p) || mentions(b, p),
        Let(t, v, b) => mentions(t, p) || mentions(v, p) || mentions(b, p),
        Proj(_, _, x) => mentions(x, p),
        _ => false,
    }
}

/// Visit every constant (with its levels).
pub fn for_each_const(e: &Expr, f: &mut dyn FnMut(&Name, &[Level])) {
    match &e.kind {
        Const(n, ls) => f(n, ls),
        App(g, a) => {
            for_each_const(g, f);
            for_each_const(a, f)
        }
        Lam(d, b) | Pi(d, b) => {
            for_each_const(d, f);
            for_each_const(b, f)
        }
        Let(t, v, b) => {
            for_each_const(t, f);
            for_each_const(v, f);
            for_each_const(b, f)
        }
        Proj(_, _, x) => for_each_const(x, f),
        _ => {}
    }
}

/// Longest rendering `show` produces (bytes, before the final `…`).
pub const SHOW_LIMIT: usize = 1 << 16;

/// A plain rendering for messages and the axiom summary. Binders are named
/// by depth (`x0`, `x1`, ...). Renderings longer than `SHOW_LIMIT` are cut
/// off with `…`: a term that is small as a graph can be exponentially large
/// as a tree.
pub fn show(e: &Expr) -> String {
    let mut s = String::new();
    show_at(e, 0, &mut s);
    if s.len() > SHOW_LIMIT {
        let mut cut = SHOW_LIMIT;
        while !s.is_char_boundary(cut) {
            cut -= 1;
        }
        s.truncate(cut);
        s.push('…');
    }
    s
}

fn show_at(e: &Expr, depth: usize, out: &mut String) {
    use crate::level::display;
    if out.len() > SHOW_LIMIT {
        return;
    }
    match &e.kind {
        BVar(i) => {
            let i = *i as usize;
            if i < depth { out.push_str(&format!("x{}", depth - 1 - i)) } else { out.push_str(&format!("#{i}")) }
        }
        Sort(l) => out.push_str(&format!("Sort {}", display(l))),
        Const(n, ls) => {
            out.push_str(&n.to_string());
            if !ls.is_empty() {
                let v: Vec<String> = ls.iter().map(display).collect();
                out.push_str(&format!(".{{{}}}", v.join(", ")));
            }
        }
        App(..) => {
            let (f, args) = head_args(e);
            out.push('(');
            show_at(&f, depth, out);
            for a in args {
                out.push(' ');
                show_at(&a, depth, out);
            }
            out.push(')');
        }
        Lam(d, b) | Pi(d, b) => {
            let kw = if matches!(e.kind, Lam(..)) { "fun" } else { "Π" };
            out.push_str(&format!("({kw} (x{depth} : "));
            show_at(d, depth, out);
            out.push_str(if kw == "fun" { ") => " } else { "), " });
            show_at(b, depth + 1, out);
            out.push(')');
        }
        Let(t, v, b) => {
            out.push_str(&format!("(let x{depth} : "));
            show_at(t, depth, out);
            out.push_str(" := ");
            show_at(v, depth, out);
            out.push_str("; ");
            show_at(b, depth + 1, out);
            out.push(')');
        }
        Nat(n) => out.push_str(&n.to_string()),
        Str(s) => out.push_str(&format!("{s:?}")),
        Proj(s, i, x) => {
            show_at(x, depth, out);
            out.push_str(&format!(".{s}#{i}"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn beta_instantiation() {
        // (λ x y. x y #0) a b  where #0 under both binders is free var #0 -> #0 - 2 + ...
        let body = app(app(bvar(1), bvar(0)), bvar(2));
        let a = cnst(Name::of("a"), vec![]);
        let b = cnst(Name::of("b"), vec![]);
        let r = instantiate(&body, &[a.clone(), b.clone()]);
        assert!(eq(&r, &app(app(a, b), bvar(0))));
    }

    #[test]
    fn instantiate_under_binder_lifts() {
        // λ z. #1  with #1 := #0 (a free var in outer context) gives λ z. #1
        let body = lam(sort(Level::Zero), bvar(1));
        let r = instantiate1(&body, &bvar(0));
        assert!(eq(&r, &lam(sort(Level::Zero), bvar(1))));
    }

    #[test]
    fn keys_are_structural() {
        use crate::level;
        use std::collections::HashSet;
        let c = |n: &str, ls: Vec<Level>| cnst(Name::of(n), ls);
        let u = Level::Param(Name::of("u"));
        let v = Level::Param(Name::of("v"));
        // Separately built equal terms are one key.
        let t1 = app(c("f", vec![u.clone()]), nat(BigUint::from(7u32)));
        let t2 = app(c("f", vec![u.clone()]), nat(BigUint::from(7u32)));
        assert!(!Rc::ptr_eq(&t1, &t2));
        assert_eq!(t1.hash, t2.hash);
        let mut set = HashSet::new();
        set.insert(Key(t1.clone()));
        assert!(set.contains(&Key(t2)));
        // Different levels, literals, variables, binders or projections are not.
        let others = [
            app(c("f", vec![v]), nat(BigUint::from(7u32))),
            app(c("f", vec![level::succ(&u)]), nat(BigUint::from(7u32))),
            app(c("f", vec![u.clone()]), nat(BigUint::from(8u32))),
            app(c("f", vec![u.clone()]), bvar(0)),
            lam(sort(Level::Zero), bvar(0)),
            pi(sort(Level::Zero), bvar(0)),
            proj(Name::of("P"), 0, t1.clone()),
            proj(Name::of("P"), 1, t1.clone()),
        ];
        for (i, o) in others.iter().enumerate() {
            assert!(!set.contains(&Key(o.clone())), "{i}");
            for p in &others[i + 1..] {
                assert!(!eq(o, p));
            }
        }
    }

    #[test]
    fn remap_inserts_binders() {
        // At depth 2 ([p, f]) the term `p f` is `#1 #0`. Re-expressed in
        // [p, m1, m2, f] it becomes `#3 #0`.
        let e = app(bvar(1), bvar(0));
        let r = remap(&e, 2, 4, &|l| if l == 0 { 0 } else { 3 });
        assert!(eq(&r, &app(bvar(3), bvar(0))));
    }
}
