//! The abstract syntax tree. Every node carries the [`Span`] of the source it
//! was parsed from. Parentheses are kept (`TermKind::Paren`) so that printing
//! is faithful and round-trips.

use crate::lexer::TokenKind;
use crate::span::Span;

/// A possibly dotted name. `parts` hold the unquoted components; a hole
/// binder `_` is the single part `"_"`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Name {
    pub parts: Vec<String>,
    pub span: Span,
}

impl Name {
    pub fn new(s: &str, span: Span) -> Name {
        Name {
            parts: s.split('.').map(str::to_string).collect(),
            span,
        }
    }

    /// Dotted form without quotes, e.g. `Nat.succ`.
    pub fn dotted(&self) -> String {
        self.parts.join(".")
    }

    pub fn is_hole(&self) -> bool {
        self.parts.len() == 1 && self.parts[0] == "_"
    }
}

// ---------------------------------------------------------------- levels

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Level {
    pub kind: LevelKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LevelKind {
    Num(u64),
    Param(String),
    /// `l + n`
    Add(Box<Level>, u64),
    Max(Vec<Level>),
    IMax(Vec<Level>),
    Hole,
    Paren(Box<Level>),
    Missing,
}

// ---------------------------------------------------------------- terms

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Term {
    pub kind: TermKind,
    pub span: Span,
}

impl Term {
    pub fn new(kind: TermKind, span: Span) -> Term {
        Term { kind, span }
    }

    pub fn missing(at: u32) -> Term {
        Term::new(TermKind::Missing, Span::point(at))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SortKind {
    Sort,
    Type,
    Prop,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PiStyle {
    /// `∀ x, p` / `forall x, p`
    Forall,
    /// `Π x, p`
    Pi,
    /// `(x : A) → B`
    Arrow,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TermKind {
    Ident {
        name: Name,
        univs: Option<Vec<Level>>,
    },
    /// `.succ` (leading-dot constructor notation)
    DotIdent(Name),
    /// `@f`
    Explicit(Box<Term>),
    /// Numeral in its source spelling (`42`, `0xff`).
    Num(String),
    /// Decoded string literal.
    Str(String),
    Char(char),
    /// `_`
    Hole,
    /// `?m` or `?_` (name `None`)
    SyntheticHole(Option<Name>),
    Sorry,
    /// `·` placeholder
    Cdot,
    /// `Sort u`, `Type u`, `Prop`, `Type*`
    Sort {
        kind: SortKind,
        level: Option<Level>,
        star: bool,
    },
    App {
        func: Box<Term>,
        args: Vec<Arg>,
    },
    /// Binary operator from the operator table (not `→`).
    Binop {
        op: String,
        lhs: Box<Term>,
        rhs: Box<Term>,
    },
    Prefix {
        op: String,
        arg: Box<Term>,
    },
    Postfix {
        op: String,
        arg: Box<Term>,
    },
    /// General user notation.
    Mixfix {
        parts: Vec<MixPart>,
    },
    /// Non-dependent arrow `A → B`.
    Arrow {
        dom: Box<Term>,
        cod: Box<Term>,
    },
    Pi {
        binders: Vec<Binder>,
        body: Box<Term>,
        style: PiStyle,
    },
    Exists {
        binders: Vec<Binder>,
        body: Box<Term>,
    },
    Fun {
        binders: Vec<FunBinder>,
        body: Box<Term>,
    },
    /// `fun | p => e | ...`
    FunMatch {
        alts: Vec<MatchAlt>,
    },
    Let {
        decl: LetDecl,
        body: Box<Term>,
    },
    Have {
        decl: LetDecl,
        body: Box<Term>,
    },
    Show {
        ty: Box<Term>,
        from: ShowFrom,
    },
    If {
        hyp: Option<Name>,
        cond: Box<Term>,
        then_branch: Box<Term>,
        else_branch: Box<Term>,
    },
    /// `match (motive := T)? discrs with alts`
    Match {
        motive: Option<Box<Term>>,
        discrs: Vec<Discr>,
        alts: Vec<MatchAlt>,
    },
    /// `if let pat := val then a else b`
    IfLet {
        pat: Box<Term>,
        val: Box<Term>,
        then_branch: Box<Term>,
        else_branch: Box<Term>,
    },
    /// `let rec f := v, g := w; body`
    LetRec {
        decls: Vec<LetDecl>,
        body: Box<Term>,
    },
    /// `do` block.
    Do(DoSeq),
    /// `(← e)` inside a `do` block.
    NestedAction(Box<Term>),
    /// `∀ x ∈ s, p`, `∃ x < n, p` (Lean's binder predicates).
    BoundedQuant {
        quant: Quantifier,
        names: Vec<Name>,
        pred: BinderPred,
        body: Box<Term>,
    },
    /// `{x | p}`, `{x : A | p}`, `{x ∈ s | p}`
    SetBuilder {
        var: Name,
        ty: Option<Box<Term>>,
        pred_bound: Option<BinderPred>,
        pred: Box<Term>,
    },
    /// `Σ x, B`, `Σ' x, B`, `(x : A) × B`, `(x : A) ×' B`
    Sigma {
        binders: Vec<Binder>,
        body: Box<Term>,
        /// `Σ'` / `×'` (`PSigma`).
        psigma: bool,
        /// Written `(x : A) × B` rather than `Σ x, B`.
        infix: bool,
    },
    /// `⟨a, b⟩`
    AnonCtor(Vec<Term>),
    /// `(a, b, c)`
    Tuple(Vec<Term>),
    /// `()`
    Unit,
    /// `(e)`
    Paren(Box<Term>),
    /// `(e : T)`
    Ascription {
        term: Box<Term>,
        ty: Box<Term>,
    },
    /// `e |>.f args` (a numeric field `e |>.1` is the single-part name `1`)
    PipeProj {
        term: Box<Term>,
        field: Name,
        args: Vec<Arg>,
    },
    /// `e.1`, `e.foo`
    Proj {
        term: Box<Term>,
        field: ProjField,
    },
    /// `{ x := 1, y := 2 }`, `{ s with x := 1 }`
    StructInst {
        base: Option<Box<Term>>,
        fields: Vec<FieldVal>,
    },
    /// `{ x // p }`, `{ x : A // p }`
    Subtype {
        var: Name,
        ty: Option<Box<Term>>,
        pred: Box<Term>,
    },
    /// `[a, b, c]`
    ListLit(Vec<Term>),
    /// `‹T›`
    Assumption(Box<Term>),
    /// `no_implicit_lambda% t`: elaborate `t` without implicit lambdas.
    NoImplicitLambda(Box<Term>),
    By(TacticSeq),
    Calc(Calc),
    /// Unparseable input (a diagnostic was emitted).
    Error,
    /// A required term was absent (a diagnostic was emitted).
    Missing,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Quantifier {
    Forall,
    Exists,
}

/// `∈ s`, `< n`, ... after a bound variable.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BinderPred {
    pub op: String,
    pub bound: Box<Term>,
}

/// Operators allowed in binder predicates (`∀ x op t, p`).
pub const BINDER_PRED_OPS: &[&str] = &[
    ">", "≥", ">=", "<", "≤", "<=", "≠", "∈", "∉", "⊆", "⊂", "⊇", "⊃", "∣",
];

/// The elements of a `do` block, one per line (or separated by `;`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DoSeq {
    pub elems: Vec<DoElem>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DoElem {
    pub kind: DoElemKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DoElemKind {
    /// `let (mut)? x := e`
    Let {
        mutable: bool,
        decl: LetDecl,
    },
    /// `let (mut)? pat (: T)? ← e`
    LetArrow {
        mutable: bool,
        pat: Term,
        ty: Option<Term>,
        val: Term,
    },
    /// `let rec f := v, ...`
    LetRec(Vec<LetDecl>),
    /// `have h : p := e`
    Have(LetDecl),
    /// `x := e` / `x ← e`
    Reassign {
        name: Name,
        arrow: bool,
        val: Term,
    },
    /// A term evaluated for its effect (or the block's result).
    Expr(Term),
    /// `return e?`
    Return(Option<Term>),
    /// `if (h :)? c then … (else …)?`; with `let_pat`, `if let pat := c then …`.
    /// An `else if` chain is an `else` branch holding a single `If`.
    If {
        hyp: Option<Name>,
        let_pat: Option<Term>,
        cond: Term,
        then_branch: DoSeq,
        else_branch: Option<DoSeq>,
    },
    /// `unless c do …`
    Unless {
        cond: Term,
        body: DoSeq,
    },
    /// `for x in xs do …`
    For {
        pat: Term,
        coll: Term,
        body: DoSeq,
    },
    /// `match discrs with | p => …`
    Match {
        discrs: Vec<Discr>,
        alts: Vec<DoAlt>,
    },
    Break,
    Continue,
}

/// `| pats => do-elements` in a `do`-level `match`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DoAlt {
    pub pats: Vec<Vec<Term>>,
    pub body: DoSeq,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum MixPart {
    Atom(String),
    Arg(Term),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Arg {
    Pos(Term),
    /// `(x := e)`
    Named {
        name: Name,
        val: Term,
        span: Span,
    },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ProjField {
    Index(u32),
    Name(Name),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinderKind {
    /// `(x : A)` or a bare `x`
    Explicit,
    /// `{x : A}`
    Implicit,
    /// `⦃x : A⦄`
    StrictImplicit,
    /// `[inst : C α]` / `[C α]`
    Inst,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Binder {
    pub kind: BinderKind,
    /// Empty for anonymous instance binders `[C α]`.
    pub names: Vec<Name>,
    pub ty: Option<Term>,
    /// `(x : A := v)`
    pub default: Option<Term>,
    /// False for unbracketed binders such as `x` or `x y : A` in `fun`/`∀`.
    pub bracketed: bool,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum FunBinder {
    Binder(Binder),
    /// A pattern such as `⟨a, b⟩`.
    Pattern(Term),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LetLhs {
    Name(Name),
    Pattern(Box<Term>),
    /// `have : p := ...`
    Anonymous,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LetDecl {
    pub lhs: LetLhs,
    pub binders: Vec<Binder>,
    pub ty: Option<Box<Term>>,
    /// `None` only for tactic `have h : p` (which opens a goal).
    pub val: Option<Box<Term>>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ShowFrom {
    None,
    From(Box<Term>),
    By(TacticSeq),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Discr {
    pub hyp: Option<Name>,
    pub term: Term,
}

/// `| p₁, p₂ | q₁, q₂ => rhs`
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MatchAlt {
    pub pats: Vec<Vec<Term>>,
    pub rhs: Term,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FieldVal {
    pub name: Name,
    pub binders: Vec<Binder>,
    pub val: Term,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Calc {
    pub steps: Vec<CalcStep>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CalcStep {
    pub term: Term,
    /// `None` only for a bare first step `calc a`.
    pub proof: Option<Term>,
    pub span: Span,
}

// ---------------------------------------------------------------- tactics

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TacticSeq {
    pub tactics: Vec<Tactic>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Tactic {
    pub kind: TacticKind,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InductionKind {
    Induction,
    Cases,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TacticKind {
    Intro(Vec<Term>),
    Exact(Term),
    Apply(Term),
    Refine(Term),
    /// `exact?`
    ExactQuestion,
    Show(Term),
    Have(LetDecl),
    Let(LetDecl),
    /// `obtain pat (: ty)? (:= val)?`
    Obtain {
        pat: Term,
        ty: Option<Term>,
        val: Option<Term>,
    },
    Induction {
        kind: InductionKind,
        targets: Vec<Term>,
        /// `cases h : e`: the name of the equation `e = c …` per target.
        target_hyps: Vec<Option<Name>>,
        /// `using r`: an eliminator, possibly with named arguments
        /// (`using T.rec (motive_2 := M)`).
        using: Option<Term>,
        generalizing: Vec<Name>,
        alts: Vec<InductionAlt>,
    },
    /// `rw`, `rewrite`, `rwa`, `erw`
    Rewrite {
        variant: String,
        rules: Vec<RwRule>,
        loc: Option<Location>,
    },
    /// `simp`, `simp_all`, `dsimp`, `simpa`, `simp?` ...
    Simp {
        variant: String,
        only: bool,
        args: Vec<SimpArg>,
        loc: Option<Location>,
        using: Option<Term>,
    },
    Calc(Calc),
    Match {
        motive: Option<Term>,
        discrs: Vec<Discr>,
        alts: Vec<TacticAlt>,
    },
    /// `if h : c then tacs else tacs`
    If {
        hyp: Option<Name>,
        cond: Term,
        then_branch: TacticSeq,
        else_branch: TacticSeq,
    },
    /// Argument-free core tactics: `rfl`, `omega`, `constructor`, ...
    Atomic(String),
    /// `· tacs`
    Bullet(TacticSeq),
    /// `t <;> u`
    Then(Box<Tactic>, Box<Tactic>),
    /// `first | t | u`
    First(Vec<TacticSeq>),
    Repeat(TacticSeq),
    Try(TacticSeq),
    AllGoals(TacticSeq),
    AnyGoals(TacticSeq),
    /// `(tacs)`
    Paren(TacticSeq),
    /// `case tag x y => tacs`
    Case {
        tag: Name,
        args: Vec<Name>,
        body: TacticSeq,
    },
    /// `next x y => tacs`
    Next {
        args: Vec<Name>,
        body: TacticSeq,
    },
    /// Any other tactic: its name and the raw token trees up to its end.
    Raw {
        name: String,
        args: Vec<TokenTree>,
    },
    Error,
}

impl Tactic {
    /// The tactic's leading keyword.
    pub fn name(&self) -> String {
        match &self.kind {
            TacticKind::Intro(_) => "intro".into(),
            TacticKind::Exact(_) => "exact".into(),
            TacticKind::Apply(_) => "apply".into(),
            TacticKind::Refine(_) => "refine".into(),
            TacticKind::ExactQuestion => "exact?".into(),
            TacticKind::Show(_) => "show".into(),
            TacticKind::Have(_) => "have".into(),
            TacticKind::Let(_) => "let".into(),
            TacticKind::Obtain { .. } => "obtain".into(),
            TacticKind::Induction {
                kind: InductionKind::Induction,
                ..
            } => "induction".into(),
            TacticKind::Induction {
                kind: InductionKind::Cases,
                ..
            } => "cases".into(),
            TacticKind::Rewrite { variant, .. } | TacticKind::Simp { variant, .. } => {
                variant.clone()
            }
            TacticKind::Calc(_) => "calc".into(),
            TacticKind::Match { .. } => "match".into(),
            TacticKind::If { .. } => "if".into(),
            TacticKind::Atomic(n) | TacticKind::Raw { name: n, .. } => n.clone(),
            TacticKind::Bullet(_) => "·".into(),
            TacticKind::Then(..) => "<;>".into(),
            TacticKind::First(_) => "first".into(),
            TacticKind::Repeat(_) => "repeat".into(),
            TacticKind::Try(_) => "try".into(),
            TacticKind::AllGoals(_) => "all_goals".into(),
            TacticKind::AnyGoals(_) => "any_goals".into(),
            TacticKind::Paren(_) => "(".into(),
            TacticKind::Case { .. } => "case".into(),
            TacticKind::Next { .. } => "next".into(),
            TacticKind::Error => "<error>".into(),
        }
    }
}

/// `| ctor args => tacs`
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct InductionAlt {
    pub ctor: Name,
    pub args: Vec<Name>,
    pub body: TacticSeq,
    pub span: Span,
}

/// `| pats => tacs` in tactic `match`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TacticAlt {
    pub pats: Vec<Vec<Term>>,
    pub body: TacticSeq,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RwRule {
    /// `← h`
    pub rev: bool,
    pub term: Term,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SimpArg {
    Lemma {
        rev: bool,
        term: Term,
        span: Span,
    },
    /// `-foo`
    Erase(Name),
    /// `*`
    Star(Span),
}

/// `at h₁ h₂ ⊢` / `at *`
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Location {
    pub hyps: Vec<Name>,
    pub goal: bool,
    pub wildcard: bool,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Delim {
    Paren,
    Bracket,
    Brace,
    Angle,
}

impl Delim {
    pub fn open(self) -> &'static str {
        match self {
            Delim::Paren => "(",
            Delim::Bracket => "[",
            Delim::Brace => "{",
            Delim::Angle => "⟨",
        }
    }

    pub fn close(self) -> &'static str {
        match self {
            Delim::Paren => ")",
            Delim::Bracket => "]",
            Delim::Brace => "}",
            Delim::Angle => "⟩",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TokenTree {
    Leaf {
        kind: TokenKind,
        text: String,
        span: Span,
    },
    Group {
        delim: Delim,
        trees: Vec<TokenTree>,
        span: Span,
    },
}

// ---------------------------------------------------------------- commands

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Module {
    pub commands: Vec<Command>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Command {
    pub kind: CommandKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum OptionValue {
    Bool(bool),
    Num(String),
    Str(String),
    Ident(Name),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CommandKind {
    Decl(Box<Decl>),
    Import(Name),
    Namespace(Name),
    Section {
        name: Option<Name>,
        noncomputable: bool,
    },
    End(Option<Name>),
    Variable(Vec<Binder>),
    /// `include x y`: the section variables `x`, `y` are parameters of every
    /// following declaration of the section, used or not.
    Include(Vec<Name>),
    /// `omit x y`: undo `include x y` (and, for an instance-implicit
    /// variable, its inclusion because its type's variables are used).
    Omit(Vec<Name>),
    Universe(Vec<Name>),
    Open(Vec<Name>),
    SetOption {
        name: Name,
        value: OptionValue,
    },
    Check(Term),
    Eval(Term),
    Reduce(Term),
    Print(Name),
    /// `#print axioms X`
    PrintAxioms(Name),
    Mutual(Vec<Command>),
    Notation(Box<NotationDecl>),
    /// `attribute [simp] foo bar`
    Attribute {
        attrs: Vec<Attribute>,
        names: Vec<Name>,
    },
    /// `open` forms other than the plain `open A B` (which is [`CommandKind::Open`]).
    OpenDecl(OpenDecl),
    /// `export X (a b)`
    Export {
        ns: Name,
        names: Vec<Name>,
    },
    /// `cmd in body`, e.g. `open X in def …`: `cmd` scoped to `body` only.
    In {
        cmd: Box<Command>,
        body: Box<Command>,
    },
    /// `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`,
    /// `declare_syntax_cat`: kept as an opaque run of token trees.
    Opaque(Box<OpaqueCommand>),
    /// Unparseable command (a diagnostic was emitted).
    Error,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum OpenDecl {
    /// `open X (a b)`
    Only { ns: Name, names: Vec<Name> },
    /// `open X hiding a b`
    Hiding { ns: Name, names: Vec<Name> },
    /// `open X renaming a → b, c → d`
    Renaming {
        ns: Name,
        renames: Vec<(Name, Name)>,
    },
    /// `open scoped X Y`
    Scoped(Vec<Name>),
}

/// Keywords of the commands that are parsed as [`OpaqueCommand`]s.
pub const OPAQUE_COMMAND_KEYWORDS: &[&str] = &[
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "declare_syntax_cat",
];

/// A command whose grammar is not modelled (macros and syntax extensions):
/// its keyword and the token trees up to the next command.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OpaqueCommand {
    pub doc: Option<String>,
    pub attrs: Vec<Attribute>,
    pub mods: Modifiers,
    pub keyword: String,
    pub keyword_span: Span,
    pub tokens: Vec<TokenTree>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Attribute {
    pub name: Name,
    pub args: Vec<TokenTree>,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Modifiers {
    pub private: bool,
    pub protected: bool,
    pub noncomputable: bool,
    pub partial: bool,
    pub unsafe_: bool,
    pub local: bool,
    pub scoped: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Decl {
    pub doc: Option<String>,
    pub attrs: Vec<Attribute>,
    pub mods: Modifiers,
    pub kind: DeclKind,
    /// `None` for `example` and anonymous instances.
    pub name: Option<Name>,
    pub univ_params: Vec<Name>,
    pub binders: Vec<Binder>,
    pub ty: Option<Term>,
    pub value: DeclValue,
    pub termination_by: Option<Term>,
    pub decreasing_by: Option<TacticSeq>,
    pub where_decls: Vec<WhereDecl>,
    pub deriving: Vec<Name>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Def,
    Theorem,
    Lemma,
    Axiom,
    Abbrev,
    Opaque,
    Example,
    Instance {
        priority: Option<Term>,
    },
    Inductive {
        ctors: Vec<Ctor>,
        is_class: bool,
    },
    Structure {
        is_class: bool,
        extends: Vec<Term>,
        ctor: Option<Name>,
        fields: Vec<StructField>,
    },
}

impl DeclKind {
    pub fn keyword(&self) -> &'static str {
        match self {
            DeclKind::Def => "def",
            DeclKind::Theorem => "theorem",
            DeclKind::Lemma => "lemma",
            DeclKind::Axiom => "axiom",
            DeclKind::Abbrev => "abbrev",
            DeclKind::Opaque => "opaque",
            DeclKind::Example => "example",
            DeclKind::Instance { .. } => "instance",
            DeclKind::Inductive {
                is_class: false, ..
            } => "inductive",
            DeclKind::Inductive { is_class: true, .. } => "class inductive",
            DeclKind::Structure {
                is_class: false, ..
            } => "structure",
            DeclKind::Structure { is_class: true, .. } => "class",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DeclValue {
    None,
    /// `:= e`
    Term(Term),
    /// `| p => e ...`
    Equations(Vec<MatchAlt>),
    /// `where x := 1 ...` (structure-instance style)
    Where(Vec<FieldVal>),
}

/// An auxiliary definition in a trailing `where` block.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct WhereDecl {
    pub name: Name,
    pub binders: Vec<Binder>,
    pub ty: Option<Term>,
    pub value: DeclValue,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Ctor {
    pub doc: Option<String>,
    pub name: Name,
    pub binders: Vec<Binder>,
    pub ty: Option<Term>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StructField {
    pub doc: Option<String>,
    pub names: Vec<Name>,
    /// Bracket style for `(x : A)`/`{x : A}`/`[x : A]` fields; `Explicit` for bare.
    pub kind: BinderKind,
    pub bracketed: bool,
    pub binders: Vec<Binder>,
    pub ty: Option<Term>,
    pub default: Option<Term>,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotationKind {
    Notation,
    Infix,
    Infixl,
    Infixr,
    Prefix,
    Postfix,
}

impl NotationKind {
    pub fn keyword(self) -> &'static str {
        match self {
            NotationKind::Notation => "notation",
            NotationKind::Infix => "infix",
            NotationKind::Infixl => "infixl",
            NotationKind::Infixr => "infixr",
            NotationKind::Prefix => "prefix",
            NotationKind::Postfix => "postfix",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prec {
    Num(u32),
    Max,
    Arg,
    Lead,
    Min,
}

impl Prec {
    pub fn value(self) -> u32 {
        match self {
            Prec::Num(n) => n,
            Prec::Max => crate::parser::MAX_PREC,
            Prec::Arg => crate::parser::ARG_PREC,
            Prec::Lead => crate::parser::LEAD_PREC,
            Prec::Min => crate::parser::MIN_PREC,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NotationItem {
    /// A quoted atom, as written (without quotes, whitespace kept).
    Atom(String),
    Var {
        name: Name,
        prec: Option<Prec>,
    },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotationDecl {
    pub doc: Option<String>,
    pub attrs: Vec<Attribute>,
    pub mods: Modifiers,
    pub kind: NotationKind,
    pub prec: Option<Prec>,
    /// `(name := n)`
    pub name: Option<Name>,
    /// `(priority := p)`, as written.
    pub priority: Option<String>,
    pub items: Vec<NotationItem>,
    pub rhs: Term,
    pub span: Span,
}

impl Module {
    /// Names of all declarations (including inside `mutual`), in order.
    pub fn decl_names(&self) -> Vec<String> {
        fn go(cmds: &[Command], out: &mut Vec<String>) {
            for c in cmds {
                match &c.kind {
                    CommandKind::Decl(d) => {
                        if let Some(n) = &d.name {
                            out.push(n.dotted());
                        }
                    }
                    CommandKind::Mutual(cs) => go(cs, out),
                    CommandKind::In { body, .. } => go(std::slice::from_ref(body), out),
                    _ => {}
                }
            }
        }
        let mut out = Vec::new();
        go(&self.commands, &mut out);
        out
    }
}
