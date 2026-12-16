//! Commands and declarations.

use super::{LEAD_PREC, MAX_PREC, Parser, RuleItem, STok};
use crate::ast::*;
use crate::lexer::{TokenKind, is_plain_ident_part, numeral_value, unescape_string};
use crate::span::Span;

const DECL_KEYWORDS: &[&str] = &[
    "def",
    "theorem",
    "lemma",
    "axiom",
    "abbrev",
    "opaque",
    "example",
    "instance",
    "inductive",
    "structure",
    "class",
];

const NOTATION_KEYWORDS: &[&str] = &["notation", "infix", "infixl", "infixr", "prefix", "postfix"];

impl<'s> Parser<'s> {
    pub(crate) fn parse_commands_until_eof(&mut self) -> Vec<Command> {
        self.parse_command_list(false)
    }

    fn parse_command_list(&mut self, in_mutual: bool) -> Vec<Command> {
        let mut out = Vec::new();
        loop {
            let t = self.peek();
            if t.eof || (in_mutual && self.tok_is(t, "end")) {
                break;
            }
            let before = self.pos;
            if self.is_command_start(t) {
                let c = self.with_pos_col(0, |p| p.parse_command());
                out.push(c);
                self.check_command_end();
            } else {
                let start = t.span.start;
                if self.last_diag_start() != Some(start) {
                    let msg = format!("unexpected token '{}'; expected command", self.text(t));
                    self.error_expected(t.span, &msg, &["command"]);
                }
                self.bump();
                self.skip_to_command();
                out.push(Command {
                    kind: CommandKind::Error,
                    span: self.span_from(start),
                });
            }
            if self.pos == before {
                self.bump();
            }
        }
        out
    }

    /// After a command, anything other than another command is junk.
    fn check_command_end(&mut self) {
        let t = self.peek();
        if t.eof || self.is_command_start(t) {
            return;
        }
        if self.last_diag_start() != Some(t.span.start) {
            let msg = format!("unexpected token '{}'; expected command", self.text(t));
            self.error_expected(t.span, &msg, &["command"]);
        }
        self.bump();
        self.skip_to_command();
    }

    fn doc_text(&self, t: STok) -> String {
        let s = self.text(t);
        let s = s.strip_prefix("/--").unwrap_or(s);
        let s = s.strip_suffix("-/").unwrap_or(s);
        s.trim().to_string()
    }

    fn parse_doc(&mut self) -> Option<String> {
        let t = self.peek();
        if t.kind == TokenKind::DocComment && !t.eof {
            self.bump();
            Some(self.doc_text(t))
        } else {
            None
        }
    }

    /// A command, possibly followed by `in` and the command it scopes over.
    fn parse_command(&mut self) -> Command {
        let cmd = self.parse_single_command();
        if !self.at("in") {
            return cmd;
        }
        let start = cmd.span.start;
        self.bump();
        let t = self.peek();
        let body = if self.is_command_start(t) && self.enter() {
            let body = self.parse_command();
            self.leave();
            body
        } else {
            let found = if t.eof {
                "end of input".to_string()
            } else {
                format!("'{}'", self.text(t))
            };
            self.error_expected(
                t.span,
                &format!("expected command after 'in', found {found}"),
                &["command"],
            );
            Command {
                kind: CommandKind::Error,
                span: Span::point(t.span.start),
            }
        };
        Command {
            kind: CommandKind::In {
                cmd: Box::new(cmd),
                body: Box::new(body),
            },
            span: self.span_from(start),
        }
    }

    fn parse_single_command(&mut self) -> Command {
        let start = self.peek().span.start;
        let doc = self.parse_doc();
        let attrs = if self.at("@[") {
            let open = self.bump();
            self.parse_attr_list(open)
        } else {
            Vec::new()
        };
        let mut mods = Modifiers::default();
        loop {
            let t = self.peek();
            if t.kind != TokenKind::Keyword {
                break;
            }
            let flag = match self.text(t) {
                "private" => &mut mods.private,
                "protected" => &mut mods.protected,
                "noncomputable" => &mut mods.noncomputable,
                "partial" => &mut mods.partial,
                "unsafe" => &mut mods.unsafe_,
                "local" => &mut mods.local,
                "scoped" => &mut mods.scoped,
                _ => break,
            };
            *flag = true;
            self.bump();
        }
        let t = self.peek();
        let kw = self.text(t);
        if t.kind == TokenKind::Keyword && DECL_KEYWORDS.contains(&kw) {
            return self.parse_decl(start, doc, attrs, mods);
        }
        if t.kind == TokenKind::Keyword && NOTATION_KEYWORDS.contains(&kw) {
            let d = self.parse_notation(start, doc, attrs, mods);
            let span = d.span;
            return Command {
                kind: CommandKind::Notation(Box::new(d)),
                span,
            };
        }
        if t.kind == TokenKind::Keyword && OPAQUE_COMMAND_KEYWORDS.contains(&kw) {
            return self.parse_opaque_command(start, doc, attrs, mods);
        }
        let decorated = doc.is_some() || !attrs.is_empty() || mods != Modifiers::default();
        if decorated && !(kw == "section" && mods.noncomputable) {
            let found = if t.eof {
                "end of input".to_string()
            } else {
                format!("'{kw}'")
            };
            self.error_expected(
                t.span,
                &format!("expected declaration after modifiers, found {found}"),
                &["def", "theorem", "inductive", "structure"],
            );
            return Command {
                kind: CommandKind::Error,
                span: self.span_from(start),
            };
        }
        let kind = match (t.kind, kw) {
            (TokenKind::Keyword, "namespace") => {
                self.bump();
                match self.expect_ident("namespace name") {
                    Some(n) => CommandKind::Namespace(n),
                    None => CommandKind::Error,
                }
            }
            (TokenKind::Keyword, "section") => {
                self.bump();
                let name = self.optional_same_line_ident();
                CommandKind::Section {
                    name,
                    noncomputable: mods.noncomputable,
                }
            }
            (TokenKind::Keyword, "end") => {
                self.bump();
                CommandKind::End(self.optional_same_line_ident())
            }
            (TokenKind::Keyword, "import") => {
                self.bump();
                match self.expect_ident("module name") {
                    Some(n) => CommandKind::Import(n),
                    None => CommandKind::Error,
                }
            }
            (TokenKind::Keyword, "variable") => {
                self.bump();
                let mut binders = Vec::new();
                while self.at_binder_open() && !self.peek_stopped() {
                    binders.push(self.parse_binder_group());
                }
                if binders.is_empty() {
                    let t = self.peek();
                    self.error_expected(
                        t.span,
                        "expected binder after 'variable'",
                        &["(", "{", "["],
                    );
                }
                CommandKind::Variable(binders)
            }
            (TokenKind::Keyword, "include" | "omit") => {
                self.bump();
                let names = self.ident_run();
                if names.is_empty() {
                    let t = self.peek();
                    self.error_expected(t.span, &format!("expected identifier after '{kw}'"), &["identifier"]);
                }
                if kw == "include" { CommandKind::Include(names) } else { CommandKind::Omit(names) }
            }
            (TokenKind::Keyword, "open") => {
                self.bump();
                self.parse_open()
            }
            (TokenKind::Keyword, "export") => {
                self.bump();
                match self.expect_ident("namespace") {
                    Some(ns) => {
                        let names = self.parse_paren_names();
                        CommandKind::Export { ns, names }
                    }
                    None => CommandKind::Error,
                }
            }
            (TokenKind::Keyword, "universe") => {
                self.bump();
                let mut names = Vec::new();
                while self.at_ident() && !self.peek_stopped() {
                    let n = self.bump();
                    names.push(self.name_of(n));
                }
                if names.is_empty() {
                    let t = self.peek();
                    self.error_expected(
                        t.span,
                        &format!("expected identifier after '{kw}'"),
                        &["identifier"],
                    );
                }
                CommandKind::Universe(names)
            }
            (TokenKind::Keyword, "set_option") => {
                self.bump();
                self.parse_set_option()
            }
            (TokenKind::Keyword, "mutual") => {
                self.bump();
                let cmds = self.parse_command_list(true);
                self.expect("end");
                CommandKind::Mutual(cmds)
            }
            (TokenKind::Keyword, "attribute") => {
                self.bump();
                let mut attrs = Vec::new();
                if self.at("[") {
                    let open = self.bump();
                    attrs = self.parse_attr_list(open);
                } else {
                    self.expect("[");
                }
                let mut names = Vec::new();
                while self.at_ident() && !self.peek_stopped() {
                    let n = self.bump();
                    names.push(self.name_of(n));
                }
                CommandKind::Attribute { attrs, names }
            }
            (TokenKind::HashCommand, "#check" | "#eval" | "#reduce") => {
                self.bump();
                let e = self.parse_term();
                match kw {
                    "#check" => CommandKind::Check(e),
                    "#eval" => CommandKind::Eval(e),
                    _ => CommandKind::Reduce(e),
                }
            }
            (TokenKind::HashCommand, "#print") => {
                self.bump();
                // `#print axioms X` (a declaration named `axioms` is printed
                // with `#print axioms` alone).
                let axioms = self.at("axioms") && self.nth(1).kind == TokenKind::Ident && !self.nth(1).first_on_line;
                if axioms {
                    self.bump();
                }
                match self.expect_ident("name") {
                    Some(n) if axioms => CommandKind::PrintAxioms(n),
                    Some(n) => CommandKind::Print(n),
                    None => CommandKind::Error,
                }
            }
            _ => {
                self.error(t.span, format!("unknown command '{kw}'"));
                self.bump();
                self.skip_to_command();
                CommandKind::Error
            }
        };
        Command {
            kind,
            span: self.span_from(start),
        }
    }

    /// Identifiers on the current logical line (stopping at layout).
    fn ident_run(&mut self) -> Vec<Name> {
        let mut names = Vec::new();
        while self.at_ident() && !self.peek_stopped() {
            let n = self.bump();
            names.push(self.name_of(n));
        }
        names
    }

    /// `(a b c)`; reports an error if the parenthesis or the names are missing.
    fn parse_paren_names(&mut self) -> Vec<Name> {
        if !self.at("(") || self.peek_stopped() {
            let t = self.peek();
            self.error_expected(t.span, "expected '('", &["("]);
            return Vec::new();
        }
        let open = self.bump();
        let names = self.with_pos_col(-1, |p| p.ident_run());
        if names.is_empty() {
            let t = self.peek();
            self.error_expected(t.span, "expected identifier", &["identifier"]);
        }
        self.expect_closer(")", open.span);
        names
    }

    /// After `open`: `A B`, `A (x y)`, `A hiding x y`, `A renaming x → y, …`
    /// or `scoped A B`.
    fn parse_open(&mut self) -> CommandKind {
        if self.at("scoped") && !self.peek_stopped() {
            self.bump();
            let names = self.ident_run();
            if names.is_empty() {
                let t = self.peek();
                self.error_expected(t.span, "expected namespace", &["identifier"]);
            }
            return CommandKind::OpenDecl(OpenDecl::Scoped(names));
        }
        if !self.at_ident() || self.peek_stopped() {
            let t = self.peek();
            self.error_expected(t.span, "expected identifier after 'open'", &["identifier"]);
            return CommandKind::Open(Vec::new());
        }
        let first = self.bump();
        let ns = self.name_of(first);
        if self.peek_stopped() {
            return CommandKind::Open(vec![ns]);
        }
        if self.at("(") {
            let names = self.parse_paren_names();
            return CommandKind::OpenDecl(OpenDecl::Only { ns, names });
        }
        if self.at("hiding") {
            self.bump();
            let names = self.ident_run();
            if names.is_empty() {
                let t = self.peek();
                self.error_expected(
                    t.span,
                    "expected identifier after 'hiding'",
                    &["identifier"],
                );
            }
            return CommandKind::OpenDecl(OpenDecl::Hiding { ns, names });
        }
        if self.at("renaming") {
            self.bump();
            let mut renames = Vec::new();
            while let Some(from) = self.expect_ident("name to rename") {
                if !self.eat("→") && !self.eat("->") {
                    let t = self.peek();
                    self.error_expected(t.span, "expected '→'", &["→"]);
                    break;
                }
                let Some(to) = self.expect_ident("new name") else {
                    break;
                };
                renames.push((from, to));
                if !self.eat(",") {
                    break;
                }
            }
            return CommandKind::OpenDecl(OpenDecl::Renaming { ns, renames });
        }
        let mut names = vec![ns];
        names.extend(self.ident_run());
        CommandKind::Open(names)
    }

    /// `macro …`, `syntax …`, …: token trees up to the next command. String
    /// atoms are added to the symbol table so that later uses still lex.
    fn parse_opaque_command(
        &mut self,
        start: u32,
        doc: Option<String>,
        attrs: Vec<Attribute>,
        mods: Modifiers,
    ) -> Command {
        let kw = self.bump();
        let keyword = self.text(kw).to_string();
        let mut tokens = Vec::new();
        loop {
            let t = self.peek();
            if self.is_sync_point(t) {
                break;
            }
            tokens.push(self.parse_token_tree());
        }
        if matches!(keyword.as_str(), "syntax" | "macro" | "elab") {
            let mut atoms = Vec::new();
            collect_str_atoms(&tokens, &mut atoms);
            let mut changed = false;
            for a in atoms {
                let a = a.trim();
                if !a.is_empty()
                    && !a.chars().any(char::is_whitespace)
                    && !is_plain_ident_part(a)
                    && !self.syms_contains(a)
                {
                    self.add_symbol(a);
                    changed = true;
                }
            }
            if changed {
                self.relex();
            }
        }
        let span = self.span_from(start);
        Command {
            kind: CommandKind::Opaque(Box::new(OpaqueCommand {
                doc,
                attrs,
                mods,
                keyword,
                keyword_span: kw.span,
                tokens,
                span,
            })),
            span,
        }
    }

    fn optional_same_line_ident(&mut self) -> Option<Name> {
        let t = self.peek();
        if self.at_ident() && !t.first_on_line {
            self.bump();
            Some(self.name_of(t))
        } else {
            None
        }
    }

    fn parse_set_option(&mut self) -> CommandKind {
        let Some(name) = self.expect_ident("option name") else {
            return CommandKind::Error;
        };
        let t = self.peek();
        let text = self.text(t);
        let value = match t.kind {
            _ if t.eof || t.first_on_line => None,
            TokenKind::Ident if text == "true" || text == "false" => {
                Some(OptionValue::Bool(text == "true"))
            }
            TokenKind::Ident => Some(OptionValue::Ident(self.name_of(t))),
            TokenKind::Number => Some(OptionValue::Num(text.to_string())),
            TokenKind::Str => Some(OptionValue::Str(unescape_string(text))),
            _ => None,
        };
        match value {
            Some(value) => {
                self.bump();
                CommandKind::SetOption { name, value }
            }
            None => {
                self.error_expected(
                    t.span,
                    "expected option value",
                    &["true", "false", "number", "string"],
                );
                CommandKind::Error
            }
        }
    }

    /// Attributes after `@[` or `[` up to the closing `]`.
    fn parse_attr_list(&mut self, open: STok) -> Vec<Attribute> {
        let mut attrs = Vec::new();
        self.with_pos_col(-1, |p| {
            loop {
                let t = p.peek();
                if p.tok_is(t, "]") || t.eof || p.is_sync_point(t) {
                    break;
                }
                if !matches!(t.kind, TokenKind::Ident | TokenKind::Keyword) {
                    p.error_expected(t.span, "expected attribute name", &["identifier"]);
                    break;
                }
                p.bump();
                let name = p.name_of(t);
                let mut args = Vec::new();
                loop {
                    let n = p.peek();
                    if p.tok_is(n, ",")
                        || p.tok_is(n, "]")
                        || n.eof
                        || p.is_sync_point(n)
                        || p.is_closer(n)
                    {
                        break;
                    }
                    args.push(p.parse_token_tree());
                }
                attrs.push(Attribute {
                    name,
                    args,
                    span: p.span_from(t.span.start),
                });
                if !p.eat(",") {
                    break;
                }
            }
        });
        self.expect_closer("]", open.span);
        attrs
    }

    /// Binders of a declaration signature: bracketed groups and bare names.
    fn parse_sig_binders(&mut self) -> Vec<Binder> {
        let mut binders = Vec::new();
        loop {
            let t = self.peek();
            if self.is_stopped(t) {
                break;
            }
            if self.at_binder_open() {
                binders.push(self.parse_binder_group());
            } else if self.at_binder_name() {
                self.bump();
                binders.push(Binder {
                    kind: BinderKind::Explicit,
                    names: vec![self.name_of(t)],
                    ty: None,
                    default: None,
                    bracketed: false,
                    span: t.span,
                });
            } else {
                break;
            }
        }
        binders
    }

    /// `.{u, v}` directly after a declaration name.
    fn parse_univ_params(&mut self, name_end: u32) -> Vec<Name> {
        let dot = self.peek();
        let brace = self.nth(1);
        if !(self.tok_is(dot, ".") && dot.span.start == name_end && self.tok_is(brace, "{")) {
            return Vec::new();
        }
        self.bump();
        let open = self.bump();
        let mut out = Vec::new();
        while let Some(n) = self.expect_ident("universe parameter") {
            out.push(n);
            if !self.eat(",") {
                break;
            }
        }
        self.expect_closer("}", open.span);
        out
    }

    fn parse_decl(
        &mut self,
        start: u32,
        doc: Option<String>,
        attrs: Vec<Attribute>,
        mods: Modifiers,
    ) -> Command {
        let kw_tok = self.bump();
        let kw = self.text(kw_tok);
        let mut kind = match kw {
            "def" => DeclKind::Def,
            "theorem" => DeclKind::Theorem,
            "lemma" => DeclKind::Lemma,
            "axiom" => DeclKind::Axiom,
            "abbrev" => DeclKind::Abbrev,
            "opaque" => DeclKind::Opaque,
            "example" => DeclKind::Example,
            "instance" => DeclKind::Instance { priority: None },
            "inductive" => DeclKind::Inductive {
                ctors: Vec::new(),
                is_class: false,
            },
            "structure" => DeclKind::Structure {
                is_class: false,
                extends: Vec::new(),
                ctor: None,
                fields: Vec::new(),
            },
            _ => {
                if self.eat("inductive") {
                    DeclKind::Inductive {
                        ctors: Vec::new(),
                        is_class: true,
                    }
                } else {
                    DeclKind::Structure {
                        is_class: true,
                        extends: Vec::new(),
                        ctor: None,
                        fields: Vec::new(),
                    }
                }
            }
        };
        if let DeclKind::Instance { priority } = &mut kind
            && self.at("(")
            && self.nth_is(1, "priority")
            && self.nth_is(2, ":=")
        {
            let open = self.bump();
            self.bump();
            self.bump();
            *priority = Some(self.with_pos_col(-1, |p| p.parse_term()));
            self.expect_closer(")", open.span);
        }
        let name = match kind {
            DeclKind::Example => None,
            DeclKind::Instance { .. } => {
                if self.at_ident() {
                    let t = self.bump();
                    Some(self.name_of(t))
                } else {
                    None
                }
            }
            _ => self.expect_ident("declaration name"),
        };
        let univ_params = match &name {
            Some(n) => self.parse_univ_params(n.span.end),
            None => Vec::new(),
        };
        let binders = self.parse_sig_binders();
        let mut ty = None;
        let mut value = DeclValue::None;
        match &mut kind {
            DeclKind::Inductive { ctors, .. } => {
                if self.eat(":") {
                    ty = Some(self.parse_term());
                }
                self.eat("where");
                *ctors = self.parse_ctors();
            }
            DeclKind::Structure {
                extends,
                ctor,
                fields,
                ..
            } => {
                if self.eat("extends") {
                    loop {
                        extends.push(self.parse_term());
                        if !self.eat(",") {
                            break;
                        }
                    }
                }
                if self.eat(":") {
                    ty = Some(self.parse_term());
                }
                if self.eat("where") {
                    if self.at_ident() && self.nth_is(1, "::") {
                        let c = self.bump();
                        *ctor = Some(self.name_of(c));
                        self.bump();
                    }
                    *fields = self.parse_struct_fields();
                }
            }
            _ => {
                if self.eat(":") {
                    ty = Some(self.parse_term());
                }
                value = self.parse_decl_value(&kind);
            }
        }
        let mut decl = Decl {
            doc,
            attrs,
            mods,
            kind,
            name,
            univ_params,
            binders,
            ty,
            value,
            termination_by: None,
            decreasing_by: None,
            where_decls: Vec::new(),
            deriving: Vec::new(),
            span: Span::point(start),
        };
        self.parse_decl_suffixes(&mut decl);
        decl.span = self.span_from(start);
        Command {
            span: decl.span,
            kind: CommandKind::Decl(Box::new(decl)),
        }
    }

    fn parse_decl_value(&mut self, kind: &DeclKind) -> DeclValue {
        if self.eat(":=") {
            return DeclValue::Term(self.parse_term());
        }
        let t = self.peek();
        if self.alt_bar_ok(t) {
            return DeclValue::Equations(self.parse_match_alts());
        }
        if self.at("where")
            && matches!(
                kind,
                DeclKind::Instance { .. } | DeclKind::Def | DeclKind::Abbrev
            )
        {
            self.bump();
            return DeclValue::Where(self.parse_field_vals(None));
        }
        if matches!(kind, DeclKind::Axiom | DeclKind::Opaque) {
            return DeclValue::None;
        }
        let found = if t.eof {
            "end of input".to_string()
        } else {
            format!("'{}'", self.text(t))
        };
        self.error_expected(
            t.span,
            &format!("expected ':=', 'where' or '|', found {found}"),
            &[":=", "where", "|"],
        );
        // Recovery: a body that merely lacks its `:=`.
        if !self.is_stopped(t) && self.starts_term(t) {
            return DeclValue::Term(self.parse_term());
        }
        DeclValue::Term(Term::missing(t.span.start))
    }

    fn parse_decl_suffixes(&mut self, decl: &mut Decl) {
        loop {
            if self.at("termination_by") {
                decl.termination_by = Some(self.parse_termination_by());
            } else if self.eat("decreasing_by") {
                decl.decreasing_by = Some(self.parse_tactic_seq());
            } else if self.at("where")
                && matches!(decl.value, DeclValue::Term(_) | DeclValue::Equations(_))
            {
                self.bump();
                decl.where_decls = self.parse_where_decls();
            } else if self.eat("deriving") {
                while let Some(n) = self.expect_ident("class name") {
                    decl.deriving.push(n);
                    if !self.eat(",") {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    /// `termination_by e` or `termination_by x y => e` (kept as a `fun`).
    fn parse_termination_by(&mut self) -> Term {
        let start = self.bump().span.end;
        let mut n = 0;
        while self.nth(n).kind == TokenKind::Ident || self.nth_is(n, "_") {
            n += 1;
        }
        if n == 0 || !self.nth_is(n, "=>") {
            return self.parse_term();
        }
        let bstart = self.peek().span.start;
        let mut names = Vec::new();
        for _ in 0..n {
            let t = self.bump();
            names.push(self.name_of(t));
        }
        let binder = Binder {
            kind: BinderKind::Explicit,
            names,
            ty: None,
            default: None,
            bracketed: false,
            span: self.span_from(bstart),
        };
        self.bump();
        let body = self.parse_term();
        Term::new(
            TermKind::Fun {
                binders: vec![FunBinder::Binder(binder)],
                body: Box::new(body),
            },
            self.span_from(start.max(bstart)),
        )
    }

    fn parse_where_decls(&mut self) -> Vec<WhereDecl> {
        let mut out = Vec::new();
        loop {
            let t = self.peek();
            if self.is_stopped(t) || t.kind != TokenKind::Ident {
                break;
            }
            let decl = self.with_pos_col(t.col as i64, |p| {
                p.bump();
                let name = p.name_of(t);
                let binders = p.parse_sig_binders();
                let ty = if p.eat(":") {
                    Some(p.parse_term())
                } else {
                    None
                };
                let value = p.parse_decl_value(&DeclKind::Def);
                WhereDecl {
                    name,
                    binders,
                    ty,
                    value,
                    span: p.span_from(t.span.start),
                }
            });
            out.push(decl);
        }
        if out.is_empty() {
            let t = self.peek();
            self.error_expected(
                t.span,
                "expected declaration after 'where'",
                &["identifier"],
            );
        }
        out
    }

    fn parse_ctors(&mut self) -> Vec<Ctor> {
        let mut ctors = Vec::new();
        loop {
            let t = self.peek();
            let has_doc = t.kind == TokenKind::DocComment && !t.eof && self.nth_is(1, "|");
            let bar = if has_doc { self.nth(1) } else { t };
            if !self.alt_bar_ok(bar) {
                break;
            }
            let doc = if has_doc { self.parse_doc() } else { None };
            let start = self.bump().span.start;
            let Some(name) = self.expect_ident("constructor name") else {
                // Skip the malformed constructor up to the next line.
                while !self.peek_stopped() && !self.at("|") {
                    self.skip_token_tree();
                }
                continue;
            };
            let binders = self.parse_sig_binders();
            let ty = if self.eat(":") {
                Some(self.parse_term())
            } else {
                None
            };
            ctors.push(Ctor {
                doc,
                name,
                binders,
                ty,
                span: self.span_from(start),
            });
        }
        ctors
    }

    fn parse_struct_fields(&mut self) -> Vec<StructField> {
        let mut fields = Vec::new();
        loop {
            let t = self.peek();
            if self.is_stopped(t) {
                break;
            }
            let has_doc = t.kind == TokenKind::DocComment;
            let ft = if has_doc { self.nth(1) } else { t };
            let is_bracket = ["(", "{", "[", "⦃"].iter().any(|b| self.tok_is(ft, b));
            if !(ft.kind == TokenKind::Ident && !ft.eof) && !is_bracket {
                break;
            }
            let doc = if has_doc { self.parse_doc() } else { None };
            let start = ft.span.start;
            let field = self.with_pos_col(ft.col as i64, |p| {
                if is_bracket {
                    let b = p.parse_binder_group();
                    return StructField {
                        doc,
                        names: b.names,
                        kind: b.kind,
                        bracketed: true,
                        binders: Vec::new(),
                        ty: b.ty,
                        default: b.default,
                        span: p.span_from(start),
                    };
                }
                let mut names = Vec::new();
                while p.at_ident() && (names.is_empty() || !p.peek().first_on_line) {
                    let n = p.bump();
                    names.push(p.name_of(n));
                }
                let mut binders = Vec::new();
                while p.at_binder_open() {
                    binders.push(p.parse_binder_group());
                }
                let ty = if p.eat(":") {
                    Some(p.parse_term())
                } else {
                    None
                };
                let default = if p.eat(":=") {
                    Some(p.parse_term())
                } else {
                    None
                };
                if ty.is_none() && default.is_none() {
                    let t = p.peek();
                    p.error_expected(
                        t.span,
                        "expected ':' or ':=' in structure field",
                        &[":", ":="],
                    );
                }
                StructField {
                    doc,
                    names,
                    kind: BinderKind::Explicit,
                    bracketed: false,
                    binders,
                    ty,
                    default,
                    span: p.span_from(start),
                }
            });
            fields.push(field);
        }
        fields
    }

    // ------------------------------------------------------------ notation

    fn parse_prec(&mut self) -> Option<Prec> {
        let t = self.peek();
        let text = self.text(t);
        let p = match t.kind {
            TokenKind::Number => numeral_value(text)
                .and_then(|v| u32::try_from(v).ok())
                .map(Prec::Num),
            TokenKind::Ident => match text {
                "max" => Some(Prec::Max),
                "arg" => Some(Prec::Arg),
                "lead" => Some(Prec::Lead),
                "min" => Some(Prec::Min),
                _ => None,
            },
            _ => None,
        };
        if p.is_some() {
            self.bump();
        } else {
            self.error_expected(
                t.span,
                "expected precedence",
                &["number", "max", "arg", "lead", "min"],
            );
        }
        p
    }

    fn parse_notation(
        &mut self,
        start: u32,
        doc: Option<String>,
        attrs: Vec<Attribute>,
        mods: Modifiers,
    ) -> NotationDecl {
        let kw = self.bump();
        let kind = match self.text(kw) {
            "notation" => NotationKind::Notation,
            "infix" => NotationKind::Infix,
            "infixl" => NotationKind::Infixl,
            "infixr" => NotationKind::Infixr,
            "prefix" => NotationKind::Prefix,
            _ => NotationKind::Postfix,
        };
        let prec = if self.eat(":") {
            self.parse_prec()
        } else {
            None
        };
        let mut name = None;
        let mut priority = None;
        while self.at("(")
            && (self.nth_is(1, "name") || self.nth_is(1, "priority"))
            && self.nth_is(2, ":=")
        {
            let open = self.bump();
            let key = self.bump();
            self.bump();
            if self.text(key) == "name" {
                name = self.expect_ident("notation name");
            } else {
                let mut s = String::new();
                while !self.at(")") && !self.peek_stopped() {
                    let t = self.bump();
                    if !s.is_empty() {
                        s.push(' ');
                    }
                    s.push_str(self.text(t));
                }
                priority = Some(s);
            }
            self.expect_closer(")", open.span);
        }
        let mut items = Vec::new();
        loop {
            let t = self.peek();
            if self.is_stopped(t) || self.tok_is(t, "=>") {
                break;
            }
            if t.kind == TokenKind::Str {
                self.bump();
                items.push(NotationItem::Atom(unescape_string(self.text(t))));
            } else if kind == NotationKind::Notation && t.kind == TokenKind::Ident {
                self.bump();
                let var = self.name_of(t);
                let vprec = if self.at(":") && self.peek().span.start == t.span.end {
                    self.bump();
                    self.parse_prec()
                } else {
                    None
                };
                items.push(NotationItem::Var {
                    name: var,
                    prec: vprec,
                });
            } else {
                break;
            }
        }
        self.expect("=>");
        let rhs = self.parse_term();
        let d = NotationDecl {
            doc,
            attrs,
            mods,
            kind,
            prec,
            name,
            priority,
            items,
            rhs,
            span: self.span_from(start),
        };
        self.register_notation(&d);
        d
    }

    /// Adds the rule declared by `d` to the operator table, and its atoms to
    /// the lexer's symbol table.
    fn register_notation(&mut self, d: &NotationDecl) {
        let atoms: Vec<String> = d
            .items
            .iter()
            .filter_map(|i| match i {
                NotationItem::Atom(a) => Some(a.trim().to_string()),
                NotationItem::Var { .. } => None,
            })
            .collect();
        if atoms
            .iter()
            .any(|a| a.is_empty() || a.chars().any(char::is_whitespace))
            || atoms.is_empty()
        {
            self.error(
                d.span,
                "notation atoms must be non-empty and contain no inner whitespace",
            );
            return;
        }
        let p = d.prec.map(Prec::value);
        match d.kind {
            NotationKind::Infix
            | NotationKind::Infixl
            | NotationKind::Infixr
            | NotationKind::Prefix
            | NotationKind::Postfix => {
                if d.items.len() != 1 {
                    self.error(
                        d.span,
                        format!("'{}' expects exactly one atom", d.kind.keyword()),
                    );
                    return;
                }
                let a = &atoms[0];
                let infix_family = matches!(
                    d.kind,
                    NotationKind::Infix | NotationKind::Infixl | NotationKind::Infixr
                );
                let p = match p {
                    Some(p) => p,
                    None if infix_family => {
                        self.error(
                            d.span,
                            format!("'{}' requires a precedence, e.g. ':65'", d.kind.keyword()),
                        );
                        65
                    }
                    None => MAX_PREC,
                };
                let ops = self.ops_mut();
                match d.kind {
                    NotationKind::Infix => ops.infix(a, p),
                    NotationKind::Infixl => ops.infixl(a, p),
                    NotationKind::Infixr => ops.infixr(a, p),
                    NotationKind::Prefix => ops.prefix(a, p, p),
                    _ => ops.postfix(a, p),
                }
            }
            NotationKind::Notation => {
                let leading = matches!(d.items.first(), Some(NotationItem::Atom(_)));
                let trailing = matches!(
                    (d.items.first(), d.items.get(1)),
                    (Some(NotationItem::Var { .. }), Some(NotationItem::Atom(_)))
                );
                if !leading && !trailing {
                    self.error(d.span, "unsupported notation: it must start with an atom, or with a variable followed by an atom");
                    return;
                }
                let rule_prec = p.unwrap_or(if leading { MAX_PREC } else { LEAD_PREC });
                let items: Vec<RuleItem> = d
                    .items
                    .iter()
                    .enumerate()
                    .map(|(i, it)| match it {
                        NotationItem::Atom(a) => RuleItem::Atom(a.trim().to_string()),
                        NotationItem::Var { prec, .. } => {
                            let default = if i == 0 { rule_prec } else { 0 };
                            RuleItem::Arg(prec.map_or(default, Prec::value))
                        }
                    })
                    .collect();
                self.ops_mut().insert(super::Rule {
                    prec: rule_prec,
                    items,
                    arrow: false,
                });
            }
        }
        let mut changed = false;
        for a in &atoms {
            if !is_plain_ident_part(a) && !self.syms_contains(a) {
                self.add_symbol(a);
                changed = true;
            }
        }
        if changed {
            self.relex();
        }
    }
}

fn collect_str_atoms(trees: &[TokenTree], out: &mut Vec<String>) {
    for t in trees {
        match t {
            TokenTree::Leaf {
                kind: TokenKind::Str,
                text,
                ..
            } => out.push(unescape_string(text)),
            TokenTree::Leaf { .. } => {}
            TokenTree::Group { trees, .. } => collect_str_atoms(trees, out),
        }
    }
}
