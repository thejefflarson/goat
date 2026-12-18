//! The core fragment (ADR 0030): print a term of `proofs/goat_ln.ott` as goat
//! source, parse and lower it with the real front end, and read the result
//! back as the same term. The terms cover strings, `Float` literals, `if` with
//! and without an `else`, one operator between two operands, and recursive
//! groups of functions, the spread `{...(base), l: v}`, and a dot call on a name
//! or a path of field accesses. A fixed-seed
//! generator keeps CI deterministic.

use goat_checker::hir::{BinOp, Expr, ExprKind, Symbol};
use goat_checker::lower::RECEIVER_NAME;
use goat_testkit::turtle::lower;

const CASES: usize = 10_000;
const SEED: u64 = 0x9E37_79B9_7F4A_7C15;
const MAX_DEPTH: u32 = 6;

/// A term of the Ott core: single-binder abstraction and application, a `let`
/// binding its name in the body only, records over interned labels, and a
/// recursive group (`Letrec`): its members are functions that see every member
/// of the group and the body sees them too.
#[derive(Clone, Debug, PartialEq)]
enum Term {
    Var(String),
    Num(u32),
    /// A `Float` literal `d.5`: the payload is the part before the point.
    Dec(u32),
    Bool(bool),
    Str(&'static str),
    Abs(String, Box<Term>),
    App(Box<Term>, Box<Term>),
    Let(String, Box<Term>, Box<Term>),
    Rec(Vec<(u32, Term)>),
    /// `{...(base), l: v}`: the base is parenthesised so that a name there is
    /// not the rest binding of a record pattern.
    Spread(Box<Term>, u32, Box<Term>),
    Proj(Box<Term>, u32),
    If(Box<Term>, Box<Term>, Box<Term>),
    /// `if c then t done`: the missing branch is the unit value.
    When(Box<Term>, Box<Term>),
    Bin(Box<Term>, BinOp, Box<Term>),
    Letrec(Vec<(String, Term)>, Box<Term>),
    /// A tag built from its slots: the group, the tag and one term per slot.
    Con(usize, usize, Vec<Term>),
    /// `match scrutinee do arms [else rest] done`: the group, then each arm as
    /// its tag, the names of the slots it binds and its body.
    Match(usize, Box<Term>, Vec<Arm>, Option<Box<Term>>),
}

type Arm = (usize, Vec<String>, Term);

/// A tag group as the declaration `tag Name = K0(slots) | K1 | ...` writes it:
/// its name and, for each tag, the codes of its slots (0 the group, 1 to 5 `Int`,
/// `Number`, `Bool`, `Unit` and `String`, 6 and up the `_` parameters, numbered
/// in the order written).
struct Group {
    name: &'static str,
    tags: &'static [&'static [u32]],
}

const GROUPS: [Group; 4] = [
    Group {
        name: "Shape",
        tags: &[&[2], &[2, 2], &[]],
    },
    Group {
        name: "Pile",
        tags: &[&[6, 0], &[]],
    },
    Group {
        name: "Crate",
        tags: &[&[1, 3, 4, 5, 6]],
    },
    Group {
        name: "Both",
        tags: &[&[6, 7], &[8]],
    },
];

/// The name of a tag: its position as that many ticks, then the group's name.
fn tag_name(group: usize, tag: usize) -> String {
    format!("k{}_{}", "i".repeat(tag), GROUPS[group].name)
}

const STRINGS: [&str; 3] = ["", "hi", "a # b"];

const OPERATORS: [BinOp; 12] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::FloorDiv,
    BinOp::Mod,
    BinOp::Lt,
    BinOp::Lte,
    BinOp::Gt,
    BinOp::Gte,
    BinOp::Eq,
    BinOp::Ne,
];

fn operator_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::FloorDiv => "//",
        BinOp::Mod => "%",
        BinOp::Lt => "<",
        BinOp::Lte => "<=",
        BinOp::Gt => ">",
        BinOp::Gte => ">=",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
    }
}

fn operator_constructor(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "bop_add",
        BinOp::Sub => "bop_sub",
        BinOp::Mul => "bop_mul",
        BinOp::Div => "bop_div",
        BinOp::FloorDiv => "bop_fdiv",
        BinOp::Mod => "bop_rem",
        BinOp::Lt => "bop_lt",
        BinOp::Lte => "bop_lte",
        BinOp::Gt => "bop_gt",
        BinOp::Gte => "bop_gte",
        BinOp::Eq => "bop_eq",
        BinOp::Ne => "bop_ne",
    }
}

#[derive(Clone, Copy)]
enum Style {
    /// `f(a)(b)` and `program(x) do program(y) do e done done`.
    Curried,
    /// `f(a, b)` and `program(x, y) do e done`.
    Grouped,
    /// `Grouped`, writing `p.l(a)` for `(p.l)(p, a)` when `p` is a name or a
    /// path of field accesses.
    Dot,
}

impl Style {
    fn curried(self) -> bool {
        matches!(self, Style::Curried)
    }
}

fn label_name(label: u32) -> String {
    format!("lab{label}")
}

/// A postfix chain (`.l` and calls) applies to a primary. These forms are not
/// primaries: a `let` would take the rest of the text as its scope, a number
/// before `.` reads as a decimal point, and an operation would take the call
/// or the field as the operand of its own right-hand side.
fn needs_parens_as_operand(term: &Term) -> bool {
    matches!(
        term,
        Term::Let(..) | Term::Letrec(..) | Term::Num(_) | Term::Dec(_) | Term::Bin(..)
    )
}

/// An operand of an operator is a chain: a `let` or another operation is
/// parenthesised, because a run of operators is outside the fragment.
fn needs_parens_as_operator_operand(term: &Term) -> bool {
    matches!(term, Term::Let(..) | Term::Letrec(..) | Term::Bin(..))
}

/// A `let`'s value is a single operand: a nested `let` there would take the
/// rest of the text as its scope, and a bare function would make the binding a
/// member of the block's recursive group (ADR 0003) instead of a plain `let`.
fn needs_parens_as_value(term: &Term) -> bool {
    matches!(term, Term::Let(..) | Term::Letrec(..) | Term::Abs(..))
}

/// A name or a path of field accesses: the receivers a dot call repeats.
fn is_path(term: &Term) -> bool {
    match term {
        Term::Var(_) => true,
        Term::Proj(base, _) => is_path(base),
        _ => false,
    }
}

/// A projection in callee position is parenthesised: `r.f(x)` passes `r`.
fn needs_parens_as_callee(term: &Term) -> bool {
    needs_parens_as_operand(term) || matches!(term, Term::Proj(..))
}

fn parenthesise(term: &Term, style: Style, wrap: bool) -> String {
    let text = print(term, style);
    if wrap { format!("({text})") } else { text }
}

fn print(term: &Term, style: Style) -> String {
    match term {
        Term::Var(name) => name.clone(),
        Term::Num(n) => n.to_string(),
        Term::Dec(d) => format!("{d}.5"),
        Term::Bool(b) => b.to_string(),
        Term::Str(text) => format!("\"{text}\""),
        Term::When(cond, then_branch) => format!(
            "if {} then {} done",
            print(cond, style),
            print(then_branch, style)
        ),
        Term::Letrec(members, body) => {
            let members: String = members
                .iter()
                .map(|(name, function)| format!("{name} = {}; ", print(function, style)))
                .collect();
            format!("{members}{}", print(body, style))
        }
        Term::If(cond, then_branch, else_branch) => format!(
            "if {} then {} else {} done",
            print(cond, style),
            print(then_branch, style),
            print(else_branch, style)
        ),
        Term::Bin(lhs, op, rhs) => {
            let lhs = parenthesise(lhs, style, needs_parens_as_operator_operand(lhs));
            let rhs = parenthesise(rhs, style, needs_parens_as_operator_operand(rhs));
            format!("{lhs} {} {rhs}", operator_text(*op))
        }
        Term::Abs(..) => {
            let (params, body) = abstraction_group(term, style);
            format!(
                "program({}) do {} done",
                params.join(", "),
                print(body, style)
            )
        }
        Term::App(..) => {
            let (callee, args) = application_group(term, style);
            if let (Style::Dot, Term::Proj(base, label), Some((first, rest))) =
                (style, callee, args.split_first())
                && is_path(base)
                && **base == **first
                && !rest.is_empty()
            {
                let rest: Vec<String> = rest.iter().map(|arg| print(arg, style)).collect();
                return format!(
                    "{}.{}({})",
                    print(base, style),
                    label_name(*label),
                    rest.join(", ")
                );
            }
            let args: Vec<String> = args.iter().map(|arg| print(arg, style)).collect();
            let callee = parenthesise(callee, style, needs_parens_as_callee(callee));
            format!("{callee}({})", args.join(", "))
        }
        Term::Let(name, value, body) => {
            let value = parenthesise(value, style, needs_parens_as_value(value));
            format!("{name} = {value}; {}", print(body, style))
        }
        Term::Rec(fields) => {
            let fields: Vec<String> = fields
                .iter()
                .map(|(label, value)| format!("{}: {}", label_name(*label), print(value, style)))
                .collect();
            format!("{{{}}}", fields.join(", "))
        }
        Term::Spread(base, label, value) => format!(
            "{{...({}), {}: {}}}",
            print(base, style),
            label_name(*label),
            print(value, style)
        ),
        Term::Proj(base, label) => {
            let base = parenthesise(base, style, needs_parens_as_operand(base));
            format!("{base}.{}", label_name(*label))
        }
        Term::Con(group, tag, args) => {
            let args: Vec<String> = args.iter().map(|arg| print(arg, style)).collect();
            format!("{}({})", tag_name(*group, *tag), args.join(", "))
        }
        Term::Match(group, scrutinee, arms, rest) => {
            let arms: String = arms
                .iter()
                .map(|(tag, names, body)| {
                    let pattern = if names.is_empty() {
                        tag_name(*group, *tag)
                    } else {
                        format!("{}({})", tag_name(*group, *tag), names.join(", "))
                    };
                    format!("{pattern} then {} ", print(body, style))
                })
                .collect();
            let rest = rest
                .as_ref()
                .map(|body| format!("else {} ", print(body, style)))
                .unwrap_or_default();
            format!("match {} do {arms}{rest}done", print(scrutinee, style))
        }
    }
}

/// The declaration of a group, as `tag Name = K0(slots) | K1 | ...`.
fn print_group(group: usize) -> String {
    let declared = &GROUPS[group];
    let cases: Vec<String> = declared
        .tags
        .iter()
        .enumerate()
        .map(|(tag, slots)| {
            if slots.is_empty() {
                tag_name(group, tag)
            } else {
                let slots: Vec<&str> = slots
                    .iter()
                    .map(|code| match code {
                        0 => declared.name,
                        1 => "Int",
                        2 => "Number",
                        3 => "Bool",
                        4 => "Unit",
                        5 => "String",
                        _ => "_",
                    })
                    .collect();
                format!("{}({})", tag_name(group, tag), slots.join(", "))
            }
        })
        .collect();
    format!("tag {} = {}", declared.name, cases.join(" | "))
}

/// The parameters written in one `program(...)`, outermost first, and the body
/// after them. A repeated name starts a new group: a duplicate parameter is a
/// lowering error that the curried form does not have.
fn abstraction_group(term: &Term, style: Style) -> (Vec<&str>, &Term) {
    let mut params: Vec<&str> = Vec::new();
    let mut at = term;
    while let Term::Abs(name, body) = at {
        if !params.is_empty() && (style.curried() || params.contains(&name.as_str())) {
            break;
        }
        params.push(name);
        at = body;
    }
    (params, at)
}

/// The arguments written in one call, first applied first, and the callee
/// before them.
fn application_group(term: &Term, style: Style) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    let mut at = term;
    while let Term::App(callee, arg) = at {
        args.push(&**arg);
        at = callee;
        if style.curried() {
            break;
        }
    }
    args.reverse();
    (at, args)
}

struct Rng(u64);

impl Rng {
    fn visit(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.visit() % n as u64) as usize
    }
}

const VALUE_NAMES: usize = 3;
const LABELS: u32 = 5;

/// Builds closed terms. A binding whose value is a function gets a name used
/// nowhere else: goat lets a function see itself and every function of its
/// block (ADR 0003), which the Ott `let` does not (see the pinned tests).
struct Gen {
    rng: Rng,
    scope: Vec<String>,
    functions: u32,
    /// Whether to generate recursive groups.
    groups: bool,
    /// Whether to generate tags and matches over [`GROUPS`].
    tags: bool,
}

impl Gen {
    fn leaf(&mut self) -> Term {
        match self.rng.below(5) {
            0 if !self.scope.is_empty() => {
                Term::Var(self.scope[self.rng.below(self.scope.len())].clone())
            }
            1 => Term::Bool(self.rng.below(2) == 0),
            2 => Term::Str(STRINGS[self.rng.below(STRINGS.len())]),
            3 => Term::Dec(self.rng.below(1000) as u32),
            _ => Term::Num(self.rng.below(1000) as u32),
        }
    }

    /// A name in scope with up to two field accesses after it, or a number
    /// when nothing is in scope.
    fn path(&mut self) -> Term {
        if self.scope.is_empty() {
            return Term::Num(self.rng.below(1000) as u32);
        }
        let mut path = Term::Var(self.scope[self.rng.below(self.scope.len())].clone());
        for _ in 0..self.rng.below(3) {
            path = Term::Proj(Box::new(path), self.rng.visit() as u32 % LABELS);
        }
        path
    }

    fn value_name(&mut self) -> String {
        format!("v{}", self.rng.below(VALUE_NAMES))
    }

    fn term(&mut self, depth: u32) -> Term {
        if depth >= MAX_DEPTH {
            return self.leaf();
        }
        let depth = depth + 1;
        let kinds = if self.tags { 20 } else { 16 };
        match self.rng.below(kinds) {
            0..=2 => self.leaf(),
            3 | 4 => {
                let name = self.value_name();
                self.scope.push(name.clone());
                let body = self.term(depth);
                self.scope.pop();
                Term::Abs(name, Box::new(body))
            }
            5 | 6 => Term::App(Box::new(self.term(depth)), Box::new(self.term(depth))),
            7 => self.binding(depth),
            8 => {
                let mut labels: Vec<u32> = Vec::new();
                for _ in 0..self.rng.below(4) {
                    let label = self.rng.visit() as u32 % LABELS;
                    if !labels.contains(&label) {
                        labels.push(label);
                    }
                }
                Term::Rec(labels.into_iter().map(|l| (l, self.term(depth))).collect())
            }
            9 => {
                let base = self.term(depth);
                Term::Proj(Box::new(base), self.rng.visit() as u32 % LABELS)
            }
            15 => {
                let receiver = self.path();
                let method =
                    Term::Proj(Box::new(receiver.clone()), self.rng.visit() as u32 % LABELS);
                let called = Term::App(Box::new(method), Box::new(receiver));
                Term::App(Box::new(called), Box::new(self.term(depth)))
            }
            13 => {
                let base = self.term(depth);
                let label = self.rng.visit() as u32 % LABELS;
                Term::Spread(Box::new(base), label, Box::new(self.term(depth)))
            }
            10 => Term::If(
                Box::new(self.term(depth)),
                Box::new(self.term(depth)),
                Box::new(self.term(depth)),
            ),
            11 => Term::When(Box::new(self.term(depth)), Box::new(self.term(depth))),
            12 if self.groups => self.group(depth),
            16 | 17 if self.tags => self.constructed(depth),
            18 | 19 if self.tags => self.matched(depth),
            _ => {
                let op = OPERATORS[self.rng.below(OPERATORS.len())];
                Term::Bin(Box::new(self.term(depth)), op, Box::new(self.term(depth)))
            }
        }
    }

    /// A tag of a group, with one term for each of its slots.
    fn constructed(&mut self, depth: u32) -> Term {
        let group = self.rng.below(GROUPS.len());
        let tag = self.rng.below(GROUPS[group].tags.len());
        let slots = GROUPS[group].tags[tag].len();
        Term::Con(group, tag, (0..slots).map(|_| self.term(depth)).collect())
    }

    /// A match over a group: a distinct tag for each arm, binding a name for
    /// each slot of the tag, and an `else` or not.
    fn matched(&mut self, depth: u32) -> Term {
        let group = self.rng.below(GROUPS.len());
        let scrutinee = self.term(depth);
        let mut arms: Vec<Arm> = Vec::new();
        for (tag, slots) in GROUPS[group].tags.iter().enumerate() {
            if arms.is_empty() || self.rng.below(2) == 0 {
                let names: Vec<String> = (0..slots.len()).map(|_| self.value_name()).collect();
                let mark = self.scope.len();
                self.scope.extend(names.iter().cloned());
                let body = self.term(depth);
                self.scope.truncate(mark);
                arms.push((tag, names, body));
            }
        }
        let rest = (self.rng.below(2) == 0).then(|| Box::new(self.term(depth)));
        Term::Match(group, Box::new(scrutinee), arms, rest)
    }

    /// Members named `g<n>` (a name used nowhere else), each a function over
    /// one parameter that may call any member, itself included.
    fn group(&mut self, depth: u32) -> Term {
        let mark = self.scope.len();
        let names: Vec<String> = (0..1 + self.rng.below(3))
            .map(|_| {
                self.functions += 1;
                format!("g{}", self.functions)
            })
            .collect();
        self.scope.extend(names.iter().cloned());
        let members = names
            .into_iter()
            .map(|name| {
                let param = self.value_name();
                self.scope.push(param.clone());
                let body = self.term(depth);
                self.scope.pop();
                (name, Term::Abs(param, Box::new(body)))
            })
            .collect();
        let body = self.term(depth);
        self.scope.truncate(mark);
        Term::Letrec(members, Box::new(body))
    }

    fn binding(&mut self, depth: u32) -> Term {
        let value = self.term(depth);
        let name = if matches!(value, Term::Abs(..)) {
            self.functions += 1;
            format!("fun{}", self.functions)
        } else {
            self.value_name()
        };
        self.scope.push(name.clone());
        let body = self.term(depth);
        self.scope.pop();
        Term::Let(name, Box::new(value), Box::new(body))
    }
}

/// Renames the labels to 0, 1, 2, ... in the order the printed text mentions
/// them, which is the order lowering interns them.
fn intern_labels(term: &mut Term, seen: &mut Vec<u32>) {
    fn intern(label: &mut u32, seen: &mut Vec<u32>) {
        let at = seen.iter().position(|l| l == label).unwrap_or_else(|| {
            seen.push(*label);
            seen.len() - 1
        });
        *label = at as u32;
    }
    match term {
        Term::Var(_) | Term::Num(_) | Term::Dec(_) | Term::Bool(_) | Term::Str(_) => {}
        Term::If(cond, then_branch, else_branch) => {
            intern_labels(cond, seen);
            intern_labels(then_branch, seen);
            intern_labels(else_branch, seen);
        }
        Term::When(cond, then_branch) => {
            intern_labels(cond, seen);
            intern_labels(then_branch, seen);
        }
        Term::Letrec(members, body) => {
            for (_, function) in members {
                intern_labels(function, seen);
            }
            intern_labels(body, seen);
        }
        Term::Bin(lhs, _, rhs) => {
            intern_labels(lhs, seen);
            intern_labels(rhs, seen);
        }
        Term::Abs(_, body) => intern_labels(body, seen),
        Term::App(callee, arg) => {
            intern_labels(callee, seen);
            intern_labels(arg, seen);
        }
        Term::Let(_, value, body) => {
            intern_labels(value, seen);
            intern_labels(body, seen);
        }
        Term::Rec(fields) => {
            for (label, value) in fields {
                intern(label, seen);
                intern_labels(value, seen);
            }
        }
        Term::Spread(base, label, value) => {
            intern_labels(base, seen);
            intern(label, seen);
            intern_labels(value, seen);
        }
        Term::Proj(base, label) => {
            intern_labels(base, seen);
            intern(label, seen);
        }
        Term::Con(_, _, args) => args.iter_mut().for_each(|arg| intern_labels(arg, seen)),
        Term::Match(_, scrutinee, arms, rest) => {
            intern_labels(scrutinee, seen);
            for (_, _, body) in arms {
                intern_labels(body, seen);
            }
            if let Some(body) = rest {
                intern_labels(body, seen);
            }
        }
    }
}

/// Reads lowered HIR as a core term: n-ary functions and calls curried, labels
/// interned in first-occurrence order, and every variable resolved to the
/// innermost binder of its name.
struct Reader {
    labels: Vec<String>,
    scope: Vec<(String, Symbol)>,
}

impl Reader {
    fn label(&mut self, name: &str) -> u32 {
        let at = self
            .labels
            .iter()
            .position(|l| l == name)
            .unwrap_or_else(|| {
                self.labels.push(name.to_string());
                self.labels.len() - 1
            });
        at as u32
    }

    /// A function binding opens its block's recursive group: the function
    /// bindings that follow it in a run are in scope before any body is read,
    /// itself included (ADR 0003).
    fn bind_group(&mut self, first: &Expr) {
        let mut at = first;
        while let ExprKind::Let {
            symbol,
            name,
            value,
            rest: Some(rest),
        } = &at.kind
        {
            if !matches!(value.kind, ExprKind::Func { .. }) {
                break;
            }
            self.scope.push((name.clone(), *symbol));
            at = rest;
        }
    }

    fn read(&mut self, expr: &Expr) -> Term {
        match &expr.kind {
            ExprKind::Int(n) => Term::Num(u32::try_from(*n).expect("generated numbers fit")),
            ExprKind::Float(f) => Term::Dec((*f - 0.5) as u32),
            ExprKind::Bool(b) => Term::Bool(*b),
            ExprKind::Str(text) => Term::Str(
                STRINGS
                    .into_iter()
                    .find(|s| s == text)
                    .expect("generated strings come from the table"),
            ),
            ExprKind::If {
                cond,
                then_branch,
                else_branch: Some(else_branch),
            } => Term::If(
                Box::new(self.read(cond)),
                Box::new(self.read(then_branch)),
                Box::new(self.read(else_branch)),
            ),
            ExprKind::If {
                cond,
                then_branch,
                else_branch: None,
            } => Term::When(Box::new(self.read(cond)), Box::new(self.read(then_branch))),
            ExprKind::Bin { op, lhs, rhs } => {
                Term::Bin(Box::new(self.read(lhs)), *op, Box::new(self.read(rhs)))
            }
            ExprKind::Var { symbol, name } => {
                let innermost = self.scope.iter().rev().find(|(n, _)| n == name);
                assert_eq!(
                    innermost.map(|(_, s)| *s),
                    Some(*symbol),
                    "`{name}` resolves"
                );
                Term::Var(name.clone())
            }
            ExprKind::Func { params, body } => {
                let mark = self.scope.len();
                self.scope
                    .extend(params.iter().map(|p| (p.name.clone(), p.symbol)));
                let body = self.read(body);
                self.scope.truncate(mark);
                params
                    .iter()
                    .rev()
                    .fold(body, |body, p| Term::Abs(p.name.clone(), Box::new(body)))
            }
            ExprKind::App { callee, args } => {
                let callee = self.read(callee);
                args.iter().fold(callee, |callee, arg| {
                    Term::App(Box::new(callee), Box::new(self.read(arg)))
                })
            }
            ExprKind::Let {
                symbol,
                name,
                value,
                rest: Some(rest),
            } => {
                let mark = self.scope.len();
                let is_function = matches!(value.kind, ExprKind::Func { .. });
                if is_function && !self.scope.iter().any(|(_, bound)| bound == symbol) {
                    self.bind_group(expr);
                }
                let value = self.read(value);
                if !is_function {
                    self.scope.push((name.clone(), *symbol));
                }
                let body = self.read(rest);
                self.scope.truncate(mark);
                Term::Let(name.clone(), Box::new(value), Box::new(body))
            }
            ExprKind::Record { fields } => Term::Rec(
                fields
                    .iter()
                    .map(|(label, value)| {
                        let label = self.label(label);
                        (label, self.read(value))
                    })
                    .collect(),
            ),
            ExprKind::Field { record, label } => {
                let base = self.read(record);
                Term::Proj(Box::new(base), self.label(label))
            }
            ExprKind::Spread { base, fields } => {
                let base = self.read(base);
                fields.iter().fold(base, |nest, (label, value)| {
                    let label = self.label(label);
                    Term::Spread(Box::new(nest), label, Box::new(self.read(value)))
                })
            }
            other => panic!("outside the core fragment: {other:?}"),
        }
    }
}

fn lower_to_term(source: &str) -> Term {
    let lowered = lower(source).unwrap_or_else(|e| panic!("{source:?} does not parse: {e:?}"));
    assert!(
        lowered.errors.is_empty(),
        "{source:?} lowers with errors: {:?}",
        lowered.errors
    );
    Reader {
        labels: Vec::new(),
        scope: Vec::new(),
    }
    .read(&lowered.root)
}

#[test]
fn printed_core_terms_parse_back_as_the_same_term() {
    let mut builder = Gen {
        rng: Rng(SEED),
        scope: Vec::new(),
        functions: 0,
        groups: true,
        tags: false,
    };
    for case in 0..CASES {
        builder.functions = 0;
        let mut term = builder.term(0);
        intern_labels(&mut term, &mut Vec::new());
        let expected = ungroup(&term);
        for style in [Style::Curried, Style::Grouped, Style::Dot] {
            let source = print(&term, style);
            assert_eq!(
                lower_to_term(&source),
                expected,
                "case {case}, source {source:?}"
            );
        }
    }
}

/// A recursive group lowers to the chain of its function bindings: the group is
/// name resolution, so the read-back is the `let` chain, with every name read
/// as the member it names (`Reader` checks the resolution).
fn ungroup(term: &Term) -> Term {
    let boxed = |t: &Term| Box::new(ungroup(t));
    match term {
        Term::Var(_) | Term::Num(_) | Term::Dec(_) | Term::Bool(_) | Term::Str(_) => term.clone(),
        Term::Abs(name, body) => Term::Abs(name.clone(), boxed(body)),
        Term::App(f, a) => Term::App(boxed(f), boxed(a)),
        Term::Let(name, v, b) => Term::Let(name.clone(), boxed(v), boxed(b)),
        Term::Rec(fields) => Term::Rec(fields.iter().map(|(l, t)| (*l, ungroup(t))).collect()),
        Term::Proj(base, label) => Term::Proj(boxed(base), *label),
        Term::Spread(base, label, value) => Term::Spread(boxed(base), *label, boxed(value)),
        Term::If(c, t, e) => Term::If(boxed(c), boxed(t), boxed(e)),
        Term::When(c, t) => Term::When(boxed(c), boxed(t)),
        Term::Bin(a, op, b) => Term::Bin(boxed(a), *op, boxed(b)),
        Term::Letrec(members, body) => members.iter().rev().fold(ungroup(body), |rest, (n, f)| {
            Term::Let(n.clone(), boxed(f), Box::new(rest))
        }),
        Term::Con(group, tag, args) => Term::Con(*group, *tag, args.iter().map(ungroup).collect()),
        Term::Match(group, scrutinee, arms, rest) => Term::Match(
            *group,
            boxed(scrutinee),
            arms.iter()
                .map(|(tag, names, body)| (*tag, names.clone(), ungroup(body)))
                .collect(),
            rest.as_ref().map(|body| boxed(body)),
        ),
    }
}

#[test]
fn a_dot_call_reads_back_as_the_application_that_passes_the_record() {
    let var = |name: &str| Term::Var(name.to_string());
    let id = Term::Abs("s".into(), Box::new(var("s")));
    let call = |args: Vec<Term>| {
        let method = Term::Proj(Box::new(var("x")), 0);
        let applied = args
            .into_iter()
            .fold(method, |f, a| Term::App(Box::new(f), Box::new(a)));
        Term::Let(
            "x".into(),
            Box::new(Term::Rec(vec![(0, id.clone())])),
            Box::new(applied),
        )
    };
    let dotted = call(vec![var("x"), Term::Num(1)]);
    assert_eq!(
        print(&dotted, Style::Dot),
        "x = {lab0: program(s) do s done}; x.lab0(1)"
    );
    assert_eq!(lower_to_term(&print(&dotted, Style::Dot)), dotted);
    let stored = call(vec![Term::Num(1)]);
    assert_eq!(
        print(&stored, Style::Dot),
        "x = {lab0: program(s) do s done}; (x.lab0)(1)"
    );
    assert_eq!(lower_to_term(&print(&stored, Style::Dot)), stored);
}

#[test]
fn a_dot_call_repeats_a_path_receiver_and_binds_any_other_once() {
    let var = |name: &str| Term::Var(name.to_string());
    let proj = |base: Term, label: u32| Term::Proj(Box::new(base), label);
    let app = |f: Term, a: Term| Term::App(Box::new(f), Box::new(a));
    let id = || Term::Abs("s".into(), Box::new(var("s")));
    let bind = |name: &str, value: Term, body: Term| {
        Term::Let(name.into(), Box::new(value), Box::new(body))
    };

    let on_path = bind(
        "x",
        Term::Rec(vec![(0, Term::Rec(vec![(1, id())]))]),
        app(
            app(proj(proj(var("x"), 0), 1), proj(var("x"), 0)),
            Term::Num(1),
        ),
    );
    assert_eq!(
        lower_to_term("x = {lab0: {lab1: program(s) do s done}}; x.lab0.lab1(1)"),
        on_path
    );

    let hidden = || var(RECEIVER_NAME);
    let on_record = bind(
        RECEIVER_NAME,
        Term::Rec(vec![(0, id())]),
        app(app(proj(hidden(), 0), hidden()), Term::Num(1)),
    );
    assert_eq!(
        lower_to_term("{lab0: program(s) do s done}.lab0(1)"),
        on_record
    );

    let on_call = bind(
        "f",
        Term::Abs("a".into(), Box::new(var("a"))),
        bind(
            RECEIVER_NAME,
            app(var("f"), Term::Num(1)),
            app(app(proj(hidden(), 0), hidden()), Term::Num(2)),
        ),
    );
    assert_eq!(
        lower_to_term("f = program(a) do a done; f(1).lab0(2)"),
        on_call
    );

    let taken = bind(
        "x",
        Term::Rec(vec![(0, id())]),
        app(proj(var("x"), 0), Term::Num(1)),
    );
    assert_eq!(
        lower_to_term("x = {lab0: program(s) do s done}; x::lab0(1)"),
        taken
    );
}

/// The terms the Coq printer is checked against (proofs/Syntax/Printer/Table.v).
const TABLE_CASES: usize = 200;
const TABLE_PATH: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../proofs/Syntax/Printer/Table.v"
);

/// Renames every binder to `v<depth>`, depth counting the binders around it,
/// and a group's members to `g<depth>_<position>`, depth being the group's own:
/// the names the Coq printer gives them. A group is one binder around its
/// members and body.
fn canonical(term: &Term, scope: &mut Vec<(String, String)>, depth: usize) -> Term {
    match term {
        Term::Var(name) => {
            let (_, canon) = scope
                .iter()
                .rev()
                .find(|(orig, _)| orig == name)
                .expect("generated terms are closed");
            Term::Var(canon.clone())
        }
        Term::Num(_) | Term::Dec(_) | Term::Bool(_) | Term::Str(_) => term.clone(),
        Term::If(cond, then_branch, else_branch) => Term::If(
            Box::new(canonical(cond, scope, depth)),
            Box::new(canonical(then_branch, scope, depth)),
            Box::new(canonical(else_branch, scope, depth)),
        ),
        Term::When(cond, then_branch) => Term::When(
            Box::new(canonical(cond, scope, depth)),
            Box::new(canonical(then_branch, scope, depth)),
        ),
        Term::Letrec(members, body) => {
            let mark = scope.len();
            let names: Vec<String> = (0..members.len())
                .map(|position| format!("g{depth}_{position}"))
                .collect();
            for ((name, _), canon) in members.iter().zip(&names) {
                scope.push((name.clone(), canon.clone()));
            }
            let members = members
                .iter()
                .zip(names)
                .map(|((_, function), canon)| (canon, canonical(function, scope, depth + 1)))
                .collect();
            let body = canonical(body, scope, depth + 1);
            scope.truncate(mark);
            Term::Letrec(members, Box::new(body))
        }
        Term::Bin(lhs, op, rhs) => Term::Bin(
            Box::new(canonical(lhs, scope, depth)),
            *op,
            Box::new(canonical(rhs, scope, depth)),
        ),
        Term::Abs(name, body) => {
            let canon = format!("v{depth}");
            scope.push((name.clone(), canon.clone()));
            let body = canonical(body, scope, depth + 1);
            scope.pop();
            Term::Abs(canon, Box::new(body))
        }
        Term::App(callee, arg) => Term::App(
            Box::new(canonical(callee, scope, depth)),
            Box::new(canonical(arg, scope, depth)),
        ),
        Term::Let(name, value, body) => {
            let value = canonical(value, scope, depth);
            let canon = format!("v{depth}");
            scope.push((name.clone(), canon.clone()));
            let body = canonical(body, scope, depth + 1);
            scope.pop();
            Term::Let(canon, Box::new(value), Box::new(body))
        }
        Term::Rec(fields) => Term::Rec(
            fields
                .iter()
                .map(|(label, value)| (*label, canonical(value, scope, depth)))
                .collect(),
        ),
        Term::Spread(base, label, value) => Term::Spread(
            Box::new(canonical(base, scope, depth)),
            *label,
            Box::new(canonical(value, scope, depth)),
        ),
        Term::Proj(base, label) => Term::Proj(Box::new(canonical(base, scope, depth)), *label),
        Term::Con(group, tag, args) => Term::Con(
            *group,
            *tag,
            args.iter()
                .map(|arg| canonical(arg, scope, depth))
                .collect(),
        ),
        Term::Match(group, scrutinee, arms, rest) => {
            let scrutinee = canonical(scrutinee, scope, depth);
            let arms = arms
                .iter()
                .map(|(tag, names, body)| {
                    // The payload is a binder of its own, then one for each slot.
                    let mark = scope.len();
                    let canon: Vec<String> = (0..names.len())
                        .map(|slot| format!("v{}", depth + 1 + slot))
                        .collect();
                    for (name, canon) in names.iter().zip(&canon) {
                        scope.push((name.clone(), canon.clone()));
                    }
                    let body = canonical(body, scope, depth + 1 + names.len());
                    scope.truncate(mark);
                    (*tag, canon, body)
                })
                .collect();
            let rest = rest
                .as_ref()
                .map(|body| Box::new(canonical(body, scope, depth)));
            Term::Match(*group, Box::new(scrutinee), arms, rest)
        }
    }
}

/// The term as a locally nameless Coq `exp`: a variable is the number of
/// binders between it and its own, and a member of a recursive group is the
/// projection of its position from the group's binder. Each scope entry is one
/// binder: its names, and whether it is a group.
fn coq_term(term: &Term, scope: &mut Vec<(Vec<String>, bool)>) -> String {
    match term {
        Term::Var(name) => {
            let (index, (names, group)) = scope
                .iter()
                .rev()
                .enumerate()
                .find(|(_, (names, _))| names.contains(name))
                .expect("generated terms are closed");
            if *group {
                let position = names.iter().position(|n| n == name).expect("a member");
                format!("(e_proj (e_fvar_b {index}) {position})")
            } else {
                format!("(e_fvar_b {index})")
            }
        }
        Term::Num(n) => format!("(e_num {n})"),
        Term::Dec(d) => format!("(e_dec {d})"),
        Term::Bool(true) => "e_true".into(),
        Term::Bool(false) => "e_false".into(),
        Term::Str(_) => "(e_str [])".into(),
        Term::If(cond, then_branch, else_branch) => format!(
            "(e_ite {} {} {})",
            coq_term(cond, scope),
            coq_term(then_branch, scope),
            coq_term(else_branch, scope)
        ),
        Term::When(cond, then_branch) => format!(
            "(e_ite {} {} e_unit)",
            coq_term(cond, scope),
            coq_term(then_branch, scope)
        ),
        Term::Letrec(members, body) => {
            scope.push((members.iter().map(|(name, _)| name.clone()).collect(), true));
            let mut list = String::from("fs_nil");
            for (position, (_, function)) in members.iter().enumerate().rev() {
                list = format!("(fs_cons {position} {} {list})", coq_term(function, scope));
            }
            let body = coq_term(body, scope);
            scope.pop();
            format!("(e_letrec {list} {body})")
        }
        Term::Bin(lhs, op, rhs) => format!(
            "(e_bin {} {} {})",
            coq_term(lhs, scope),
            operator_constructor(*op),
            coq_term(rhs, scope)
        ),
        Term::Abs(name, body) => {
            scope.push((vec![name.clone()], false));
            let body = coq_term(body, scope);
            scope.pop();
            format!("(e_abs {body})")
        }
        Term::App(callee, arg) => {
            format!(
                "(e_app {} {})",
                coq_term(callee, scope),
                coq_term(arg, scope)
            )
        }
        Term::Let(name, value, body) => {
            let value = coq_term(value, scope);
            scope.push((vec![name.clone()], false));
            let body = coq_term(body, scope);
            scope.pop();
            format!("(e_let {value} {body})")
        }
        Term::Rec(fields) => {
            let mut list = String::from("fs_nil");
            for (label, value) in fields.iter().rev() {
                list = format!("(fs_cons {label} {} {list})", coq_term(value, scope));
            }
            format!("(e_rec {list})")
        }
        Term::Spread(base, label, value) => format!(
            "(e_spread {} {label} {})",
            coq_term(base, scope),
            coq_term(value, scope)
        ),
        Term::Proj(base, label) => format!("(e_proj {} {label})", coq_term(base, scope)),
        Term::Con(group, tag, args) => {
            let payload = if args.is_empty() {
                "e_unit".to_string()
            } else {
                let mut list = String::from("fs_nil");
                for (slot, arg) in args.iter().enumerate().rev() {
                    list = format!("(fs_cons {slot} {} {list})", coq_term(arg, scope));
                }
                format!("(e_rec {list})")
            };
            format!("(e_con {} {tag} {payload})", coq_group(*group))
        }
        Term::Match(group, scrutinee, arms, rest) => {
            let mut list = match rest {
                Some(body) => format!("(arms_else {})", coq_term(body, scope)),
                None => "arms_nil".to_string(),
            };
            for (tag, names, body) in arms.iter().rev() {
                // The payload binder first (it has no name), then one for each slot,
                // each bound by the projection of its position from the payload.
                let mark = scope.len();
                scope.push((Vec::new(), false));
                for name in names {
                    scope.push((vec![name.clone()], false));
                }
                let mut arm = coq_term(body, scope);
                scope.truncate(mark);
                for slot in (0..names.len()).rev() {
                    arm = format!("(e_let (e_proj (e_fvar_b {slot}) {slot}) {arm})");
                }
                list = format!("(arms_cons {tag} {arm} {list})");
            }
            format!(
                "(e_match {} {} {list})",
                coq_group(*group),
                coq_term(scrutinee, scope)
            )
        }
    }
}

/// The printed source as the Coq token stream the real lexer produces.
fn coq_tokens(source: &str) -> String {
    use goat_parser::lexer::{TokenKind, tokenize};
    let tokens: Vec<String> = tokenize(source)
        .iter()
        .map(|token| {
            let text = &source[token.start..token.end];
            match token.kind {
                TokenKind::Name => format!("TName \"{text}\""),
                TokenKind::Number => match text.split_once('.') {
                    Some((whole, _)) => format!("TDec {whole}"),
                    None => format!("TNum {text}"),
                },
                TokenKind::String => "TStr \"\"".into(),
                TokenKind::Keyword
                | TokenKind::Literal
                | TokenKind::Operator
                | TokenKind::Punct => format!("TSym \"{text}\""),
                other => panic!("{other:?} in printed source {source:?}"),
            }
        })
        .collect();
    format!("[{}]", tokens.join("; "))
}

/// Whether the Coq printer writes the term. A recursive group is first in its
/// block: what continues a block (the body of a binding or of a group) is not
/// one, or its members would join the earlier group. `continues` says the term
/// is such a body.
fn coq_prints(term: &Term, continues: bool) -> bool {
    match term {
        Term::Var(_) | Term::Num(_) | Term::Dec(_) | Term::Bool(_) | Term::Str(_) => true,
        Term::Abs(_, body) | Term::Proj(body, _) => coq_prints(body, false),
        Term::App(a, b) | Term::Spread(a, _, b) | Term::Bin(a, _, b) | Term::When(a, b) => {
            coq_prints(a, false) && coq_prints(b, false)
        }
        Term::If(c, t, e) => coq_prints(c, false) && coq_prints(t, false) && coq_prints(e, false),
        Term::Let(_, value, body) => coq_prints(value, false) && coq_prints(body, true),
        Term::Rec(fields) => fields.iter().all(|(_, value)| coq_prints(value, false)),
        Term::Con(_, _, args) => args.iter().all(|arg| coq_prints(arg, false)),
        Term::Match(_, scrutinee, arms, rest) => {
            coq_prints(scrutinee, false)
                && arms.iter().all(|(_, _, body)| coq_prints(body, false))
                && rest.as_ref().is_none_or(|body| coq_prints(body, false))
        }
        Term::Letrec(members, body) => {
            !continues
                && members
                    .iter()
                    .all(|(_, function)| coq_prints(function, false))
                && coq_prints(body, true)
        }
    }
}

fn printer_table() -> String {
    let mut builder = Gen {
        rng: Rng(SEED),
        scope: Vec::new(),
        functions: 0,
        groups: true,
        tags: false,
    };
    let mut rows = Vec::new();
    for _ in 0..TABLE_CASES {
        builder.functions = 0;
        let mut term = builder.term(0);
        while !coq_prints(&term, false) {
            term = builder.term(0);
        }
        intern_labels(&mut term, &mut Vec::new());
        let source = print(&canonical(&term, &mut Vec::new(), 0), Style::Curried);
        rows.push(format!(
            "  ({}, {})",
            coq_term(&term, &mut Vec::new()),
            coq_tokens(&source)
        ));
    }
    format!(
        "(* Generated by checker/tests/core_roundtrip.rs; do not edit. Each row is a\n   \
         closed core term and the token stream the Rust printer writes for it (the\n   \
         curried style, binders named by depth). The Coq printer must agree. *)\n\n\
         From Stdlib Require Import String List.\n\
         Import ListNotations.\n\
         Require Import Goat.Goat_ott.\n\
         Require Import Goat.Syntax.Peg.Peg.\n\
         Require Import Goat.Syntax.Printer.Printer.\n\
         Open Scope string_scope.\n\
         Open Scope list_scope.\n\n\
         Definition printer_table : list (exp * list tok) := [\n{}\n].\n\n\
         Lemma printer_agrees :\n  \
         List.map (fun row => print [] (fst row)) printer_table = List.map snd printer_table.\n\
         Proof. vm_compute. reflexivity. Qed.\n",
        rows.join(";\n")
    )
}

const TAG_SEED: u64 = 0xC0FF_EE5E_ED5E_ED01;
/// Rows are kept small: the table is checked by evaluation.
const TAG_ROW_BYTES: usize = 2000;
const TAG_CASES: usize = 80;
const TAG_TABLE_PATH: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../proofs/Syntax/Printer/TagTable.v"
);

/// The Coq name of a group, defined in the table.
fn coq_group(group: usize) -> String {
    format!("tag_group_{group}")
}

/// A group as the Coq `gdecl`: its name as bytes and the slot codes of its tags.
fn coq_group_literal(group: usize) -> String {
    let declared = &GROUPS[group];
    let name: Vec<String> = declared.name.bytes().map(|b| b.to_string()).collect();
    let tags: Vec<String> = declared
        .tags
        .iter()
        .map(|slots| {
            let slots: Vec<String> = slots.iter().map(u32::to_string).collect();
            format!("[{}]", slots.join("; "))
        })
        .collect();
    format!("([{}], [{}])", name.join("; "), tags.join("; "))
}

fn builds_tags(term: &Term) -> bool {
    match term {
        Term::Con(..) | Term::Match(..) => true,
        Term::Var(_) | Term::Num(_) | Term::Dec(_) | Term::Bool(_) | Term::Str(_) => false,
        Term::Abs(_, body) | Term::Proj(body, _) => builds_tags(body),
        Term::App(a, b)
        | Term::Let(_, a, b)
        | Term::Spread(a, _, b)
        | Term::Bin(a, _, b)
        | Term::When(a, b) => builds_tags(a) || builds_tags(b),
        Term::If(a, b, c) => builds_tags(a) || builds_tags(b) || builds_tags(c),
        Term::Rec(fields) => fields.iter().any(|(_, value)| builds_tags(value)),
        Term::Letrec(members, body) => {
            members.iter().any(|(_, f)| builds_tags(f)) || builds_tags(body)
        }
    }
}

/// The table for programs with tags: the declarations of every group in
/// [`GROUPS`], then the expression.
fn tag_table_terms() -> Vec<Term> {
    let mut builder = Gen {
        rng: Rng(TAG_SEED),
        scope: Vec::new(),
        functions: 0,
        groups: true,
        tags: true,
    };
    (0..TAG_CASES)
        .map(|_| {
            builder.functions = 0;
            let mut term = builder.term(0);
            while !(coq_prints(&term, false)
                && builds_tags(&term)
                && coq_term(&term, &mut Vec::new()).len() <= TAG_ROW_BYTES)
            {
                term = builder.term(0);
            }
            intern_labels(&mut term, &mut Vec::new());
            term
        })
        .collect()
}

fn tag_printer_table() -> String {
    let declarations: Vec<String> = (0..GROUPS.len()).map(print_group).collect();
    let declarations = declarations.join(" ");
    let rows: Vec<String> = tag_table_terms()
        .iter()
        .map(|term| {
            let expression = print(&canonical(term, &mut Vec::new(), 0), Style::Curried);
            format!(
                "  ({}, {})",
                coq_term(term, &mut Vec::new()),
                coq_tokens(&expression)
            )
        })
        .collect();
    let definitions: String = (0..GROUPS.len())
        .map(|group| {
            format!(
                "Definition {} : gdecl := {}.\n\n",
                coq_group(group),
                coq_group_literal(group)
            )
        })
        .collect();
    let groups: Vec<String> = (0..GROUPS.len()).map(coq_group).collect();
    format!(
        "(* Generated by checker/tests/core_roundtrip.rs; do not edit. Each row is a\n   \
         closed core term that builds or matches tags and the token stream the Rust\n   \
         printer writes for it. The program is the declarations of every group of\n   \
         [tag_table_groups] (their tokens are [tag_declaration_tokens]) and then\n   \
         the term. The Coq printer must agree. *)\n\n\
         From Stdlib Require Import String List.\n\
         Import ListNotations.\n\
         Require Import Goat.Goat_ott.\n\
         Require Import Goat.Calculus.Defs.\n\
         Require Import Goat.Syntax.Peg.Peg.\n\
         Require Import Goat.Syntax.Printer.Printer.\n\
         Open Scope string_scope.\n\
         Open Scope list_scope.\n\n\
         {}Definition tag_table_groups : list gdecl := [\n  {}\n].\n\n\
         Definition tag_declaration_tokens : list tok := {}.\n\n\
         Definition tag_printer_table : list (exp * list tok) := [\n{}\n].\n\n\
         Lemma tag_printer_agrees :\n  \
         List.map (fun row => print tag_table_groups (fst row)) tag_printer_table\n  \
         = List.map (fun row => tag_declaration_tokens ++ snd row) tag_printer_table.\n\
         Proof. reflexivity. Qed.\n",
        definitions,
        groups.join(";\n  "),
        coq_tokens(&declarations),
        rows.join(";\n")
    )
}

#[test]
fn the_coq_printer_table_for_tags_matches_the_rust_printer() {
    let generated = tag_printer_table();
    if std::env::var_os("UPDATE_PRINTER_TABLE").is_some() {
        std::fs::write(TAG_TABLE_PATH, &generated).expect("write the table");
    }
    let committed =
        std::fs::read_to_string(TAG_TABLE_PATH).expect("proofs/Syntax/Printer/TagTable.v exists");
    assert!(
        committed == generated,
        "proofs/Syntax/Printer/TagTable.v is stale; run with UPDATE_PRINTER_TABLE=1 and commit"
    );
}

/// The declarations the table writes are groups the Coq printer can spell, and
/// the table rows use every tag, a match with and without an `else`, and
/// an arm with no slots.
#[test]
fn the_tag_table_covers_every_group_and_form() {
    fn visit(term: &Term, cons: &mut Vec<(usize, usize)>, matches: &mut [usize; 3]) {
        match term {
            Term::Con(group, tag, args) => {
                if !cons.contains(&(*group, *tag)) {
                    cons.push((*group, *tag));
                }
                args.iter().for_each(|arg| visit(arg, cons, matches));
            }
            Term::Match(_, scrutinee, arms, rest) => {
                matches[0] += 1;
                matches[1] += usize::from(rest.is_some());
                matches[2] += arms.iter().filter(|(_, names, _)| names.is_empty()).count();
                visit(scrutinee, cons, matches);
                arms.iter()
                    .for_each(|(_, _, body)| visit(body, cons, matches));
                rest.iter().for_each(|body| visit(body, cons, matches));
            }
            Term::Var(_) | Term::Num(_) | Term::Dec(_) | Term::Bool(_) | Term::Str(_) => {}
            Term::Abs(_, body) | Term::Proj(body, _) => visit(body, cons, matches),
            Term::App(a, b)
            | Term::Let(_, a, b)
            | Term::Spread(a, _, b)
            | Term::Bin(a, _, b)
            | Term::When(a, b) => {
                visit(a, cons, matches);
                visit(b, cons, matches);
            }
            Term::If(a, b, c) => {
                visit(a, cons, matches);
                visit(b, cons, matches);
                visit(c, cons, matches);
            }
            Term::Rec(fields) => fields.iter().for_each(|(_, v)| visit(v, cons, matches)),
            Term::Letrec(members, body) => {
                members.iter().for_each(|(_, f)| visit(f, cons, matches));
                visit(body, cons, matches);
            }
        }
    }
    let mut cons = Vec::new();
    let mut matches = [0; 3];
    for term in tag_table_terms() {
        visit(&term, &mut cons, &mut matches);
    }
    let every_tag: usize = GROUPS.iter().map(|g| g.tags.len()).sum();
    assert_eq!(cons.len(), every_tag, "every tag is built");
    assert!(matches[0] > 20, "{} matches", matches[0]);
    assert!(matches[1] > 5, "{} matches with an else", matches[1]);
    assert!(matches[2] > 5, "{} arms with no slots", matches[2]);
}

/// `UPDATE_PRINTER_TABLE=1 cargo test -p goat_checker --test core_roundtrip`
/// rewrites the table after a change to the printer.
#[test]
fn the_coq_printer_table_matches_the_rust_printer() {
    let generated = printer_table();
    if std::env::var_os("UPDATE_PRINTER_TABLE").is_some() {
        std::fs::write(TABLE_PATH, &generated).expect("write the table");
    }
    let committed =
        std::fs::read_to_string(TABLE_PATH).expect("proofs/Syntax/Printer/Table.v exists");
    assert!(
        committed == generated,
        "proofs/Syntax/Printer/Table.v is stale; run with UPDATE_PRINTER_TABLE=1 and commit"
    );
}

/// The symbol of the variable a function body reads, and the symbols the
/// block's bindings bind, in order.
fn symbols_of_chain(source: &str) -> (Vec<Symbol>, Symbol) {
    let root = lower(source).expect("parses").root;
    let mut at = &root;
    let mut bound = Vec::new();
    let mut read = None;
    while let ExprKind::Let {
        symbol,
        value,
        rest: Some(rest),
        ..
    } = &at.kind
    {
        bound.push(*symbol);
        if let (ExprKind::Func { body, .. }, None) = (&value.kind, &read)
            && let ExprKind::Var { symbol, .. } = &body.kind
        {
            read = Some(*symbol);
        }
        at = rest;
    }
    (bound, read.expect("a function reads a variable"))
}

#[test]
fn a_function_binding_is_a_one_member_group_that_reads_itself() {
    let (bound, read) = symbols_of_chain("x = program(y) do x done; x");
    assert_eq!(read, bound[0]);
}

#[test]
fn a_parenthesised_function_binding_is_a_plain_let_that_does_not_read_itself() {
    let source = "x = 1; x = (program(y) do x done); x";
    let (bound, read) = symbols_of_chain(source);
    assert_eq!(read, bound[0], "the body reads the earlier `x`");
    assert_ne!(read, bound[1]);
}

#[test]
fn a_group_member_reads_a_later_member() {
    let (bound, read) = symbols_of_chain("f = program(y) do g done; g = program(z) do z done; f");
    assert_eq!(read, bound[1]);
}

#[test]
fn a_function_sees_a_later_function_of_its_block_not_a_later_value() {
    let source = "g = 1; f = program(y) do g done; g = program(z) do z done; f";
    let (bound, read) = symbols_of_chain(source);
    assert_ne!(
        read, bound[0],
        "the body of `f` does not read the earlier `g`"
    );
    assert_eq!(read, bound[2]);
}

#[test]
fn lowering_rejects_a_record_the_core_allows() {
    let errors = lower("{a: 1, a: 2}").expect("parses").errors;
    assert!(errors.iter().any(|e| e.message.contains("duplicate field")));
}

/// The proofs' `foreign_ok`: a module and a name written as strings and either
/// a signature over type names or the word `type`, which declares a foreign
/// type. The proofs resolve a signature's names against the boundary types and
/// the foreign types the program declares. Lowering reports every other foreign
/// declaration and accepts these, spread commas and all.
#[test]
fn lowering_accepts_exactly_the_foreign_declarations_the_proofs_accept() {
    for source in [
        "f = foreign \"m\" \"f\" () -> Unit",
        "f = foreign \"m\" \"f\" (Number) -> Int",
        "f = foreign \"m\" \"f\" (Number, Bool,) -> String",
        "f = foreign \"m\" \"f\" (Int, Bool, Unit, String) -> Number; f",
        "image = foreign type \"canvas\" \"image\"",
        "image = foreign type \"canvas\" \"image\"; 1",
        "image = foreign type \"c\" \"i\"; f = foreign \"c\" \"f\" (image, Int,) -> image; 1",
        "image = foreign type \"c\" \"i\"; f = foreign \"c\" \"f\" (image) -> image; g = program(x) do image = foreign type \"c\" \"j\"; h = foreign \"c\" \"h\" (image) -> Unit; 1 done; 1",
    ] {
        let errors = lower(source).expect("parses").errors;
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
    for source in [
        "f = foreign m \"f\" (Number) -> Unit",
        "f = foreign \"m\" 3 (Number) -> Unit",
        "f = foreign \"m\" \"f\" (Point) -> Unit",
        "f = foreign \"m\" \"f\" (Number) -> Point",
        "f = foreign \"m\" \"f\" ({x: Number}) -> Unit",
        "f = foreign \"m\" \"f\" (Number) -> [Number]",
        "f = foreign \"m\" \"f\" ((Number) -> Unit) -> Unit",
        "f = foreign \"m\" \"f\" (image) -> Unit",
        "image = foreign type \"c\" \"i\"; f = foreign \"c\" \"f\" (imge) -> Unit",
        "image = foreign type m \"i\"",
        "image = foreign type \"c\" 3",
        "Number = foreign type \"c\" \"i\"",
    ] {
        let errors = lower(source).expect("parses").errors;
        assert!(!errors.is_empty(), "{source} should be reported");
    }
}

/// The proofs' `ValueUse`: a name that the nearest binding declares as a
/// foreign type, read as a value. A parameter, a later binding, a destructuring
/// pattern, a match arm's label and a loop variable each shadow it, and a use
/// before the declaration is no use of it.
#[test]
fn lowering_reports_a_foreign_type_read_as_a_value_unless_shadowed() {
    const IMAGE: &str = "image = foreign type \"c\" \"i\"; ";
    for use_ in [
        "image",
        "image(1)",
        "f = program(a) do image done; 0",
        "g = program(a) do x = foreign type \"c\" \"j\"; x done; 0",
        "if true then image else 0 done",
        "-image",
        "y = image; 0",
    ] {
        let source = format!("{IMAGE}{use_}");
        let errors = lower(&source).expect("parses").errors;
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("is a type the host owns")),
            "{source} should be reported"
        );
    }
    for use_ in [
        "f = program(image) do image done; 0",
        "image = 1; image",
        "{image} = {image: 1}; image",
        "match 1 do Link(image, b) then image else 0 done",
        "for image from 1 to 2 do image done",
        "for image in [1] do image done",
    ] {
        let source = format!("tag Link = Link(Number, Number)\n{IMAGE}{use_}");
        let errors = lower(&source).expect("parses").errors;
        assert!(
            !errors
                .iter()
                .any(|e| e.message.contains("is a type the host owns")),
            "{source}: {errors:?}"
        );
    }
    let before = lower("image = 1; image = foreign type \"c\" \"i\"; 0").expect("parses");
    assert!(before.errors.is_empty(), "{:?}", before.errors);
    let early =
        lower("f = program(a) do image done; image = foreign type \"c\" \"i\"; 0").expect("parses");
    assert!(
        !early
            .errors
            .iter()
            .any(|e| e.message.contains("is a type the host owns")),
        "{:?}",
        early.errors
    );
}

#[test]
fn the_generated_terms_use_every_operator_string_and_conditional() {
    #[derive(Default)]
    struct Seen {
        ops: Vec<BinOp>,
        strings: Vec<&'static str>,
        ifs: usize,
        whens: usize,
        decs: usize,
        groups: usize,
        members: usize,
        spreads: usize,
        dot_calls: usize,
    }
    fn visit(term: &Term, seen: &mut Seen) {
        match term {
            Term::Str(text) => {
                if !seen.strings.contains(text) {
                    seen.strings.push(text);
                }
            }
            Term::Dec(_) => seen.decs += 1,
            Term::If(a, b, c) => {
                seen.ifs += 1;
                for t in [a, b, c] {
                    visit(t, seen);
                }
            }
            Term::When(a, b) => {
                seen.whens += 1;
                visit(a, seen);
                visit(b, seen);
            }
            Term::Bin(a, op, b) => {
                if !seen.ops.contains(op) {
                    seen.ops.push(*op);
                }
                visit(a, seen);
                visit(b, seen);
            }
            Term::Spread(base, _, value) => {
                seen.spreads += 1;
                visit(base, seen);
                visit(value, seen);
            }
            Term::Abs(_, body) | Term::Proj(body, _) => visit(body, seen),
            Term::App(a, b) | Term::Let(_, a, b) => {
                if let (Term::App(callee, first), Term::App(..)) = (&**a, term)
                    && matches!(&**callee, Term::Proj(base, _) if is_path(base) && **base == **first)
                {
                    seen.dot_calls += 1;
                }
                visit(a, seen);
                visit(b, seen);
            }
            Term::Letrec(members, body) => {
                seen.groups += 1;
                seen.members += members.len();
                members.iter().for_each(|(_, f)| visit(f, seen));
                visit(body, seen);
            }
            Term::Rec(fields) => fields.iter().for_each(|(_, t)| visit(t, seen)),
            Term::Con(_, _, args) => args.iter().for_each(|arg| visit(arg, seen)),
            Term::Match(_, scrutinee, arms, rest) => {
                visit(scrutinee, seen);
                arms.iter().for_each(|(_, _, body)| visit(body, seen));
                rest.iter().for_each(|body| visit(body, seen));
            }
            Term::Var(_) | Term::Num(_) | Term::Bool(_) => {}
        }
    }
    let mut builder = Gen {
        rng: Rng(SEED),
        scope: Vec::new(),
        functions: 0,
        groups: true,
        tags: false,
    };
    let mut seen = Seen::default();
    for _ in 0..CASES {
        builder.functions = 0;
        visit(&builder.term(0), &mut seen);
    }
    assert_eq!(seen.ops.len(), OPERATORS.len());
    assert_eq!(seen.strings.len(), STRINGS.len());
    assert!(seen.ifs > 100, "{} conditionals", seen.ifs);
    assert!(
        seen.whens > 100,
        "{} conditionals without an else",
        seen.whens
    );
    assert!(seen.decs > 100, "{} Float literals", seen.decs);
    assert!(seen.groups > 100, "{} groups", seen.groups);
    assert!(seen.members > seen.groups, "{} members", seen.members);
    assert!(seen.spreads > 100, "{} spreads", seen.spreads);
    assert!(seen.dot_calls > 100, "{} dot calls", seen.dot_calls);
}

/// A multi-field spread is the nest of single ones, the first field innermost.
#[test]
fn a_multi_field_spread_reads_back_as_the_nest_of_single_spreads() {
    let var = |name: &str| Box::new(Term::Var(name.to_string()));
    let nest = Term::Spread(
        Box::new(Term::Spread(var("p"), 0, Box::new(Term::Num(1)))),
        1,
        Box::new(Term::Num(2)),
    );
    let source = "p = {}; {...(p), lab0: 1, lab1: 2}";
    let expected = Term::Let("p".into(), Box::new(Term::Rec(vec![])), Box::new(nest));
    assert_eq!(lower_to_term(source), expected);
}

#[test]
fn lowering_rejects_a_spread_the_core_leaves_out() {
    for (source, message) in [
        ("p = {}; {a: 1, ...p}", "must come first"),
        ("p = {}; q = {}; {...p, ...q}", "can't merge two records"),
    ] {
        let errors = lower(source).expect("parses").errors;
        let error = errors
            .iter()
            .find(|e| e.message.contains(message))
            .unwrap_or_else(|| panic!("{source:?}: {errors:?}"));
        assert!(
            source[error.span.start..error.span.end].starts_with("..."),
            "{source:?}: the error is spanned at the spread, not {:?}",
            &source[error.span.start..error.span.end]
        );
    }
}

/// The counterpart of the rejection: `Reject` in `proofs/Syntax/Shape.v` is exactly
/// a spread that is not first or a second one, so a spread first with fields
/// after it lowers without an error.
#[test]
fn lowering_accepts_a_spread_first_in_its_record() {
    for source in ["p = {}; {...p}", "p = {}; {...p, a: 1, b: 2}"] {
        let errors = lower(source).expect("parses").errors;
        assert!(errors.is_empty(), "{source:?}: {errors:?}");
    }
}

/// `Rj_match` in `proofs/Syntax/Shape.v`: lowering reports a `match` whose arms
/// mix tag, literal and list patterns, at the first arm of the wrong kind.
#[test]
fn lowering_rejects_a_match_that_mixes_pattern_kinds() {
    let tags = "tag T = A | B\ntag List = Empty | Link(_, List)\n";
    for (body, message, at) in [
        (
            "match A do 1 then 2 A then 3 else 4 done",
            "can't mix literal patterns",
            "A then 3",
        ),
        (
            "match [1] do [] then 0 5 then 1 else 2 done",
            "can't mix list patterns",
            "5 then 1",
        ),
        (
            "match [1] do [] then 0 A then 1 done",
            "can't mix list patterns",
            "A then 1",
        ),
    ] {
        let source = format!("{tags}{body}");
        let errors = lower(&source).expect("parses").errors;
        let error = errors
            .iter()
            .find(|e| e.message.contains(message))
            .unwrap_or_else(|| panic!("{source:?}: {errors:?}"));
        assert!(
            at.starts_with(&source[error.span.start..error.span.end]),
            "{source:?}: the error is spanned at the pattern, not {:?}",
            &source[error.span.start..error.span.end]
        );
    }
}

/// The counterpart: a `match` whose arms are all of one kind lowers without an
/// error, so a tree outside `Rj_match` is not reported.
#[test]
fn lowering_accepts_a_match_of_one_pattern_kind() {
    for source in [
        "tag T = A | B\nmatch A do A then 1 B then 2 done",
        "match 3 do 1 then 2 4 then 5 else 6 done",
        "tag List = Empty | Link(_, List)\nmatch [1] do [] then 0 [a, ...r] then a done",
    ] {
        let errors = lower(source).expect("parses").errors;
        assert!(errors.is_empty(), "{source:?}: {errors:?}");
    }
}

/// `Rj_arms` in `proofs/Syntax/Shape.v`: lowering reports a `match` with no arm,
/// with or without an `else`, at the whole `match`.
#[test]
fn lowering_rejects_a_match_with_no_arm() {
    let tags = "tag T = A | B\n";
    for (body, message) in [
        ("match A do done", "a `match` needs at least one case"),
        (
            "match A do else 7 done",
            "the `else` alone gives the same value",
        ),
    ] {
        let source = format!("{tags}{body}");
        let errors = lower(&source).expect("parses").errors;
        let error = errors
            .iter()
            .find(|e| e.message.contains(message))
            .unwrap_or_else(|| panic!("{source:?}: {errors:?}"));
        assert!(
            error
                .message
                .starts_with("a `match` needs at least one case"),
            "{source:?}: {error:?}"
        );
        assert_eq!(
            &source[error.span.start..error.span.end],
            body,
            "{source:?}: the error is spanned at the whole `match`"
        );
    }
}

/// The counterpart: a `match` with one arm lowers without an error, with or
/// without an `else`.
#[test]
fn lowering_accepts_a_match_with_an_arm() {
    for source in [
        "tag T = A | B\nmatch A do A then 1 B then 2 done",
        "tag T = A | B\nmatch A do A then 1 else 2 done",
    ] {
        let errors = lower(source).expect("parses").errors;
        assert!(errors.is_empty(), "{source:?}: {errors:?}");
    }
}

/// `Rj_lit` in `proofs/Syntax/Shape.v`: lowering reports a `match` on literals that
/// has no `else` and does not name both `true` and `false`, at the scrutinee.
#[test]
fn lowering_rejects_a_match_on_literals_that_needs_an_else() {
    for (source, scrutinee) in [
        ("match 3 do 1 then 2 done", "3"),
        ("match \"a\" do \"a\" then 1 done", "\"a\""),
        ("b = true\nmatch b do true then 1 done", "b"),
        ("b = true\nmatch b do true then 1 true then 2 done", "b"),
    ] {
        let errors = lower(source).expect("parses").errors;
        let error = errors
            .iter()
            .find(|e| e.message.contains("needs an `else`"))
            .unwrap_or_else(|| panic!("{source:?}: {errors:?}"));
        assert_eq!(
            &source[error.span.start..error.span.end],
            scrutinee,
            "{source:?}: the error is spanned at the scrutinee"
        );
    }
}

/// The counterpart: an `else`, or both booleans, leaves nothing to report.
#[test]
fn lowering_accepts_a_match_on_literals_that_is_closed() {
    for source in [
        "match 3 do 1 then 2 else 3 done",
        "b = true\nmatch b do true then 1 else 2 done",
        "b = true\nmatch b do true then 1 false then 2 done",
        "b = true\nmatch b do false then 1 true then 2 done",
    ] {
        let errors = lower(source).expect("parses").errors;
        assert!(errors.is_empty(), "{source:?}: {errors:?}");
    }
}

/// `D_match_bool_var` in `proofs/Syntax/Denotation/Denotation.v`: with `true` and `false` both named
/// the last arm stands in for the `else`, so the match is one test of the
/// scrutinee against the first arm's literal.
#[test]
fn a_match_of_both_booleans_is_one_test_with_the_last_arm_as_the_else() {
    let root = lower("b = true\nmatch b do true then 1 false then 2 done")
        .expect("parses")
        .root;
    let ExprKind::Let {
        symbol: bound,
        rest: Some(rest),
        ..
    } = &root.kind
    else {
        panic!("`b` is bound first: {root:?}");
    };
    let ExprKind::If {
        cond,
        then_branch,
        else_branch: Some(else_branch),
    } = &rest.kind
    else {
        panic!("the match is one `if`: {rest:?}");
    };
    let ExprKind::Bin {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = &cond.kind
    else {
        panic!("the test is an equality: {cond:?}");
    };
    assert!(matches!(&lhs.kind, ExprKind::Var { symbol, .. } if symbol == bound));
    assert!(matches!(rhs.kind, ExprKind::Bool(true)));
    assert!(matches!(then_branch.kind, ExprKind::Int(1)));
    assert!(matches!(else_branch.kind, ExprKind::Int(2)));
}

/// `Rj_decl` in `proofs/Syntax/Shape.v`: lowering reports a tag payload that is not
/// the group, `_`, or one of `Number`, `Int`, `Bool`, `Unit` and `String`.
#[test]
fn lowering_rejects_a_tag_payload_that_names_no_type() {
    let source = "tag T = A(Foo)";
    let errors = lower(source).expect("parses").errors;
    let error = errors
        .iter()
        .find(|e| e.message.contains("a tag payload can't be `Foo`"))
        .unwrap_or_else(|| panic!("{source:?}: {errors:?}"));
    assert_eq!(&source[error.span.start..error.span.end], "Foo");
}

/// The counterpart: the payload types the model encodes as slot codes lower
/// without an error.
#[test]
fn lowering_accepts_the_payload_types_with_a_slot_code() {
    for source in [
        "tag T = A(Number, Int, Bool, Unit, String)",
        "tag Pile = Nil | Cons(Int, Pile)",
        "tag Both = A(_, _) | B(_)",
    ] {
        let errors = lower(source).expect("parses").errors;
        assert!(errors.is_empty(), "{source:?}: {errors:?}");
    }
}

/// `D_function_rp` in `proofs/Syntax/Denotation/Denotation.v`: a record pattern as a parameter is a
/// fresh parameter whose fields the body binds, as `{a, b} = p` does.
#[test]
fn a_record_pattern_parameter_is_a_fresh_parameter_unpacked_in_the_body() {
    let source = "f = (program({a, b}) do a done)\nf";
    let param = "{a, b}".to_string();
    let field = |label: u32| Term::Proj(Box::new(Term::Var(param.clone())), label);
    let expected = Term::Let(
        "f".into(),
        Box::new(Term::Abs(
            param.clone(),
            Box::new(Term::Let(
                "a".into(),
                Box::new(field(0)),
                Box::new(Term::Let(
                    "b".into(),
                    Box::new(field(1)),
                    Box::new(Term::Var("a".into())),
                )),
            )),
        )),
        Box::new(Term::Var("f".into())),
    );
    assert_eq!(lower_to_term(source), expected);
}

/// `{x, y, ...r} = p` reads `p` once, binds each name to its field, and binds
/// `r` to the source without those labels: the rest pattern with k labels is k
/// restricts of one source (proofs/Syntax/Denotation/Denotation.v, `unpack`).
#[test]
fn a_rest_pattern_unpacks_one_source_and_restricts_every_label() {
    let root = lower("p = {a: 1, b: 2, c: 3}; {a, b, ...r} = p r")
        .expect("parses")
        .root;
    let ExprKind::Let { rest: Some(at), .. } = &root.kind else {
        panic!("`p` is bound first: {root:?}");
    };
    let ExprKind::Let {
        symbol: source,
        value,
        rest: Some(inner),
        ..
    } = &at.kind
    else {
        panic!("the pattern binds its source: {at:?}");
    };
    let mut at: &Expr = inner;
    assert!(matches!(&value.kind, ExprKind::Var { name, .. } if name == "p"));
    let mut fields = Vec::new();
    let mut restricted = None;
    while let ExprKind::Let {
        name,
        value,
        rest: Some(rest),
        ..
    } = &at.kind
    {
        match &value.kind {
            ExprKind::Field { record, label } => {
                assert!(
                    matches!(&record.kind, ExprKind::Var { symbol, .. } if symbol == source),
                    "`{name}` reads the source"
                );
                fields.push((name.as_str(), label.as_str()));
            }
            ExprKind::Restrict { record, labels } => {
                assert!(
                    matches!(&record.kind, ExprKind::Var { symbol, .. } if symbol == source),
                    "`{name}` restricts the source"
                );
                restricted = Some((name.as_str(), labels.clone()));
            }
            other => panic!("unexpected binding {other:?}"),
        }
        at = rest;
    }
    assert_eq!(fields, [("a", "a"), ("b", "b")]);
    assert_eq!(
        restricted,
        Some(("r", vec!["a".to_string(), "b".to_string()]))
    );
}

#[test]
fn a_recursive_group_reads_back_with_each_name_resolved_to_its_member() {
    let var = |name: &str| Box::new(Term::Var(name.to_string()));
    let group = Term::Letrec(
        vec![
            (
                "even".into(),
                Term::Abs("n".into(), Box::new(Term::App(var("odd"), var("n")))),
            ),
            (
                "odd".into(),
                Term::Abs("n".into(), Box::new(Term::App(var("even"), var("n")))),
            ),
        ],
        Box::new(Term::App(var("even"), Box::new(Term::Num(2)))),
    );
    assert_eq!(
        print(&group, Style::Curried),
        "even = program(n) do odd(n) done; odd = program(n) do even(n) done; even(2)"
    );
    assert_eq!(
        lower_to_term(&print(&group, Style::Curried)),
        ungroup(&group)
    );
}

#[test]
fn an_operand_that_is_a_binding_or_an_operation_is_parenthesised() {
    let num = |n| Box::new(Term::Num(n));
    let sum = Term::Bin(num(1), BinOp::Add, num(2));
    let nested = Term::Bin(Box::new(sum.clone()), BinOp::Mul, num(3));
    assert_eq!(print(&nested, Style::Curried), "(1 + 2) * 3");
    assert_eq!(lower_to_term(&print(&nested, Style::Curried)), nested);
    let field = Term::Proj(Box::new(sum), 0);
    assert_eq!(print(&field, Style::Curried), "(1 + 2).lab0");
}
