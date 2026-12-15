//! The calculus's types, rows and terms, in the locally nameless forms of `proofs/goat_ln.ott`:
//! a term binder is a de Bruijn index (`Bvar`) until the checker opens it at an atom, a type
//! binder (`mu`) is an index too, and type and row variables are atoms.

use std::collections::BTreeSet;
use std::sync::Arc;

pub type Atom = u32;
pub type Label = u32;

/// A declared tag group (`gdecl`): its name, then the slot codes of each tag. Two groups are one
/// type only when both agree.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Gdecl {
    pub name: u32,
    pub tags: Vec<Vec<u32>>,
}

pub type Group = Arc<Gdecl>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Typ {
    Int,
    Float,
    Bool,
    Unit,
    String,
    Arrow(Arc<Typ>, Arc<Typ>),
    Record(Arc<Row>),
    Var(Atom),
    Bvar(u32),
    Mu(Arc<Typ>),
    Grp(Group, Arc<Typ>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Row {
    Empty,
    Var(Atom),
    Ext(Label, Arc<Typ>, Arc<Row>),
    /// `l ^ P : T ; R`: the field `l` at `T`, present when `P` is `Unit`, absent when `Bool`.
    Maybe(Label, Arc<Typ>, Arc<Typ>, Arc<Row>),
}

impl Typ {
    pub fn arrow(a: Typ, b: Typ) -> Typ {
        Typ::Arrow(Arc::new(a), Arc::new(b))
    }

    pub fn record(r: Row) -> Typ {
        Typ::Record(Arc::new(r))
    }

    pub fn mu(b: Typ) -> Typ {
        Typ::Mu(Arc::new(b))
    }

    pub fn grp(w: &Group, a: Typ) -> Typ {
        Typ::Grp(w.clone(), Arc::new(a))
    }
}

impl Row {
    pub fn ext(l: Label, t: Typ, r: Row) -> Row {
        Row::Ext(l, Arc::new(t), Arc::new(r))
    }

    pub fn maybe(l: Label, p: Typ, t: Typ, r: Row) -> Row {
        Row::Maybe(l, Arc::new(p), Arc::new(t), Arc::new(r))
    }
}

/// `spine Ts` is `(T0) -> (T1) -> ... -> Unit`, how a group's implicit parameters sit in its type.
pub fn spine(ts: &[Typ]) -> Typ {
    ts.iter()
        .rev()
        .fold(Typ::Unit, |rest, t| Typ::arrow(t.clone(), rest))
}

pub fn ftv_typ(t: &Typ, out: &mut BTreeSet<Atom>) {
    match t {
        Typ::Var(a) => {
            out.insert(*a);
        }
        Typ::Arrow(a, b) => {
            ftv_typ(a, out);
            ftv_typ(b, out);
        }
        Typ::Record(r) => ftv_row(r, out),
        Typ::Mu(b) | Typ::Grp(_, b) => ftv_typ(b, out),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Bvar(_) => {}
    }
}

pub fn ftv_row(r: &Row, out: &mut BTreeSet<Atom>) {
    match r {
        Row::Empty | Row::Var(_) => {}
        Row::Ext(_, t, rest) => {
            ftv_typ(t, out);
            ftv_row(rest, out);
        }
        Row::Maybe(_, p, t, rest) => {
            ftv_typ(p, out);
            ftv_typ(t, out);
            ftv_row(rest, out);
        }
    }
}

pub fn frv_typ(t: &Typ, out: &mut BTreeSet<Atom>) {
    match t {
        Typ::Arrow(a, b) => {
            frv_typ(a, out);
            frv_typ(b, out);
        }
        Typ::Record(r) => frv_row(r, out),
        Typ::Mu(b) | Typ::Grp(_, b) => frv_typ(b, out),
        Typ::Int
        | Typ::Float
        | Typ::Bool
        | Typ::Unit
        | Typ::String
        | Typ::Var(_)
        | Typ::Bvar(_) => {}
    }
}

pub fn frv_row(r: &Row, out: &mut BTreeSet<Atom>) {
    match r {
        Row::Empty => {}
        Row::Var(s) => {
            out.insert(*s);
        }
        Row::Ext(_, t, rest) => {
            frv_typ(t, out);
            frv_row(rest, out);
        }
        Row::Maybe(_, p, t, rest) => {
            frv_typ(p, out);
            frv_typ(t, out);
            frv_row(rest, out);
        }
    }
}

/// `open_typ k u t`: puts `u` for the index `k` of `t` and lowers the indices above it, so
/// `open_typ(0, Mu(b), b)` is the unrolling of `Mu(b)`.
pub fn open_typ(k: u32, u: &Typ, t: &Typ) -> Typ {
    match t {
        Typ::Arrow(a, b) => Typ::arrow(open_typ(k, u, a), open_typ(k, u, b)),
        Typ::Record(r) => Typ::record(open_row(k, u, r)),
        Typ::Bvar(n) => match n.cmp(&k) {
            std::cmp::Ordering::Less => t.clone(),
            std::cmp::Ordering::Equal => u.clone(),
            std::cmp::Ordering::Greater => Typ::Bvar(n - 1),
        },
        Typ::Mu(b) => Typ::mu(open_typ(k + 1, u, b)),
        Typ::Grp(w, a) => Typ::grp(w, open_typ(k, u, a)),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Var(_) => t.clone(),
    }
}

pub fn open_row(k: u32, u: &Typ, r: &Row) -> Row {
    match r {
        Row::Empty | Row::Var(_) => r.clone(),
        Row::Ext(l, t, rest) => Row::ext(*l, open_typ(k, u, t), open_row(k, u, rest)),
        Row::Maybe(l, p, t, rest) => Row::maybe(
            *l,
            open_typ(k, u, p),
            open_typ(k, u, t),
            open_row(k, u, rest),
        ),
    }
}

/// Every index of `t` is bound by one of `k` enclosing mus.
pub fn lct(k: u32, t: &Typ) -> bool {
    match t {
        Typ::Arrow(a, b) => lct(k, a) && lct(k, b),
        Typ::Record(r) => lcr(k, r),
        Typ::Bvar(n) => *n < k,
        Typ::Mu(b) => lct(k + 1, b),
        Typ::Grp(_, a) => lct(k, a),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Var(_) => true,
    }
}

pub fn lcr(k: u32, r: &Row) -> bool {
    match r {
        Row::Empty | Row::Var(_) => true,
        Row::Ext(_, t, rest) => lct(k, t) && lcr(k, rest),
        Row::Maybe(_, p, t, rest) => lct(k, p) && lct(k, t) && lcr(k, rest),
    }
}

pub fn is_unit(t: &Typ) -> bool {
    matches!(t, Typ::Unit)
}

pub fn is_abs(t: &Typ) -> bool {
    matches!(t, Typ::Bool)
}

/// Every mention of the index `k` sits under a record field and under a function type (ADR 0032);
/// `r` and `f` record whether the traversal has passed one of each.
fn gd(r: bool, f: bool, k: u32, t: &Typ) -> bool {
    match t {
        Typ::Arrow(a, b) => gd(r, true, k, a) && gd(r, true, k, b),
        Typ::Record(row) => gdr(true, f, k, row),
        Typ::Bvar(n) => *n != k || (r && f),
        Typ::Mu(b) => gd(r, f, k + 1, b),
        Typ::Grp(_, a) => gd(true, true, k, a),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Var(_) => true,
    }
}

fn gdr(r: bool, f: bool, k: u32, row: &Row) -> bool {
    match row {
        Row::Empty | Row::Var(_) => true,
        Row::Ext(_, t, rest) => gd(r, f, k, t) && gdr(r, f, k, rest),
        Row::Maybe(_, p, t, rest) => {
            gd(r, f, k, p) && (is_abs(p) || gd(r, f, k, t)) && gdr(r, f, k, rest)
        }
    }
}

pub fn guarded(b: &Typ) -> bool {
    gd(false, false, 0, b)
}

/// The binary operators, in the order of `proofs/goat_ln.ott`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bop {
    Add,
    Sub,
    Mul,
    Div,
    FDiv,
    Rem,
    Lt,
    Lte,
    Gt,
    Gte,
    Eq,
    Ne,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BopKind {
    Ring,
    Quot,
    Whole,
    Cmp,
}

impl Bop {
    pub fn kind(self) -> BopKind {
        match self {
            Bop::Add | Bop::Sub | Bop::Mul => BopKind::Ring,
            Bop::Div => BopKind::Quot,
            Bop::FDiv | Bop::Rem => BopKind::Whole,
            Bop::Lt | Bop::Lte | Bop::Gt | Bop::Gte | Bop::Eq | Bop::Ne => BopKind::Cmp,
        }
    }
}

/// A record field; a method field is typed as a plain one, its receiver shared by the literal's
/// methods (`T_Obj`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub label: Label,
    pub value: Exp,
    pub method: bool,
}

/// The arms of a match: each binds the payload of its tag as index 0 of its body, and the else
/// binds nothing.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Arms {
    pub cases: Vec<(u32, Exp)>,
    pub default: Option<Box<Exp>>,
}

/// A term. The `Letrec` binder names the record of its group and scopes over the fields and the
/// body; `Abs`, `Let` (over its second term) and each arm bind one variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exp {
    Bvar(u32),
    Fvar(Atom),
    Num(i64),
    Dec,
    True,
    False,
    Unit,
    Str(Vec<u8>),
    Abs(Box<Exp>),
    App(Box<Exp>, Box<Exp>),
    Let(Box<Exp>, Box<Exp>),
    Letrec(Vec<Field>, Box<Exp>),
    Rec(Vec<Field>),
    Proj(Box<Exp>, Label),
    Ite(Box<Exp>, Box<Exp>, Box<Exp>),
    Bin(Box<Exp>, Bop, Box<Exp>),
    ToFloat(Box<Exp>),
    Con(Group, u32, Box<Exp>),
    Match(Group, Box<Exp>, Arms),
    Spread(Box<Exp>, Label, Box<Exp>),
    Restrict(Box<Exp>, Label),
    Fold(Box<Exp>),
    Unfold(Box<Exp>),
}

impl Exp {
    /// Does every free variable of `self` sit in `names`, and is no index loose? `depth` counts
    /// the binders above.
    pub fn closed_over(&self, depth: u32, names: &dyn Fn(Atom) -> bool) -> bool {
        let go = |e: &Exp, d: u32| e.closed_over(d, names);
        let fields = |fs: &[Field], d: u32| fs.iter().all(|f| go(&f.value, d));
        match self {
            Exp::Bvar(i) => *i < depth,
            Exp::Fvar(a) => names(*a),
            Exp::Num(_) | Exp::Dec | Exp::True | Exp::False | Exp::Unit | Exp::Str(_) => true,
            Exp::Abs(b) => go(b, depth + 1),
            Exp::App(a, b) | Exp::Bin(a, _, b) | Exp::Spread(a, _, b) => {
                go(a, depth) && go(b, depth)
            }
            Exp::Let(a, b) => go(a, depth) && go(b, depth + 1),
            Exp::Letrec(fs, b) => fields(fs, depth + 1) && go(b, depth + 1),
            Exp::Rec(fs) => fields(fs, depth),
            Exp::Proj(e, _)
            | Exp::Restrict(e, _)
            | Exp::ToFloat(e)
            | Exp::Con(_, _, e)
            | Exp::Fold(e)
            | Exp::Unfold(e) => go(e, depth),
            Exp::Ite(a, b, c) => go(a, depth) && go(b, depth) && go(c, depth),
            Exp::Match(_, e, arms) => {
                go(e, depth)
                    && arms.cases.iter().all(|(_, b)| go(b, depth + 1))
                    && arms.default.as_ref().is_none_or(|d| go(d, depth))
            }
        }
    }
}

/// A syntactic value, whose evaluation does no work (`is_gen_value`): the terms a `let` may
/// generalize.
pub fn is_gen_value(e: &Exp) -> bool {
    match e {
        Exp::Bvar(_)
        | Exp::Fvar(_)
        | Exp::Num(_)
        | Exp::Dec
        | Exp::True
        | Exp::False
        | Exp::Unit
        | Exp::Str(_)
        | Exp::Abs(_) => true,
        Exp::Rec(fs) => fs.iter().all(|f| is_gen_value(&f.value)),
        Exp::Letrec(fs, e2) => fs.iter().all(|f| is_gen_value(&f.value)) && is_gen_value(e2),
        Exp::ToFloat(e1) | Exp::Fold(e1) | Exp::Unfold(e1) | Exp::Con(_, _, e1) => is_gen_value(e1),
        Exp::Spread(e1, _, e2) => is_gen_value(e1) && is_gen_value(e2),
        _ => false,
    }
}

/// A `let` of a function or a bare numeral generalizes the variables of its type whatever their
/// sort (`let_open`).
pub fn let_open(e: &Exp) -> bool {
    matches!(e, Exp::Abs(_) | Exp::Num(_))
}
