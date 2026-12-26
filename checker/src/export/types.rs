//! The exporter's types and rows: each distinct one is listed once and known by its number, so
//! that equal means the same number and an answer about a number can be kept. The listing is the
//! certificate's type table.

use goat_cert::MixMap;
use goat_cert::syntax::{Atom, Group, Label, Row, Typ};
use goat_cert::table::{Id, Node};
use goat_cert::{ArmDeriv, Deriv};
use std::collections::{BTreeMap, HashSet};
use std::hash::BuildHasherDefault;
use std::rc::Rc;

pub(super) const INT: Id = 0;
pub(super) const FLOAT: Id = 1;
pub(super) const BOOL: Id = 2;
pub(super) const UNIT: Id = 3;
pub(super) const STRING: Id = 4;
pub(super) const EMPTY: Id = 5;

/// Substitutions for the type and row variables of a scheme.
pub(super) type TypeMap = BTreeMap<Atom, Id>;
pub(super) type RowMap = BTreeMap<Atom, Id>;

/// What is known of a number from its parts.
#[derive(Clone, Copy, Default)]
struct Info {
    /// One past the loosest index: how many binders it needs around it.
    bound: u32,
    type_vars: bool,
    row_vars: bool,
    mu: bool,
}

/// A row with its entries read off: label, presence when it has one, and type.
pub(super) struct Entries {
    pub(super) entries: Vec<(Label, Option<Id>, Id)>,
    /// What the row ends in: `EMPTY` or a variable.
    pub(super) tail: Id,
}

/// The variables of a type or row, each list in order.
#[derive(Default)]
pub(super) struct Free {
    pub(super) types: Vec<Atom>,
    pub(super) rows: Vec<Atom>,
}

#[derive(Default)]
pub(super) struct Types {
    nodes: Vec<Node>,
    info: Vec<Info>,
    numbers: MixMap<Node, Id>,
    unrolled: MixMap<Id, Id>,
    /// The answers of `free`, which a binding asks of one type several times, and each binding
    /// of the same type again.
    free: MixMap<Id, Rc<Free>>,
    none_free: Rc<Free>,
}

impl Types {
    pub(super) fn new() -> Types {
        let mut types = Types::default();
        for node in [
            Node::Int,
            Node::Float,
            Node::Bool,
            Node::Unit,
            Node::String,
            Node::Empty,
        ] {
            types.intern(node);
        }
        types
    }

    pub(super) fn len(&self) -> usize {
        self.nodes.len()
    }

    pub(super) fn node(&self, i: Id) -> &Node {
        &self.nodes[i as usize]
    }

    /// The number of `node`, whose parts are numbers already listed.
    fn intern(&mut self, node: Node) -> Id {
        if let Some(&id) = self.numbers.get(&node) {
            return id;
        }
        let info = self.info_of(&node);
        let id = self.nodes.len() as Id;
        self.nodes.push(node.clone());
        self.info.push(info);
        self.numbers.insert(node, id);
        id
    }

    fn info_of(&self, node: &Node) -> Info {
        let of = |i: &Id| self.info[*i as usize];
        let join = |a: Info, b: Info| Info {
            bound: a.bound.max(b.bound),
            type_vars: a.type_vars || b.type_vars,
            row_vars: a.row_vars || b.row_vars,
            mu: a.mu || b.mu,
        };
        match node {
            Node::Int | Node::Float | Node::Bool | Node::Unit | Node::String => Info::default(),
            Node::Var(_) => Info {
                type_vars: true,
                ..Info::default()
            },
            Node::Bvar(k) => Info {
                bound: k.saturating_add(1),
                ..Info::default()
            },
            Node::Arrow(a, b) => join(of(a), of(b)),
            Node::Record(r) | Node::Grp(_, r) => of(r),
            Node::Mu(b) => Info {
                bound: of(b).bound.saturating_sub(1),
                mu: true,
                ..of(b)
            },
            Node::Empty => Info::default(),
            Node::RowVar(_) => Info {
                row_vars: true,
                ..Info::default()
            },
            Node::Ext(_, t, rest) => join(of(t), of(rest)),
            Node::Maybe(_, p, t, rest) => join(join(of(p), of(t)), of(rest)),
        }
    }

    pub(super) fn var(&mut self, a: Atom) -> Id {
        self.intern(Node::Var(a))
    }

    pub(super) fn bvar(&mut self, k: u32) -> Id {
        self.intern(Node::Bvar(k))
    }

    pub(super) fn arrow(&mut self, a: Id, b: Id) -> Id {
        self.intern(Node::Arrow(a, b))
    }

    pub(super) fn record(&mut self, row: Id) -> Id {
        self.intern(Node::Record(row))
    }

    pub(super) fn mu(&mut self, body: Id) -> Id {
        self.intern(Node::Mu(body))
    }

    pub(super) fn grp(&mut self, w: &Group, spine: Id) -> Id {
        self.intern(Node::Grp(w.clone(), spine))
    }

    pub(super) fn row_var(&mut self, a: Atom) -> Id {
        self.intern(Node::RowVar(a))
    }

    pub(super) fn ext(&mut self, l: Label, t: Id, rest: Id) -> Id {
        self.intern(Node::Ext(l, t, rest))
    }

    pub(super) fn maybe(&mut self, l: Label, p: Id, t: Id, rest: Id) -> Id {
        self.intern(Node::Maybe(l, p, t, rest))
    }

    /// An entry before `rest`: a field without a presence, a `Maybe` with one.
    pub(super) fn entry(&mut self, l: Label, presence: Option<Id>, t: Id, rest: Id) -> Id {
        match presence {
            None => self.ext(l, t, rest),
            Some(p) => self.maybe(l, p, t, rest),
        }
    }

    /// The fields `entries`, first to last, before `tail`.
    pub(super) fn row_of(
        &mut self,
        entries: impl IntoIterator<Item = (Label, Id), IntoIter: DoubleEndedIterator>,
        tail: Id,
    ) -> Id {
        entries
            .into_iter()
            .rev()
            .fold(tail, |rest, (l, t)| self.ext(l, t, rest))
    }

    /// `spine ts`: `(t0) -> (t1) -> ... -> Unit`, a group's parameters in its type.
    pub(super) fn spine(&mut self, ts: &[Id]) -> Id {
        ts.iter().rev().fold(UNIT, |rest, t| self.arrow(*t, rest))
    }

    pub(super) fn unspine(&self, mut at: Id) -> Vec<Id> {
        let mut ts = Vec::new();
        while let Node::Arrow(a, rest) = self.node(at) {
            ts.push(*a);
            at = *rest;
        }
        ts
    }

    pub(super) fn entries(&self, mut at: Id) -> Entries {
        let mut entries = Vec::new();
        loop {
            match self.node(at) {
                Node::Ext(l, t, rest) => {
                    entries.push((*l, None, *t));
                    at = *rest;
                }
                Node::Maybe(l, p, t, rest) => {
                    entries.push((*l, Some(*p), *t));
                    at = *rest;
                }
                _ => return Entries { entries, tail: at },
            }
        }
    }

    /// The type of the first entry of the row `at` labelled `label`.
    pub(super) fn entry_type(&self, mut at: Id, label: Label) -> Option<Id> {
        loop {
            match self.node(at) {
                Node::Ext(l, t, rest) | Node::Maybe(l, _, t, rest) => {
                    if *l == label {
                        return Some(*t);
                    }
                    at = *rest;
                }
                _ => return None,
            }
        }
    }

    pub(super) fn as_record(&self, t: Id) -> Option<Id> {
        match self.node(t) {
            Node::Record(row) => Some(*row),
            _ => None,
        }
    }

    pub(super) fn has_mu(&self, t: Id) -> bool {
        self.info[t as usize].mu
    }

    pub(super) fn has_vars(&self, t: Id) -> bool {
        let info = self.info[t as usize];
        info.type_vars || info.row_vars
    }

    /// Whether `t` has no loose index, so that no binder around it changes it.
    pub(super) fn closed(&self, t: Id) -> bool {
        self.info[t as usize].bound == 0
    }

    /// `i` with each part rewritten by `part`, which is told how many `mu`s it is under.
    fn rebuild<C>(
        &mut self,
        i: Id,
        depth: u32,
        context: &mut C,
        part: fn(&mut Types, Id, u32, &mut C) -> Id,
    ) -> Id {
        let node = match self.node(i).clone() {
            Node::Arrow(a, b) => {
                let a = part(self, a, depth, context);
                Node::Arrow(a, part(self, b, depth, context))
            }
            Node::Record(r) => Node::Record(part(self, r, depth, context)),
            Node::Mu(b) => Node::Mu(part(self, b, depth + 1, context)),
            Node::Grp(w, a) => Node::Grp(w, part(self, a, depth, context)),
            Node::Ext(l, t, rest) => {
                let t = part(self, t, depth, context);
                Node::Ext(l, t, part(self, rest, depth, context))
            }
            Node::Maybe(l, p, t, rest) => {
                let p = part(self, p, depth, context);
                let t = part(self, t, depth, context);
                Node::Maybe(l, p, t, part(self, rest, depth, context))
            }
            _ => return i,
        };
        self.intern(node)
    }

    /// `t` without its leading `mu`s, each unrolled. A type whose `mu`s only name each other
    /// has nothing under them, and is left as it is.
    pub(super) fn head(&mut self, t: Id) -> Id {
        let mut body = t;
        while let Node::Mu(inner) = *self.node(body) {
            body = inner;
        }
        if matches!(self.node(body), Node::Bvar(_)) {
            return t;
        }
        let mut head = t;
        while let Node::Mu(_) = self.node(head) {
            head = self.unrolled(head);
        }
        head
    }

    /// `t`, unrolled once when it is recursive.
    pub(super) fn unrolled(&mut self, t: Id) -> Id {
        let Node::Mu(body) = *self.node(t) else {
            return t;
        };
        if let Some(&known) = self.unrolled.get(&t) {
            return known;
        }
        let opened = self.open(body, 0, &mut (t, MixMap::default()));
        self.unrolled.insert(t, opened);
        opened
    }

    fn open(&mut self, i: Id, k: u32, context: &mut (Id, MixMap<(Id, u32), Id>)) -> Id {
        if self.info[i as usize].bound <= k {
            return i;
        }
        if let Node::Bvar(n) = *self.node(i) {
            return if n == k { context.0 } else { self.bvar(n - 1) };
        }
        if let Some(&known) = context.1.get(&(i, k)) {
            return known;
        }
        let opened = self.rebuild(i, k, context, Types::open);
        context.1.insert((i, k), opened);
        opened
    }

    /// `i`, a type or a row, with each variable of `cs` and `cr` replaced.
    pub(super) fn ap(&mut self, cs: &TypeMap, cr: &RowMap, i: Id) -> Id {
        if cs.is_empty() && cr.is_empty() {
            return i;
        }
        self.substitute(i, 0, &mut (cs, cr, MixMap::default()))
    }

    fn substitute<'m>(
        &mut self,
        i: Id,
        _: u32,
        context: &mut (&'m TypeMap, &'m RowMap, MixMap<Id, Id>),
    ) -> Id {
        if !self.has_vars(i) {
            return i;
        }
        match *self.node(i) {
            Node::Var(a) => return context.0.get(&a).copied().unwrap_or(i),
            Node::RowVar(a) => return context.1.get(&a).copied().unwrap_or(i),
            _ => {}
        }
        if let Some(&known) = context.2.get(&i) {
            return known;
        }
        let replaced = self.rebuild(i, 0, context, Types::substitute);
        context.2.insert(i, replaced);
        replaced
    }

    /// The type and row variables of `i`.
    pub(super) fn free(&mut self, i: Id) -> Rc<Free> {
        if !self.has_vars(i) {
            return Rc::clone(&self.none_free);
        }
        if let Some(known) = self.free.get(&i) {
            return Rc::clone(known);
        }
        let found = Rc::new(self.walk_free(i));
        self.free.insert(i, Rc::clone(&found));
        found
    }

    fn walk_free(&self, i: Id) -> Free {
        // Each variable is one number, so the walk finds it once.
        let (mut types, mut rows) = (Vec::new(), Vec::new());
        let mut seen: HashSet<Id, BuildHasherDefault<goat_cert::Mix>> = HashSet::default();
        let mut left = vec![i];
        while let Some(i) = left.pop() {
            if !self.has_vars(i) || !seen.insert(i) {
                continue;
            }
            match self.node(i) {
                Node::Var(a) => types.push(*a),
                Node::RowVar(a) => rows.push(*a),
                node => parts(node, |part| left.push(part)),
            }
        }
        types.sort_unstable();
        rows.sort_unstable();
        Free { types, rows }
    }

    /// The number of `t`.
    #[cfg(test)]
    pub(super) fn of(&mut self, t: &Typ) -> Id {
        match t {
            Typ::Int => INT,
            Typ::Float => FLOAT,
            Typ::Bool => BOOL,
            Typ::Unit => UNIT,
            Typ::String => STRING,
            Typ::Var(a) => self.var(*a),
            Typ::Bvar(k) => self.bvar(*k),
            Typ::Arrow(a, b) => {
                let a = self.of(a);
                let b = self.of(b);
                self.arrow(a, b)
            }
            Typ::Record(r) => {
                let r = self.of_row(r);
                self.record(r)
            }
            Typ::Mu(b) => {
                let b = self.of(b);
                self.mu(b)
            }
            Typ::Grp(w, a) => {
                let a = self.of(a);
                self.grp(w, a)
            }
        }
    }

    #[cfg(test)]
    fn of_row(&mut self, r: &Row) -> Id {
        match r {
            Row::Empty => EMPTY,
            Row::Var(a) => self.row_var(*a),
            Row::Ext(l, t, rest) => {
                let t = self.of(t);
                let rest = self.of_row(rest);
                self.ext(*l, t, rest)
            }
            Row::Maybe(l, p, t, rest) => {
                let p = self.of(p);
                let t = self.of(t);
                let rest = self.of_row(rest);
                self.maybe(*l, p, t, rest)
            }
        }
    }

    /// The type `i` written out, for a host's scheme.
    pub(super) fn written(&self, i: Id) -> Typ {
        match self.node(i) {
            Node::Int => Typ::Int,
            Node::Float => Typ::Float,
            Node::Bool => Typ::Bool,
            Node::Unit => Typ::Unit,
            Node::String => Typ::String,
            Node::Var(a) => Typ::Var(*a),
            Node::Bvar(k) => Typ::Bvar(*k),
            Node::Arrow(a, b) => Typ::arrow(self.written(*a), self.written(*b)),
            Node::Record(r) => Typ::record(self.written_row(*r)),
            Node::Mu(b) => Typ::mu(self.written(*b)),
            Node::Grp(w, a) => Typ::grp(w, self.written(*a)),
            Node::Empty | Node::RowVar(_) | Node::Ext(..) | Node::Maybe(..) => {
                unreachable!("a row where a type goes")
            }
        }
    }

    fn written_row(&self, i: Id) -> Row {
        match self.node(i) {
            Node::RowVar(a) => Row::Var(*a),
            Node::Ext(l, t, rest) => Row::ext(*l, self.written(*t), self.written_row(*rest)),
            Node::Maybe(l, p, t, rest) => Row::maybe(
                *l,
                self.written(*p),
                self.written(*t),
                self.written_row(*rest),
            ),
            _ => Row::Empty,
        }
    }

    /// The table of a certificate: the numbers `ty` and `deriv` reach, renumbered in order.
    pub(super) fn certificate(&self, ty: &mut Id, deriv: &mut Deriv) -> Vec<Node> {
        let mut reached = vec![false; self.nodes.len()];
        each_number(deriv, &mut |i| reached[*i as usize] = true);
        reached[*ty as usize] = true;
        for i in (0..self.nodes.len()).rev() {
            if reached[i] {
                parts(&self.nodes[i], |part| reached[part as usize] = true);
            }
        }
        let mut renumbered = vec![0; self.nodes.len()];
        let mut table = Vec::new();
        for (i, node) in self.nodes.iter().enumerate() {
            if !reached[i] {
                continue;
            }
            let at = |part: &Id| renumbered[*part as usize];
            let node = match node {
                Node::Arrow(a, b) => Node::Arrow(at(a), at(b)),
                Node::Record(r) => Node::Record(at(r)),
                Node::Mu(b) => Node::Mu(at(b)),
                Node::Grp(w, a) => Node::Grp(w.clone(), at(a)),
                Node::Ext(l, t, rest) => Node::Ext(*l, at(t), at(rest)),
                Node::Maybe(l, p, t, rest) => Node::Maybe(*l, at(p), at(t), at(rest)),
                leaf => leaf.clone(),
            };
            renumbered[i] = table.len() as Id;
            table.push(node);
        }
        each_number(deriv, &mut |i| *i = renumbered[*i as usize]);
        *ty = renumbered[*ty as usize];
        table
    }
}

fn parts(node: &Node, mut each: impl FnMut(Id)) {
    match *node {
        Node::Arrow(a, b) => [a, b].into_iter().for_each(each),
        Node::Record(a) | Node::Mu(a) | Node::Grp(_, a) => each(a),
        Node::Ext(_, t, rest) => [t, rest].into_iter().for_each(each),
        Node::Maybe(_, p, t, rest) => [p, t, rest].into_iter().for_each(each),
        _ => {}
    }
}

/// Calls `each` with every type and row number `d` holds.
fn each_number(d: &mut Deriv, each: &mut impl FnMut(&mut Id)) {
    match d {
        Deriv::Var { cs, cr } => cs.iter_mut().chain(cr).for_each(|(_, i)| each(i)),
        Deriv::Num(t) => each(t),
        Deriv::Dec | Deriv::True | Deriv::False | Deriv::Unit | Deriv::Str => {}
        Deriv::Abs { t1, body, .. } => {
            each(t1);
            each_number(body, each);
        }
        Deriv::Let {
            t1,
            tm,
            value,
            body,
            ..
        } => {
            each(t1);
            each(tm);
            each_number(value, each);
            each_number(body, each);
        }
        Deriv::LetMono { value, body, .. } => {
            each_number(value, each);
            each_number(body, each);
        }
        Deriv::Letrec {
            row, fields, body, ..
        } => {
            each(row);
            fields.iter_mut().for_each(|f| each_number(f, each));
            each_number(body, each);
        }
        Deriv::Record(fields) => fields.iter_mut().for_each(|f| each_number(f, each)),
        Deriv::Obj { rt, fields, .. } => {
            each(rt);
            fields.iter_mut().for_each(|f| each_number(f, each));
        }
        Deriv::Proj(a) | Deriv::ToFloat(a) | Deriv::Restrict(a) => each_number(a, each),
        Deriv::Conv { to, inner } => {
            each(to);
            each_number(inner, each);
        }
        Deriv::App(a, b) | Deriv::Bin(a, b) | Deriv::Spread(a, b) | Deriv::SpreadL(a, b) => {
            each_number(a, each);
            each_number(b, each);
        }
        Deriv::If(a, b, c) => {
            each_number(a, each);
            each_number(b, each);
            each_number(c, each);
        }
        Deriv::Con { ts, inner } => {
            ts.iter_mut().for_each(&mut *each);
            each_number(inner, each);
        }
        Deriv::Match {
            ts,
            result,
            scrutinee,
            arms,
            default,
        } => {
            ts.iter_mut().for_each(&mut *each);
            each(result);
            each_number(scrutinee, each);
            for ArmDeriv { body, .. } in arms {
                each_number(body, each);
            }
            if let Some(d) = default {
                each_number(d, each);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_cert::syntax::{Row as CRow, open_typ};

    /// `T_n = T_{n-1} -> T_{n-1}` over `leaf`: written out it doubles with each step, so a walk
    /// of each copy would not finish.
    fn doubled(types: &mut Types, leaf: Id) -> Id {
        (0..60).fold(leaf, |part, _| types.arrow(part, part))
    }

    #[test]
    fn equal_types_have_one_number() {
        let mut types = Types::new();
        let first = doubled(&mut types, INT);
        let listed = types.len();
        assert_eq!(doubled(&mut types, INT), first);
        assert_eq!(types.len(), listed);
    }

    #[test]
    fn unrolling_writes_what_the_verifier_writes() {
        let row = CRow::maybe(
            2,
            Typ::Bvar(0),
            Typ::mu(Typ::arrow(Typ::Bvar(1), Typ::Bvar(0))),
            CRow::ext(3, Typ::Int, CRow::Var(4)),
        );
        let body = Typ::arrow(
            Typ::record(CRow::ext(1, Typ::Int, CRow::Empty)),
            Typ::record(row),
        );
        let whole = Typ::mu(body.clone());
        let mut types = Types::new();
        let expected = types.of(&open_typ(0, &whole, &body).expect("a shallow type"));
        let number = types.of(&whole);
        assert_eq!(types.unrolled(number), expected);
    }

    #[test]
    fn the_head_of_a_type_is_under_all_its_leading_binders() {
        let mut types = Types::new();
        let outer = types.bvar(1);
        let arrow = types.arrow(outer, INT);
        let inner = types.mu(arrow);
        let nested = types.mu(inner);
        let head = types.head(nested);
        assert!(matches!(types.node(head), Node::Arrow(..)));
        let itself = types.bvar(0);
        let headless = types.mu(itself);
        assert_eq!(types.head(headless), headless);
    }

    #[test]
    fn a_part_written_many_times_is_rewritten_once() {
        let mut types = Types::new();
        let (var, itself) = (types.var(7), types.bvar(0));
        let leaf = types.arrow(itself, var);
        let body = doubled(&mut types, leaf);
        let whole = types.mu(body);
        let unrolled = types.unrolled(whole);
        let replaced = types.ap(&TypeMap::from([(7, BOOL)]), &RowMap::new(), unrolled);
        assert_eq!(types.free(unrolled).types, [7]);
        assert!(types.free(replaced).types.is_empty());
    }

    #[test]
    fn a_certificate_lists_only_what_it_reaches_parts_first() {
        let mut types = Types::new();
        let unused = types.arrow(STRING, STRING);
        let row = types.ext(1, INT, EMPTY);
        let mut ty = types.record(row);
        let mut deriv = Deriv::Num(ty);
        let table = types.certificate(&mut ty, &mut deriv);
        assert_eq!(
            table,
            [Node::Int, Node::Empty, Node::Ext(1, 0, 1), Node::Record(2)]
        );
        assert_eq!(ty, 3);
        assert!(matches!(deriv, Deriv::Num(3)));
        assert!(matches!(types.node(unused), Node::Arrow(..)));
    }
}
