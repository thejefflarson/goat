//! An object built by spreading onto a bound object. Each method the spread adds takes a `self`
//! of one closed recursive type over the whole object, with its own copy of the methods'
//! variables. The type ends in a row variable, which the next spread fills with its own methods.

use super::*;
use std::collections::HashSet;

/// The first of the variables made for receivers, past every variable of the checker's.
pub(super) const FIRST_RECEIVER_VAR: Atom = 1 << 30;

/// The most nodes the type of an object may have. Each spread writes the receiver's type into
/// the row variable at every place it occurs, so a chain of them grows with each link.
const LARGEST_OBJECT: usize = 20_000;

/// The bound for [`Reach::Replaced`], on an object's type and on each argument a call says the
/// receiver takes. The exporter's cost follows these sizes where types are spelled.
const LARGEST_REPLACED_OBJECT: usize = 100_000;

/// Stands for the receiver's type while it is being built.
const KNOT: Atom = FIRST_TAIL_VAR - 1;

struct Entry<'c> {
    label: Label,
    value: &'c Core,
    /// The method's own type, `self` first, when the field is one.
    method: Option<(Id, Id)>,
    /// What the object's fields say of the variables of the method's type.
    said: TypeMap,
    ty: Id,
}

pub(super) struct Extension<'c> {
    base: u32,
    /// The base's type as the checker gave it.
    base_type: Option<Id>,
    cs: TypeMap,
    cr: RowMap,
    entries: Vec<Entry<'c>>,
    receiver: Id,
    /// The type of the whole object.
    pub(super) ty: Id,
}

/// The variable `value` spreads onto, and the fields it adds, first to last.
pub(super) fn spread_chain(value: &Core) -> Option<(u32, Vec<(Label, &Core)>)> {
    match value {
        Core::Node(_, inner) => spread_chain(inner),
        Core::Spread(base, label, field) => {
            let (at, mut fields) = spread_chain(base)?;
            fields.push((*label as Label, &**field));
            Some((at, fields))
        }
        Core::Var(at) => Some((*at as u32, Vec::new())),
        _ => None,
    }
}

/// The fields `row` starts with, and what follows them.
fn entries_of(types: &Types, row: Id) -> (Vec<(Label, Id)>, Id) {
    let mut entries = Vec::new();
    let mut at = row;
    while let Node::Ext(l, t, rest) = *types.node(at) {
        entries.push((l, t));
        at = rest;
    }
    (entries, at)
}

/// The record a method of `body` takes, when it ends in a variable of `rq`: what a spread onto
/// this object may add to.
fn open_receiver(types: &mut Types, body: Id, rq: &BTreeSet<Atom>) -> Option<(Id, Atom)> {
    for (label, t) in entries_of(types, body).0 {
        let t = types.unrolled(t);
        let Node::Arrow(param, _) = *types.node(t) else {
            continue;
        };
        let param = types.unrolled(param);
        let Some(row) = types.as_record(param) else {
            continue;
        };
        let (entries, tail) = entries_of(types, row);
        if let Node::RowVar(tail) = *types.node(tail)
            && rq.contains(&tail)
            && entries.iter().any(|(l, _)| *l == label)
        {
            return Some((row, tail));
        }
    }
    None
}

/// The variable a record type ends in.
fn row_tail(types: &Types, t: Id) -> Option<Atom> {
    types.row_end(types.as_record(t)?)
}

/// Each record of `t`, outside any other, that ends in `tail`, once.
fn records_ending_in(types: &Types, t: Id, tail: Atom) -> Vec<Id> {
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    let mut left = vec![t];
    while let Some(t) = left.pop() {
        if !seen.insert(t) {
            continue;
        }
        if row_tail(types, t) == Some(tail) {
            found.push(t);
            continue;
        }
        match *types.node(t) {
            Node::Arrow(a, b) => left.extend([b, a]),
            Node::Mu(body) => left.push(body),
            _ => {}
        }
    }
    found
}

pub(super) fn is_receiver_var(a: Atom) -> bool {
    (FIRST_RECEIVER_VAR..FIRST_TAIL_VAR).contains(&a)
}

impl Exporter<'_> {
    /// Whether `t` is small enough to be written.
    fn writes_object(&self, t: Id) -> bool {
        let largest = match self.writing.reach {
            Reach::Replaced => LARGEST_REPLACED_OBJECT,
            _ => LARGEST_OBJECT,
        };
        self.types.fits_within(t, largest)
    }

    fn receiver_var(&mut self) -> Atom {
        self.receiver_vars += 1;
        FIRST_RECEIVER_VAR + self.receiver_vars - 1
    }

    pub(super) fn row_kind(&mut self, r: Atom) -> RKind {
        if let Some(kind) = self.receiver_rows.get(&r) {
            return kind.clone();
        }
        let typed = self.typed;
        let added: Vec<Label> = (self.added.get(&r).into_iter().flatten())
            .map(|(l, _)| *l)
            .collect();
        RKind {
            sort: sort_of(typed.row_var_kinds.get(&r)),
            lacks: typed
                .row_lacks
                .get(&r)
                .into_iter()
                .flatten()
                .map(|l| self.label(l))
                .chain(added)
                .collect(),
        }
    }

    fn copy_type_var(&mut self, of: Atom) -> Atom {
        let copy = self.receiver_var();
        self.receiver_sorts.insert(copy, self.var_sort(of));
        copy
    }

    fn copy_row_var(&mut self, of: Atom) -> Atom {
        let copy = self.receiver_var();
        let kind = self.row_kind(of);
        self.receiver_rows.insert(copy, kind);
        copy
    }

    /// The variables of `t` that a `let` here could generalize, each with a copy of it.
    pub(super) fn copies(&mut self, t: Id) -> (TypeMap, RowMap) {
        let (mut vt, mut vr) = (BTreeSet::new(), BTreeSet::new());
        self.types.free(t, &mut vt, &mut vr);
        vt.retain(|a| *a != KNOT && *a != widen::SELF && !self.scope_free_t.contains_key(a));
        vr.retain(|r| !self.scope_free_r.contains_key(r));
        let cs = vt
            .into_iter()
            .map(|a| {
                let copy = self.copy_type_var(a);
                (a, self.types.var(copy))
            })
            .collect();
        let cr = vr
            .into_iter()
            .map(|r| {
                let copy = self.copy_row_var(r);
                (r, self.types.row_var(copy))
            })
            .collect();
        (cs, cr)
    }

    /// What `held`, the object's fields, make of the variables of a method that takes
    /// `receiver` and gives `rest`: a `self` it reads, or makes a record of, has their types.
    fn said_by(&mut self, receiver: Id, rest: Id, held: &[(Label, Id)]) -> TypeMap {
        let mut free = BTreeSet::new();
        let mut rows = BTreeSet::new();
        self.types.free(receiver, &mut free, &mut rows);
        self.types.free(rest, &mut free, &mut rows);
        free.retain(|a| !self.scope_free_t.contains_key(a));
        let row = self.types.row_of(held.to_vec(), EMPTY);
        let object = self.types.record(row);
        let none = BTreeSet::new();
        let records = match row_tail(self.types, receiver) {
            Some(tail) => records_ending_in(self.types, rest, tail),
            None => Vec::new(),
        };
        let mut m = Matcher::new(self.types, &free, &none);
        m.typ(receiver, object);
        for record in records {
            m.typ(record, object);
        }
        let mut said = m.cs;
        said.retain(|a, t| !matches!(self.types.node(*t), Node::Var(v) if v == a));
        self.quantified.extend(free.iter().copied());
        self.quantified.extend(rows);
        said
    }

    /// How the base of `value` is instantiated: as its node says, and where that says nothing
    /// of a variable of `receiver`, at a copy the new object can generalize.
    fn base_instance(
        &mut self,
        scheme: &Scheme,
        value: &Core,
        receiver: Option<Id>,
    ) -> R<(Option<Id>, TypeMap, RowMap)> {
        let want = match base_node(value) {
            Some(id) => self.node_typ(id)?,
            None => None,
        };
        let mut m = Matcher::new(self.types, &scheme.tq, &scheme.rq);
        if let Some(want) = want {
            m.typ(scheme.body, want);
        }
        let (mut cs, mut cr) = (m.cs, m.cr);
        let (mut received_t, mut received_r) = (BTreeSet::new(), BTreeSet::new());
        if let Some(row) = receiver {
            self.types.free(row, &mut received_t, &mut received_r);
        }
        for &a in &scheme.tq {
            cs.entry(a).or_insert_with(|| {
                if received_t.contains(&a) {
                    let copy = self.copy_type_var(a);
                    self.types.var(copy)
                } else {
                    witness(scheme, a)
                }
            });
        }
        for &r in &scheme.rq {
            cr.entry(r).or_insert_with(|| {
                if received_r.contains(&r) {
                    let copy = self.copy_row_var(r);
                    self.types.row_var(copy)
                } else {
                    EMPTY
                }
            });
        }
        Ok((want, cs, cr))
    }

    /// The fields a spread adds to an object that holds `held`, or `None` when one of them is a
    /// method the object has already or one with no function type.
    fn entries<'c>(
        &mut self,
        fields: Vec<(Label, &'c Core)>,
        held: &[(Label, Id)],
    ) -> R<Option<Vec<Entry<'c>>>> {
        let mut entries = Vec::new();
        for (label, value) in fields {
            let (value, is_method) = match value {
                Core::Meth(inner) => (&**inner, true),
                _ => (value, false),
            };
            let Some(ty) = self.own_type(value, None)? else {
                return Ok(None);
            };
            let mut said = TypeMap::new();
            let method = if is_method {
                let unrolled = self.types.unrolled(ty);
                let Node::Arrow(receiver, rest) = *self.types.node(unrolled) else {
                    return Ok(None);
                };
                if self.writing.reach != Reach::Replaced && held.iter().any(|(l, _)| *l == label) {
                    return Ok(None);
                }
                said = self.said_by(receiver, rest, held);
                let none = RowMap::new();
                Some((
                    self.types.ap(&said, &none, receiver),
                    self.types.ap(&said, &none, rest),
                ))
            } else {
                None
            };
            entries.push(Entry {
                label,
                value,
                method,
                said,
                ty,
            });
        }
        Ok(Some(entries))
    }

    /// `value` as an extension of a bound object, when it is one and the object's type leaves
    /// room for it.
    pub(super) fn extension<'c>(&mut self, value: &'c Core) -> R<Option<Extension<'c>>> {
        let Some((base, fields)) = spread_chain(value) else {
            return Ok(None);
        };
        let Some(at) = self.scope.len().checked_sub(base as usize + 1) else {
            return internal("a variable has no binder");
        };
        let scheme = std::rc::Rc::clone(&self.scope[at]);
        let Some(body) = self.types.as_record(scheme.body) else {
            return Ok(None);
        };
        let open = open_receiver(self.types, body, &scheme.rq);
        let adds_method = fields.iter().any(|(_, f)| matches!(f, Core::Meth(_)));
        if open.is_none() && !adds_method {
            return Ok(None);
        }
        let receiver = open.map(|(record, _)| record);
        let (base_type, cs, mut cr) = self.base_instance(&scheme, value, receiver)?;

        let base_row = match open {
            Some((record, _)) => record,
            None => {
                let at = self.types.ap(&cs, &cr, scheme.body);
                let Some(row) = self.types.as_record(at) else {
                    return Ok(None);
                };
                row
            }
        };
        let (held, held_tail) = entries_of(self.types, base_row);
        if open.is_none() && held_tail != EMPTY {
            return Ok(None);
        }

        let Some(entries) = self.entries(fields, &held)? else {
            return Ok(None);
        };

        let tail = self.receiver_var();
        let mut added = Vec::new();
        for entry in &entries {
            if held.iter().any(|(l, _)| *l == entry.label)
                || added.iter().any(|(l, _)| *l == entry.label)
            {
                continue;
            }
            let t = match entry.method {
                Some((receiver, rest)) => {
                    let knot = self.types.var(KNOT);
                    let rest = self_written(self.types, rest, receiver, knot);
                    let (ts, rs) = self.copies(rest);
                    let rest = self.types.ap(&ts, &rs, rest);
                    self.types.arrow(knot, rest)
                }
                None => entry.ty,
            };
            added.push((entry.label, t));
        }
        let lacks: Vec<Label> = held.iter().chain(&added).map(|(l, _)| *l).collect();
        self.receiver_rows.insert(
            tail,
            RKind {
                sort: Sort::Any,
                lacks,
            },
        );
        let tail = self.types.row_var(tail);
        let whole = match open {
            Some((record, rho)) => {
                let mut cr = cr.clone();
                cr.insert(rho, self.types.row_of(added.clone(), tail));
                let record = self.types.record(record);
                self.types.ap(&cs, &cr, record)
            }
            None => {
                let mut all = held.clone();
                all.extend(added.clone());
                let row = self.types.row_of(all, tail);
                self.types.record(row)
            }
        };
        let body = self.types.close(whole, KNOT, 0);
        let receiver = self.types.mu(body);
        if let Some((_, rho)) = open {
            let knot = self.types.var(KNOT);
            let added: Vec<(Label, Id)> = added
                .into_iter()
                .map(|(l, t)| (l, self.types.replace(t, knot, receiver)))
                .collect();
            cr.insert(rho, self.types.row_of(added, tail));
        }

        let at = self.types.ap(&cs, &cr, scheme.body);
        let Some(mut row) = self.types.as_record(at) else {
            return Ok(None);
        };
        for entry in &entries {
            if self.types.entry_type(row, entry.label).is_none() {
                let t = match entry.method {
                    Some((self_ty, rest)) => {
                        let rest = self_written(self.types, rest, self_ty, receiver);
                        self.types.arrow(receiver, rest)
                    }
                    None => entry.ty,
                };
                row = self.types.ext(entry.label, t, row);
            }
        }
        let ty = self.types.record(row);
        if !self.writes_object(ty) {
            return Ok(None);
        }
        Ok(Some(Extension {
            base,
            base_type,
            cs,
            cr,
            entries,
            receiver,
            ty,
        }))
    }

    /// A call typed arguments first, so the callee is instantiated at what they are rather
    /// than at what the checker says of them.
    pub(super) fn call_from_arguments(
        &mut self,
        d: &Denv,
        f: &Core,
        a: &Core,
        want: Option<Id>,
    ) -> R<Out> {
        let (callee, arguments) = spine(f, a);
        // The applications under this one, whose nodes the flattening passes over.
        let mut applications = Vec::new();
        let mut under = f;
        while let Core::App(f, _) = unnoded(under) {
            applications.push(under);
            under = f;
        }
        let mut typed = Vec::new();
        for argument in &arguments {
            typed.push(self.go(d, argument, None)?);
        }
        // A method's receiver is instantiated after its method: its type says nothing that the
        // rest of the call does not.
        let receives = match (unnoded(callee), unnoded(arguments[0])) {
            (Core::Proj(base, _), Core::Var(receiver)) => {
                matches!(unnoded(base), Core::Var(base) if base == receiver)
            }
            _ => false,
        };
        let expected = want.map(|want| {
            typed
                .iter()
                .enumerate()
                .rev()
                .fold(want, |t, (i, (_, _, a))| {
                    let a = if receives && i == 0 { UNIT } else { *a };
                    self.types.arrow(a, t)
                })
        });
        let mut out = self.go(d, unnoded(callee), expected)?;
        self.same_data_at(callee, out.2)?;
        for (argument, typed) in arguments.into_iter().zip(typed) {
            let (fe, fd, ft) = self.unfolded(out);
            let Node::Arrow(t1, t2) = *self.types.node(ft) else {
                return internal("the callee is not a function");
            };
            let mut given = self.fit(typed, Some(t1));
            if !convertible(self.types, given.2, t1) && matches!(unnoded(argument), Core::Var(_)) {
                let again = self.go(d, unnoded(argument), Some(t1))?;
                self.same_data_at(argument, again.2)?;
                given = self.fit(again, Some(t1));
            }
            let (ae, ad, _) = given;
            out = (Exp::App(bx(fe), bx(ae)), Deriv::App(bx(fd), bx(ad)), t2);
            if let Some(application) = applications.pop() {
                self.same_data_at(application, out.2)?;
            }
        }
        Ok(out)
    }

    /// What the value of a `let` should be when its body calls a method on it: a record whose
    /// method takes what that call passes. `value` is a method call's receiver, and the method's
    /// result takes its variables from this.
    pub(super) fn called_on(&mut self, d: &Denv, body: &Core) -> R<Option<Id>> {
        let Core::App(f, a) = unnoded(body) else {
            return Ok(None);
        };
        let (callee, arguments) = spine(f, a);
        let Core::Proj(base, label) = unnoded(callee) else {
            return Ok(None);
        };
        let receiver = |core: &Core| matches!(unnoded(core), Core::Var(0));
        if !receiver(base) || !receiver(arguments[0]) || arguments.len() < 2 {
            return Ok(None);
        }
        let mut passed = Vec::new();
        for argument in &arguments[1..] {
            if !matches!(unnoded(argument), Core::Var(i) if *i > 0) {
                return Ok(None);
            }
            self.enter(Scheme::mono(UNIT));
            let typed = self.go(d, argument, None);
            self.leave();
            passed.push(typed?.2);
        }
        if self.writing.reach == Reach::Replaced && !passed.iter().all(|t| self.writes_object(*t)) {
            return Ok(None);
        }
        let method = passed
            .into_iter()
            .rev()
            .fold(UNIT, |t, a| self.types.arrow(a, t));
        let method = self.types.arrow(UNIT, method);
        let row = self.types.ext(*label as Label, method, EMPTY);
        Ok(Some(self.types.record(row)))
    }

    /// The derivation of `extension`, each method typed with `self` at the receiver.
    pub(super) fn extend(&mut self, d: &Denv, extension: Extension) -> R<Out> {
        let Extension {
            base,
            base_type,
            cs,
            cr,
            entries,
            receiver,
            ..
        } = extension;
        let Some(at) = self.scope.len().checked_sub(base as usize + 1) else {
            return internal("a variable has no binder");
        };
        let t = self.types.ap(&cs, &cr, self.scope[at].body);
        if let Some(base_type) = base_type {
            self.same_data(t, base_type)?;
        }
        let deriv = Deriv::Var {
            cs: cs.into_iter().collect(),
            cr: cr.into_iter().collect(),
        };
        let mut out = (Exp::Bvar(base), deriv, t);
        for entry in entries {
            let outer = self.rewrites.len();
            for (a, t) in entry.said {
                let from = self.types.var(a);
                self.rewrites.push((from, t));
            }
            // A method that replaces one takes what the base's takes.
            let inherited = match self.types.as_record(out.2) {
                Some(row) if self.writing.reach == Reach::Replaced => self
                    .types
                    .entry_type(row, entry.label)
                    .and_then(|t| parameter(self.types, t)),
                _ => None,
            };
            let receiver = inherited.unwrap_or(receiver);
            let want = entry.method.map(|(self_ty, rest)| {
                if names_itself(self.types, self_ty) {
                    self.rewrites.push((self_ty, receiver));
                }
                let rest = self_written(self.types, rest, self_ty, receiver);
                self.types.arrow(receiver, rest)
            });
            let spread = self.spread_onto(d, out, entry.label, entry.value, want);
            self.rewrites.truncate(outer);
            out = spread?;
        }
        Ok(out)
    }
}

/// The type a method of type `t` takes.
fn parameter(types: &mut Types, t: Id) -> Option<Id> {
    let t = types.unrolled(t);
    match *types.node(t) {
        Node::Arrow(param, _) => Some(param),
        _ => None,
    }
}

/// Whether a `self` of this type says where else it occurs, which one a method reads nothing of
/// does not.
fn names_itself(types: &Types, self_ty: Id) -> bool {
    matches!(
        types.node(self_ty),
        Node::Var(_) | Node::Record(_) | Node::Mu(_)
    )
}

/// `rest` with each mention of the method's own `self` type written `to`.
fn self_written(types: &mut Types, rest: Id, self_ty: Id, to: Id) -> Id {
    if names_itself(types, self_ty) {
        types.replace(rest, self_ty, to)
    } else {
        rest
    }
}

/// The function a call applies, and its arguments, first to last.
fn spine<'c>(f: &'c Core, a: &'c Core) -> (&'c Core, Vec<&'c Core>) {
    let mut callee = f;
    let mut arguments = vec![a];
    while let Core::App(f, a) = unnoded(callee) {
        callee = f;
        arguments.push(a);
    }
    arguments.reverse();
    (callee, arguments)
}

fn base_node(value: &Core) -> Option<ExprId> {
    match value {
        Core::Node(meta, inner) => match &**inner {
            Core::Var(_) => meta.id,
            _ => base_node(inner),
        },
        Core::Spread(base, ..) => base_node(base),
        _ => None,
    }
}
