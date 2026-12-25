//! An object built by spreading onto a bound object. Each method the spread adds takes a `self`
//! of one closed recursive type over the whole object, with its own copy of the methods'
//! variables. The type ends in a row variable, which the next spread fills with its own methods.

use super::*;

/// The first of the variables made for receivers, past every variable of the checker's.
pub(super) const FIRST_RECEIVER_VAR: Atom = 1 << 30;

/// The most nodes the type of an object may have. Each spread writes the receiver's type into
/// the row variable at every place it occurs, so a chain of them grows with each link.
const LARGEST_OBJECT: usize = 20_000;

/// The bound for [`Reach::Replaced`], on an object's type and on each argument a call says the
/// receiver takes. It is smaller because verifying some programs with types near
/// [`LARGEST_OBJECT`] takes tens of seconds.
const LARGEST_REPLACED_OBJECT: usize = 4_000;

/// [`LARGEST_REPLACED_OBJECT`] for the last writing of all, which only a program nothing else
/// certifies reaches, and whose certificate is weighed before it is verified.
const LARGEST_LAST_OBJECT: usize = 40_000;

/// Stands for the receiver's type while it is being built.
const KNOT: Atom = FIRST_TAIL_VAR - 1;

struct Entry<'c> {
    label: Label,
    value: &'c Core,
    /// The method's own type, `self` first, when the field is one.
    method: Option<(CTyp, CTyp)>,
    /// What the object's fields say of the variables of the method's type.
    said: TypeMap,
    ty: CTyp,
}

pub(super) struct Extension<'c> {
    base: u32,
    /// The base's type as the checker gave it.
    base_type: Option<CTyp>,
    cs: TypeMap,
    cr: RowMap,
    entries: Vec<Entry<'c>>,
    receiver: CTyp,
    /// The type of the whole object.
    pub(super) ty: CTyp,
}

/// The variable `value` spreads onto, and the fields it adds, first to last.
fn spread_chain(value: &Core) -> Option<(u32, Vec<(Label, &Core)>)> {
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

/// `row` without its entries, and what it ends in.
fn entries_of(row: &CRow) -> (Vec<(Label, CTyp)>, CRow) {
    let mut entries = Vec::new();
    let mut at = row;
    while let CRow::Ext(l, t, rest) = at {
        entries.push((*l, (**t).clone()));
        at = rest;
    }
    (entries, at.clone())
}

fn row_of(entries: Vec<(Label, CTyp)>, tail: CRow) -> CRow {
    entries
        .into_iter()
        .rev()
        .fold(tail, |rest, (l, t)| CRow::ext(l, t, rest))
}

/// The record a method of `body` takes, when it ends in a variable of `rq`: what a spread onto
/// this object may add to.
fn open_receiver(body: &CRow, rq: &BTreeSet<Atom>) -> Option<(CRow, Atom)> {
    entries_of(body).0.iter().find_map(|(label, t)| {
        let CTyp::Arrow(param, _) = unrolled(t)? else {
            return None;
        };
        let CTyp::Record(row) = unrolled(&param)? else {
            return None;
        };
        match entries_of(&row) {
            (entries, CRow::Var(tail))
                if rq.contains(&tail) && entries.iter().any(|(l, _)| l == label) =>
            {
                Some(((*row).clone(), tail))
            }
            _ => None,
        }
    })
}

/// The variable a record type ends in.
fn row_tail(t: &CTyp) -> Option<Atom> {
    let CTyp::Record(row) = t else { return None };
    let mut at = &**row;
    loop {
        match at {
            CRow::Ext(_, _, rest) | CRow::Maybe(_, _, _, rest) => at = rest,
            CRow::Var(v) => return Some(*v),
            CRow::Empty => return None,
        }
    }
}

/// `t` with every `from` written `to`. A record that ends in `from`'s row variable is what a
/// method made of `self`, and is written `to` as well.
pub(super) fn replace(t: &CTyp, from: &CTyp, to: &CTyp) -> CTyp {
    if t == from || row_tail(t).is_some_and(|v| row_tail(from) == Some(v)) {
        return to.clone();
    }
    match t {
        CTyp::Arrow(a, b) => CTyp::arrow(replace(a, from, to), replace(b, from, to)),
        CTyp::Record(row) => CTyp::record(replace_row(row, from, to)),
        CTyp::Mu(body) => CTyp::mu(replace(body, from, to)),
        CTyp::Grp(w, spine) => CTyp::grp(w, replace(spine, from, to)),
        _ => t.clone(),
    }
}

fn replace_row(row: &CRow, from: &CTyp, to: &CTyp) -> CRow {
    match row {
        CRow::Ext(l, t, rest) => CRow::ext(*l, replace(t, from, to), replace_row(rest, from, to)),
        CRow::Maybe(l, p, t, rest) => CRow::maybe(
            *l,
            replace(p, from, to),
            replace(t, from, to),
            replace_row(rest, from, to),
        ),
        CRow::Empty | CRow::Var(_) => row.clone(),
    }
}

fn records_ending_in(t: &CTyp, tail: Atom) -> Vec<CTyp> {
    if row_tail(t) == Some(tail) {
        return vec![t.clone()];
    }
    match t {
        CTyp::Arrow(a, b) => {
            let mut found = records_ending_in(a, tail);
            found.extend(records_ending_in(b, tail));
            found
        }
        CTyp::Mu(body) => records_ending_in(body, tail),
        _ => Vec::new(),
    }
}

pub(super) fn is_receiver_var(a: Atom) -> bool {
    (FIRST_RECEIVER_VAR..FIRST_TAIL_VAR).contains(&a)
}

/// What is left of `budget` after a node for each part of `t`, or `None` when it runs out.
fn nodes_left(t: &CTyp, budget: usize) -> Option<usize> {
    let budget = budget.checked_sub(1)?;
    match t {
        CTyp::Arrow(a, b) => nodes_left(b, nodes_left(a, budget)?),
        CTyp::Mu(body) => nodes_left(body, budget),
        CTyp::Grp(_, spine) => nodes_left(spine, budget),
        CTyp::Record(row) => {
            let mut left = budget;
            let mut at = &**row;
            loop {
                match at {
                    CRow::Ext(_, t, rest) => (left, at) = (nodes_left(t, left)?, rest),
                    CRow::Maybe(_, p, t, rest) => {
                        (left, at) = (nodes_left(t, nodes_left(p, left)?)?, rest);
                    }
                    CRow::Empty | CRow::Var(_) => return Some(left),
                }
            }
        }
        _ => Some(budget),
    }
}

/// `t` with the variable `a` bound `depth` binders out.
pub(super) fn close(t: &CTyp, a: Atom, depth: u32) -> CTyp {
    match t {
        CTyp::Var(v) if *v == a => CTyp::Bvar(depth),
        CTyp::Arrow(p, r) => CTyp::arrow(close(p, a, depth), close(r, a, depth)),
        CTyp::Record(row) => CTyp::record(close_row(row, a, depth)),
        CTyp::Mu(body) => CTyp::mu(close(body, a, depth + 1)),
        CTyp::Grp(w, spine) => CTyp::grp(w, close(spine, a, depth)),
        _ => t.clone(),
    }
}

fn close_row(row: &CRow, a: Atom, depth: u32) -> CRow {
    match row {
        CRow::Ext(l, t, rest) => CRow::ext(*l, close(t, a, depth), close_row(rest, a, depth)),
        CRow::Maybe(l, p, t, rest) => CRow::maybe(
            *l,
            close(p, a, depth),
            close(t, a, depth),
            close_row(rest, a, depth),
        ),
        CRow::Empty | CRow::Var(_) => row.clone(),
    }
}

impl Exporter<'_> {
    /// Whether `t` is small enough to be written.
    fn writes_object(&self, t: &CTyp) -> bool {
        let largest = match self.writing.reach {
            Reach::Replaced if self.writing.large => LARGEST_LAST_OBJECT,
            Reach::Replaced => LARGEST_REPLACED_OBJECT,
            _ => LARGEST_OBJECT,
        };
        let fits = nodes_left(t, largest).is_some();
        if !fits {
            self.too_large.set(true);
        }
        fits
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
    pub(super) fn copies(&mut self, t: &CTyp) -> (TypeMap, RowMap) {
        let (mut vt, mut vr) = (BTreeSet::new(), BTreeSet::new());
        cx::ftv_typ(t, &mut vt);
        cx::frv_typ(t, &mut vr);
        vt.retain(|a| *a != KNOT && *a != widen::SELF && !self.scope_free_t.contains_key(a));
        vr.retain(|r| !self.scope_free_r.contains_key(r));
        let cs = vt
            .into_iter()
            .map(|a| (a, CTyp::Var(self.copy_type_var(a))))
            .collect();
        let cr = vr
            .into_iter()
            .map(|r| (r, CRow::Var(self.copy_row_var(r))))
            .collect();
        (cs, cr)
    }

    /// What `held`, the object's fields, make of the variables of a method that takes
    /// `receiver` and gives `rest`: a `self` it reads, or makes a record of, has their types.
    fn said_by(&mut self, receiver: &CTyp, rest: &CTyp, held: &[(Label, CTyp)]) -> TypeMap {
        let mut free = BTreeSet::new();
        cx::ftv_typ(receiver, &mut free);
        cx::ftv_typ(rest, &mut free);
        free.retain(|a| !self.scope_free_t.contains_key(a));
        let object = CTyp::record(row_of(held.to_vec(), CRow::Empty));
        let mut m = Matcher {
            tq: &free,
            rq: &BTreeSet::new(),
            cs: TypeMap::new(),
            cr: RowMap::new(),
            seen: Vec::new(),
        };
        m.typ(receiver, &object);
        if let Some(tail) = row_tail(receiver) {
            for record in records_ending_in(rest, tail) {
                m.typ(&record, &object);
            }
        }
        m.cs.retain(|a, t| *t != CTyp::Var(*a));
        self.quantified.extend(free.iter().copied());
        cx::frv_typ(receiver, &mut self.quantified);
        cx::frv_typ(rest, &mut self.quantified);
        m.cs
    }

    /// How the base of `value` is instantiated: as its node says, and where that says nothing
    /// of a variable of `receiver`, at a copy the new object can generalize.
    fn base_instance(
        &mut self,
        scheme: &CScheme,
        value: &Core,
        receiver: Option<&CRow>,
    ) -> R<(Option<CTyp>, TypeMap, RowMap)> {
        let want = match base_node(value) {
            Some(id) => self.node_typ(id)?,
            None => None,
        };
        let mut m = Matcher {
            tq: &scheme.tq,
            rq: &scheme.rq,
            cs: TypeMap::new(),
            cr: RowMap::new(),
            seen: Vec::new(),
        };
        if let Some(want) = &want {
            m.typ(&scheme.body, want);
        }
        let (mut cs, mut cr) = (m.cs, m.cr);
        let (mut received_t, mut received_r) = (BTreeSet::new(), BTreeSet::new());
        if let Some(record) = receiver {
            let record = CTyp::record(record.clone());
            cx::ftv_typ(&record, &mut received_t);
            cx::frv_typ(&record, &mut received_r);
        }
        for &a in &scheme.tq {
            cs.entry(a).or_insert_with(|| {
                if received_t.contains(&a) {
                    CTyp::Var(self.copy_type_var(a))
                } else {
                    self.witness(scheme, a)
                }
            });
        }
        for &r in &scheme.rq {
            cr.entry(r).or_insert_with(|| {
                if received_r.contains(&r) {
                    CRow::Var(self.copy_row_var(r))
                } else {
                    CRow::Empty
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
        held: &[(Label, CTyp)],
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
            let method = match (is_method, unrolled(&ty)) {
                (false, _) => None,
                (true, Some(CTyp::Arrow(receiver, rest))) => {
                    if self.writing.reach != Reach::Replaced
                        && held.iter().any(|(l, _)| *l == label)
                    {
                        return Ok(None);
                    }
                    said = self.said_by(&receiver, &rest, held);
                    let at = |t| ap_typ(&said, &RowMap::new(), t);
                    Some((at(&receiver), at(&rest)))
                }
                (true, _) => return Ok(None),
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
        let scheme = self.scope[at].scheme.clone();
        let CTyp::Record(body) = &scheme.body else {
            return Ok(None);
        };
        let open = open_receiver(body, &scheme.rq);
        let adds_method = fields.iter().any(|(_, f)| matches!(f, Core::Meth(_)));
        if open.is_none() && !adds_method {
            return Ok(None);
        }
        let receiver = open.as_ref().map(|(record, _)| record);
        let (base_type, cs, mut cr) = self.base_instance(&scheme, value, receiver)?;

        let base_row = match &open {
            Some((record, _)) => record.clone(),
            None => {
                let CTyp::Record(row) = ap_typ(&cs, &cr, &scheme.body) else {
                    return Ok(None);
                };
                (*row).clone()
            }
        };
        let (held, held_tail) = entries_of(&base_row);
        if open.is_none() && held_tail != CRow::Empty {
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
            let t = match &entry.method {
                Some((receiver, rest)) => {
                    let knot = CTyp::Var(KNOT);
                    let rest = self_written(rest, receiver, &knot);
                    let (ts, rs) = self.copies(&rest);
                    CTyp::arrow(knot, ap_typ(&ts, &rs, &rest))
                }
                None => entry.ty.clone(),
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
        let whole = match &open {
            Some((record, rho)) => {
                let mut cr = cr.clone();
                cr.insert(*rho, row_of(added.clone(), CRow::Var(tail)));
                ap_typ(&cs, &cr, &CTyp::record(record.clone()))
            }
            None => {
                let mut all = held.clone();
                all.extend(added.clone());
                CTyp::record(row_of(all, CRow::Var(tail)))
            }
        };
        let receiver = CTyp::mu(close(&whole, KNOT, 0));
        if let Some((_, rho)) = open {
            let knot = CTyp::Var(KNOT);
            let added = added
                .into_iter()
                .map(|(l, t)| (l, replace(&t, &knot, &receiver)))
                .collect();
            cr.insert(rho, row_of(added, CRow::Var(tail)));
        }

        let CTyp::Record(row) = ap_typ(&cs, &cr, &scheme.body) else {
            return Ok(None);
        };
        let mut row = (*row).clone();
        for entry in &entries {
            if entry_type(&row, entry.label).is_none() {
                let t = match &entry.method {
                    Some((self_ty, rest)) => {
                        CTyp::arrow(receiver.clone(), self_written(rest, self_ty, &receiver))
                    }
                    None => entry.ty.clone(),
                };
                row = CRow::ext(entry.label, t, row);
            }
        }
        let ty = CTyp::record(row);
        if !self.writes_object(&ty) {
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
        want: Option<&CTyp>,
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
                .fold(want.clone(), |t, (i, (_, _, a))| {
                    let a = if receives && i == 0 {
                        CTyp::Unit
                    } else {
                        a.clone()
                    };
                    CTyp::arrow(a, t)
                })
        });
        let mut out = self.go(d, unnoded(callee), expected.as_ref())?;
        self.same_data_at(callee, &out.2)?;
        for (argument, typed) in arguments.into_iter().zip(typed) {
            let (fe, fd, ft) = Self::unfolded(out);
            let CTyp::Arrow(t1, t2) = ft else {
                return internal("the callee is not a function");
            };
            let mut given = self.fit(typed, Some(&t1));
            if !convertible(&given.2, &t1) && matches!(unnoded(argument), Core::Var(_)) {
                let again = self.go(d, unnoded(argument), Some(&t1))?;
                self.same_data_at(argument, &again.2)?;
                given = self.fit(again, Some(&t1));
            }
            let (ae, ad, _) = given;
            out = (
                Exp::App(bx(fe), bx(ae)),
                Deriv::App(bx(fd), bx(ad)),
                (*t2).clone(),
            );
            if let Some(application) = applications.pop() {
                self.same_data_at(application, &out.2)?;
            }
        }
        Ok(out)
    }

    /// What the value of a `let` should be when its body calls a method on it: a record whose
    /// method takes what that call passes. `value` is a method call's receiver, and the method's
    /// result takes its variables from this.
    pub(super) fn called_on(&mut self, d: &Denv, body: &Core) -> R<Option<CTyp>> {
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
            self.enter(CScheme::mono(CTyp::Unit));
            let typed = self.go(d, argument, None);
            self.leave();
            passed.push(typed?.2);
        }
        if self.writing.reach == Reach::Replaced && !passed.iter().all(|t| self.writes_object(t)) {
            return Ok(None);
        }
        let method = passed
            .into_iter()
            .rev()
            .fold(CTyp::Unit, |t, a| CTyp::arrow(a, t));
        Ok(Some(CTyp::record(CRow::ext(
            *label as Label,
            CTyp::arrow(CTyp::Unit, method),
            CRow::Empty,
        ))))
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
        let t = ap_typ(&cs, &cr, &self.scope[at].scheme.body);
        if let Some(base_type) = &base_type {
            self.same_data(&t, base_type)?;
        }
        let deriv = Deriv::Var {
            cs: cs.into_iter().collect(),
            cr: cr.into_iter().collect(),
        };
        let mut out = (Exp::Bvar(base), deriv, t);
        for entry in entries {
            let outer = self.rewrites.len();
            self.rewrites
                .extend(entry.said.into_iter().map(|(a, t)| (CTyp::Var(a), t)));
            // A method that replaces one takes what the base's takes.
            let inherited = match &out.2 {
                CTyp::Record(row) if self.writing.reach == Reach::Replaced => {
                    entry_type(row, entry.label).and_then(parameter)
                }
                _ => None,
            };
            let receiver = inherited.as_ref().unwrap_or(&receiver);
            let want = entry.method.as_ref().map(|(self_ty, rest)| {
                if matches!(self_ty, CTyp::Var(_) | CTyp::Record(_) | CTyp::Mu(_)) {
                    self.rewrites.push((self_ty.clone(), receiver.clone()));
                }
                CTyp::arrow(receiver.clone(), self_written(rest, self_ty, receiver))
            });
            let spread = self.spread_onto(d, out, entry.label, entry.value, want.as_ref());
            self.rewrites.truncate(outer);
            out = spread?;
        }
        Ok(out)
    }
}

/// The type a method of type `t` takes.
fn parameter(t: &CTyp) -> Option<CTyp> {
    match unrolled(t)? {
        CTyp::Arrow(param, _) => Some((*param).clone()),
        _ => None,
    }
}

/// `rest` with each mention of the method's own `self` type written `to`. A `self` the method
/// reads nothing of has a type that says nothing of where else it occurs.
fn self_written(rest: &CTyp, self_ty: &CTyp, to: &CTyp) -> CTyp {
    match self_ty {
        CTyp::Var(_) | CTyp::Record(_) | CTyp::Mu(_) => replace(rest, self_ty, to),
        _ => rest.clone(),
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
