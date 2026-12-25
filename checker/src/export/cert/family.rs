//! One recursive type for every object of the program.

use super::extend::spread_chain;
use super::tie::{Knot, Ties};
use super::*;
use std::collections::BTreeMap;

/// Objects are numbered from here, past every variable of the checker's, so that one can stand
/// for the row whose variables say which other fields the object has.
const FIRST_OBJECT: TypeVar = 1 << 30;
/// Each object's receiver has an entry for every label, so the certificate grows as labels times
/// objects. Past this product the writing is not tried, to keep certifying within a small part of
/// checking.
const MOST_ENTRIES: usize = 2048;
const NO_BINDER: TypeVar = TypeVar::MAX;
pub(super) const FIRST_PRESENCE_VAR: Atom = 1 << 29;

/// Each label of an object, with its type as the object that first wrote it has it, and whether
/// it is a method.
pub(super) struct Family {
    labels: BTreeMap<Label, (bool, Ty)>,
}

/// Each field written by a literal or a spread, and in `objects` how many of those there are.
fn written<'c>(core: &'c Core, out: &mut Vec<(Label, &'c Core)>, objects: &mut usize) {
    match core {
        Core::Rec(fields) => {
            *objects += 1;
            out.extend(fields.iter().map(|(l, f)| (*l as Label, f)));
        }
        Core::Spread(_, l, f) => {
            *objects += 1;
            out.push((*l as Label, f));
        }
        _ => {}
    }
    core.each_child(&mut |c| written(c, out, objects));
}

fn is_method(core: &Core) -> bool {
    match core {
        Core::Meth(_) => true,
        Core::Node(_, inner) => is_method(inner),
        _ => false,
    }
}

fn without_method(core: &Core) -> &Core {
    match core {
        Core::Meth(inner) => inner,
        Core::Node(_, inner) if is_method(inner) => without_method(inner),
        _ => core,
    }
}

/// The row of the record `ty` is, under any binders.
fn record_row(ty: &Ty) -> Option<&Row> {
    match ty {
        Ty::Record(row) => Some(row),
        Ty::Rec(_, body) => record_row(body),
        _ => None,
    }
}

fn is_variable(core: &Core) -> bool {
    match core {
        Core::Var(_) => true,
        Core::Node(_, inner) => is_variable(inner),
        _ => false,
    }
}

/// Whether two records have the same labels, whatever their rows end in.
fn same_but_tails(a: &Ty, b: &Ty) -> bool {
    fn labels(ty: &Ty) -> Option<Vec<&str>> {
        let mut row = record_row(ty)?;
        let mut out = Vec::new();
        while let Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } = row {
            out.push(label.as_str());
            row = rest;
        }
        out.sort_unstable();
        Some(out)
    }
    match (labels(a), labels(b)) {
        (Some(a), Some(b)) => a == b,
        _ => a == b,
    }
}

/// The labels a record lists, each with its presence variable if it has one.
type Listed = BTreeMap<Label, Option<TypeVar>>;

/// An object to write: a literal with methods, or a spread.
pub(super) struct Object<'c> {
    value: &'c Core,
    base: Option<u32>,
    fields: Vec<(Label, &'c Core)>,
    receiver: Id,
    listed: Listed,
    key: TypeVar,
    pub(super) ty: Id,
}

impl Family {
    pub(super) fn of(typed: &Typed, core: &Core) -> Option<Family> {
        let mut fields = Vec::new();
        let mut objects = 0;
        written(core, &mut fields, &mut objects);
        let mut labels: BTreeMap<Label, (bool, Ty)> = BTreeMap::new();
        for (label, value) in fields {
            let method = is_method(value);
            let ty = typed.node_types.get(&node_id(without_method(value))?)?;
            let known = labels.entry(label).or_insert_with(|| (method, ty.clone()));
            if known.0 != method {
                return None;
            }
        }
        let small = labels.len() * objects <= MOST_ENTRIES;
        (small && labels.values().any(|l| l.0)).then_some(Family { labels })
    }
}

impl Exporter<'_> {
    fn label_of(&mut self, name: &str) -> Option<(Label, bool, Ty)> {
        let family = self.family?;
        let label = self.label(name);
        let (method, ty) = family.labels.get(&label)?;
        Some((label, *method, ty.clone()))
    }

    /// Whether `ty` is a record with a method of the program's objects.
    pub(super) fn is_object(&mut self, ty: &Ty) -> bool {
        let Some(mut row) = record_row(ty) else {
            return false;
        };
        while let Row::Extend {
            label, field, rest, ..
        } = row
        {
            if matches!(&**field, Ty::Func(..)) && self.label_of(label).is_some_and(|l| l.1) {
                return true;
            }
            row = rest;
        }
        false
    }

    /// What `ty`, a label's type, is as an entry of the family's type: a method takes the
    /// family's type, and every object in it is that type.
    fn signature(&mut self, method: bool, ty: &Ty) -> R<Id> {
        let outer = self.itself.take();
        let signature = match (method, ty) {
            (true, Ty::Func(params, ret)) if !params.is_empty() => {
                self.method_signature(&params[0], &params[1..], ret)
            }
            (true, _) => internal("a method with no function type"),
            (false, ty) => {
                self.itself = Some(None);
                self.translate(ty)
            }
        };
        self.itself = outer;
        signature
    }

    /// The family's entry for `label`: what the checker's type of each object's field is
    /// compared with.
    fn table_signature(&mut self, label: Label) -> R<Id> {
        if let Some(&signature) = self.table.get(&label) {
            return Ok(signature);
        }
        let Some((method, first)) = self.family.and_then(|f| f.labels.get(&label)) else {
            return internal("an object has a label no other has");
        };
        let outer = std::mem::replace(&mut self.writing_table, true);
        let signature = self.signature(*method, first);
        self.writing_table = outer;
        let signature = signature?;
        self.table.insert(label, signature);
        Ok(signature)
    }

    fn method_signature(&mut self, own: &Ty, operands: &[Ty], result: &Ty) -> R<Id> {
        self.itself = Some(Some(own.clone()));
        let mut t = self.translate(result)?;
        if operands.is_empty() {
            let itself = self.types.bvar(0);
            return Ok(self.types.arrow(itself, t));
        }
        self.itself = Some(None);
        for operand in operands.iter().rev() {
            let data = matches!(operand, Ty::Record(_) | Ty::Rec(..));
            let p = if data {
                self.check_nested(operand)?;
                self.types.bvar(0)
            } else {
                self.translate(operand)?
            };
            t = self.types.arrow(p, t);
        }
        let itself = self.types.bvar(0);
        Ok(self.types.arrow(itself, t))
    }

    fn family_var(&mut self, key: TypeVar, label: Label) -> Atom {
        let next = FIRST_PRESENCE_VAR + self.presences.len() as Atom;
        let a = *self.presences.entry((key, label)).or_insert(next);
        self.tail_vars.insert(a, key);
        a
    }

    /// Whether the checker's type `ty` of the method `label` is the family's.
    fn is_family_method(&mut self, ty: &Ty, label: Label) -> R<bool> {
        if !matches!(
            self.family.and_then(|f| f.labels.get(&label)),
            Some((true, _))
        ) {
            return Ok(false);
        }
        let table = self.table_signature(label)?;
        if self.signature(true, ty)? == table {
            return Ok(true);
        }
        // A use of the method may type what it hands back as the fields it reads of it.
        match ty {
            Ty::Func(params, ret)
                if !params.is_empty() && record_row(ret).is_some() && self.hands_back(table) =>
            {
                self.check_nested(ret)?;
                let whole = Ty::Func(params.clone(), Arc::new(params[0].clone()));
                Ok(self.signature(true, &whole)? == table)
            }
            _ => Ok(false),
        }
    }

    /// Whether a method of the type `signature` gives the object itself.
    fn hands_back(&mut self, mut signature: Id) -> bool {
        while let Node::Arrow(_, rest) = *self.types.node(signature) {
            signature = rest;
        }
        signature == self.types.bvar(0)
    }

    /// Whether `a` says which other fields an object has, which its `let` generalizes.
    pub(super) fn is_object_presence(&self, a: Atom) -> bool {
        self.tail_vars.get(&a).is_some_and(|q| *q >= FIRST_OBJECT)
    }

    fn presence(&mut self, tail: TypeVar, label: Label) -> Id {
        let a = self.family_var(tail, label);
        if self.grounded(a) {
            BOOL
        } else {
            self.types.var(a)
        }
    }

    /// The family's type where a `self` has the type `receiver`: the entries its row lists are
    /// there, and each other is absent or, in an open row, there by a variable.
    pub(super) fn family_type(&mut self, receiver: &Ty) -> R<Id> {
        if self.family.is_none() {
            return internal("no family");
        };
        let (listed, tail) = self.listed_fields(receiver)?;
        self.receiver(&listed, tail)
    }

    /// The labels the record `ty` lists, each with its presence, and the variable its row ends
    /// in. Fails unless every listed field has the family's type for its label.
    fn listed_fields(&mut self, ty: &Ty) -> R<(Listed, Option<TypeVar>)> {
        let unused;
        let mut row = match ty {
            Ty::Var(v) => {
                unused = Row::Var(*v);
                &unused
            }
            ty => match record_row(ty) {
                Some(row) => row,
                None => return internal("a receiver that is not a record"),
            },
        };
        let mut listed = BTreeMap::new();
        let tail = loop {
            let (name, field, pres, rest) = match row {
                Row::Empty => break None,
                Row::Var(q) => break Some(*q),
                Row::Extend {
                    label, field, rest, ..
                } => (label, field, None, rest),
                Row::Maybe {
                    label,
                    pres,
                    field,
                    rest,
                    ..
                } => (label, field, Some(*pres), rest),
            };
            let Some((label, method, _)) = self.label_of(name) else {
                return internal("a receiver has a label no object has");
            };
            let same = match method {
                true => self.is_family_method(field, label)?,
                false => self.signature(method, field)? == self.table_signature(label)?,
            };
            if !same {
                return internal("a receiver's type is not the family's");
            }
            listed.entry(label).or_insert(pres);
            if method {
                self.read_of_result(field, label, &mut listed)?;
            }
            row = rest;
        };
        Ok((listed, tail))
    }

    /// Lists as there each field read of what `method` hands back, when that is the object.
    fn read_of_result(&mut self, method: &Ty, label: Label, listed: &mut Listed) -> R<()> {
        let table = self.table_signature(label)?;
        let Ty::Func(_, result) = method else {
            return Ok(());
        };
        if !self.hands_back(table) {
            return Ok(());
        }
        let mut row = record_row(result);
        while let Some(Row::Extend { label, rest, .. }) = row {
            let label = self.label(label);
            listed.insert(label, None);
            row = Some(rest);
        }
        Ok(())
    }

    /// The family's type with the entries of `listed`, each other absent or there by a variable
    /// of `tail`.
    fn receiver(&mut self, listed: &Listed, tail: Option<TypeVar>) -> R<Id> {
        let Some(family) = self.family else {
            return internal("no family");
        };
        let mut entries = Vec::new();
        for &label in family.labels.keys() {
            let t = self.table_signature(label)?;
            let presence = match listed.get(&label) {
                Some(None) => None,
                Some(Some(pres)) => Some(self.presence(*pres, label)),
                None => Some(match tail {
                    Some(q) => self.presence(q, label),
                    None => BOOL,
                }),
            };
            entries.push((label, presence, t));
        }
        let mut whole = EMPTY;
        for (label, presence, t) in entries.into_iter().rev() {
            whole = self.types.entry(label, presence, t, whole);
        }
        let record = self.types.record(whole);
        Ok(self.types.mu(record))
    }

    /// The object `value` writes: a literal with methods, or a spread onto a variable bound to
    /// a record. Every method takes one receiver, which has the object's fields, those a `self`
    /// of its methods reads, and by a variable any other.
    pub(super) fn object<'c>(&mut self, value: &'c Core, named: bool) -> R<Option<Object<'c>>> {
        let Some(family) = self.family else {
            return Ok(None);
        };
        let (base, fields) = match unnoded(value) {
            Core::Rec(fields) if fields.iter().any(|(_, f)| is_method(f)) => {
                (None, fields.iter().map(|(l, f)| (*l as Label, f)).collect())
            }
            Core::Spread(..) => match spread_chain(value) {
                Some((at, fields)) => (Some(at), fields),
                None => return Ok(None),
            },
            Core::Var(at) if named => (Some(*at as u32), Vec::new()),
            _ => return Ok(None),
        };
        let alias = fields.is_empty();
        let mut present = BTreeMap::new();
        let mut reads = BTreeMap::new();
        if let Some(at) = base {
            let Some(at) = self.scope.len().checked_sub(at as usize + 1) else {
                return internal("a variable has no binder");
            };
            let scheme = Rc::clone(&self.scope[at]);
            let Some(row) = self.types.as_record(scheme.body) else {
                return Ok(None);
            };
            let entries = self.types.entries(row);
            if entries.tail != EMPTY || entries.entries.iter().any(|e| e.1.is_some()) {
                return Ok(None);
            }
            for (label, _, t) in entries.entries {
                if !family.labels.contains_key(&label) {
                    return Ok(None);
                }
                present.insert(label, None);
                self.read_by(t, &mut reads);
            }
        }
        if !fields.iter().any(|(_, f)| is_method(f))
            && reads.is_empty()
            && !(alias && self.has_method_field(&present))
        {
            return Ok(None);
        }
        for (label, field) in &fields {
            present.insert(*label, None);
            if is_method(field) {
                self.read_by_value(field, &mut reads);
            }
        }
        let key = FIRST_OBJECT + self.objects_written;
        self.objects_written += 1;
        let mut listed = present.clone();
        listed.extend(reads);
        let receiver = self.receiver(&listed, Some(key))?;
        let mut entries = Vec::new();
        for &label in present.keys() {
            let Some((method, _)) = family.labels.get(&label) else {
                return Ok(None);
            };
            let signature = self.table_signature(label)?;
            let t = match method {
                true => self.types.opened(signature, receiver),
                false => signature,
            };
            entries.push((label, t));
        }
        let row = self.types.row_of(entries, EMPTY);
        Ok(Some(Object {
            value,
            base,
            fields,
            receiver,
            listed,
            key,
            ty: self.types.record(row),
        }))
    }

    fn has_method_field(&self, present: &Listed) -> bool {
        let family = self.family;
        present
            .keys()
            .any(|l| family.is_some_and(|f| f.labels.get(l).is_some_and(|l| l.0)))
    }

    /// The labels the receiver of the method type `t` surely has.
    fn read_by(&mut self, t: Id, reads: &mut Listed) {
        let t = self.types.unrolled(t);
        let Node::Arrow(receiver, _) = *self.types.node(t) else {
            return;
        };
        let receiver = self.types.unrolled(receiver);
        let Some(row) = self.types.as_record(receiver) else {
            return;
        };
        for (label, presence, _) in self.types.entries(row).entries {
            if presence.is_none() {
                reads.insert(label, None);
            }
        }
    }

    fn read_by_value(&mut self, value: &Core, reads: &mut Listed) {
        let typed = self.typed;
        let ty = node_id(without_method(value)).and_then(|id| typed.node_types.get(&id));
        let Some(Ty::Func(params, _)) = ty else {
            return;
        };
        let mut row = params.first().and_then(record_row);
        while let Some(Row::Extend { label, rest, .. }) = row {
            let label = self.label(label);
            reads.insert(label, None);
            row = Some(rest);
        }
    }

    /// The derivation of `object`.
    pub(super) fn write_object(&mut self, d: &Denv, object: Object) -> R<Out> {
        let mut out = match object.base {
            Some(at) => Some(self.instance_of_base(at, &object)?),
            None => None,
        };
        let base = out.as_ref().map(|out| out.2);
        let Some(family) = self.family else {
            return internal("no family");
        };
        let mut exps = Vec::new();
        let mut derivs = Vec::new();
        let mut methods = 0;
        for (label, value) in &object.fields {
            let Some((method, _)) = family.labels.get(label) else {
                return internal("an object has a label no other has");
            };
            let signature = self.table_signature(*label)?;
            let want = match method {
                true => self.types.opened(signature, object.receiver),
                false => signature,
            };
            let outer = self.rewrites.len();
            let mut value: &Core = value;
            if *method {
                self.method_as_checked(value, *label)?;
                self.rewrite_operands(value, want, object.receiver)?;
                value = unnoded(without_method(value));
            }
            let written = match out.take() {
                Some(base) => {
                    out = Some(self.spread_onto(d, base, *label, value, Some(want))?);
                    None
                }
                None => Some(self.go(d, value, Some(want))?),
            };
            self.rewrites.truncate(outer);
            if let Some((ve, vd, vt)) = written {
                if vt != want {
                    return internal("a field is not the family's type");
                }
                methods += usize::from(*method);
                exps.push(Field {
                    label: *label,
                    value: ve,
                    method: *method,
                });
                derivs.push(vd);
            }
        }
        if let Some(out) = out {
            self.check_object_nodes(object.value, out.2, base)?;
            return Ok(out);
        }
        let labelled: Vec<Label> = object.fields.iter().map(|f| f.0).collect();
        let whole = self.types.unrolled(object.receiver);
        let Some(row) = self.types.as_record(whole) else {
            return internal("the receiver is not a record");
        };
        let rt = self
            .types
            .entries(row)
            .entries
            .into_iter()
            .filter(|e| !labelled.contains(&e.0))
            .rev()
            .fold(EMPTY, |rest, (l, p, t)| self.types.entry(l, p, t, rest));
        let labelled: Vec<(Label, Id)> = self
            .types
            .entries(self.types.as_record(object.ty).unwrap_or(EMPTY))
            .entries
            .into_iter()
            .map(|(l, _, t)| (l, t))
            .collect();
        let order: Vec<(Label, Id)> = object
            .fields
            .iter()
            .filter_map(|(l, _)| labelled.iter().find(|e| e.0 == *l).copied())
            .collect();
        let row = self.types.row_of(order, EMPTY);
        let ty = self.types.record(row);
        self.check_object_nodes(object.value, ty, None)?;
        let deriv = Deriv::Obj {
            rt,
            fuel: vec![1; methods],
            fields: derivs,
        };
        Ok((Exp::Rec(exps), deriv, ty))
    }

    /// The variable `at` at the instance whose methods take `object`'s receiver.
    fn instance_of_base(&mut self, at: u32, object: &Object) -> R<Out> {
        let Some(index) = self.scope.len().checked_sub(at as usize + 1) else {
            return internal("a variable has no binder");
        };
        let scheme = Rc::clone(&self.scope[index]);
        let presences: HashMap<Atom, (TypeVar, Label)> =
            self.presences.iter().map(|(&of, &a)| (a, of)).collect();
        let mut cs = TypeMap::new();
        for &a in &scheme.tq {
            let t = match presences.get(&a) {
                Some((_, label)) if object.listed.contains_key(label) => UNIT,
                Some(&(_, label)) => self.presence(object.key, label),
                None => witness(&scheme, a),
            };
            cs.insert(a, t);
        }
        let cr: RowMap = scheme.rq.iter().map(|&r| (r, EMPTY)).collect();
        let t = self.types.ap(&cs, &cr, scheme.body);
        let deriv = Deriv::Var {
            cs: cs.into_iter().collect(),
            cr: cr.into_iter().collect(),
        };
        Ok((Exp::Bvar(at), deriv, t))
    }

    /// Whether the checker's type at each node of the method `value` is the family's for its
    /// label.
    fn method_as_checked(&mut self, mut value: &Core, label: Label) -> R<()> {
        let typed = self.typed;
        loop {
            match value {
                Core::Meth(inner) => value = inner,
                Core::Node(meta, inner) => {
                    if let Some(ty) = meta.id.and_then(|id| typed.node_types.get(&id))
                        && !self.is_family_method(ty, label)?
                    {
                        return internal("a method's type is not the family's");
                    }
                    value = inner;
                }
                _ => return Ok(()),
            }
        }
    }

    /// Compares the checker's type at each node `core` was read from with the certificate's:
    /// `whole` for the object and each spread on the way to it, `base` for what is spread.
    fn check_object_nodes(&mut self, core: &Core, whole: Id, base: Option<Id>) -> R<()> {
        let typed = self.typed;
        match core {
            Core::Spread(from, ..) => self.check_object_nodes(from, whole, base),
            Core::Node(meta, inner) => {
                let got = match base {
                    Some(base) if is_variable(inner) => base,
                    _ => whole,
                };
                if let Some(id) = meta.id {
                    match typed.node_types.get(&id) {
                        Some(ty) if self.is_object(ty) => self.check_object(got, ty)?,
                        _ if self.node_typ(id)?.is_some_and(|node| node != got) => {
                            return internal("an object's node has another type");
                        }
                        _ => {}
                    }
                }
                self.check_object_nodes(inner, whole, base)
            }
            _ => Ok(()),
        }
    }

    /// Writes what the body of the method `value` says of its `self` and operands as the type
    /// `want` has there.
    fn rewrite_operands(&mut self, value: &Core, mut want: Id, receiver: Id) -> R<()> {
        let typed = self.typed;
        let ty = node_id(without_method(value)).and_then(|id| typed.node_types.get(&id));
        let Some(Ty::Func(params, _)) = ty else {
            return Ok(());
        };
        for (at, param) in params.iter().enumerate() {
            let Node::Arrow(given, rest) = *self.types.node(want) else {
                break;
            };
            want = rest;
            if at > 0 && record_row(param).is_none() {
                continue;
            }
            let given = if at == 0 { receiver } else { given };
            let mut written = vec![self.translate(param)?];
            if self.is_object(param) {
                written.push(self.family_type(param)?);
            }
            for written in written.into_iter().filter(|w| *w != given) {
                self.rewrites.push((written, given));
            }
        }
        Ok(())
    }

    /// Whether `got`, the type of an object, has each field the checker's type `want` of it
    /// lists, at the family's type for its label. `got` may have more.
    pub(super) fn check_object(&mut self, got: Id, want: &Ty) -> R<()> {
        self.family_type(want)?;
        let got = self.types.unrolled(got);
        let Some(row) = self.types.as_record(got) else {
            return internal("an object is not a record");
        };
        let mut wanted = record_row(want);
        while let Some(Row::Extend { label, rest, .. }) = wanted {
            let Some((label, method, _)) = self.label_of(label) else {
                return internal("an object has a label no other has");
            };
            let Some(found) = self.types.entry_type(row, label) else {
                return internal("an object lacks a field the checker gives it");
            };
            let signature = self.table_signature(label)?;
            let expected = match (method, self.types.node(found)) {
                (true, &Node::Arrow(receiver, _)) => self.types.opened(signature, receiver),
                _ => signature,
            };
            if found != expected {
                return internal("an object's field is not the family's type");
            }
            wanted = Some(rest);
        }
        Ok(())
    }

    /// The call `core`, typed as the object it hands back, when the checker's type at its node
    /// `id` is the fields that are read of that object.
    pub(super) fn handed_back(
        &mut self,
        d: &Denv,
        id: Option<ExprId>,
        core: &Core,
    ) -> R<Option<Out>> {
        let typed = self.typed;
        let Some(ty) = id.and_then(|id| typed.node_types.get(&id)) else {
            return Ok(None);
        };
        if let Core::Proj(_, label) = unnoded(core)
            && self.is_family_method(ty, *label as Label)?
        {
            return Ok(Some(self.go(d, core, None)?));
        }
        if !matches!(unnoded(core), Core::App(..)) || !self.lists_only_labels(ty) {
            return Ok(None);
        }
        let out = self.go(d, core, None)?;
        match self.types.node(out.2) {
            Node::Mu(_) => self.check_object(out.2, ty)?,
            _ => {
                let node = self.typ(ty)?;
                self.same_data(out.2, node)?;
                return Ok(Some(self.fit(out, Some(node))));
            }
        }
        Ok(Some(out))
    }

    /// Whether `ty` is a record each of whose labels an object has.
    fn lists_only_labels(&mut self, ty: &Ty) -> bool {
        let Some(mut row) = record_row(ty) else {
            return false;
        };
        let mut any = false;
        while let Row::Extend { label, rest, .. } = row {
            if self.label_of(label).is_none() {
                return false;
            }
            any = true;
            row = rest;
        }
        any
    }

    /// What a function takes or gives: an object is the family's type there.
    pub(super) fn operand(&mut self, ty: &Ty) -> R<Id> {
        if self.writing.family && self.itself.is_none() && self.is_object(ty) {
            self.family_type(ty)
        } else {
            self.translate(ty)
        }
    }

    /// Checks the fields of the record `ty`, which a signature writes as the family's type. A
    /// record met again while it is being checked is taken to hold, as its type is recursive.
    fn check_nested(&mut self, ty: &Ty) -> R<()> {
        let at: *const Ty = ty;
        if self.writing_table || self.checking.contains(&at) {
            return Ok(());
        }
        self.checking.push(at);
        let checked = self.listed_fields(ty);
        self.checking.pop();
        checked.map(|_| ())
    }

    /// Whether `ty` is written as the family's type itself, inside a signature, once its
    /// fields are found to be the family's.
    pub(super) fn is_itself(&mut self, ty: &Ty) -> R<bool> {
        let itself = match &self.itself {
            Some(Some(itself)) if same_but_tails(itself, ty) => true,
            Some(_) => self.is_object(ty),
            None => false,
        };
        if itself && record_row(ty).is_some() {
            self.check_nested(ty)?;
        }
        Ok(itself)
    }

    /// Gives each variable of an object's method or `self` the type the family writes there.
    pub(super) fn family_ties(&mut self) -> Ties {
        let typed = self.typed;
        let mut ties = Ties::new();
        let Some(family) = self.family else {
            return ties;
        };
        let mut nodes: Vec<_> = typed.node_types.iter().collect();
        nodes.sort_by_key(|(id, _)| **id);
        for (_, ty) in nodes {
            self.ties_in(family, ty, None, &mut ties);
        }
        ties
    }

    /// `whole` is the recursive type whose body `ty` is.
    fn ties_in(&mut self, family: &Family, ty: &Ty, whole: Option<&Ty>, ties: &mut Ties) {
        match ty {
            Ty::Func(params, ret) => {
                params
                    .iter()
                    .for_each(|p| self.ties_in(family, p, None, ties));
                self.ties_in(family, ret, None, ties);
            }
            Ty::Record(row) | Ty::Variant(row) => self.ties_in_row(family, row, whole, ties),
            Ty::Rec(_, body) => self.ties_in(family, body, Some(ty), ties),
            _ => {}
        }
    }

    fn ties_in_row(&mut self, family: &Family, mut row: &Row, whole: Option<&Ty>, ties: &mut Ties) {
        while let Row::Extend {
            label, field, rest, ..
        } = row
        {
            let label = self.label(label);
            if let Some((method, first)) = family.labels.get(&label) {
                match (&**field, first) {
                    (Ty::Func(a, r), Ty::Func(b, s)) if *method && a.len() == b.len() => {
                        if let (Some(mine), Some(theirs)) = (a.first(), b.first()) {
                            let receiver = match (whole, mine) {
                                (Some(whole @ Ty::Rec(binder, _)), Ty::Var(v)) if v == binder => {
                                    whole
                                }
                                _ => mine,
                            };
                            for (x, y) in a.iter().zip(b).skip(1) {
                                self.tie(x, y, (mine, receiver, theirs), ties);
                            }
                            self.tie(r, s, (mine, receiver, theirs), ties);
                        }
                    }
                    (field, first) if !*method => {
                        self.tie(field, first, (&Ty::Unit, &Ty::Unit, &Ty::Unit), ties)
                    }
                    _ => {}
                }
            }
            self.ties_in(family, field, None, ties);
            row = rest;
        }
    }

    /// Ties each variable of `got` to what stands there in `want`.
    fn tie(&mut self, got: &Ty, want: &Ty, itself: (&Ty, &Ty, &Ty), ties: &mut Ties) {
        match (got, want) {
            (Ty::Var(v), want) if got != itself.0 => {
                let ty = if want == itself.2 || self.is_object(want) {
                    itself.1.clone()
                } else if matches!(want, Ty::Var(_)) {
                    Ty::Int
                } else {
                    want.clone()
                };
                ties.entry(*v).or_insert(Knot {
                    binder: NO_BINDER,
                    ty,
                });
            }
            (Ty::Func(a, r), Ty::Func(b, s)) => {
                for (x, y) in a.iter().zip(b) {
                    self.tie(x, y, itself, ties);
                }
                self.tie(r, s, itself, ties);
            }
            _ => {}
        }
    }
}
