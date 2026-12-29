//! The glue that carries a model across a reload (ADR 0035): `snapshot` turns
//! a model into an image, `refresh` rebuilds a model of the new program's type
//! from an image. Both are generated per type here, in MIR, so the
//! interpreter runs them and a differential test can compare it with wasm.
//!
//! An image is a value of one fixed `Node` layout that every module builds the
//! same way, so a module can read the image another module wrote. Records and
//! variants carry their field and tag names; a method carries the name of the
//! top-level binding that made it; an object more than one reference points at
//! is written once (`Def`) and pointed at afterwards (`Ref`).
//!
//! The functions consume their arguments, so a snapshot takes the model apart
//! as it goes: a cell is freed before its children are visited, which leaves
//! each child with its own count and no one else's. That is what lets a count
//! above one mean "shared".
mod refresh;
mod snapshot;

use std::collections::{BTreeMap, HashMap, HashSet};

use super::{FnCx, Lambda, Mono, Subst, positional_fields, variant_row};
use crate::canon::{canonical, ground_fields};
use crate::mir::*;
use goat_checker::hir::walk::for_each_node;
use goat_checker::hir::{self, ExprId, ExprKind, Span, Symbol};
use goat_checker::lower::SELF_NAME;
use goat_checker::ty::Ty;
use goat_checker::{Checked, Target};

const NIL: u32 = 0;
const CONS: u32 = 1;
const INT: u32 = 2;
const FLOAT: u32 = 3;
const BOOL: u32 = 4;
const UNIT: u32 = 5;
const STR: u32 = 6;
const FIELD: u32 = 7;
const REC: u32 = 8;
const VAR: u32 = 9;
const LIST: u32 = 10;
const METHOD: u32 = 11;
const DEF: u32 = 12;
const REF: u32 = 13;
const PAIR: u32 = 14;
const ENTRY: u32 = 15;
const TAGS: u32 = 16;

/// A method literal in the program: the top-level binding it sits in, its
/// field label, and the first variable it captures that is not top-level.
#[derive(Debug, Clone)]
pub(super) struct Site {
    pub binding: String,
    pub label: String,
    pub expr: ExprId,
    pub span: Span,
    pub captured: Option<String>,
}

/// What the generated code needs to know about the program's own names.
#[derive(Default)]
pub(super) struct Names {
    pub sites: Vec<Site>,
    pub bindings: Vec<String>,
}

/// The type of the model: what `update` takes first.
pub(super) fn model_ty(root: &Ty) -> Ty {
    let Ty::Record(row) = root else {
        unreachable!("an interactive root is a record");
    };
    let (_, update) = ground_fields(row)
        .find(|(label, _)| *label == "update")
        .expect("the root record holds update");
    match update.unfold_head() {
        Ty::Func(args, _) => args[0].clone(),
        _ => unreachable!("the checker makes update a function"),
    }
}

/// Whether a value of `ty` can hold a host handle, which an image cannot carry.
pub(super) fn holds_handle(ty: &Ty) -> bool {
    match ty {
        Ty::Foreign(_) => true,
        Ty::Record(row) | Ty::Variant(row) => ground_fields(row).any(|(_, t)| holds_handle(t)),
        Ty::Rec(_, body) => holds_handle(body),
        Ty::Func(..) | Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit => false,
    }
}

enum Kind {
    Int,
    Float,
    Bool,
    Unit,
    Str,
    Func,
    Record(Vec<(String, Ty)>),
    Variant(Vec<(String, Ty)>),
    List(Ty),
}

fn kind(ty: &Ty) -> Kind {
    match ty.unfold_head() {
        Ty::Int => Kind::Int,
        Ty::Float => Kind::Float,
        Ty::Bool => Kind::Bool,
        Ty::Unit => Kind::Unit,
        Ty::Str => Kind::Str,
        Ty::Func(..) => Kind::Func,
        Ty::Record(row) => Kind::Record(owned_fields(&row)),
        head @ Ty::Variant(_) => {
            let tags = owned_fields(&variant_row(&head));
            match list_item(ty, &tags) {
                Some(item) => Kind::List(item),
                None => Kind::Variant(tags),
            }
        }
        other => unreachable!("a model type is a value type, not {other:?}"),
    }
}

/// The element type if `tags` make `ty` the list itself: `Empty` with no
/// payload and `Link(item, rest)` whose `rest` is `ty`. A user variant with
/// the list's tag names but another tail has the list's shape and not its
/// layout, so it stays an ordinary variant.
fn list_item(ty: &Ty, tags: &[(String, Ty)]) -> Option<Ty> {
    let find = |name: &str| tags.iter().find(|(label, _)| label == name).map(|(_, t)| t);
    if tags.len() != 2 || *find("Empty")? != Ty::Unit {
        return None;
    }
    match positional_fields(find("Link")?)?.as_slice() {
        [item, rest] if canonical(rest) == canonical(ty) => Some(item.clone()),
        _ => None,
    }
}

fn owned_fields(row: &goat_checker::ty::Row) -> Vec<(String, Ty)> {
    ground_fields(row)
        .map(|(label, ty)| (label.clone(), ty.clone()))
        .collect()
}

/// What the user calls a type, for the reasons a reset gives.
fn type_name(ty: &Ty) -> &'static str {
    match kind(ty) {
        Kind::Int => "Int",
        Kind::Float => "Number",
        Kind::Bool => "Bool",
        Kind::Unit => "Unit",
        Kind::Str => "String",
        Kind::Func => "Method",
        Kind::Record(_) => "Record",
        Kind::Variant(_) => "Tag",
        Kind::List(_) => "List",
    }
}

fn local(l: Local) -> Expr {
    Expr::Local(l)
}

fn int(n: i64) -> Expr {
    Expr::Const(Const::Int(n))
}

fn boxed(e: Expr) -> Box<Expr> {
    Box::new(e)
}

/// The functions made so far, so each type's code is generated once.
pub(super) struct Gen<'g, 'a> {
    m: &'g mut Mono<'a>,
    names: &'g Names,
    node: LayoutId,
    node_ty: MTy,
    sites_ty: MTy,
    /// The closures `setup` builds for the sites a refresh rebinds to, and the
    /// site and type of each.
    site_slots: Vec<(ExprId, Ty)>,
    snaps: HashMap<Ty, FuncId>,
    snap_bodies: HashMap<Ty, FuncId>,
    refreshes: HashMap<(Ty, bool), FuncId>,
    rf_bodies: HashMap<(Ty, bool), FuncId>,
    results: HashMap<MTy, LayoutId>,
    type_ids: HashMap<Ty, i64>,
    lookup: FuncId,
    next_id: FuncId,
    find_field: FuncId,
    kind_name: FuncId,
    known_binding: FuncId,
    reverse_nodes: FuncId,
    reversals: HashMap<Ty, FuncId>,
}

enum Part<'p> {
    Text(&'p str),
    /// A string made by this module.
    Local(Local),
    /// A string the image holds, copied out of the old module's memory.
    Image(Local),
}

pub(super) struct Built {
    pub reload: Option<Reload>,
    /// One closure expression per slot of the sites record.
    pub site_closures: Vec<Expr>,
    pub sites_layout: LayoutId,
}

impl Built {
    /// No reload: a sites record with nothing in it.
    pub(super) fn none(m: &mut Mono) -> Built {
        let sites_layout = LayoutId(m.layouts.shapes.len() as u32);
        m.layouts.shapes.push(Layout::Record(Vec::new()));
        Built {
            reload: None,
            site_closures: Vec::new(),
            sites_layout,
        }
    }
}

impl<'g, 'a> Gen<'g, 'a> {
    pub(super) fn build(
        m: &'g mut Mono<'a>,
        names: &'g Names,
        model: &Ty,
        root: &mut FnCx,
    ) -> Built {
        let mut node = BTreeMap::new();
        let n = MTy::Ptr(HeapKind::Variant(LayoutId(m.layouts.shapes.len() as u32)));
        let node_layout = LayoutId(m.layouts.shapes.len() as u32);
        for (tag, fields) in [
            (NIL, vec![]),
            (CONS, vec![n, n]),
            (INT, vec![MTy::Int]),
            (FLOAT, vec![MTy::Float]),
            (BOOL, vec![MTy::Bool]),
            (UNIT, vec![]),
            (STR, vec![MTy::Ptr(HeapKind::Str)]),
            (FIELD, vec![MTy::Ptr(HeapKind::Str), n]),
            (REC, vec![n]),
            (VAR, vec![MTy::Ptr(HeapKind::Str), n]),
            (LIST, vec![n]),
            (METHOD, vec![MTy::Ptr(HeapKind::Str)]),
            (DEF, vec![MTy::Int, n]),
            (REF, vec![MTy::Int]),
            (PAIR, vec![n, n]),
            (ENTRY, vec![MTy::Int, MTy::Int, MTy::Int]),
        ] {
            node.insert(tag, fields);
        }
        m.layouts.shapes.push(Layout::Variant(node));
        let sites_layout = LayoutId(m.layouts.shapes.len() as u32);
        m.layouts.shapes.push(Layout::Record(Vec::new()));
        let mut g = Gen {
            m,
            names,
            node: node_layout,
            node_ty: n,
            sites_ty: MTy::Ptr(HeapKind::Record(sites_layout)),
            site_slots: Vec::new(),
            snaps: HashMap::new(),
            snap_bodies: HashMap::new(),
            refreshes: HashMap::new(),
            rf_bodies: HashMap::new(),
            results: HashMap::new(),
            type_ids: HashMap::new(),
            lookup: FuncId(0),
            next_id: FuncId(0),
            find_field: FuncId(0),
            kind_name: FuncId(0),
            known_binding: FuncId(0),
            reverse_nodes: FuncId(0),
            reversals: HashMap::new(),
        };
        g.helpers();
        let model = canonical(model);
        let snapshot = g.snapshot(&model);
        let (refresh, outcome) = g.refresh(&model);
        let part = g.part();
        let site_closures = g.site_closures(root);
        let closure_tys: Vec<MTy> = g
            .site_slots
            .clone()
            .iter()
            .map(|(_, ty)| g.m.lower_ty(ty))
            .collect();
        g.m.layouts.shapes[sites_layout.0 as usize] = Layout::Record(closure_tys);
        Built {
            reload: Some(Reload {
                node: node_layout,
                snapshot,
                refresh,
                outcome,
                part,
            }),
            site_closures,
            sites_layout,
        }
    }

    fn node(&self, tag: u32, fields: Vec<Expr>) -> Expr {
        Expr::AllocVariant(self.node, tag, fields)
    }

    fn nil(&self) -> Expr {
        self.node(NIL, Vec::new())
    }

    fn cons(&self, head: Expr, tail: Expr) -> Expr {
        self.node(CONS, vec![head, tail])
    }

    fn lit(&mut self, text: &str) -> Expr {
        Expr::StrLit(self.m.layouts.intern(text))
    }

    fn reserve(&mut self) -> FuncId {
        self.m.funcs.reserve()
    }

    fn define(&mut self, id: FuncId, cx: FnCx, params: Vec<(Local, MTy)>, ret: MTy, body: Expr) {
        self.m
            .funcs
            .define(id, cx.into_func(params, None, ret, body));
    }

    /// A `Switch` on `scrutinee` whose arms are `arms` and whose default is
    /// `default`.
    fn switch(scrutinee: Local, arms: Vec<(u32, Expr)>, default: Expr) -> Expr {
        Expr::Switch(scrutinee, arms, boxed(default))
    }

    fn if_(cond: Expr, then: Expr, otherwise: Expr) -> Expr {
        Expr::If(boxed(cond), boxed(then), boxed(otherwise))
    }

    /// The layout of `Ok(value, table) | Fail(reason)` for values of `ty`.
    fn result(&mut self, ty: MTy) -> LayoutId {
        if let Some(&id) = self.results.get(&ty) {
            return id;
        }
        let id = LayoutId(self.m.layouts.shapes.len() as u32);
        let table = BTreeMap::from([
            (REFRESHED, vec![ty, self.node_ty]),
            (RESET, vec![self.node_ty]),
        ]);
        self.m.layouts.shapes.push(Layout::Variant(table));
        self.results.insert(ty, id);
        id
    }

    fn ok(&mut self, ty: MTy, value: Expr, table: Expr) -> Expr {
        let layout = self.result(ty);
        Expr::AllocVariant(layout, REFRESHED, vec![value, table])
    }

    fn fail(&mut self, ty: MTy, reason: Expr) -> Expr {
        let layout = self.result(ty);
        Expr::AllocVariant(layout, RESET, vec![reason])
    }

    /// `Fail` carrying the reason of `r`, a failed result of another type.
    fn forward(&mut self, ty: MTy, r: Local) -> Expr {
        self.fail(ty, Expr::Payload(r, RESET, 0))
    }

    /// A reason: its parts, a string each, as a chain. `dynamic` parts come
    /// from the image, whose string literals live in a block about to be
    /// freed, so they are copied out.
    fn reason(&mut self, cx: &mut FnCx, parts: &[Part<'_>]) -> Expr {
        let mut copies = Vec::new();
        let mut items = Vec::new();
        for part in parts {
            items.push(match part {
                Part::Text(text) => self.lit(text),
                Part::Local(s) => local(*s),
                Part::Image(s) => {
                    let copy = cx.fresh(MTy::Ptr(HeapKind::Str));
                    copies.push((copy, Expr::KeepStr(*s)));
                    local(copy)
                }
            });
        }
        let chain = items.into_iter().rev().fold(self.nil(), |rest, item| {
            let head = self.node(STR, vec![item]);
            self.cons(head, rest)
        });
        Expr::lets(copies, chain)
    }

    fn type_id(&mut self, ty: &Ty) -> i64 {
        let next = self.type_ids.len() as i64 + 1;
        *self.type_ids.entry(ty.clone()).or_insert(next)
    }

    fn helpers(&mut self) {
        let (n, string) = (self.node_ty, MTy::Ptr(HeapKind::Str));

        // lookup(table, key, type) -> value, or -1
        self.lookup = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let (table, key, ty) = (cx.fresh(n), cx.fresh(MTy::Int), cx.fresh(MTy::Int));
        let (entry, rest) = (cx.fresh(n), cx.fresh(n));
        let (k, t, value) = (cx.fresh(MTy::Int), cx.fresh(MTy::Int), cx.fresh(MTy::Int));
        let again = |rest| {
            Expr::TailCall(
                Callee::Direct(self.lookup),
                vec![local(rest), local(key), local(ty)],
            )
        };
        let step = Expr::lets(
            vec![
                (entry, Expr::Payload(table, CONS, 0)),
                (rest, Expr::Payload(table, CONS, 1)),
                (k, Expr::Payload(entry, ENTRY, 0)),
                (t, Expr::Payload(entry, ENTRY, 2)),
                (value, Expr::Payload(entry, ENTRY, 1)),
            ],
            Self::if_(
                Expr::Cmp(CmpOp::Eq, boxed(local(k)), boxed(local(key))),
                Self::if_(
                    Expr::Cmp(CmpOp::Eq, boxed(local(t)), boxed(local(ty))),
                    local(value),
                    again(rest),
                ),
                again(rest),
            ),
        );
        let body = Self::switch(table, vec![(CONS, step)], int(-1));
        let id = self.lookup;
        self.define(
            id,
            cx,
            vec![(table, n), (key, MTy::Int), (ty, MTy::Int)],
            MTy::Int,
            body,
        );

        // next_id(table) -> one past the newest entry's id
        self.next_id = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let (table, entry, id_local) = (cx.fresh(n), cx.fresh(n), cx.fresh(MTy::Int));
        let step = Expr::lets(
            vec![
                (entry, Expr::Payload(table, CONS, 0)),
                (id_local, Expr::Payload(entry, ENTRY, 1)),
            ],
            Expr::BinInt(IntOp::Add, boxed(local(id_local)), boxed(int(1))),
        );
        let body = Self::switch(table, vec![(CONS, step)], int(0));
        let id = self.next_id;
        self.define(id, cx, vec![(table, n)], MTy::Int, body);

        // find_field(fields, name) -> the field's node, or Nil
        self.find_field = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let (fields, name) = (cx.fresh(n), cx.fresh(string));
        let (field, rest, found) = (cx.fresh(n), cx.fresh(n), cx.fresh(string));
        let step = Expr::lets(
            vec![
                (field, Expr::Payload(fields, CONS, 0)),
                (rest, Expr::Payload(fields, CONS, 1)),
                (found, Expr::Payload(field, FIELD, 0)),
            ],
            Self::if_(
                Expr::StrEq(found, name),
                Expr::Payload(field, FIELD, 1),
                Expr::TailCall(
                    Callee::Direct(self.find_field),
                    vec![local(rest), local(name)],
                ),
            ),
        );
        let body = Self::switch(fields, vec![(CONS, step)], self.nil());
        let id = self.find_field;
        self.define(id, cx, vec![(fields, n), (name, string)], n, body);

        // kind_name(node) -> what the user calls the value the node holds
        self.kind_name = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let node = cx.fresh(n);
        let names = [
            (INT, "Int"),
            (FLOAT, "Number"),
            (BOOL, "Bool"),
            (UNIT, "Unit"),
            (STR, "String"),
            (REC, "Record"),
            (VAR, "Tag"),
            (LIST, "List"),
            (METHOD, "Method"),
        ];
        let arms = names
            .iter()
            .map(|(tag, text)| (*tag, self.lit(text)))
            .collect();
        let default = self.lit("Record");
        let body = Self::switch(node, arms, default);
        let id = self.kind_name;
        self.define(id, cx, vec![(node, n)], string, body);

        // reverse_nodes(chain, acc) -> the chain's nodes in reverse order
        self.reverse_nodes = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let (chain, acc) = (cx.fresh(n), cx.fresh(n));
        let (head, rest) = (cx.fresh(n), cx.fresh(n));
        let step = Expr::lets(
            vec![
                (head, Expr::Payload(chain, CONS, 0)),
                (rest, Expr::Payload(chain, CONS, 1)),
            ],
            Expr::TailCall(
                Callee::Direct(self.reverse_nodes),
                vec![local(rest), self.cons(local(head), local(acc))],
            ),
        );
        let body = Self::switch(chain, vec![(CONS, step)], local(acc));
        let id = self.reverse_nodes;
        self.define(id, cx, vec![(chain, n), (acc, n)], n, body);

        // known_binding(name) -> whether the program has a top-level binding so called
        self.known_binding = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let name = cx.fresh(string);
        let mut body = Expr::Const(Const::Bool(false));
        for binding in &self.names.bindings {
            let text = self.lit(binding);
            let at = cx.fresh(string);
            body = Expr::Let(
                at,
                boxed(text),
                boxed(Self::if_(
                    Expr::StrEq(name, at),
                    Expr::Const(Const::Bool(true)),
                    body,
                )),
            );
        }
        let id = self.known_binding;
        self.define(id, cx, vec![(name, string)], MTy::Bool, body);
    }

    /// `(reason, index) -> string`: the `index`th part of a reason.
    fn part(&mut self) -> FuncId {
        let (n, string) = (self.node_ty, MTy::Ptr(HeapKind::Str));
        let id = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let (reason, index) = (cx.fresh(n), cx.fresh(MTy::Int));
        let (head, rest, text) = (cx.fresh(n), cx.fresh(n), cx.fresh(string));
        let step = Expr::lets(
            vec![
                (head, Expr::Payload(reason, CONS, 0)),
                (rest, Expr::Payload(reason, CONS, 1)),
                (text, Expr::Payload(head, STR, 0)),
            ],
            Self::if_(
                Expr::Cmp(CmpOp::Eq, boxed(local(index)), boxed(int(0))),
                local(text),
                Expr::TailCall(
                    Callee::Direct(id),
                    vec![
                        local(rest),
                        Expr::BinInt(IntOp::Sub, boxed(local(index)), boxed(int(1))),
                    ],
                ),
            ),
        );
        let empty = self.lit("");
        let body = Self::switch(reason, vec![(CONS, step)], empty);
        self.define(id, cx, vec![(reason, n), (index, MTy::Int)], string, body);
        id
    }
}

/// The method literals of `checked` and the top-level names around them.
pub(super) fn names(checked: &Checked, lambdas: &HashMap<Target, Lambda<'_>>) -> Names {
    let mut roots = HashSet::new();
    let mut bindings = Vec::new();
    let mut found: Vec<(String, String, ExprId, Span)> = Vec::new();
    let mut spelled: HashMap<Symbol, String> = HashMap::new();
    let mut cursor = Some(&checked.root);
    while let Some(ExprKind::Let {
        symbol,
        name,
        value,
        rest,
    }) = cursor.map(|e| &e.kind)
    {
        roots.insert(*symbol);
        if !bindings.contains(name) {
            bindings.push(name.clone());
        }
        for_each_node(value, &mut |e| match &e.kind {
            ExprKind::Record { fields } | ExprKind::Spread { fields, .. } => {
                for (label, field) in fields {
                    if is_method(field) {
                        found.push((name.clone(), label.clone(), field.id, field.span));
                    }
                }
            }
            ExprKind::Var { symbol, name } => {
                spelled.insert(*symbol, name.clone());
            }
            _ => {}
        });
        cursor = rest.as_deref();
    }
    let sites = found
        .iter()
        .map(|(binding, label, expr, span)| Site {
            binding: binding.clone(),
            label: label.clone(),
            expr: *expr,
            span: *span,
            captured: lambdas.get(&Target::Anon(*expr)).and_then(|lambda| {
                lambda
                    .captures
                    .iter()
                    .find(|c| !roots.contains(c))
                    .map(|c| spelled.get(c).cloned().unwrap_or_else(|| "a value".into()))
            }),
        })
        .collect();
    Names { sites, bindings }
}

fn is_method(e: &hir::Expr) -> bool {
    matches!(&e.kind, ExprKind::Func { params, .. } if params.first().is_some_and(|p| p.name == SELF_NAME))
}

impl Mono<'_> {
    /// `body`, a chain of `Let`s ending in the root record of layout
    /// `root_layout`, with one more slot on that record: the sites record,
    /// built where every top-level name is still in scope. Returns the new
    /// body, the extended layout and the sites slot.
    pub(super) fn extend_root(
        &mut self,
        body: Expr,
        cx: &mut FnCx,
        root_layout: LayoutId,
        sites_layout: LayoutId,
        site_closures: Vec<Expr>,
    ) -> (Expr, LayoutId, usize) {
        let Layout::Record(fields) = self.layouts.shapes[root_layout.0 as usize].clone() else {
            unreachable!("an interactive root is a record");
        };
        let slots = fields.len();
        let sites_ty = MTy::Ptr(HeapKind::Record(sites_layout));
        let mut extended = fields;
        extended.push(sites_ty);
        let layout = LayoutId(self.layouts.shapes.len() as u32);
        self.layouts.shapes.push(Layout::Record(extended));

        let mut spine = Vec::new();
        let mut tail = body;
        while let Expr::Let(bound, value, rest) = tail {
            spine.push((bound, *value));
            tail = *rest;
        }
        let old = MTy::Ptr(HeapKind::Record(root_layout));
        let (record, held) = (cx.fresh(old), cx.fresh(sites_ty));
        let fields = (0..slots)
            .map(|slot| Expr::Field(record, slot))
            .chain([local(held)])
            .collect();
        let sites = Expr::AllocRecord(sites_layout, site_closures);
        let extended = Expr::lets(
            vec![(record, tail), (held, sites)],
            Expr::AllocRecord(layout, fields),
        );
        (Expr::lets(spine, extended), layout, slots)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canon::row_from;

    fn pair(item: Ty, rest: Ty) -> Ty {
        Ty::Record(row_from(vec![("0".into(), item), ("1".into(), rest)]))
    }

    fn tags(empty: Ty, link: Ty) -> Ty {
        Ty::Variant(row_from(vec![
            ("Empty".into(), empty),
            ("Link".into(), link),
        ]))
    }

    fn list_of(empty: Ty) -> Ty {
        Ty::Rec(
            1,
            std::sync::Arc::new(tags(empty, pair(Ty::Int, Ty::Var(1)))),
        )
    }

    #[test]
    fn only_the_list_whose_tail_is_itself_is_a_list() {
        assert!(matches!(kind(&list_of(Ty::Unit)), Kind::List(Ty::Int)));
        let unrolled = tags(Ty::Unit, pair(Ty::Int, list_of(Ty::Unit)));
        assert!(matches!(kind(&unrolled), Kind::List(Ty::Int)));
    }

    #[test]
    fn a_variant_with_the_lists_tags_and_another_tail_is_an_ordinary_variant() {
        let string_tail = tags(Ty::Unit, pair(Ty::Int, Ty::Str));
        assert!(matches!(kind(&string_tail), Kind::Variant(_)));
        let int_tail = tags(Ty::Unit, pair(Ty::Int, Ty::Int));
        assert!(matches!(kind(&int_tail), Kind::Variant(_)));
    }

    #[test]
    fn an_empty_that_carries_a_payload_is_not_the_lists_empty() {
        assert!(matches!(kind(&list_of(Ty::Int)), Kind::Variant(_)));
    }
}
