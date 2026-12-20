use super::super::{FnCx, Subst, payload_fields};
use super::{
    BOOL, DEF, ENTRY, FIELD, FLOAT, Gen, INT, Kind, LIST, METHOD, PAIR, REC, REF, STR, UNIT, VAR,
    boxed, int, kind, local,
};
use crate::canon::canonical;
use crate::mir::{Callee, CmpOp, Expr, FuncId, HeapKind, Local, MTy};
use goat_checker::ty::Ty;

impl<'g, 'a> Gen<'g, 'a> {
    pub(super) fn snapshot(&mut self, model: &Ty) -> FuncId {
        let n = self.node_ty;
        let body = self.snap_body(model);
        let model_ty = self.m.lower_ty(model);
        let id = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let (value, pair, image) = (cx.fresh(model_ty), cx.fresh(n), cx.fresh(n));
        let steps = vec![
            (pair, Expr::CallDirect(body, vec![local(value), self.nil()])),
            (image, Expr::Payload(pair, PAIR, 0)),
        ];
        let out = Expr::lets(steps, local(image));
        self.define(id, cx, vec![(value, model_ty)], n, out);
        id
    }

    /// `(value, table) -> Pair(node, table)`: the body, or a reference to the
    /// object's first appearance when something else holds it too.
    fn snap_fn(&mut self, ty: &Ty) -> FuncId {
        let ty = &canonical(ty);
        if let Some(&id) = self.snaps.get(ty) {
            return id;
        }
        let n = self.node_ty;
        let mty = self.m.lower_ty(ty);
        let id = self.reserve();
        self.snaps.insert(ty.clone(), id);
        let body = self.snap_body(ty);
        let mut cx = FnCx::new(Subst::new());
        let (value, table) = (cx.fresh(mty), cx.fresh(n));
        let address = cx.fresh(MTy::Int);
        let (seen, fresh_id, entry) = (cx.fresh(MTy::Int), cx.fresh(MTy::Int), cx.fresh(n));
        let (table2, pair, node, table3) = (cx.fresh(n), cx.fresh(n), cx.fresh(n), cx.fresh(n));
        let write = Expr::lets(
            vec![
                (fresh_id, Expr::CallDirect(self.next_id, vec![local(table)])),
                (
                    entry,
                    self.node(ENTRY, vec![local(address), local(fresh_id), int(0)]),
                ),
                (table2, self.cons(local(entry), local(table))),
                (
                    pair,
                    Expr::CallDirect(body, vec![local(value), local(table2)]),
                ),
                (node, Expr::Payload(pair, PAIR, 0)),
                (table3, Expr::Payload(pair, PAIR, 1)),
            ],
            self.node(
                PAIR,
                vec![
                    self.node(DEF, vec![local(fresh_id), local(node)]),
                    local(table3),
                ],
            ),
        );
        // The last holder of a shared object sees a count of one, so every
        // heap object is looked up, not only the ones with a count above one.
        let out = Expr::lets(
            vec![
                (address, Expr::Addr(value)),
                (
                    seen,
                    Expr::CallDirect(self.lookup, vec![local(table), local(address), int(0)]),
                ),
            ],
            Self::if_(
                Expr::Cmp(CmpOp::Ge, boxed(local(seen)), boxed(int(0))),
                self.node(PAIR, vec![self.node(REF, vec![local(seen)]), local(table)]),
                Self::if_(
                    Expr::Shared(value),
                    write,
                    Expr::CallDirect(body, vec![local(value), local(table)]),
                ),
            ),
        );
        self.define(id, cx, vec![(value, mty), (table, n)], n, out);
        id
    }

    /// `(value, table) -> Pair(node, table)` for an object written in place.
    fn snap_body(&mut self, ty: &Ty) -> FuncId {
        let ty = &canonical(ty);
        if let Some(&id) = self.snap_bodies.get(ty) {
            return id;
        }
        let n = self.node_ty;
        let mty = self.m.lower_ty(ty);
        let id = self.reserve();
        self.snap_bodies.insert(ty.clone(), id);
        let mut cx = FnCx::new(Subst::new());
        let (value, table) = (cx.fresh(mty), cx.fresh(n));
        let body = match kind(ty) {
            Kind::Record(fields) => self.snap_record(&mut cx, &fields, value, table),
            Kind::Variant(tags) => self.snap_variant(&mut cx, &tags, value, table),
            Kind::List(item) => self.snap_list(&mut cx, ty, &item, value, table),
            _ => unreachable!("only heap values have a snapshot body"),
        };
        self.define(id, cx, vec![(value, mty), (table, n)], n, body);
        id
    }

    /// Snapshot `value` of type `ty` into `steps`, returning the node's local
    /// and threading `table` through.
    fn snap_value(
        &mut self,
        cx: &mut FnCx,
        steps: &mut Vec<(Local, Expr)>,
        ty: &Ty,
        value: Local,
        table: &mut Local,
    ) -> Local {
        let node = cx.fresh(self.node_ty);
        let built = match kind(ty) {
            Kind::Int => self.node(INT, vec![local(value)]),
            Kind::Float => self.node(FLOAT, vec![local(value)]),
            Kind::Bool => self.node(BOOL, vec![local(value)]),
            Kind::Unit => self.node(UNIT, Vec::new()),
            Kind::Str => self.node(STR, vec![Expr::KeepStr(value)]),
            Kind::Func => {
                let key = cx.fresh(MTy::Ptr(HeapKind::Str));
                steps.push((key, Expr::MethodKey(value)));
                self.node(METHOD, vec![Expr::KeepStr(key)])
            }
            Kind::Record(_) | Kind::Variant(_) | Kind::List(_) => {
                let f = self.snap_fn(ty);
                let (pair, next) = (cx.fresh(self.node_ty), cx.fresh(self.node_ty));
                steps.push((pair, Expr::CallDirect(f, vec![local(value), local(*table)])));
                steps.push((next, Expr::Payload(pair, PAIR, 1)));
                *table = next;
                Expr::Payload(pair, PAIR, 0)
            }
        };
        steps.push((node, built));
        node
    }

    fn snap_record(
        &mut self,
        cx: &mut FnCx,
        fields: &[(String, Ty)],
        value: Local,
        table: Local,
    ) -> Expr {
        let mut steps = Vec::new();
        let loaded: Vec<Local> = fields
            .iter()
            .enumerate()
            .map(|(slot, (_, ty))| {
                let mty = self.m.lower_ty(ty);
                let held = cx.fresh(mty);
                steps.push((held, Expr::Field(value, slot)));
                held
            })
            .collect();
        let mut table = table;
        let mut chain = Vec::new();
        for ((label, ty), held) in fields.iter().zip(loaded) {
            let node = self.snap_value(cx, &mut steps, ty, held, &mut table);
            chain.push((label.clone(), node));
        }
        let fields = self.field_chain(chain);
        let record = self.node(REC, vec![fields]);
        Expr::lets(steps, self.node(PAIR, vec![record, local(table)]))
    }

    /// The fields' nodes as a chain of `Field` nodes.
    fn field_chain(&mut self, fields: Vec<(String, Local)>) -> Expr {
        fields
            .into_iter()
            .rev()
            .fold(self.nil(), |rest, (label, node)| {
                let name = self.lit(&label);
                let field = self.node(FIELD, vec![name, local(node)]);
                self.cons(field, rest)
            })
    }

    fn snap_variant(
        &mut self,
        cx: &mut FnCx,
        tags: &[(String, Ty)],
        value: Local,
        table: Local,
    ) -> Expr {
        let mut arms = Vec::new();
        for (label, payload) in tags {
            let tag = self.m.layouts.tags[label];
            let mut steps = Vec::new();
            let slots = payload_fields(payload);
            let loaded: Vec<Local> = slots
                .iter()
                .enumerate()
                .map(|(slot, ty)| {
                    let held = cx.fresh(self.m.lower_ty(ty));
                    steps.push((held, Expr::Payload(value, tag, slot)));
                    held
                })
                .collect();
            let mut table = table;
            let mut nodes = Vec::new();
            for (ty, held) in slots.iter().zip(loaded) {
                nodes.push(self.snap_value(cx, &mut steps, ty, held, &mut table));
            }
            let chain = nodes
                .into_iter()
                .rev()
                .fold(self.nil(), |rest, node| self.cons(local(node), rest));
            let name = self.lit(label);
            let variant = self.node(VAR, vec![name, chain]);
            arms.push((
                tag,
                Expr::lets(steps, self.node(PAIR, vec![variant, local(table)])),
            ));
        }
        let (_, default) = arms.pop().expect("a variant type has a tag");
        Expr::Switch(value, arms, boxed(default))
    }

    fn snap_list(
        &mut self,
        cx: &mut FnCx,
        list_ty: &Ty,
        item: &Ty,
        value: Local,
        table: Local,
    ) -> Expr {
        let n = self.node_ty;
        let list = self.m.lower_ty(list_ty);
        let link = self.m.layouts.tags["Link"];
        let walk = self.reserve();
        let mut wcx = FnCx::new(Subst::new());
        let (l, acc, wtable) = (wcx.fresh(list), wcx.fresh(n), wcx.fresh(n));
        let item_mty = self.m.lower_ty(item);
        let (head, rest) = (wcx.fresh(item_mty), wcx.fresh(list));
        let mut steps = vec![
            (head, Expr::Payload(l, link, 0)),
            (rest, Expr::Payload(l, link, 1)),
        ];
        let mut next_table = wtable;
        let node = self.snap_value(&mut wcx, &mut steps, item, head, &mut next_table);
        let step = Expr::lets(
            steps,
            Expr::TailCall(
                Callee::Direct(walk),
                vec![
                    local(rest),
                    self.cons(local(node), local(acc)),
                    local(next_table),
                ],
            ),
        );
        let done = self.node(PAIR, vec![local(acc), local(wtable)]);
        let walked = Self::switch(l, vec![(link, step)], done);
        self.define(walk, wcx, vec![(l, list), (acc, n), (wtable, n)], n, walked);

        let (pair, acc, table_out, chain) = (cx.fresh(n), cx.fresh(n), cx.fresh(n), cx.fresh(n));
        let steps = vec![
            (
                pair,
                Expr::CallDirect(walk, vec![local(value), self.nil(), local(table)]),
            ),
            (acc, Expr::Payload(pair, PAIR, 0)),
            (table_out, Expr::Payload(pair, PAIR, 1)),
            (
                chain,
                Expr::CallDirect(self.reverse_nodes, vec![local(acc), self.nil()]),
            ),
        ];
        let image = self.node(LIST, vec![local(chain)]);
        Expr::lets(steps, self.node(PAIR, vec![image, local(table_out)]))
    }
}
