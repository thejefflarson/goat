use super::super::specialize::{closure_of, variable_value};
use super::*;

impl<'g, 'a> Gen<'g, 'a> {
    /// `(image, fresh, sites) -> outcome`, and the outcome's layout.
    pub(super) fn refresh(&mut self, model: &Ty) -> (FuncId, LayoutId) {
        let n = self.node_ty;
        let model_mty = self.m.layouts.lower_ty(&self.m.imports, model);
        let inner = self.rf_fn(model, true);
        let outcome = self.result(model_mty);
        let id = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let (image, fresh, sites) = (cx.fresh(n), cx.fresh(model_mty), cx.fresh(self.sites_ty));
        let body = Expr::CallDirect(
            inner,
            vec![local(image), local(fresh), self.nil(), local(sites)],
        );
        let params = vec![(image, n), (fresh, model_mty), (sites, self.sites_ty)];
        self.define(id, cx, params, MTy::Ptr(HeapKind::Variant(outcome)), body);
        (id, outcome)
    }

    fn result_ty(&mut self, ty: MTy) -> MTy {
        MTy::Ptr(HeapKind::Variant(self.result(ty)))
    }

    /// `(image, [fresh], table, sites) -> result`: unwraps `Def` and `Ref`, and
    /// leaves the rest to the body.
    fn rf_fn(&mut self, ty: &Ty, fresh_ok: bool) -> FuncId {
        let ty = &canonical(ty);
        let with_fresh = fresh_ok && matches!(kind(ty), Kind::Record(_));
        if let Some(&id) = self.refreshes.get(&(ty.clone(), with_fresh)) {
            return id;
        }
        let n = self.node_ty;
        let mty = self.m.layouts.lower_ty(&self.m.imports, ty);
        let id = self.reserve();
        self.refreshes.insert((ty.clone(), with_fresh), id);
        let body = self.rf_body(ty, with_fresh);
        let ret = self.result_ty(mty);
        let type_id = self.type_id(ty);
        let mut cx = FnCx::new(Subst::new());
        let image = cx.fresh(n);
        let fresh = with_fresh.then(|| cx.fresh(mty));
        let (table, sites) = (cx.fresh(n), cx.fresh(self.sites_ty));
        let mut params = vec![(image, n)];
        params.extend(fresh.map(|f| (f, mty)));
        params.extend([(table, n), (sites, self.sites_ty)]);
        let call = |image: Local, table: Local| {
            let mut args = vec![local(image)];
            args.extend(fresh.map(local));
            args.extend([local(table), local(sites)]);
            Expr::CallDirect(body, args)
        };

        let (ident, address) = (cx.fresh(MTy::Int), cx.fresh(MTy::Int));
        let reshaped = self.reshaped(&mut cx, mty);
        let found = {
            let value = Expr::Retain(address, mty);
            let ok = self.ok(mty, value, local(table));
            Expr::lets(
                vec![
                    (ident, Expr::Payload(image, REF, 0)),
                    (
                        address,
                        Expr::CallDirect(
                            self.lookup,
                            vec![local(table), local(ident), int(type_id)],
                        ),
                    ),
                ],
                Self::if_(
                    Expr::Cmp(CmpOp::Ge, boxed(local(address)), boxed(int(0))),
                    ok,
                    reshaped,
                ),
            )
        };
        let (def_id, inner, result, value, table2, at, entry) = (
            cx.fresh(MTy::Int),
            cx.fresh(n),
            cx.fresh(ret),
            cx.fresh(mty),
            cx.fresh(n),
            cx.fresh(MTy::Int),
            cx.fresh(n),
        );
        let entered = {
            let entry_node = self.node(ENTRY, vec![local(def_id), local(at), int(type_id)]);
            let table_out = self.cons(local(entry), local(table2));
            let ok = self.ok(mty, local(value), table_out);
            let failed = self.forward(mty, result);
            let rebuilt = Expr::lets(
                vec![
                    (value, Expr::Payload(result, REFRESHED, 0)),
                    (table2, Expr::Payload(result, REFRESHED, 1)),
                    (at, Expr::Addr(value)),
                    (entry, entry_node),
                ],
                ok,
            );
            Expr::lets(
                vec![
                    (def_id, Expr::Payload(image, DEF, 0)),
                    (inner, Expr::Payload(image, DEF, 1)),
                    (result, call(inner, table)),
                ],
                Self::switch(result, vec![(REFRESHED, rebuilt)], failed),
            )
        };
        let out = Self::switch(
            image,
            vec![(REF, found), (DEF, entered)],
            call(image, table),
        );
        self.define(id, cx, params, ret, out);
        id
    }

    /// `Fail` with the reason `reshaped`.
    fn reshaped(&mut self, cx: &mut FnCx, ty: MTy) -> Expr {
        let reason = self.reason(cx, &[Part::Text("reshaped")]);
        self.fail(ty, reason)
    }

    fn rf_body(&mut self, ty: &Ty, with_fresh: bool) -> FuncId {
        let ty = &canonical(ty);
        if let Some(&id) = self.rf_bodies.get(&(ty.clone(), with_fresh)) {
            return id;
        }
        let n = self.node_ty;
        let mty = self.m.layouts.lower_ty(&self.m.imports, ty);
        let id = self.reserve();
        self.rf_bodies.insert((ty.clone(), with_fresh), id);
        let ret = self.result_ty(mty);
        let mut cx = FnCx::new(Subst::new());
        let image = cx.fresh(n);
        let fresh = with_fresh.then(|| cx.fresh(mty));
        let (table, sites) = (cx.fresh(n), cx.fresh(self.sites_ty));
        let mut params = vec![(image, n)];
        params.extend(fresh.map(|f| (f, mty)));
        params.extend([(table, n), (sites, self.sites_ty)]);
        let frame = Frame {
            image,
            fresh,
            table,
            sites,
        };
        let body = match kind(ty) {
            Kind::Record(fields) => self.rf_record(&mut cx, ty, &fields, &frame),
            Kind::Variant(tags) => self.rf_variant(&mut cx, ty, &tags, &frame),
            Kind::List(item) => self.rf_list(&mut cx, ty, &item, &frame),
            _ => unreachable!("only heap values have a refresh body"),
        };
        self.define(id, cx, params, ret, body);
        id
    }

    fn rf_record(
        &mut self,
        cx: &mut FnCx,
        ty: &Ty,
        fields: &[(String, Ty)],
        frame: &Frame,
    ) -> Expr {
        let n = self.node_ty;
        let mty = self.m.layouts.lower_ty(&self.m.imports, ty);
        let MTy::Ptr(HeapKind::Record(layout)) = mty else {
            unreachable!("a record lowers to a record layout");
        };
        let chain = cx.fresh(n);
        let lost = self.lost_methods(fields);
        let verdict = cx.fresh(n);
        let record = RecordCx {
            mty,
            layout,
            fields,
            chain,
            frame,
        };
        let continued = self.rf_fields(cx, &record, 0, Vec::new(), frame.table);
        let failed_methods = self.fail(mty, local(verdict));
        let checked = Expr::lets(
            vec![(verdict, Expr::CallDirect(lost, vec![local(chain)]))],
            Self::switch(verdict, vec![(NIL, continued)], failed_methods),
        );
        let reshaped = self.reshaped(cx, mty);
        Self::switch(
            frame.image,
            vec![(
                REC,
                Expr::lets(vec![(chain, Expr::Payload(frame.image, REC, 0))], checked),
            )],
            reshaped,
        )
    }

    /// `(fields) -> reason or Nil`: names the first method the image has that
    /// the record's type does not.
    fn lost_methods(&mut self, fields: &[(String, Ty)]) -> FuncId {
        let (n, string) = (self.node_ty, MTy::Ptr(HeapKind::Str));
        let id = self.reserve();
        let mut cx = FnCx::new(Subst::new());
        let chain = cx.fresh(n);
        let (field, rest, name, value) = (cx.fresh(n), cx.fresh(n), cx.fresh(string), cx.fresh(n));
        let again = || Expr::TailCall(Callee::Direct(id), vec![local(rest)]);
        let mut known = Expr::Const(Const::Bool(false));
        for (label, _) in fields {
            let text = cx.fresh(string);
            let lit = self.lit(label);
            known = Expr::Let(
                text,
                boxed(lit),
                boxed(Self::if_(
                    Expr::StrEq(name, text),
                    Expr::Const(Const::Bool(true)),
                    known,
                )),
            );
        }
        let gone = self.reason(&mut cx, &[Part::Text("method_lost"), Part::Image(name)]);
        let judged = Self::switch(
            value,
            vec![(METHOD, Self::if_(known, again(), gone))],
            again(),
        );
        let step = Expr::lets(
            vec![
                (field, Expr::Payload(chain, CONS, 0)),
                (rest, Expr::Payload(chain, CONS, 1)),
                (name, Expr::Payload(field, FIELD, 0)),
                (value, Expr::Payload(field, FIELD, 1)),
            ],
            judged,
        );
        let body = Self::switch(chain, vec![(CONS, step)], self.nil());
        self.define(id, cx, vec![(chain, n)], n, body);
        id
    }

    /// The record built from field `i` on, `values` holding the earlier ones.
    fn rf_fields(
        &mut self,
        cx: &mut FnCx,
        record: &RecordCx,
        i: usize,
        mut values: Vec<Expr>,
        table: Local,
    ) -> Expr {
        let mty = record.mty;
        if i == record.fields.len() {
            let built = Expr::AllocRecord(record.layout, values);
            return self.ok(mty, built, local(table));
        }
        let (label, ty) = &record.fields[i];
        if matches!(kind(ty), Kind::Unit) {
            values.push(Expr::Const(Const::Unit));
            return self.rf_fields(cx, record, i + 1, values, table);
        }
        let n = self.node_ty;
        let field_mty = self.m.layouts.lower_ty(&self.m.imports, ty);
        let field_result = self.result_ty(field_mty);
        let (node, result) = (cx.fresh(n), cx.fresh(field_result));
        let fresh_field = record.frame.fresh.map(|f| Expr::Field(f, i));
        let looked = self.value_res(
            cx,
            &Value {
                node,
                ty,
                label: Some(label),
                fresh: fresh_field,
                table,
                sites: record.frame.sites,
            },
        );
        let (value, table2) = (cx.fresh(field_mty), cx.fresh(n));
        values.push(local(value));
        let rest = self.rf_fields(cx, record, i + 1, values, table2);
        let name = self.lit(label);
        let failed = self.forward(mty, result);
        Expr::lets(
            vec![
                (
                    node,
                    Expr::CallDirect(self.find_field, vec![local(record.chain), name]),
                ),
                (result, looked),
            ],
            Self::switch(
                result,
                vec![(
                    REFRESHED,
                    Expr::lets(
                        vec![
                            (value, Expr::Payload(result, REFRESHED, 0)),
                            (table2, Expr::Payload(result, REFRESHED, 1)),
                        ],
                        rest,
                    ),
                )],
                failed,
            ),
        )
    }

    /// The result of refreshing the image `node` into a value of type `ty`:
    /// `Ok(value, table)` or `Fail(reason)`.
    fn value_res(&mut self, cx: &mut FnCx, v: &Value) -> Expr {
        let ty_mty = self.m.layouts.lower_ty(&self.m.imports, v.ty);
        let (node, table) = (v.node, v.table);
        let accepted: &[u32] = match kind(v.ty) {
            Kind::Int => &[INT],
            Kind::Float => &[FLOAT],
            Kind::Bool => &[BOOL],
            Kind::Str => &[STR],
            Kind::Func => &[METHOD],
            Kind::Record(_) => &[REC, DEF, REF],
            Kind::Variant(_) => &[VAR, DEF, REF],
            Kind::List(_) => &[LIST, DEF, REF],
            Kind::Unit => unreachable!("a Unit slot takes nothing from the image"),
        };
        let mut arms = Vec::new();
        for tag in (0..TAGS).filter(|t| !accepted.contains(t)) {
            let arm = match (tag, v.label) {
                (NIL, _) => self.missing(cx, v, ty_mty),
                (METHOD, Some(label)) => {
                    let reason = self.reason(cx, &[Part::Text("method_lost"), Part::Text(label)]);
                    self.fail(ty_mty, reason)
                }
                _ => self.mismatch(cx, v, ty_mty),
            };
            arms.push((tag, arm));
        }
        let accept = match kind(v.ty) {
            Kind::Int => self.payload_ok(ty_mty, node, INT, table),
            Kind::Float => self.payload_ok(ty_mty, node, FLOAT, table),
            Kind::Bool => self.payload_ok(ty_mty, node, BOOL, table),
            Kind::Str => self.payload_ok(ty_mty, node, STR, table),
            Kind::Func => self.rebind(cx, v, ty_mty),
            Kind::Record(_) | Kind::Variant(_) | Kind::List(_) => {
                let fresh = v
                    .fresh
                    .clone()
                    .filter(|_| matches!(kind(v.ty), Kind::Record(_)));
                let child = self.rf_fn(v.ty, fresh.is_some());
                let mut args = vec![local(node)];
                args.extend(fresh);
                args.extend([local(table), local(v.sites)]);
                Expr::CallDirect(child, args)
            }
            Kind::Unit => unreachable!("handled above"),
        };
        Self::switch(node, arms, accept)
    }

    fn payload_ok(&mut self, ty: MTy, node: Local, tag: u32, table: Local) -> Expr {
        self.ok(ty, Expr::Payload(node, tag, 0), local(table))
    }

    /// What a field the image lacks becomes: `fresh`'s value if the record has
    /// a fresh counterpart, else a reason to reset.
    fn missing(&mut self, cx: &mut FnCx, v: &Value, ty: MTy) -> Expr {
        match (v.label, &v.fresh) {
            (Some(label), _) if matches!(kind(v.ty), Kind::Func) => {
                let reason = self.reason(cx, &[Part::Text("method_added"), Part::Text(label)]);
                self.fail(ty, reason)
            }
            (Some(_), Some(fresh)) => self.ok(ty, fresh.clone(), local(v.table)),
            (Some(label), None) => {
                let reason = self.reason(cx, &[Part::Text("field_added"), Part::Text(label)]);
                self.fail(ty, reason)
            }
            (None, _) => self.reshaped(cx, ty),
        }
    }

    fn mismatch(&mut self, cx: &mut FnCx, v: &Value, ty: MTy) -> Expr {
        let Some(label) = v.label else {
            return self.reshaped(cx, ty);
        };
        let old = cx.fresh(MTy::Ptr(HeapKind::Str));
        let reason = self.reason(
            cx,
            &[
                Part::Text("type_changed"),
                Part::Text(label),
                Part::Local(old),
                Part::Text(type_name(v.ty)),
            ],
        );
        let failed = self.fail(ty, reason);
        Expr::Let(
            old,
            boxed(Expr::CallDirect(self.kind_name, vec![local(v.node)])),
            boxed(failed),
        )
    }

    /// A method the image holds, rebound to the new program's closure for its
    /// site, if the key is unique and the closure captures only top-level names.
    fn rebind(&mut self, cx: &mut FnCx, v: &Value, ty: MTy) -> Expr {
        let label = v.label.expect("a method is a record field");
        let string = MTy::Ptr(HeapKind::Str);
        let binding = cx.fresh(string);
        let names = self.names;
        let mut bindings: Vec<&str> = Vec::new();
        for site in &names.sites {
            if site.label == label && !bindings.contains(&site.binding.as_str()) {
                bindings.push(&site.binding);
            }
        }
        let mut out = {
            let known = Expr::CallDirect(self.known_binding, vec![local(binding)]);
            let lost = self.reason(cx, &[Part::Text("method_lost"), Part::Text(label)]);
            let lost = self.fail(ty, lost);
            let gone = self.reason(cx, &[Part::Text("binding_gone"), Part::Image(binding)]);
            let gone = self.fail(ty, gone);
            Self::if_(known, lost, gone)
        };
        for name in bindings.into_iter().rev() {
            let sites: Vec<&Site> = names
                .sites
                .iter()
                .filter(|s| s.binding == name && s.label == label)
                .collect();
            let action = match sites.as_slice() {
                [only] => match &only.captured {
                    Some(captured) => {
                        let reason = self.reason(
                            cx,
                            &[
                                Part::Text("method_captures"),
                                Part::Text(label),
                                Part::Text(captured),
                            ],
                        );
                        Some(self.fail(ty, reason))
                    }
                    None => self.fits(only, v.ty).then(|| {
                        let slot = self.site_slot(only.expr, v.ty);
                        let closure = Expr::Field(v.sites, slot);
                        self.ok(ty, closure, local(v.table))
                    }),
                },
                _ => {
                    let reason =
                        self.reason(cx, &[Part::Text("ambiguous_site"), Part::Text(label)]);
                    Some(self.fail(ty, reason))
                }
            };
            if let Some(action) = action {
                let text = cx.fresh(string);
                let lit = self.lit(name);
                out = Expr::Let(
                    text,
                    boxed(lit),
                    boxed(Self::if_(Expr::StrEq(binding, text), action, out)),
                );
            }
        }
        Expr::Let(binding, boxed(Expr::Payload(v.node, METHOD, 0)), boxed(out))
    }

    /// Whether `site`'s literal, specialized, has the type `ty`.
    fn fits(&mut self, site: &Site, ty: &Ty) -> bool {
        let lambda_ty = self.m.src.lambdas[&Target::Anon(site.expr)].ty;
        let ty = canonical(ty);
        if !agrees(lambda_ty, &ty, &mut HashMap::new(), &mut HashSet::new()) {
            return false;
        }
        let mut subst = Subst::new();
        match_ty(lambda_ty, &ty, &mut subst);
        self.m.src.ground(lambda_ty, &subst) == ty
    }

    fn site_slot(&mut self, site: ExprId, ty: &Ty) -> usize {
        let key = (site, canonical(ty));
        if let Some(at) = self.site_slots.iter().position(|s| *s == key) {
            return at;
        }
        self.site_slots.push(key);
        self.site_slots.len() - 1
    }

    fn rf_variant(&mut self, cx: &mut FnCx, ty: &Ty, tags: &[(String, Ty)], frame: &Frame) -> Expr {
        let n = self.node_ty;
        let string = MTy::Ptr(HeapKind::Str);
        let mty = self.m.layouts.lower_ty(&self.m.imports, ty);
        let MTy::Ptr(HeapKind::Variant(layout)) = mty else {
            unreachable!("a variant lowers to a variant layout");
        };
        let (name, payload) = (cx.fresh(string), cx.fresh(n));
        let mut out = self.reshaped(cx, mty);
        for (label, payload_ty) in tags.iter().rev() {
            let tag = self.m.layouts.tags[label];
            let slots = payload_fields(payload_ty);
            let target = Payload {
                mty,
                layout,
                tag,
                slots: &slots,
                frame,
            };
            let arm = self.rf_payload(cx, &target, payload, 0, Vec::new(), frame.table);
            let text = cx.fresh(string);
            let lit = self.lit(label);
            out = Expr::Let(
                text,
                boxed(lit),
                boxed(Self::if_(Expr::StrEq(name, text), arm, out)),
            );
        }
        let reshaped = self.reshaped(cx, mty);
        Self::switch(
            frame.image,
            vec![(
                VAR,
                Expr::lets(
                    vec![
                        (name, Expr::Payload(frame.image, VAR, 0)),
                        (payload, Expr::Payload(frame.image, VAR, 1)),
                    ],
                    out,
                ),
            )],
            reshaped,
        )
    }

    /// The variant built from payload slot `i` on of the image chain.
    fn rf_payload(
        &mut self,
        cx: &mut FnCx,
        target: &Payload,
        chain: Local,
        i: usize,
        mut values: Vec<Expr>,
        table: Local,
    ) -> Expr {
        let mty = target.mty;
        if i == target.slots.len() {
            let built = Expr::AllocVariant(target.layout, target.tag, values);
            return self.ok(mty, built, local(table));
        }
        let n = self.node_ty;
        let ty = &target.slots[i];
        let (head, rest) = (cx.fresh(n), cx.fresh(n));
        let reshaped = self.reshaped(cx, mty);
        let loads = vec![
            (head, Expr::Payload(chain, CONS, 0)),
            (rest, Expr::Payload(chain, CONS, 1)),
        ];
        let inner = if matches!(kind(ty), Kind::Unit) {
            values.push(Expr::Const(Const::Unit));
            self.rf_payload(cx, target, rest, i + 1, values, table)
        } else {
            let slot_mty = self.m.layouts.lower_ty(&self.m.imports, ty);
            let slot_result = self.result_ty(slot_mty);
            let result = cx.fresh(slot_result);
            let looked = self.value_res(
                cx,
                &Value {
                    node: head,
                    ty,
                    label: None,
                    fresh: None,
                    table,
                    sites: target.frame.sites,
                },
            );
            let (value, table2) = (cx.fresh(slot_mty), cx.fresh(n));
            values.push(local(value));
            let next = self.rf_payload(cx, target, rest, i + 1, values, table2);
            let failed = self.forward(mty, result);
            Expr::lets(
                vec![(result, looked)],
                Self::switch(
                    result,
                    vec![(
                        REFRESHED,
                        Expr::lets(
                            vec![
                                (value, Expr::Payload(result, REFRESHED, 0)),
                                (table2, Expr::Payload(result, REFRESHED, 1)),
                            ],
                            next,
                        ),
                    )],
                    failed,
                ),
            )
        };
        Self::switch(chain, vec![(CONS, Expr::lets(loads, inner))], reshaped)
    }

    fn rf_list(&mut self, cx: &mut FnCx, list_ty: &Ty, item: &Ty, frame: &Frame) -> Expr {
        let n = self.node_ty;
        let list = self.m.layouts.lower_ty(&self.m.imports, list_ty);
        let MTy::Ptr(HeapKind::Variant(layout)) = list else {
            unreachable!("a list lowers to a variant layout");
        };
        let (link, empty) = (self.m.layouts.tags["Link"], self.m.layouts.tags["Empty"]);
        let reverse = self.reverse_list(list_ty, layout, link);
        let item_mty = self.m.layouts.lower_ty(&self.m.imports, item);
        let ret = self.result_ty(list);
        let walk = self.reserve();
        let mut wcx = FnCx::new(Subst::new());
        let (chain, racc, table) = (wcx.fresh(n), wcx.fresh(list), wcx.fresh(n));
        let sites = wcx.fresh(self.sites_ty);
        let (head, rest) = (wcx.fresh(n), wcx.fresh(n));
        let consed =
            |value: Expr, racc: Local| Expr::AllocVariant(layout, link, vec![value, local(racc)]);
        let step = if matches!(kind(item), Kind::Unit) {
            Expr::TailCall(
                Callee::Direct(walk),
                vec![
                    local(rest),
                    consed(Expr::Const(Const::Unit), racc),
                    local(table),
                    local(sites),
                ],
            )
        } else {
            let item_result = self.result_ty(item_mty);
            let result = wcx.fresh(item_result);
            let looked = self.value_res(
                &mut wcx,
                &Value {
                    node: head,
                    ty: item,
                    label: None,
                    fresh: None,
                    table,
                    sites,
                },
            );
            let (value, table2) = (wcx.fresh(item_mty), wcx.fresh(n));
            let failed = self.forward(list, result);
            Expr::lets(
                vec![(result, looked)],
                Self::switch(
                    result,
                    vec![(
                        REFRESHED,
                        Expr::lets(
                            vec![
                                (value, Expr::Payload(result, REFRESHED, 0)),
                                (table2, Expr::Payload(result, REFRESHED, 1)),
                            ],
                            Expr::TailCall(
                                Callee::Direct(walk),
                                vec![
                                    local(rest),
                                    consed(local(value), racc),
                                    local(table2),
                                    local(sites),
                                ],
                            ),
                        ),
                    )],
                    failed,
                ),
            )
        };
        let finished = {
            let done = Expr::CallDirect(
                reverse,
                vec![local(racc), Expr::AllocVariant(layout, empty, Vec::new())],
            );
            self.ok(list, done, local(table))
        };
        let walked = Self::switch(
            chain,
            vec![(
                CONS,
                Expr::lets(
                    vec![
                        (head, Expr::Payload(chain, CONS, 0)),
                        (rest, Expr::Payload(chain, CONS, 1)),
                    ],
                    step,
                ),
            )],
            finished,
        );
        self.define(
            walk,
            wcx,
            vec![(chain, n), (racc, list), (table, n), (sites, self.sites_ty)],
            ret,
            walked,
        );

        let start = cx.fresh(n);
        let begin = Expr::CallDirect(
            walk,
            vec![
                local(start),
                Expr::AllocVariant(layout, empty, Vec::new()),
                local(frame.table),
                local(frame.sites),
            ],
        );
        let reshaped = self.reshaped(cx, list);
        Self::switch(
            frame.image,
            vec![(
                LIST,
                Expr::lets(vec![(start, Expr::Payload(frame.image, LIST, 0))], begin),
            )],
            reshaped,
        )
    }

    /// `(list, acc) -> list`: the cells of `list` pushed onto `acc` one by one.
    fn reverse_list(&mut self, ty: &Ty, layout: LayoutId, link: u32) -> FuncId {
        if let Some(&id) = self.reversals.get(ty) {
            return id;
        }
        let list = self.m.layouts.lower_ty(&self.m.imports, ty);
        let id = self.reserve();
        self.reversals.insert(ty.clone(), id);
        let Kind::List(item) = kind(ty) else {
            unreachable!("a list type");
        };
        let item_mty = self.m.layouts.lower_ty(&self.m.imports, &item);
        let mut cx = FnCx::new(Subst::new());
        let (l, acc, head, rest) = (
            cx.fresh(list),
            cx.fresh(list),
            cx.fresh(item_mty),
            cx.fresh(list),
        );
        let step = Expr::lets(
            vec![
                (head, Expr::Payload(l, link, 0)),
                (rest, Expr::Payload(l, link, 1)),
            ],
            Expr::TailCall(
                Callee::Direct(id),
                vec![
                    local(rest),
                    Expr::AllocVariant(layout, link, vec![local(head), local(acc)]),
                ],
            ),
        );
        let body = Self::switch(l, vec![(link, step)], local(acc));
        self.define(id, cx, vec![(l, list), (acc, list)], list, body);
        id
    }

    /// The closure `setup` builds for each rebinding target: the literal's
    /// specialization over the top-level values it captures.
    pub(super) fn site_closures(&mut self, root: &mut FnCx) -> Vec<Expr> {
        let mut out = Vec::new();
        for (expr, ty) in self.site_slots.clone() {
            let span = self
                .names
                .sites
                .iter()
                .find(|s| s.expr == expr)
                .map(|s| s.span)
                .expect("a site slot comes from a named site");
            let target = Target::Anon(expr);
            let (func, ty) = self.m.work.request(
                &self.m.src,
                &mut self.m.funcs,
                &root.subst,
                target,
                ty,
                span,
            );
            let captures = self.m.src.lambdas[&target].captures.clone();
            out.push(if captures.is_empty() {
                closure_of(
                    &mut self.m.layouts,
                    &self.m.imports,
                    &mut self.m.funcs,
                    func,
                    &ty,
                )
            } else {
                let values = captures
                    .into_iter()
                    .map(|c: Symbol| variable_value(root, c))
                    .collect();
                Expr::MakeClosure(func, values)
            });
        }
        out
    }
}

/// Whether `match_ty` could instantiate `template` to `actual`: it checks
/// without the assertions `match_ty` makes, since a site's literal is tried
/// against every method field of its name, whatever type that field has.
fn agrees(
    template: &Ty,
    actual: &Ty,
    bound: &mut HashMap<TypeVar, Ty>,
    seen: &mut HashSet<(Ty, Ty)>,
) -> bool {
    match (template, actual) {
        (Ty::Var(v), t) => {
            let t = canonical(t);
            bound.get(v).is_none_or(|prev| *prev == t) && {
                bound.insert(*v, t);
                true
            }
        }
        (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
            !seen.insert((template.clone(), actual.clone()))
                || agrees(&template.unfold_head(), &actual.unfold_head(), bound, seen)
        }
        (Ty::Func(ta, tr), Ty::Func(aa, ar)) => {
            ta.len() == aa.len()
                && ta.iter().zip(aa).all(|(t, a)| agrees(t, a, bound, seen))
                && agrees(tr, ar, bound, seen)
        }
        (Ty::Record(t), Ty::Record(a)) | (Ty::Variant(t), Ty::Variant(a)) => {
            rows_agree(t, a, bound, seen)
        }
        (t, a) => t == a,
    }
}

fn rows_agree(
    template: &Row,
    actual: &Row,
    bound: &mut HashMap<TypeVar, Ty>,
    seen: &mut HashSet<(Ty, Ty)>,
) -> bool {
    let mut rest: Vec<_> = ground_fields(actual).collect();
    let mut row = template;
    loop {
        match row {
            Row::Extend {
                label,
                field,
                rest: next,
                ..
            } => {
                let Some(at) = rest.iter().position(|(l, _)| *l == label) else {
                    return false;
                };
                if !agrees(field, rest.remove(at).1, bound, seen) {
                    return false;
                }
                row = next;
            }
            Row::Maybe {
                label,
                field,
                rest: next,
                ..
            } => {
                if let Some(at) = rest.iter().position(|(l, _)| *l == label)
                    && !agrees(field, rest.remove(at).1, bound, seen)
                {
                    return false;
                }
                row = next;
            }
            Row::Var(_) => return true,
            Row::Empty => return rest.is_empty(),
        }
    }
}

/// The locals a refresh function starts with.
struct Frame {
    image: Local,
    fresh: Option<Local>,
    table: Local,
    sites: Local,
}

struct RecordCx<'r> {
    mty: MTy,
    layout: LayoutId,
    fields: &'r [(String, Ty)],
    chain: Local,
    frame: &'r Frame,
}

/// The variant tag a payload is being rebuilt into.
struct Payload<'r> {
    mty: MTy,
    layout: LayoutId,
    tag: u32,
    slots: &'r [Ty],
    frame: &'r Frame,
}

/// One value to refresh: the image `node`, the type it must become, the field
/// it is (for the reason a reset gives), and what stands in if it is missing.
struct Value<'v> {
    node: Local,
    ty: &'v Ty,
    label: Option<&'v str>,
    fresh: Option<Expr>,
    table: Local,
    sites: Local,
}
