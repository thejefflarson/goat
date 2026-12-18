//! The glue an interactive host calls (ADR 0015): the `update` and `draw`
//! entry points, one event constructor per tag `update` handles, and the walk
//! that encodes `draw`'s picture into one buffer and hands it to the host's
//! `scene.frame` (ADR 0015, second addendum). The host never reads goat's heap, so
//! everything that touches variant tags, payload slots or record layouts lives
//! here, over types the checker has fixed.
//!
//! Both are derived from the host's vocabulary (ADR 0020), not written per
//! tag. A constructor takes the leaves of its host values, left to right, and
//! rebuilds the records around them; a shape encodes as its leaves, with a
//! list as a begin record, one record per element and an end record.

use std::collections::BTreeMap;

use super::{
    FnCx, Funcs, Imports, Layouts, Mono, Subst, field_index, intern_index, positional_fields,
    variant_row,
};
use crate::canon::ground_fields;
use crate::frame::{Calls, Wire, wire_of};
use crate::mir::*;
use goat_checker::Target;
use goat_checker::Vocab;
use goat_checker::ty::Ty;
use goat_checker::vocab::{Leaf, SceneCalls, leaves, shape_leaves};
use std::collections::HashMap;

/// The most shapes plus vertices one frame may stream before it traps.
const PICTURE_BUDGET: i64 = 100_000;

fn local(l: Local) -> Expr {
    Expr::Local(l)
}

fn int(n: i64) -> Expr {
    Expr::Const(Const::Int(n))
}

fn wires(leaves: &[Leaf]) -> Vec<Wire> {
    leaves
        .iter()
        .map(|leaf| wire_of(&leaf.ty).expect("a leaf is a scalar or a string"))
        .collect()
}

/// Append the record of the scene call `name` over `leaves`, held in `locals`.
fn put_record(calls: &mut Calls, name: &str, leaves: &[Leaf], locals: &[Local]) -> Expr {
    let op = FrameItem::Byte(calls.index(name, &wires(leaves)));
    let values = wires(leaves)
        .into_iter()
        .zip(locals)
        .map(|(wire, &x)| match wire {
            Wire::Int => FrameItem::Int(x),
            Wire::Float => FrameItem::Float(x),
            Wire::Bool => FrameItem::Bool(x),
            Wire::Str => FrameItem::Str(x),
        });
    Expr::Frame(FrameOp::Put(std::iter::once(op).chain(values).collect()))
}

/// Take one from `budget`, trapping first if none is left.
fn spend(budget: Local, body: impl FnOnce(Expr) -> Expr) -> Expr {
    let left = Expr::BinInt(IntOp::Sub, Box::new(local(budget)), Box::new(int(1)));
    Expr::If(
        Box::new(Expr::Cmp(
            CmpOp::Le,
            Box::new(local(budget)),
            Box::new(int(0)),
        )),
        Box::new(Expr::Trap("this picture has too many shapes".into())),
        Box::new(body(left)),
    )
}

/// `Switch` on `scrutinee`; the last arm doubles as the default.
fn switch_on(scrutinee: Local, mut arms: Vec<(u32, Expr)>) -> Expr {
    let default = arms
        .pop()
        .map_or_else(|| Expr::Trap("no arm matches".into()), |(_, arm)| arm);
    Expr::Switch(scrutinee, arms, Box::new(default))
}

impl Mono<'_> {
    /// The host-facing functions of an interactive program, whose root type
    /// `root_ty` is the record of its `draw`, `init` and `update`.
    pub(super) fn interactive(
        &mut self,
        root_ty: &Ty,
        reload: Reload,
        sites_slot: usize,
    ) -> Interactive {
        let Ty::Record(row) = root_ty else {
            unreachable!("an interactive root is a record");
        };
        let fields: Vec<(&String, &Ty)> = crate::canon::ground_fields(row).collect();
        let slot = |label: &str| {
            fields
                .iter()
                .position(|(l, _)| *l == label)
                .expect("the root record holds init, update and draw")
        };
        let (draw_slot, init_slot, update_slot) = (slot("draw"), slot("init"), slot("update"));
        let (Ty::Func(update_args, _), Ty::Func(_, shapes_ty)) =
            (fields[update_slot].1, fields[draw_slot].1)
        else {
            unreachable!("the checker makes update and draw functions");
        };
        let model = self.layouts.lower_ty(&self.imports, &update_args[0]);
        let event = self.layouts.lower_ty(&self.imports, &update_args[1]);
        let update_closure = self.layouts.lower_ty(&self.imports, fields[update_slot].1);
        let draw_closure = self.layouts.lower_ty(&self.imports, fields[draw_slot].1);
        let MTy::Ptr(HeapKind::Closure(update_sig)) = update_closure else {
            unreachable!("function type lowers to a closure");
        };
        let update_ret = self.layouts.sigs[update_sig.0 as usize].ret;
        let (closure, model_local, event_local) = (Local(0), Local(1), Local(2));
        let update = self.funcs.push(Func {
            params: vec![
                (closure, update_closure),
                (model_local, model),
                (event_local, event),
            ],
            env: None,
            ret: update_ret,
            body: Expr::CallClosure(
                Box::new(local(closure)),
                vec![local(model_local), local(event_local)],
            ),
            locals: BTreeMap::new(),
        });
        let events = self.event_ctors(&update_args[1]);
        let draw = draw_func(
            &mut self.layouts,
            &mut self.imports,
            &mut self.funcs,
            self.src.vocab,
            draw_closure,
            model,
            shapes_ty,
        );
        Interactive {
            draw_slot,
            init_slot,
            update_slot,
            update,
            draw,
            events,
            model,
            sites_slot,
            reload,
        }
    }

    fn event_ctors(&mut self, event_ty: &Ty) -> Vec<EventCtor> {
        let MTy::Ptr(HeapKind::Variant(layout)) = self.layouts.lower_ty(&self.imports, event_ty)
        else {
            unreachable!("an event is a variant");
        };
        let payloads: Vec<(String, Ty)> = ground_fields(&variant_row(event_ty))
            .map(|(label, payload)| (label.clone(), payload.clone()))
            .collect();
        let vocab = self.src.vocab;
        let mut ctors = Vec::new();
        for (label, payload) in payloads {
            let tag = self.layouts.tags[&label];
            let event = vocab
                .event(&label)
                .expect("the checker admits only events the host sends");
            let wire = event.decode.as_ref().map_or(&event.payload, |d| &d.wire);
            let mut cx = FnCx::new(Subst::new());
            let mut params = Vec::new();
            let mut values = HashMap::new();
            for leaf in leaves(wire).expect("the host's event values are flat") {
                let ty = self.layouts.lower_ty(&self.imports, &leaf.ty);
                let param = cx.fresh(ty);
                params.push((param, ty));
                values.insert(leaf.path, param);
            }
            let body = if payload == Ty::Unit {
                Expr::AllocVariant(layout, tag, Vec::new())
            } else {
                let wire_ty = self.src.ground(wire, &Subst::new());
                let mut value = assemble(
                    &mut self.layouts,
                    &self.imports,
                    &wire_ty,
                    &mut Vec::new(),
                    &values,
                );
                if let Some(decode) = &event.decode {
                    let decoder = self.decoder(&decode.function);
                    value = Expr::CallDirect(decoder, vec![value]);
                }
                match value {
                    Expr::Local(_) => Expr::AllocVariant(layout, tag, vec![value]),
                    _ => {
                        let held = cx.fresh(self.layouts.lower_ty(&self.imports, &payload));
                        Expr::lets(
                            vec![(held, value)],
                            Expr::AllocVariant(layout, tag, vec![local(held)]),
                        )
                    }
                }
            };
            let ret = MTy::Ptr(HeapKind::Variant(layout));
            let func = self.funcs.push(cx.into_func(params, None, ret, body));
            ctors.push(EventCtor { label, func });
        }
        ctors
    }

    /// The host's decoder `function`, specialized at the type its vocabulary
    /// gives it.
    fn decoder(&mut self, function: &str) -> FuncId {
        let decoders = self.src.decoders;
        let decoder = decoders
            .iter()
            .find(|d| d.function == function)
            .expect("lowering binds every decoder the vocabulary names");
        let scope = Subst::new();
        let use_ty = self
            .src
            .ground(&self.src.typed.node_types[&decoder.binding.use_id], &scope);
        let target = Target::Named(decoder.symbol);
        self.work
            .request(
                &self.src,
                &mut self.funcs,
                &scope,
                target,
                use_ty,
                decoder.binding.span,
            )
            .0
    }
}

/// The value of the ground type `ty` whose leaf at each path is in
/// `values`: records are rebuilt around them in layout order.
fn assemble(
    layouts: &mut Layouts,
    imports: &Imports,
    ty: &Ty,
    path: &mut Vec<String>,
    values: &HashMap<Vec<String>, Local>,
) -> Expr {
    let Ty::Record(row) = ty else {
        return local(values.get(path.as_slice()).copied().unwrap_or_else(|| {
            unreachable!("the host's event values cover every leaf of the payload")
        }));
    };
    let MTy::Ptr(HeapKind::Record(layout)) = layouts.lower_ty(imports, ty) else {
        unreachable!("a record lowers to a record layout");
    };
    let fields: Vec<(String, Ty)> = ground_fields(row)
        .map(|(label, field)| (label.clone(), field.clone()))
        .collect();
    let slots = fields
        .into_iter()
        .map(|(label, field)| {
            path.push(label);
            let slot = assemble(layouts, imports, &field, path, values);
            path.pop();
            slot
        })
        .collect();
    Expr::AllocRecord(layout, slots)
}

/// `(closure, model) -> Unit`: run `draw`, encode the shapes it returns
/// into the frame buffer, and hand the buffer to `scene.frame` between
/// `scene.begin` and `scene.end`. The shapes are dropped when the walk is
/// done.
fn draw_func(
    layouts: &mut Layouts,
    imports: &mut Imports,
    funcs: &mut Funcs,
    vocab: &Vocab,
    closure_ty: MTy,
    model_ty: MTy,
    shapes_ty: &Ty,
) -> FuncId {
    let mut calls = Calls::default();
    let walk = shapes_walk(layouts, imports, funcs, vocab, shapes_ty, &mut calls);
    let begin = scene(imports, "begin");
    let end = scene(imports, "end");
    let mut cx = FnCx::new(Subst::new());
    let shapes_mty = layouts.lower_ty(imports, shapes_ty);
    let (closure, model, shapes) = (
        cx.fresh(closure_ty),
        cx.fresh(model_ty),
        cx.fresh(shapes_mty),
    );
    let frame = |op| Expr::Frame(op);
    let mut steps = vec![
        (
            shapes,
            Expr::CallClosure(Box::new(local(closure)), vec![local(model)]),
        ),
        (cx.fresh(MTy::Unit), Expr::CallForeign(begin, Vec::new())),
    ];
    if let Some(walk) = walk {
        let header = DataId(intern_index(&mut layouts.data, calls.header()) as u32);
        steps.extend([
            (cx.fresh(MTy::Unit), frame(FrameOp::Reset)),
            (
                cx.fresh(MTy::Unit),
                frame(FrameOp::Put(vec![FrameItem::Lit(header)])),
            ),
            (
                cx.fresh(MTy::Unit),
                Expr::CallDirect(walk, vec![local(shapes), int(PICTURE_BUDGET)]),
            ),
            (cx.fresh(MTy::Unit), frame(FrameOp::Present)),
        ]);
    }
    steps.push((cx.fresh(MTy::Unit), Expr::CallForeign(end, Vec::new())));
    let body = Expr::lets(steps, Expr::Const(Const::Unit));
    funcs.push(cx.into_func(
        vec![(closure, closure_ty), (model, model_ty)],
        None,
        MTy::Unit,
        body,
    ))
}

/// `(shapes, budget) -> Unit`, if the picture can hold any shape.
fn shapes_walk(
    layouts: &mut Layouts,
    imports: &Imports,
    funcs: &mut Funcs,
    vocab: &Vocab,
    shapes_ty: &Ty,
    calls: &mut Calls,
) -> Option<FuncId> {
    let (item, link) = list_item(layouts, shapes_ty)?;
    // An empty picture leaves the item type unconstrained.
    let Ty::Variant(_) = item.unfold_head() else {
        return None;
    };
    let list = layouts.lower_ty(imports, shapes_ty);
    let shape = shape_func(layouts, imports, funcs, vocab, &item, calls);

    let id = funcs.reserve();
    let mut cx = FnCx::new(Subst::new());
    let (shapes, budget) = (cx.fresh(list), cx.fresh(MTy::Int));
    let item_ty = layouts.lower_ty(imports, &item);
    let (head, rest, left) = (cx.fresh(item_ty), cx.fresh(list), cx.fresh(MTy::Int));
    let step = spend(budget, |remaining| {
        Expr::lets(
            vec![
                (head, Expr::Payload(shapes, link, 0)),
                (rest, Expr::Payload(shapes, link, 1)),
                (left, Expr::CallDirect(shape, vec![local(head), remaining])),
            ],
            Expr::TailCall(Callee::Direct(id), vec![local(rest), local(left)]),
        )
    });
    let body = Expr::Switch(
        shapes,
        vec![(link, step)],
        Box::new(Expr::Const(Const::Unit)),
    );
    let params = vec![(shapes, list), (budget, MTy::Int)];
    funcs.define(id, cx.into_func(params, None, MTy::Unit, body));
    Some(id)
}

/// `(shape, budget) -> budget`: encode one shape, returning what its
/// vertices left of the budget.
fn shape_func(
    layouts: &mut Layouts,
    imports: &Imports,
    funcs: &mut Funcs,
    vocab: &Vocab,
    shape_ty: &Ty,
    calls: &mut Calls,
) -> FuncId {
    let kind = layouts.lower_ty(imports, shape_ty);
    let payloads: Vec<(String, Ty)> = ground_fields(&variant_row(shape_ty))
        .map(|(label, payload)| (label.clone(), payload.clone()))
        .collect();
    let id = funcs.reserve();
    let mut cx = FnCx::new(Subst::new());
    let (shape, budget) = (cx.fresh(kind), cx.fresh(MTy::Int));
    let mut arms = Vec::new();
    for (label, payload) in &payloads {
        let tag = layouts.tags[label];
        let spec = vocab
            .shape(label)
            .expect("the checker admits only shapes the host draws");
        let streamed = shape_leaves(&spec.payload).expect("the host's shape is flat");
        let record = cx.fresh(layouts.lower_ty(imports, payload));
        let mut steps = vec![(record, Expr::Payload(shape, tag, 0))];
        let head = read_leaves(
            layouts,
            imports,
            &mut cx,
            &mut steps,
            record,
            payload,
            &streamed.head,
        );
        let body = match (&spec.scene, &streamed.list) {
            (SceneCalls::Call(name), _) => {
                let put = put_record(calls, name, &streamed.head, &head);
                steps.push((cx.fresh(MTy::Unit), put));
                local(budget)
            }
            (
                SceneCalls::Stream {
                    begin,
                    element,
                    end,
                },
                Some(list),
            ) => {
                let points_ty = field_ty(payload, &list.field);
                let points = cx.fresh(layouts.lower_ty(imports, &points_ty));
                let left = cx.fresh(MTy::Int);
                let walk = points_walk(
                    layouts,
                    imports,
                    funcs,
                    &points_ty,
                    element,
                    &list.element,
                    calls,
                );
                let slot = slot(payload, &list.field);
                steps.push((points, Expr::Field(record, slot)));
                let put = put_record(calls, begin, &streamed.head, &head);
                steps.push((cx.fresh(MTy::Unit), put));
                let walked = match walk {
                    Some(walk) => Expr::CallDirect(walk, vec![local(points), local(budget)]),
                    None => local(budget),
                };
                steps.push((left, walked));
                let put = put_record(calls, end, &[], &[]);
                steps.push((cx.fresh(MTy::Unit), put));
                local(left)
            }
            (SceneCalls::Stream { .. }, None) => {
                unreachable!("a streamed shape holds a list")
            }
        };
        arms.push((tag, Expr::lets(steps, body)));
    }
    let params = vec![(shape, kind), (budget, MTy::Int)];
    funcs.define(
        id,
        cx.into_func(params, None, MTy::Int, switch_on(shape, arms)),
    );
    id
}

/// `(points, budget) -> budget`: one `<element>` record per element, if
/// the list can hold any.
fn points_walk(
    layouts: &mut Layouts,
    imports: &Imports,
    funcs: &mut Funcs,
    points_ty: &Ty,
    element: &str,
    leaves: &[Leaf],
    calls: &mut Calls,
) -> Option<FuncId> {
    let (point, link) = list_item(layouts, points_ty)?;
    let list = layouts.lower_ty(imports, points_ty);
    let id = funcs.reserve();
    let mut cx = FnCx::new(Subst::new());
    let (points, budget) = (cx.fresh(list), cx.fresh(MTy::Int));
    let point_ty = layouts.lower_ty(imports, &point);
    let (head, rest) = (cx.fresh(point_ty), cx.fresh(list));
    let mut steps = vec![
        (head, Expr::Payload(points, link, 0)),
        (rest, Expr::Payload(points, link, 1)),
    ];
    let args = read_leaves(layouts, imports, &mut cx, &mut steps, head, &point, leaves);
    steps.push((
        cx.fresh(MTy::Unit),
        put_record(calls, element, leaves, &args),
    ));
    let step = spend(budget, |remaining| {
        Expr::lets(
            steps,
            Expr::TailCall(Callee::Direct(id), vec![local(rest), remaining]),
        )
    });
    let body = Expr::Switch(points, vec![(link, step)], Box::new(local(budget)));
    let params = vec![(points, list), (budget, MTy::Int)];
    funcs.define(id, cx.into_func(params, None, MTy::Int, body));
    Some(id)
}

/// The locals holding each of `leaves` in `record`, whose ground type is
/// `record_ty`, read by `steps`.
fn read_leaves(
    layouts: &mut Layouts,
    imports: &Imports,
    cx: &mut FnCx,
    steps: &mut Vec<(Local, Expr)>,
    record: Local,
    record_ty: &Ty,
    leaves: &[Leaf],
) -> Vec<Local> {
    leaves
        .iter()
        .map(|leaf| {
            let (mut holder, mut holder_ty) = (record, record_ty.clone());
            for label in &leaf.path {
                let ty = field_ty(&holder_ty, label);
                let next = cx.fresh(layouts.lower_ty(imports, &ty));
                steps.push((next, Expr::Field(holder, slot(&holder_ty, label))));
                (holder, holder_ty) = (next, ty);
            }
            holder
        })
        .collect()
}

/// The element type and `Link` tag of a list type that can have elements.
fn list_item(layouts: &Layouts, list_ty: &Ty) -> Option<(Ty, u32)> {
    let row = variant_row(list_ty);
    let (_, link) = ground_fields(&row).find(|(label, _)| *label == "Link")?;
    let item = positional_fields(link)?.into_iter().next()?;
    Some((item, layouts.tags["Link"]))
}

fn field_ty(record_ty: &Ty, label: &str) -> Ty {
    let Ty::Record(row) = record_ty.unfold_head() else {
        unreachable!("a shape payload is a record");
    };
    ground_fields(&row)
        .find(|(l, _)| *l == label)
        .map(|(_, ty)| ty.clone())
        .expect("the checker gives each shape its fields")
}

fn slot(record_ty: &Ty, label: &str) -> usize {
    let Ty::Record(row) = record_ty.unfold_head() else {
        unreachable!("a shape payload is a record");
    };
    field_index(&row, label)
}

/// The import `scene.name`, which takes nothing, registered on first use.
fn scene(imports: &mut Imports, name: &str) -> ForeignId {
    imports.register(ForeignFn {
        module: "scene".into(),
        name: name.into(),
        params: Vec::new(),
        ret: MTy::Unit,
    })
}
