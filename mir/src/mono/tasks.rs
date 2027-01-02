//! `channel`, `bounded_channel` and `spawn` (ADR 0048) on a host that runs a task to the end when
//! it is spawned: the interpreter, wasm and LLVM backends here.
//!
//! A handle is a record of closures. A channel's closures share a cell, a record of one field
//! that holds the waiting messages as the prelude's `queue_*` functions keep them; `send` and
//! `receive` replace the field with `SetField`, the one node that mutates. `spawn` calls the task
//! at once, so a task's handle holds `Ok` of its result already and its two functions hand that
//! back. A
//! `send` that finds the channel full, or a `receive` that finds it empty, would wait for a task
//! that cannot run, so it traps with the message of a program that is stuck.

use super::{FnCx, Mono, Subst};

mod threads;
use crate::canon::ground_fields;
use crate::mir::{Const, DataId, Env, Expr, ForeignId, FuncId, HeapKind, Local, MTy};
use goat_checker::hir::{Builtin, Span};
use goat_checker::ty::{Row, Ty};
use goat_checker::{GoatError, Target};
use std::collections::BTreeSet;
use std::sync::Arc;

const RECEIVE: &str = "receive";
const SEND: &str = "send";
const TRY_RECEIVE: &str = "try_receive";

/// The prelude functions a channel's methods call, at the channel's message type.
struct Queue {
    new: FuncId,
    put: FuncId,
    is_empty: FuncId,
    first: FuncId,
    rest: FuncId,
    peek: FuncId,
}

/// The host's call that stops a program waiting for what nothing can bring, and the words it
/// stops with.
#[derive(Clone, Copy)]
struct Stuck {
    call: ForeignId,
    words: DataId,
    /// `queue_is_full`, so a `send` with no room says it is waiting before `queue_put` traps.
    is_full: FuncId,
}

fn local(x: Local) -> Expr {
    Expr::Local(x)
}

fn field(cell: Local) -> Expr {
    Expr::Field(cell, 0)
}

impl Mono<'_> {
    /// The function that makes the handle `builtin` returns, at the type `ty` of its use. A call
    /// of the built-in is a call of this, and a use as a value is a closure over it.
    pub(super) fn task_fn(&mut self, builtin: Builtin, ty: &Ty, span: Span) -> FuncId {
        if let Some(&id) = self.funcs.tasks.get(&(builtin, ty.clone())) {
            return id;
        }
        let id = self.funcs.reserve();
        self.funcs.tasks.insert((builtin, ty.clone()), id);
        let Ty::Func(tys, handle) = ty else {
            unreachable!("a task built-in has a function type");
        };
        let mut cx = FnCx::new(Subst::new());
        let params: Vec<(Local, MTy)> = tys
            .iter()
            .map(|p| {
                let mty = self.lower_ty(p);
                (cx.fresh(mty), mty)
            })
            .collect();
        let ret = self.lower_ty(handle);
        let methods: Vec<(String, Ty)> = match handle.unfold_head() {
            Ty::Record(row) => ground_fields(&row)
                .map(|(l, t)| (l.clone(), t.clone()))
                .collect(),
            _ => unreachable!("a handle is a record"),
        };
        let message = match methods.iter().find(|(label, _)| label == RECEIVE) {
            Some((_, Ty::Func(_, message))) => (**message).clone(),
            _ => unreachable!("a handle has a `receive`"),
        };
        let threads = self.src.threads;
        let caught = self.src.caught;
        let body = match (builtin, params.first()) {
            (Builtin::Spawn, Some(&(task, task_ty))) => {
                let finished = self.task_finished(&tys[0], &message, span);
                let task = (task, task_ty, finished);
                if threads || caught {
                    self.spawn_body(&mut cx, task, (&methods, handle), &message, span)
                } else {
                    self.task_body(&mut cx, task, (&methods, handle), &message, span)
                }
            }
            (_, limit) => {
                let limit = limit.map_or(Expr::Const(Const::Int(-1)), |&(limit, _)| local(limit));
                if threads {
                    self.thread_channel_body(&mut cx, limit, (&methods, handle), &message, span)
                } else {
                    self.channel_body(&mut cx, limit, (&methods, handle), &message, span)
                }
            }
        };
        self.funcs.define(id, cx.into_func(params, None, ret, body));
        id
    }

    /// The prelude function `name` at the ground type `use_ty`.
    fn prelude_fn(&mut self, name: &str, use_ty: Ty, span: Span) -> (FuncId, Ty) {
        let Some(&symbol) = self.src.prelude.get(name) else {
            self.work.errors.push(GoatError::new(
                span,
                format!("`channel` needs the prelude's `{name}`, which this program doesn't have"),
            ));
            return (FuncId(0), Ty::Unit);
        };
        self.request(&Subst::new(), Target::Named(symbol), use_ty, span)
    }

    /// `task_finished` at the type of `task`, a `() -> a`, answering `outcome`.
    fn task_finished(&mut self, task: &Ty, outcome: &Ty, span: Span) -> FuncId {
        let Ty::Func(_, value) = task.unfold_head() else {
            unreachable!("a task is a function");
        };
        let use_ty = Ty::Func(vec![(*value).clone()], Arc::new(outcome.clone()));
        self.prelude_fn("task_finished", use_ty, span).0
    }

    /// `queue_new` at the message type, and the type of the queue it makes.
    fn queue_new(&mut self, message: &Ty, span: Span) -> (FuncId, Ty) {
        let Some(&symbol) = self.src.prelude.get("queue_new") else {
            return self.prelude_fn("queue_new", Ty::Unit, span);
        };
        let template = self.src.lambdas[&Target::Named(symbol)].ty;
        let mut free = BTreeSet::new();
        template.free_vars(&mut free);
        let subst: Subst = free
            .into_iter()
            .filter(|v| !self.src.typed.number_vars.contains(v))
            .map(|v| (v, message.clone()))
            .collect();
        let use_ty = self.src.ground(template, &subst);
        let (id, use_ty) = self.prelude_fn("queue_new", use_ty, span);
        let Ty::Func(_, queue) = use_ty else {
            unreachable!("`queue_new` is a function");
        };
        (id, (*queue).clone())
    }

    /// A function whose environment holds one capture of type `capture` and which takes the
    /// parameters of the closure type `ty`. `build` writes its body from the parameters and the
    /// capture, which it reads with `Capture(0)`.
    fn method_fn(
        &mut self,
        ty: &Ty,
        capture: MTy,
        build: impl FnOnce(&mut Self, &mut FnCx, &[Local], MTy) -> Expr,
    ) -> FuncId {
        let MTy::Ptr(HeapKind::Closure(sig)) = self.lower_ty(ty) else {
            unreachable!("a method is a closure");
        };
        let sig_ty = self.layouts.sigs[sig.0 as usize].clone();
        let mut cx = FnCx::new(Subst::new());
        let params: Vec<(Local, MTy)> = sig_ty.params.iter().map(|&t| (cx.fresh(t), t)).collect();
        let env = cx.fresh(MTy::Ptr(HeapKind::Closure(sig)));
        let locals: Vec<Local> = params.iter().map(|&(l, _)| l).collect();
        let body = build(self, &mut cx, &locals, sig_ty.ret);
        let env = Env {
            local: env,
            sig,
            captures: vec![capture],
        };
        self.funcs
            .push(cx.into_func(params, Some(env), sig_ty.ret, body))
    }

    /// The prelude functions a channel's methods call at `message`'s type, and the type of the
    /// queue they keep.
    fn queue_fns(&mut self, methods: &[(String, Ty)], message: &Ty, span: Span) -> (Queue, Ty) {
        let (new, queue_ty) = self.queue_new(message, span);
        let Some((_, Ty::Func(_, lookup))) = methods.iter().find(|(label, _)| label == TRY_RECEIVE)
        else {
            unreachable!("a channel has a `try_receive`");
        };
        let func = |params: Vec<Ty>, ret: &Ty| Ty::Func(params, Arc::new(ret.clone()));
        let (queue, a) = (&queue_ty, message);
        let [put, is_empty, first, rest, peek] = [
            ("queue_put", func(vec![queue.clone(), a.clone()], queue)),
            ("queue_is_empty", func(vec![queue.clone()], &Ty::Bool)),
            ("queue_first", func(vec![queue.clone()], a)),
            ("queue_rest", func(vec![queue.clone()], queue)),
            ("queue_peek", func(vec![queue.clone()], lookup)),
        ]
        .map(|(name, ty)| self.prelude_fn(name, ty, span).0);
        let queue = Queue {
            new,
            put,
            is_empty,
            first,
            rest,
            peek,
        };
        (queue, queue_ty)
    }

    /// A new channel: its queue, a cell holding it, and the record of the three closures over the
    /// cell.
    fn channel_body(
        &mut self,
        cx: &mut FnCx,
        limit: Expr,
        (methods, handle): (&[(String, Ty)], &Ty),
        message: &Ty,
        span: Span,
    ) -> Expr {
        let (queue, queue_ty) = self.queue_fns(methods, message, span);
        let queue_mty = self.lower_ty(&queue_ty);
        let cell_ty = self.src.ground(
            &Ty::Record(Row::of([("queue".to_string(), queue_ty.clone())])),
            &Subst::new(),
        );
        let cell_mty = self.lower_ty(&cell_ty);
        let MTy::Ptr(HeapKind::Record(cell_layout)) = cell_mty else {
            unreachable!("a cell is a record");
        };
        let (queue_local, cell_local) = (cx.fresh(queue_mty), cx.fresh(cell_mty));
        let waiting = self.src.waiting;
        let stuck = self.src.caught.then(|| {
            let is_full = Ty::Func(vec![queue_ty.clone()], Arc::new(Ty::Bool));
            Stuck {
                call: self.host_call("stuck", vec![MTy::Ptr(HeapKind::Str)], MTy::Unit),
                words: self.layouts.intern(waiting),
                is_full: self.prelude_fn("queue_is_full", is_full, span).0,
            }
        });
        let closures = methods
            .iter()
            .map(|(label, ty)| {
                let message = self.lower_ty(message);
                let id = self.method_fn(ty, cell_mty, |_, cx, params, ret| {
                    channel_method(
                        cx,
                        label,
                        params,
                        (cell_mty, message, ret),
                        (&queue, (waiting, stuck)),
                    )
                });
                Expr::MakeClosure(id, vec![local(cell_local)])
            })
            .collect();
        let handle_layout = self.record_layout(handle);
        Expr::lets(
            vec![
                (queue_local, Expr::CallDirect(queue.new, vec![limit])),
                (
                    cell_local,
                    Expr::AllocRecord(cell_layout, vec![local(queue_local)]),
                ),
            ],
            Expr::AllocRecord(handle_layout, closures),
        )
    }

    /// A task already run: its outcome, and the closures that hand it back.
    fn task_body(
        &mut self,
        cx: &mut FnCx,
        (task, _, finished): (Local, MTy, FuncId),
        (methods, handle): (&[(String, Ty)], &Ty),
        message: &Ty,
        span: Span,
    ) -> Expr {
        let Some((_, Ty::Func(_, lookup))) = methods.iter().find(|(label, _)| label == TRY_RECEIVE)
        else {
            unreachable!("a task has a `try_receive`");
        };
        let peek_ty = Ty::Func(vec![message.clone()], Arc::new(lookup.as_ref().clone()));
        let peek = self.prelude_fn("task_peek", peek_ty, span).0;
        let message_mty = self.lower_ty(message);
        let result = cx.fresh(message_mty);
        let closures = methods
            .iter()
            .map(|(label, ty)| {
                let id = self.method_fn(ty, message_mty, |_, _, _, _| match label.as_str() {
                    TRY_RECEIVE => Expr::CallDirect(peek, vec![Expr::Capture(0)]),
                    _ => Expr::Capture(0),
                });
                Expr::MakeClosure(id, vec![local(result)])
            })
            .collect();
        let handle_layout = self.record_layout(handle);
        let ran = Expr::CallClosure(Box::new(local(task)), Vec::new());
        Expr::Let(
            result,
            Box::new(Expr::CallDirect(finished, vec![ran])),
            Box::new(Expr::AllocRecord(handle_layout, closures)),
        )
    }
}

/// The body of the channel method `label`, over the cell it captures. `params` is the handle,
/// then the message for `send`.
fn channel_method(
    cx: &mut FnCx,
    label: &str,
    params: &[Local],
    (cell_mty, message, ret): (MTy, MTy, MTy),
    (queue, (waiting, stuck)): (&Queue, (&str, Option<Stuck>)),
) -> Expr {
    let cell = cx.fresh(cell_mty);
    let call = |f: FuncId, mut args: Vec<Expr>| {
        args.insert(0, field(cell));
        Box::new(Expr::CallDirect(f, args))
    };
    let replace = |value: Box<Expr>| Expr::SetField(cell, 0, value);
    let empty = || call(queue.is_empty, Vec::new());
    let body = match label {
        SEND => {
            let put = replace(call(queue.put, vec![local(params[1])]));
            match stuck {
                Some(stuck) => Expr::If(
                    call(stuck.is_full, Vec::new()),
                    Box::new(wait(cx, waiting, Some(stuck))),
                    Box::new(put),
                ),
                None => put,
            }
        }
        RECEIVE => {
            let (taken, unit) = (cx.fresh(message), cx.fresh(MTy::Unit));
            Expr::If(
                empty(),
                Box::new(wait(cx, waiting, stuck)),
                Box::new(Expr::lets(
                    vec![
                        (taken, *call(queue.first, Vec::new())),
                        (unit, replace(call(queue.rest, Vec::new()))),
                    ],
                    local(taken),
                )),
            )
        }
        _ => {
            let (found, unit) = (cx.fresh(ret), cx.fresh(MTy::Unit));
            Expr::Let(
                found,
                call(queue.peek, Vec::new()),
                Box::new(Expr::If(
                    empty(),
                    Box::new(local(found)),
                    Box::new(Expr::Let(
                        unit,
                        Box::new(replace(call(queue.rest, Vec::new()))),
                        Box::new(local(found)),
                    )),
                )),
            )
        }
    };
    Expr::Let(cell, Box::new(Expr::Capture(0)), Box::new(body))
}

/// What a `receive` or `send` that would have to wait does: the program stops, and a host that
/// contains a task's failure hears that this one is not for it to contain.
fn wait(cx: &mut FnCx, waiting: &str, stuck: Option<Stuck>) -> Expr {
    let trap = Expr::Trap(waiting.to_string());
    let Some(stuck) = stuck else {
        return trap;
    };
    // The host takes the call as the stop itself, and doesn't return.
    let words = cx.fresh(MTy::Ptr(HeapKind::Str));
    let called = cx.fresh(MTy::Unit);
    Expr::lets(
        vec![
            (words, Expr::StrLit(stuck.words)),
            (called, Expr::CallForeign(stuck.call, vec![words])),
        ],
        trap,
    )
}
