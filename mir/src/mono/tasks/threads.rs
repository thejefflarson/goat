//! `channel`, `bounded_channel` and `spawn` on a host that gives each task a thread (ADR 0048):
//! the native backend, which reaches the host's locks and threads through `goat.*` foreign calls.
//! The interpreter runs a task through the same calls ([`crate::mono::Tasks::Caught`]).
//!
//! A channel keeps its queue in a cell, as it does at spawn, beside a host handle for the
//! channel's lock. A method takes the lock (`send`, `receive` and `poll` wait for room or a
//! message there, and the host declares a program stuck from inside that wait), changes the queue
//! with `SetField`, and gives the lock back with `done`, which also tells the host how many
//! messages the queue gained. Nothing blocks between taking the lock and giving it back.
//!
//! A task's cell holds `None` until the task's own thread replaces it with `Some(Ok(result))`;
//! the handle's `receive` waits on the host for the task to end and then reads the cell. The job
//! the host runs is a closure that calls the task and stores what it returned. A cell that still
//! holds `None` once the task has ended is a task that failed, and the host has its words.

use super::{Queue, RECEIVE, SEND, TRY_RECEIVE, field, local};
use crate::canon::ground_fields;
use crate::mir::{
    Const, Env, Expr, ForeignFn, ForeignId, FuncId, HeapKind, Layout, LayoutId, Local, MTy, Sig,
    SigId,
};
use crate::mono::{FnCx, Mono, Subst, intern_index, payload_fields, positional_fields};
use goat_checker::hir::Span;
use goat_checker::lower::payload;
use goat_checker::ty::Ty;
use std::sync::Arc;

/// The module the host answers these calls under.
const HOST: &str = "goat";

/// The host calls on one channel.
#[derive(Clone, Copy)]
struct ChannelCalls {
    /// `(Handle) -> Unit`: waits for room, then holds the lock.
    send: ForeignId,
    /// `(Handle) -> Unit`: waits for a message, then holds the lock.
    receive: ForeignId,
    /// `(Handle) -> Bool`: holds the lock; whether a message is waiting.
    poll: ForeignId,
    /// `(Handle, Int) -> Unit`: counts `delta` more messages and gives the lock back.
    done: ForeignId,
}

/// The host calls on one task, and the functions its methods call.
#[derive(Clone, Copy)]
struct TaskCalls {
    wait: ForeignId,
    ready: ForeignId,
    /// `(Task) -> String`: what a failed task stopped with.
    why: ForeignId,
    /// `task_failed`, which makes `Err` of those words.
    failed: FuncId,
    /// `task_peek`, which makes `Some` of an outcome.
    peek: FuncId,
    /// The function that reads a task's cell.
    read: FuncId,
}

fn constant(n: i64) -> Expr {
    Expr::Const(Const::Int(n))
}

impl Mono<'_> {
    pub(super) fn host_call(&mut self, name: &str, params: Vec<MTy>, ret: MTy) -> ForeignId {
        self.imports.register(ForeignFn {
            module: HOST.to_string(),
            name: name.to_string(),
            params,
            ret,
        })
    }

    fn record_of(&mut self, fields: Vec<MTy>) -> (LayoutId, MTy) {
        let id = LayoutId(intern_index(&mut self.layouts.shapes, Layout::Record(fields)) as u32);
        (id, MTy::Ptr(HeapKind::Record(id)))
    }

    /// A new channel: its queue, a cell of the queue and the host's handle for the channel's
    /// lock, and the record of the three closures over the cell.
    pub(super) fn thread_channel_body(
        &mut self,
        cx: &mut FnCx,
        limit: Expr,
        (methods, handle): (&[(String, Ty)], &Ty),
        message: &Ty,
        span: Span,
    ) -> Expr {
        let (queue, queue_ty) = self.queue_fns(methods, message, span);
        let chan = self.imports.handle("goat.channel");
        let new = self.host_call("channel-new", vec![MTy::Int], chan);
        let calls = ChannelCalls {
            send: self.host_call("channel-send", vec![chan], MTy::Unit),
            receive: self.host_call("channel-receive", vec![chan], MTy::Unit),
            poll: self.host_call("channel-poll", vec![chan], MTy::Bool),
            done: self.host_call("channel-done", vec![chan, MTy::Int], MTy::Unit),
        };
        let queue_mty = self.lower_ty(&queue_ty);
        let (cell_layout, cell_mty) = self.record_of(vec![queue_mty, chan]);
        let message_mty = self.lower_ty(message);
        let (bound, handle_local) = (cx.fresh(MTy::Int), cx.fresh(chan));
        let (queue_local, cell_local) = (cx.fresh(queue_mty), cx.fresh(cell_mty));
        let closures = methods
            .iter()
            .map(|(label, ty)| {
                let id = self.method_fn(ty, cell_mty, |_, cx, params, ret| {
                    channel_method(
                        cx,
                        label,
                        params,
                        (cell_mty, chan, message_mty, ret),
                        (&queue, calls),
                    )
                });
                Expr::MakeClosure(id, vec![local(cell_local)])
            })
            .collect();
        let handle_layout = self.record_layout(handle);
        Expr::lets(
            vec![
                (bound, limit),
                (handle_local, Expr::CallForeign(new, vec![bound])),
                (queue_local, Expr::CallDirect(queue.new, vec![local(bound)])),
                (
                    cell_local,
                    Expr::AllocRecord(cell_layout, vec![local(queue_local), local(handle_local)]),
                ),
            ],
            Expr::AllocRecord(handle_layout, closures),
        )
    }

    /// A task started on a thread: a cell holding `None` and the host's handle for the task,
    /// the job the thread runs, and the record of the two closures that read the cell.
    pub(super) fn spawn_body(
        &mut self,
        cx: &mut FnCx,
        (task, task_mty, finished): (Local, MTy, FuncId),
        (methods, handle): (&[(String, Ty)], &Ty),
        message: &Ty,
        span: Span,
    ) -> Expr {
        let Some((_, Ty::Func(_, lookup))) = methods.iter().find(|(label, _)| label == TRY_RECEIVE)
        else {
            unreachable!("a task has a `try_receive`");
        };
        let lookup_mty = self.lower_ty(lookup);
        let MTy::Ptr(HeapKind::Variant(lookup_layout)) = lookup_mty else {
            unreachable!("a lookup is a variant");
        };
        let (found, missing) = (self.layouts.tags["Some"], self.layouts.tags["None"]);
        let failed_ty = Ty::Func(vec![Ty::Str], Arc::new(message.clone()));
        let failed = self.prelude_fn("task_failed", failed_ty, span).0;
        let message_mty = self.lower_ty(message);
        let peek_ty = Ty::Func(vec![message.clone()], Arc::new(lookup.as_ref().clone()));
        let peek = self.prelude_fn("task_peek", peek_ty, span).0;

        let task_handle = self.imports.handle("goat.task");
        let new = self.host_call("task-new", vec![], task_handle);
        let start = self.host_call(
            "task-start",
            vec![task_handle, MTy::Int, MTy::Int],
            MTy::Unit,
        );
        let (cell_layout, cell_mty) = self.record_of(vec![lookup_mty, task_handle]);
        let calls = TaskCalls {
            wait: self.host_call("task-wait", vec![task_handle], MTy::Unit),
            ready: self.host_call("task-ready", vec![task_handle], MTy::Bool),
            why: self.host_call("task-why", vec![task_handle], MTy::Ptr(HeapKind::Str)),
            failed,
            peek,
            read: self.read_cell(cell_mty, lookup_mty),
        };
        let job = self.job_fn(
            (task_mty, cell_mty, lookup_mty),
            (finished, message_mty),
            peek,
        );
        let job_mty = self.job_ty();
        self.task_main_fn(job_mty);

        let (handle_local, missing_local, cell_local) = (
            cx.fresh(task_handle),
            cx.fresh(lookup_mty),
            cx.fresh(cell_mty),
        );
        let (job_local, job_addr, cell_addr) =
            (cx.fresh(job_mty), cx.fresh(MTy::Int), cx.fresh(MTy::Int));
        let (started, held) = (cx.fresh(MTy::Unit), cx.fresh(MTy::Bool));
        let closures = methods
            .iter()
            .map(|(label, ty)| {
                let id = self.method_fn(ty, cell_mty, |this, cx, _, _| {
                    let unwrap = |res, failure| this.unwrap_found(res, found, message, failure);
                    task_method(
                        cx,
                        label,
                        (cell_mty, task_handle, message_mty),
                        (calls, (lookup_layout, found, missing)),
                        unwrap,
                    )
                });
                Expr::MakeClosure(id, vec![local(cell_local)])
            })
            .collect();
        let handle_layout = self.record_layout(handle);
        // The host takes its own reference to the job inside `start`, so the job must outlive
        // the call: `Shared` is the later use that keeps this reference until then.
        Expr::lets(
            vec![
                (handle_local, Expr::CallForeign(new, Vec::new())),
                (
                    missing_local,
                    Expr::AllocVariant(lookup_layout, missing, Vec::new()),
                ),
                (
                    cell_local,
                    Expr::AllocRecord(cell_layout, vec![local(missing_local), local(handle_local)]),
                ),
                (
                    job_local,
                    Expr::MakeClosure(job, vec![local(task), local(cell_local)]),
                ),
                (job_addr, Expr::Addr(job_local)),
                (cell_addr, Expr::Addr(cell_local)),
                (
                    started,
                    Expr::CallForeign(start, vec![handle_local, job_addr, cell_addr]),
                ),
                (held, Expr::Shared(job_local)),
            ],
            Expr::AllocRecord(handle_layout, closures),
        )
    }

    /// The type of a task's job, `() -> Unit`.
    fn job_ty(&mut self) -> MTy {
        let sig = SigId(intern_index(
            &mut self.layouts.sigs,
            Sig {
                params: vec![],
                ret: MTy::Unit,
            },
        ) as u32);
        MTy::Ptr(HeapKind::Closure(sig))
    }

    /// `(cell) -> lookup`: the cell's result slot. It is a function of its own so that the load
    /// runs after the wait that precedes the call; a load in the method itself could be moved up
    /// to where the cell is bound.
    fn read_cell(&mut self, cell: MTy, lookup: MTy) -> FuncId {
        let mut cx = FnCx::new(Subst::new());
        let param = cx.fresh(cell);
        self.funcs
            .push(cx.into_func(vec![(param, cell)], None, lookup, Expr::Field(param, 0)))
    }

    /// The closure the host runs on the task's thread: it calls the task, stores
    /// `Some(Ok(result))` in the cell, and returns.
    fn job_fn(
        &mut self,
        (task, cell, lookup): (MTy, MTy, MTy),
        (finished, outcome_mty): (FuncId, MTy),
        peek: FuncId,
    ) -> FuncId {
        let MTy::Ptr(HeapKind::Closure(sig)) = self.job_ty() else {
            unreachable!("a job is a closure");
        };
        let task_ret = match task {
            MTy::Ptr(HeapKind::Closure(sig)) => self.layouts.sigs[sig.0 as usize].ret,
            _ => unreachable!("a task is a closure"),
        };
        let mut cx = FnCx::new(Subst::new());
        let env = cx.fresh(MTy::Ptr(HeapKind::Closure(sig)));
        let (task_local, result, outcome, wrapped, cell_local, stored) = (
            cx.fresh(task),
            cx.fresh(task_ret),
            cx.fresh(outcome_mty),
            cx.fresh(lookup),
            cx.fresh(cell),
            cx.fresh(MTy::Unit),
        );
        // Both captures are read before the call, so the job is released ahead of it: a task
        // that fails never returns here, and a job still held would stay allocated.
        let body = Expr::lets(
            vec![
                (task_local, Expr::Capture(0)),
                (cell_local, Expr::Capture(1)),
                (
                    result,
                    Expr::CallClosure(Box::new(local(task_local)), Vec::new()),
                ),
                (outcome, Expr::CallDirect(finished, vec![local(result)])),
                (wrapped, Expr::CallDirect(peek, vec![local(outcome)])),
                (
                    stored,
                    Expr::SetField(cell_local, 0, Box::new(local(wrapped))),
                ),
            ],
            Expr::Const(Const::Unit),
        );
        let env = Env {
            local: env,
            sig,
            captures: vec![task, cell],
        };
        self.funcs
            .push(cx.into_func(Vec::new(), Some(env), MTy::Unit, body))
    }
}
/// The body of the channel method `label`, over the cell it captures. `params` is the handle,
/// then the message for `send`.
fn channel_method(
    cx: &mut FnCx,
    label: &str,
    params: &[Local],
    (cell_mty, chan, message, ret): (MTy, MTy, MTy, MTy),
    (queue, calls): (&Queue, ChannelCalls),
) -> Expr {
    let (cell, id) = (cx.fresh(cell_mty), cx.fresh(chan));
    let call = |f: FuncId, mut args: Vec<Expr>| {
        args.insert(0, field(cell));
        Box::new(Expr::CallDirect(f, args))
    };
    let replace = |value: Box<Expr>| Expr::SetField(cell, 0, value);
    let unit = |cx: &mut FnCx| cx.fresh(MTy::Unit);
    let finish = |cx: &mut FnCx, delta: i64| {
        let (n, done) = (cx.fresh(MTy::Int), unit(cx));
        vec![
            (n, constant(delta)),
            (done, Expr::CallForeign(calls.done, vec![id, n])),
        ]
    };
    let body = match label {
        SEND => {
            let (locked, put) = (unit(cx), unit(cx));
            let mut steps = vec![
                (locked, Expr::CallForeign(calls.send, vec![id])),
                (put, replace(call(queue.put, vec![local(params[1])]))),
            ];
            steps.extend(finish(cx, 1));
            Expr::lets(steps, Expr::Const(Const::Unit))
        }
        RECEIVE => {
            let (locked, taken, rest) = (unit(cx), cx.fresh(message), unit(cx));
            let mut steps = vec![
                (locked, Expr::CallForeign(calls.receive, vec![id])),
                (taken, *call(queue.first, Vec::new())),
                (rest, replace(call(queue.rest, Vec::new()))),
            ];
            steps.extend(finish(cx, -1));
            Expr::lets(steps, local(taken))
        }
        _ => {
            let (any, found) = (cx.fresh(MTy::Bool), cx.fresh(ret));
            let mut took = vec![(unit(cx), replace(call(queue.rest, Vec::new())))];
            took.extend(finish(cx, -1));
            Expr::lets(
                vec![
                    (any, Expr::CallForeign(calls.poll, vec![id])),
                    (found, *call(queue.peek, Vec::new())),
                ],
                Expr::If(
                    Box::new(local(any)),
                    Box::new(Expr::lets(took, local(found))),
                    Box::new(Expr::lets(finish(cx, 0), local(found))),
                ),
            )
        }
    };
    Expr::lets(
        vec![(cell, Expr::Capture(0)), (id, Expr::Field(cell, 1))],
        body,
    )
}

/// The body of the task method `label`, over the cell it captures.
fn task_method(
    cx: &mut FnCx,
    label: &str,
    (cell_mty, handle, message): (MTy, MTy, MTy),
    (calls, (lookup_layout, found, missing)): (TaskCalls, (LayoutId, u32, u32)),
    unwrap: impl FnOnce(Local, Expr) -> Expr,
) -> Expr {
    let (cell, id) = (cx.fresh(cell_mty), cx.fresh(handle));
    let lookup = MTy::Ptr(HeapKind::Variant(lookup_layout));
    let text = MTy::Ptr(HeapKind::Str);
    let (why, outcome) = (cx.fresh(text), cx.fresh(message));
    let failure = Expr::lets(
        vec![
            (why, Expr::CallForeign(calls.why, vec![id])),
            (outcome, Expr::CallDirect(calls.failed, vec![local(why)])),
        ],
        local(outcome),
    );
    let body = if label == RECEIVE {
        let (waited, result) = (cx.fresh(MTy::Unit), cx.fresh(lookup));
        Expr::lets(
            vec![
                (waited, Expr::CallForeign(calls.wait, vec![id])),
                (result, Expr::CallDirect(calls.read, vec![local(cell)])),
            ],
            unwrap(result, failure),
        )
    } else {
        let (done, result, failed) = (cx.fresh(MTy::Bool), cx.fresh(lookup), cx.fresh(message));
        let read = Expr::Let(
            result,
            Box::new(Expr::CallDirect(calls.read, vec![local(cell)])),
            Box::new(Expr::Switch(
                result,
                vec![(found, local(result))],
                Box::new(Expr::Let(
                    failed,
                    Box::new(failure),
                    Box::new(Expr::CallDirect(calls.peek, vec![local(failed)])),
                )),
            )),
        );
        Expr::Let(
            done,
            Box::new(Expr::CallForeign(calls.ready, vec![id])),
            Box::new(Expr::If(
                Box::new(local(done)),
                Box::new(read),
                Box::new(Expr::AllocVariant(lookup_layout, missing, Vec::new())),
            )),
        )
    };
    Expr::lets(
        vec![(cell, Expr::Capture(0)), (id, Expr::Field(cell, 1))],
        body,
    )
}

impl Mono<'_> {
    /// The function the host's thunk calls: `(job) -> Unit`, which runs the job.
    fn task_main_fn(&mut self, job: MTy) {
        if self.funcs.task_main.is_some() {
            return;
        }
        let mut cx = FnCx::new(Subst::new());
        let param = cx.fresh(job);
        let body = Expr::CallClosure(Box::new(local(param)), Vec::new());
        let id = self
            .funcs
            .push(cx.into_func(vec![(param, job)], None, MTy::Unit, body));
        self.funcs.task_main = Some(id);
    }

    /// The result in `Some` cell `res`: a switch whose `Some` arm reads the payload, as a
    /// `match` on `Some(value)` binds it, and whose other arm is `failure`.
    fn unwrap_found(&mut self, res: Local, tag: u32, message: &Ty, failure: Expr) -> Expr {
        let value = match (message.unfold_head(), positional_fields(message)) {
            (Ty::Unit, _) => Expr::Const(Const::Unit),
            (Ty::Record(row), Some(_)) => {
                let layout = self.record_layout(message);
                let slots = ground_fields(&row)
                    .map(|(label, _)| {
                        let slot = payload::index_of(label).expect("labels are positional");
                        Expr::Payload(res, tag, slot)
                    })
                    .collect();
                Expr::AllocRecord(layout, slots)
            }
            _ => Expr::Payload(res, tag, 0),
        };
        debug_assert!(payload_fields(message).len() <= 1 || positional_fields(message).is_some());
        Expr::Switch(res, vec![(tag, value)], Box::new(failure))
    }
}
