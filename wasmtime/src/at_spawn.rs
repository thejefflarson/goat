//! A module that runs each task to the end inside `spawn` (`Tasks::Caught` in goat's MIR): the
//! `goat.task-*` calls, where a task is a nested call of the module's `goat_task_main` and a
//! failure it may keep is kept for whoever receives from it (ADR 0050). A stop it may not keep
//! goes on unwinding the whole program.

use super::{
    State, alloc_string, interrupted, memory, out_of_stack, read_string, stop, with_count,
};
use goat_abi::Stopped;
use goat_abi::imports::threads::TASK_MAIN;
use goat_abi::tasks::Stop;
use wasmtime::{Caller, ExternType, Linker, Module, Val};

const COUNT_IMMORTAL: u32 = u32::MAX;

fn is_task_call(name: &str) -> bool {
    name == "stuck" || name.starts_with("task-")
}

/// Defines the task calls `module` imports.
pub(crate) fn define<H: 'static>(
    linker: &mut Linker<State<H>>,
    module: &Module,
) -> Result<(), String> {
    for import in module.imports() {
        let (module_name, name) = (import.module(), import.name());
        let ExternType::Func(ty) = import.ty() else {
            continue;
        };
        if module_name != goat_abi::imports::MODULE || !is_task_call(name) {
            continue;
        }
        let call = name.to_string();
        linker
            .func_new(module_name, name, ty, move |mut caller, args, results| {
                task_call(&mut caller, &call, args, results)
            })
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn unknown() -> wasmtime::Error {
    wasmtime::Error::msg("unknown task")
}

fn task_call<H: 'static>(
    caller: &mut Caller<'_, State<H>>,
    name: &str,
    args: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let id = args.first().and_then(Val::i32).unwrap_or_default();
    match name {
        "task-new" => {
            let id = caller.data_mut().tasks.start();
            results[0] = Val::I32(id.ok_or_else(|| wasmtime::Error::msg("too many tasks"))?);
        }
        "task-start" => {
            let address = |at: usize| {
                args.get(at)
                    .and_then(Val::i64)
                    .map(|n| n as u32 as i32)
                    .ok_or_else(|| wasmtime::Error::msg("task-start takes a job and a cell"))
            };
            run(caller, id, address(1)?, address(2)?)?;
        }
        "task-wait" => caller.data_mut().tasks.hear(id).ok_or_else(unknown)?,
        "task-ready" => {
            caller.data_mut().tasks.hear(id).ok_or_else(unknown)?;
            results[0] = Val::I32(1);
        }
        "task-why" => {
            let why = caller
                .data_mut()
                .tasks
                .failure(id)
                .map(|stopped| stopped.message.clone())
                .ok_or_else(|| wasmtime::Error::msg("a task that finished has no failure"))?;
            results[0] = Val::I32(alloc_string(caller, &why)?);
        }
        "task-drop" => {
            let dropped = caller
                .data_mut()
                .tasks
                .drop_handle(id)
                .ok_or_else(unknown)?;
            if let Some(unheard) = dropped {
                let error = wasmtime::Error::msg(unheard.message.clone());
                let state = caller.data_mut();
                state.raised = Stop::Program;
                state.stopped = Some(unheard);
                return Err(error);
            }
        }
        "stuck" => {
            let words = read_string(caller, id)?;
            let error = stop(caller, words);
            caller.data_mut().raised = Stop::Waiting;
            return Err(error);
        }
        _ => return Err(wasmtime::Error::msg("unknown task call")),
    }
    Ok(())
}

/// Runs the job at `job` as a task's thread would. The host takes its own reference to the job,
/// which the run gives up before it calls the task. A run that fails still holds the job's
/// reference to the cell at `cell`, so that one is given up here.
fn run<H: 'static>(
    caller: &mut Caller<'_, State<H>>,
    id: i32,
    job: i32,
    cell: i32,
) -> wasmtime::Result<()> {
    let main = caller
        .get_export(TASK_MAIN)
        .and_then(|e| e.into_func())
        .ok_or_else(|| wasmtime::Error::msg("module exports no goat_task_main"))?
        .typed::<i32, ()>(&*caller)?;
    let site = caller.get_export("goat_site").and_then(|e| e.into_global());
    let blamed = site.map(|global| (global, global.get(&mut *caller)));
    let heap = memory(caller)?;
    with_count(caller, heap, job, |count| {
        let held = if count == COUNT_IMMORTAL {
            count
        } else {
            count.wrapping_add(1)
        };
        (held, ())
    })?;
    let line = std::mem::take(&mut caller.data_mut().output.line);
    caller.data_mut().raised = Stop::Program;
    if let Err(error) = main.call(&mut *caller, job) {
        let failure = contained(caller, &error).ok_or(error)?;
        caller.data_mut().raised = Stop::Program;
        caller
            .data_mut()
            .tasks
            .fail(id, failure)
            .ok_or_else(unknown)?;
        with_count(caller, heap, cell, |count| (count.wrapping_sub(1), ()))?;
        if let Some((global, value)) = blamed {
            global.set(&mut *caller, value)?;
        }
    }
    caller.data_mut().output.line = line;
    Ok(())
}

/// What a task keeps of the failure `error`, or `None` when it ends the program: the user's
/// Stop, a full heap or stack, a wait, a failed task nobody can hear, or anything the engine
/// raised on its own.
fn contained<H>(caller: &mut Caller<'_, State<H>>, error: &wasmtime::Error) -> Option<Stopped> {
    let state = caller.data_mut();
    let kept = state.tasks.containing()
        && state.raised.contained()
        && !state.heap.exhausted
        && !interrupted(error)
        && !out_of_stack(error);
    if !kept {
        return None;
    }
    match state.stopped.take() {
        Some(stopped) => Some(stopped),
        None if state.raised == Stop::HostCall => Some(Stopped {
            message: error.root_cause().to_string(),
            site: None,
        }),
        None => None,
    }
}
