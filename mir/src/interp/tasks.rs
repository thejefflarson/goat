//! The host calls of a program lowered as [`crate::mono::Tasks::Caught`]: each task runs to the
//! end when it starts, and one that stops in a way [`Stop::contained`] allows leaves its words
//! for whoever receives from it. What its unfinished calls held stays allocated.

use super::machine::{Interp, Pending};
use super::{InterpError, Value};
use crate::host::HostValue;
use goat_abi::tasks::Stop;

/// The module whose calls the interpreter answers itself.
pub(super) const MODULE: &str = "goat";

struct Task {
    failure: Option<String>,
    heard: bool,
}

impl Task {
    fn unheard(&self) -> Option<&str> {
        self.failure.as_deref().filter(|_| !self.heard)
    }
}

/// The tasks of one run, and why the trap now unwinding stops it.
pub(super) struct Tasks {
    tasks: Vec<Option<Task>>,
    pub(super) raised: Stop,
    /// A failed task nobody can hear any more has ended the program: no task contains that.
    over: bool,
}

impl Default for Tasks {
    fn default() -> Tasks {
        Tasks {
            tasks: Vec::new(),
            raised: Stop::Program,
            over: false,
        }
    }
}

impl Tasks {
    /// What the first failed task that no receive answered for failed with.
    pub(super) fn unheard(&self) -> Option<&str> {
        self.tasks.iter().flatten().find_map(Task::unheard)
    }

    fn task(&mut self, id: i32) -> Result<&mut Task, InterpError> {
        usize::try_from(id)
            .ok()
            .and_then(|at| self.tasks.get_mut(at)?.as_mut())
            .ok_or(InterpError::Malformed("unknown task"))
    }
}

impl Interp<'_> {
    pub(super) fn task_call(
        &mut self,
        name: &str,
        args: &[HostValue],
        depth: usize,
    ) -> Result<HostValue, InterpError> {
        let id = match args.first() {
            Some(&HostValue::Foreign(id)) => id,
            _ => 0,
        };
        match name {
            "task-new" => {
                self.tasks.tasks.push(Some(Task {
                    failure: None,
                    heard: false,
                }));
                let id = i32::try_from(self.tasks.tasks.len() - 1)
                    .map_err(|_| InterpError::OutOfMemory)?;
                return Ok(HostValue::Foreign(id));
            }
            "task-start" => {
                let [_, HostValue::Int(job), HostValue::Int(cell)] = *args else {
                    return Err(InterpError::Malformed("task-start takes a job and a cell"));
                };
                let address = |n: i64| {
                    usize::try_from(n)
                        .map(Value::Ptr)
                        .map_err(|_| InterpError::Malformed("not an address"))
                };
                self.start(id, address(job)?, address(cell)?, depth)?;
            }
            "task-wait" => self.tasks.task(id)?.heard = true,
            "task-ready" => {
                self.tasks.task(id)?.heard = true;
                return Ok(HostValue::Bool(true));
            }
            "task-why" => {
                let failure = self.tasks.task(id)?.failure.clone();
                return failure.map(HostValue::Str).ok_or(InterpError::Malformed(
                    "a task that finished has no failure",
                ));
            }
            "task-drop" => {
                let unheard = self.tasks.task(id)?.unheard().map(str::to_string);
                self.tasks.tasks[id as usize] = None;
                if let Some(message) = unheard {
                    self.tasks.over = true;
                    return Err(InterpError::Trap(message));
                }
            }
            "stuck" => {
                self.tasks.raised = Stop::Waiting;
                let message = self.program.profile.waiting_message();
                return Err(InterpError::Trap(message.to_string()));
            }
            _ => return Err(InterpError::Malformed("unknown task call")),
        }
        Ok(HostValue::Unit)
    }

    /// Runs the job at `job` as a host's thread would. On a contained failure its reference to
    /// the cell is given up, as nothing will run it again, and the failure is kept.
    fn start(&mut self, id: i32, job: Value, cell: Value, depth: usize) -> Result<(), InterpError> {
        let func = self.program.task_main.ok_or(InterpError::Malformed(
            "a program that spawns has a task main",
        ))?;
        let job = self.retain(job)?;
        let line = std::mem::take(&mut self.line);
        let pending = Pending {
            func,
            env: None,
            args: vec![job],
        };
        match self.call(pending, depth + 1) {
            Ok(_) => {}
            Err(InterpError::Trap(message))
                if self.tasks.raised.contained() && !self.tasks.over =>
            {
                self.tasks.raised = Stop::Program;
                self.tasks.task(id)?.failure = Some(message);
                self.release(cell)?;
            }
            Err(error) => return Err(error),
        }
        self.line = line;
        Ok(())
    }
}
