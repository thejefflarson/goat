//! The host calls of a program lowered as [`crate::mono::Tasks::Caught`]: each task runs to the
//! end when it starts, and one that stops in a way [`Stop::contained`] allows leaves its words
//! for whoever receives from it. What its unfinished calls held stays allocated.

use super::machine::{Interp, Pending};
use super::{InterpError, Value};
use crate::host::HostValue;
use goat_abi::tasks::{Caught, Stop};

/// The module whose calls the interpreter answers itself.
pub(super) const MODULE: &str = "goat";

/// The tasks of one run, and why the trap now unwinding stops it.
pub(super) struct Tasks {
    pub(super) caught: Caught<String>,
    pub(super) raised: Stop,
}

impl Default for Tasks {
    fn default() -> Tasks {
        Tasks {
            caught: Caught::default(),
            raised: Stop::Program,
        }
    }
}

fn unknown() -> InterpError {
    InterpError::Malformed("unknown task")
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
                let id = self.tasks.caught.start().ok_or(InterpError::OutOfMemory)?;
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
            "task-wait" => self.tasks.caught.hear(id).ok_or_else(unknown)?,
            "task-ready" => {
                self.tasks.caught.hear(id).ok_or_else(unknown)?;
                return Ok(HostValue::Bool(true));
            }
            "task-why" => {
                let failure = self.tasks.caught.failure(id).cloned();
                return failure.map(HostValue::Str).ok_or(InterpError::Malformed(
                    "a task that finished has no failure",
                ));
            }
            "task-drop" => {
                if let Some(message) = self.tasks.caught.drop_handle(id).ok_or_else(unknown)? {
                    return Err(InterpError::Trap(message));
                }
            }
            "stuck" => {
                let Some(HostValue::Str(message)) = args.first() else {
                    return Err(InterpError::Malformed("stuck takes its words"));
                };
                self.tasks.raised = Stop::Waiting;
                return Err(InterpError::Trap(message.clone()));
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
                if self.tasks.raised.contained() && self.tasks.caught.containing() =>
            {
                self.tasks.raised = Stop::Program;
                self.tasks.caught.fail(id, message).ok_or_else(unknown)?;
                self.release(cell)?;
            }
            Err(error) => return Err(error),
        }
        self.line = line;
        Ok(())
    }
}
