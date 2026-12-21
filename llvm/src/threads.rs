//! The export a host runs on a new thread to start a task (ADR 0048).

use super::*;

/// `goat_task_main(host, ctx, inst, job) -> ptr`, like the exports of an interactive program: it
/// runs the job closure, which the host retained for it, and returns null.
pub const TASK_MAIN: &str = "goat_task_main";

impl Module<'_> {
    pub(crate) fn task_export(&mut self, main: FuncId) -> Result<String, EmitError> {
        let job = self
            .program
            .funcs
            .get(main.0 as usize)
            .and_then(|f| f.params.first())
            .map(|&(_, ty)| ty)
            .ok_or(EmitError::Malformed("a task main takes the job"))?;
        self.export(TASK_MAIN, &[("ptr", "%job".into(), job)], "ptr", |l| {
            l.call_function(main, vec![Val::Op(job, "%job".into())])?;
            Ok(Some("null".to_string()))
        })
    }
}
