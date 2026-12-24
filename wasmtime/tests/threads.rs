//! Threaded modules under wasmtime's Cranelift engine (ADR 0048).

use goat::{HostInterface, HostKind, Target};

fn compile(source: &str) -> Vec<u8> {
    goat::compile(
        source,
        Target::WasmThreads,
        &HostInterface::of(HostKind::Turtle),
    )
    .expect("compiles")
    .code
}

fn run(source: &str) -> Result<(Vec<String>, u32), String> {
    let finished = goat_wasmtime::run_to_end_scheduled(
        &compile(source),
        goat::NoHost,
        goat_wasmtime::Schedule::Free,
    )?;
    match finished.result {
        Ok(live) => Ok((finished.printed, live)),
        Err(stopped) => Err(stopped.message),
    }
}

#[test]
fn a_task_runs_on_a_thread_and_its_handle_holds_the_result() {
    let (printed, live) =
        run("job = spawn(program() do 6 * 7 done);\nprint(job.receive())").unwrap();
    assert_eq!(printed, ["Ok(42)"]);
    assert_eq!(live, 0);
}
