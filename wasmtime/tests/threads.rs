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
    assert_eq!(printed, ["42"]);
    assert_eq!(live, 0);
}

const SPIN_THEN_TRAP: &str = "talk = channel();
spin = program(n) do spin(n + 1) done;
spawn(program() do talk.send(1); spin(0) done);
talk.receive();
trap(\"boom\")";

/// Runs `source` on a thread, failing instead of hanging when it does not return.
fn returns_within_a_minute(timeout: Option<std::time::Duration>) -> Result<Vec<String>, String> {
    let wasm = compile(SPIN_THEN_TRAP);
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let engine = goat_wasmtime::build_engine(&goat_wasmtime::threaded_config()).unwrap();
        let finished = goat_wasmtime::run_to_end_in(&engine, &wasm, goat::NoHost, timeout, None);
        done.send(finished.map(|finished| match finished.result {
            Ok(_) => Vec::new(),
            Err(stopped) => vec![stopped.message],
        }))
        .unwrap();
    });
    finished
        .recv_timeout(std::time::Duration::from_secs(60))
        .expect("the run returns although a task is still spinning")
}

fn cpu_time() -> std::time::Duration {
    // SAFETY: `getrusage` fills the struct it is given.
    let usage = unsafe {
        let mut usage = std::mem::zeroed::<libc::rusage>();
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, &mut usage), 0);
        usage
    };
    let micros = |t: libc::timeval| t.tv_sec as u64 * 1_000_000 + t.tv_usec as u64;
    std::time::Duration::from_micros(micros(usage.ru_utime) + micros(usage.ru_stime))
}

#[test]
fn a_trapped_root_returns_while_a_task_spins() {
    assert_eq!(returns_within_a_minute(None).unwrap(), ["boom"]);
}

#[test]
fn a_task_stops_computing_once_the_root_has_trapped() {
    let wait = std::time::Duration::from_secs(1);
    returns_within_a_minute(None).unwrap();
    std::thread::sleep(wait / 4);
    let before = cpu_time();
    std::thread::sleep(wait);
    let spent = cpu_time() - before;
    assert!(spent < wait / 4, "the task kept computing: {spent:?}");
}

#[test]
fn a_trapped_root_returns_while_a_task_spins_under_a_timeout() {
    let timeout = Some(std::time::Duration::from_secs(30));
    assert_eq!(returns_within_a_minute(timeout).unwrap(), ["boom"]);
}
