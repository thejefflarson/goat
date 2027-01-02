//! A task that fails under wasmtime where `spawn` runs it to the end inside the call, on Cranelift
//! and on Pulley (ADR 0050): what it keeps for its caller, what still ends the program, and which
//! modules ask for any of it.

use goat::{
    Boundary, EmbeddedLimits, Host, HostInterface, HostKind, HostValue, NoHost, Profile, SceneSink,
    Target,
};
use goat_wasmtime::{
    Cutoff, Event, Interactive, Interrupted, build_engine, engine_config, interruptible, pulley,
    run_to_end_in,
};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use wasmtime::{Engine, Module};

const HELPERS: &str = "fail = program(why) do if 1 > 0 then trap(why) else 0 done done;
say = program(job) do
  match job.receive() do
    Ok(n) then print(\"ok\")
    Err(why) then print(why)
  done
done;
";

fn module(source: &str, target: Target, host: HostKind) -> Vec<u8> {
    goat::compile(source, target, &HostInterface::of(host))
        .unwrap_or_else(|e| panic!("compiles for {target:?}: {e:?}"))
        .code
}

/// The engines that run a task inside `spawn`, with the target each takes.
fn engines() -> [(Engine, Target); 2] {
    let mut cranelift = engine_config();
    interruptible(&mut cranelift);
    let mut interpreter = engine_config();
    interruptible(&mut interpreter);
    pulley(&mut interpreter).expect("pulley config");
    [
        (
            build_engine(&cranelift).expect("cranelift"),
            Target::Wasm(Profile::Desktop),
        ),
        (build_engine(&interpreter).expect("pulley"), Target::Pulley),
    ]
}

fn never() -> Interrupted {
    Arc::new(|| false)
}

/// What each engine prints for `source`, and how it ended.
fn run(source: &str, heap_limit: Option<usize>) -> Vec<(Vec<String>, Result<u32, String>)> {
    engines()
        .into_iter()
        .map(|(engine, target)| {
            let wasm = module(source, target, HostKind::Turtle);
            let finished = run_to_end_in(&engine, &wasm, NoHost, Some(never()), heap_limit)
                .expect("instantiates");
            (
                finished.printed,
                finished.result.map_err(|stopped| stopped.message),
            )
        })
        .collect()
}

#[test]
fn a_failed_task_answers_err_and_the_program_carries_on() {
    let source = "oven = program(heat) do
  if heat > 200 then trap(\"the oven is too hot\") else \"a cake\" done
done;
hot = spawn(program() do oven(300) done);
match hot.receive() do
  Ok(food) then print(food)
  Err(why) then print(why)
done;
print(\"still baking\")";
    for (printed, result) in run(source, None) {
        assert_eq!(printed, ["the oven is too hot", "still baking"]);
        assert!(result.is_ok(), "{result:?}");
    }
}

#[test]
fn a_failure_inside_a_task_in_a_task_reaches_only_its_own_receiver() {
    let source = format!(
        "{HELPERS}
say(spawn(program() do say(spawn(program() do fail(\"inner\") done)); 1 done));
say(spawn(program() do 7 done))"
    );
    for (printed, result) in run(&source, None) {
        assert_eq!(printed, ["inner", "ok", "ok"]);
        assert!(result.is_ok(), "{result:?}");
    }
}

struct Refusing;

impl Host for Refusing {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        ((module, name) == ("synth", "beep")).then(|| (vec![Boundary::Number], Boundary::Unit))
    }

    fn call(&mut self, _: &str, _: &str, _: &[HostValue]) -> Result<HostValue, String> {
        Err("the synth is unplugged".to_string())
    }
}

#[test]
fn a_host_call_that_refuses_a_task_is_its_failure() {
    let interface =
        HostInterface::with_stdlib("beep = foreign \"synth\" \"beep\" (Number) -> Unit\n");
    let source = format!(
        "{HELPERS}
say(spawn(program() do beep(1); 1 done));
print(\"on\")"
    );
    for (engine, target) in engines() {
        let wasm = goat::compile(&source, target, &interface)
            .expect("compiles")
            .code;
        let finished =
            run_to_end_in(&engine, &wasm, Refusing, Some(never()), None).expect("instantiates");
        assert_eq!(finished.printed, ["the synth is unplugged", "on"]);
        assert!(finished.result.is_ok(), "{:?}", finished.result);
    }
}

/// The outer task (job 64) starts an inner one (job 128) that a host call refuses, then faults.
const FAULT_AFTER_A_REFUSAL: &str = r#"(module
  (import "goat" "task-new" (func $new (result i32)))
  (import "goat" "task-start" (func $start (param i32 i64 i64)))
  (import "goat" "task-wait" (func $wait (param i32)))
  (import "synth" "beep" (func $beep (param f64)))
  (memory (export "memory") 1)
  (func (export "goat_live_allocs") (result i32) (i32.const 0))
  (func $spawn (param $job i64)
    (local $task i32)
    (local.set $task (call $new))
    (call $start (local.get $task) (local.get $job) (i64.const 256))
    (call $wait (local.get $task)))
  (func (export "goat_task_main") (param $job i32)
    (if (i32.eq (local.get $job) (i32.const 128)) (then (call $beep (f64.const 1)) (return)))
    (call $spawn (i64.const 128))
    (unreachable))
  (func (export "goat_entry") (call $spawn (i64.const 64))))"#;

#[test]
fn a_fault_after_a_contained_refusal_still_stops_the_program() {
    let wasm = wat::parse_str(FAULT_AFTER_A_REFUSAL).unwrap();
    for (engine, _) in engines() {
        let finished = run_to_end_in(&engine, &wasm, Refusing, Some(never()), None).unwrap();
        let stopped = finished
            .result
            .expect_err("the fault is not the task's to keep");
        assert!(
            stopped.message.contains("unreachable"),
            "{}",
            stopped.message
        );
    }
}

#[test]
fn ten_thousand_failed_tasks_leave_no_blocks_and_no_depth_behind() {
    let source = format!(
        "{HELPERS}
for i from 1 to 10000 do
  job = spawn(program() do fail(\"no\") done);
  match job.receive() do
    Ok(n) then print(n)
    Err(why) then if i == 10000 then print(why) done
  done
done"
    );
    for (printed, result) in run(&source, None) {
        assert_eq!(printed, ["no"]);
        let live = result.expect("runs to the end");
        assert_eq!(live, 0, "blocks left by 10,000 failed tasks");
    }
}

#[test]
fn a_failed_task_lets_go_of_the_handles_it_captured() {
    let source = format!(
        "{HELPERS}
finish = program(n) do print(\"after\"); n done;
relay = program(h) do spawn(program() do finish(length([h])) + 1 // 0 done) done;
job = relay(spawn(program() do fail(\"lost\") done));
print(job.receive())"
    );
    for (printed, result) in run(&source, None) {
        assert_eq!(
            (printed, result),
            (vec!["after".to_string()], Err("lost".to_string()))
        );
    }
}

#[test]
fn a_full_heap_in_a_task_still_stops_the_program() {
    let source = format!(
        "{HELPERS}
grow = program(items) do grow(Link(1, items)) done;
say(spawn(program() do grow(Empty) done))"
    );
    for (printed, result) in run(&source, Some(4 << 20)) {
        assert_eq!(printed, Vec::<String>::new());
        assert_eq!(result, Err(goat_wasmtime::OUT_OF_MEMORY.to_string()));
    }
}

#[test]
fn a_stop_in_a_task_ends_the_program() {
    let source = format!(
        "{HELPERS}
spin = program(n) do spin(n + 1) done;
say(spawn(program() do spin(0) done));
print(\"after\")"
    );
    for (engine, target) in engines() {
        let wasm = module(&source, target, HostKind::Turtle);
        let asked = Arc::new(AtomicBool::new(false));
        let interrupted: Interrupted = {
            let asked = asked.clone();
            Arc::new(move || asked.load(Ordering::SeqCst))
        };
        let presser = {
            let engine = engine.clone();
            std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(100));
                asked.store(true, Ordering::SeqCst);
                engine.increment_epoch();
            })
        };
        let finished =
            run_to_end_in(&engine, &wasm, NoHost, Some(interrupted), None).expect("instantiates");
        presser.join().expect("presses");
        let message = finished.result.expect_err("stops").message;
        assert!(message.contains("interrupt"), "{message}");
        assert_eq!(finished.printed, Vec::<String>::new());
    }
}

#[test]
fn a_task_that_spawns_itself_for_ever_runs_out_of_stack_and_stops() {
    let source = "deep = program(n) do
  match spawn(program() do deep(n + 1) done).receive() do
    Ok(m) then m
    Err(why) then 0
  done
done
print(deep(0))";
    for (printed, result) in run(source, None) {
        assert_eq!(printed, Vec::<String>::new());
        assert_eq!(result, Err(goat::STACK_OVERFLOW.to_string()));
    }
}

#[derive(Default)]
struct Circles(Vec<(f64, String)>);

impl SceneSink for Circles {
    fn begin(&mut self) {}
    fn end(&mut self) {}
    fn line(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn polyline_begin(&mut self, _: &str) {}
    fn vertex(&mut self, _: f64, _: f64) {}
    fn polyline_end(&mut self) {}
    fn circle(&mut self, _: (f64, f64), radius: f64, color: &str) {
        self.0.push((radius, color.to_string()));
    }
    fn rect(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn text(&mut self, _: (f64, f64), _: &str, _: &str) {}
}

const WINDOW: &str = "fail = program(why) do if 1 > 0 then trap(why) else 0 done done;
heard = program() do
  match spawn(program() do fail(\"no\") done).receive() do
    Ok(n) then 0
    Err(why) then 1
  done
done
init = {n: 0}
update = program(model, event) do
  match event do
    Tick(dt) then {n: model.n + heard()}
    else model
  done
done
draw = program(model) do
  [Circle({x: 0, y: 0, r: model.n + heard(), color: \"red\"})]
done
";

fn radii(window: &mut Interactive<Circles>) -> Vec<f64> {
    window.sink_mut().0.iter().map(|circle| circle.0).collect()
}

#[test]
fn a_window_keeps_drawing_after_a_task_fails_and_across_a_reload() {
    let wasm = module(WINDOW, Target::Reloadable, HostKind::Turtle);
    let mut window = Interactive::new(&wasm, Circles::default()).expect("starts");
    for _ in 0..2 {
        window.send(&Event::Tick(16.0).value()).expect("updates");
        window.draw().expect("draws");
    }
    assert_eq!(radii(&mut window), [2.0, 3.0]);
    let next = module(
        &WINDOW.replace("red", "blue"),
        Target::Reloadable,
        HostKind::Turtle,
    );
    window.reload(&next).expect("reloads");
    window.draw().expect("draws after the reload");
    assert_eq!(radii(&mut window), [2.0, 3.0, 3.0]);
    window.finish().expect("closes");
}

#[test]
fn a_failed_task_nobody_hears_stops_a_window() {
    let source = "fail = program(why) do if 1 > 0 then trap(why) else 0 done done;
init = {n: 0}
update = program(model, event) do
  match event do
    Tick(dt) then spawn(program() do fail(\"lost\") done); model
    else model
  done
done
draw = program(model) do [Circle({x: 0, y: 0, r: 1, color: \"red\"})] done
";
    let wasm = module(source, Target::Reloadable, HostKind::Turtle);
    let mut window = Interactive::new(&wasm, Circles::default()).expect("starts");
    let error = window.send(&Event::Tick(16.0).value()).expect_err("stops");
    assert!(error.ends_with("lost"), "{error}");
}

#[test]
fn a_reload_refused_by_a_lost_failure_leaves_the_old_program_containing() {
    let wasm = module(WINDOW, Target::Reloadable, HostKind::Turtle);
    let mut window = Interactive::new(&wasm, Circles::default()).expect("starts");
    let lost = module(
        &WINDOW.replace(
            "init = {n: 0}",
            "lost = program() do spawn(program() do fail(\"lost\") done); {n: 0} done\ninit = lost()",
        ),
        Target::Reloadable,
        HostKind::Turtle,
    );
    let error = window
        .reload(&lost)
        .expect_err("the new program cannot start");
    assert!(error.ends_with("lost"), "{error}");
    window.send(&Event::Tick(16.0).value()).expect("updates");
    window.draw().expect("draws");
    assert_eq!(radii(&mut window), [2.0]);
}

#[test]
fn a_stop_pressed_while_a_window_runs_a_task_ends_it() {
    let source = "spin = program(n) do spin(n + 1) done;
init = {n: 0}
update = program(model, event) do
  match event do
    Tick(dt) then {n: model.n + match spawn(program() do spin(0) done).receive() do
      Ok(n) then 0
      Err(why) then 1
    done}
    else model
  done
done
draw = program(model) do [] done
";
    let (engine, _) = engines().into_iter().last().expect("pulley");
    let asked = Arc::new(AtomicBool::new(false));
    let interrupted: Interrupted = {
        let asked = asked.clone();
        Arc::new(move || asked.load(Ordering::SeqCst))
    };
    let wasm = module(source, Target::PulleyLive, HostKind::Turtle);
    let mut window = Interactive::in_engine(
        &engine,
        &wasm,
        Circles::default(),
        Cutoff::Request(interrupted),
        None,
    )
    .expect("starts");
    let presser = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(100));
        asked.store(true, Ordering::SeqCst);
        engine.increment_epoch();
    });
    assert!(window.send(&Event::Tick(16.0).value()).is_err());
    presser.join().expect("presses");
    assert!(window.draw().is_err());
}

fn task_imports(source: &str, target: Target) -> Vec<String> {
    let wasm = module(source, target, HostKind::Turtle);
    let module = Module::new(&build_engine(&engine_config()).expect("engine"), wasm)
        .expect("a valid module");
    module
        .imports()
        .filter(|i| i.module() == "goat" && (i.name() == "stuck" || i.name().starts_with("task-")))
        .map(|i| i.name().to_string())
        .collect()
}

const SPAWNS_AND_WAITS: &str = "talk = channel();
talk.send(1);
job = spawn(program() do talk.receive() done);
print(job.receive())";

#[test]
fn no_board_module_imports_a_task_call() {
    for target in [
        Target::Embedded(EmbeddedLimits::C3),
        Target::Embedded(EmbeddedLimits::C6),
        Target::Embedded(EmbeddedLimits::RP2040),
        Target::Wasm(Profile::Embedded),
        Target::Wamr,
    ] {
        assert_eq!(
            task_imports(SPAWNS_AND_WAITS, target),
            Vec::<String>::new(),
            "{target:?}"
        );
    }
}

#[test]
fn only_a_program_that_spawns_imports_task_calls() {
    let hosted = Target::Wasm(Profile::Desktop);
    let mut all = task_imports(SPAWNS_AND_WAITS, hosted);
    all.sort();
    assert_eq!(
        all,
        [
            "stuck",
            "task-drop",
            "task-new",
            "task-ready",
            "task-start",
            "task-wait",
            "task-why"
        ]
    );
    let channels = "talk = channel();\ntalk.send(1);\nprint(talk.receive())";
    assert_eq!(task_imports(channels, hosted), Vec::<String>::new());
}
