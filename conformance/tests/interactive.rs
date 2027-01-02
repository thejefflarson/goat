//! The interactive export contract (ADR 0015): setup, event constructors,
//! update, draw, release and shutdown, run on the MIR interpreter and on wasm.
//! The two must agree on the model after every event and on the scene `draw`
//! streams, command for command, and leave nothing allocated.

use conformance::Runtime;
use goat::{Boundary, HostValue, SceneCommand, SceneHost};
use goat_cli::Guest as WasmGuest;
use goat_mir::{HeapKind, Layout, MTy, Program, Session, Value};
use std::time::{Duration, Instant};

const EXAMPLE: &str = include_str!("../../examples/interactive.goat");
const SHAPES: &str = include_str!("../../examples/shapes.goat");

const HEADER: usize = 8;
const SLOT: usize = 8;
const EVENTS: [&str; 6] = [
    "Tick",
    "KeyDown",
    "KeyUp",
    "PointerMove",
    "PointerDown",
    "PointerUp",
];

/// A pointer program that draws the path the pointer has dragged and handles
/// no `Tick`.
const SKETCH: &str = r##"
init = {down: false, path: [{x: 0, y: 0}]}

update = program(model, event) do
  match event do
    PointerDown(p) then {down: true, path: [p]}
    PointerMove(p) then if model.down then {down: true, path: Link(p, model.path)} else model done
    PointerUp(p) then {down: false, path: model.path}
  done
done

draw = program(model) do
  [Polyline({points: model.path, color: "#0a0"}), Line({x1: 0, y1: 0, x2: 1, y2: 1, color: "black"})]
done
"##;

#[derive(Clone, Debug)]
enum Event {
    Tick(f64),
    KeyDown(&'static str),
    KeyUp(&'static str),
    Pointer(&'static str, f64, f64),
}

impl Event {
    fn label(&self) -> String {
        match self {
            Event::Tick(_) => "Tick".into(),
            Event::KeyDown(_) => "KeyDown".into(),
            Event::KeyUp(_) => "KeyUp".into(),
            Event::Pointer(kind, ..) => format!("Pointer{kind}"),
        }
    }
}

fn example_script() -> Vec<Event> {
    let keys = [
        "ArrowRight",
        "ArrowRight",
        "ArrowUp",
        "a",
        "ArrowLeft",
        "ArrowDown",
        "ArrowUpp",
        "",
    ];
    keys.iter()
        .flat_map(|k| [Event::Tick(16.0), Event::KeyDown(k)])
        .chain([Event::KeyUp("ArrowUp")])
        .collect()
}

fn sketch_script() -> Vec<Event> {
    let at = |kind, x, y| Event::Pointer(kind, x, y);
    vec![
        at("Move", 5.0, 5.0),
        at("Down", 1.0, 2.0),
        at("Move", 3.0, 4.0),
        at("Move", 5.0, 6.0),
        at("Up", 7.0, 8.0),
        at("Move", 9.0, 9.0),
        at("Down", -1.0, -2.0),
    ]
}

fn program(source: &str) -> Program {
    let checked = goat_testkit::turtle::check(source).expect("program type-checks");
    let program = goat_mir::mono(&checked).expect("program monomorphizes");
    assert_eq!(goat_mir::verify(&program), Ok(()));
    program
}

fn native(runtime: Runtime) -> bool {
    runtime == Runtime::Native && goat_native_driver::clang_available()
}

/// The raw exports of a compiled program, on the backend this run checks:
/// native under `GOAT_RUNTIME=native`, else wasm. A model or an event is the
/// address (native) or offset (wasm) the program gave.
enum Driver<H: goat::Host + 'static> {
    Wasm(WasmGuest<H>),
    Native(goat_native_driver::Guest<H>),
}

impl<H: goat::Host + 'static> Driver<H> {
    fn new(runtime: Runtime, program: &Program, host: H) -> Driver<H> {
        if native(runtime) {
            let library =
                goat_native_driver::build_program(program).expect("program builds natively");
            Driver::Native(goat_native_driver::Guest::new(library, host).expect("library loads"))
        } else {
            let wasm = goat_wasm::emit(program).expect("program emits");
            Driver::Wasm(WasmGuest::new(&wasm, host).expect("module instantiates"))
        }
    }

    fn subscribed(&mut self, label: &str) -> bool {
        match self {
            Driver::Wasm(g) => g.exports().contains(&format!("goat_event_{label}")),
            Driver::Native(g) => g.subscriptions().iter().any(|s| s == label),
        }
    }

    fn setup(&mut self) -> Result<usize, String> {
        match self {
            Driver::Wasm(g) => g.call::<_, i32>("goat_setup", ()).map(|m| m as usize),
            Driver::Native(g) => g.setup(),
        }
    }

    fn event(&mut self, event: &Event) -> Result<usize, String> {
        let label = event.label();
        match self {
            Driver::Wasm(g) => {
                let name = format!("goat_event_{label}");
                match event {
                    Event::Tick(dt) => g.call::<_, i32>(&name, *dt),
                    Event::KeyDown(key) | Event::KeyUp(key) => {
                        let key = g.string(key)?;
                        g.call(&name, key)
                    }
                    Event::Pointer(_, x, y) => g.call(&name, (*x, *y)),
                }
                .map(|e| e as usize)
            }
            Driver::Native(g) => {
                use goat_native_driver::interactive::Arg;
                match event {
                    Event::Tick(dt) => g.event(&label, &[Arg::Float(*dt)]),
                    Event::KeyDown(key) | Event::KeyUp(key) => {
                        let key = g.string(key)?;
                        g.event(&label, &[Arg::Object(key)])
                    }
                    Event::Pointer(_, x, y) => g.event(&label, &[Arg::Float(*x), Arg::Float(*y)]),
                }
            }
        }
    }

    fn update(&mut self, model: usize, event: usize) -> Result<usize, String> {
        match self {
            Driver::Wasm(g) => g
                .call::<_, i32>("goat_update", (model as i32, event as i32))
                .map(|m| m as usize),
            Driver::Native(g) => g.update(model, event),
        }
    }

    fn draw(&mut self, model: usize) -> Result<(), String> {
        match self {
            Driver::Wasm(g) => g.call::<_, ()>("goat_draw", model as i32),
            Driver::Native(g) => g.draw(model),
        }
    }

    fn release_model(&mut self, model: usize) {
        match self {
            Driver::Wasm(g) => g.call::<_, ()>("goat_release_model", model as i32).unwrap(),
            Driver::Native(g) => g.release_model(model).unwrap(),
        }
    }

    fn shutdown(&mut self) {
        match self {
            Driver::Wasm(g) => g.call::<_, ()>("goat_shutdown", ()).unwrap(),
            Driver::Native(g) => g.shutdown().unwrap(),
        }
    }

    fn live(&mut self) -> u32 {
        match self {
            Driver::Wasm(g) => g.live_allocs().unwrap(),
            Driver::Native(g) => g.live_allocs(),
        }
    }

    /// Slot `slot` of the model, a number of type `ty`.
    fn number(&mut self, model: usize, slot: usize, ty: MTy) -> f64 {
        let at = HEADER + SLOT * slot;
        let bytes = match self {
            Driver::Wasm(g) => g.read(model + at, 8).expect("model readable"),
            // SAFETY: `model` is a live object the program returned, and the
            // slot lies inside it.
            Driver::Native(g) => unsafe { g.read(model, at, 8) },
        };
        let bytes = bytes.try_into().unwrap();
        match ty {
            MTy::Int => i64::from_le_bytes(bytes) as f64,
            _ => f64::from_le_bytes(bytes),
        }
    }

    fn into_host(self) -> H {
        match self {
            Driver::Wasm(g) => g.into_host(),
            Driver::Native(g) => g.into_host(),
        }
    }
}

/// A key press: the event constructor, then `update`.
fn press(driver: &mut Driver<SceneHost>, model: usize, key: &'static str) -> Result<usize, String> {
    let event = driver.event(&Event::KeyDown(key))?;
    driver.update(model, event)
}

/// What one backend did with a script.
#[derive(Debug, PartialEq)]
struct Trace {
    /// The leading numeric fields of the model after each handled event.
    models: Vec<Vec<f64>>,
    /// Every `scene.*` call, in order.
    scene: Vec<SceneCommand>,
    live: usize,
}

/// Run `script` on the interpreter, skipping events `update` does not handle
/// (the host never sends one). `numbers` is how many leading model fields are
/// numbers to record.
fn interpreted(program: &Program, script: &[Event], numbers: usize) -> Trace {
    let mut host = SceneHost::default();
    let (mut session, mut model) = Session::setup(program, &mut host).expect("setup runs");
    let mut models = Vec::new();
    let handled: Vec<&Event> = script
        .iter()
        .filter(|e| session.handles(&e.label()))
        .collect();
    for event in handled {
        let built = match event {
            Event::Tick(dt) => session.event("Tick", vec![Value::Float(*dt)]),
            Event::KeyDown(key) | Event::KeyUp(key) => {
                let key = session.string(key).expect("string allocates");
                session.event(&event.label(), vec![key])
            }
            Event::Pointer(_, x, y) => {
                session.event(&event.label(), vec![Value::Float(*x), Value::Float(*y)])
            }
        }
        .expect("event constructs");
        model = session.update(model, built).expect("update runs");
        session.draw(model).expect("draw runs");
        let fields = session.fields(model).unwrap();
        models.push(
            fields
                .iter()
                .take(numbers)
                .map(|v| match v {
                    Value::Float(x) => *x,
                    Value::Int(n) => *n as f64,
                    other => panic!("not a number: {other:?}"),
                })
                .collect(),
        );
    }
    session.release_model(model).unwrap();
    let live = session.shutdown().expect("shutdown runs");
    Trace {
        models,
        scene: host.commands,
        live,
    }
}

fn compiled(runtime: Runtime, program: &Program, script: &[Event], numbers: usize) -> Trace {
    let mut driver = Driver::new(runtime, program, SceneHost::default());
    let mut model = driver.setup().expect("setup runs");
    let slots = model_slots(program);
    let mut models = Vec::new();
    let handled: Vec<&Event> = script
        .iter()
        .filter(|e| driver.subscribed(&e.label()))
        .collect();
    for event in handled {
        let built = driver.event(event).expect("event constructs");
        model = driver.update(model, built).expect("update runs");
        driver.draw(model).expect("draw runs");
        models.push(
            (0..numbers)
                .map(|i| driver.number(model, i, slots[i]))
                .collect(),
        );
    }
    driver.release_model(model);
    driver.shutdown();
    let live = driver.live() as usize;
    Trace {
        models,
        scene: driver.into_host().commands,
        live,
    }
}

/// The type of each field of the model, in slot order.
fn model_slots(program: &Program) -> Vec<MTy> {
    let update = program.interactive.as_ref().expect("interactive").update;
    let MTy::Ptr(HeapKind::Record(layout)) = program.funcs[update.0 as usize].params[1].1 else {
        panic!("the model is a record");
    };
    match &program.layouts[layout.0 as usize] {
        Layout::Record(fields) => fields.clone(),
        Layout::Variant(_) => panic!("the model is a record"),
    }
}

fn export_names(wasm: &[u8]) -> Vec<String> {
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, wasm).unwrap();
    module.exports().map(|e| e.name().to_string()).collect()
}

fn subscriptions(source: &str) -> Vec<String> {
    let wasm = goat::compile(
        source,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let exports = export_names(&wasm);
    EVENTS
        .iter()
        .filter(|e| exports.contains(&format!("goat_event_{e}")))
        .map(|e| e.to_string())
        .collect()
}

fn the_model_and_the_scene_agree_on_both_backends_and_nothing_leaks(runtime: Runtime) {
    let program = program(EXAMPLE);
    let script = example_script();
    let interp = interpreted(&program, &script, 3);
    let wasm = compiled(runtime, &program, &script, 3);
    assert_eq!(wasm, interp);
    assert_eq!(interp.live, 0, "leaked");
}

fn arrow_keys_reach_the_branch_that_matches_them(runtime: Runtime) {
    let program = program(EXAMPLE);
    let script = [
        Event::KeyDown("ArrowRight"),
        Event::KeyDown("ArrowRight"),
        Event::KeyDown("ArrowUp"),
        Event::KeyDown("ArrowLeft"),
        Event::KeyDown("ArrowDown"),
        Event::KeyDown("a"),
        Event::KeyDown("ArrowUpp"),
        Event::KeyDown(""),
    ];
    let expected = [
        (10.0, 0.0),
        (20.0, 0.0),
        (20.0, -10.0),
        (10.0, -10.0),
        (10.0, 0.0),
        (10.0, 0.0),
        (10.0, 0.0),
        (10.0, 0.0),
    ];
    for trace in [
        interpreted(&program, &script, 3),
        compiled(runtime, &program, &script, 3),
    ] {
        let seen: Vec<(f64, f64)> = trace.models.iter().map(|m| (m[1], m[2])).collect();
        assert_eq!(seen, expected);
        assert_eq!(trace.live, 0);
    }
}

#[test]
fn the_picture_is_streamed_as_one_bracketed_frame_per_draw() {
    let program = program(EXAMPLE);
    let trace = interpreted(&program, &[Event::KeyDown("ArrowRight")], 3);
    use SceneCommand::*;
    assert_eq!(
        trace.scene,
        [
            Begin,
            Line {
                from: (0.0, 0.0),
                to: (10.0, 0.0),
                color: "red".into()
            },
            PolylineBegin("blue".into()),
            Vertex(0.0, 0.0),
            Vertex(10.0, 0.0),
            Vertex(10.0, 0.0),
            PolylineEnd,
            End,
        ]
    );
}

fn a_polyline_grows_with_the_pointer_path_on_both_backends(runtime: Runtime) {
    let program = program(SKETCH);
    let script = sketch_script();
    let interp = interpreted(&program, &script, 0);
    let wasm = compiled(runtime, &program, &script, 0);
    assert_eq!(wasm, interp);
    assert_eq!(interp.live, 0, "leaked");
    let frames = interp
        .scene
        .iter()
        .filter(|c| **c == SceneCommand::Begin)
        .count();
    assert_eq!(frames, script.len());
    let vertices = interp
        .scene
        .iter()
        .filter(|c| matches!(c, SceneCommand::Vertex(..)))
        .count();
    assert!(vertices > script.len(), "{vertices}");
}

fn circle_rect_and_text_stream_the_same_scene_on_both_backends(runtime: Runtime) {
    let program = program(SHAPES);
    let script = [Event::Tick(16.0), Event::Tick(16.0)];
    let interp = interpreted(&program, &script, 1);
    let wasm = compiled(runtime, &program, &script, 1);
    assert_eq!(wasm, interp);
    assert_eq!(interp.live, 0, "leaked");
    use SceneCommand::*;
    let frame = |x: f64| {
        [
            Begin,
            Rect {
                origin: (10.0, 10.0),
                size: (200.0, 80.0),
                color: "#fa0".into(),
            },
            Circle {
                center: (x, 50.0),
                radius: 20.0,
                color: "blue".into(),
            },
            Text {
                origin: (20.0, 20.0),
                text: "goat".into(),
                color: "black".into(),
            },
            End,
        ]
    };
    let expected: Vec<_> = [frame(50.0), frame(60.0)].concat();
    assert_eq!(interp.scene, expected);
}

const LABELS: &str = r#"
init = {n: 0}
update = program(model, event) do match event do Tick(dt) then model done done
draw = program(model) do
  [Text({x: 1.5, y: -2, text: "héllo ☃", color: "red"}), Text({x: 0, y: 0, text: "", color: "red"})]
done
"#;

fn text_carries_any_string_across_the_boundary(runtime: Runtime) {
    let program = program(LABELS);
    let script = [Event::Tick(1.0)];
    let interp = interpreted(&program, &script, 0);
    assert_eq!(compiled(runtime, &program, &script, 0), interp);
    let texts: Vec<_> = interp
        .scene
        .iter()
        .filter_map(|c| match c {
            SceneCommand::Text { text, .. } => Some(text.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(texts, ["h\u{e9}llo \u{2603}", ""]);
}

#[test]
fn only_the_events_update_handles_are_exported() {
    assert_eq!(subscriptions(EXAMPLE), ["Tick", "KeyDown"]);
    assert_eq!(
        subscriptions(SKETCH),
        ["PointerMove", "PointerDown", "PointerUp"]
    );
    let key_only = EXAMPLE.replace("    Tick(dt) then {...model, ticks: model.ticks + 1}\n", "");
    assert_eq!(subscriptions(&key_only), ["KeyDown"]);
}

#[test]
fn an_else_arm_adds_no_subscription() {
    let source = r#"
init = {n: 0}
update = program(model, event) do
  match event do
    Tick(dt) then {n: model.n + 1}
  else model done
done
draw = program(model) do [] done
"#;
    assert_eq!(subscriptions(source), ["Tick"]);
}

#[test]
fn an_interactive_module_exports_the_contract_and_not_an_entry() {
    let wasm = goat::compile(
        EXAMPLE,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let exports = export_names(&wasm);
    for name in [
        "goat_setup",
        "goat_update",
        "goat_draw",
        "goat_release_model",
        "goat_shutdown",
        "goat_alloc",
        "goat_live_allocs",
        "memory",
    ] {
        assert!(exports.iter().any(|e| e == name), "{name} in {exports:?}");
    }
    assert!(!exports.iter().any(|e| e == "goat_entry"), "{exports:?}");
}

fn setup_hands_the_host_a_model_with_count_one(runtime: Runtime) {
    let mut driver = Driver::new(runtime, &program(EXAMPLE), SceneHost::default());
    let model = driver.setup().unwrap();
    assert_eq!(driver.number(model, 1, MTy::Float), 0.0);
    driver.draw(model).unwrap();
    driver.draw(model).unwrap();
    driver.release_model(model);
    driver.shutdown();
    assert_eq!(driver.live(), 0);
    assert_eq!(driver.into_host().commands.len(), 2 * 8);
}

const MANY_POINTS: &str = r#"
init = {n: 100001}
update = program(model, event) do
  match event do Tick(dt) then model done
done
points = program(n, acc) do
  if n == 0 then acc else points(n - 1, Link({x: n, y: n}, acc)) done
done
draw = program(model) do
  [Polyline({points: points(model.n, []), color: "red"})]
done
"#;

fn goat_sets_no_cap_on_the_points_in_a_picture(runtime: Runtime) {
    let program = program(MANY_POINTS);
    let mut host = SceneHost::default();
    let (mut session, model) = Session::setup(&program, &mut host).unwrap();
    session.draw(model).expect("draw runs");

    let mut driver = Driver::new(runtime, &program, SceneHost::default());
    let model = driver.setup().unwrap();
    driver.draw(model).expect("draw runs");
}

fn a_color_outside_the_allowlist_traps(runtime: Runtime) {
    let source = SKETCH.replace("#0a0", "red; alert(1)");
    let program = program(&source);
    let mut driver = Driver::new(runtime, &program, SceneHost::default());
    let model = driver.setup().unwrap();
    let error = driver.draw(model).unwrap_err();
    assert!(error.contains("trapped"), "{error}");
}

#[test]
fn a_program_without_all_three_still_runs_once() {
    let src = "init = {x: 1}\ndraw = program(model) do [] done\nprint(init.x + 1)";
    let wasm = goat::compile(
        src,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let exports = export_names(&wasm);
    assert!(exports.iter().any(|e| e == "goat_entry"), "{exports:?}");
    assert!(!exports.iter().any(|e| e == "goat_setup"), "{exports:?}");
    let run = goat_cli::run(&wasm).expect("runs");
    assert_eq!(run.printed, ["2"]);
    assert_eq!(run.live_allocs, 0);
}

#[test]
fn rebinding_a_contract_name_reverts_to_running_once() {
    let src = format!("{EXAMPLE}\ninit = 7\nprint(init)\n");
    let wasm = goat::compile(
        &src,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let run = goat_cli::run(&wasm).expect("runs");
    assert_eq!(run.printed, ["7"]);
}

const ARROW_DRAW: &str = include_str!("../../examples/arrow_draw.goat");

fn polylines(scene: &[SceneCommand]) -> Vec<Vec<(f64, f64)>> {
    let mut frames = Vec::new();
    for command in scene {
        match command {
            SceneCommand::Begin => frames.push(Vec::new()),
            SceneCommand::Vertex(x, y) => frames.last_mut().unwrap().push((*x, *y)),
            _ => {}
        }
    }
    frames
}

fn arrow_draw_accumulates_a_trail_on_both_backends_and_nothing_leaks(runtime: Runtime) {
    let program = program(ARROW_DRAW);
    let script = [
        Event::KeyDown("ArrowRight"),
        Event::KeyDown("ArrowUp"),
        Event::KeyDown("x"),
        Event::KeyDown("ArrowLeft"),
        Event::KeyDown("ArrowDown"),
    ];
    let interp = interpreted(&program, &script, 0);
    let wasm = compiled(runtime, &program, &script, 0);
    assert_eq!(wasm, interp);
    assert_eq!(interp.live, 0, "leaked");
    let frames = polylines(&interp.scene);
    assert_eq!(frames.len(), script.len());
    assert_eq!(frames[0], [(10.0, 0.0), (0.0, 0.0)]);
    assert_eq!(
        frames[4],
        [
            (0.0, 0.0),
            (0.0, -10.0),
            (10.0, -10.0),
            (10.0, 0.0),
            (0.0, 0.0)
        ]
    );
}

#[test]
fn arrow_draw_subscribes_to_key_presses_only() {
    assert_eq!(subscriptions(ARROW_DRAW), ["KeyDown"]);
}

const SPINNING: &str = r#"
init = {n: 0}
spin = program(n) do if n < 0 then n else spin(n + 1) done done
update = program(model, event) do
  match event do Tick(dt) then {n: spin(0)} done
done
draw = program(model) do [] done
"#;

#[test]
fn a_helper_update_that_never_returns_traps_at_its_budget() {
    let wasm = goat::compile(
        SPINNING,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let mut guest =
        WasmGuest::with_timeout(&wasm, SceneHost::default(), Duration::from_millis(100)).unwrap();
    let model: i32 = guest.call("goat_setup", ()).unwrap();
    let tick: i32 = guest.call("goat_event_Tick", 16.0f64).unwrap();
    let error = guest
        .call::<_, i32>("goat_update", (model, tick))
        .expect_err("a runaway update must trap, not hang");
    assert!(error.contains("ran for more than 100 ms"), "{error}");
}

fn ordinary_updates_run_many_times_with_no_bound(runtime: Runtime) {
    let mut driver = Driver::new(runtime, &program(ARROW_DRAW), SceneHost::default());
    let mut model = driver.setup().unwrap();
    for _ in 0..2_000 {
        model = press(&mut driver, model, "ArrowRight").unwrap();
    }
    driver.release_model(model);
    driver.shutdown();
    assert_eq!(driver.live(), 0);
}

#[test]
fn a_helpers_budget_restarts_with_every_call() {
    let wasm = goat::compile(
        ARROW_DRAW,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let timeout = Duration::from_millis(100);
    let mut guest = WasmGuest::with_timeout(&wasm, SceneHost::default(), timeout).unwrap();
    let mut model: i32 = guest.call("goat_setup", ()).unwrap();
    let started = Instant::now();
    while started.elapsed() < 3 * timeout {
        let key = guest.string("ArrowRight").unwrap();
        let event: i32 = guest.call("goat_event_KeyDown", key).unwrap();
        model = guest.call("goat_update", (model, event)).unwrap();
    }
}

/// An all-scalar model, so a steady-state `update` allocates nothing but the
/// model's own cell, which it should reuse.
const COUNTER: &str = r##"
init = {x: 0 + 0, y: 0, n: 0}

update = program(model, event) do
  match event do
    KeyDown(key) then {...model, x: model.x + 1, n: model.n + 1}
  else model done
done

draw = program(model) do
  [Line({x1: 0, y1: 0, x2: model.x, y2: model.y, color: "black"})]
done
"##;

fn update_reuses_the_models_cell_on_both_backends_and_nothing_leaks(runtime: Runtime) {
    let program = program(COUNTER);
    let mut host = SceneHost::default();
    let (mut session, mut model) = Session::setup(&program, &mut host).expect("setup runs");
    let first = model;
    for _ in 0..50 {
        let key = session.string("a").expect("string allocates");
        let event = session
            .event("KeyDown", vec![key])
            .expect("event constructs");
        model = session.update(model, event).expect("update runs");
        assert_eq!(model, first, "interpreter allocated a fresh model");
    }
    assert_eq!(session.fields(model).unwrap()[0], Value::Int(50));
    session.release_model(model).unwrap();
    assert_eq!(session.shutdown().unwrap(), 0, "interpreter leaked");

    let mut driver = Driver::new(runtime, &program, SceneHost::default());
    let mut model = driver.setup().expect("setup runs");
    let first = model;
    for _ in 0..50 {
        model = press(&mut driver, model, "a").expect("update runs");
        assert_eq!(model, first, "the compiled program allocated a fresh model");
    }
    assert_eq!(driver.number(model, 0, MTy::Int), 50.0);
    driver.release_model(model);
    driver.shutdown();
    assert_eq!(driver.live(), 0, "the compiled program leaked");
}

/// A host that keeps the raw bytes of each frame it is handed.
#[derive(Default)]
struct Frames {
    scene: SceneHost,
    frames: Vec<Vec<u8>>,
}

impl goat::Host for Frames {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        self.scene.signature(module, name)
    }

    fn call(&mut self, module: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        self.scene.call(module, name, args)
    }

    fn frame(&mut self, bytes: &[u8]) -> Result<(), String> {
        self.frames.push(bytes.to_vec());
        self.scene.frame(bytes)
    }
}

fn each_draw_hands_the_host_one_frame_and_both_backends_encode_the_same_bytes(runtime: Runtime) {
    let program = program(SHAPES);
    let mut host = Frames::default();
    let (mut session, model) = Session::setup(&program, &mut host).expect("setup runs");
    session.draw(model).expect("draw runs");
    session.draw(model).expect("draw runs");
    session.release_model(model).unwrap();
    session.shutdown().unwrap();
    let interpreted = host.frames;

    let mut driver = Driver::new(runtime, &program, Frames::default());
    let model = driver.setup().expect("setup runs");
    for _ in 0..2 {
        driver.draw(model).expect("draw runs");
    }
    driver.release_model(model);
    driver.shutdown();
    assert_eq!(driver.live(), 0, "leaked");
    let compiled = driver.into_host().frames;

    assert_eq!(interpreted.len(), 2, "one frame call per draw");
    assert_eq!(compiled, interpreted);
    assert_eq!(interpreted[0][0], goat_mir::frame::VERSION);
}

fn heavy(shapes: usize, text_bytes: usize) -> String {
    format!(
        "init = {{n: 0}}\n\
         update = program(model, event) do match event do Tick(dt) then model done done\n\
         grow = program(n, acc) do\n\
           if n == 0 then acc\n\
           else grow(n - 1, Link(Text({{x: 0, y: 0, text: \"{}\", color: \"red\"}}), acc)) done\n\
         done\n\
         draw = program(model) do grow({shapes}, []) done\n",
        "x".repeat(text_bytes)
    )
}

fn a_picture_past_the_frame_size_limit_traps_on_both_backends(runtime: Runtime) {
    let program = program(&heavy(20_000, 1_000));
    let mut host = SceneHost::default();
    let (mut session, model) = Session::setup(&program, &mut host).expect("setup runs");
    let error = session.draw(model).expect_err("too big");
    assert!(format!("{error:?}").contains("too big"), "{error:?}");

    let mut driver = Driver::new(runtime, &program, SceneHost::default());
    let model = driver.setup().expect("setup runs");
    let error = driver.draw(model).expect_err("too big");
    assert!(error.contains("too big"), "{error}");
}

fn a_picture_under_the_limit_that_outgrows_the_buffer_draws_whole(runtime: Runtime) {
    let program = program(&heavy(2_000, 1_000));
    let mut host = Frames::default();
    let (mut session, model) = Session::setup(&program, &mut host).expect("setup runs");
    session.draw(model).expect("draw runs");
    let interpreted = host.frames;
    assert!(interpreted[0].len() > 2_000_000);

    let mut driver = Driver::new(runtime, &program, Frames::default());
    let model = driver.setup().expect("setup runs");
    driver.draw(model).expect("draw runs");
    assert_eq!(driver.into_host().frames, interpreted);
}

const STOPS_IN_UPDATE: &str = r#"
init = {n: 0, who: join_text("up", "date")}
update = program(model, event) do
  match event do Tick(dt) then trap(join_text("no ", model.who)) done
done
draw = program(model) do [] done
"#;

const STOPS_IN_DRAW: &str = r#"
init = {who: join_text("dr", "aw")}
update = program(model, event) do
  match event do Tick(dt) then model done
done
draw = program(model) do
  if byte_length(model.who) > 0 then trap(join_text("no ", model.who)) else [] done
done
"#;

fn a_computed_trap_in_update_or_draw_reports_that_text(runtime: Runtime) {
    let mut driver = Driver::new(runtime, &program(STOPS_IN_UPDATE), SceneHost::default());
    let model = driver.setup().unwrap();
    let tick = driver.event(&Event::Tick(16.0)).unwrap();
    let error = driver.update(model, tick).unwrap_err();
    assert!(error.contains("no update"), "{error}");

    let mut driver = Driver::new(runtime, &program(STOPS_IN_DRAW), SceneHost::default());
    let model = driver.setup().unwrap();
    let error = driver.draw(model).unwrap_err();
    assert!(error.contains("no draw"), "{error}");
}

/// A pointer program whose contract is bound past lines that take lists apart,
/// with their names read by all three functions.
const APART: &str = r##"
colors = ["#0a0", "black"]
[ink, ...others] = colors
init = {down: false, path: [{x: 0, y: 0}]}
starts = [1, 2]
[left, top] = starts

update = program(model, event) do
  match event do
    PointerDown(p) then {down: true, path: [{x: p.x + left, y: p.y + top}]}
    PointerMove(p) then if model.down then {down: true, path: Link(p, model.path)} else model done
    PointerUp(p) then {down: false, path: model.path}
  done
done
[paper] = others

draw = program(model) do
  [Polyline({points: model.path, color: ink}), Line({x1: left, y1: top, x2: 1, y2: 1, color: paper})]
done
[last, ...none] = others
"##;

fn a_contract_past_list_destructurings_draws_the_same_on_both_backends(runtime: Runtime) {
    let program = program(APART);
    let script = sketch_script();
    let interp = interpreted(&program, &script, 0);
    let wasm = compiled(runtime, &program, &script, 0);
    assert_eq!(wasm, interp);
    assert!(!interp.scene.is_empty());
    assert_eq!(interp.live, 0, "leaked");
}

/// The list is emptied by a call, so its length is known only when it runs.
fn a_list_that_does_not_fit_stops_setup_before_any_frame(runtime: Runtime) {
    let source = APART.replace(
        "starts = [1, 2]",
        "starts = keep([1, 2], program(n) do n > 5 done)",
    );
    let program = program(&source);
    let message = "this list is empty but the pattern takes 2";

    let mut host = SceneHost::default();
    let error = Session::setup(&program, &mut host)
        .map(|_| ())
        .expect_err("setup stops");
    assert!(format!("{error:?}").contains(message), "{error:?}");
    assert!(host.commands.is_empty());

    let mut driver = Driver::new(runtime, &program, SceneHost::default());
    let error = driver.setup().unwrap_err();
    assert!(error.contains(message), "{error}");
    assert!(driver.into_host().commands.is_empty());
}

conformance::suite!(Wasmtime Native; a_contract_past_list_destructurings_draws_the_same_on_both_backends a_list_that_does_not_fit_stops_setup_before_any_frame the_model_and_the_scene_agree_on_both_backends_and_nothing_leaks arrow_keys_reach_the_branch_that_matches_them a_polyline_grows_with_the_pointer_path_on_both_backends circle_rect_and_text_stream_the_same_scene_on_both_backends text_carries_any_string_across_the_boundary setup_hands_the_host_a_model_with_count_one goat_sets_no_cap_on_the_points_in_a_picture a_color_outside_the_allowlist_traps arrow_draw_accumulates_a_trail_on_both_backends_and_nothing_leaks ordinary_updates_run_many_times_with_no_bound update_reuses_the_models_cell_on_both_backends_and_nothing_leaks each_draw_hands_the_host_one_frame_and_both_backends_encode_the_same_bytes a_picture_past_the_frame_size_limit_traps_on_both_backends a_picture_under_the_limit_that_outgrows_the_buffer_draws_whole a_computed_trap_in_update_or_draw_reports_that_text);
