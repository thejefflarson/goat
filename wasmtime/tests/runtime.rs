//! A Rust embedder's view: compile against a `HostInterface`, then run the
//! module through the native drivers.

use goat::{Boundary, Host, HostInterface, HostValue, SceneSink};
use goat_wasmtime::{
    Cutoff, Event, Interactive, Interrupted, Reloaded, ResetReason, build_engine, engine_config,
    interruptible, pulley, run_to_end, run_to_end_in,
};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use wasmtime::Engine;

#[derive(Default)]
struct Synth {
    beeps: Vec<f64>,
}

impl Host for Synth {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        match (module, name) {
            ("synth", "beep") => Some((vec![Boundary::Number], Boundary::Unit)),
            ("synth", "volume") => Some((vec![], Boundary::Number)),
            _ => None,
        }
    }

    fn call(&mut self, _: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        match (name, args) {
            ("beep", [HostValue::Number(pitch)]) => {
                self.beeps.push(*pitch);
                Ok(HostValue::Unit)
            }
            ("volume", []) => Ok(HostValue::Number(0.5)),
            _ => Err(format!("bad call to synth.{name}")),
        }
    }
}

fn synth_interface() -> HostInterface {
    HostInterface::with_stdlib(
        "beep = foreign \"synth\" \"beep\" (Number) -> Unit\n\
         volume = foreign \"synth\" \"volume\" () -> Number\n",
    )
}

#[test]
fn a_run_once_program_prints_and_calls_the_host() {
    let wasm = goat::compile(
        "print(\"hello\"); beep(volume() * 8); print(1 + 2)",
        goat::Target::Wasm(goat::Profile::Desktop),
        &synth_interface(),
    )
    .map(|c| c.code)
    .expect("compiles");
    let finished = run_to_end(&wasm, Synth::default()).expect("runs");
    assert_eq!(finished.printed, ["hello", "3"]);
    assert_eq!(finished.host.beeps, [4.0]);
    assert_eq!(finished.result, Ok(0));
}

#[test]
fn a_trap_keeps_the_output_and_names_the_message() {
    let wasm = goat::compile(
        "print(\"before\"); trap(\"boom\")",
        goat::Target::Wasm(goat::Profile::Desktop),
        &HostInterface::with_stdlib(""),
    )
    .map(|c| c.code)
    .expect("compiles");
    let finished = run_to_end(&wasm, goat::NoHost).expect("instantiates");
    assert_eq!(finished.printed, ["before"]);
    assert_eq!(finished.result.unwrap_err().message, "boom");
}

const SPIN: &str = "spin = program(n) do if n < 0 then n else spin(n + 1) done done\nspin(0)";

/// The Goat app's engine: Pulley, with the user able to end a call.
fn app_engine() -> Engine {
    let mut config = engine_config();
    pulley(&mut config).expect("pulley");
    interruptible(&mut config);
    build_engine(&config).expect("an engine")
}

fn app_program(source: &str, target: goat::Target) -> Vec<u8> {
    goat::compile(source, target, &HostInterface::of(goat::HostKind::Turtle))
        .map(|c| c.code)
        .expect("compiles")
}

/// A request the test makes from another thread, as a Stop button does.
struct Stop(Arc<AtomicBool>, Engine);

impl Stop {
    fn new(engine: &Engine) -> (Stop, Interrupted) {
        let asked = Arc::new(AtomicBool::new(false));
        let read = Arc::clone(&asked);
        let interrupted: Interrupted = Arc::new(move || read.load(Ordering::SeqCst));
        (Stop(asked, engine.clone()), interrupted)
    }

    fn press(&self) {
        self.0.store(true, Ordering::SeqCst);
        self.1.increment_epoch();
    }

    fn press_soon(self) {
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(100));
            self.press();
        });
    }
}

#[test]
fn a_stop_ends_a_run_once_program_that_never_ends() {
    let wasm = app_program(SPIN, goat::Target::Pulley);
    let engine = app_engine();
    let (stop, interrupted) = Stop::new(&engine);
    stop.press_soon();
    let finished =
        run_to_end_in(&engine, &wasm, goat::NoHost, Some(interrupted), None).expect("instantiates");
    let message = finished.result.unwrap_err().message;
    assert!(message.contains("interrupt"), "{message}");
}

#[test]
fn a_stop_made_before_a_call_ends_that_call() {
    let wasm = app_program(SPIN, goat::Target::Pulley);
    let engine = app_engine();
    let (stop, interrupted) = Stop::new(&engine);
    stop.press();
    // The first call into the module is already interrupted, whichever one that is.
    let ran = run_to_end_in(&engine, &wasm, goat::NoHost, Some(interrupted), None);
    assert!(ran.map_or(true, |finished| finished.result.is_err()));
}

#[test]
fn a_program_nobody_stops_is_not_disturbed_by_the_epoch() {
    let wasm = app_program("print(1 + 2)", goat::Target::Pulley);
    let engine = app_engine();
    let (_stop, interrupted) = Stop::new(&engine);
    engine.increment_epoch();
    let finished =
        run_to_end_in(&engine, &wasm, goat::NoHost, Some(interrupted), None).expect("runs");
    assert_eq!(finished.printed, ["3"]);
    assert_eq!(finished.result, Ok(0));
}

#[test]
fn a_stop_ends_a_runaway_update_and_the_program_with_it() {
    let engine = app_engine();
    let (stop, interrupted) = Stop::new(&engine);
    let mut program = Interactive::in_engine(
        &engine,
        &app_program(SPINNING, goat::Target::Reloadable),
        Frames::default(),
        Cutoff::Request(interrupted),
        None,
    )
    .expect("starts");
    stop.press_soon();
    assert!(program.send(&Event::Tick(16.0).value()).is_err());
    assert!(program.draw().is_err());
    assert_eq!(program.into_sink().frames, 0);
}

type Line = ((f64, f64), (f64, f64), String);

#[derive(Debug, Default, PartialEq)]
struct Frames {
    frames: usize,
    lines: Vec<Line>,
    vertices: usize,
    filled: Vec<String>,
}

impl SceneSink for Frames {
    fn begin(&mut self) {
        self.frames += 1;
    }

    fn end(&mut self) {}

    fn line(&mut self, from: (f64, f64), to: (f64, f64), color: &str) {
        self.lines.push((from, to, color.to_string()));
    }

    fn polyline_begin(&mut self, _: &str) {}

    fn vertex(&mut self, _: f64, _: f64) {
        self.vertices += 1;
    }

    fn polyline_end(&mut self) {}

    fn circle(&mut self, center: (f64, f64), radius: f64, color: &str) {
        self.filled
            .push(format!("circle {center:?} {radius} {color}"));
    }

    fn rect(&mut self, origin: (f64, f64), size: (f64, f64), color: &str) {
        self.filled
            .push(format!("rect {origin:?} {size:?} {color}"));
    }

    fn text(&mut self, origin: (f64, f64), text: &str, color: &str) {
        self.filled.push(format!("text {origin:?} {text} {color}"));
    }
}

fn module(source: &str) -> Vec<u8> {
    goat::compile(
        source,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles")
}

fn interactive(source: &str) -> Interactive<Frames> {
    Interactive::new(&module(source), Frames::default()).expect("starts")
}

fn budgeted(wasm: &[u8]) -> Interactive<Frames> {
    let budget = Duration::from_millis(500);
    Interactive::with_timeout(wasm, Frames::default(), budget).expect("starts")
}

const EXAMPLE: &str = include_str!("../../examples/interactive.goat");

#[test]
fn an_interactive_program_draws_frames_for_the_events_it_handles() {
    let mut program = interactive(EXAMPLE);
    let mut subscriptions = program.subscriptions().to_vec();
    subscriptions.sort();
    assert_eq!(subscriptions, ["KeyDown", "Tick"]);

    assert!(
        program
            .send(&Event::KeyDown("ArrowRight".into()).value())
            .unwrap()
    );
    assert!(program.send(&Event::Tick(16.0).value()).unwrap());
    program.draw().unwrap();
    assert!(
        program
            .send(&Event::KeyDown("ArrowUp".into()).value())
            .unwrap()
    );
    program.draw().unwrap();

    let (frames, live) = program.finish().expect("tears down");
    assert_eq!(live, 0, "leaked");
    assert_eq!(frames.frames, 2);
    assert_eq!(
        frames.lines,
        [
            ((0.0, 0.0), (10.0, 0.0), "red".to_string()),
            ((0.0, 0.0), (10.0, -10.0), "red".to_string()),
        ]
    );
    assert_eq!(frames.vertices, 6);
}

#[test]
fn circle_rect_and_text_reach_the_native_sink() {
    let mut program = interactive(include_str!("../../examples/shapes.goat"));
    assert!(program.send(&Event::Tick(16.0).value()).unwrap());
    program.draw().unwrap();
    let (frames, live) = program.finish().unwrap();
    assert_eq!(live, 0, "leaked");
    assert_eq!(
        frames.filled,
        [
            "rect (10.0, 10.0) (200.0, 80.0) #fa0",
            "circle (50.0, 50.0) 20 blue",
            "text (20.0, 20.0) goat black",
        ]
    );
}

#[test]
fn an_event_the_program_does_not_handle_is_ignored() {
    let mut program = interactive(EXAMPLE);
    let ignored = Event::PointerDown { x: 1.0, y: 2.0 };
    assert!(!program.send(&ignored.value()).unwrap());
    program.draw().unwrap();
    let (frames, live) = program.finish().unwrap();
    assert_eq!((frames.frames, live), (1, 0));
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
fn a_helper_that_overruns_its_budget_traps_and_stops() {
    let mut program = budgeted(&module(SPINNING));
    let error = program.send(&Event::Tick(16.0).value()).unwrap_err();
    assert!(error.contains("ran for more than 500 ms"), "{error}");
    assert!(program.draw().is_err());
    assert!(program.send(&Event::Tick(16.0).value()).is_err());
    let frames = program.into_sink();
    assert_eq!(frames.frames, 0);
}

#[test]
fn a_color_outside_the_allowlist_traps_the_draw() {
    let source = r#"
init = {n: 0}
update = program(model, event) do match event do Tick(dt) then model done done
draw = program(model) do [Line({x1: 0, y1: 0, x2: 1, y2: 1, color: "red; drop"})] done
"#;
    let mut program = interactive(source);
    let error = program.draw().unwrap_err();
    assert!(error.contains("color wants a name"), "{error}");
}

fn reloadable(source: &str) -> Vec<u8> {
    goat::compile(
        source,
        goat::Target::Reloadable,
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles")
}

fn live(source: &str) -> Interactive<Frames> {
    Interactive::new(&reloadable(source), Frames::default()).expect("starts")
}

/// A model of a number, a string and a list, all on the heap. `step` is the
/// logic a reload can change without touching the model's layout; `extra` is a
/// model field that does.
fn counter(start: i32, step: i32, extra: &str) -> String {
    format!(
        r#"
init = {{x: {start}, color: "red", trail: [{{x: 0, y: 0}}, {{x: 5, y: 5}}]{extra}}}
update = program(model, event) do
  match event do
    Tick(dt) then {{...model, x: model.x + {step}, trail: Link({{x: model.x, y: 1}}, model.trail)}}
  done
done
draw = program(model) do
  [Line({{x1: 0, y1: 0, x2: model.x, y2: 0, color: model.color}}), Polyline({{points: model.trail, color: model.color}})]
done
"#
    )
}

fn tick(program: &mut Interactive<Frames>, times: usize) {
    for _ in 0..times {
        assert!(program.send(&Event::Tick(16.0).value()).unwrap());
    }
}

fn line_to(x: f64) -> Line {
    ((0.0, 0.0), (x, 0.0), "red".to_string())
}

#[test]
fn a_reload_with_the_same_model_layout_keeps_the_model_and_swaps_the_logic() {
    let mut program = live(&counter(0, 1, ""));
    tick(&mut program, 3);
    program.draw().unwrap();

    let reloaded = program.reload(&reloadable(&counter(100, 10, "")));
    assert_eq!(reloaded, Ok(Reloaded::Refreshed));
    tick(&mut program, 1);
    program.draw().unwrap();

    let (frames, live) = program.finish().expect("tears down");
    assert_eq!(live, 0, "leaked");
    assert_eq!(frames.lines, [line_to(3.0), line_to(13.0)]);
    // The two-point trail grew by one point per tick, across the reload.
    assert_eq!(frames.vertices, 5 + 6);
}

#[test]
fn a_window_on_pulley_counts_in_each_module_it_reloads() {
    let live_module = |source: &str| app_program(source, goat::Target::PulleyLive);
    let mut program = Interactive::in_engine(
        &app_engine(),
        &live_module(&counter(0, 1, "")),
        Frames::default(),
        Cutoff::Never,
        None,
    )
    .expect("starts");
    tick(&mut program, 3);

    let reloaded = program.reload(&live_module(&counter(100, 10, "")));
    assert_eq!(reloaded, Ok(Reloaded::Refreshed));
    tick(&mut program, 1);
    program.draw().unwrap();

    let (frames, live) = program.finish().expect("tears down");
    assert_eq!(live, 0, "leaked");
    assert_eq!(frames.lines, [line_to(13.0)]);
}

#[test]
fn a_field_the_new_model_adds_comes_from_the_new_init() {
    let mut program = live(&counter(0, 1, ""));
    tick(&mut program, 3);

    let reloaded = program.reload(&reloadable(&counter(7, 1, ", z: 0")));
    assert_eq!(reloaded, Ok(Reloaded::Refreshed));
    program.draw().unwrap();
    tick(&mut program, 1);
    program.draw().unwrap();

    let (frames, live) = program.finish().expect("tears down");
    assert_eq!(live, 0, "leaked");
    assert_eq!(frames.lines, [line_to(3.0), line_to(4.0)]);
    assert_eq!(frames.vertices, 5 + 6);
}

#[test]
fn a_field_that_changes_type_starts_over_from_the_new_init_and_says_which() {
    let mut program = live(&counter(0, 1, ""));
    tick(&mut program, 3);

    let changed = counter(7, 1, "").replace("color: \"red\"", "color: 5");
    let changed = changed.replace("color: model.color", "color: \"red\"");
    let reloaded = program.reload(&reloadable(&changed));
    assert_eq!(
        reloaded,
        Ok(Reloaded::Reset(reason(
            "type_changed",
            &["color", "String", "Int"]
        )))
    );
    program.draw().unwrap();
    let (frames, live) = program.finish().expect("tears down");
    assert_eq!((frames.lines, live), ([line_to(7.0)].to_vec(), 0));
}

fn reason(kind: &str, args: &[&str]) -> ResetReason {
    ResetReason {
        kind: kind.into(),
        args: args.iter().map(|a| a.to_string()).collect(),
    }
}

#[test]
fn nothing_leaks_across_many_reloads_of_either_kind() {
    let mut program = live(&counter(0, 1, ""));
    for round in 0..6 {
        tick(&mut program, 2);
        program.draw().unwrap();
        let extra = if round % 3 == 2 { ", z: 0" } else { "" };
        program
            .reload(&reloadable(&counter(0, round + 1, extra)))
            .unwrap();
    }
    program.draw().unwrap();
    let (_, live) = program.finish().expect("tears down");
    assert_eq!(live, 0, "leaked");
}

#[test]
fn a_reload_can_change_which_events_the_program_handles() {
    let ticks = counter(0, 1, "");
    let pointer = ticks.replace("Tick(dt)", "PointerDown(at)");
    let mut program = live(&ticks);
    assert_eq!(program.subscriptions(), ["Tick"]);
    assert_eq!(
        program.reload(&reloadable(&pointer)),
        Ok(Reloaded::Refreshed)
    );
    assert_eq!(program.subscriptions(), ["PointerDown"]);
    assert!(!program.send(&Event::Tick(16.0).value()).unwrap());
    assert!(
        program
            .send(&Event::PointerDown { x: 1.0, y: 2.0 }.value())
            .unwrap()
    );
    assert_eq!(program.finish().unwrap().1, 0);
}

#[test]
fn a_reload_that_renumbers_a_tag_inside_the_model_keeps_it() {
    // Tags are numbered across the whole program in label order, so handling
    // `KeyDown`, which sorts before the list's `Link`, moves `Link`'s number.
    // The image names its tags, so the renumbering does not matter.
    let ticks = counter(0, 1, "");
    let keys = ticks.replace("Tick(dt)", "KeyDown(key)");
    let mut program = live(&ticks);
    tick(&mut program, 2);
    assert_eq!(program.reload(&reloadable(&keys)), Ok(Reloaded::Refreshed));
    assert!(program.send(&Event::KeyDown("a".into()).value()).unwrap());
    program.draw().unwrap();
    let (frames, live) = program.finish().unwrap();
    assert_eq!((frames.vertices, live), (5, 0));
}

#[test]
fn a_reload_rescues_a_program_the_runaway_update_stopped() {
    let mut program = budgeted(&reloadable(SPINNING));
    assert!(program.send(&Event::Tick(16.0).value()).is_err());

    let fixed = counter(5, 1, "");
    assert_eq!(
        program.reload(&reloadable(&fixed)),
        Ok(Reloaded::Reset(reason("reshaped", &[])))
    );
    tick(&mut program, 1);
    program.draw().unwrap();
    assert_eq!(program.into_sink().lines, [line_to(6.0)]);
}

#[test]
fn a_module_that_owns_its_memory_cannot_be_reloaded() {
    let owned = goat::compile(
        &counter(0, 1, ""),
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .unwrap();
    let mut program: Interactive<Frames> = Interactive::new(&owned, Frames::default()).unwrap();
    assert!(program.reload(&reloadable(&counter(0, 2, ""))).is_err());

    let mut program = live(&counter(0, 1, ""));
    tick(&mut program, 1);
    assert!(program.reload(&owned).is_err());
    tick(&mut program, 1);
    program.draw().unwrap();
    let (frames, live) = program.finish().expect("the old program kept running");
    assert_eq!((frames.lines, live), ([line_to(2.0)].to_vec(), 0));
}

#[test]
fn only_an_interactive_program_can_be_compiled_reloadable() {
    let error = goat::compile(
        "print(1)",
        goat::Target::Reloadable,
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .unwrap_err();
    assert!(error[0].message.contains("run-once"), "{error:?}");
}

#[test]
fn a_host_with_its_own_vocabulary_compiles_to_the_imports_and_exports_it_declares() {
    use goat_checker::Vocab;
    use goat_checker::ty::{Row, Ty};
    use goat_checker::vocab::{EventTag, SceneCalls, ShapeTag};

    let led = Ty::Record(Row::of([
        ("pin".to_string(), Ty::Int),
        ("on".to_string(), Ty::Bool),
    ]));
    let vocab = Vocab {
        events: vec![EventTag {
            name: "Press".into(),
            payload: Ty::Int,
            decode: None,
        }],
        shapes: vec![ShapeTag {
            name: "Led".into(),
            payload: led,
            scene: SceneCalls::Call("led".into()),
        }],
        ..Vocab::empty()
    };
    let host = HostInterface::with_vocab("tag List = Empty | Link(_, List)", vocab);
    let source = "init = {n: 0}\n\
                  update = program(model, event) do match event do Press(pin) then {n: pin} done done\n\
                  draw = program(model) do [Led({pin: model.n, on: true})] done\n";
    let wasm = goat::compile(source, goat::Target::Wasm(goat::Profile::Desktop), &host)
        .map(|c| c.code)
        .expect("compiles");
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, &wasm).expect("a valid module");
    let imports: Vec<_> = module
        .imports()
        .map(|i| format!("{}.{}", i.module(), i.name()))
        .collect();
    assert!(imports.contains(&"scene.frame".to_string()), "{imports:?}");
    assert!(!imports.contains(&"scene.led".to_string()), "{imports:?}");
    assert!(!imports.contains(&"scene.line".to_string()), "{imports:?}");
    let exports: Vec<_> = module.exports().map(|e| e.name().to_string()).collect();
    assert!(
        exports.contains(&"goat_event_Press".to_string()),
        "{exports:?}"
    );

    let turtle_event = source.replace("Press(pin)", "Tick(pin)");
    assert!(
        goat::compile(
            &turtle_event,
            goat::Target::Wasm(goat::Profile::Desktop),
            &host
        )
        .map(|c| c.code)
        .is_err()
    );
}

const WASD: &str = r#"
key_of = program(key) do
  if key == "w" then Up
  else if key == "s" then Down
  else Other(key) done done
done
"#;

const CLIMB: &str = r#"
init = {height: 0}
update = program(model, event) do
  match event do
    KeyDown(key) then match key do
      Up then {height: model.height + 1}
      Down then {height: model.height - 1}
      else model
    done
  done
done
draw = program(model) do [Line({x1: 0, y1: 0, x2: model.height, y2: 0, color: "red"})] done
"#;

fn height_after(host: &HostInterface, keys: &[&str]) -> f64 {
    let wasm = goat::compile(CLIMB, goat::Target::Wasm(goat::Profile::Desktop), host)
        .map(|c| c.code)
        .expect("compiles");
    let mut program = Interactive::new(&wasm, Frames::default()).expect("starts");
    for key in keys {
        program
            .send(&Event::KeyDown(key.to_string()).value())
            .unwrap();
    }
    program.draw().unwrap();
    program.into_sink().lines[0].1.0
}

#[test]
fn the_host_owns_how_a_key_string_becomes_a_key() {
    let wasd = HostInterface::with_vocab(
        format!(
            "{}\n{}",
            goat_checker::STDLIB,
            goat::hosts::turtle::DECLARATIONS
        ),
        goat_checker::Vocab {
            prelude: WASD.to_string(),
            ..goat::hosts::turtle::vocab()
        },
    );
    let keys = ["w", "w", "s", "ArrowUp", "ArrowUp"];
    assert_eq!(height_after(&wasd, &keys), 1.0);
    assert_eq!(
        height_after(&HostInterface::of(goat::HostKind::Turtle), &keys),
        2.0
    );
}

const FRAME_IMPORTER: &str = r#"(module
  (import "scene" "frame" (func $frame (param i32 i32)))
  (memory (export "memory") 1)
  (func (export "go") (param i32 i32) local.get 0 local.get 1 call $frame))"#;

#[test]
fn a_frame_outside_the_guests_memory_or_malformed_traps_the_guest_without_a_panic() {
    use goat::SceneHost;
    use goat_wasmtime::Guest;
    let mut guest = Guest::new(
        &wat::parse_str(FRAME_IMPORTER).expect("valid wat"),
        SceneHost::default(),
    )
    .expect("links");
    for (ptr, len) in [
        (65_536, 1),
        (65_535, 2),
        (-1, 1),
        (0, -1),
        (-1, -1),
        (0, 0),
        (0, 64),
    ] {
        let error = guest
            .call::<(i32, i32), ()>("go", (ptr, len))
            .expect_err("rejected");
        assert!(!error.is_empty(), "({ptr}, {len})");
    }
}

/// A window program that reads its width from the list `widths`.
fn apart(widths: &str, step: i32) -> String {
    format!(
        r#"
xs = {widths}
[width] = xs
init = {{x: width}}
update = program(model, event) do
  match event do
    Tick(dt) then {{x: model.x + {step} * width}}
  done
done
draw = program(model) do
  [Line({{x1: 0, y1: 0, x2: model.x, y2: width, color: "red"}})]
done
"#
    )
}

#[test]
fn a_reload_whose_list_no_longer_fits_the_pattern_keeps_the_old_program() {
    let mut program = live(&apart("[2]", 1));
    tick(&mut program, 1);

    let error = program.reload(&reloadable(&apart(
        "keep([2], program(n) do n > 5 done)",
        1,
    )));
    assert!(
        error
            .unwrap_err()
            .contains("this list is empty but the pattern takes 1"),
    );
    tick(&mut program, 1);
    assert_eq!(
        program.reload(&reloadable(&apart("[2]", 10))),
        Ok(Reloaded::Refreshed)
    );
    tick(&mut program, 1);
    program.draw().unwrap();

    let (frames, live) = program.finish().expect("tears down");
    assert_eq!(live, 0, "leaked");
    assert_eq!(frames.lines, [((0.0, 0.0), (26.0, 2.0), "red".to_string())]);
}
