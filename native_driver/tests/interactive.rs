//! Interactive programs on the native backend (ADR 0015): the event
//! constructors, `draw` handing the host one `scene.frame` buffer per frame,
//! and the subscription set. Each program runs under wasmtime too, and the
//! scene (and the bytes of every frame) must be the same.

use goat::{
    Boundary, Event, EventValue, Host, HostInterface, HostValue, Payload, Scene, SceneCommand,
    SceneHost,
};
use goat_native_driver::interactive::Arg;
use goat_native_driver::{Guest, Library, build, clang_available};
use goat_wasmtime::Interactive as Wasm;

macro_rules! need_clang {
    () => {
        if !clang_available() {
            eprintln!("skipping: clang is not available");
            return;
        }
    };
}

const EXAMPLE: &str = include_str!("../../examples/interactive.goat");
const SHAPES: &str = include_str!("../../examples/shapes.goat");
const ARROW_DRAW: &str = include_str!("../../examples/arrow_draw.goat");

fn library(source: &str) -> Library {
    build(
        goat::Profile::Desktop,
        source,
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .unwrap_or_else(|e| panic!("{source}\n{e}"))
}

/// A host that keeps the raw bytes of each frame it is handed, as well as
/// replaying it into a scene.
struct Recording {
    inner: SceneHost,
    frames: Vec<Vec<u8>>,
}

impl Host for Recording {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        self.inner.signature(module, name)
    }

    fn call(&mut self, module: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        self.inner.call(module, name, args)
    }

    fn frame(&mut self, bytes: &[u8]) -> Result<(), String> {
        self.frames.push(bytes.to_vec());
        self.inner.frame(bytes)
    }
}

/// A native program driven the way a host drives it: events in, a frame per
/// draw, a teardown that reports what leaked.
struct Interactive {
    guest: Guest<Scene<SceneHost>>,
    model: usize,
    subscriptions: Vec<String>,
}

impl Interactive {
    fn new(library: Library) -> Interactive {
        let mut guest = Guest::new(library, Scene(SceneHost::default())).expect("starts");
        let subscriptions = guest.subscriptions();
        let model = guest.setup().expect("setup runs");
        Interactive {
            guest,
            model,
            subscriptions,
        }
    }

    /// Delivers `event` if the program handles it, returning whether it did.
    fn send(&mut self, event: &EventValue) -> bool {
        if !self.subscriptions.iter().any(|s| s == event.tag) {
            return false;
        }
        let built = match &event.payload {
            Payload::Float(x) => self.guest.event(event.tag, &[Arg::Float(*x)]),
            Payload::Text(text) => {
                let text = self.guest.string(text).unwrap();
                self.guest.event(event.tag, &[Arg::Object(text)])
            }
            Payload::Point(x, y) => self
                .guest
                .event(event.tag, &[Arg::Float(*x), Arg::Float(*y)]),
            other => panic!("{other:?} has no native constructor here"),
        }
        .expect("event builds");
        self.model = self.guest.update(self.model, built).expect("event runs");
        true
    }

    fn draw(&mut self) {
        self.guest.draw(self.model).expect("draw runs");
    }

    fn finish(mut self) -> (SceneHost, u32) {
        self.guest.release_model(self.model).expect("releases");
        self.guest.shutdown().expect("tears down");
        let live = self.guest.live_allocs();
        (self.guest.into_host().0, live)
    }
}

fn script() -> Vec<Event> {
    let keys = ["ArrowRight", "ArrowUp", "a", "ArrowLeft", "ArrowDown", ""];
    keys.iter()
        .flat_map(|k| [Event::Tick(16.0), Event::KeyDown(k.to_string())])
        .chain([
            Event::KeyUp("ArrowUp".into()),
            Event::PointerMove { x: 1.0, y: 2.0 },
        ])
        .collect()
}

fn on_native(source: &str, events: &[Event]) -> (Vec<SceneCommand>, u32) {
    let mut program = Interactive::new(library(source));
    for event in events {
        if program.send(&event.value()) {
            program.draw();
        }
    }
    let (sink, live) = program.finish();
    (sink.commands, live)
}

fn on_wasm(source: &str, events: &[Event]) -> (Vec<SceneCommand>, u32) {
    let wasm = goat::compile(
        source,
        goat::Target::Reloadable,
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let mut program: Wasm<SceneHost> = Wasm::new(&wasm, SceneHost::default()).expect("starts");
    for event in events {
        if program.send(&event.value()).expect("event runs") {
            program.draw().expect("draw runs");
        }
    }
    let (sink, live) = program.finish().expect("tears down");
    (sink.commands, live)
}

#[test]
fn the_scene_matches_wasm_and_nothing_leaks() {
    need_clang!();
    for source in [EXAMPLE, SHAPES, ARROW_DRAW] {
        let native = on_native(source, &script());
        assert_eq!(native, on_wasm(source, &script()));
        assert_eq!(native.1, 0, "leaked");
        assert!(native.0.contains(&SceneCommand::Begin), "drew something");
    }
}

#[test]
fn each_draw_hands_the_host_one_frame_with_the_bytes_wasm_makes() {
    need_clang!();
    let frames = |native: bool| {
        let host = Recording {
            inner: SceneHost::default(),
            frames: Vec::new(),
        };
        if native {
            let mut guest = goat_native_driver::Guest::new(library(SHAPES), host).unwrap();
            let model = guest.setup().unwrap();
            guest.draw(model).unwrap();
            guest.draw(model).unwrap();
            guest.release_model(model).unwrap();
            guest.shutdown().unwrap();
            assert_eq!(guest.live_allocs(), 0, "leaked");
            guest.into_host().frames
        } else {
            let wasm = goat::compile(
                SHAPES,
                goat::Target::Reloadable,
                &HostInterface::of(goat::HostKind::Turtle),
            )
            .map(|c| c.code)
            .unwrap();
            let mut guest = goat_wasmtime::Guest::new(&wasm, host).unwrap();
            let model: i32 = guest.call("goat_setup", ()).unwrap();
            guest.call::<_, ()>("goat_draw", model).unwrap();
            guest.call::<_, ()>("goat_draw", model).unwrap();
            guest.call::<_, ()>("goat_release_model", model).unwrap();
            guest.call::<_, ()>("goat_shutdown", ()).unwrap();
            guest.into_host().frames
        }
    };
    let native = frames(true);
    assert_eq!(native.len(), 2, "one frame call per draw");
    assert_eq!(native, frames(false));
    assert_eq!(native[0][0], goat_mir::frame::VERSION);
}

#[test]
fn only_the_events_update_handles_are_subscribed() {
    need_clang!();
    let program = Interactive::new(library(EXAMPLE));
    let mut subscribed = program.subscriptions.clone();
    subscribed.sort();
    assert_eq!(subscribed, ["KeyDown", "Tick"]);
    let mut program = program;
    assert!(!program.send(&Event::PointerDown { x: 0.0, y: 0.0 }.value()));
    program.finish();
}

#[test]
fn an_optimized_build_runs_and_counts_allocations() {
    need_clang!();
    let ll = goat::compile(
        EXAMPLE,
        goat::Target::Llvm(goat::Profile::Desktop),
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(goat::Compiled::into_text)
    .expect("compiles");
    let optimized = Library::build_with(&ll, &["-O2"]).expect("builds at -O2");
    let mut program = Interactive::new(optimized);
    let setup = program.guest.allocations();
    assert!(program.send(&Event::Tick(16.0).value()));
    program.draw();
    assert!(program.guest.allocations() > setup);
    assert_eq!(program.finish().1, 0);
}
