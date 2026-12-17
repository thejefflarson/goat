//! A live reload recompiles the whole program (whole-program monomorphization)
//! and instantiates the new module, so it has to stay fast enough to feel
//! instant. Each budget is a ceiling with roughly ten times the headroom of
//! the measured time on a development machine, so only a real regression, such
//! as a quadratic pass, trips it on a loaded CI runner. Every timing is the
//! minimum of a few runs, since load only ever adds time, and growth is checked
//! as a ratio between two sizes, which a uniformly slow machine does not move.
#![cfg(feature = "native")]

use goat::runtime::{Event, Interactive};
use goat::{HostInterface, SceneSink};
use std::time::{Duration, Instant};

struct Quiet;

impl SceneSink for Quiet {
    fn begin(&mut self) {}
    fn end(&mut self) {}
    fn circle(&mut self, _: (f64, f64), _: f64, _: &str) {}
    fn line(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn polyline_begin(&mut self, _: &str) {}
    fn vertex(&mut self, _: f64, _: f64) {}
    fn polyline_end(&mut self) {}
    fn rect(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn text(&mut self, _: (f64, f64), _: &str, _: &str) {}
}

const EXAMPLES: [(&str, &str, bool); 4] = [
    (
        "interactive",
        include_str!("../../examples/interactive.goat"),
        false,
    ),
    (
        "bounce",
        include_str!("../../examples/canvas/bounce.goat"),
        true,
    ),
    (
        "catch",
        include_str!("../../examples/canvas/catch.goat"),
        true,
    ),
    ("sky", include_str!("../../examples/canvas/sky.goat"), true),
];

const RUNS: usize = 3;

/// The Pulley interpreter runs the reloaded module 4 to 8 times slower than
/// native code, so absolute ceilings scale by the worst case.
fn slowdown() -> u32 {
    if std::env::var("GOAT_RUNTIME").as_deref() == Ok("pulley") {
        8
    } else {
        1
    }
}

fn min_of_runs(mut run: impl FnMut() -> Duration) -> Duration {
    (0..RUNS).map(|_| run()).min().expect("RUNS is nonzero")
}

/// Each ordinary script, with the reload it takes from a running copy.
fn script_budget() -> Duration {
    Duration::from_millis(1_000) * slowdown()
}

/// A script of `functions` helper functions over a model of several records,
/// each helper called from `update`, so mono has real work to do.
fn large_script(functions: usize) -> String {
    let helpers: String = (0..functions)
        .map(|i| {
            let inner = if i == 0 {
                "m".to_string()
            } else {
                format!("f{}(m)", i - 1)
            };
            format!(
                "f{i} = program(m) do {{...{inner}, x: m.x + {i}, trail: Link({{x: m.x, y: {i}}}, m.trail)}} done\n"
            )
        })
        .collect();
    let last = functions - 1;
    format!(
        "init = {{x: 0, trail: []}}\n{helpers}\
         update = program(model, event) do match event do Tick(dt) then f{last}(model) done done\n\
         draw = program(model) do [Line({{x1: 0, y1: 0, x2: model.x, y2: 0, color: \"red\"}})] done\n"
    )
}

fn host_for(canvas: bool) -> HostInterface {
    if canvas {
        goat::HostInterface::of(goat::HostKind::Canvas)
    } else {
        HostInterface::of(goat::HostKind::Turtle)
    }
}

fn compile_time(source: &str, host: &HostInterface) -> (Vec<u8>, Duration) {
    let wasm = goat::compile(source, goat::Target::Reloadable, host)
        .map(|c| c.code)
        .expect("compiles");
    let best = min_of_runs(|| {
        let start = Instant::now();
        goat::compile(source, goat::Target::Reloadable, host)
            .map(|c| c.code)
            .expect("compiles");
        start.elapsed()
    });
    (wasm, best)
}

fn reload_time(wasm: &[u8]) -> Duration {
    min_of_runs(|| {
        let mut program: Interactive<Quiet> = Interactive::new(wasm, Quiet).expect("starts");
        let start = Instant::now();
        program.reload(wasm).expect("reloads");
        start.elapsed()
    })
}

#[test]
fn an_example_recompiles_and_reloads_within_the_budget() {
    for (name, source, canvas) in EXAMPLES {
        let (wasm, compiled) = compile_time(source, &host_for(canvas));
        let reloaded = reload_time(&wasm);
        eprintln!("{name}: compile {compiled:?}, reload {reloaded:?}");
        assert!(
            compiled < script_budget(),
            "{name} took {compiled:?} to compile"
        );
        assert!(
            reloaded < script_budget(),
            "{name} took {reloaded:?} to reload"
        );
    }
}

#[test]
fn a_large_script_recompiles_and_reloads_within_the_budget() {
    let host = HostInterface::of(goat::HostKind::Turtle);
    let (wasm, compiled) = compile_time(&large_script(150), &host);
    let reloaded = reload_time(&wasm);
    eprintln!("large: compile {compiled:?}, reload {reloaded:?}");
    assert!(
        compiled < Duration::from_secs(2) * slowdown(),
        "compile took {compiled:?}"
    );
    assert!(
        reloaded < Duration::from_secs(2) * slowdown(),
        "reload took {reloaded:?}"
    );
}

#[test]
fn compile_time_grows_no_faster_than_linearly_in_the_script() {
    let host = HostInterface::of(goat::HostKind::Turtle);
    let (_, small) = compile_time(&large_script(50), &host);
    let (_, large) = compile_time(&large_script(200), &host);
    // Linear growth is 4x; quadratic is 16x.
    assert!(
        large < small.max(Duration::from_millis(100)) * 10,
        "50 helpers took {small:?}, 200 took {large:?}"
    );
}

/// Time for one `Tick` that frees a list of `nodes` nodes built by the tick
/// before it, and the allocations still live afterwards.
fn time_to_free(nodes: usize) -> (Duration, u32) {
    let source = format!(
        "init = {{items: []}}\n\
         build = program(n, acc) do if n == 0 then acc else build(n - 1, Link(n, acc)) done done\n\
         update = program(model, event) do match event do\n\
           Tick(dt) then match model.items do\n\
             [] then {{items: build({nodes}, [])}}\n\
             else {{items: []}}\n\
           done done done\n\
         draw = program(model) do [] done\n"
    );
    let wasm = goat::compile(
        &source,
        goat::Target::Reloadable,
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let mut program: Interactive<Quiet> =
        Interactive::with_timeout(&wasm, Quiet, Duration::from_secs(60)).expect("starts");
    let tick = Event::Tick(16.0);
    program.send(&tick.value()).unwrap();
    assert_eq!(program.live_allocs().unwrap() as usize, nodes + 1);
    let start = Instant::now();
    program.send(&tick.value()).unwrap();
    (start.elapsed(), program.live_allocs().unwrap())
}

fn best_time_to_free(nodes: usize) -> Duration {
    min_of_runs(|| {
        let (freed, live) = time_to_free(nodes);
        assert_eq!(live, 1, "only the model itself should be left");
        freed
    })
}

/// Reference-counted freeing runs inside the tick that drops the last
/// reference, so a host with a hard deadline (an audio callback of a few
/// milliseconds) sees the whole cost at once. Measured at about 15ns per
/// node, a model that holds thousands of nodes frees in microseconds and the
/// drop needs no deferral; this guards the shape, so a free path that grows
/// faster than linearly shows up here before it shows up as a dropout. The
/// bound is on the ratio of per-node time at 4x the nodes to per-node time at
/// the base size, so machine speed and the runtime cancel out.
#[test]
fn freeing_a_large_structure_costs_a_bounded_time_per_node() {
    const BASE: usize = 100_000;
    let small = best_time_to_free(BASE);
    let large = best_time_to_free(4 * BASE);
    eprintln!("freed {BASE} nodes in {small:?}, {} in {large:?}", 4 * BASE);
    // Linear growth is 4x in total time; quadratic is 16x. Allow 3x per node.
    assert!(
        large < small * 12,
        "freeing {BASE} nodes took {small:?}, {} took {large:?}",
        4 * BASE
    );
}
