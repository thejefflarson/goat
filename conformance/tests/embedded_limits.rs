//! The embedded profile's memory discipline (ADR 0026), checked with no board:
//! the heap is a fixed arena that never grows, and calls nest only so deep.
//! Running past either is a runtime trap that carries a message, never a
//! compiler panic. The suite also runs under WAMR (the `on_wamr` tests).

use conformance::Runtime;
use conformance::execute;
use goat::Profile;
use goat_wasm::{EmbeddedLimits, HEAP_BUDGET_EXHAUSTED, STACK_OVERFLOW, emit_with_limits};
use wasmtime::{Config, Engine, ExternType, Module};

const BUILD: &str = "build = program(n, acc) do \
                       if n < 1 then acc else build(n - 1, Link(n, acc)) done \
                     done ";
const DEEP: &str = "down = program(n) do if n < 1 then 0 else 1 + down(n - 1) done done ";

fn wasm_with(profile: Profile, limits: EmbeddedLimits, src: &str) -> Vec<u8> {
    let checked = goat_testkit::turtle::check(src).expect("type-checks");
    let program = goat_mir::mono_for(&checked, profile).expect("monomorphizes");
    assert_eq!(goat_mir::verify(&program), Ok(()), "{src}");
    emit_with_limits(&program, limits).expect("emits")
}

fn limits(heap_bytes: u32, call_depth: u32) -> EmbeddedLimits {
    EmbeddedLimits {
        heap_bytes,
        call_depth,
    }
}

fn run_within(
    runtime: Runtime,
    limits: EmbeddedLimits,
    src: &str,
) -> Result<goat_cli::Run, String> {
    execute(runtime, &wasm_with(Profile::Embedded, limits, src))
}

fn a_program_within_its_heap_budget_runs_and_frees_everything(runtime: Runtime) {
    let run = run_within(
        runtime,
        limits(8 << 10, 1024),
        &format!("{BUILD} length(build(100, []))"),
    )
    .expect("fits");
    assert_eq!(run.printed, ["100"]);
    assert_eq!(run.live_allocs, 0);
}

fn a_program_past_its_heap_budget_traps_with_a_message(runtime: Runtime) {
    let src = format!("{BUILD} length(build(10000, []))");
    let error = run_within(runtime, limits(8 << 10, 1024), &src)
        .err()
        .expect("traps");
    assert_eq!(error, format!("trap: {HEAP_BUDGET_EXHAUSTED}"));
}

fn freed_blocks_are_reused_so_a_long_loop_fits_a_small_budget(runtime: Runtime) {
    let src = "spin = program(n, r) do \
                 if n < 1 then r.x else spin(n - 1, {x: r.x + 1}) done \
               done spin(100000, {x: 0})";
    let run = run_within(runtime, limits(1 << 10, 1024), src).expect("reuses its blocks");
    assert_eq!(run.printed, ["100000"]);
    assert_eq!(run.live_allocs, 0);
}

const SPELL: &str = "spell = program(n, acc) do \
                       if n < 1 then acc else spell(n - 1, Link(unwrap_or(char_at(\"日本\", 1), \"\"), acc)) done \
                     done ";

fn one_character_strings_come_from_the_arena_and_go_back_to_it(runtime: Runtime) {
    let run = run_within(
        runtime,
        limits(1 << 10, 1024),
        &format!("{SPELL} length(spell(10, []))"),
    )
    .expect("fits");
    assert_eq!(run.printed, ["10"]);
    assert_eq!(run.live_allocs, 0);

    let spin = "spin = program(n, r) do \
                  if n < 1 then r else spin(n - 1, unwrap_or(char_at(\"日本\", 0), \"\")) done \
                done print(spin(100000, \"\"))";
    let run = run_within(runtime, limits(1 << 10, 1024), spin).expect("reuses its blocks");
    assert_eq!(run.printed, ["日"]);
    assert_eq!(run.live_allocs, 0);
}

fn keeping_one_character_strings_past_the_budget_traps_with_a_message(runtime: Runtime) {
    let src = format!("{SPELL} length(spell(10000, []))");
    let error = run_within(runtime, limits(8 << 10, 1024), &src)
        .err()
        .expect("traps");
    assert_eq!(error, format!("trap: {HEAP_BUDGET_EXHAUSTED}"));
}

fn the_default_budget_is_declared_and_holds_a_modest_list(runtime: Runtime) {
    let src = format!("{BUILD} length(build(1000, []))");
    let wasm = wasm_with(Profile::Embedded, EmbeddedLimits::default(), &src);
    assert_eq!(execute(runtime, &wasm).expect("fits").printed, ["1000"]);
}

#[test]
fn an_embedded_memory_has_a_fixed_size_and_a_desktop_memory_can_grow() {
    let memory = |profile| {
        let wasm = wasm_with(profile, EmbeddedLimits::default(), "1 + 1");
        let engine = Engine::new(Config::new().wasm_tail_call(true)).unwrap();
        let module = Module::new(&engine, &wasm).unwrap();
        let export = module.exports().find(|e| e.name() == "memory").unwrap();
        let ExternType::Memory(ty) = export.ty() else {
            panic!("memory is a memory");
        };
        (ty.minimum(), ty.maximum())
    };
    let (minimum, maximum) = memory(Profile::Embedded);
    assert_eq!(maximum, Some(minimum));
    assert_eq!(memory(Profile::Desktop).1, None);
}

fn calls_nested_past_the_bound_trap_with_a_message(runtime: Runtime) {
    let src = format!("{DEEP} print(down(100))");
    let error = run_within(runtime, limits(64 << 10, 50), &src)
        .err()
        .expect("traps");
    assert_eq!(error, format!("trap: {STACK_OVERFLOW}"));
    let run = run_within(runtime, limits(64 << 10, 150), &src).expect("fits");
    assert_eq!(run.printed, ["100"]);
}

fn a_tail_call_does_not_count_against_the_bound(runtime: Runtime) {
    let src = "loop = program(n) do if n < 1 then 7 else loop(n - 1) done done loop(1000000)";
    let run = run_within(runtime, limits(64 << 10, 4), src).expect("runs in constant depth");
    assert_eq!(run.printed, ["7"]);
}

fn trapped(runtime: Runtime, limits: EmbeddedLimits, src: &str) -> goat_wasmtime::Stopped {
    let wasm = wasm_with(Profile::Embedded, limits, src);
    let finished = if runtime == Runtime::Wamr {
        goat_wamr::run_to_end(&wasm, goat::NoHost).expect("loads")
    } else {
        goat_wasmtime::run_to_end(&wasm, goat::NoHost).expect("loads")
    };
    finished.result.expect_err("traps")
}

fn assert_names_source(stopped: &goat_wasmtime::Stopped, src: &str) {
    let (start, end) = stopped.site.expect("the trap names a range of the source");
    assert!(start < end && end <= src.len(), "{start}..{end}");
}

fn running_out_of_memory_names_a_range_of_the_source(runtime: Runtime) {
    let src = format!("{BUILD} length(build(10000, []))");
    let stopped = trapped(runtime, limits(8 << 10, 1024), &src);
    assert_eq!(stopped.message, HEAP_BUDGET_EXHAUSTED);
    assert_names_source(&stopped, &src);
}

fn calling_too_deeply_names_a_range_of_the_source(runtime: Runtime) {
    let src = "down = program(n) do \
                 if n < 1 then 0 else length([n]) + down(n - 1) done \
               done down(100)";
    let stopped = trapped(runtime, limits(64 << 10, 50), src);
    assert_eq!(stopped.message, STACK_OVERFLOW);
    assert_names_source(&stopped, src);
}

#[test]
fn wasmtime_supports_custom_page_sizes_but_the_embedded_heap_does_not_use_them() {
    let mut memories = wasm_encoder::MemorySection::new();
    memories.memory(wasm_encoder::MemoryType {
        minimum: 64,
        maximum: Some(64),
        memory64: false,
        shared: false,
        page_size_log2: Some(0),
    });
    let mut module = wasm_encoder::Module::new();
    module.section(&memories);
    let bytes = module.finish();

    let default = Engine::new(&Config::new()).unwrap();
    assert!(Module::new(&default, &bytes).is_err());
    let mut config = Config::new();
    config.wasm_custom_page_sizes(true);
    let enabled = Engine::new(&config).unwrap();
    assert!(Module::new(&enabled, &bytes).is_ok());

    let wasm = wasm_with(Profile::Embedded, EmbeddedLimits::default(), "1 + 1");
    assert!(Module::new(&default, &wasm).is_ok());
}

struct Windy(usize);

impl goat::Host for Windy {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<goat::Boundary>, goat::Boundary)> {
        (module == "test" && name == "gust").then(|| (vec![], goat::Boundary::Str))
    }

    fn call(&mut self, _: &str, _: &str, _: &[goat::HostValue]) -> Result<goat::HostValue, String> {
        Ok(goat::HostValue::Str("x".repeat(self.0)))
    }
}

fn a_host_string_past_the_heap_budget_traps_with_a_message(runtime: Runtime) {
    let src = "gust = foreign \"test\" \"gust\" () -> String\nprint(gust())";
    let wasm = wasm_with(Profile::Embedded, limits(1 << 10, 1024), src);
    let (run, _) = conformance::execute_with_host(runtime, &wasm, Windy(100)).expect("fits");
    assert_eq!(run.printed, ["x".repeat(100)]);
    let error = conformance::execute_with_host(runtime, &wasm, Windy(4000))
        .err()
        .expect("traps");
    assert_eq!(error, format!("trap: {HEAP_BUDGET_EXHAUSTED}"));
}

conformance::suite!(Wasmtime Wamr Native; a_host_string_past_the_heap_budget_traps_with_a_message a_program_within_its_heap_budget_runs_and_frees_everything a_program_past_its_heap_budget_traps_with_a_message freed_blocks_are_reused_so_a_long_loop_fits_a_small_budget one_character_strings_come_from_the_arena_and_go_back_to_it keeping_one_character_strings_past_the_budget_traps_with_a_message the_default_budget_is_declared_and_holds_a_modest_list calls_nested_past_the_bound_trap_with_a_message a_tail_call_does_not_count_against_the_bound running_out_of_memory_names_a_range_of_the_source calling_too_deeply_names_a_range_of_the_source);
