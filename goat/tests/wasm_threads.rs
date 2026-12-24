//! The module `Target::WasmThreads` emits is the one wasmtime's threaded engine runs: atomic
//! reference counts, a shared imported memory, and a task entry (ADR 0048).

use goat::{HostInterface, HostKind, Target};
use wasmparser::{Operator, Parser, Payload, TypeRef};

const SPAWNING: &str = "job = spawn(program() do 6 * 7 done);\nprint(job.receive())";

fn module(target: Target, source: &str) -> Vec<u8> {
    goat::compile(source, target, &HostInterface::of(HostKind::Turtle))
        .expect("compiles")
        .code
}

#[derive(Default)]
struct Facts {
    atomic_adds: usize,
    atomic_subs: usize,
    atomic_loads: usize,
    shared_memory: Option<bool>,
    exports: Vec<String>,
}

fn facts(wasm: &[u8]) -> Facts {
    let mut facts = Facts::default();
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.expect("parses") {
            Payload::ImportSection(imports) => {
                for import in imports.into_imports() {
                    if let TypeRef::Memory(memory) = import.expect("import").ty {
                        facts.shared_memory = Some(memory.shared);
                    }
                }
            }
            Payload::MemorySection(memories) => {
                for memory in memories {
                    facts.shared_memory = Some(memory.expect("memory").shared);
                }
            }
            Payload::ExportSection(exports) => {
                facts.exports.extend(
                    exports
                        .into_iter()
                        .map(|e| e.expect("export").name.to_string()),
                );
            }
            Payload::CodeSectionEntry(body) => {
                let mut reader = body.get_operators_reader().expect("operators");
                while !reader.eof() {
                    match reader.read().expect("operator") {
                        Operator::I32AtomicRmwAdd { .. } => facts.atomic_adds += 1,
                        Operator::I32AtomicRmwSub { .. } => facts.atomic_subs += 1,
                        Operator::I32AtomicLoad { .. } => facts.atomic_loads += 1,
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    facts
}

#[test]
fn the_threaded_module_has_atomic_counts_and_a_shared_memory() {
    let wasm = module(Target::WasmThreads, SPAWNING);
    wasmparser::Validator::new_with_features(
        wasmparser::WasmFeatures::default() | wasmparser::WasmFeatures::TAIL_CALL,
    )
    .validate_all(&wasm)
    .expect("module validates with threads");
    let facts = facts(&wasm);
    assert_eq!(facts.shared_memory, Some(true), "memory is shared");
    assert!(facts.atomic_adds > 0, "retains are atomic adds");
    assert!(facts.atomic_subs > 0, "releases are atomic subtracts");
    assert!(facts.atomic_loads > 0, "uniqueness tests are atomic loads");
    for export in [
        "goat_task_main",
        "goat_table",
        "goat_load_data",
        "goat_entry",
    ] {
        assert!(
            facts.exports.iter().any(|e| e == export),
            "exports {export}"
        );
    }
}

#[test]
fn the_plain_module_stays_unshared_and_non_atomic() {
    let facts = facts(&module(Target::Wasm(goat::Profile::Desktop), SPAWNING));
    assert_eq!(facts.shared_memory, Some(false));
    assert_eq!(
        facts.atomic_adds + facts.atomic_subs + facts.atomic_loads,
        0
    );
    assert!(!exports_a_threads_part(&facts));
}

/// What only a module with threads exports. A plain one that spawns exports `goat_task_main` too,
/// for its host to call inside `spawn`.
fn exports_a_threads_part(facts: &Facts) -> bool {
    facts
        .exports
        .iter()
        .any(|e| e == "goat_table" || e == "goat_load_data")
}

#[test]
fn an_interactive_program_gets_the_plain_module() {
    let source = include_str!("../../examples/interactive.goat");
    let facts = facts(&module(Target::WasmThreads, source));
    assert_eq!(facts.shared_memory, Some(false));
    assert_eq!(
        facts.atomic_adds + facts.atomic_subs + facts.atomic_loads,
        0
    );
}

#[test]
fn an_interactive_program_that_spawns_still_gets_the_plain_module() {
    let source = include_str!("../../examples/canvas/background.goat");
    let wasm = goat::compile(
        source,
        Target::WasmThreads,
        &HostInterface::of(HostKind::Canvas),
    )
    .expect("compiles")
    .code;
    let facts = facts(&wasm);
    assert_eq!(facts.shared_memory, Some(false));
    assert_eq!(
        facts.atomic_adds + facts.atomic_subs + facts.atomic_loads,
        0
    );
    assert!(!exports_a_threads_part(&facts));
}

/// Every operator in the module's code whose name says it is atomic, and the memories it declares.
fn atomic_operators(wasm: &[u8]) -> Vec<String> {
    let mut found = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        if let Payload::CodeSectionEntry(body) = payload.expect("parses") {
            let mut reader = body.get_operators_reader().expect("operators");
            while !reader.eof() {
                let name = format!("{:?}", reader.read().expect("operator"));
                if name.contains("Atomic") {
                    found.push(name);
                }
            }
        }
    }
    found
}

fn rc_imports(wasm: &[u8]) -> Vec<String> {
    let mut names = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        if let Payload::ImportSection(imports) = payload.expect("parses") {
            for import in imports.into_imports() {
                let import = import.expect("import");
                if import.name.starts_with("rc-") {
                    names.push(import.name.to_string());
                }
            }
        }
    }
    names
}

#[test]
fn the_pulley_module_counts_through_imports_with_no_atomics_and_no_shared_memory() {
    for target in [Target::Pulley, Target::PulleyLive] {
        let wasm = module(target, SPAWNING);
        assert_eq!(atomic_operators(&wasm), Vec::<String>::new(), "{target:?}");
        assert_eq!(facts(&wasm).shared_memory, Some(false), "{target:?}");
        assert_eq!(
            rc_imports(&wasm),
            ["rc-add", "rc-sub", "rc-load"],
            "{target:?}"
        );
        wasmparser::Validator::new_with_features(
            wasmparser::WasmFeatures::default() & !wasmparser::WasmFeatures::THREADS
                | wasmparser::WasmFeatures::TAIL_CALL,
        )
        .validate_all(&wasm)
        .expect("module validates without wasm threads");
    }
}

#[test]
fn an_interactive_program_on_pulley_live_is_reloadable_with_locked_counts() {
    let source = include_str!("../../examples/interactive.goat");
    let wasm = module(Target::PulleyLive, source);
    assert!(atomic_operators(&wasm).is_empty());
    assert_eq!(rc_imports(&wasm), ["rc-add", "rc-sub", "rc-load"]);
}
