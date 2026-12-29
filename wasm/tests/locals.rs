//! An engine allows a function 50,000 locals, so lowering shares them.

use goat_mir::*;
use goat_testkit::mir_build::*;
use goat_testkit::stack::{BUILDING_STACK, on_a_stack};
use goat_wasm::{EmitError, emit};
use wasmparser::{Parser, Payload, Validator, WasmFeatures};

/// The locals the first function body declares, past its parameters.
fn declared_locals(wasm: &[u8]) -> u32 {
    let body = Parser::new(0)
        .parse_all(wasm)
        .find_map(|payload| match payload.expect("parses") {
            Payload::CodeSectionEntry(body) => Some(body),
            _ => None,
        })
        .expect("a function");
    let locals = body.get_locals_reader().expect("locals");
    locals.into_iter().map(|l| l.expect("local").0).sum()
}

fn validate(wasm: &[u8]) {
    Validator::new_with_features(WasmFeatures::default() | WasmFeatures::TAIL_CALL)
        .validate_all(wasm)
        .expect("module validates");
}

/// `v0 = 1; v1 = v0; ...`, each binding read once, by the next.
fn relay(links: u32) -> Expr {
    (1..links)
        .rev()
        .fold(local(links - 1), |rest, at| let_(at, local(at - 1), rest))
}

#[test]
fn bindings_used_one_after_another_share_one_local() {
    let p = program(vec![func(MTy::Int, let_(0, int(1), relay(100)))]);
    assert_eq!(verify(&p), Ok(()));
    let wasm = emit(&p).expect("program emits");
    validate(&wasm);
    assert_eq!(declared_locals(&wasm), 1);
}

#[test]
fn a_long_function_loads() {
    on_a_stack(BUILDING_STACK, || {
        let p = program(vec![func(MTy::Int, long_block(20_000))]);
        assert_eq!(verify(&p), Ok(()));
        let wasm = emit(&p).expect("program emits");
        validate(&wasm);
        assert!(declared_locals(&wasm) < 16);
    });
}

/// Each line holds several temporaries of its own.
#[test]
fn a_long_run_of_destructurings_loads() {
    on_a_stack(BUILDING_STACK, || {
        let lines: String = (0..2500).map(|i| format!("[a{i}, b{i}] = xs\n")).collect();
        let src = format!("xs = [1, 2]\n{lines}a2499 + b2499");
        let checked = goat_testkit::turtle::check(&src).expect("type-checks");
        let p = mono(&checked).expect("monomorphizes");
        validate(&emit(&p).expect("program emits"));
    });
}

#[test]
fn a_function_with_too_many_values_in_use_at_once_is_refused() {
    on_a_stack(BUILDING_STACK, || {
        let count = 50_001;
        let sum = (1..count).fold(local(0), |sum, at| add(sum, local(at)));
        let body = (0..count)
            .rev()
            .fold(sum, |rest, at| let_(at, int(1), rest));
        let p = program(vec![func(MTy::Int, body)]);
        assert!(matches!(emit(&p), Err(EmitError::Unsupported(..))));
    });
}
