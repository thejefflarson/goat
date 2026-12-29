//! An engine loads at most 7,654,321 bytes of locals and code in one function, so a longer one
//! is refused at build time.

use goat_mir::*;
use goat_testkit::mir_build::*;
use goat_wasm::{EmitError, emit};
use wasmparser::{Parser, Payload, Validator, WasmFeatures};

const LIMIT: usize = 7_654_321;

/// A function that sums `terms` constants. The first `wide.len()` of them take that many more
/// bytes than the rest to write down.
fn sum(terms: usize, wide: &[u32]) -> Program {
    let constant = |at: usize| match wide.get(at) {
        Some(&more) if more > 0 => int(1 << (7 * more - 1)),
        _ => int(1),
    };
    let body = (1..terms).fold(constant(0), |sum, at| add(sum, constant(at)));
    program(vec![func(MTy::Int, body)])
}

fn first_body_len(wasm: &[u8]) -> usize {
    Parser::new(0)
        .parse_all(wasm)
        .find_map(|payload| match payload.expect("parses") {
            Payload::CodeSectionEntry(body) => Some(body.as_bytes().len()),
            _ => None,
        })
        .expect("a function")
}

fn body_len(p: &Program) -> usize {
    first_body_len(&emit(p).expect("program emits"))
}

/// The terms and widths that make `sum`'s body exactly [`LIMIT`] bytes.
fn at_the_limit() -> (usize, Vec<u32>) {
    let few = 1_000;
    let base = body_len(&sum(few, &[]));
    let per_term = body_len(&sum(few + 1, &[])) - base;
    let terms = few + (LIMIT - base) / per_term;
    let mut short = (LIMIT - base) % per_term;
    let mut wide = Vec::new();
    while short > 0 {
        let more = short.min(8);
        wide.push(more as u32);
        short -= more;
    }
    (terms, wide)
}

#[test]
fn a_function_loads_at_the_size_limit_and_is_refused_one_byte_past_it() {
    let (terms, mut wide) = at_the_limit();

    let wasm = emit(&sum(terms, &wide)).expect("program emits");
    assert_eq!(first_body_len(&wasm), LIMIT);
    Validator::new_with_features(WasmFeatures::default())
        .validate_all(&wasm)
        .expect("the engine's validator accepts a body at the limit");

    wide.push(1);
    let Err(EmitError::Unsupported(Backend::Wasm, why)) = emit(&sum(terms, &wide)) else {
        panic!("a body one byte past the limit is refused");
    };
    assert!(why.contains("too long"), "{why}");
}
