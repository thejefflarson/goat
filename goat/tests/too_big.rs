//! A program too big for the wasm engines is refused at the function that is too big.

use goat::{
    Abi, Compiled, EmbeddedLimits, ErrorKind, GoatError, HostInterface, HostKind, Profile, Target,
    compile,
};
use goat_testkit::stack::{BUILDING_STACK, on_a_stack};

const TOO_LONG: &str =
    "program too complex: this code is too long to load; move parts of it into smaller functions";
const TOO_MANY: &str = "program too complex: this code keeps too many values at once \
                        (over 50000); split it into smaller functions";

const WASM: [Target; 4] = [
    Target::Wasm(Profile::Desktop),
    Target::Pulley,
    Target::WasmThreads,
    Target::Embedded(EmbeddedLimits {
        heap_bytes: 1 << 20,
        call_depth: 256,
    }),
];

fn build(source: &str, target: Target) -> Result<Compiled, Vec<GoatError>> {
    on_a_stack(BUILDING_STACK, || {
        compile(source, target, &HostInterface::of(HostKind::Turtle))
    })
}

#[track_caller]
fn refused_at(source: &str, target: Target, message: &str, starts: &str) {
    let errors = build(source, target).expect_err("too big");
    let [error] = errors.as_slice() else {
        panic!("one error, not {}", errors.len());
    };
    assert_eq!(error.message, message, "{target:?}");
    assert_eq!(error.kind, ErrorKind::ResourceLimit, "{target:?}");
    let blamed = &source[error.span.start..];
    assert!(
        blamed.starts_with(starts),
        "{target:?} blames {:?}",
        blamed.chars().take(40).collect::<String>()
    );
}

/// A record of many strings, and many copies of it: much code from little source.
fn copies(record: &str) -> String {
    let fields: Vec<String> = (0..380).map(|i| format!("f{i}: \"a\"")).collect();
    let copies: String = (0..200)
        .map(|i| format!("  c{i} = {{...{record}, f0: \"b\"}};\n"))
        .collect();
    let uses: String = (0..200).map(|i| format!("  print(c{i}.f1);\n")).collect();
    format!("{record} = {{{}}};\n{copies}{uses}", fields.join(", "))
}

#[test]
fn a_function_too_long_to_load_is_blamed() {
    let source = format!(
        "small = program(x) do x done\nbig = program(q) do\n{}  q\ndone\nprint(big(small(0)))\n",
        copies("r")
    );
    for target in WASM {
        refused_at(&source, target, TOO_LONG, "program(q)");
    }
}

#[test]
fn the_first_of_two_functions_too_long_is_blamed_however_they_are_called() {
    let big = |name: &str| {
        format!(
            "{name} = program({name}_q) do\n{}  {name}_q\ndone\n",
            copies("r")
        )
    };
    for calls in [
        "print(one(0));\nprint(two(0))",
        "print(two(0));\nprint(one(0))",
    ] {
        let source = format!("{}{}{calls}\n", big("one"), big("two"));
        refused_at(&source, WASM[0], TOO_LONG, "program(one_q)");
    }
}

#[test]
fn a_top_level_too_long_to_load_is_blamed_where_it_starts() {
    let source = format!("# pictures\n\n{}0\n", copies("r"));
    refused_at(&source, WASM[0], TOO_LONG, "r = {");
}

#[test]
fn the_native_builds_have_no_such_limit() {
    let source = format!(
        "big = program(q) do\n{}  q\ndone\nprint(big(0))\n",
        copies("r")
    );
    let board = Target::LlvmEmbedded(EmbeddedLimits::default(), Abi::DEFAULT);
    for target in [Target::Llvm(Profile::Desktop), board] {
        assert!(build(&source, target).is_ok(), "{target:?}");
    }
}

#[test]
fn a_function_with_too_many_values_at_once_is_blamed() {
    const HELD: usize = 50_001;
    let bindings: String = (0..HELD).map(|i| format!("  a{i} = x + {i}\n")).collect();
    let uses: String = (0..HELD).map(|i| format!("  print(a{i});\n")).collect();
    let source = format!("f = program(x) do\n{bindings}{uses}  x\ndone\nprint(f(1))\n");
    refused_at(&source, WASM[0], TOO_MANY, "program(x)");
}
