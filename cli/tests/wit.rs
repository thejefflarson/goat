//! `goat wit` prints declarations whose host names are the WIT names verbatim,
//! and a program built against them imports exactly those names.

use std::process::{Command, Output};
use wasmtime::{Engine, Module};

const TURTLE_WIT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/turtle.wit");

fn goat_wit(file: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_goat"))
        .args(["wit", file])
        .output()
        .expect("run goat")
}

#[test]
fn the_declarations_name_the_host_as_wit_does() {
    let out = goat_wit(TURTLE_WIT);
    assert!(out.status.success());
    let printed = String::from_utf8(out.stdout).unwrap();
    for line in [
        "pen_up = foreign \"turtle\" \"pen-up\" () -> Unit",
        "pen_down = foreign \"turtle\" \"pen-down\" () -> Unit",
    ] {
        assert!(printed.contains(line), "{printed}");
    }
}

#[test]
fn a_colliding_name_is_reported_on_stderr() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("clash.wit");
    std::fs::write(
        &path,
        "package a:b;\ninterface one { pen-up: func(); }\ninterface two { pen-up: func(); }\n\
         world w { import one; import two; }",
    )
    .unwrap();
    let out = goat_wit(path.to_str().unwrap());
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert_eq!(stdout.matches("= foreign").count(), 1, "{stdout}");
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("skipped two.pen-up: `pen_up` is already declared by another import"),
        "{stderr}"
    );
}

#[test]
fn the_built_module_imports_the_wit_name() {
    let prelude = String::from_utf8(goat_wit(TURTLE_WIT).stdout).unwrap();
    let host = goat::HostInterface::new(&prelude);
    let (wasm, _) = goat::compile(
        "pen_up()",
        goat::Target::Wasm(goat::Profile::default()),
        &host,
    )
    .map(|c| (c.code, c.warnings))
    .expect("program compiles");
    let module = Module::new(&Engine::default(), &wasm).unwrap();
    let imports: Vec<_> = module
        .imports()
        .map(|i| format!("{}.{}", i.module(), i.name()))
        .collect();
    assert!(
        imports.contains(&"turtle.pen-up".to_string()),
        "{imports:?}"
    );
}

#[test]
fn the_turtle_wit_declares_what_the_turtle_prelude_declares() {
    let declarations = |text: &str| -> Vec<String> {
        text.lines()
            .filter(|line| line.contains("= foreign"))
            .map(str::to_string)
            .collect()
    };
    let printed = String::from_utf8(goat_wit(TURTLE_WIT).stdout).unwrap();
    let prelude = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../prelude/turtle.goat"
    ))
    .unwrap();
    assert_eq!(declarations(&printed), declarations(&prelude));
    assert_eq!(declarations(&prelude).len(), 7);
}
