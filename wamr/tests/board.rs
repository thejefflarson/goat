//! A board registers the natives in `goat_board::TABLE`, so every host import a
//! compiled embedded module has must appear there with the module's own wasm
//! type. A mismatch leaves the import unlinked on the board, where the program
//! traps on its first call to it.

use goat::{HostInterface, Profile};
use goat_board::TABLE;
use goat_wamr::imports::function_imports;
use std::fs;
use std::path::Path;
use wasmparser::ValType;

/// The module's own types in the table's notation.
fn signature(params: &[ValType], result: Option<ValType>) -> String {
    let letter = |ty: &ValType| match ty {
        ValType::I32 => 'i',
        ValType::I64 => 'I',
        ValType::F32 => 'f',
        ValType::F64 => 'F',
        other => panic!("no signature letter for {other:?}"),
    };
    let params: String = params.iter().map(letter).collect();
    let result: String = result.iter().map(letter).collect();
    format!("({params}){result}")
}

/// Board modules are the ones a firmware backs; any other import (the turtle's
/// `scene`, say) belongs to a different host.
const BOARD_MODULES: [&str; 4] = ["goat", "gpio", "timer", "serial"];

/// Checks the imports of `src` built for a board; false if it has no embedded build.
fn check(label: &str, src: &str) -> bool {
    let Ok((wasm, _)) = goat::compile_for(Profile::Embedded, src, &HostInterface::turtle()) else {
        return false;
    };
    for import in function_imports(&wasm).expect("imports read") {
        if !BOARD_MODULES.contains(&import.module.as_str()) {
            continue;
        }
        let want = signature(&import.params, import.result);
        let found = TABLE.iter().find(|n| {
            n.module.to_str() == Ok(&import.module) && n.name.to_str() == Ok(&import.name)
        });
        let Some(found) = found else {
            panic!(
                "{label}: the board has no {}.{}",
                import.module, import.name
            );
        };
        assert_eq!(
            found.signature.to_str().unwrap(),
            want,
            "{label}: {}.{} is registered with the module's import type",
            import.module,
            import.name
        );
    }
    true
}

#[test]
fn every_example_links_against_the_board_table() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples");
    let mut checked = 0;
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|x| x == "goat") {
            let src = fs::read_to_string(&path).unwrap();
            if check(&path.display().to_string(), &src) {
                checked += 1;
            }
        }
    }
    assert!(checked > 10, "found the examples");
}

#[test]
fn the_runtime_imports_a_program_always_has_are_in_the_table() {
    assert!(check(
        "print",
        "print(1); print(1.5); print(true); print(\"s\")"
    ));
    assert!(check(
        "millis",
        "now = foreign \"timer\" \"millis\" () -> Int\nprint(now())"
    ));
}

#[test]
fn the_table_is_grouped_by_module() {
    let mut seen: Vec<&std::ffi::CStr> = Vec::new();
    for native in &TABLE {
        if seen.last() != Some(&native.module) {
            assert!(
                !seen.contains(&native.module),
                "{:?} is split",
                native.module
            );
            seen.push(native.module);
        }
    }
}
