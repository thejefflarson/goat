//! The natives `firmware/rp2040/main.c` registers must match the import types
//! of the modules goat emits, or WAMR leaves the import unlinked on the board.
//! This reads the C tables and compares each against compiled embedded modules.

use goat::{HostInterface, Profile};
use std::collections::HashMap;
use wasmparser::{CompositeInnerType, Parser, Payload, TypeRef, ValType};

/// `(module, name) -> signature`, from the `<module>_natives` tables in main.c.
fn registered() -> HashMap<(String, String), String> {
    let source = include_str!("../../firmware/rp2040/main.c");
    let mut table = HashMap::new();
    let mut module = None;
    for line in source.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("static NativeSymbol ") {
            module = rest.split("_natives").next().map(str::to_string);
        } else if let (Some(module), Some(entry)) = (&module, line.strip_prefix("{ \"")) {
            let name = entry.split('"').next().unwrap();
            let signature = line.split('"').nth(3).unwrap();
            table.insert((module.clone(), name.to_string()), signature.to_string());
        }
    }
    table
}

fn letter(ty: ValType) -> char {
    match ty {
        ValType::I32 => 'i',
        ValType::I64 => 'I',
        ValType::F32 => 'f',
        ValType::F64 => 'F',
        other => panic!("no native signature letter for {other:?}"),
    }
}

fn imports(wasm: &[u8]) -> Vec<(String, String, String)> {
    let mut types = Vec::new();
    let mut found = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.unwrap() {
            Payload::TypeSection(reader) => {
                for group in reader {
                    for ty in group.unwrap().into_types() {
                        if let CompositeInnerType::Func(f) = ty.composite_type.inner {
                            types.push(f);
                        }
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let import = import.unwrap();
                    let TypeRef::Func(index) = import.ty else {
                        panic!("non-function import");
                    };
                    let f = &types[index as usize];
                    let params: String = f.params().iter().map(|&t| letter(t)).collect();
                    let result: String = f.results().iter().map(|&t| letter(t)).collect();
                    found.push((
                        import.module.to_string(),
                        import.name.to_string(),
                        format!("({params}){result}"),
                    ));
                }
            }
            _ => {}
        }
    }
    found
}

fn check(src: &str) {
    let table = registered();
    let (wasm, _) = goat::compile_for(Profile::Embedded, src, &HostInterface::turtle())
        .unwrap_or_else(|e| panic!("embedded program compiles: {e:?}"));
    let found = imports(&wasm);
    assert!(!found.is_empty());
    for (module, name, signature) in found {
        let key = (module.clone(), name.clone());
        assert_eq!(
            table.get(&key),
            Some(&signature),
            "firmware registers {module}.{name} with the module's import type"
        );
    }
}

#[test]
fn the_blink_examples_link_against_the_firmware_natives() {
    check(include_str!("../../examples/blink.goat"));
    check(include_str!("../../examples/blink_feather.goat"));
}

#[test]
fn the_print_and_trap_imports_link_against_the_firmware_natives() {
    check("print(1); print(1.5); print(true); print(\"s\")");
    check("now = foreign \"timer\" \"millis\" () -> Int\nprint(now())");
}
