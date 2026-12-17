//! What a module imports, read before it loads: WAMR links a module's host
//! functions while loading it, so they must be registered first.

use wasmparser::{CompositeInnerType, ExternalKind, Parser, Payload, TypeRef, ValType};

pub struct Import {
    pub module: String,
    pub name: String,
    pub params: Vec<ValType>,
    pub result: Option<ValType>,
}

/// The function imports of `wasm`, in order. Any other kind of import is an
/// error: goat's modules import only host functions.
pub fn function_imports(wasm: &[u8]) -> Result<Vec<Import>, String> {
    let bad = |e: wasmparser::BinaryReaderError| format!("invalid module: {e}");
    let mut types = Vec::new();
    let mut imports = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.map_err(bad)? {
            Payload::TypeSection(reader) => {
                for group in reader {
                    for ty in group.map_err(bad)?.into_types() {
                        types.push(match ty.composite_type.inner {
                            CompositeInnerType::Func(f) => Some(f),
                            _ => None,
                        });
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let import = import.map_err(bad)?;
                    let TypeRef::Func(index) = import.ty else {
                        return Err(format!(
                            "unsupported import {}.{}: only host functions can be linked",
                            import.module, import.name
                        ));
                    };
                    let ty = types
                        .get(index as usize)
                        .and_then(Option::as_ref)
                        .ok_or("import has no function type")?;
                    imports.push(Import {
                        module: import.module.to_string(),
                        name: import.name.to_string(),
                        params: ty.params().to_vec(),
                        result: ty.results().first().copied(),
                    });
                }
            }
            _ => {}
        }
    }
    Ok(imports)
}

/// Exports WAMR runs code on while instantiating, before the driver can give
/// the host functions a session.
const RUNS_AT_INSTANTIATION: [&str; 2] = ["__wasm_call_ctors", "__post_instantiate"];

/// The exports the driver calls, with the wasm type each must have: WAMR
/// copies a call's arguments and results by the export's own type, not the
/// driver's buffers.
const ENTRY_POINTS: [(&str, &[ValType], &[ValType]); 3] = [
    ("goat_entry", &[], &[]),
    ("goat_alloc", &[ValType::I32], &[ValType::I32]),
    ("goat_live_allocs", &[], &[ValType::I32]),
];

/// Reject a module that runs code while instantiating, or whose entry points
/// do not have the types the driver calls them with.
pub fn check_entry_points(wasm: &[u8]) -> Result<(), String> {
    let bad = |e: wasmparser::BinaryReaderError| format!("invalid module: {e}");
    let mut types = Vec::new();
    let mut funcs = Vec::new();
    let mut exports = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.map_err(bad)? {
            Payload::TypeSection(reader) => {
                for group in reader {
                    for ty in group.map_err(bad)?.into_types() {
                        types.push(match ty.composite_type.inner {
                            CompositeInnerType::Func(f) => Some(f),
                            _ => None,
                        });
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    if let TypeRef::Func(index) = import.map_err(bad)?.ty {
                        funcs.push(index);
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                for index in reader {
                    funcs.push(index.map_err(bad)?);
                }
            }
            Payload::ExportSection(reader) => {
                for export in reader {
                    let export = export.map_err(bad)?;
                    exports.push((export.name.to_string(), export.kind, export.index));
                }
            }
            Payload::StartSection { .. } => {
                return Err("a module with a start function cannot run here".into());
            }
            _ => {}
        }
    }
    for (name, kind, index) in &exports {
        if RUNS_AT_INSTANTIATION.contains(&name.as_str()) {
            return Err(format!("a module exporting {name} cannot run here"));
        }
        let Some((_, params, results)) = ENTRY_POINTS.iter().find(|(want, ..)| want == name) else {
            continue;
        };
        let ty = (*kind == ExternalKind::Func)
            .then(|| funcs.get(*index as usize))
            .flatten()
            .and_then(|&ty| types.get(ty as usize))
            .and_then(Option::as_ref);
        if ty.is_none_or(|ty| ty.params() != *params || ty.results() != *results) {
            return Err(format!(
                "{name} does not have the type the driver calls it with"
            ));
        }
    }
    Ok(())
}
