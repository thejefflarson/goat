//! A module is rejected at load when an import's wasm type is not the one the
//! host declared for it, instead of being run with arguments dropped.

use goat_abi::{Boundary, Host, HostValue};
use goat_wamr::run_to_end;
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction, Module, TypeSection, ValType,
};

struct Declares(Vec<Boundary>, Boundary);

impl Host for Declares {
    fn signature(&self, _: &str, _: &str) -> Option<(Vec<Boundary>, Boundary)> {
        Some((self.0.clone(), self.1.clone()))
    }

    fn call(&mut self, _: &str, _: &str, _: &[HostValue]) -> Result<HostValue, String> {
        Ok(HostValue::Unit)
    }
}

/// A module importing `test.f` with `params` and no result, and exporting the
/// two entry points the driver calls.
fn importing(params: &[ValType]) -> Vec<u8> {
    let mut types = TypeSection::new();
    types.ty().function(params.iter().copied(), []);
    types.ty().function([], [ValType::I32]);
    types.ty().function([], []);
    let mut imports = ImportSection::new();
    imports.import("test", "f", EntityType::Function(0));
    let mut functions = FunctionSection::new();
    functions.function(1);
    functions.function(2);
    let mut exports = ExportSection::new();
    exports.export("goat_live_allocs", ExportKind::Func, 1);
    exports.export("goat_entry", ExportKind::Func, 2);
    let mut code = CodeSection::new();
    let mut live = Function::new([]);
    live.instruction(&Instruction::I32Const(0))
        .instruction(&Instruction::End);
    code.function(&live);
    let mut entry = Function::new([]);
    entry.instruction(&Instruction::End);
    code.function(&entry);
    let mut module = Module::new();
    module
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&exports)
        .section(&code);
    module.finish()
}

fn load_error(params: &[ValType], host: Declares) -> String {
    match run_to_end(&importing(params), host) {
        Ok(_) => panic!("the module loaded"),
        Err(message) => message,
    }
}

#[test]
fn an_import_with_fewer_parameters_than_declared_is_rejected() {
    let error = load_error(&[], Declares(vec![Boundary::Number], Boundary::Unit));
    assert!(error.contains("test.f"), "{error}");
}

#[test]
fn an_import_with_more_parameters_than_declared_is_rejected() {
    let error = load_error(
        &[ValType::F64, ValType::F64],
        Declares(vec![Boundary::Number], Boundary::Unit),
    );
    assert!(error.contains("test.f"), "{error}");
}

#[test]
fn an_import_with_the_wrong_parameter_type_is_rejected() {
    let error = load_error(
        &[ValType::I32],
        Declares(vec![Boundary::Number], Boundary::Unit),
    );
    assert!(error.contains("test.f"), "{error}");
}

#[test]
fn an_import_with_a_result_the_host_does_not_declare_is_rejected() {
    let error = load_error(&[], Declares(vec![], Boundary::Int));
    assert!(error.contains("test.f"), "{error}");
}

#[test]
fn an_import_matching_its_declaration_loads() {
    let run = run_to_end(
        &importing(&[ValType::F64]),
        Declares(vec![Boundary::Number], Boundary::Unit),
    );
    assert!(run.is_ok_and(|finished| finished.result.is_ok()));
}
