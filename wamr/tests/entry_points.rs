//! A module is rejected at load unless its entry points have the types the
//! driver calls them with, and unless it runs no code while instantiating:
//! WAMR copies a call's arguments and results by the export's own type, and
//! a host function reached during instantiation has no session yet.

use goat_abi::{Boundary, Host, HostValue};
use goat_wamr::run_to_end;
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction, Module, StartSection, TypeSection, ValType,
};

struct Silent;

impl Host for Silent {
    fn signature(&self, _: &str, _: &str) -> Option<(Vec<Boundary>, Boundary)> {
        Some((vec![], Boundary::Unit))
    }

    fn call(&mut self, _: &str, _: &str, _: &[HostValue]) -> Result<HostValue, String> {
        Ok(HostValue::Unit)
    }
}

#[derive(Clone)]
struct Shape {
    live_results: Vec<ValType>,
    entry_params: Vec<ValType>,
    start: bool,
    extra_export: Option<&'static str>,
}

impl Shape {
    fn good() -> Shape {
        Shape {
            live_results: vec![ValType::I32],
            entry_params: vec![],
            start: false,
            extra_export: None,
        }
    }

    /// Imports `test.f: () -> ()` as function 0, then defines `goat_live_allocs`,
    /// `goat_entry`, and optionally a start function that calls the import.
    fn module(&self) -> Vec<u8> {
        let mut types = TypeSection::new();
        types.ty().function([], []);
        types.ty().function([], self.live_results.iter().copied());
        types.ty().function(self.entry_params.iter().copied(), []);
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
        for _ in &self.live_results {
            live.instruction(&Instruction::I32Const(0));
        }
        live.instruction(&Instruction::End);
        code.function(&live);
        let mut entry = Function::new([]);
        entry.instruction(&Instruction::End);
        code.function(&entry);
        if self.start {
            functions.function(0);
            let mut start = Function::new([]);
            start
                .instruction(&Instruction::Call(0))
                .instruction(&Instruction::End);
            code.function(&start);
        }
        if let Some(name) = self.extra_export {
            exports.export(name, ExportKind::Func, 2);
        }
        let mut module = Module::new();
        module
            .section(&types)
            .section(&imports)
            .section(&functions)
            .section(&exports);
        if self.start {
            module.section(&StartSection { function_index: 3 });
        }
        module.section(&code);
        module.finish()
    }

    fn load_error(&self) -> String {
        match run_to_end(&self.module(), Silent) {
            Ok(_) => panic!("the module loaded"),
            Err(message) => message,
        }
    }
}

#[test]
fn a_well_typed_module_loads() {
    let run = run_to_end(&Shape::good().module(), Silent).expect("loads");
    assert!(run.result.is_ok());
}

#[test]
fn goat_live_allocs_returning_many_values_is_rejected() {
    let shape = Shape {
        live_results: vec![ValType::I32; 64],
        ..Shape::good()
    };
    assert!(shape.load_error().contains("goat_live_allocs"));
}

#[test]
fn goat_live_allocs_returning_nothing_is_rejected() {
    let shape = Shape {
        live_results: vec![],
        ..Shape::good()
    };
    assert!(shape.load_error().contains("goat_live_allocs"));
}

#[test]
fn goat_entry_taking_parameters_is_rejected() {
    let shape = Shape {
        entry_params: vec![ValType::I64],
        ..Shape::good()
    };
    assert!(shape.load_error().contains("goat_entry"));
}

#[test]
fn a_start_function_that_calls_an_import_is_rejected() {
    let shape = Shape {
        start: true,
        ..Shape::good()
    };
    assert!(shape.load_error().contains("start function"));
}

#[test]
fn exports_that_run_at_instantiation_are_rejected() {
    for name in ["__wasm_call_ctors", "__post_instantiate"] {
        let shape = Shape {
            extra_export: Some(name),
            ..Shape::good()
        };
        assert!(shape.load_error().contains(name));
    }
}
