//! The goat compiler pipeline: source text to a WebAssembly module or LLVM IR.

pub use events::{Event, EventValue, Leaf, Payload, Reloaded, ResetReason};
pub use goat_abi::pacing::{MAX_STEP_MS, clamp_step};
pub use goat_abi::render::render_trap;
pub use goat_abi::tasks as task_limits;
pub use goat_checker::hir::{Boundary, Span};
pub use goat_checker::ty::{Group, Row, Ty};
pub use goat_checker::{ErrorKind, GoatError, Label, Vocab};
pub use goat_llvm::Abi;
pub use goat_mir::{
    HEAP_BUDGET_EXHAUSTED, Host, HostValue, NoHost, Profile, Scene, SceneCommand, SceneHost,
    SceneSink, check_color,
};
pub use goat_wasm::{EmbeddedLimits, STACK_OVERFLOW, TABLE_BYTES};
pub use hosts::{HostInterface, HostKind};

mod events;
pub use goat_interface as hosts;

/// What [`compile`] emits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A wasm module for the number widths of a profile. The embedded one is a board's module
    /// with the default budgets. The desktop one runs each `spawn` to the end inside the call
    /// and its host contains a task's failure: it imports `goat.task-*` and exports
    /// `goat_task_main` when the program spawns (ADR 0050).
    Wasm(Profile),
    /// A desktop wasm module for WAMR, the boards' interpreter, which serves no task calls: a
    /// failed task stops the program at its `spawn`, as on a board.
    Wamr,
    /// A desktop wasm module for a runtime with wasm threads (wasmtime's Cranelift engine): its
    /// reference counts are atomic, it imports a shared memory, and each `spawn` runs on a
    /// thread of the host's (ADR 0048). An interactive program compiles as [`Target::Wasm`] does,
    /// since its window host has no thread to give a task yet. Pulley and the browser take
    /// [`Target::Wasm`].
    WasmThreads,
    /// A desktop wasm module for wasmtime's Pulley interpreter, which has no wasm atomics: each
    /// reference-count operation calls a host routine that takes a mutex, and a task runs to the
    /// end at `spawn` (ADR 0048). The host links `goat.rc-*`, as `goat_wasmtime` does.
    Pulley,
    /// For a live editor on Pulley: [`Target::Reloadable`] with locked counts for an interactive
    /// program, [`Target::Pulley`] for a run-once one.
    PulleyLive,
    /// The desktop module a page that is not cross-origin isolated runs: [`Target::Wasm`] for
    /// the desktop profile, except that a task that would wait stops the program with "tasks
    /// can't wait for messages here", since the page cannot give a task a thread.
    WasmPage,
    /// An embedded wasm module with its heap and call-depth budgets spelled
    /// out (ADR 0026).
    Embedded(EmbeddedLimits),
    /// A desktop module for an interactive program that imports its memory and
    /// allocator state from the host, so a recompiled module can be swapped in
    /// over the same heap (see `goat_wasmtime::Interactive::reload`). A run-once
    /// program is an error.
    Reloadable,
    /// For a live editor: [`Target::Reloadable`] for an interactive program,
    /// the plain desktop module for a run-once one.
    Live,
    /// Textual LLVM IR for the native backend (ADR 0042). A construct the
    /// backend does not cover yet is a compiler error, never a diagnostic about
    /// the program. A run-once desktop program runs each `spawn` on a thread of its own
    /// (ADR 0048); the host serves the `goat.*` calls that start it.
    Llvm(Profile),
    /// LLVM IR for a board's native build: the embedded profile with a call
    /// depth from `limits` and the argument-passing budget of the board's
    /// architecture (ADR 0042). The heap is the region the board's firmware
    /// hands the program, so `limits.heap_bytes` does not apply.
    LlvmEmbedded(EmbeddedLimits, goat_llvm::Abi),
}

/// A compiled program.
#[derive(Clone, Debug)]
pub struct Compiled {
    /// The wasm module, or for [`Target::Llvm`] the IR as UTF-8 text.
    pub code: Vec<u8>,
    /// The program defines `init`, `update` and `draw` and is driven by its
    /// host; otherwise it runs once through.
    pub interactive: bool,
    /// The checker's non-fatal diagnostics.
    pub warnings: Vec<GoatError>,
}

impl Compiled {
    /// The code as text, which it always is for [`Target::Llvm`].
    pub fn into_text(self) -> String {
        String::from_utf8(self.code)
            .unwrap_or_else(|error| String::from_utf8_lossy(error.as_bytes()).into_owned())
    }
}

/// Parse, type-check and monomorphize `source` against the vocabulary of
/// `host`, then emit it for `target`.
pub fn compile(
    source: &str,
    target: Target,
    host: &HostInterface,
) -> Result<Compiled, Vec<GoatError>> {
    let mut checked = host.check(source)?;
    let warnings = std::mem::take(&mut checked.typed.warnings);
    let profile = match target {
        Target::Wasm(profile) | Target::Llvm(profile) => profile,
        Target::WasmThreads | Target::WasmPage | Target::Wamr => Profile::Desktop,
        Target::Embedded(_) | Target::LlvmEmbedded(..) => Profile::Embedded,
        Target::Reloadable | Target::Live | Target::Pulley | Target::PulleyLive => Profile::Desktop,
    };
    let tasks = match target {
        Target::WasmThreads if checked.interactive.is_some() => goat_mir::Tasks::Caught,
        Target::Llvm(_) | Target::WasmThreads => goat_mir::Tasks::Threads,
        Target::WasmPage => goat_mir::Tasks::InPage,
        Target::Wasm(Profile::Desktop)
        | Target::Pulley
        | Target::PulleyLive
        | Target::Reloadable
        | Target::Live => goat_mir::Tasks::Caught,
        Target::Wasm(Profile::Embedded)
        | Target::Wamr
        | Target::Embedded(_)
        | Target::LlvmEmbedded(..) => goat_mir::Tasks::AtSpawn,
    };
    let program = goat_mir::mono_with(&checked, profile, tasks)?;
    verify_mir(&program)?;
    let interactive = program.interactive.is_some();
    let wasm_error = |e: goat_wasm::EmitError| vec![GoatError::new(Span::new(0, 0), e.to_string())];
    let code = match target {
        Target::Wasm(_) | Target::WasmPage | Target::Wamr => {
            goat_wasm::emit(&program).map_err(wasm_error)?
        }
        Target::WasmThreads if interactive => goat_wasm::emit(&program).map_err(wasm_error)?,
        Target::WasmThreads => goat_wasm::emit_threaded(&program).map_err(wasm_error)?,
        Target::Embedded(limits) => {
            goat_wasm::emit_with_limits(&program, limits).map_err(wasm_error)?
        }
        Target::Reloadable => goat_wasm::emit_reloadable(&program).map_err(wasm_error)?,
        Target::Live if interactive => goat_wasm::emit_reloadable(&program).map_err(wasm_error)?,
        Target::Live => goat_wasm::emit(&program).map_err(wasm_error)?,
        Target::Pulley => goat_wasm::emit_locked(&program).map_err(wasm_error)?,
        Target::PulleyLive if interactive => {
            goat_wasm::emit_reloadable_locked(&program).map_err(wasm_error)?
        }
        Target::PulleyLive => goat_wasm::emit_locked(&program).map_err(wasm_error)?,
        Target::Llvm(_) => goat_llvm::emit(&program)
            .map_err(|e| vec![emit_diagnostic(&e, Span::new(0, source.len()))])?
            .into_bytes(),
        Target::LlvmEmbedded(limits, abi) => {
            let options = goat_llvm::EmitOptions {
                call_depth: limits.call_depth,
                abi,
                ..goat_llvm::EmitOptions::default()
            };
            goat_llvm::emit_with_options(&program, options)
                .map_err(|e| vec![emit_diagnostic(&e, Span::new(0, source.len()))])?
                .into_bytes()
        }
    };
    Ok(Compiled {
        code,
        interactive,
        warnings,
    })
}

/// Parse and type-check `source` against the vocabulary of `host`, returning the
/// program's type and the checker's non-fatal warnings.
pub fn check(source: &str, host: &HostInterface) -> Result<(Ty, Vec<GoatError>), Vec<GoatError>> {
    let checked = host.check(source)?;
    Ok((checked.typed.root_ty, checked.typed.warnings))
}

/// The diagnostic for an emitter failure: a "program too complex" for a
/// resource bound, blamed on the last source site the emitter passed (else on
/// `whole`, the program's span), anything else an internal error worded as the
/// emitter does.
pub fn emit_diagnostic(error: &goat_llvm::EmitError, whole: Span) -> GoatError {
    let span = error
        .site()
        .map_or(whole, |(start, end)| Span::new(start, end));
    if error.is_resource_limit() {
        GoatError::too_complex(span, error.to_string())
    } else {
        GoatError::new(span, error.to_string())
    }
}

/// Verification costs about a tenth of mono, so it runs in release too: a
/// mono bug becomes a reported compiler error here instead of a module the
/// backend turns into something unsound.
fn verify_mir(program: &goat_mir::Program) -> Result<(), Vec<GoatError>> {
    goat_mir::verify(program).map_err(|errors| {
        vec![GoatError::new(
            Span::new(0, 0),
            format!(
                "internal compiler error: the generated program is malformed ({} problem(s), first: {:?})",
                errors.len(),
                errors[0]
            ),
        )]
    })
}

pub use goat_abi::number::{format_bool, format_number};

#[cfg(test)]
mod tests {
    use super::*;

    fn desktop(source: &str, host: &HostInterface) -> Result<Vec<u8>, Vec<GoatError>> {
        compile(source, Target::Wasm(Profile::Desktop), host).map(|compiled| compiled.code)
    }

    fn wasm(source: &str) -> Result<Vec<u8>, Vec<GoatError>> {
        desktop(source, &HostInterface::of(HostKind::Turtle))
    }

    #[test]
    fn a_forged_site_renders_without_panicking() {
        let source = "print(\"héllo\")";
        for site in [
            (5, 2),
            (0, usize::MAX),
            (usize::MAX, 0),
            (9_999, 9_999),
            (9, 10),
        ] {
            let report = render_trap(source, "boom", Some(site));
            assert!(report.starts_with("trap: "), "{site:?}");
            assert!(report.len() < 4 * source.len() + 40, "{site:?}: {report}");
        }
    }

    #[test]
    fn check_reports_the_type_and_the_errors() {
        let host = HostInterface::of(HostKind::Turtle);
        let (ty, _) = check("1 + 2", &host).expect("checks");
        assert_eq!(ty.to_string(), "Number");
        let errors = check("1 + true", &host).unwrap_err();
        assert!(!errors.is_empty());
    }

    #[test]
    fn a_malformed_program_is_a_compiler_error_not_a_module() {
        let host = HostInterface::of(HostKind::Turtle);
        let checked = host.check("1").expect("checks");
        let mut program = goat_mir::mono_for(&checked, Profile::Desktop).expect("lowers");
        assert!(verify_mir(&program).is_ok());
        program.funcs.clear();
        let errors = verify_mir(&program).unwrap_err();
        assert!(errors[0].message.starts_with("internal compiler error"));
    }

    #[test]
    fn whole_numbers_print_as_integers() {
        assert_eq!(format_number(55.0), "55");
        assert_eq!(format_number(1_000_000.0), "1000000");
        assert_eq!(format_number(-0.0), "0");
        assert_eq!(format_number(-7.0), "-7");
    }

    #[test]
    fn fractions_use_fifteen_significant_digits() {
        assert_eq!(format_number(2.5), "2.5");
        assert_eq!(format_number(0.1 + 0.2), "0.3");
        assert_eq!(format_number(1.0 / 3.0), "0.333333333333333");
        assert_eq!(format_number(-0.0001), "-0.0001");
    }

    #[test]
    fn out_of_range_values_use_exponent_form() {
        assert_eq!(format_number(1e18), "1e+18");
        assert_eq!(format_number(1.5e300), "1.5e+300");
        assert_eq!(format_number(0.00001), "1e-05");
        assert_eq!(format_number(f64::INFINITY), "inf");
        assert_eq!(format_number(f64::NEG_INFINITY), "-inf");
        assert_eq!(format_number(f64::NAN), "nan");
    }

    #[test]
    fn compile_produces_a_wasm_module() {
        let bytes = wasm("1 + 2 * 3").expect("compiles");
        assert_eq!(&bytes[..4], b"\0asm");
    }

    #[test]
    fn compile_returns_warnings_alongside_the_module() {
        let src = "tag Rng(_) | Ring(_) match Rng(5) do Ring(r) then r else 0 done";
        let Compiled { code, warnings, .. } = compile(
            src,
            Target::Wasm(Profile::Desktop),
            &HostInterface::of(HostKind::Turtle),
        )
        .expect("compiles");
        assert_eq!(&code[..4], b"\0asm");
        assert_eq!(warnings.len(), 1);
        assert!(warnings[0].message.contains("Rng"));
    }

    #[test]
    fn compile_threads_check_errors() {
        assert!(wasm("1 + true").is_err());
        assert!(wasm("x").is_err());
    }

    #[test]
    fn the_turtle_host_is_the_built_in_prelude() {
        assert_eq!(
            HostInterface::of(HostKind::Turtle).prelude(),
            crate::hosts::turtle::PRELUDE
        );
    }

    #[test]
    fn turtle_calls_compile_under_the_turtle_host_only() {
        let turn = "forward(10); left(90)";
        assert!(desktop(turn, &HostInterface::of(HostKind::Turtle)).is_ok());
        assert!(desktop(turn, &HostInterface::with_stdlib("")).is_err());
    }

    #[test]
    fn a_custom_host_compiles_a_program_that_uses_its_vocabulary() {
        let synth = HostInterface::with_stdlib(
            "beep = foreign \"synth\" \"beep\" (Number) -> Unit\n\
             volume = foreign \"synth\" \"volume\" () -> Number\n",
        );
        let program = "beep(volume() * 2)";
        let wasm = desktop(program, &synth).expect("compiles");
        assert!(wasm.windows(4).any(|w| w == b"beep"));
        assert!(desktop(program, &HostInterface::of(HostKind::Turtle)).is_err());
    }

    #[test]
    fn a_host_without_the_standard_library_lacks_its_definitions() {
        let bare = HostInterface::new("");
        assert!(desktop("link(1, Empty)", &bare).is_err());
        assert!(desktop("1 + 2", &bare).is_ok());
    }
}
