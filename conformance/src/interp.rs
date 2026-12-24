//! The interpreter, the oracle every other runtime is compared against.

use goat::{Host, NoHost, Profile};
use goat_checker::lower::PreludeLowered;
use goat_checker::{CheckOptions, Checked, GoatError};
use goat_mir::interp::{self, Piece, Value};
use std::sync::LazyLock;

/// The profile the differential suites run on: `GOAT_PROFILE=embedded` runs
/// them all on the embedded profile, where the tests that pin 64-bit `Int` or
/// 15-digit `Float` answers are expected to fail.
pub fn default_profile() -> Profile {
    match std::env::var("GOAT_PROFILE").as_deref() {
        Ok("embedded") => Profile::Embedded,
        _ => Profile::Desktop,
    }
}

/// `src` checked under the turtle's prelude and vocabulary.
pub fn check_turtle(src: &str) -> Result<Checked, Vec<GoatError>> {
    check_with_prelude(goat::hosts::turtle::PRELUDE, src)
}

/// The turtle's own prelude, lowered once for every program checked under it.
static TURTLE_LOWERED: LazyLock<Result<PreludeLowered, Vec<GoatError>>> = LazyLock::new(|| {
    goat_checker::lower_prelude(goat::hosts::turtle::PRELUDE, &goat::hosts::turtle::vocab())
});

fn check_with_prelude(prelude: &str, src: &str) -> Result<Checked, Vec<GoatError>> {
    if prelude == goat::hosts::turtle::PRELUDE {
        let lowered = TURTLE_LOWERED.as_ref().map_err(Clone::clone)?;
        return goat_checker::check(src, &CheckOptions::new(lowered), &mut Default::default());
    }
    let lowered = goat_checker::lower_prelude(prelude, &goat::hosts::turtle::vocab())?;
    goat_checker::check(src, &CheckOptions::new(&lowered), &mut Default::default())
}

/// `checked` lowered for the interpreter, which contains a task's failure.
pub fn mono(checked: &Checked, profile: Profile) -> Result<goat_mir::Program, Vec<GoatError>> {
    goat_mir::mono_with(checked, profile, goat_mir::Tasks::Caught)
}

/// What the interpreter says the program prints, and its live allocations.
pub fn interpret(src: &str) -> (Vec<String>, usize) {
    interpret_with_prelude(goat::hosts::turtle::PRELUDE, src)
}

pub fn interpret_with_prelude(prelude: &str, src: &str) -> (Vec<String>, usize) {
    interpret_hosted(prelude, src, &mut NoHost)
}

/// Like `interpret_with_prelude`, answering foreign calls from `host`.
pub fn interpret_hosted(prelude: &str, src: &str, host: &mut dyn Host) -> (Vec<String>, usize) {
    interpret_on(default_profile(), prelude, src, host)
}

/// Like `interpret_hosted`, with `Int` and `Float` as wide as `profile` says.
pub fn interpret_on(
    profile: Profile,
    prelude: &str,
    src: &str,
    host: &mut dyn Host,
) -> (Vec<String>, usize) {
    let checked = check_with_prelude(prelude, src)
        .unwrap_or_else(|e| panic!("unexpected type-check failure for {src:?}: {e:?}"));
    let program = mono(&checked, profile)
        .unwrap_or_else(|e| panic!("unexpected mono failure for {src:?}: {e:?}"));
    assert_eq!(
        goat_mir::verify(&program),
        Ok(()),
        "MIR verifies for: {src}"
    );
    let outcome = interp::run_with_host(&program, host)
        .unwrap_or_else(|e| panic!("interpreter error for {src:?}: {e:?}"));
    let mut printed: Vec<String> = outcome
        .printed
        .iter()
        .map(|line| {
            line.iter()
                .map(|piece| match piece {
                    Piece::Number(x) => goat::format_number(*x),
                    Piece::Int(n) => n.to_string(),
                    Piece::Text(bytes) => String::from_utf8_lossy(bytes).into_owned(),
                })
                .collect()
        })
        .collect();
    match outcome.value {
        Value::Int(n) => printed.push(n.to_string()),
        Value::Float(x) => printed.push(goat::format_number(x)),
        Value::Bool(b) => printed.push(goat::format_bool(b).to_string()),
        Value::Unit => {}
        Value::Ptr(_) => {
            let bytes = outcome
                .root_string
                .expect("only string roots are supported");
            printed.push(String::from_utf8(bytes).expect("string root is UTF-8"));
        }
    }
    (printed, outcome.live_allocations)
}
