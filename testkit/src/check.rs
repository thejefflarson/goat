use crate::turtle::check_with_prelude;
use goat_checker::{Checked, GoatError};

pub fn checks(prelude: &str, source: &str) -> bool {
    check_with_prelude(prelude, source).is_ok()
}

pub fn accepted(prelude: &str, source: &str) -> Checked {
    check_with_prelude(prelude, source)
        .unwrap_or_else(|errors| panic!("should check: {source}\n{errors:?}"))
}

/// The program's type as `Display` prints it.
pub fn type_of(prelude: &str, source: &str) -> String {
    accepted(prelude, source).typed.root_ty.to_string()
}

/// The program's type, or the first error's message.
pub fn type_or_error(prelude: &str, source: &str) -> Result<String, String> {
    match check_with_prelude(prelude, source) {
        Ok(checked) => Ok(checked.typed.root_ty.to_string()),
        Err(errors) => Err(errors[0].message.clone()),
    }
}

/// The program's type naming `Int` and `Float` where `Display` says `Number`.
pub fn exact_type_of(prelude: &str, source: &str) -> String {
    accepted(prelude, source).typed.root_ty.exact().to_string()
}

/// The program's exact type, or the first error's message.
pub fn exact_type_or_error(prelude: &str, source: &str) -> Result<String, String> {
    match check_with_prelude(prelude, source) {
        Ok(checked) => Ok(checked.typed.root_ty.exact().to_string()),
        Err(errors) => Err(errors[0].message.clone()),
    }
}

/// The program's type as a diagnostic shows it: groups by name, variables as letters.
pub fn shown_type_of(prelude: &str, source: &str) -> String {
    let checked = accepted(prelude, source);
    checked.typed.show(&checked.typed.root_ty)
}

pub fn warnings_of(prelude: &str, source: &str) -> Vec<GoatError> {
    accepted(prelude, source).typed.warnings
}
