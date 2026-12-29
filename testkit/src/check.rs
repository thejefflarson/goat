use crate::turtle::check_with_prelude;
use goat_checker::{Checked, ErrorKind, GoatError};

/// Panics when checking `source` ended in a bug in goat, as a refused certificate does: a fuzz
/// target must not take that for a fault in the program it wrote.
pub fn assert_no_goat_bug(source: &str, result: &Result<Checked, Vec<GoatError>>) {
    let bug = result
        .as_ref()
        .err()
        .and_then(|errors| errors.iter().find(|e| e.kind == ErrorKind::GoatBug));
    if let Some(bug) = bug {
        panic!("goat has a bug checking: {source}\n{bug:?}");
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;
    use goat_checker::hir::Span;

    fn refused(kind: ErrorKind) -> Result<Checked, Vec<GoatError>> {
        Err(vec![
            GoatError::new(Span::new(0, 1), "refused").of_kind(kind),
        ])
    }

    #[test]
    #[should_panic(expected = "goat has a bug checking: 1")]
    fn a_bug_in_goat_fails_a_fuzz_target() {
        assert_no_goat_bug("1", &refused(ErrorKind::GoatBug));
    }

    #[test]
    fn a_fault_in_the_program_does_not() {
        assert_no_goat_bug("1", &refused(ErrorKind::default()));
    }
}
