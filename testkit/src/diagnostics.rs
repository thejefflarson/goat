use crate::turtle::check_with_prelude;
use goat_checker::GoatError;

pub fn errors_of(prelude: &str, source: &str) -> Vec<GoatError> {
    match check_with_prelude(prelude, source) {
        Ok(_) => panic!("should not check: {source}"),
        Err(errors) => errors,
    }
}

pub fn first_error(prelude: &str, source: &str) -> GoatError {
    errors_of(prelude, source).remove(0)
}

/// The source text `error`'s span covers.
pub fn covered<'a>(source: &'a str, error: &GoatError) -> &'a str {
    &source[error.span.start..error.span.end]
}

/// The message of a program's only error and the source text its span covers.
pub fn spanned_error(prelude: &str, source: &str) -> (String, String) {
    let errors = errors_of(prelude, source);
    assert_eq!(errors.len(), 1, "{errors:?}");
    (
        errors[0].message.clone(),
        covered(source, &errors[0]).to_string(),
    )
}

/// The source text the first error's span covers and that error's message.
pub fn blame(prelude: &str, source: &str) -> (String, String) {
    let error = first_error(prelude, source);
    (covered(source, &error).to_string(), error.message)
}
