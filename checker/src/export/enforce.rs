//! Certified acceptance (ADR 0045, decision 3): a program is accepted only when its
//! certificate verifies. A refusal is a bug in goat, never a verdict on the program.

use super::cert::{Failure, certify};
use crate::hir::Span;
use crate::{Checked, ErrorKind, GoatError};
use std::cell::Cell;

const REFUSED: &str = "goat could not double-check this program, so it stopped. This is a bug \
    in goat, not a mistake in your program. Please report it, with your program, at \
    https://github.com/thejefflarson/goat/issues";

thread_local! {
    static CERTIFICATIONS: Cell<usize> = const { Cell::new(0) };
}

/// How many accepted checks this thread has certified, which holds each path to one.
#[doc(hidden)]
pub fn certifications() -> usize {
    CERTIFICATIONS.get()
}

pub(crate) fn require_certificate(checked: &Checked, source: &str) -> Result<(), GoatError> {
    CERTIFICATIONS.set(CERTIFICATIONS.get() + 1);
    certify(checked).map_err(|failure| refusal(&failure, source))
}

/// No failure says where in the program it arose, so the whole program is blamed.
fn refusal(failure: &Failure, source: &str) -> GoatError {
    let whole = Span::new(0, source.len());
    GoatError::new(whole, REFUSED)
        .of_kind(ErrorKind::GoatBug)
        .with_label(whole, format!("details for the report: {failure}"))
}

/// The one way to a refused certificate: a `Checked` that no check returned.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::ty::Ty;
    use crate::{CheckOptions, STDLIB, Vocab, check, lower_prelude};

    const SOURCE: &str = "1 + 2";

    fn checked() -> Checked {
        let prelude = lower_prelude(STDLIB, &Vocab::empty()).expect("the prelude lowers");
        check(
            SOURCE,
            &CheckOptions::new(&prelude),
            &mut Default::default(),
        )
        .expect("accepted")
    }

    #[test]
    fn a_wrong_type_is_refused_as_a_bug_in_goat() {
        let mut wrong = checked();
        wrong.typed.root_ty = Ty::Str;

        let error = require_certificate(&wrong, SOURCE).expect_err("a number typed as a text");

        assert_eq!(error.kind, ErrorKind::GoatBug);
        assert_eq!(error.span, Span::new(0, SOURCE.len()));
        assert!(error.message.contains("bug in goat"), "{}", error.message);
        assert!(!error.message.contains("certificate"), "{}", error.message);
        let [details] = error.labels.as_slice() else {
            panic!("one label: {:?}", error.labels);
        };
        assert!(
            details
                .message
                .starts_with("details for the report: verifier:"),
            "{}",
            details.message
        );
    }

    #[test]
    fn an_exporter_failure_is_refused_the_same_way() {
        let error = refusal(&Failure::Internal("a trap has no type".into()), SOURCE);

        assert_eq!(error.kind, ErrorKind::GoatBug);
        assert_eq!(error.message, REFUSED);
        assert_eq!(
            error.labels[0].message,
            "details for the report: exporter: a trap has no type"
        );
    }
}
