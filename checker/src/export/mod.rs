//! The exporter from the checker's tree to the calculus's term: the reader the differential test
//! writes its programs with (`testkit/src/bin/corpus/`), and the certificate of ADR 0045
//! built over the same term.

mod cert;
mod read;
mod sexp;
mod slots;

pub(crate) use cert::shadow;
pub use cert::{Failure, certify, export, shadow_counts};
pub use read::Reader;
pub use sexp::{Core, GroupDecl, Meta};
pub use slots::{closed_fields, read_params};
