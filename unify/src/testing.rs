//! Row builders the unit tests share.

use crate::types::ty::{Origin, PLAIN, Row, Ty};
use std::sync::Arc;

pub(crate) fn entry(label: &str, field: Ty, rest: Row) -> Row {
    Row::Extend {
        label: label.to_string(),
        field: Arc::new(field),
        method: Arc::new(PLAIN),
        at: Origin::default(),
        rest: Arc::new(rest),
    }
}
