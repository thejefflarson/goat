//! A microcontroller's vocabulary (ADR 0052): the events its interrupt queue
//! sends `update`. A board draws nothing, so `draw` returns an empty list.

#[cfg(feature = "board")]
pub use goat_board::Chip;
use goat_checker::Vocab;
#[cfg(feature = "board")]
use goat_checker::board::BoardFunction;
#[cfg(feature = "board")]
use goat_checker::hir::Boundary;
use goat_checker::ty::Ty;
use goat_checker::vocab::EventTag;

pub fn vocab() -> Vocab {
    let event = |name: &str, payload: Ty| EventTag {
        name: name.to_string(),
        payload,
        decode: None,
    };
    Vocab {
        events: vec![
            event("Tick", Ty::Float),
            event("ButtonPressed", Ty::Int),
            event("Missed", Ty::Int),
        ],
        ..Vocab::empty()
    }
}

/// The `foreign` functions a program for a board on `chip` may name.
#[cfg(feature = "board")]
pub fn functions(chip: Chip) -> Vec<BoardFunction> {
    goat_board::natives(chip)
        .filter_map(|native| {
            let (params, ret) = native.declared()?;
            Some(BoardFunction {
                module: native.module().to_string(),
                name: native.name().to_string(),
                params: params
                    .iter()
                    .map(|name| Boundary::named(name))
                    .collect::<Option<_>>()?,
                ret: Boundary::named(ret)?,
            })
        })
        .collect()
}
