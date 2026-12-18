//! The editor's hosts: one that edits text and one that reads a color theme.

use goat_checker::Vocab;
use goat_checker::ty::{Row, Ty};
use goat_checker::vocab::{EventTag, SceneCalls, ShapeTag};

fn record<const N: usize>(fields: [(&str, Ty); N]) -> Ty {
    Ty::Record(Row::of(fields.map(|(label, ty)| (label.to_string(), ty))))
}

/// The vocabulary of a text-editing host: it reports what the person typed,
/// where the selection is and which names its language declares as tags
/// (`HostTags`, space separated), and `draw` answers with style spans over
/// the text, each a role name (`"keyword"`) and never a colour, or with
/// whitespace edits (`Edit`): replace the bytes `from..to` with `newlines`
/// line breaks and then `indent` spaces.
pub fn vocab() -> Vocab {
    let event = |name: &str, payload: Ty| EventTag {
        name: name.to_string(),
        payload,
        decode: None,
    };
    Vocab {
        events: vec![
            event("Edited", record([("text", Ty::Str), ("cursor", Ty::Int)])),
            event("Selected", record([("anchor", Ty::Int), ("head", Ty::Int)])),
            event("HostTags", record([("names", Ty::Str)])),
        ],
        shapes: vec![
            ShapeTag {
                name: "Span".to_string(),
                payload: record([("from", Ty::Int), ("to", Ty::Int), ("kind", Ty::Str)]),
                scene: SceneCalls::Call("span".to_string()),
            },
            ShapeTag {
                name: "Edit".to_string(),
                payload: record([
                    ("from", Ty::Int),
                    ("to", Ty::Int),
                    ("newlines", Ty::Int),
                    ("indent", Ty::Int),
                ]),
                scene: SceneCalls::Call("edit".to_string()),
            },
        ],
        ..Vocab::empty()
    }
}

/// The vocabulary of a host that reads a color theme: `draw` answers with
/// one swatch per style role, a role name and the colors to paint it with
/// on a light page and on a dark one. The host checks both. The host sends
/// nothing, but an interactive program's `update` must take an event, so
/// the vocabulary has one, `Opened`, with no payload.
pub fn theme() -> Vocab {
    Vocab {
        events: vec![EventTag {
            name: "Opened".to_string(),
            payload: Ty::Unit,
            decode: None,
        }],
        shapes: vec![ShapeTag {
            name: "Swatch".to_string(),
            payload: record([("role", Ty::Str), ("light", Ty::Str), ("dark", Ty::Str)]),
            scene: SceneCalls::Call("swatch".to_string()),
        }],
        ..Vocab::empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_checker::vocab::{Leaf, shape_leaves};

    fn paths(leaves: &[Leaf]) -> Vec<String> {
        leaves.iter().map(|leaf| leaf.path.join(".")).collect()
    }

    #[test]
    fn the_editor_vocabulary_is_well_formed_and_streams_spans_as_one_call() {
        let editor = vocab();
        assert_eq!(editor.validate(), Ok(()));
        let span = shape_leaves(&editor.shape("Span").unwrap().payload).unwrap();
        assert_eq!(paths(&span.head), ["from", "to", "kind"]);
        assert!(span.list.is_none());
        let edit = shape_leaves(&editor.shape("Edit").unwrap().payload).unwrap();
        assert_eq!(paths(&edit.head), ["from", "to", "newlines", "indent"]);
        assert!(edit.list.is_none());
        assert!(editor.decoders().is_empty());
    }

    #[test]
    fn the_theme_vocabulary_is_well_formed_and_streams_swatches_as_one_call() {
        let theme = theme();
        assert_eq!(theme.validate(), Ok(()));
        let swatch = shape_leaves(&theme.shape("Swatch").unwrap().payload).unwrap();
        assert_eq!(paths(&swatch.head), ["role", "light", "dark"]);
        assert!(swatch.list.is_none());
        assert!(theme.decoders().is_empty());
    }
}
