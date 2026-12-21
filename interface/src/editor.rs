//! The editor's hosts: one that edits text, one that reads a color theme and
//! one whose program owns the document.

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

/// The vocabulary of a host whose program owns the document (ADR 0047). Every
/// event carries `base`, the revision of the `Doc` the widget last showed, and
/// positions are 0-based UTF-8 byte offsets into the widget's text.
///
/// - `Loaded` replaces the whole document.
/// - `Changed` replaces the bytes `from..to` with `text`; `group` names where it
///   came from (`type`, `paste`, `drop`, `ime`, `format` or `complete`) and
///   `time` is milliseconds.
/// - `Selected` moves the selection; `Pressed` reports a bound chord.
///
/// `draw` answers with the whole `Doc` and one `Bind` per chord the program
/// handles, each with a `label` for menus and screen readers.
///
/// A chord is its modifiers and then its key, joined by `-`. The modifiers come
/// in the order `Mod`, `Ctrl`, `Alt`, `Shift`, and only those that are held
/// appear. `Mod` is the platform's command key: Cmd on Apple, Ctrl elsewhere,
/// and a host that reads `event.code` when `event.key` is changed by a held
/// modifier (an Alt chord types a different character on a Mac) still reports
/// the key the person pressed. `Ctrl` is the control key itself. The key is
/// `Enter`, `Up` or `Down`, or one character: a letter in lower case (`z`, never
/// `Z`; case carries no meaning, `Shift` does) or a punctuation mark as typed
/// (`/`, `[`, `]`). Examples: `Enter`, `Mod-z`, `Mod-Shift-z`, `Alt-Shift-Up`.
///
/// A host intercepts a key press only when its chord matches a `Bind` in the
/// latest `draw`, and never while an input method is composing; every other
/// press, such as an unbound Alt chord that types `é`, goes through to the
/// widget. Ctrl-y is bound for hosts where it redoes; a host on which Ctrl-y
/// means something else (Emacs yank on a Mac) does not intercept it.
pub fn document() -> Vocab {
    let event = |name: &str, payload: Ty| EventTag {
        name: name.to_string(),
        payload,
        decode: None,
    };
    Vocab {
        events: vec![
            event("Loaded", record([("text", Ty::Str)])),
            event(
                "Changed",
                record([
                    ("base", Ty::Int),
                    ("from", Ty::Int),
                    ("to", Ty::Int),
                    ("text", Ty::Str),
                    ("group", Ty::Str),
                    ("time", Ty::Int),
                ]),
            ),
            event(
                "Selected",
                record([("base", Ty::Int), ("anchor", Ty::Int), ("head", Ty::Int)]),
            ),
            event(
                "Pressed",
                record([("base", Ty::Int), ("chord", Ty::Str), ("time", Ty::Int)]),
            ),
        ],
        shapes: vec![
            ShapeTag {
                name: "Doc".to_string(),
                payload: record([
                    ("rev", Ty::Int),
                    ("text", Ty::Str),
                    ("anchor", Ty::Int),
                    ("head", Ty::Int),
                    ("can_undo", Ty::Bool),
                    ("can_redo", Ty::Bool),
                ]),
                scene: SceneCalls::Call("doc".to_string()),
            },
            ShapeTag {
                name: "Bind".to_string(),
                payload: record([("chord", Ty::Str), ("label", Ty::Str)]),
                scene: SceneCalls::Call("bind".to_string()),
            },
        ],
        ..Vocab::empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_checker::vocab::{Leaf, leaves, shape_leaves};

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
    fn the_document_vocabulary_is_well_formed_and_its_events_arrive_in_field_order() {
        let document = document();
        assert_eq!(document.validate(), Ok(()));
        let event = |name: &str| {
            let tag = document.events.iter().find(|e| e.name == name).unwrap();
            paths(&leaves(&tag.payload).unwrap())
        };
        assert_eq!(event("Loaded"), ["text"]);
        assert_eq!(
            event("Changed"),
            ["base", "from", "to", "text", "group", "time"]
        );
        assert_eq!(event("Selected"), ["base", "anchor", "head"]);
        assert_eq!(event("Pressed"), ["base", "chord", "time"]);
        let doc = shape_leaves(&document.shape("Doc").unwrap().payload).unwrap();
        assert_eq!(
            paths(&doc.head),
            ["rev", "text", "anchor", "head", "can_undo", "can_redo"]
        );
        let bind = shape_leaves(&document.shape("Bind").unwrap().payload).unwrap();
        assert_eq!(paths(&bind.head), ["chord", "label"]);
        assert!(document.decoders().is_empty());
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
