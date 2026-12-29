//! What can be typed at the editor's caret: the checker's answer
//! (`goat_checker::query::complete`) under the vocabulary the text uses, as the
//! `completions` control message.

use goat::hosts::detect::{DetectedHost, detect};
use goat::{HostInterface, HostKind};
use goat_checker::query::{self, Completions, ItemKind};
use serde_json::{Value, json};
use std::panic::{AssertUnwindSafe, catch_unwind};

/// The hosts' interfaces, each kept so that its prelude is lowered once.
#[derive(Default)]
pub(crate) struct Completer {
    hosts: Vec<(HostKind, HostInterface)>,
}

fn name(kind: ItemKind) -> &'static str {
    match kind {
        ItemKind::Variable => "variable",
        ItemKind::Function => "function",
        ItemKind::Keyword => "keyword",
        ItemKind::Tag => "tag",
        ItemKind::Field => "field",
    }
}

impl Completer {
    fn host(&mut self, kind: HostKind) -> &HostInterface {
        let at = match self.hosts.iter().position(|(held, _)| *held == kind) {
            Some(at) => at,
            None => {
                self.hosts.push((kind, HostInterface::of(kind)));
                self.hosts.len() - 1
            }
        };
        &self.hosts[at].1
    }

    fn found(&mut self, text: &str, cursor: usize) -> Option<Completions> {
        let kind = detect(text).host().unwrap_or(DetectedHost::Turtle);
        let host = self.host(kind.into());
        query::complete(host.prelude(), host.lowered().ok()?, text, cursor)
    }

    /// The answer at the byte `cursor` of `text`. A cursor past the end is the
    /// end, and one inside a character is its start. `from` is the byte where
    /// the word being typed starts, and null where nothing completes.
    pub fn answer(&mut self, ticket: u64, text: &str, cursor: usize) -> String {
        // A checker that panics costs this answer, not the thread and its colours.
        let found = catch_unwind(AssertUnwindSafe(|| self.found(text, cursor))).unwrap_or(None);
        let (from, options) = match found {
            Some(found) => {
                let options: Vec<Value> = found
                    .items
                    .iter()
                    .map(|item| {
                        json!({"kind": name(item.kind), "label": item.label, "detail": item.detail})
                    })
                    .collect();
                (Some(found.from), options)
            }
            None => (None, Vec::new()),
        };
        json!({"type": "completions", "ticket": ticket, "from": from, "options": options})
            .to_string()
    }
}
