//! What a host sends an interactive program and what a reload reports: the
//! values both execution backends share.

/// What the host can tell a turtle program (ADR 0015's v1 vocabulary). Keys
/// are the raw `KeyboardEvent.key` text; goat maps the arrows itself.
#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    Tick(f64),
    KeyDown(String),
    KeyUp(String),
    PointerMove { x: f64, y: f64 },
    PointerDown { x: f64, y: f64 },
    PointerUp { x: f64, y: f64 },
}

impl Event {
    pub fn tag(&self) -> &'static str {
        match self {
            Event::Tick(_) => "Tick",
            Event::KeyDown(_) => "KeyDown",
            Event::KeyUp(_) => "KeyUp",
            Event::PointerMove { .. } => "PointerMove",
            Event::PointerDown { .. } => "PointerDown",
            Event::PointerUp { .. } => "PointerUp",
        }
    }
}

/// What a reload did with the model (ADR 0035).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reloaded {
    /// The running model carried across by name, its methods rebound to the
    /// new program's.
    Refreshed,
    /// The model restarted from the new `init`, and why.
    Reset(ResetReason),
}

/// Why a reload started the model over: a kind such as `field_added` or
/// `method_captures`, and the names it carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResetReason {
    pub kind: String,
    pub args: Vec<String>,
}

impl Reloaded {
    /// What the editor tells the person who wrote the program (ADR 0035's copy
    /// table), so every host says the same sentence.
    pub fn says(&self) -> String {
        match self {
            Reloaded::Refreshed => "Updated: the ball kept going with your new `update`.".into(),
            Reloaded::Reset(reason) => reason.says(),
        }
    }
}

impl ResetReason {
    /// The sentence for this reason. A reason that lacks the names its sentence
    /// needs, or that no sentence covers, gets the fallback rather than a blank.
    pub fn says(&self) -> String {
        let because = match (self.kind.as_str(), self.args.as_slice()) {
            ("binding_gone", [name, ..]) => {
                format!("`{name}` is gone, and the ball's methods came from `{name}`")
            }
            ("field_added", [name, ..]) => format!("you added `{name}` to what it remembers"),
            ("field_removed", [name, ..]) => format!("it no longer remembers `{name}`"),
            ("type_changed", [name, from, to, ..]) => {
                format!("`{name}` changed from a `{from}` to a `{to}`")
            }
            ("method_added" | "method_lost", [name, ..]) => {
                format!("the ball got a new method, `{name}`")
            }
            ("method_captures", [method, name, ..]) => format!(
                "`{method}` uses `{name}` from where the ball was made, and that can't carry over"
            ),
            _ => "your change reshaped what it remembers".into(),
        };
        format!("Your sketch started over because {because}.")
    }

    pub fn of(parts: Vec<String>) -> ResetReason {
        let mut parts = parts.into_iter();
        ResetReason {
            kind: parts.next().unwrap_or_else(|| "reshaped".into()),
            args: parts.collect(),
        }
    }

    pub fn reshaped() -> ResetReason {
        ResetReason::of(Vec::new())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn says(parts: &[&str]) -> String {
        ResetReason::of(parts.iter().map(|p| p.to_string()).collect()).says()
    }

    #[test]
    fn a_refresh_says_the_ball_kept_going() {
        assert_eq!(
            Reloaded::Refreshed.says(),
            "Updated: the ball kept going with your new `update`."
        );
    }

    #[test]
    fn each_reason_has_the_sentence_the_contract_gives_it() {
        assert_eq!(
            says(&["binding_gone", "init"]),
            "Your sketch started over because `init` is gone, and the ball's methods came from `init`."
        );
        assert_eq!(
            says(&["field_added", "spin"]),
            "Your sketch started over because you added `spin` to what it remembers."
        );
        assert_eq!(
            says(&["field_removed", "vy"]),
            "Your sketch started over because it no longer remembers `vy`."
        );
        assert_eq!(
            says(&["type_changed", "x", "Number", "String"]),
            "Your sketch started over because `x` changed from a `Number` to a `String`."
        );
        let grew = "Your sketch started over because the ball got a new method, `grow`.";
        assert_eq!(says(&["method_added", "grow"]), grew);
        assert_eq!(says(&["method_lost", "grow"]), grew);
        assert_eq!(
            says(&["method_captures", "update", "speed"]),
            "Your sketch started over because `update` uses `speed` from where the ball was made, and that can't carry over."
        );
    }

    #[test]
    fn what_no_sentence_covers_falls_back() {
        let fallback = "Your sketch started over because your change reshaped what it remembers.";
        assert_eq!(ResetReason::reshaped().says(), fallback);
        assert_eq!(says(&["ambiguous_site", "update"]), fallback);
        assert_eq!(says(&["something_new", "x"]), fallback);
        assert_eq!(says(&["field_added"]), fallback);
        assert_eq!(says(&["type_changed", "x", "Number"]), fallback);
    }
}
