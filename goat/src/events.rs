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

    pub fn value(&self) -> EventValue {
        let payload = match self {
            Event::Tick(dt) => Payload::Float(*dt),
            Event::KeyDown(key) | Event::KeyUp(key) => Payload::Text(key.clone()),
            Event::PointerMove { x, y }
            | Event::PointerDown { x, y }
            | Event::PointerUp { x, y } => Payload::Point(*x, *y),
        };
        EventValue::new(self.tag(), payload)
    }
}

/// An event as data, whatever vocabulary names it: the tag of the
/// `goat_event_<Tag>` constructor the program exports for it, and the values
/// that constructor takes. Each runtime turns one into a guest value.
#[derive(Clone, Debug, PartialEq)]
pub struct EventValue {
    pub tag: &'static str,
    pub payload: Payload,
}

/// The arguments of an event's constructor.
#[derive(Clone, Debug, PartialEq)]
pub enum Payload {
    Float(f64),
    Text(String),
    Point(f64, f64),
    TextInt(String, i64),
    IntPair(i64, i64),
    /// A record's leaves in field order, for a payload none of the above fits.
    Leaves(Vec<Leaf>),
}

/// One scalar or string of an event's payload.
#[derive(Clone, Debug, PartialEq)]
pub enum Leaf {
    Int(i64),
    Float(f64),
    Text(String),
}

impl EventValue {
    pub fn new(tag: &'static str, payload: Payload) -> EventValue {
        EventValue { tag, payload }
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
            ("tasks_running", _) => "it had tasks running, and they can't carry over".into(),
            ("still_running", _) => "the old one was still busy and couldn't be updated".into(),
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
    fn an_event_becomes_its_tag_and_constructor_arguments() {
        assert_eq!(
            Event::Tick(16.0).value(),
            EventValue::new("Tick", Payload::Float(16.0))
        );
        assert_eq!(
            Event::KeyUp("a".into()).value(),
            EventValue::new("KeyUp", Payload::Text("a".into()))
        );
        assert_eq!(
            Event::PointerDown { x: 1.0, y: 2.0 }.value(),
            EventValue::new("PointerDown", Payload::Point(1.0, 2.0))
        );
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
    fn a_reload_with_tasks_running_says_they_cannot_carry_over() {
        assert_eq!(
            says(&["tasks_running"]),
            "Your sketch started over because it had tasks running, and they can't carry over."
        );
    }

    #[test]
    fn a_reload_of_a_busy_program_says_it_could_not_be_updated() {
        assert_eq!(
            says(&["still_running"]),
            "Your sketch started over because the old one was still busy and couldn't be updated."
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
