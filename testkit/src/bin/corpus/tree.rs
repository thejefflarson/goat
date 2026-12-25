//! `match`es on list patterns as calculus terms for `differential/tree_driver.ml`, which builds
//! the same term from the proofs' `lmatch`: every match of up to three patterns of up to three
//! items each, with and without an `else`, on a list literal and on a name.
//!
//!     NAMED <TAB> LISTS <TAB> ROWS <TAB> ELSE <TAB> ITEMS <TAB> GROUP <TAB> TERM <TAB> SOURCE
//!
//! `NAMED` is 1 when the scrutinee is a name. `ROWS` is one `ITEMS:REST:RESULT` per arm, where
//! `RESULT` is which of the arm's names it ends in, or -1 when it ends in its number, which
//! `LISTS` says to put in a list.
//! `ELSE` is 1 when there is an `else`, and `ITEMS` is how long the list is.

use goat_testkit::turtle::check_with_prelude;

use crate::chain::{PRELUDE, list_group, terms};

const NAMES: [&str; 4] = ["a", "b", "c", "r"];

const MOST_ITEMS: usize = 3;

const ARM_NUMBER: usize = 100;

const ELSE_NUMBER: usize = 99;

#[derive(Clone, Copy, PartialEq)]
struct Pattern {
    items: usize,
    rest: bool,
}

impl Pattern {
    fn all() -> Vec<Pattern> {
        (0..=MOST_ITEMS)
            .flat_map(|items| [false, true].map(|rest| Pattern { items, rest }))
            .collect()
    }

    fn names(self) -> Vec<&'static str> {
        let mut names = NAMES[..self.items].to_vec();
        names.extend(self.rest.then_some(NAMES[MOST_ITEMS]));
        names
    }

    fn written(self) -> String {
        let mut parts = NAMES[..self.items].to_vec();
        parts.extend(self.rest.then_some("...r"));
        format!("[{}]", parts.join(", "))
    }
}

/// Every sequence of one to three of the patterns.
fn matches() -> Vec<Vec<Pattern>> {
    let mut all: Vec<Vec<Pattern>> = vec![Vec::new()];
    let mut grown = Vec::new();
    for _ in 0..3 {
        all = all
            .iter()
            .flat_map(|rows| {
                Pattern::all()
                    .into_iter()
                    .filter(|p| !rows.contains(p))
                    .map(|p| [rows.as_slice(), &[p]].concat())
            })
            .collect();
        grown.extend(all.iter().cloned());
    }
    grown
}

/// What every arm of one program answers, so that the arms agree on a type.
#[derive(Clone, Copy)]
enum Answer {
    /// The arm's last leading item, or its number.
    Item,
    /// The arm's first item, so that one run apart reads no further.
    First,
    /// The arm's rest, or its number in a list.
    List,
}

impl Answer {
    /// The arm's body, and which of its names that is, -1 for its number.
    fn body(self, pattern: Pattern, number: usize) -> (String, isize) {
        let at = match self {
            Answer::Item => pattern.items.checked_sub(1),
            Answer::First => (pattern.items > 0).then_some(0),
            Answer::List => pattern.rest.then_some(pattern.items),
        };
        match (at, self) {
            (Some(at), _) => (pattern.names()[at].to_string(), at as isize),
            (None, Answer::Item | Answer::First) => (number.to_string(), -1),
            (None, Answer::List) => (format!("[{number}]"), -1),
        }
    }
}

fn line(
    group: &std::sync::Arc<goat_checker::ty::Group>,
    rows: &[Pattern],
    answer: Answer,
    otherwise: bool,
    named: bool,
) -> Option<String> {
    let mut arms = String::new();
    let mut shapes = Vec::new();
    for (i, &pattern) in rows.iter().enumerate() {
        let (body, result) = answer.body(pattern, ARM_NUMBER + i);
        arms.push_str(&format!(" {} then {body}", pattern.written()));
        shapes.push(format!(
            "{}:{}:{result}",
            pattern.items,
            u8::from(pattern.rest)
        ));
    }
    if otherwise {
        let number = Pattern {
            items: 0,
            rest: false,
        };
        arms.push_str(&format!(" else {}", answer.body(number, ELSE_NUMBER).0));
    }
    let items = MOST_ITEMS + 1;
    let list: Vec<String> = (1..=items).map(|i| i.to_string()).collect();
    let list = format!("[{}]", list.join(", "));
    let source = match named {
        true => format!("xs = {list}\nmatch xs do{arms} done"),
        false => format!("match {list} do{arms} done"),
    };
    let checked = check_with_prelude(PRELUDE, &source).ok()?;
    let (group, term) = terms(group, &checked);
    let lists = u8::from(matches!(answer, Answer::List));
    Some(format!(
        "{}\t{lists}\t{}\t{}\t{items}\t{group}\t{term}\t{}",
        u8::from(named),
        shapes.join(","),
        u8::from(otherwise),
        source.replace('\n', "\\n")
    ))
}

pub fn write() {
    let group = list_group();
    for rows in matches() {
        for answer in [Answer::Item, Answer::First, Answer::List] {
            for otherwise in [false, true] {
                for named in [false, true] {
                    if let Some(line) = line(&group, &rows, answer, otherwise, named) {
                        println!("{line}");
                    }
                }
            }
        }
    }
}
