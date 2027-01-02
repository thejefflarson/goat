//! Where a function nothing names stands in a block changes no verdict (ADR 0003).

use goat_testkit::{accepted, type_or_error};

const PRELUDE: &str = "tag List = Empty | Link(_, List)\n\
                       print = program(x) do done\n\
                       length = program(xs) do 0 done";

const UNRELATED: &str = "apart = program() do 9 done";

const LINES: [&str; 13] = [
    "x = b()",
    "b();",
    "y = x",
    "x = 1",
    "x = x + 1",
    "m = 5",
    "b = program() do m done",
    "b = program() do 2 done",
    "x = program() do 3 done",
    "print(x);",
    "{n} = {n: x}",
    "xs = [x]",
    "[q] = xs",
];

fn programs() -> impl Iterator<Item = Vec<&'static str>> {
    let pairs = LINES.into_iter().flat_map(|a| LINES.map(|b| (a, b)));
    pairs.flat_map(|(a, b)| LINES.map(|c| vec![a, b, c]))
}

fn verdict(lines: &[&str], nested: bool) -> Result<String, String> {
    let block = format!("{}  0", lines.join("  "));
    let source = match nested {
        true => format!("wrap = program() do {block} done  wrap()"),
        false => block,
    };
    type_or_error(PRELUDE, &source)
}

#[test]
fn moving_an_unrelated_function_changes_no_verdict() {
    accepted(PRELUDE, UNRELATED);
    let (mut checked, mut passed, mut varying) = (0, 0, Vec::new());
    for (at, lines) in programs().enumerate() {
        let nested = at % 2 == 1;
        let expected = verdict(&lines, nested);
        for gap in 0..=lines.len() {
            let mut moved = lines.clone();
            moved.insert(gap, UNRELATED);
            let got = verdict(&moved, nested);
            if got != expected {
                varying.push((moved, got, expected.clone()));
            }
        }
        checked += 1;
        passed += usize::from(expected.is_ok());
    }
    assert!(passed * 10 > checked, "{passed} of {checked} accepted");
    assert_eq!(varying, []);
}
