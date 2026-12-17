//! Generates `Rule`, one variant per rule of `grammar/goat.peg`, in the order
//! the grammar defines them (which is the order of `RuleId`).

use std::fmt::Write as _;
use std::{env, fs, path::Path};

fn camel(name: &str) -> String {
    name.split('_')
        .filter(|word| !word.is_empty())
        .map(|word| {
            let (head, tail) = word.split_at(1);
            head.to_uppercase() + tail
        })
        .collect()
}

fn main() {
    let grammar = Path::new("../grammar/goat.peg");
    println!("cargo:rerun-if-changed={}", grammar.display());
    let text = fs::read_to_string(grammar).expect("grammar/goat.peg is readable");

    let names: Vec<&str> = text
        .lines()
        .filter_map(|line| {
            let (name, _) = line.split_once(" <-")?;
            name.chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
                .then_some(name)
        })
        .collect();

    let variants: Vec<String> = names.iter().map(|name| camel(name)).collect();
    for (i, variant) in variants.iter().enumerate() {
        assert!(
            !variants[..i].contains(variant),
            "two grammar rules both name the variant `{variant}`"
        );
    }

    let mut out =
        String::from("#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]\npub enum Rule {\n");
    for variant in &variants {
        writeln!(out, "    {variant},").unwrap();
    }
    out.push_str("}\n\nimpl Rule {\n    pub const ALL: &'static [Rule] = &[\n");
    for variant in &variants {
        writeln!(out, "        Rule::{variant},").unwrap();
    }
    out.push_str("    ];\n\n    /// The rule's name in `grammar/goat.peg`.\n    pub fn name(self) -> &'static str {\n        match self {\n");
    for (variant, name) in variants.iter().zip(&names) {
        writeln!(out, "            Rule::{variant} => \"{name}\",").unwrap();
    }
    out.push_str("        }\n    }\n}\n");

    let dest = Path::new(&env::var("OUT_DIR").expect("cargo sets OUT_DIR")).join("rule.rs");
    fs::write(dest, out).expect("OUT_DIR is writable");
}
