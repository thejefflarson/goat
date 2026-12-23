//! A verdict, and the types of an accepted program's top-level bindings, do not depend on the
//! order of statements that are independent of each other.

#[path = "statement_order/generate.rs"]
mod generate;
#[path = "statement_order/reorder.rs"]
mod reorder;

use goat_checker::hir::{ExprKind, FileId};
use goat_checker::ty;
use goat_checker::{CheckOptions, Checked, GoatError};
use goat_testkit::corpus::files_with;
use goat_testkit::interface::detect::detect;
use goat_testkit::interface::{HostInterface, HostKind};
use reorder::{Order, Program};
use std::collections::{BTreeSet, HashMap};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::str::Chars;

/// Files whose verdict depends on statement order today. A statement that ends in `;` ends the
/// group of functions that may name each other ahead of their definitions.
const KNOWN_FILES: [&str; 1] = ["examples/function_groups.goat"];

/// Generated programs whose verdict depends on statement order today, each because of when a
/// number is decided to be whole (https://github.com/thejefflarson/goat/issues/1405). Remove a
/// program here once its verdict no longer varies.
const KNOWN_PROGRAMS: [&str; 6] = [
    "f = program(r) do\n  g = program(z) do {...r, id: z} done\n  e0 = r.n + 1.5\n  s1 = {...r, id: \"s\"}\n  v0 = g(\"s\")\n  k1 = [r.n, round(1.5)]\n  1\ndone\nf",
    "w = 2\nf = program(x, y) do\n  d0 = sqrt(y)\n  h1 = [x, w]\n  m2 = program() do x / 2 done\n  0\ndone\nprint(f(1, 2.5))",
    "w = 2\nf = program(x, y) do\n  f0 = x / y\n  d1 = sqrt(y)\n  b2 = item([1, 2], y)\n  0\ndone\nprint(f(1, 2))",
    "w = round(2.5)\nf = program(x, y) do\n  a0 = item([1, 2], x)\n  m1 = program() do x / 2 done\n  h2 = [x, w]\n  y\ndone\nprint(f(1, 2))",
    "w = round(2.5)\nf = program(x, y) do\n  b0 = item([1, 2], y)\n  c1 = sqrt(x)\n  i2 = [x, y]\n  [x, y]\ndone\nprint(f(2.5, 1))",
    "w = round(2.5)\nf = program(x, y) do\n  i0 = [x, y]\n  f1 = x / y\n  h2 = [x, w]\n  x\ndone\nprint(0)",
];

/// Together these swap every independent pair of neighbors and reverse what can be reversed.
const WHOLE_BLOCK: [Order; 3] = [
    Order::LatestFirst,
    Order::SwapEvenPairs,
    Order::SwapOddPairs,
];

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Accepted(Vec<String>),
    Refused,
    Panicked,
}

fn types(checked: &Checked, file: FileId) -> Vec<String> {
    let typed = &checked.typed;
    let names = ty::Names::for_messages(&typed.groups);
    let show = |of: &ty::Ty| canonical(&ty::show_exact(of, &names));
    let mut found = Vec::new();
    let mut at = &checked.root;
    while let ExprKind::Let {
        name, value, rest, ..
    } = &at.kind
    {
        if at.span.file == file
            && let Some(of) = typed.node_types.get(&value.id)
        {
            found.push(format!("{name}: {}", show(of)));
        }
        match rest {
            Some(rest) => at = rest,
            None => break,
        }
    }
    found.sort();
    found.push(show(&typed.root_ty));
    found
}

/// `shown` with the fields of every record in label order and its variables named by first
/// appearance: neither order is part of a type.
fn canonical(shown: &str) -> String {
    let mut text = sorted_fields(&mut shown.chars());
    ty::name_variables([&mut text]);
    text
}

/// Reads `chars` through the bracket that closes the one already read, sorting what a brace holds.
fn sorted_fields(chars: &mut Chars) -> String {
    let mut items = vec![String::new()];
    let mut record = false;
    while let Some(c) = chars.next() {
        let item = items.last_mut().expect("never empty");
        match c {
            '{' | '(' | '[' => {
                item.push(c);
                item.push_str(&sorted_fields(chars));
            }
            '}' | ')' | ']' => {
                record = c == '}';
                if record {
                    items.sort_by_key(|item| (item == "…", item.clone()));
                }
                return format!("{}{c}", items.join(", "));
            }
            ',' => items.push(String::new()),
            ' ' if item.is_empty() => {}
            _ => item.push(c),
        }
    }
    assert!(!record);
    items.join(", ")
}

fn verdict(file: FileId, check: impl FnOnce() -> Result<Checked, Vec<GoatError>>) -> Verdict {
    match catch_unwind(AssertUnwindSafe(check)) {
        Ok(Ok(checked)) => Verdict::Accepted(types(&checked, file)),
        Ok(Err(_)) => Verdict::Refused,
        Err(_) => Verdict::Panicked,
    }
}

fn host_of(path: &Path, source: &str) -> HostKind {
    let name = path.file_name().and_then(|n| n.to_str());
    match name {
        Some("document.goat") => HostKind::Document,
        Some("theme.goat") => HostKind::Theme,
        Some("format.goat" | "highlight.goat") => HostKind::Editor,
        _ => detect(source).host().expect("one host").into(),
    }
}

/// The expected verdict of `source`, how many other programs `orders` makes of it, and whether
/// any of them gets another verdict.
fn across_reorderings(
    source: &str,
    orders: impl IntoIterator<Item = Order>,
    verdict_of: impl Fn(&str) -> Verdict,
) -> (Verdict, usize, bool) {
    let program = Program::parse(source);
    let written = program.arranged(Order::AsWritten);
    let expected = verdict_of(source);
    assert_ne!(expected, Verdict::Panicked, "{source}");
    assert_eq!(
        verdict_of(&written),
        expected,
        "rewriting changed the verdict:\n{written}"
    );
    let variants: BTreeSet<String> = orders
        .into_iter()
        .map(|order| program.arranged(order))
        .filter(|variant| *variant != written)
        .collect();
    let mut differs = false;
    for variant in &variants {
        let got = verdict_of(variant);
        assert_ne!(got, Verdict::Panicked, "{variant}");
        if got != expected {
            eprintln!("this order gets {got:?}, not {expected:?}:\n{variant}");
            differs = true;
        }
    }
    (expected, variants.len(), differs)
}

#[test]
fn the_repositorys_programs_do_not_depend_on_statement_order() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let files: Vec<_> = files_with("goat")
        .into_iter()
        .filter(|path| {
            let path = path.canonicalize().expect("exists");
            ["examples", "editor", "bench/workloads"]
                .iter()
                .any(|root| path.starts_with(repo.join(root).canonicalize().expect("exists")))
        })
        .collect();
    let mut hosts: HashMap<&str, HostInterface> = HashMap::new();
    let (mut accepted, mut reorderings, mut varying) = (0, 0, Vec::new());
    for path in &files {
        let source = std::fs::read_to_string(path).expect("readable");
        let kind = host_of(path, &source);
        let host = hosts
            .entry(match kind {
                HostKind::Turtle => "turtle",
                HostKind::Canvas => "canvas",
                HostKind::Editor => "editor",
                HostKind::Theme => "theme",
                HostKind::Document => "document",
            })
            .or_insert_with(|| HostInterface::of(kind));
        let (expected, count, differs) = across_reorderings(&source, WHOLE_BLOCK, |s| {
            verdict(FileId::User, || host.check(s))
        });
        accepted += usize::from(matches!(expected, Verdict::Accepted(_)));
        reorderings += count;
        if differs {
            let name = path
                .canonicalize()
                .expect("exists")
                .strip_prefix(repo.canonicalize().expect("exists"))
                .expect("under the repository")
                .to_path_buf();
            varying.push(name.display().to_string());
        }
    }
    eprintln!(
        "{} programs ({accepted} accepted), {reorderings} reorderings",
        files.len()
    );
    assert!(files.len() > 50 && accepted + 3 > files.len() && reorderings > 50);
    assert_eq!(varying, KNOWN_FILES);
}

#[test]
fn the_prelude_does_not_depend_on_statement_order() {
    let host = HostInterface::of(HostKind::Turtle);
    let (expected, count, differs) = across_reorderings(host.prelude(), WHOLE_BLOCK, |prelude| {
        verdict(FileId::Prelude, || {
            let lowered = goat_checker::lower_prelude(prelude, host.vocab())?;
            let options = CheckOptions {
                prelude: &lowered,
                prune: false,
            };
            goat_checker::check("1", &options, &mut Default::default())
        })
    });
    let Verdict::Accepted(types) = expected else {
        panic!("the prelude does not check");
    };
    assert!(types.len() > 80 && count > 0, "{} types", types.len());
    assert!(!differs);
}

#[test]
fn generated_programs_do_not_depend_on_statement_order() {
    let host = HostInterface::of(HostKind::Turtle);
    let programs = generate::programs();
    let (mut accepted, mut reorderings, mut varying) = (0, 0, BTreeSet::new());
    for source in &programs {
        let orders = sample(Program::parse(source).orders()).map(Order::Nth);
        let (expected, count, differs) =
            across_reorderings(source, orders, |s| verdict(FileId::User, || host.check(s)));
        accepted += usize::from(matches!(expected, Verdict::Accepted(_)));
        reorderings += count;
        if differs {
            varying.insert(source.as_str());
        }
    }
    eprintln!(
        "{} programs ({accepted} accepted), {reorderings} reorderings",
        programs.len()
    );
    assert!(accepted * 4 > programs.len() && reorderings > 4 * programs.len());
    assert_eq!(varying, BTreeSet::from(KNOWN_PROGRAMS));
}

/// At most 24 of `count` orders, spread evenly.
fn sample(count: usize) -> impl Iterator<Item = usize> {
    let taken = count.min(24);
    (0..taken).map(move |i| i * count / taken)
}
