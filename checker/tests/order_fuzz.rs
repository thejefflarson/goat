//! The verdict and the type of a function whose statements spread onto open
//! records and join them do not depend on the order of those statements (#667).
//! A presence that becomes free at a generalizing binding is decided there
//! (ADR 0033, 2026-12-11 amendment): all present when their equations hold
//! together, else all absent.

use goat_testkit::assert_no_goat_bug;
use goat_testkit::turtle::check_with_prelude;
use goat_unify::types::ty::{Row, Ty, TypeVar};
use std::collections::BTreeMap;

/// The verdict: the root type with its variables numbered by first appearance
/// and each row's fields sorted by label, or a refusal.
fn verdict(source: &str) -> Result<String, ()> {
    let result = check_with_prelude("", source);
    assert_no_goat_bug(source, &result);
    match result {
        Ok(checked) => Ok(Canon::default().ty(&checked.typed.root_ty)),
        Err(_) => Err(()),
    }
}

#[derive(Default)]
struct Canon {
    names: BTreeMap<TypeVar, usize>,
}

impl Canon {
    fn var(&mut self, var: TypeVar) -> String {
        let next = self.names.len();
        format!("v{}", self.names.entry(var).or_insert(next))
    }

    fn ty(&mut self, ty: &Ty) -> String {
        match ty {
            Ty::Var(var) => self.var(*var),
            Ty::Func(args, ret) => {
                let args: Vec<String> = args.iter().map(|a| self.ty(a)).collect();
                format!("({}) -> {}", args.join(", "), self.ty(ret))
            }
            Ty::Record(row) => format!("{{{}}}", self.row(row)),
            Ty::Variant(row) => format!("<{}>", self.row(row)),
            Ty::Rec(var, body) => format!("rec {} {}", self.var(*var), self.ty(body)),
            other => format!("{other:?}"),
        }
    }

    fn row(&mut self, row: &Row) -> String {
        let mut entries: Vec<(String, Option<TypeVar>, Ty)> = Vec::new();
        let mut at = row;
        let tail = loop {
            match at {
                Row::Empty => break String::new(),
                Row::Var(var) => break format!(" | {}", self.var(*var)),
                Row::Extend {
                    label, field, rest, ..
                } => {
                    entries.push((label.clone(), None, (**field).clone()));
                    at = rest;
                }
                Row::Maybe {
                    label,
                    pres,
                    field,
                    rest,
                    ..
                } => {
                    entries.push((label.clone(), Some(*pres), (**field).clone()));
                    at = rest;
                }
            }
        };
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let fields: Vec<String> = entries
            .iter()
            .map(|(label, pres, field)| match pres {
                Some(pres) => format!("{label}^{}: {}", self.var(*pres), self.ty(field)),
                None => format!("{label}: {}", self.ty(field)),
            })
            .collect();
        format!("{}{tail}", fields.join(", "))
    }
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![Vec::new()];
    }
    let mut all = Vec::new();
    for rest in permutations(n - 1) {
        for at in 0..=rest.len() {
            let mut one = rest.clone();
            one.insert(at, n - 1);
            all.push(one);
        }
    }
    all
}

/// `head`, `statements` in `order` joined by `sep`, then `tail`.
fn arranged(head: &str, statements: &[String], order: &[usize], sep: &str, tail: &str) -> String {
    let body: Vec<&str> = order.iter().map(|&i| statements[i].as_str()).collect();
    format!("{head}{}{tail}", body.join(sep))
}

/// The first verdict over every order of `statements`, and the first source
/// whose verdict or type differs from it.
fn across_orders(
    head: &str,
    statements: &[String],
    sep: &str,
    tail: &str,
) -> (Result<String, ()>, Option<String>) {
    let orders = permutations(statements.len());
    let first = verdict(&arranged(head, statements, &orders[0], sep, tail));
    let varying = orders[1..]
        .iter()
        .map(|order| arranged(head, statements, order, sep, tail))
        .find(|source| verdict(source) != first);
    (first, varying)
}

/// One verdict and one type over every order of `statements`.
fn in_sep_order(head: &str, statements: &[String], sep: &str, tail: &str) -> Result<String, ()> {
    let (first, varying) = across_orders(head, statements, sep, tail);
    assert_eq!(varying, None);
    first
}

fn in_every_order(head: &str, statements: &[String], tail: &str) -> Result<String, ()> {
    in_sep_order(head, statements, "\n ", &format!("\n{tail}"))
}

fn lines(statements: &[&str]) -> Vec<String> {
    statements.iter().map(|s| s.to_string()).collect()
}

#[test]
fn four_spreads_that_cannot_all_hold_are_decided_the_same_in_every_order() {
    let statements = lines(&[
        "t1 = {...a, l: {l: x}}",
        "t2 = {...b, l: x}",
        "t3 = {...p, l: a}",
        "t4 = {...p, l: b}",
    ]);
    let head = "f = program(r) do\n p = r.p\n a = r.a\n b = r.b\n x = r.x\n ";
    let ty = in_every_order(head, &statements, " x\ndone\nf").expect("every order is accepted");
    assert!(!ty.is_empty());
}

#[test]
fn a_second_family_with_the_same_shape() {
    let statements = lines(&[
        "t1 = {...q, l: {l: x}}",
        "t2 = {...p, l: c}",
        "t3 = {...q, l: c}",
        "t4 = {...p, l: x}",
    ]);
    let head = "f = program(p, q, c, x) do\n ";
    assert!(in_every_order(head, &statements, " x\ndone\nf").is_ok());
}

#[test]
fn the_form_without_a_binding_per_spread_is_decided_alike() {
    let statements = lines(&[
        "g1: {...a, l: {l: x}}",
        "g2: {...b, l: x}",
        "g3: {...p, l: a}",
        "g4: {...p, l: b}",
    ]);
    let head = "f = program(r) do\n p = r.p\n a = r.a\n b = r.b\n x = r.x\n t = {";
    assert!(in_sep_order(head, &statements, ", ", "}\n x\ndone\nf").is_ok());
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % n
    }
}

const BASES: [&str; 4] = ["p", "q", "a", "b"];
const VALUES: [&str; 11] = [
    "x", "x", "y", "{l: x}", "{l: y}", "{l: a}", "a", "b", "p", "q", "1",
];

fn random_statement(rng: &mut Lcg, at: usize) -> String {
    if rng.below(6) == 0 {
        let base = BASES[rng.below(BASES.len())];
        format!("r{at} = {base}.l")
    } else if rng.below(5) == 0 {
        let one = rng.below(BASES.len());
        let other = (one + 1 + rng.below(BASES.len() - 1)) % BASES.len();
        format!(
            "j{at} = if true then {} else {} done",
            BASES[one], BASES[other]
        )
    } else {
        let label = ["l", "l", "l", "m"][rng.below(4)];
        let base = BASES[rng.below(BASES.len())];
        let value = VALUES[rng.below(VALUES.len())];
        format!("t{at} = {{...{base}, {label}: {value}}}")
    }
}

fn random_spread(rng: &mut Lcg, at: usize) -> String {
    const BASES: [&str; 3] = ["p", "q", "a"];
    const VALUES: [&str; 8] = ["x", "{l: x}", "p", "q", "a", "{l: p}", "{l: a}", "{l: q}"];
    let base = BASES[rng.below(BASES.len())];
    let value = VALUES[rng.below(VALUES.len())];
    format!("t{at} = {{...{base}, l: {value}}}")
}

/// 400 groups of four statements, each in all 24 orders, counted as accepted,
/// refused and varying in verdict or type.
fn fuzz(seed: u64, statement: fn(&mut Lcg, usize) -> String) -> (usize, usize, usize) {
    let seed = std::env::var("FUZZ_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(seed);
    let mut rng = Lcg(seed);
    let head = "f = program(p, q, a, b, x, y) do\n ";
    let (mut accepted, mut refused, mut varying) = (0, 0, 0);
    for _ in 0..400 {
        let statements: Vec<String> = (0..4).map(|at| statement(&mut rng, at)).collect();
        let (first, varied) = across_orders(head, &statements, "\n ", "\n x\ndone\nf");
        match first {
            Ok(_) => accepted += 1,
            Err(_) => refused += 1,
        }
        if let Some(source) = varied {
            varying += 1;
            eprintln!("varies:\n{source}");
        }
    }
    eprintln!("{accepted} groups accepted, {refused} refused, {varying} vary");
    (accepted, refused, varying)
}

#[test]
fn random_groups_do_not_vary_with_the_order_of_their_statements() {
    let (accepted, refused, varying) = fuzz(0x9e3779b97f4a7c15, random_statement);
    assert!(accepted > 20 && refused > 10);
    assert_eq!(varying, 0);
}

#[test]
fn random_spreads_of_one_label_do_not_vary_with_their_order() {
    let (accepted, refused, varying) = fuzz(0x1234_5678_9abc_def1, random_spread);
    assert!(accepted > 20, "{refused} refused");
    assert_eq!(varying, 0);
}
