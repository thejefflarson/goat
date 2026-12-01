//! A timing harness: the checker's `unify_ty` against the arena unifier, with
//! the cost of converting `Ty` into the arena counted on the arena side.
//!
//! Run by hand, on a quiet machine:
//! `cargo test --release -p goat_unify --test bench -- --ignored --nocapture`

use goat_checker::infer::UnifyHarness;
use goat_checker::ty::{PLAIN, Row, Ty};
use goat_unify::{Base, Label, NodeId, Sort, Store};
use std::collections::HashMap;
use std::hint::black_box;
use std::sync::Arc;
use std::time::{Duration, Instant};

type Pair = (Ty, Ty);

/// Converts checker types into one store, keeping variable and label numbering
/// stable across pairs. A shared `Arc` field converts once, so a DAG stays one.
struct Converter {
    store: Store,
    vars: HashMap<u32, NodeId>,
    labels: HashMap<String, u32>,
    shared: HashMap<*const Ty, NodeId>,
}

impl Converter {
    fn new() -> Converter {
        Converter {
            store: Store::new(),
            vars: HashMap::new(),
            labels: HashMap::new(),
            shared: HashMap::new(),
        }
    }

    fn var(&mut self, id: u32) -> NodeId {
        let store = &mut self.store;
        *self
            .vars
            .entry(id)
            .or_insert_with(|| store.fresh_var(Sort::Any))
    }

    fn label(&mut self, name: &str) -> Label {
        if let Some(&id) = self.labels.get(name) {
            return Label(id);
        }
        let id = self.labels.len() as u32;
        self.labels.insert(name.to_string(), id);
        Label(id)
    }

    fn ty(&mut self, ty: &Ty) -> NodeId {
        match ty {
            Ty::Var(v) => self.var(*v),
            Ty::Int => self.store.base(Base::Int),
            Ty::Float => self.store.base(Base::Float),
            Ty::Str | Ty::Unit => self.store.base(Base::Str),
            Ty::Bool => self.store.base(Base::Bool),
            Ty::Func(args, ret) => {
                let mut out = self.shared_ty(ret);
                for arg in args.iter().rev() {
                    let arg = self.ty(arg);
                    out = self.store.fun(arg, out);
                }
                out
            }
            Ty::Record(row) => {
                let row = self.row(row);
                self.store.record(row)
            }
            Ty::Variant(_) | Ty::Rec(..) => unreachable!("the harness builds neither"),
        }
    }

    fn shared_ty(&mut self, ty: &Arc<Ty>) -> NodeId {
        if Arc::strong_count(ty) == 1 {
            return self.ty(ty);
        }
        let key = Arc::as_ptr(ty);
        if let Some(&id) = self.shared.get(&key) {
            return id;
        }
        let id = self.ty(ty);
        self.shared.insert(key, id);
        id
    }

    fn row(&mut self, row: &Row) -> NodeId {
        match row {
            Row::Empty => self.store.row_empty(),
            Row::Var(v) => self.var(*v),
            Row::Extend {
                label, field, rest, ..
            } => {
                let label = self.label(label);
                let field = self.shared_ty(field);
                let rest = self.row(rest);
                self.store.row_field(label, field, rest)
            }
            Row::Maybe { .. } => unreachable!("the harness builds no maybe-fields"),
        }
    }
}

fn run_arena(pairs: &[Pair]) -> usize {
    let mut conv = Converter::new();
    let mut failures = 0;
    for (a, b) in pairs {
        let (a, b) = (conv.ty(a), conv.ty(b));
        if conv.store.unify(a, b).is_err() {
            failures += 1;
        }
    }
    black_box(failures)
}

fn convert_only(pairs: &[Pair]) -> usize {
    let mut conv = Converter::new();
    for (a, b) in pairs {
        black_box(conv.ty(a));
        black_box(conv.ty(b));
    }
    0
}

fn run_checker(pairs: &[Pair], first_free: u32) -> usize {
    let mut harness = UnifyHarness::new(first_free);
    for (a, b) in pairs {
        harness.unify(a, b);
    }
    black_box(harness.error_count())
}

/// Median nanoseconds per call of `f`, over batches sized to last about 2 ms.
fn median_ns(mut f: impl FnMut() -> usize) -> f64 {
    let probe = Instant::now();
    black_box(f());
    let once = probe.elapsed().max(Duration::from_nanos(1));
    let batch = (Duration::from_millis(2).as_nanos() / once.as_nanos()).clamp(1, 100_000) as u32;
    let samples = if once > Duration::from_millis(200) {
        5
    } else {
        21
    };
    let mut times: Vec<f64> = (0..samples)
        .map(|_| {
            let start = Instant::now();
            for _ in 0..batch {
                black_box(f());
            }
            start.elapsed().as_nanos() as f64 / f64::from(batch)
        })
        .collect();
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

fn row_of(fields: impl IntoIterator<Item = (String, Ty)>, tail: Row) -> Row {
    let fields: Vec<_> = fields.into_iter().collect();
    fields
        .into_iter()
        .rev()
        .fold(tail, |rest, (label, field)| Row::Extend {
            label,
            field: Arc::new(field),
            method: Arc::new(PLAIN),
            at: Default::default(),
            rest: Arc::new(rest),
        })
}

fn record(fields: impl IntoIterator<Item = (String, Ty)>, tail: Row) -> Ty {
    Ty::Record(row_of(fields, tail))
}

fn func(args: Vec<Ty>, ret: Ty) -> Ty {
    Ty::Func(args, Arc::new(ret))
}

fn small_pairs() -> Vec<Pair> {
    vec![
        (Ty::Int, Ty::Int),
        (Ty::Var(1), Ty::Float),
        (
            func(vec![Ty::Int, Ty::Var(2)], Ty::Var(3)),
            func(vec![Ty::Var(4), Ty::Str], Ty::Bool),
        ),
        (
            record([("x".into(), Ty::Int), ("y".into(), Ty::Float)], Row::Empty),
            record(
                [("x".into(), Ty::Var(5)), ("y".into(), Ty::Var(6))],
                Row::Empty,
            ),
        ),
        (
            record([("x".into(), Ty::Int)], Row::Var(7)),
            record(
                [("x".into(), Ty::Var(8)), ("z".into(), Ty::Bool)],
                Row::Empty,
            ),
        ),
    ]
}

fn field_name(i: usize) -> String {
    format!("f{i}")
}

fn wide_same_order(n: usize) -> Vec<Pair> {
    let a = record(
        (0..n).map(|i| (field_name(i), if i % 2 == 0 { Ty::Int } else { Ty::Str })),
        Row::Empty,
    );
    let b = record(
        (0..n).map(|i| (field_name(i), Ty::Var(i as u32))),
        Row::Empty,
    );
    vec![(a, b)]
}

fn wide_reversed(n: usize) -> Vec<Pair> {
    let a = record((0..n).map(|i| (field_name(i), Ty::Int)), Row::Empty);
    let b = record(
        (0..n).rev().map(|i| (field_name(i), Ty::Var(i as u32))),
        Row::Empty,
    );
    vec![(a, b)]
}

fn wide_open_prefix(n: usize) -> Vec<Pair> {
    let a = record((0..n).map(|i| (field_name(i), Ty::Int)), Row::Empty);
    let b = record(
        (0..n / 2).map(|i| (field_name(i), Ty::Var(i as u32))),
        Row::Var(n as u32),
    );
    vec![(a, b)]
}

/// `a0 ~ a1`, `a1 ~ a2`, ... then `a0 ~ Int`.
fn var_chain(n: usize) -> Vec<Pair> {
    let mut pairs: Vec<Pair> = (0..n)
        .map(|i| (Ty::Var(i as u32), Ty::Var(i as u32 + 1)))
        .collect();
    pairs.push((Ty::Var(0), Ty::Int));
    pairs
}

/// The chain, then every variable in it unified with `Int`: each one resolves
/// through the whole chain unless the unifier shortens it.
fn var_chain_then_queries(n: usize) -> Vec<Pair> {
    let mut pairs = var_chain(n);
    pairs.extend((0..=n).map(|i| (Ty::Var(i as u32), Ty::Int)));
    pairs
}

/// The unifications behind `a{i+1} = {w: a{i}, v: i}`: each binding's type
/// wraps the one before it.
fn nested_bindings(n: usize) -> Vec<Pair> {
    (0..n)
        .map(|i| {
            let wrapper = record(
                [
                    ("w".into(), Ty::Var(i as u32)),
                    ("v".into(), Ty::Var((n + i) as u32)),
                ],
                Row::Empty,
            );
            (Ty::Var(i as u32 + 1), wrapper)
        })
        .collect()
}

/// `count` functions that each call the next, the last the first: each
/// function's type is bound to an arrow through the next function's.
fn cyclic_functions(n: usize) -> Vec<Pair> {
    let f = |i: usize| Ty::Var((i % n) as u32);
    let x = |i: usize| Ty::Var((n + i) as u32);
    let r = |i: usize| Ty::Var((2 * n + i) as u32);
    (0..n)
        .flat_map(|i| {
            [
                (f(i), func(vec![x(i)], r(i))),
                (f(i + 1), func(vec![x(i)], r(i))),
            ]
        })
        .collect()
}

/// Each function calls three others, spread across the group.
fn dense_group(n: usize) -> Vec<Pair> {
    let f = |i: usize| Ty::Var((i % n) as u32);
    let x = |i: usize| Ty::Var((n + i) as u32);
    let r = |i: usize| Ty::Var((2 * n + i) as u32);
    (0..n)
        .flat_map(|i| {
            let mut pairs = vec![(f(i), func(vec![x(i)], r(i)))];
            pairs.extend([1, 7, 13].map(|step| (f(i + step), func(vec![x(i)], r(i)))));
            pairs
        })
        .collect()
}

/// A chain of sums: `a{i+1} = a{i} + a{i}` unifies the same variable with two
/// operands and a result.
fn sum_chain(n: usize) -> Vec<Pair> {
    (0..n)
        .flat_map(|i| {
            let (a, b) = (Ty::Var(i as u32), Ty::Var(i as u32 + 1));
            [(a.clone(), b.clone()), (a, b)]
        })
        .chain([(Ty::Var(n as u32), Ty::Int)])
        .collect()
}

fn max_var(ty: &Ty) -> u32 {
    fn in_row(row: &Row) -> u32 {
        match row {
            Row::Var(v) => *v,
            Row::Extend { field, rest, .. } => max_var(field).max(in_row(rest)),
            _ => 0,
        }
    }
    match ty {
        Ty::Var(v) => *v,
        Ty::Func(args, ret) => args
            .iter()
            .map(max_var)
            .max()
            .unwrap_or(0)
            .max(max_var(ret)),
        Ty::Record(r) | Ty::Variant(r) => in_row(r),
        _ => 0,
    }
}

/// A type whose DAG is `depth` records deep and `depth` nodes wide, each level
/// holding the one below in both of its fields, so its tree is `2^depth`.
fn shared_dag(depth: usize) -> Ty {
    let mut ty = Arc::new(Ty::Int);
    for _ in 0..depth {
        let row = Row::Extend {
            label: "l".into(),
            field: ty.clone(),
            method: Arc::new(PLAIN),
            at: Default::default(),
            rest: Arc::new(Row::Extend {
                label: "r".into(),
                field: ty,
                method: Arc::new(PLAIN),
                at: Default::default(),
                rest: Arc::new(Row::Empty),
            }),
        };
        ty = Arc::new(Ty::Record(row));
    }
    (*ty).clone()
}

struct Case {
    name: String,
    pairs: Vec<Pair>,
}

fn case(name: impl Into<String>, pairs: Vec<Pair>) -> Case {
    Case {
        name: name.into(),
        pairs,
    }
}

fn show(ns: f64) -> String {
    if ns >= 1e6 {
        format!("{:.2} ms", ns / 1e6)
    } else if ns >= 1e3 {
        format!("{:.1} us", ns / 1e3)
    } else {
        format!("{ns:.0} ns")
    }
}

fn report(cases: Vec<Case>) {
    println!(
        "| shape | errors (checker / arena) | checker | arena + convert | convert only | arena / checker |\n|---|---|---|---|---|---|"
    );
    for Case { name, pairs } in cases {
        let first_free = pairs
            .iter()
            .flat_map(|(a, b)| [max_var(a), max_var(b)])
            .max()
            .unwrap_or(0)
            + 1;
        let checker_errors = run_checker(&pairs, first_free);
        let arena_failures = run_arena(&pairs);
        let checker = median_ns(|| run_checker(&pairs, first_free));
        let arena = median_ns(|| run_arena(&pairs));
        let convert = median_ns(|| convert_only(&pairs));
        println!(
            "| {name} | {checker_errors} / {arena_failures} | {} | {} | {} | {:.2}x |",
            show(checker),
            show(arena),
            show(convert),
            arena / checker
        );
    }
}

#[test]
#[ignore = "a timing harness, run by hand"]
fn unifier_timings() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let mut cases = vec![case("small types (5 pairs)", small_pairs())];
            cases.push(case(
                "wide record, 1000 fields, same order",
                wide_same_order(1000),
            ));
            cases.push(case(
                "wide record, 1000 fields, reversed",
                wide_reversed(1000),
            ));
            cases.push(case(
                "wide record, closed vs open half",
                wide_open_prefix(1000),
            ));
            for n in [100, 1000, 10_000] {
                cases.push(case(format!("variable chain, {n}"), var_chain(n)));
            }
            cases.push(case(
                "variable chain 1000, then 1000 queries",
                var_chain_then_queries(1000),
            ));
            cases.push(case("scale: nested bindings, 100", nested_bindings(100)));
            cases.push(case("scale: cyclic functions, 200", cyclic_functions(200)));
            cases.push(case("scale: dense group, 200", dense_group(200)));
            cases.push(case("scale: sum chain, 1000", sum_chain(1000)));
            report(cases);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "a timing harness, run by hand"]
fn shared_dag_timings() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let cases = [4, 8, 12, 16, 20, 24]
                .map(|depth| {
                    case(
                        format!("shared DAG, depth {depth}"),
                        vec![(shared_dag(depth), shared_dag(depth))],
                    )
                })
                .into();
            report(cases);
        })
        .unwrap()
        .join()
        .unwrap();
}

/// The two unifiers agree on whether each shape unifies, so the timings
/// compare like with like.
#[test]
fn both_unifiers_agree_on_every_shape() {
    let shapes = [
        small_pairs(),
        wide_same_order(20),
        wide_reversed(20),
        wide_open_prefix(20),
        var_chain_then_queries(20),
        nested_bindings(10),
        cyclic_functions(10),
        dense_group(20),
        sum_chain(20),
        vec![(shared_dag(5), shared_dag(5))],
        vec![(Ty::Int, Ty::Str)],
    ];
    for pairs in shapes {
        let first_free = pairs
            .iter()
            .flat_map(|(a, b)| [max_var(a), max_var(b)])
            .max()
            .unwrap_or(0)
            + 1;
        let checker_failed = run_checker(&pairs, first_free) > 0;
        let arena_failed = run_arena(&pairs) > 0;
        assert_eq!(checker_failed, arena_failed);
    }
}
