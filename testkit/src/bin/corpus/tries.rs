//! The programs that hold a `?`, each as the term before the checker's rewrite and the term
//! after it. The first line gives the option's group and tags, then the result's. `differential/tries_driver.ml` runs the proofs' `untry` on the first and
//! compares it with the second.
//!
//!     W <TAB> (wrap GROUP FAILURE SUCCESS) <TAB> (wrap GROUP FAILURE SUCCESS)
//!     PRE <TAB> POST <TAB> SOURCE

use goat_checker::export::{Core, GroupDecl, Reader};
use goat_checker::hir::walk::for_each_node;
use goat_checker::hir::{Expr, ExprKind};
use goat_checker::ty::Group;
use goat_testkit::turtle::{self, check_with_prelude, lower_with_prelude};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;
use std::sync::Arc;

const PRELUDE: &str = "tag Option = None | Some(_)\ntag Result = Ok(_) | Err(_)\n";

/// One program for each place the grammar lets a `?` stand. Every one is compared.
const POSITIONS: &[&str] = &[
    "f = program(o) do Some(o? + 1) done\nf(Some(2))",
    "f = program(r) do Ok(r?) done\nx = f(Ok(1))",
    // Arguments, a callee and a chain of postfixes.
    "g = program(x) do x done\nf = program(a) do Some(g(a?)) done\nf(Some(1))",
    "f = program(g) do Some(g?(1)) done\nf(Some(program(n) do n done))",
    "f = program(r) do Some(r.next?.value? + 1) done\nf({next: Some({value: Some(1)})})",
    "f = program(g) do Some(g(1)?.x) done\nf(program(n) do Some({x: n}) done)",
    "f = program(a) do Some(a??) done\nf(Some(Some(1)))",
    // Operands, several in one statement, and what runs before a mark.
    "f = program(a, b) do Some(a? - b?) done\nf(Some(2), Some(1))",
    "g = program(x) do x done\nf = program(a) do Some(g(1) + a? + g(2)) done\nf(Some(1))",
    "f = program(a) do Some(-a?) done\nf(Some(1))",
    // Records, spreads, tags and lists.
    "f = program(a, b) do Some({x: a?, y: b?}) done\nf(Some(1), Some(2))",
    "g = program(x) do x done\nf = program(a) do Some({x: g(1), y: a?}) done\nf(Some(1))",
    "f = program(a) do Some({...{x: 1}, x: a?}) done\nf(Some(2))",
    "f = program(a) do Some(Some(a?)) done\nf(Some(2))",
    // Bindings.
    "f = program(a) do x = a?\nSome(x) done\nf(Some(1))",
    "f = program(a, b) do x = a?; y = b?; Some(x + y) done\nf(Some(1), Some(2))",
    "f = program(a) do x = 1\ny = x + a?\nSome(y) done\nf(Some(1))",
    // Conditions, branches and the rest after them.
    "f = program(a) do if a? then Some(1) else Some(2) done done\nf(Some(true))",
    "f = program(a, c) do x = if c then a? else 0 done\nSome(x) done\nf(Some(1), true)",
    "f = program(a, c) do Some(1 + if c then a? else 0 done) done\nf(Some(1), true)",
    "f = program(a, b) do Some(a and b?) done\nf(true, Some(false))",
    "f = program(a, b) do Some(a? or b?) done\nf(Some(true), Some(false))",
    "f = program(a) do Some(not a?) done\nf(Some(true))",
    "f = program(a) do match a? do Some(v) then Some(v) else None done done\nf(Some(Some(1)))",
    "f = program(a, b) do x = match a do Some(v) then b? + v else 0 done\nSome(x) done\n\
     f(Some(1), Some(2))",
    "f = program(a, b) do match a do Some(v) then Some(v + b?) else None done done\n\
     f(Some(1), Some(2))",
    // Functions inside functions.
    "f = program(a) do g = program(b) do Some(b? + 1) done\nSome(g(a)? + 1) done\nf(Some(1))",
    "f = program(a) do g = program(b) do Ok(b?) done\nSome(a? + 1) done\nf(Some(1))",
    "f = program(o) do g = program(n) do if n < 1 then Some(o?) else g(n - 1) done done\n\
     g(2) done\nf(Some(0))",
];

/// Whether `expr` holds a `?` of the function it is in.
fn holds(expr: &Expr) -> bool {
    let mut found = false;
    for_each_node(expr, &mut |e| found |= matches!(e.kind, ExprKind::Try(_)));
    found
}

/// Where the rewrite and the model build terms that differ and behave the same: the model's
/// calls and spreads take one value at a time, and it leaves functions where they are.
fn shaped_apart(root: &Expr) -> Option<&'static str> {
    let mut why = None;
    for_each_node(root, &mut |e| match &e.kind {
        ExprKind::App { args, .. } if args.iter().skip(1).any(holds) => {
            why = Some("a `?` after the first argument of a call");
        }
        ExprKind::Spread { fields, .. } if fields.iter().skip(1).any(|(_, v)| holds(v)) => {
            why = Some("a `?` after the first field of a spread");
        }
        ExprKind::Let { .. } if holds(e) => {
            let mut values = false;
            let mut cursor = Some(e);
            while let Some(ExprKind::Let { value, rest, .. }) = cursor.map(|c| &c.kind) {
                let function = matches!(value.kind, ExprKind::Func { .. });
                if function && values {
                    why = Some("a function the rewrite moves up");
                }
                values |= !function;
                cursor = rest.as_deref();
            }
        }
        _ => {}
    });
    why
}

fn group_sexp((name, tags): &GroupDecl) -> String {
    let mut out = format!("(grp {name}");
    for tag in tags {
        let codes: Vec<String> = tag.iter().map(usize::to_string).collect();
        write!(out, " ({})", codes.join(" ")).unwrap();
    }
    out.push(')');
    out
}

fn term(core: &Core) -> String {
    let mut out = String::new();
    core.sexp(&mut out);
    out
}

/// The `W` line and the line for `source`, `None` for a program with no `?`, or why it is not
/// compared.
fn compare(source: &str) -> Result<Option<(String, String)>, &'static str> {
    let lowers = |prelude| {
        let lowered = lower_with_prelude(prelude, source).ok()?;
        lowered.errors.is_empty().then_some(lowered)
    };
    let Some(lowered) = lowers(PRELUDE) else {
        return match lowers(turtle::PRELUDE) {
            Some(whole) if holds(&whole.root) => {
                Err(match check_with_prelude(turtle::PRELUDE, source) {
                    Ok(_) => "uses more of the prelude than its two tags",
                    Err(_) => "the checker rejects it",
                })
            }
            _ => Ok(None),
        };
    };
    if !holds(&lowered.root) {
        return Ok(None);
    }
    let checked = check_with_prelude(PRELUDE, source).map_err(|_| "the checker rejects it")?;
    if let Some(why) = shaped_apart(&lowered.root) {
        return Err(why);
    }
    let mut reader = Reader::new(None, false);
    let mut wrap = |group: &Option<Arc<Group>>, failure, success| {
        let group = group.as_ref().ok_or("no prelude group")?;
        let decl = reader.group_decl(group).ok_or("an unwritable group")?;
        let at = |tag| group.tags.iter().position(|(name, _)| name == tag);
        let (failure, success) = at(failure).zip(at(success)).ok_or("a missing tag")?;
        Ok::<_, &str>(format!("(wrap {} {failure} {success})", group_sexp(&decl)))
    };
    let option = wrap(&lowered.known.option, "None", "Some")?;
    let result = wrap(&lowered.known.result, "Err", "Ok")?;
    reader.marking(Some(&checked.typed.node_types));
    let outside = "outside the calculus";
    let pre = reader.read(&lowered.root).ok_or(outside)?;
    let post = reader.read(&checked.root).ok_or(outside)?;
    let wrappers = format!("W\t{option}\t{result}");
    let text = source.replace('\\', "\\\\").replace('\n', "\\n");
    let line = format!("{}\t{}\t{text}", term(&pre), term(&post));
    Ok(Some((wrappers, line)))
}

pub fn write(sources: &[String]) {
    let mut seen = HashSet::new();
    let mut skipped: BTreeMap<&str, usize> = BTreeMap::new();
    let mut header = false;
    let mut emit = |(wrappers, line): (String, String)| {
        if !header {
            println!("{wrappers}");
            header = true;
        }
        println!("{line}");
    };
    for source in POSITIONS {
        match compare(source) {
            Ok(Some(lines)) => emit(lines),
            other => panic!("not compared: {source:?}: {:?}", other.map(|_| "no `?`")),
        }
    }
    for source in sources {
        if !source.contains('?') || !seen.insert(source) {
            continue;
        }
        match compare(source) {
            Ok(Some(lines)) => emit(lines),
            Ok(None) => {}
            Err(why) => *skipped.entry(why).or_default() += 1,
        }
    }
    for (why, n) in skipped {
        eprintln!("tries: skipped {n:>4}  {why}");
    }
}
