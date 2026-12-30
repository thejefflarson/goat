//! Writing a type out costs its whole size, which can be hundreds of times the size of the
//! parts it shares, so the checker writes one out only when something reads it. The work is
//! counted as bytes asked of the allocator, which does not depend on the machine's load.

use goat_testkit::turtle::{PRELUDE, check_with_prelude, check_with_stats};
use goat_unify::scheme::quantify::{Withheld, quantify_ty};
use goat_unify::stats::Stats;
use goat_unify::types::ty::{Row, Ty};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

struct Counting;

thread_local! {
    static ASKED: Cell<usize> = const { Cell::new(0) };
}

fn count(bytes: usize) {
    ASKED.with(|asked| asked.set(asked.get() + bytes));
}

// SAFETY: every call goes to `System` as it came; counting allocates nothing.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size());
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(size);
        unsafe { System.realloc(ptr, layout, size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const MIB: usize = 1024 * 1024;

fn asked_by(run: impl FnOnce()) -> usize {
    let before = ASKED.with(Cell::get);
    run();
    ASKED.with(Cell::get) - before
}

#[test]
fn a_refused_program_is_not_charged_for_writing_out_its_types() {
    let source = "f = program(b) do
c = {...b, twice: program(self, k) do self.x * k done, x: 7}
d = {...b, moved: program(self) do {...self, x: self.x + 1} done, peek: program(self) do self.x done}
c.moved().twice(2) + b.self().moved().x + d.moved().moved().twice(2)
done
f";
    let asked = asked_by(|| {
        let Err(errors) = check_with_prelude("", source) else {
            panic!("these types are too large to unify");
        };
        assert!(
            errors
                .iter()
                .all(|e| e.message.starts_with("program too complex")),
            "{errors:?}"
        );
    });
    assert!(asked <= 1400 * MIB, "{asked} bytes");
}

/// The program is refused for its last line, so no type is written out at the end, and what
/// each override costs is what checking the override takes.
#[test]
fn an_override_that_keeps_the_type_does_not_write_it_out_to_describe_it() {
    let methods: Vec<String> = (0..40)
        .map(|i| format!("m{i}: program(self) do self done"))
        .collect();
    let asked = |overrides: usize| {
        let spreads: Vec<String> = (0..overrides)
            .map(|i| format!("s{i} = {{...r, inner: r.inner}}"))
            .collect();
        let source = format!(
            "o = {{x: 1, {}}}\nr = {{inner: o}}\n{}\n1 + true",
            methods.join(", "),
            spreads.join("\n")
        );
        asked_by(|| {
            let errors = check_with_prelude("", &source).err().expect("refused");
            assert_eq!(errors.len(), 1, "{errors:?}");
        })
    };
    let per_override = (asked(60) - asked(10)) / 50;
    assert!(
        per_override <= 360_000,
        "{per_override} bytes for each override"
    );
}

const TOO_LARGE_AT_A_USE: &str =
    "program too complex: the type of this expression is larger than the checker handles";

/// `name0` to `name{length - 1}`, each holding the next twice, the last holding the first.
/// `last` is what the last one holds besides.
fn circle(name: &str, length: usize, last: &str) -> String {
    (0..length)
        .map(|i| {
            let next = format!("{name}{}", (i + 1) % length);
            let extra = if i + 1 == length { last } else { "v: x" };
            let extra = extra.replace("ME", &format!("{name}{i}"));
            format!("{name}{i} = program(x) do {{next: {next}, again: {next}, {extra}}} done\n")
        })
        .collect()
}

fn two_circles(length: usize, last: &str) -> String {
    let (f, g) = (circle("f", length, last), circle("g", length + 1, last));
    format!("{f}{g}print([f0, g0])")
}

/// The bytes asked of the allocator and the unifier steps taken to refuse `source`. Neither
/// depends on the machine's load; the steps are zero in a release build.
fn work_to_refuse(source: &str) -> (usize, u64) {
    let mut stats = Stats::default();
    let mut errors = None;
    let asked = asked_by(|| errors = check_with_stats(PRELUDE, source, &mut stats).err());
    let errors = errors.expect("refused");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].message, TOO_LARGE_AT_A_USE);
    (asked, stats.steps())
}

/// Three more functions in each circle make the written-out types eight times as large.
fn assert_work_grows_gently(last: &str) {
    let (short, long) = (
        work_to_refuse(&two_circles(14, last)),
        work_to_refuse(&two_circles(17, last)),
    );
    assert!(long.0 < 2 * short.0, "{} then {} bytes", short.0, long.0);
    assert!(
        long.1 <= 2 * short.1,
        "{} then {} unifier steps",
        short.1,
        long.1
    );
}

#[test]
fn circles_of_records_that_hold_the_next_function_twice() {
    assert_work_grows_gently("v: x");
}

#[test]
fn circles_in_which_a_function_holds_itself() {
    assert_work_grows_gently("me: ME, v: x");
}

#[test]
fn circles_in_which_a_record_holds_a_method() {
    assert_work_grows_gently("v: x, m: program(self) do self.v done");
}

/// `count` functions that each hold the next one twice in lists, the last holding the first.
fn circle_in_lists(count: usize) -> String {
    let functions: String = (0..count)
        .map(|i| {
            let next = format!("f{}", (i + 1) % count);
            format!("f{i} = program(x) do {{next: [{next}], again: [{next}], v: x}} done\n")
        })
        .collect();
    format!("{functions}print(f0)")
}

/// Every copy of a recursive type the lists make is compared with the parts of the type once,
/// by number, however many copies there are.
#[test]
fn circles_of_records_that_hold_the_next_function_in_lists() {
    let (_, steps) = work_to_refuse(&circle_in_lists(6));
    assert!(steps <= 5_000_000, "{steps} unifier steps");
}

/// Binding the recursive type of such a circle keeps the parts that were shared, past the parts
/// it rebuilds first. Writing the type out asks for four times as much for each function more.
#[test]
fn binding_a_circle_in_lists_does_not_write_its_type_out() {
    let (asked, _) = work_to_refuse(&circle_in_lists(8));
    assert!(asked <= 256 * MIB, "{asked} bytes");
}

/// Quantifying a type that holds many copies of its recursive bodies reads its free variables,
/// not the copies.
#[test]
fn quantifying_a_circle_in_lists_does_not_remember_every_copy() {
    let source = circle_in_lists(10);
    let asked = asked_by(|| assert!(check_with_prelude(PRELUDE, &source).is_err()));
    assert!(asked <= 36 * MIB, "{asked} bytes");
}

/// Two circles of functions that each hold the next one twice, the last of the first spreading
/// its argument.
fn circles_with_a_spread(length: usize) -> String {
    let (f, g) = (circle("f", length, "v: x"), circle("g", length + 1, "v: x"));
    let last = format!("f{} = program(x) do {{", length - 1);
    let spread = f.replace(
        &format!("{last}next: f0, again: f0, v: x}}"),
        &format!("{last}...x, next: f0, again: f0}}"),
    );
    assert_ne!(spread, f);
    format!("{spread}{g}print([f0, g0])")
}

/// Two more functions make four times as many equations for one entry of uncertain presence, and
/// deciding the entry reads each distinct type among them once.
#[test]
fn an_entry_held_by_many_equations_is_decided_in_work_that_follows_their_number() {
    let (_, short) = work_to_refuse(&circles_with_a_spread(12));
    let (_, long) = work_to_refuse(&circles_with_a_spread(14));
    assert!(long <= 6 * short, "{short} then {long} unifier steps");
}

struct HoldsNothing;

impl Withheld for HoldsNothing {
    fn is_withheld(&mut self, _: u32) -> bool {
        false
    }
}

/// The recursive type of the `at`th of `count` types that each hold all the others, inside the
/// binders of `open`, each body made once for each set of binders around it.
fn holds_the_others(at: u32, open: u32, count: u32, made: &mut HashMap<(u32, u32), Ty>) -> Ty {
    if open & (1 << at) != 0 {
        return Ty::Var(at);
    }
    if let Some(ty) = made.get(&(at, open)) {
        return ty.clone();
    }
    let fields: Vec<(String, Ty)> = (0..count)
        .filter(|other| *other != at)
        .map(|other| {
            let held = holds_the_others(other, open | (1 << at), count, made);
            (format!("f{other}"), held)
        })
        .collect();
    let ty = Ty::Rec(at, Arc::new(Ty::Record(Row::of(fields))));
    made.insert((at, open), ty.clone());
    ty
}

/// Nine types that hold one another are reached through 100,000 orders of binders and 2,000
/// bodies.
#[test]
fn quantifying_reads_a_body_once_however_many_orders_of_binders_reach_it() {
    let ty = holds_the_others(0, 0, 9, &mut HashMap::new());
    let mut free = BTreeSet::new();
    let asked = asked_by(|| quantify_ty(&ty, &mut Vec::new(), &mut HoldsNothing, &mut free));
    assert_eq!(free, BTreeSet::new());
    assert!(asked <= MIB, "{asked} bytes");
}
