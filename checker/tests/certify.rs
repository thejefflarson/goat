//! Certified acceptance (ADR 0045): every accepted example is exported to a certificate and
//! verified by `goat_cert`, and the programs the calculus has no rule for are pinned by count.

use goat_checker::Checked;
use goat_checker::export::{Failure, certify};
use goat_checker::hir::walk::for_each_node;
use goat_checker::hir::{Expr, ExprKind};
use goat_checker::ty::{Row, Ty};
use goat_testkit::corpus::{check_under_a_host, other_test_programs};
use goat_testkit::turtle::check;
use std::collections::HashSet;
use std::path::Path;
use std::sync::Arc;

fn certified(source: &str) -> Result<(), Failure> {
    certify(&check(source).expect("the program is accepted"))
}

#[test]
fn programs_without_a_builtin_certify() {
    for source in [
        "1 + 2",
        "x = 1\nx + 1",
        "id = program(a) do a done\nid(1) + (if id(true) then 1 else 2 done)",
        "f = program(a, b) do a + b done\nf(1, 2.5)",
        "{x: 1, y: 2}.x",
        "p = {x: 1}\n{...p, x: 3}.x",
        "tag Maybe = Nothing | Just(_)\nmatch Just(1) do Just(v) then v Nothing then 0 done",
        "fact = program(n) do if n < 2 then 1 else n * fact(n - 1) done done\nfact(5)",
        "program() do 1 done()",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_computed_trap_message_certifies() {
    for source in [
        "name = \"goat\"\ntrap(join_text(\"bad \", name))",
        "f = program(n, why) do if n > 0 then n else trap(why) done done\nf(1, \"no\")",
        "f = program(why) do trap(join_text(why, \"!\")) done\nx = 1.5 + f(\"a\")",
        "why = \"w\"\ng = program(a) do if a then trap(why) else 2 done done\ng(false)",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_trap_at_the_program_s_own_type_certifies() {
    let pattern = "xs = [1, 2]\n[p, q] = xs;\n";
    let spread = "f = program(x) do\n  a = {...x, v: \"s\"}\n  p\ndone\n";
    let nested = "f = program(x) do\n  g = program(y) do\n    {...y, v: p}\n  done\n  g(x)\ndone\n";
    let spreads =
        "f = program(x, y) do\n  a = {...x, v: p}\n  b = {...y, w: q}\n  [a.v, b.w]\ndone\n";
    for source in [
        format!("{pattern}{spread}"),
        format!("{pattern}{nested}"),
        format!("{pattern}{spreads}"),
        format!("{pattern}{spread}f({{}})"),
        format!("{pattern}a = {{x: p}}\nb = {{...a, v: q}}\nb.v"),
        format!("{pattern}f = program(a, b) do\n  if a == b then p else q done\ndone\n"),
        format!("[p, ...q] = [1, 2, 3]\n{spread}"),
        format!("{pattern}[r] = [\"a\"];\nf = program(x) do\n  {{...x, v: r, w: p}}\ndone\n"),
        "f = program(x) do {...x, v: 1} done\nif true then f else trap(\"no\") done".to_string(),
    ] {
        if let Err(failure) = certified(&source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn programs_that_print_certify() {
    for source in [
        "print(1)",
        "print({x: 1, y: [2, 3]})",
        "tag Color = Red | Green\nRed",
        "tag Shape = Disc(Number) | Block(Int, Int)\nprint(Block(1, 2))",
        "describe([1, 2])",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_tag_with_a_payload_of_a_compound_type_is_a_group_parameter() {
    let source = "tag Pair = Both([Int]) | Neither\nmatch Both([1]) do Both(xs) then xs Neither then [] done";
    if let Err(failure) = certified(source) {
        panic!("{source:?} does not certify: {failure}");
    }
}

#[test]
fn host_tags_certify() {
    for source in [
        "Circle",
        "Circle(5)",
        "x = Circle\nmatch Tick(1) do Tick(r) then r done",
        "match Tick(1) do Tick(r) then r PointerUp(p) then p.x else 0 done",
        "Line({x1: 0, y1: 0, x2: 1, y2: 1})",
        "Line(1, 2, 3, 4, \"red\")",
        "[Line({x1: 0, y1: 0, x2: 1, y2: 1, color: \"red\"})]",
        "draw = program(model) do [Line({x1: 0, y1: 0, x2: model.x, y2: 0, color: \"red\"})] done",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

fn assert_certifies(sources: &[&str]) {
    for source in sources {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn methods_certify() {
    assert_certifies(&[
        "o = {x: 1, get: program(self) do self.x done}\no.get()",
        "o = {get: program(self) do 1 done}\no",
        "{x: 1, add: program(self, n) do self.x + n done}.add(2)",
        "o = {x: 1, down: program(self, n) do if n < 1 then self.x else self.down(n - 1) done done}\no.down(3)",
        "o = {x: 1, get: program(self) do self.x done, twice: program(self) do self.get() * 2 done}\no.twice()",
        "o = {x: 1, me: program(self) do self done}\no.me().me().x",
        "o = {x: 1, moved: program(self) do {...self, x: self.x + 1} done}\no.moved().moved().x",
        "xs = [{x: 1, get: program(self) do self.x done}, {x: 2, get: program(self) do self.x done}]\nexpect(item(xs, 1), \"there\").get()",
        "o = {inner: {x: 4, get: program(self) do self.x done}}\no.inner.get()",
        "o = {x: 1, get: program(self) do self.x done}\np = {...o, z: 5}\np.get() + p.z",
        "o = {x: 1, get: program(self) do self.x done}\nread = program(b) do b.get() done\nread(o)",
        "o = {x: 1, a: program(self) do self.x done, b: program(self) do true done, c: program(self) do \"s\" done}\no.a()",
    ]);
}

#[test]
fn methods_certify_beside_a_channel() {
    assert_certifies(&[
        "c = channel();\no = {x: 1, get: program(self) do self.x done};\nc.send(o.get());\nc.receive()",
    ]);
}

#[test]
fn four_methods_of_different_types_certify() {
    assert_certifies(&[
        "o = {a: program(self) do 1 done, b: program(self) do true done, c: program(self) do \"s\" done, d: program(self) do 1.5 done}\no.a()",
    ]);
}

#[test]
fn eight_methods_of_different_types_certify() {
    let methods: Vec<String> = (0..8)
        .map(|m| format!("m{m}: program(self) do {{r{m}: self.x}} done"))
        .collect();
    let source = format!("o = {{x: 1, {}}}\no.m0()", methods.join(", "));
    assert_certifies(&[&source]);
}

const BALL: &str = "ball = {x: 1, moved: program(self) do {...self, x: self.x + 1} done}";

#[test]
fn a_function_that_calls_a_method_of_its_parameter_certifies() {
    for rest in [
        "step = program(b) do b.moved() done\nstep(ball).x",
        "step = program(b) do b.moved().x done\nstep(ball) + step({...ball, x: 5})",
        "change_each([ball, ball.moved()], program(b) do b.moved().x done)",
    ] {
        assert_certifies(&[&format!("{BALL}\n{rest}")]);
    }
}

#[test]
fn a_method_that_passes_its_receiver_on_certifies() {
    assert_certifies(&[
        "go = program(c) do c.twice() done\ncounter = {n: 0, three: program(self) do go(self).bump() done, twice: program(self) do self.bump().bump() done, bump: program(self) do {...self, n: self.n + 1} done}\ncounter.three().n",
    ]);
}

#[test]
fn a_method_that_adds_a_field_certifies() {
    assert_certifies(&[
        "counter = {n: 0, wider: program(self) do {...self, extra: 1} done, bad: program(self) do self.wider().n + self.n done}\ncounter.wider().extra",
    ]);
}

#[test]
fn an_object_a_method_builds_certifies() {
    assert_certifies(&[
        "outer = {n: 1, make: program(self) do {m: self.n, get: program(self) do self.m done} done}\nouter.make().get()",
    ]);
}

#[test]
fn a_function_whose_argument_holds_it_certifies() {
    assert_certifies(&[
        "h = program(r) do if r.stop then 0 else (r.g)({stop: true, g: h}) done done\nh({stop: false, g: h})",
    ]);
}

#[test]
fn a_whole_number_beside_an_open_operand_of_a_division_certifies() {
    assert_certifies(&[
        "f = program(x, y) do\n  q = x / y\n  i = item([1, 2], y)\n  0\ndone\nf(1, 2)",
        "f = program(x, y) do\n  q = y / x\n  i = item([1, 2], y)\n  0\ndone\nf(1, 2)",
    ]);
}

#[test]
fn a_quotient_of_records_with_unnamed_fields_certifies() {
    assert_certifies(&[
        "f = program(x, y) do {...x, v: 1.5} / {...y, v: 2.5} done\nf({w: 7}, {w: 2})",
        "f = program(x, y) do {inner: {...x, v: 1.5}} / {inner: {...y, v: 2.5}} done\nf({w: 7}, {w: 2})",
        "f = program(x) do\n  q = x / {...x}\n  w = x.w * 2\n  q\ndone\nf({w: 7})",
        "f = program(x) do\n  q = {...x, v: 1.5} / {...x, v: 2.5}\n  x.w * 2\ndone\nf({w: 7})",
        "f = program(x) do x / {...x, v: 2.5} done\nf({v: 5, w: 7})",
    ]);
}

#[test]
fn a_recursive_function_at_two_instances_certifies() {
    assert_certifies(&[
        "g1 = program(a) do g2(a) done; g2 = program(b) do (g6 = program(c) do (g10 = program(d) do {l: d, r: g8(d)} done; g10) done; g7 = program(e) do g1(g7((8 // 1))) done; g8 = program(f) do {l: f, r: g7(f)} done; g8) done; 1",
    ]);
}

#[test]
fn three_methods_that_each_return_their_receiver_certify() {
    assert_certifies(&[
        "o = {x: 1, a: program(self) do {r: self.x, me: self} done, b: program(self) do {s: self.x, me: self} done, c: program(self) do {t: self.x, me: self} done}\no.a().me.x",
    ]);
}

#[test]
fn a_function_over_two_recursive_types_certifies() {
    assert_certifies(&[&format!(
        "{BALL}\nkite = {{x: 1, tail: true, moved: program(self) do {{...self, x: self.x + 2}} done}}\nstep = program(b) do b.moved().x done\nstep(ball) + step(kite)"
    )]);
}

#[test]
fn an_object_used_both_alone_and_under_a_spread_certifies() {
    assert_certifies(&["a = {me: program(self) do self done}\n\
         b = {...a, u: program(self) do 1 done}\n\
         a.me(); b.me().u()"]);
}

#[test]
fn methods_a_spread_adds_that_hand_back_and_read_the_receiver_certify() {
    assert_certifies(&[
        "a = {x: 1}\n\
         b = {...a, me: program(self) do self done, peek: program(self) do self.x done}\n\
         b.me().peek()",
        "a = {x: 1}\n\
         b = {...a, both: program(self, o) do {...self, x: o.x} done}\n\
         b.both(a).x",
    ]);
}

#[test]
fn a_dictionary_certifies() {
    assert_certifies(&["dict().set(1, 2).size()"]);
}

#[test]
fn a_let_keeps_a_numeral_monomorphic_and_generalizes_the_rest() {
    assert_certifies(&[
        "r = {v: 1, same: fn(a) do a done}\n{n: r.v + 2.5, t: r::same(\"s\"), b: r::same(true)}",
        "r = {v: 1, w: 2, same: fn(a) do a done}\n{n: r::same(r.v), m: r::same(r.w + 0.5)}",
        "r = {v: 1, same: fn(a) do a done}\ns = {v: 1, same: fn(a) do a done}\n\
         {n: r.v + 2.5, m: s.v + 1, t: r::same(\"s\"), b: s::same(true)}",
    ]);
}

#[test]
fn a_match_that_joins_a_fraction_with_a_whole_number_certifies() {
    for whole in ["w = round(2.5)", "w = truncate(2.5)"] {
        for join in [
            "match Some(1.5) do Some(q) then q None then w done",
            "match Some(1.5) do None then w Some(q) then q done",
            "match Some(1.5) do Some(q) then w None then 0.5 done",
            "match Some(1.5) do Some(q) then q else w done",
            "match Some(1.5) do Some(q) then w else 0.5 done",
            "match Some(Some(1.5)) do Some(r) then match r do Some(q) then q None then w done None then w done",
            "x = match Some(1.5) do Some(q) then q None then w done\n[x, w]",
        ] {
            assert_certifies(&[&format!("{whole}\n{join}")]);
        }
    }
}

#[test]
fn a_rest_pattern_with_no_fields_certifies() {
    assert_certifies(&["{...rest} = {x: 1}\nrest.x"]);
}

#[test]
fn a_function_called_before_its_binding_certifies() {
    assert_certifies(&[
        "g = program() do 0 done\nm = 5\nx = f()\nf = program() do m done\nx",
        "id = program(a) do a done\nm = 5\nx = f(1)\nf = program(a) do m + id(a) done\n{a: x, b: id(true), c: f(2)}",
    ]);
}

#[test]
fn several_names_against_one_slot_certify() {
    assert_certifies(&[
        "tag Pair(_)\nmatch Pair(1, true) do Pair(a, b) then if b then a else 0 done done",
    ]);
}

#[test]
fn one_name_against_several_slots_is_the_whole_payload() {
    assert_certifies(&[
        "tag T = Pair(Number, Bool)\nmatch Pair(4, true) do Pair(p) then p == p done",
    ]);
}

const SPREAD_OF_A_PAYLOAD: &str =
    "tag T = Pair(Bool, Number)\nmatch Pair(true, 4) do Pair(p) then {...p, x: false}.x done";

#[test]
fn a_whole_payload_spread_with_a_named_field_certifies() {
    assert_certifies(&[
        SPREAD_OF_A_PAYLOAD,
        "tag T = Pair(Number, Bool)\nadd = program(r) do {...r, x: \"s\"} done\nmatch Pair(4, true) do Pair(p) then add(p).x done",
        "tag T = Pair(Number, Bool)\nmatch Pair(4, true) do Pair(p) then {...p, x: \"s\"} done",
    ]);
}

fn result_mut(expr: &mut Expr) -> &mut Expr {
    if !matches!(expr.kind, ExprKind::Let { rest: Some(_), .. }) {
        return expr;
    }
    match &mut expr.kind {
        ExprKind::Let {
            rest: Some(rest), ..
        } => result_mut(rest),
        _ => unreachable!("the guard found a binding with a rest"),
    }
}

#[test]
fn a_named_field_read_off_a_whole_payload_does_not_certify_as_a_slot() {
    let mut checked = check(SPREAD_OF_A_PAYLOAD).expect("the program is accepted");
    let ExprKind::Match { arms, .. } = &mut result_mut(&mut checked.root).kind else {
        panic!("the program ends in a match");
    };
    let ExprKind::Field { record, .. } = &mut result_mut(&mut arms[0].body).kind else {
        panic!("the arm reads a field");
    };
    let ExprKind::Spread { base, .. } = &record.kind else {
        panic!("the field is read off a spread");
    };
    *record = base.clone();
    assert!(certify(&checked).is_err(), "`p.x` certified as a slot of p");
}

#[test]
fn a_parameter_only_inside_a_compound_slot_certifies() {
    assert_certifies(&[
        "tag Bag([_])\nBag([1, 2])",
        "tag Bag([_], _)\nmatch Bag([1], \"a\") do Bag(xs, y) then {xs: xs, y: y} done",
        "tag Bag([_])\nwrap = program(x) do Bag([x]) done\nunwrap = program(b) do match b do Bag(xs) then xs done done\n{a: unwrap(wrap(1)), b: unwrap(wrap(\"t\"))}",
    ]);
}

#[test]
fn a_compound_slot_of_another_element_type_does_not_certify() {
    let mut numbers = check("tag Bag([_])\nBag([1])").expect("the program is accepted");
    let texts = check("tag Bag([_])\nBag([\"a\"])").expect("the program is accepted");
    let text_bag = texts.typed.node_types[&texts.root.id].clone();
    numbers.typed.node_types.insert(numbers.root.id, text_bag);
    numbers.typed.root_ty = texts.typed.root_ty;
    let failure = certify(&numbers).expect_err("a bag of numbers typed as a bag of texts");
    assert!(
        !matches!(failure, Failure::Internal(_) | Failure::Gap(_)),
        "the verifier did not judge it: {failure}"
    );
}

#[test]
fn a_numeral_of_any_size_certifies() {
    assert_certifies(&["9223372036854775807", "x = 1073741824\nx + x"]);
}

#[test]
fn an_operator_on_records_tags_lists_and_foreign_values_certifies() {
    assert_certifies(&[
        "{x: 1, y: 2} + {x: 10, y: 20} * {x: 2, y: 2}",
        "{x: 7} // {x: 2} % {x: 2}",
        "[1, 2] == [1, 3]",
        "{a: [\"goat\"], b: true} <= {a: [], b: false}",
        "tag Size = Small | Large\nSmall < Large",
        "image = foreign type \"canvas\" \"image\"\nload = foreign \"canvas\" \"load_image\" (String) -> image\nload(\"a\") == load(\"b\")",
    ]);
}

const TAG_SETS: &str = "narrow = program(v) do match v do Tick(r) then r else 0 done done\nwide = program(v) do match v do Tick(r) then r PointerUp(p) then p.x else 0 done done\n";

#[test]
fn a_host_value_used_at_two_tag_sets_certifies() {
    let exact = "narrow = program(v) do match v do Tick(r) then r done done\nwide = program(v) do match v do Tick(r) then r PointerUp(p) then p.x done done\n";
    for functions in [exact, TAG_SETS] {
        for uses in [
            "s = Tick(5)\nnarrow(s) + wide(s)",
            "s = Tick(5)\nwide(s) + narrow(s)",
            "id = program(a) do a done\ns = Tick(5)\nnarrow(id(s)) + wide(id(s))",
            "make = program(n) do Tick(n) done\nwide(make(5)) + narrow(make(1))",
            "s = Tick(5)\nboth = program(n) do narrow(s) + wide(s) + n done\nboth(1)",
        ] {
            assert_certifies(&[&format!("{functions}{uses}")]);
        }
    }
}

#[test]
fn a_host_value_certifies_at_tag_sets_with_different_payload_types() {
    assert_certifies(&[
        "s = Tick(5)\nnumber = program(v) do match v do Tick(r) then r PointerUp(p) then p else 0 done done\ntext = program(v) do match v do Tick(r) then r PointerUp(p) then if p == \"a\" then 1 else 2 done else 0 done done\nnumber(s) + text(s)",
        "s = Circle\nshows = program(v) do match v do Tick(r) then r else 0 done done\nsame = s == s\n{n: shows(s), same: same, other: s == Tick(1)}",
    ]);
}

#[test]
fn an_open_variant_stays_open_through_the_values_that_hold_it() {
    for program in [
        "xs = [Tick(5)]\nnarrow(expect(item(xs, 0), \"w\")) + wide(expect(item(xs, 0), \"w\"))",
        "r = {e: Tick(5)}\nnarrow(r.e) + wide(r.e)",
        "outer = program(v) do g = program() do v done; narrow(g()) + wide(g()) done\nouter(Tick(1))",
        "loop = program(v, n) do if n < 1 then narrow(v) else loop(v, n - 1) done done\ns = Tick(5)\nloop(s, 3) + wide(s)",
        "eq = program(a, b) do a == b done\ns = Tick(1)\n{a: eq(s, Circle), b: eq(s, PointerUp({x: 1}))}",
        "same = program(v) do v == Tick(1) done\ns = Circle\n{a: same(s), b: same(Tick(2)), c: wide(s)}",
    ] {
        assert_certifies(&[&format!("{TAG_SETS}{program}")]);
    }
}

#[test]
fn a_host_payload_of_another_type_than_the_values_does_not_certify() {
    let source = |payload: &str| format!("{TAG_SETS}s = Tick({payload})\ns");
    let mut numbers = check(&source("5")).expect("the program is accepted");
    let texts = check(&source("\"a\"")).expect("the program is accepted");
    numbers.typed.root_ty = texts.typed.root_ty;
    let failure = certify(&numbers).expect_err("a tick of a number typed as a tick of a text");
    assert!(
        !matches!(failure, Failure::Internal(_) | Failure::Gap(_)),
        "the verifier did not judge it: {failure}"
    );
}

const RECURSIVE_CALLEE: &str = "program(v1) do v1({lab1: v1}) done";

#[test]
fn a_value_of_a_recursive_type_is_unfolded_where_it_is_used() {
    assert_certifies(&[
        RECURSIVE_CALLEE,
        "program(v1) do (v1.lab0)(v1).lab4 done",
        "g1 = program(p2) do (g3 = program(p4) do {lab0: p4, lab1: g1(p4)} done; g3) done; g1(g1((1 // 1)))",
    ]);
}

#[test]
fn a_recursive_callee_passed_a_record_of_another_type_does_not_certify() {
    let mut recursive = check(RECURSIVE_CALLEE).expect("the program is accepted");
    let other = check("program(v1) do v1({lab1: 1}) done").expect("the program is accepted");
    recursive.typed.root_ty = other.typed.root_ty;
    assert_rejected(
        &recursive,
        "a function applied to itself typed as applied to a number",
    );
}

#[test]
fn a_spread_of_the_rest_of_an_unnamed_record_certifies() {
    assert_certifies(&[
        "program(p) do {x, ...r} = p\n{...r, x: 2} done",
        "program(p) do\n  {x, ...r} = p\n  {...r, x: 1}\ndone",
    ]);
}

#[test]
fn a_record_divided_field_by_field_certifies() {
    assert_certifies(&[
        "f = program(a) do a / a done\nf({x: 1.0})",
        "f = program(a) do a / a done\n{p: f(2.0), q: f({x: 1.0})}",
    ]);
}

#[test]
fn a_record_of_texts_typed_as_divided_does_not_certify() {
    let source = |field: &str| format!("f = program(a) do a / a done\nf({{x: {field}}})");
    let mut numbers = check(&source("1.0")).expect("the program is accepted");
    let texts = check("{x: \"a\"}").expect("the program is accepted");
    numbers.typed.root_ty = texts.typed.root_ty;
    assert_rejected(&numbers, "a quotient of numbers typed as a record of texts");
}

/// A numeral beside such a variable needs it written `Float`, which no record is.
#[test]
fn a_function_that_only_divides_takes_two_records() {
    assert_certifies(&[
        "half = program(a, b) do a / b done\nhalf({x: 1, y: 2}, {x: 1.5, y: 2.5})",
        "same = program(a, b) do a / b == b / a done\nsame({x: {a: 1}}, {x: {a: 2}})",
    ]);
}

#[test]
fn records_and_numbers_divided_in_different_functions_certify() {
    assert_certifies(&[
        "half = program(a, b) do a / b done\n\
         lit = program(a) do 1 / a done\n\
         p = half({x: 1}, {x: 2})\n\
         lit(2)",
        "lit = program(a) do 1 / a done\n\
         half = program(a, b) do a / b done\n\
         both = program(a, b) do half(a, b) done\n\
         p = both({x: {a: 1}}, {x: {a: 2}})\n\
         lit(2.5)",
        "half = program(a, b) do a / b done\n\
         lit = program(a) do 1 / a done\n\
         box = {h: half}\n\
         p = box::h({x: 1}, {x: 2})\n\
         q = lit(2);\n\
         q",
        "half = program(a, b) do a / b done\n\
         app = program(f, a, b) do f(a, b) done\n\
         each = program(r) do {x: r.x / 2, y: r.y / r.x} done\n\
         p = app(half, {x: 1}, {x: 2})\n\
         each({x: 1, y: 2})",
    ]);
}

#[test]
fn a_record_of_texts_typed_as_divided_beside_a_number_division_does_not_certify() {
    let source = |field: &str| {
        format!(
            "half = program(a, b) do a / b done\n\
             lit = program(a) do 1 / a done\n\
             n = lit(2)\n\
             half({{x: {field}}}, {{x: {field}}})"
        )
    };
    let mut numbers = check(&source("1.0")).expect("the program is accepted");
    let texts = check("{x: \"a\"}").expect("the program is accepted");
    numbers.typed.root_ty = texts.typed.root_ty;
    assert_rejected(&numbers, "a quotient of numbers typed as a record of texts");
}

/// A name for a member of a group of functions, which the checker generalizes.
const ALIASED_MEMBERS: [&str; 6] = [
    "f = program(a) do h(1) done\nh = program(b) do 2 done\ng = f\ng(1)",
    "f = program(a, b) do h(a, true) done\nh = program(a, b) do b done\ng = f\ng(1, 2)",
    "f = program(a) do h(a) done\nh = program(b) do b done\ng = f\nk = g\np = k(1)\nk(\"s\")",
    "f = program() do h() done\nh = program() do 1 done\ng = f\ng()",
    "tag T = Pair(_, _)\n\
     f = program(a) do h(a) done\n\
     h = program(a) do a done\n\
     s = Some({v: f, w: h})\n\
     r = {...{z: 1}, w: f}\n\
     p = r::w(1)\n\
     match s do Some(v) then v::v(\"s\") None then \"\" done",
    "f = program(a) do h(a) done\n\
     h = program(a) do a done\n\
     o = {v: f, m: program(self, x) do self::v(x) done}\n\
     p = o.m(\"s\")\n\
     o.m(1)",
];

#[test]
fn a_second_name_for_a_function_that_calls_a_later_one_certifies() {
    assert_certifies(&ALIASED_MEMBERS);
}

#[test]
fn a_second_name_for_a_group_member_used_at_a_wrong_type_does_not_certify() {
    for (source, wrong) in ALIASED_MEMBERS.iter().zip([Ty::Str, Ty::Str, Ty::Int]) {
        let mut checked = check(source).expect("the program is accepted");
        checked.typed.root_ty = wrong;
        assert_rejected(&checked, source);
    }
}

#[test]
fn a_use_of_a_second_name_typed_as_a_number_does_not_certify() {
    let mut checked = check(ALIASED_MEMBERS[0]).expect("the program is accepted");
    let mut uses = Vec::new();
    for_each_node(&checked.root, &mut |e| {
        if matches!(&e.kind, ExprKind::Var { name, .. } if name == "g") {
            uses.push(e.id);
        }
    });
    assert_eq!(uses.len(), 1);
    checked.typed.node_types.insert(uses[0], Ty::Int);
    assert!(certify(&checked).is_err(), "a function typed as a number");
}

/// A block that ends in a binding uses the name it binds with no variable written for the use.
#[test]
fn a_dividing_function_named_by_the_binding_that_ends_a_block_certifies() {
    assert_certifies(&[
        "o = {v:\ng = program(a) do a / a done}\nr = o::v({x: 1.0})\n1",
        "d = program(a) do a / a done\no = {v:\ng = d}\nr = o::v({x: 1.0})\nd(3)",
        "d = program(a, b) do b / a done\no = {v:\ng = d, w: d}\n\
         r = o::v({x: {a: 1}}, {x: {a: 2}})\ns = o::w(1, 2)\nd(3, 4)",
        "d = program(a) do a / a done\nf = (\ng = d)\nr = f({x: 1.0})\nd(2.0)",
        "d = program(a) do a / a done\nf = (\ng = (\nq = d))\nf({x: 1.0})",
        "d = program(a) do a / a done\no = {v:\nj = d\ng = j}\no::v({x: 1.0})",
        "m = program() do\ng = program(a) do a / a done\ndone\nr = m()({x: 1.0})\nm()(2.0)",
        "d = program(a) do a / a done\n\
         f = if true then\ng = d else\nh = d done\nf({x: 1.0})",
        "l = [\ng = program(a) do a / a done]\n\
         match l do Link(f, t) then f({x: 1.0}) else {x: 2.0} done",
        "ap = program(f, x) do f(x) done\nap(\ng = program(a) do a / a done, {x: 1.0})",
        "f = (\nh = program(n) do if false then h(n) else n / n done done)\nf({x: 1.0})",
        "o = {v:\nh = program(n) do if false then k(n) else n / n done done\n\
         k = program(n) do h(n) done}\no::v({x: 1.0})",
    ]);
}

/// The method a spread adds takes a type with two binders around its record, both of which a
/// projection unrolls.
#[test]
fn a_method_a_spread_adds_that_calls_itself_certifies() {
    assert_certifies(&["a = {x: 7}\n\
         b = {...a, grow: program(self, n) do if n < 1 then self else self.grow(n - 1) done done}\n\
         b.grow(3).grow(2).x"]);
}

const WIDENED_ITEM: &str = "w = floor(3.7)\n[w, 2.5]";

#[test]
fn an_int_beside_a_float_in_a_list_is_widened() {
    assert_certifies(&[WIDENED_ITEM, "w = floor(3.7)\n[2.5, w, w]"]);
}

#[test]
fn a_widened_list_item_typed_as_an_int_does_not_certify() {
    let mut floats = check(WIDENED_ITEM).expect("the program is accepted");
    let ints = check("w = floor(3.7)\n[w, w]").expect("the program is accepted");
    floats.typed.root_ty = ints.typed.root_ty;
    assert_rejected(&floats, "a list holding 2.5 typed as a list of Ints");
}

fn assert_rejected(checked: &Checked, what: &str) {
    let failure = certify(checked).expect_err(what);
    assert!(
        !matches!(failure, Failure::Internal(_) | Failure::Gap(_)),
        "the verifier did not judge it: {failure}"
    );
}

#[test]
fn the_examples_certify_by_count() {
    let mut dir: Vec<_> =
        std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples"))
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "goat"))
            .collect();
    dir.sort();
    let (mut accepted, mut ok, mut gap, mut other) = (0, 0, 0, 0);
    for path in dir {
        let source = std::fs::read_to_string(path).unwrap();
        let Ok(checked) = check(&source) else {
            continue;
        };
        accepted += 1;
        match certify(&checked) {
            Ok(()) => ok += 1,
            Err(Failure::Gap(_) | Failure::Recursive(_)) => gap += 1,
            Err(_) => other += 1,
        }
    }
    assert_eq!((accepted, ok, gap, other), PINNED_EXAMPLES);
}

/// accepted, certified, no rule or recursive type, and any other failure.
const PINNED_EXAMPLES: (usize, usize, usize, usize) = (43, 43, 0, 0);

#[test]
fn a_widened_one_value_tag_certifies() {
    assert_certifies(&[
        "tag Boxed = Box(_)\n[Box(7 // 2), Box(2.5)]",
        "tag Boxed = Box(_)\n[Box(2.5), Box(7 // 2)]",
        "tag Boxed = Box(_)\nmatch expect(first([Box(7 // 2), Box(2.5)]), \"w\") do Box(v) then v done",
        "tag Boxed = Box(_)\n[Box(Box(7 // 2)), Box(Box(2.5))]",
        "tag Boxed = Box(_)\nw = floor(2.5)\n[Box(w), Box(2.5)]",
        "tag Boxed = Box(_)\nw = floor(2.5)\nBox(w + 1) == Box(2.5)",
        "tag Boxed = Box(_) | Gone\nh = program(p) do\nb = Box(p)\nc = Box(p)\n\
         s = match b do Box(v) then v Gone then 0.5 done\n\
         t = match c do Box(u) then expect(item([1, 2], u), \"u\") Gone then 0 done\ns\ndone\nh(1)",
        "w = round(2.5)\n[Some(w), Some(2.5)]",
        "w = round(2.5)\n[Ok(2.5), Ok(w)]",
        "w = round(2.5)\nmatch Err(w) do Ok(v) then v Err(e) then if true then e else 2.5 done done",
        "w = round(2.5)\nif true then Some(w) else Some(2.5) done",
    ]);
}

#[test]
fn a_method_that_returns_its_receiver_certifies_through_an_object_that_spreads_it() {
    for rest in [
        "print(other.moved().twice(5))",
        "a = other.moved()\na.twice(a.moved().twice(1))",
    ] {
        assert_certifies(&[&format!("{BALL}\n{SPREADS_BALL}\n{rest}")]);
    }
}

#[test]
fn an_object_and_an_object_that_spreads_it_certify_side_by_side() {
    assert_certifies(&[&format!(
        "{BALL}\n{SPREADS_BALL}\nball.moved().x + other.moved().twice(5)"
    )]);
}

const SPREADS_BALL: &str = "other = {...ball, twice: program(self, k) do self.x * k done}";

#[test]
fn spreads_that_call_functions_over_their_objects_certify() {
    assert_certifies(&[
        "a = {x: 1, n: 3, both: program(self, o) do {...self, x: o.x} done}\n\
         b = {...a, n: 3, me: program(self) do self done}\n\
         f = program(o) do o.me() done\ng = f(b)\nh = f(b)\nb.x",
        "a = {x: 7}\n\
         b = {...a, both: program(self, o) do {...self, x: o.x} done}\n\
         c = {...a, twice: program(self, k) do self.x * k done, \
         moved: program(self) do {...self, x: self.x + 1} done, peek: program(self) do self.x done}\n\
         b.both(a).both(c).x",
    ]);
}

#[test]
fn a_method_a_spread_adds_takes_its_own_object_again() {
    assert_certifies(&[&format!("{ONE}\n{BOTH}\nb.both(b).both(a).x")]);
}

#[test]
fn a_function_over_an_object_takes_one_a_spread_built() {
    assert_certifies(&[&format!(
        "{ONE}\n{PEEKS}\nf = program(o) do o.peek() done\ng = f(b)\nb.peek()"
    )]);
}

#[test]
fn an_object_a_spread_built_is_used_twice() {
    assert_certifies(&[&format!(
        "{ONE}\n{MOVES}\nb.moved().moved().x + b.moved().x"
    )]);
}

#[test]
fn a_copy_of_an_object_a_spread_built_certifies() {
    assert_certifies(&[&format!(
        "{ONE}\n\
         b = {{...a, me: program(self) do self done, peek: program(self) do self.x done}}\n\
         c = {{...b}}\nc.me().peek()"
    )]);
}

#[test]
fn chains_of_two_and_three_spreads_certify() {
    assert_certifies(&[
        &format!(
            "{ONE}\n{MOVES}\nc = {{...b, peek: program(self) do self.x done}}\n\
             c.moved().peek() + b.moved().x"
        ),
        &format!(
            "{ONE}\n{MOVES}\nc = {{...b, twice: program(self, k) do self.x * k done}}\n\
             d = {{...c, peek: program(self) do self.x done}}\n\
             d.moved().twice(d.moved().peek())"
        ),
        &format!(
            "{ONE}\n{MOVES}\nc = {{...b, me: program(self) do self done}}\n\
             d = {{...c, peek: program(self) do self.x done}}\n\
             d.moved().me().peek() + b.moved().x"
        ),
    ]);
}

#[test]
fn a_chain_of_spreads_with_a_large_receiver_certifies() {
    let source = "a = {x: 7, both: program(self, o) do {...self, x: o.x} done, \
         me: program(self) do self done}\n\
         b = {...a, twice: program(self, k) do self.x * k done}\n\
         c = {...b, peek: program(self) do self.x done, \
         moved: program(self) do {...self, x: self.x + 1} done, n: 3}\n\
         d = {...c, me: program(self) do self done, \
         moved: program(self) do {...self, x: self.x + 1} done, n: 3}\n\
         a.both(b).x + c.both(c).me().peek() + c.moved().moved().x";
    assert_certifies(&[source]);
    assert_wrong_numbers_do_not_certify(source);
}

/// The verifier compares the program's type, an object a spread built, with the certificate's.
#[test]
fn a_wrong_type_of_an_object_a_spread_built_does_not_certify() {
    let source = format!("{ONE}\n{BOTH}\nb.both(b).both(a)");
    assert_certifies(&[&source]);
    let wrong: [(&str, Tamper); 4] = [
        ("an Int", |t| *t = Ty::Int),
        ("a record with a field missing", |t| {
            edit_row(t, &mut |row| drop_field(row, "x"))
        }),
        ("a record with a field of another type", |t| {
            edit_row(t, &mut |row| *field_of(row, "x") = Ty::Str)
        }),
        ("a method with another result", |t| {
            edit_row(t, &mut |row| match field_of(row, "both") {
                Ty::Func(_, result) => *result = Arc::new(Ty::Int),
                other => panic!("a method is a function, not {other:?}"),
            })
        }),
    ];
    for (what, tamper) in wrong {
        let mut checked = check(&source).expect("the program is accepted");
        tamper(&mut checked.typed.root_ty);
        let failure = certify(&checked).expect_err(what);
        assert!(
            matches!(failure, Failure::Recursive(_)),
            "{what}: {failure}"
        );
    }
}

#[test]
fn a_wrong_type_of_a_number_does_not_certify_beside_a_method() {
    let source = format!("{ONE}\n{MOVES}\nb.moved().moved().x + b.moved().x");
    assert_wrong_numbers_do_not_certify(&source);
}

#[test]
fn a_method_result_is_called_with_an_object_of_more_fields() {
    let source = format!("{ONE}\n{BOTH}\nb.both(a).both(b).x");
    assert_certifies(&[&source]);
    assert_wrong_numbers_do_not_certify(&source);
}

#[test]
fn a_method_a_spread_replaces_certifies() {
    let source = format!(
        "{ONE}\n{BOTH}\n\
         c = {{...b, both: program(self, o) do {{...self, x: o.x}} done}}\n\
         b.both(a).both(a).x"
    );
    assert_certifies(&[&source]);
    assert_wrong_numbers_do_not_certify(&source);
}

#[test]
fn a_function_over_an_object_takes_two_whose_method_returns_itself() {
    let source = "a = {x: 1, me: program(self) do self done}\n\
                  b = {me: program(self) do self done}\n\
                  f = program(o) do o.me() done\n\
                  g = f(b)\nh = f(a)\nh.x";
    assert_certifies(&[source]);
    let checked = check(source).expect("the program is accepted");
    let mut ids = Vec::new();
    for_each_node(&checked.root, &mut |e| {
        if !matches!(e.kind, ExprKind::Let { .. }) {
            ids.push(e.id);
        }
    });
    for id in ids {
        let mut tampered = check(source).expect("the program is accepted");
        let Some(t) = tampered.typed.node_types.get_mut(&id) else {
            continue;
        };
        *t = if *t == Ty::Str { Ty::Int } else { Ty::Str };
        assert!(certify(&tampered).is_err(), "node {id:?}");
    }
}

/// The same function beside a spread that adds a method.
#[test]
fn a_function_over_an_object_takes_one_a_spread_added_a_method_to() {
    let source = "a = {x: 1, me: program(self) do self done}\n\
                  b = {...a, peek: program(self) do self.x done}\n\
                  f = program(o) do o.me() done\n\
                  h = f(b)\nb.me().peek()";
    assert_certifies(&[source]);
    assert_wrong_numbers_do_not_certify(source);
}

/// `f`'s parameter has the one method `f` calls, and its arguments have others that take the
/// object.
#[test]
fn a_function_over_an_object_takes_one_with_other_methods() {
    for source in [
        "a = {x: 1, peek: program(self) do self.x done, \
         moved: program(self) do {...self, x: self.x + 1} done}\n\
         b = {...a, n: 3}\n\
         f = program(o) do o.peek() done\ng = f(a)\nh = f(b)\na.moved().peek()",
        "a = {x: 1, me: program(self) do self done, \
         both: program(self, o) do {...self, x: o.x} done}\n\
         b = {...a, n: 3}\n\
         f = program(o) do o.me() done\ng = f(b)\nh = f(a)\nb.x + b.me().both(b).x",
        "a = {x: 1, n: 3}\n\
         b = {...a, pair: program(self) do [self, {...self, x: 2}] done}\n\
         c = {...b, peek: program(self) do self.x done}\n\
         f = program(o) do o.peek() done\ng = f(c)\nh = f(c)\nc.peek() + a.x + b.x",
    ] {
        assert_certifies(&[source]);
        assert_wrong_numbers_do_not_certify(source);
    }
}

#[test]
fn a_chain_of_spreads_that_replace_a_method_certifies() {
    let source = format!(
        "a = {{x: 1, me: program(self) do self done}}\n\
         b = {{...a, me: program(self) do self done, \
         twice: program(self, k) do self.x * k done}}\n\
         c = {{...b, {PAIR}}}\n\
         c.me().x + b.x + b.me().twice(2)"
    );
    assert_certifies(&[&source]);
    assert_wrong_numbers_do_not_certify(&source);
}

/// Written out, the certificate's types come to tens of millions of parts, each listed once.
#[test]
fn a_certificate_with_very_large_types_certifies() {
    let source = format!(
        "a = {{x: 1, both: program(self, o) do {{...self, x: o.x}} done}}\n\
         b = {{...a, peek: program(self) do self.x done, \
         both: program(self, o) do {{...self, x: o.x}} done, x: 7}}\n\
         c = {{...b, {PAIR}, peek: program(self) do self.x done, x: 7}}\n\
         a.both(c).x + c.both(c).both(c).peek()"
    );
    assert_certifies(&[&source]);
    assert_wrong_numbers_do_not_certify(&source);
}

/// Each node the checker typed with a record, a function or a recursive object, typed with
/// another of the same shape. The verifier compares the two: the exporter does not.
#[test]
fn a_wrong_type_of_a_record_a_function_or_an_object_does_not_certify() {
    assert_wrong_shapes_do_not_certify(
        "a = {x: 1, me: program(self) do self done}\n\
         r = {y: 2}\n\
         inc = program(n) do n + 1 done\n\
         inc(r.y) + a.me().x",
    );
}

#[test]
fn a_built_in_that_makes_tasks_certifies_as_a_field_of_an_object_with_a_method() {
    for maker in ["spawn", "channel", "bounded_channel"] {
        for source in [
            format!("o = {{j: {maker}, n: 1, me: program(self) do self done}}\no.me().n"),
            format!("o = {{j: {maker}, n: 1, get: program(self) do self.n done}}\no.get()"),
            format!(
                "o = {{j: {maker}, n: 1, me: program(self) do self done}}\n\
                 p = {{j: {maker}, n: 2, me: program(self) do self done, o: o}}\n\
                 p.me().o.me().n"
            ),
            format!(
                "mk = program(x) do {{j: {maker}, n: x, me: program(self) do self done}} done\n\
                 mk(1).me().n"
            ),
        ] {
            if let Err(failure) = certified(&source) {
                panic!("{source:?} does not certify: {failure}");
            }
        }
    }
    assert_certifies(&[
        "o = {j: spawn, me: program(self) do self done}\n\
         unwrap(o.me()::j(program() do 1 done).receive())",
        "o = {j: channel, me: program(self) do self done}\nc = o.me()::j()\nc.send(1);\nc.receive()",
        "o = {j: bounded_channel, call: program(self, n) do self::j(n) done}\n\
         c = o.call(2)\nc.send(\"a\");\nc.receive()",
    ]);
}

#[test]
fn a_wrong_type_of_an_object_that_holds_a_task_built_in_does_not_certify() {
    for maker in ["spawn", "channel", "bounded_channel"] {
        assert_wrong_shapes_do_not_certify(&format!(
            "a = {{j: {maker}, x: 1, me: program(self) do self done}}\n\
             r = {{y: 2}}\n\
             inc = program(n) do n + 1 done\n\
             inc(r.y) + a.me().x"
        ));
    }
}

/// Definitions that differ only in the numbers of their variables are written with the same
/// names for them, each inside the names of the definitions around it.
#[test]
fn definitions_that_differ_only_in_their_variables_certify() {
    assert_certifies(&[
        "a = {x: 1, me: program(self) do self done}\n\
         b = {x: true, me: program(self) do self done}\n\
         a.me().x + (if b.me().x then 1 else 2 done)",
        "f = fn(r) do {...r, a: 1} done\ng = fn(r) do {...r, d: \"s\"} done\n\
         f({b: 1}).b + f(g({c: 2})).c",
        "outer = fn(x) do\n  pair = fn(y) do [{v: x}, {v: y}] done\n  also = fn(y) do [{v: y}, {v: x}] done\n\
         \x20 [pair(x), also(x)]\ndone\nouter(1);\nouter(\"s\")",
        "twice = program(f, x) do f(f(x)) done\nalso = program(f, x) do f(f(x)) done\n\
         n = twice(program(a) do a + 1 done, 1)\nalso(program(s) do s done, \"s\")",
    ]);
}

fn assert_wrong_shapes_do_not_certify(source: &str) {
    let checked = check(source).expect("the program is accepted");
    certify(&checked).expect("the program certifies");
    let mut nodes = Vec::new();
    for_each_node(&checked.root, &mut |e| {
        // A block's own type and a foreign declaration's are not read: the first is its last
        // value's, and the second is the signature as declared.
        let unread = matches!(e.kind, ExprKind::Let { .. } | ExprKind::Foreign { .. });
        if let Some(t) = checked.typed.node_types.get(&e.id).filter(|_| !unread) {
            nodes.push((e.id, shape(t)));
        }
    });
    for wanted in [Shape::Record, Shape::Function, Shape::Object] {
        let ids: Vec<_> = nodes.iter().filter(|(_, s)| *s == wanted).collect();
        assert!(!ids.is_empty(), "no node holds a {wanted:?}");
        for (id, _) in ids {
            let mut tampered = check(source).expect("the program is accepted");
            let t = tampered.typed.node_types.get_mut(id).expect("a typed node");
            retype(t);
            let failure = certify(&tampered).expect_err("a wrong type");
            assert!(
                matches!(failure, Failure::Verify(_) | Failure::Recursive(_)),
                "node {id:?}, a {wanted:?}: {failure}"
            );
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Shape {
    Record,
    Function,
    Object,
    Other,
}

fn shape(t: &Ty) -> Shape {
    match t {
        // The record of a tag's several values is not read: each value's type is.
        Ty::Record(Row::Extend { label, .. }) if label == "0" => Shape::Other,
        Ty::Record(_) => Shape::Record,
        Ty::Func(..) => Shape::Function,
        Ty::Rec(_, body) if matches!(**body, Ty::Record(_)) => Shape::Object,
        _ => Shape::Other,
    }
}

/// A function with another result, or a record whose first field is a `String`.
fn retype(t: &mut Ty) {
    match t {
        Ty::Func(_, result) => *result = Arc::new(Ty::Str),
        _ => edit_row(t, &mut |row| match row {
            Row::Extend { field, .. } => *field = Arc::new(Ty::Str),
            other => panic!("a record with a field, not {other:?}"),
        }),
    }
}

/// The program's value and each node the checker typed `Int`, typed `String` instead. A `let`
/// expression's own type is not read.
fn assert_wrong_numbers_do_not_certify(source: &str) {
    let checked = check(source).expect("the program is accepted");
    let mut ids = Vec::new();
    for_each_node(&checked.root, &mut |e| {
        let block = matches!(e.kind, ExprKind::Let { .. });
        if !block && checked.typed.node_types.get(&e.id) == Some(&Ty::Int) {
            ids.push(e.id);
        }
    });
    assert!(!ids.is_empty());
    for id in ids {
        let mut tampered = check(source).expect("the program is accepted");
        tampered.typed.node_types.insert(id, Ty::Str);
        assert!(certify(&tampered).is_err(), "node {id:?} as a String");
    }
    let mut tampered = check(source).expect("the program is accepted");
    tampered.typed.root_ty = Ty::Str;
    assert!(certify(&tampered).is_err(), "the program as a String");
}

fn edit_row(t: &mut Ty, edit: &mut dyn FnMut(&mut Row)) {
    match t {
        Ty::Rec(_, body) => edit_row(Arc::make_mut(body), edit),
        Ty::Record(row) => edit(row),
        other => panic!("an object is a record, not {other:?}"),
    }
}

fn field_of<'r>(row: &'r mut Row, name: &str) -> &'r mut Ty {
    let Row::Extend {
        label, field, rest, ..
    } = row
    else {
        panic!("no field {name} in {row:?}");
    };
    if label == name {
        Arc::make_mut(field)
    } else {
        field_of(Arc::make_mut(rest), name)
    }
}

fn drop_field(row: &mut Row, name: &str) {
    let Row::Extend { label, rest, .. } = row else {
        panic!("no field {name} in {row:?}");
    };
    if label == name {
        *row = (**rest).clone();
    } else {
        drop_field(Arc::make_mut(rest), name);
    }
}

type Tamper = fn(&mut Ty);

const ONE: &str = "a = {x: 1}";
const BOTH: &str = "b = {...a, both: program(self, o) do {...self, x: o.x} done}";
const PAIR: &str = "pair: program(self) do [self, {...self, x: 2}] done";
const PEEKS: &str = "b = {...a, peek: program(self) do self.x done}";
const MOVES: &str = "b = {...a, moved: program(self) do {...self, x: self.x + 1} done}";

#[test]
fn every_program_quoted_in_the_other_test_directories_certifies() {
    let failures = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(uncertified_test_programs)
        .unwrap()
        .join()
        .unwrap();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

fn uncertified_test_programs() -> Vec<String> {
    let mut seen = HashSet::new();
    let mut accepted = 0;
    let failures = other_test_programs()
        .into_iter()
        .filter(|source| seen.insert(source.clone()))
        .filter_map(|source| {
            let verdict = check_under_a_host(&source)?;
            accepted += 1;
            let refused = verdict.err()?;
            Some(format!("{}\n{source}", refused.labels[0].message))
        })
        .collect();
    assert!(accepted > 1_000, "only {accepted} programs were read");
    failures
}
