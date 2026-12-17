//! Which entries a binding decides absent depends on the held equations, never on
//! the order of the statements that hold them (#667). Each program here is checked
//! in both orders of two independent statements; the types are the ones the
//! extracted Coq algorithm W gives.

use goat_testkit::turtle::check_with_prelude;

fn verdict(source: &str) -> Result<String, String> {
    match check_with_prelude("", source) {
        Ok(checked) => Ok(checked.typed.show(&checked.typed.root_ty)),
        Err(errors) => Err(errors
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ")),
    }
}

/// `head`, then `first` and `second` in each order, then `tail`.
fn both_orders(head: &str, first: &str, second: &str, tail: &str) -> [String; 2] {
    [
        format!("{head}{first}\n {second}\n{tail}"),
        format!("{head}{second}\n {first}\n{tail}"),
    ]
}

fn accepted_alike(head: &str, first: &str, second: &str, tail: &str) -> String {
    let [one, two] = both_orders(head, first, second, tail);
    let ty = verdict(&one).unwrap_or_else(|e| panic!("{one}\n{e}"));
    assert_eq!(verdict(&two), Ok(ty.clone()), "{two}");
    ty
}

fn refused_alike(head: &str, first: &str, second: &str, tail: &str) {
    for source in both_orders(head, first, second, tail) {
        assert!(verdict(&source).is_err(), "{source}");
    }
}

/// A value that is a bare variable another value of the same entry holds: the
/// entry would hold itself, so it goes absent.
mod a_value_holds_another {
    use super::*;

    #[test]
    fn a_record_around_the_other_value() {
        let ty = accepted_alike(
            "f = program(u, q) do ",
            "a = {...q, k: u}",
            "b = {...q, k: {l: u}}",
            " q done\nf",
        );
        assert_eq!(ty, "(a, {…}) -> {…}");
    }

    #[test]
    fn a_record_around_the_spread_value() {
        accepted_alike(
            "f = program(w, q) do ",
            "a = {...w, k: {m: q}}",
            "b = {...w, k: q}",
            " w done\nf",
        );
    }

    #[test]
    fn a_tag_around_the_other_value() {
        let ty = accepted_alike(
            "tag Box = Wrap(_)\nf = program(w, q) do ",
            "v2 = {...w, k: Wrap(q)}",
            "v3 = {...w, k: q}",
            " v3 done\nf",
        );
        assert!(!ty.contains("Box"), "{ty}");
    }

    #[test]
    fn a_tag_on_a_second_label() {
        let ty = accepted_alike(
            "tag Box = Wrap(_)\nf = program(u, w, q) do v0 = if true then Wrap(u) else Wrap(q) done\n v1 = {...w, l: v0}\n ",
            "v2 = {...v1, k: v0}",
            "v3 = {...v1, k: q}",
            " v3 done\nf",
        );
        assert!(!ty.starts_with("(Box"), "{ty}");
    }
}

/// Two optional entries whose values differ only below the top cannot both
/// hold, so the `let` that frees them decides them absent together, in either
/// order and whenever a field is read.
mod values_that_differ_below_the_top {
    use super::*;

    #[test]
    fn a_field_read_before_the_spreads() {
        let ty = accepted_alike(
            "f = program(u, q) do x = u.l\n ",
            "a = {...q, k: u}",
            "b = {...q, k: {l: u}}",
            " q done\nf",
        );
        assert_eq!(ty, "({l: a, …}, {…}) -> {…}");
    }

    #[test]
    fn a_field_read_after_the_spreads() {
        let ty = accepted_alike(
            "f = program(u, q) do ",
            "a = {...q, k: u}",
            "b = {...q, k: {l: u}}",
            " x = u.l\n q done\nf",
        );
        assert_eq!(ty, "({l: a, …}, {…}) -> {…}");
    }

    #[test]
    fn two_scalars_under_one_label() {
        let ty = accepted_alike(
            "f = program(u, q) do ",
            "a = {...q, k: {l: 1}}",
            "b = {...q, k: {l: true}}",
            " q done\nf",
        );
        assert_eq!(ty, "(a, {…}) -> {…}");
    }

    #[test]
    fn a_call_that_needs_the_field_is_refused() {
        refused_alike(
            "f = program(u, q) do ",
            "a = {...q, k: {l: 1}}",
            "b = {...q, k: {l: true}}",
            " q done\nf({k: {l: 1}}, {k: {l: true}})",
        );
    }

    #[test]
    fn a_read_of_the_field_is_refused() {
        refused_alike(
            "f = program(u, q) do ",
            "a = {...q, k: {l: 1}}",
            "b = {...q, k: {l: true}}",
            " y = q.k\n q done\nf",
        );
    }
}

/// A loop through `u.k` (optional) and `v0.k` (required), joined by `w.k`'s two
/// values: only `u.k` is an optional step on it, so only `u.k` is cut.
mod a_loop_through_one_optional_entry {
    use super::*;

    const HEAD: &str = "f = program(u, w, q) do v0 = {...w, k: q}\n ";
    const V1: &str = "v1 = {...u, k: v0}";
    const V2: &str = "v2 = {...w, k: u}";

    #[test]
    fn the_type_is_the_same_in_both_orders() {
        accepted_alike(HEAD, V1, V2, " v1 done\nf");
    }

    #[test]
    fn u_lacks_k_in_both_orders() {
        refused_alike(HEAD, V1, V2, " v1 done\nf({k: {k: 1}}, {}, 1)");
    }

    #[test]
    fn w_keeps_k_in_both_orders() {
        accepted_alike(HEAD, V1, V2, " v1 done\nf({}, {k: {}}, {})");
    }
}

/// The loop runs through a variable two equations share: `w.k` is both `q` and
/// `u`, and `q.l` is `u`.
#[test]
fn a_loop_through_a_shared_variable() {
    accepted_alike(
        "f = program(u, w, q) do v0 = {...w, k: q}\n ",
        "v1 = {...w, k: u}",
        "v2 = {...q, l: u}",
        " v3 = {...u, k: 1}\n {f0: u, f1: w, f2: q, f3: v0, f4: v1, f5: v2, f6: v3} done\nf",
    );
}

/// Every order of three spreads over the parameters gives one verdict, for the
/// function and for each call. The spreads mention only parameters, so any order
/// is a valid program.
#[test]
fn every_order_of_three_spreads_agrees() {
    const BASES: [&str; 3] = ["u", "w", "q"];
    const LABELS: [&str; 2] = ["k", "l"];
    const VALUES: [&str; 8] = [
        "u", "w", "q", "{m: u}", "{m: w}", "{k: q}", "Wrap(u)", "Wrap(q)",
    ];
    const CALLS: [&str; 5] = [
        "f",
        "f({}, {}, {})",
        "f({k: {}}, {k: {}}, {})",
        "f({}, {k: {}, l: {}}, {k: {}})",
        "f({l: {}}, {}, {k: {}, l: {}})",
    ];
    const ORDERS: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = |n: usize| {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((seed >> 33) as usize) % n
    };
    for _ in 0..200 {
        let spreads: Vec<String> = (0..3)
            .map(|at| {
                format!(
                    "v{at} = {{...{}, {}: {}}}",
                    BASES[next(3)],
                    LABELS[next(2)],
                    VALUES[next(VALUES.len())]
                )
            })
            .collect();
        let program = |order: [usize; 3], call: &str| {
            let body: Vec<&str> = order.iter().map(|&at| spreads[at].as_str()).collect();
            format!(
                "tag Box = Wrap(_)\nf = program(u, w, q) do {}\n {{a: u, b: w, c: q, d: v0, e: v1, g: v2}} done\n{call}",
                body.join("\n ")
            )
        };
        for call in CALLS {
            let reference = verdict(&program(ORDERS[0], call)).is_ok();
            for order in &ORDERS[1..] {
                let source = program(*order, call);
                assert_eq!(verdict(&source).is_ok(), reference, "{source}");
            }
        }
    }
}

/// An entry whose only loop ran through an entry already decided absent stays open.
mod a_cut_entry_closes_the_loop {
    use super::*;

    const SPREADS: &str = "f = program(u, q) do v0 = {...q, k: q}\n v1 = {...q, k: u}\n v2 = {...u, k: v0}\n v2 done\nf";

    #[test]
    fn the_inner_entry_stays_open() {
        assert_eq!(
            verdict(SPREADS),
            Ok("({k: {k: {…}, …}, …}, {…}) -> {k: {k: {…}, …}, …}".into())
        );
    }

    #[test]
    fn a_call_that_needs_the_entry_is_accepted() {
        let call = format!("{SPREADS}({{k: {{k: {{}}}}}}, {{}})");
        assert_eq!(verdict(&call), Ok("{k: {k: {}}}".into()));
    }
}
