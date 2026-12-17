//! Record arithmetic writes its result into an operand nothing else holds, and
//! a record read only through its fields is released as soon as they are
//! loaded. Every program runs through the interpreter and through wasm under
//! wasmtime, which must print the same lines and leave no heap object live. A
//! shared operand must come out unchanged. Floats print without a `.0`.

use conformance::Runtime;
use conformance::run;

/// The lines as one program, a `;` after each `print` that another line follows.
fn program(lines: &[&str]) -> String {
    let last = lines.len() - 1;
    lines
        .iter()
        .enumerate()
        .map(|(i, line)| {
            let sep = if i < last && line.starts_with("print(") {
                ";"
            } else {
                ""
            };
            format!("{line}{sep}\n")
        })
        .collect()
}

const PARTICLES: &str = "spawn = program(i, acc) do
  if i == 0 then acc else
    spawn(i - 1, link({p: {x: i * 1.0, y: 0.5}, v: {x: 1.0, y: 2.0}}, acc))
  done
done
step = program(q) do
  p = q.p + q.v
  v = q.v * {x: 0.5, y: 0.5}
  {p: p, v: v}
done";

fn a_shared_operand_is_left_unchanged(runtime: Runtime) {
    let src = program(&[
        "a = {x: 1.0, y: 2.0}",
        "b = {x: 3.0, y: 4.0}",
        "c = a + b",
        "print(a)",
        "print(b)",
        "print(c)",
        "print(a + b)",
    ]);
    assert_eq!(
        run(runtime, &src),
        "{x: 1, y: 2}\n{x: 3, y: 4}\n{x: 4, y: 6}\n{x: 4, y: 6}"
    );
}

fn an_operand_added_to_itself_is_not_overwritten_while_it_is_read(runtime: Runtime) {
    let src = program(&["a = {x: 1.0, y: 2.0}", "print(a + a)", "print(a)"]);
    assert_eq!(run(runtime, &src), "{x: 2, y: 4}\n{x: 1, y: 2}");
    let src = "f = program(r) do r * r done\nprint(f({x: 3.0, y: 4.0}))";
    assert_eq!(run(runtime, src), "{x: 9, y: 16}");
}

fn a_nested_record_sum_keeps_a_shared_inner_record(runtime: Runtime) {
    let src = program(&[
        "inner = {x: 1.0, y: 2.0}",
        "a = {p: inner, n: 1.0}",
        "b = {p: {x: 10.0, y: 20.0}, n: 2.0}",
        "print(a + b)",
        "print(inner)",
        "print(a)",
    ]);
    assert_eq!(
        run(runtime, &src),
        "{n: 3, p: {x: 11, y: 22}}\n{x: 1, y: 2}\n{n: 1, p: {x: 1, y: 2}}"
    );
}

fn a_step_over_a_list_that_is_kept_leaves_the_list_intact(runtime: Runtime) {
    let src = program(&[
        PARTICLES,
        "ps = spawn(3, [])",
        "a = change_each(ps, step)",
        "b = change_each(ps, step)",
        "print(a == b)",
        "print(ps == a)",
        "print(ps)",
    ]);
    let out = run(runtime, &src);
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(&lines[..2], ["true", "false"]);
    assert!(lines[2].contains("p: {x: 1, y: 0.5}"), "{out}");
}

fn a_step_over_a_list_that_is_not_kept_computes_the_same_values(runtime: Runtime) {
    let src = program(&[PARTICLES, "print(change_each(spawn(2, []), step))"]);
    assert_eq!(
        run(runtime, &src),
        "[{p: {x: 2, y: 2.5}, v: {x: 0.5, y: 1}}, {p: {x: 3, y: 2.5}, v: {x: 0.5, y: 1}}]"
    );
}

fn fields_read_in_a_branch_and_outside_it_agree(runtime: Runtime) {
    let src = program(&[
        "pick = program(q, flag) do",
        "  a = q.p + q.v",
        "  if flag then a + q.p else a + q.v done",
        "done",
        "q = {p: {x: 1.0, y: 1.0}, v: {x: 2.0, y: 3.0}}",
        "print(pick(q, true))",
        "print(pick(q, false))",
        "print(q)",
    ]);
    assert_eq!(
        run(runtime, &src),
        "{x: 4, y: 5}\n{x: 5, y: 7}\n{p: {x: 1, y: 1}, v: {x: 2, y: 3}}"
    );
}

fn a_record_of_constants_is_one_cell_that_nothing_writes_into(runtime: Runtime) {
    let src = program(&[
        "bump = program(i) do",
        "  base = {x: 1.0, y: 2.0}",
        "  base + {x: i * 1.0, y: 0.5}",
        "done",
        "keep = program(i) do {...{n: 7, ok: true, x: 1.5}, n: i} done",
        "print(bump(1))",
        "print(bump(2))",
        "print(keep(3))",
        "print(keep(4))",
        "print({n: 7, ok: true, x: 1.5})",
        "print({x: 1.0, y: 2.0} * {x: 3.0, y: 3.0})",
    ]);
    assert_eq!(
        run(runtime, &src),
        "{x: 2, y: 2.5}\n{x: 3, y: 2.5}\n{n: 3, ok: true, x: 1.5}\n{n: 4, ok: true, x: 1.5}\n\
         {n: 7, ok: true, x: 1.5}\n{x: 3, y: 6}"
    );
}

conformance::suite!(Wasmtime Native; a_shared_operand_is_left_unchanged an_operand_added_to_itself_is_not_overwritten_while_it_is_read a_nested_record_sum_keeps_a_shared_inner_record a_step_over_a_list_that_is_kept_leaves_the_list_intact a_step_over_a_list_that_is_not_kept_computes_the_same_values fields_read_in_a_branch_and_outside_it_agree a_record_of_constants_is_one_cell_that_nothing_writes_into);
