# ADR 0012 — Built-in constraints live on type variables; mono derives `==`, `print` and record arithmetic as plain MIR functions

- Status: accepted (2026-11-03)
- Context: Phase 8 (built-in constraints), `docs/plan.md` ("Built-in constraints",
  "No user-defined operator overloading"), ADR 0010 (layout identity),
  `docs/mir.md`.

## Decision

### The checker carries three constraints on variables

`eq` (no function anywhere inside), `appendable` (`String` or a list) and
`numeric` (`Number`, or a record whose fields are all `numeric`) are held in two
side tables on the inferer, `kinds` for type variables and `row_kinds` for row
variables. They never appear in a type or a scheme.

- Binding a variable removes its constraints and checks them against the type it
  is bound to, recursively through records, variants and `μ` bodies. A variable
  inside that type takes the constraint on; an open row hands it to every field
  it later gains (`rewrite_row`) and to its tail.
- Two constrained variables unify by moving the first's constraints onto the
  second, so they intersect. `numeric` and `appendable` exclude each other.
- `instantiate` copies the constraints of a scheme's variables onto the fresh
  ones, so `add = program(a, b) do a + b done` is polymorphic over every
  `numeric` type and checks each call.
- `appendable` on a variant means its tags are only `Empty` and `Link`; the
  payload shape is not checked. No surface syntax applies it yet (`join` will).
- A violation is a spanned error that names the constraint in plain words
  ("can't compare functions with `==`", "`+` needs numbers or records of
  numbers, but this is `Bool`"). It names the operator when found at the
  operator, and says "arithmetic" when found later at a call.
- `< <= > >=` stay `Number`-only.

### Mono derives the per-type functions; the backends learn two nodes

`==`/`!=`, the printer behind `print`, and field-wise `+ - * /` on records are
ordinary MIR functions built from a ground type (`mir/src/mono/structural.rs`),
so the interpreter and every backend run them unchanged. Each is memoized on the
canonical form of its type (`canon::canonical`), registered before its body is
built, so a recursive type reuses the function it is in the middle of building
and derivation terminates. Where the shape allows it the recursive call is a
`TailCall` (the last field of a payload, the tail of a list), so comparing or
printing a long list uses constant stack. Printing a list writes `[1, 2, 3]`
through a second function for "the rest of the list", so it is iterative too.

Two MIR nodes cover what a function cannot express:

- `StrEq(a, b)` compares two strings by bytes; both operands are borrowed.
- `Write(..)` appends to the host's current output line (`Number`, `Str`, `Lit`)
  or ends it (`End`). The wasm module imports `write_number`, `write_string`,
  `write_end` and `write_int` only when it uses `Write`, after the `print_*` imports. The
  existing root `print_*` imports are unchanged: each still prints one line.

`print` is a builtin HIR node (`ExprKind::Builtin`), resolved when the name is
not otherwise bound, so a user definition replaces it with a warning. A call
becomes a direct call to the printer for the argument's type; a use as a value
becomes a closure over it.

## Consequences

- Strings print raw at the top level and quoted inside a record, variant or
  list. Functions print as `<function>`, `Unit` as `Unit`.
- Records print with labels in layout (sorted) order.
- `print` is a normal `Unit`-returning call, so the RC pass and the "erase Unit
  values, keep calls" rule preserve it with no effect marker.

## Amendment (2026-11-23): `/` is decided like `+`

The checker used to decide `/` at the operator, from the operand types it had
seen so far: a record on either side fixed record division, anything else fixed
`Float`. So the verdict depended on unification order:
`(program(a) do a / a done)({x: 1.0})` was refused, while `{x: 1.0} / {x: 3.0}`
was accepted, although both type.

`/` now joins its operands the way `+` does (`join_operands`), with a sort of its
own. A `Quot` variable (`Kind::Quot`) stands for the type of a quotient: it
settles to `Float`, or to a record whose fields are all `Quot`. `Quot` is finer
than `Numeric` (every quotient type is a number) and incomparable with `Literal`,
because a numeral may be an `Int` and a quotient may not; a `Literal` and a
`Quot` variable that unify meet at `Float`. The operator then yields the joined
type, and an `Int` operand still converts to `Float` where the join is `Float`
(ADR 0017). The checker therefore accepts and rejects `/` the same in either
statement order.

A function whose operands stay open is polymorphic over the quotient types:
`program(a, b) do a / b done` now prints as `(t4, t4) -> t4` with `t4` a `Quot`
variable, where it printed `(Number, Number) -> Number` before. A program whose
operands are concrete types prints as it did.

## Amendment (2026-12-03): a run-once program's final value prints like `print`

The runtime used to print a final value only when it was a number, a boolean
or a string; any other pointer-valued root was dropped silently. Mono now
wraps such a root in a call of the prelude's `print` at the root's type (first
the derived printer for its type, then, as the amendment below records, the
prelude's own), so a record, list, tag or function prints exactly as
`print` would and the entry returns `Unit`. Every backend then agrees without a
change of its own: the interpreter, wasm (wasmtime, WAMR, the web worker), and
the native backend see a `Unit` root and a `Write` sequence. A `Unit` final
value still prints nothing, so a program that ends in `print(x)` or a loop does
not print an extra line. An interactive program is unaffected: its root is the
record of `init`, `update` and `draw`, which the host takes (ADR 0015).

## Amendment (2026-12-03): `print` is goat code over `describe`

`print` is no longer a builtin node. The compiler provides one reflective
builtin, `describe : a -> Value`, and four monomorphic output builtins that are
the MIR `Write` nodes: `write_text(String)`, `write_number(Number)`,
`write_whole(Int)` and `end_line()`. `Value` is a prelude tag group (`ValNumber`,
`ValWhole`, `ValText`, `ValBool`, `ValUnit`, `ValItems`, `ValFields`, `ValTag`,
`ValFunction`), and `print` is defined in `prelude/prelude.goat` as `describe`
followed by a `match` that writes the value with the write builtins. The
owner asked for it: print should not be magic, and as much of goat as possible
should be goat.

- **Mono derives `describe`** per ground type exactly as it derived the
  printer: a plain MIR function memoized on the canonical type, so a recursive
  type reuses the function it is building. A list becomes `ValItems`, a record
  `ValFields` in layout (sorted) order, a positional record a `ValTag` named
  `""`, a tag `ValTag` with its payload slots, and a function `ValFunction`.
  The elements of a list are described onto a reversed list by a tail-calling
  loop and reversed by another, so a long list still uses constant stack.
- **Output is byte-identical.** The rules in Consequences are now in the
  prelude's `write_value`: a top-level string is raw, a nested one quoted,
  records print labels in sorted order, a function `<function>`, `Unit` `Unit`.
  `Int` goes through `write_whole` and `Number` through `write_number`, the same
  `Write::Number` node as before, so whole numbers print as they did.
- **`print` is shadowed as any prelude name is.** A user definition replaces it
  with the same warning.
- **The final value calls the prelude's `print`.** Mono instantiates the
  prelude `print` at the root's ground type, as a call of it would, and the
  derived `print_fn` is gone: goat has one printer, written in goat. The checker
  keeps `print` through pruning when the root's type is a record, variant or
  function, since nothing else would reach it. A prelude with no `print` drops
  such a root.
- **Mono fuses `write_value(describe(x), nested, [])`** with a literal `nested`
  into the derived writer of `x`'s type (`show`), so `print` never builds the
  `Value`. The prelude is the definition and the fusion only changes how it
  runs: `mir/tests/fused_print.rs` holds the two to the same text over a corpus,
  using `mono_unfused`, which leaves the call as written. It restores the old
  printer's speed and its depth (~8180 nested `Cons` groups on wasm against
  ~6500 through `describe`). A `nested` flag that is not a literal, or a
  non-empty `closers`, runs the prelude code.
- **The tags carry a `Val` prefix** because tags share one global namespace
  (`Text` is already a host tag; `Nothing` is a name a program is likely to
  declare), as `Dict`'s do.
- **The calculus gains no rule.** `describe` is one constant `forall a. a ->
  Value`; the write builtins are constants into `Unit`. All are builtins the
  differential corpus already skips.

Rejected: a shape-matching `match` over any type (a typecase), so that `print`
could be written without a builtin. Each arm would need the scrutinee refined to
that arm's type, which cannot be inferred without annotations (the
owner has ruled annotations out), and it would be the one non-exhaustive
`match` outside the closed groups. A reflective constant that returns a closed
group keeps every `match` exhaustive and every typing rule as it was.

Cost: a program that calls `describe` itself builds the whole `Value`; `print`
does not, because of the fusion above.

## Amendment (2026-12-22): a whole number may be divided in either statement order

`/` makes an operand that is still a variable a `Float` where it stands, so a later statement
that needs an `Int` there failed, while the same statements the other way round were accepted.
A program rejected after `/` has done that is now inferred a second time, with each such demand
waiting until a binding generalizes over the operand, or the program ends.

The typing rule is unchanged: an `Int` operand of `/` is converted to a `Float`, and the result
is a `Float`. The second run only happens on a rejection, so every program the first run accepts
keeps its types. Deciding every `/` late instead would give some accepted programs, whose type
already differs between statement orders, the other order's type, and a caller accepted today
could then be rejected.

- **Both runs fail.** The second run's errors are reported when they are some of the first's, so
  an unrelated mistake is not reported beside a clash that only the early demand made. Otherwise
  the first run's are.
- **The second run does not add to #1401.** Where a quotient's variable would be
  solved as an `Int`, it solves the widening flows again with the variable as a `Float`, so a slot
  the quotient flows into is a `Float` as well. The first run does not: it accepts some programs
  that fail MIR verification when called (#1401), and solving again would refuse a few of them.
- **Cost.** A rejected program that divides an undecided operand is inferred twice. A numeral
  operand never waits, since nothing else can use it, so the second run's waiting operands are
  those a function in progress has not decided yet, and those of top-level statements.
- **A `Float` parameter.** An argument to one, as in `sqrt(x)`, is decided at the call, with the
  same effect. A program still rejected once its divisions wait is inferred a third time with
  each such argument waiting too, on the same list, and becoming a `Float` at the first binding
  where nothing in scope mentions it. The call rule is unchanged: an `Int` argument is converted.
  Waiting at the calls in the second run instead would change the type of some programs that run
  accepts. So a program may be inferred three times, and only a rejected one more than once.
- **Not covered.** Two parameters that nothing is known about are unified where they are joined,
  as in `[x, y]`. The flows of an inner function, or of a named value such as `r = [x, w]`, are
  solved when it is generalized, even those of an outer variable. Both can still make a verdict
  or a type depend on statement order.

## Amendment (2026-12-22, later): numbers are decided once, late

This replaces the reruns of the amendment above. A rejected program is no longer inferred again:
the checker decides each number once, after the statements that could say more about it, so
statement order changes no verdict, type or message.

- **`/` and `Float` parameters record flows.** A scalar operand of `/` that is still a variable
  flows into `Float`, as an argument to `sqrt` does, and as an item flows into its list's slot.
  Nothing is unified or narrowed at the operator.
- **Two unknowns record flows.** Where `[x, y]` or `x == y` meets two variables that may be
  numbers, each flows into a fresh slot instead of becoming the other. They are unified later
  only if no number reaches either.
- **A binding decides only what is its own** (`checker/src/infer/settle.rs`). Flows and divisions
  that share a variable form a set. A set touching a variable that something in scope still
  mentions, or one inside a receiver's record, passes outward whole. A division one of whose
  operands or whose result is already a number is divided at once, since nothing later changes
  that.
- **A divided parameter nothing makes whole is a `Float`.** A variable that reaches a `/` and that
  no number flows into is a `Float`. One that no flow but `/`'s own touches is left a variable of
  kind `Quot`, which a scalar can only satisfy as a `Float`. So it still shows as a letter, as in
  `(a) -> Number`, and a whole number given where it cannot be converted is refused with the
  message about `/`.

The typing rules are unchanged; which of their typings the checker picks changes.

**What is newly refused** (the owner approved it, 2026-12-22). A parameter that is divided and
shares a list with a whole number is a `Float` in either order, so the list is one of `Float`s:

```goat
w = round(2.5)
f = program(x) do
  r = [x, w]
  s = x / 2
  r
done
print(item([7, 8, 9], item(f(1), 0)))
```

This was accepted with the list first, and is now refused at `item(f(1), 0)`, a `Float` where an
`Int` is needed. In exchange `f(2.5)` is accepted.
