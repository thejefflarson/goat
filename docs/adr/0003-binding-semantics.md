# ADR 0003 — Binding semantics: functions recurse as a group, values shadow

- Status: accepted (2026-11-01)
- Context: Phase 0 / name resolution, `docs/plan.md`

## Context

`name = value  rest` is goat's only binding form. Two requirements pull in
opposite directions:

- A function must see its own name so it can recurse (`fib`), and two functions
  must see each other so they can be mutually recursive (`is_even`/`is_odd`) —
  ideally with no ceremony and no ordering constraint.
- A value binding should let a kid write `score = score + 1`, meaning "a new
  `score` from the old one" (shadowing), not a meaningless self-reference.

These cannot both hold for one namespace: if every name is visible everywhere in
a scope (needed for order-free mutual recursion), then `score + 1` on the
right of `score = …` is ambiguous. ML resolves this with an explicit
`let rec … and …`; Haskell makes every group recursive and has no sequential
`let`. Rust keeps two namespaces: `fn` items are an order-free recursive group,
`let` is sequential with shadowing. We take Rust's split.

## Decision

- A binding is **recursive exactly when its value is a `program(...)` literal.**
- **All function bindings in a scope form one mutually-recursive group:** the
  names are bound before any of their bodies are resolved, so functions may call
  each other (and themselves) regardless of definition order, with no keyword.
- **Value bindings are sequential and shadow:** a non-function binding's value
  is resolved in the enclosing scope, so `x = x + 1` reads the previous `x`.
- A function body sees every function in its scope (the whole group, order-free),
  plus the value bindings that **textually precede it** — not value bindings
  introduced after it. Name resolution stays static. (Ratified from the initial
  "where its group begins" wording to this more permissive, intuitive rule —
  you see what is above you — which the implementation adopts.)

## Consequences

- `fib` (self-recursion) and `is_even`/`is_odd` (mutual recursion) work with no
  ceremony and no ordering constraint.
- `score = 1  score = score + 1  score` evaluates to 2 (shadowing). A kid's
  imperative-looking update does the intuitive thing.
- `score = score + 1` with no earlier `score`, and a self-referential value like
  `ones = Link(1, ones)`, are plain `unknown name` errors — honest, since goat
  is strict and cannot build such a value anyway.
- This **replaces** the plan's Phase-0 item "reject recursive bindings whose
  value is not a `program(...)`": under these semantics such a binding is not
  recursive, so there is nothing to reject — it shadows or is an unbound name.
- Lowering does a per-scope pre-pass binding the `program`-valued names before
  resolving bodies; value bindings are still lowered in order.
- Strengthens ADR 0002's no-cycle story: a value binding cannot name itself, so
  reference cycles in data are unconstructable; only functions self-reference,
  and (Phase 4) a closure references its binding via `env`, never storing itself.
- Order-free functions leave one hole name resolution cannot see: a function can
  read a value defined above it that is still unbound when the function runs
  (`f = program() do g() done  x = f()  m = 5  g = program() do m done`). The
  checker rejects a use of a function, as a call or as a value, while any value
  it captures (directly or through the functions it calls) has not yet been
  bound. Defining such a function is fine; only running or taking it early is
  not.
- Out of scope: cross-scope mutual recursion and recursive *values* (lazy
  `letrec` over data) remain unsupported.
- A value binding between the members of a recursive group does not fix their
  types. The checker infers and generalizes the whole group first, pulling in
  the later members and the values they read, then types the value, as if the
  group were a `letrec` hoisted above it. So `show = program(x) do describe(x)
  done  n = show(5)  describe = program(x) do x done  describe("hi")` checks:
  `n` uses the generalized `show`. When a member reads the value that calls the
  group (`describe` reading `n`), the group cannot be typed first; that is the
  use-before-definition error above, now also what the checker reports when it
  cannot reorder.

## Amendment (2026-12-22): generalize by call cycle

Names are still one order-free group: every function sees every function of its
scope. Generalization is finer. The checker generalizes together only the
functions that call each other (the strongly connected components of the use
graph), and infers a function after the groups it uses are generalized, wherever
they are written.

Joining every function that merely mentions a later one made verdicts depend on
definition order: a caller that joined a waiting group fixed its monotype, so
moving one definition could accept or reject the program.

- A function outside a cycle may use a function at any number of types.
- Within a cycle, each member has one type, as before.
- Every use of a binding is a name in the source, so the groups and the order
  are known before inference starts, and both are computed in linear time.
- The calculus is unchanged: the program is a `letrec` per group, nested in the
  order of use, which `T-Letrec` already types.
- Value bindings are still inferred in source order. A value pulls up the
  functions it uses, with what those read, and nothing else.

The Rocq denotation (`proofs/Syntax/Denotation/`) does not group by call cycle:
it puts every function whose group opens at the same place into one `letrec`. It
states which term a program denotes and evaluates alike; typing of accepted
programs rests on the certificate (ADR 0045), which is read with the finer
groups.

## Amendment (2026-12-22): a statement does not end the group

The functions of a scope are one group however many statements stand between
them. A function may call one written after a `;`, and a `;` between two
functions gives the same verdict and output as a value binding there.

The group's names are bound at the scope's first function (superseded by the
2026-12-23 amendment, which binds them at the top of the block):

- **A function wins over an earlier value of the same name.** A value bound
  before the scope's first function is hidden from that function on, so in
  `x = 1  a = program() do x done  x = program() do 2 done`, `a` reads the
  function `x`. A value bound after the first function shadows from where it is
  written, like any value.
- **A name defined twice.** The first definition is the group's member: every
  function written before the second one sees the first, even across a
  statement. The second definition shadows it from where it is written, for
  what follows.
- A later function also wins over a name from an enclosing scope or the prelude.

The Rocq denotation follows the same rules (`proofs/Syntax/Denotation/Blocks.v`).
It reads a block as a list of bindings and statements, decides which definition
each name is, and opens each function's group above the values it can be, as
`proofs/Examples/FunctionGroups.v` works through on the programs above. One
difference remains: the checker also binds the functions written after a record
destructuring (`{n} = r`), and the denotation does not, so it leaves a call from
above that destructuring to a function below it unbound.

Typing of accepted programs rests on the certificate (ADR 0045), not on the
denotation.

## Amendment (2026-12-23): functions are visible from the top of their block

A block's function names are bound before its first line, as a Rust `fn` is.
Binding them at the first function let a function nothing names decide whether a
program ran. This replaces the first two rules of the 2026-12-22 amendment.

**A name means the last definition above it. With none above, it means the
function of that name later in the block.** A function's own line counts as above
its body.

- Any line may call any function of its block. Running one before a value it
  reads is bound is still the error above, wherever the call stands.
- A function of the block wins over the prelude, an enclosing block, a parameter
  or a pattern binding in every line that has no nearer definition.
- A value shadows from the line where it is written, as any value does, until
  the function's own line. So in `x = 1  a = program() do x done
  x = program() do 2 done`, `a` reads the value.
- A name defined twice is unchanged: lines above the second definition get the
  first, and lines after it get the second.
- Where nothing in the block is a function called `x`, `x = x + 1` reads what it
  read before.

Two other rules for a shared name were weighed. Letting the function win over
every earlier value hides `x` in `x = 1  print(x);  x = program() do 2 done`,
which prints 1. Refusing the shared name rejects programs that run. Over 3,527
programs (every `.goat` file and every goat program quoted in a test), two have a
value above a function of its name, both tests of this rule, so the choice rests
on the rule being short.

The Rocq denotation follows the rule (`definition_at` in
`proofs/Syntax/Denotation/Blocks.v`). A host's declaration is a link of its own
there, which no name of the block reaches into.

A list destructuring has two readings there, as it has two lowerings in the
checker. In one, what follows is a block of its own, inside the arm of a `match`.
In the other (`DK_chain_list`), each cell is checked and read in turn and each
name is a link of the block, so a line above may call a function below. The
relation admits both and does not say which the checker picks, which turns on how
names resolve, on the host's entry points and on the nesting limit. So a program that calls across a
destructuring has a reading that leaves the call unbound beside the one that
matches the checker. `proofs/Syntax/Denotation/ListChain.v` proves the two agree
where they read the same rest of the block.

A record destructuring (`{n} = r`) has only the first reading. The denotation
leaves a call from above it to a function below it unbound, and where a value
above it shares its name with a function below it, the lines between them get the
function, while the checker gives them the value.

The editor offers every function of the surrounding blocks at any cursor
(`checker/src/query.rs`).

## Amendment (2026-12-28): a block may unpack any number of times

What follows an unpacking is the rest of its block, not a level of nesting, so
the nesting limit does not count unpackings one after another.

The `match` form holds the rest of the block inside its arm, which every later
stage would walk by recursion. It is kept for every program it fits, because it
builds less code. A program it does not fit is lowered a second time, with each
list destructuring as a chain, each other destructuring as links of the block,
and no depth charged for either. When the second pass also passes the limit, the
program really is nested, and the first pass's errors are reported.

The chain form costs a record for each item it checks. Programs that fit the
`match` form lower as before.

