# Certified acceptance: the HIR-to-rule inventory

Companion to [ADR 0045](../adr/0045-certified-acceptance.md). It answers three questions before
any certificate code exists: which typing rule would type each HIR node, which fields of the
checker's output fill which fields of the certificate, and how many accepted programs would meet a
node with no rule.

The rules are the constructors of `typing` and `field_typing` in `proofs/Calculus/Defs.v`. The HIR is
`checker/src/hir.rs`. A "rule" below means a constructor of `typing`. "Elaboration" means the
exporter (ADR 0045, decision 6) rewrites the node into the calculus's single-binder, curried form
before a rule applies.

## 1. HIR node to typing rule

| HIR node (`ExprKind`) | Rule | Notes |
|---|---|---|
| `Unit` | `T_Unit` | |
| `Int(n)` | `T_Num` | Typed at any type satisfying sort `Literal`. Where the checker widens it to `Float`, the exporter writes `e_tofloat` (`T_ToFloat`), as the corpus writer already does. |
| `Float(x)` | `T_Dec` | |
| `Str(s)` | `T_Str` | |
| `Bool(b)` | `T_True`, `T_False` | |
| `Var` | `T_Var` | Needs the instantiation of the scheme (section 2). |
| `Func { params, body }` | `T_Abs` | Elaboration: an n-ary function is n nested `e_abs`; a zero-parameter function takes a `Unit`. |
| `App { callee, args }` | `T_App` | Elaboration: n arguments are n nested `e_app`; no arguments applies to `Unit`. |
| `If` | `T_If` | An `if` with no `else` has `Unit` as its else branch. |
| `And`, `Or`, `Not` | `T_If` | Derived forms: `a and b` is `if a then b else false`, and so on (core_corpus's reader already writes them so). |
| `Let` with a syntactic value | `T_Let` | Generalizes (`is_gen_value`, the checker's `is_syntactic_value`), with `lit_pinned` for sort `Literal` variables. |
| `Let` with any other value | `T_LetMono` | |
| `Let` of a function group | `T_Letrec` | The checker's recursive blocks; the exporter groups them as core_corpus does. |
| `Let` with no `rest` | the value itself | The trailing form `name = value` is the value. |
| `Bin` arithmetic (`+ - *`) | `T_Bin`, `sig_ring` | Sort `Numeric`, records of numbers included. |
| `Bin` `/` | `T_Bin`, `sig_quot` | Sort `Quot`. |
| `Bin` `//`, `%` | `T_Bin`, `sig_whole` | |
| `Bin` `< <= > >= == !=` | `T_Bin`, `sig_cmp` | Sort `Eq` on both sides (ADR 0036: structural ordering reuses `Eq`). The *typing* of ordering has a rule; its *evaluation* on records and tags is the semantics's, not the typing rules'. |
| `Record` | `T_Record` | Distinct labels (`NoDup`). |
| `Record` with a method field | `T_Obj`, `FT_meth` | `meths_shared`: one receiver for the literal's methods. |
| `Spread` | `T_Spread`, `T_SpreadL` | `T_Spread` reads a `Maybe` entry; `T_SpreadL` uses a lacks fact. |
| `Restrict` | `T_Restrict` | |
| `Field` | `T_Proj` | |
| `Tag` with a declared group | `T_Con` | The group is a `gdecl`; a multi-argument payload is a record labelled `"0"`, `"1"`, ... |
| `Match` with declared-group arms | `T_Match` | `PatternPayload::Whole` is the arm's variable; `Fields` is that variable projected (`T_Proj`); `None` binds nothing. `else` is `arms_default`. |

### Nodes with no rule

These cannot be certified until a rule or a host environment exists. The last column is the count
from section 3, over accepted programs.

| HIR node | Why no rule | Accepted programs using it |
|---|---|---:|
| `Builtin(Describe)` | `(a) -> Value` for every `a`; mono derives it per type. The calculus has no `Value` type and no type-indexed term. | 14 |
| `Builtin(WriteText, WriteNumber, WriteWhole, EndLine)` | Effectful host-style functions with fixed types; no constant in the calculus. | 9 |
| `Builtin(Trap)` and `Trap(msg)` | `trap` has any type. `typing` has no trap term. Lowering also writes a `Trap` into the `else` of a list-pattern destructure that may fail (`lower/`, the `too_long` and `too_short` messages), so ordinary list code reaches it. | 4,149 |
| `Foreign { .. }` | `proofs/Calculus/Defs.v` defines `host_ty` (the boundary types a host function may have), but no expression form for a foreign function. core_corpus passes them as a host context (`(host ...)`). | 29 |
| `Tag` or a `match` arm with `group: None` | A host tag, or a tag the list sugar leaves open. `T_Con` and `T_Match` need a declared `gdecl`. The checker types it as an open `Ty::Variant` row, which has no counterpart in the calculus. | 38 |
| `Interactive` contract (`init`, `update`, `draw` and the host's decoders) | Lowering ends the root chain with a synthetic record of the three values. The record is typed by `T_Record`, but the *check* that `update`'s event type and `draw`'s result fit the host vocabulary is done in `check_contract` and is not a typing rule. | 4 |

### Type-level gaps

| Construct | Status | Accepted programs with a node of this type |
|---|---|---:|
| Recursive type (`Ty::Rec`) on a node | `typing` has `T_Fold` and `T_Unfold` only. The checker's types are equi-recursive, and no node carries a fold. ADR 0045, decision 5, adds a conversion. Every list type is one, so any program using a list has such a node (the edge cases are #606's). | 14,682 |
| Open variant type (`Ty::Variant` with a row variable) | An undeclared tag constructs one. `typ_Grp` has no open form. | 34 |
| `Kind::Appendable` | The checker defines it and only a unit test constrains with it; no accepted program reaches it (`join` is a prelude function). Nothing to certify. | not reachable |
| Structural `Ordered` | There is no `Ordered` sort in `proofs/Calculus/Defs.v` (`sort` has `Any`, `Eq`, `Numeric`, `Literal`, `Quot`). The checker's `Kind::Ordered` reads as `Any` in the sorts (`unify/src/types/kinds.rs`), and `/` is typed by `Quot`. So it needs no rule of its own, but the exporter must not emit it as a sort. | not a rule gap |

Inference-only concepts that never appear in a certificate, because the exporter resolves them:
flows (Int-to-Float widening decisions, which become `e_tofloat`), held equations (which end as
ordinary types), `DotCall` and `Take` side tables (a dot call is a projection, `T_Proj`, applied by `T_App`
to the receiver and the arguments, ADR 0031), and the budget-driven `Forced::Cycle` absences.

## 2. `Typed` and the store, mapped to certificate fields

`Typed` is in `checker/src/infer/`. The store is `goat_unify::subst::store::Store`
(`unify/src/subst/store.rs`), reached as `inf.u` inside `infer_program`.

| Source | Certificate field | Available at the end of inference? |
|---|---|---|
| `Typed::node_types: HashMap<ExprId, Ty>` | The type of every node. | Yes. Variables are finished (resolved), but a node inside a generalized binding still mentions the scheme's quantified variables. |
| `Typed::root_ty` | The program's type. | Yes. |
| `Typed::schemes: HashMap<Symbol, Scheme>`, `Scheme { vars, ty }` | The quantified variables and body of each generalizing `let` (`gen` in `proofs/Calculus/Defs.v`). | Yes, but `vars` mixes type variables and row variables in one list (both are `TypeVar`), with no sorts. |
| `Typed::binder_types` | The type of each `match` pattern binder (`tag_payload w Ts tg`). | Yes. |
| `Typed::number_vars: HashSet<TypeVar>` | Variables of sort `Numeric` or finer left free in a generalized function. | Yes. A strict subset of what the certificate needs. |
| Store `kinds: Table<Kinds>` | `dsort`: each type variable's sort. | **No.** Dropped when `infer_program` returns, except for `number_vars`. `Kinds` also holds `Appendable` and `Ordered`, which have no sort (section 1). |
| Store `row_kinds: Table<Kinds>` | `rk_sort` of each row variable's `rkind`. | **No.** Dropped. |
| Store `lacks: Table<BTreeSet<String>>` | `rk_lacks` of each row variable. | **No.** Dropped. |
| Store `subst`, `row_subst` | Not needed: the certificate carries finished types. | Dropped, correctly. |
| Store `self_defs`, `receivers` | The receiver of a method literal (`T_Obj`'s `meths_shared`). | **No.** Dropped; the exporter reconstructs the shared receiver from the record literal. |
| Instantiation of a scheme at a `Var` use | `inst D T s`'s witness: one type per quantified variable. | **Not recorded.** The node type of a `Var` is the instantiated body; the witness is recovered by matching `Scheme::ty` against it. |
| `Typed::groups`, `Checked::tag_ranks`, `tag_groups` | The `gdecl` environment of `T_Con` and `T_Match`. | Yes. |
| `Typed::warnings`, `cycle_cuts` | Not part of a certificate. | n/a |
| `Checked::captures` | Not part of a certificate (closure conversion is later). | n/a |
| `Checked::interactive` | The contract (section 1). | Yes. |

What S2 has to add, in summary: the sort, row kind and lacks of every variable that appears in a
certificate (including each scheme's quantified ones), kept per variable instead of reduced to
`number_vars`. One representation fact matters: type variables and row variables share the id
space `TypeVar`, and flag variables (the method marker on a field) share it too. The certificate
separates them by position in the type; the checker does not separate them by id. ADR 0045 makes
flag variables a separate pool, but only if phase C resumes.

## 3. Coverage: how many accepted programs meet a node with no rule

Measured with `cargo run --release -p goat_checker --example core_corpus -- --coverage`, at the
commit that adds this document on top of `830a87b7` (main, 2026-12-14). Each source is run through
the shipped `check` (full prelude, turtle vocabulary). A program counts when it is accepted and, in
its own (non-prelude) nodes or in any node's type, uses a construct of section 1. The prelude's
nodes are not counted against a program, because the verifier would have to certify them too:
they are counted once, below.

Units: programs, deduplicated by source text within each row. The "all" row adds the rows, so a
program that appears in two rows (an example that is also a string literal in a test) counts
twice.

| source | distinct | accepted | uses a construct with no rule | the same, ignoring recursive types |
|---|---:|---:|---:|---:|
| examples/ | 36 | 36 | 25 | 7 |
| docs/llm.md code blocks | 39 | 39 | 22 | 3 |
| string literals of checker/ and parser/ Rust | 3690 | 782 | 434 | 95 |
| handwritten corpus programs | 354 | 273 | 186 | 0 |
| generated programs | 55739 | 31330 | 14034 | 4133 |
| all (per-source rows may repeat a program) | 59858 | 32460 | 14701 | 4238 |

Reading the table:

- **Ignoring recursive types, 4,238 of 32,460 accepted programs (13%)** use a construct with no
  rule. Counting recursive types, 14,701 (45%) do, so the equi-recursive conversion (ADR 0045,
  decision 5) is the single largest item.
- **Hand-written programs** (examples, `docs/llm.md`, the checker's and parser's string literals,
  and the corpus's hand-written list) are the ones a person wrote to show something. They are
  the better guide to a kid's program than the generated ones.
- **Generated programs** are produced by core_corpus's generators at three fixed seeds. Most of
  them use no builtin, so the row is dominated by the recursive-type construct (a list literal).
- **Test programs of the checker** are the "string literals of checker/ and parser/ Rust" row:
  every string literal in the checker's and parser's sources and tests, filtered to those that
  parse and check. Of 3,690 distinct literals, the rest are not programs or are rejected by
  design (a diagnostics test).

The same run counts the prelude (stdlib, turtle vocabulary, turtle keys), which lowers to 1,382
HIR nodes: 1 `describe`, 20 write builtins, 11 `trap` and 13 `foreign` nodes have no rule, 45 in
all.

A program is certified together with the prelude definitions it reaches (the checker prunes the
rest). So the builtins, `trap` and `foreign` nodes above need a rule or a host environment before
a program that reaches them verifies, whether or not its own source names them.

## 4. Result of the exporter (S2)

`checker/src/export.rs` builds a certificate from `Checked` and `goat_cert::check` verifies it.
`core_corpus --certify` runs every accepted source of section 3 through both (the shipped
`check`, full prelude). Units: distinct accepted programs.

| outcome | programs |
|---|---:|
| accepted | 32,416 |
| certified | 32,319 |
| recursive type (a recursive type the group form cannot absorb, or a method's receiver) | 69 |
| no rule: operands of an operator with no signature | 18 |
| no rule: a `match` arm the reader cannot write | 1 |
| no rule: large numeral | 4 |
| no rule: a rest pattern with no fields | 2 |
| no rule: an unplaced block group | 1 |
| certificate gap: a group parameter that occurs only inside a compound slot | 1 |
| open variant used at two tag sets (verifier rejects: `V_Conv`) | 1 |
| the verifier rejected the certificate, any other reason | 0 |

S1's `describe` change. S2's run of this table had 23,733 certified and 8,639 failing on "a tag
payload with no slot" (its accepted count was 32,424; the corpus here has 8 fewer accepted
programs, a difference not investigated). The 8,639 were the prelude's `Value` group behind `print` and
`describe`. The gap was in the exporter, not the calculus. A slot code names a group
parameter, so a slot whose type has no code of its own (`[Value]`, a record) is declared as a
further implicit parameter of the group, after the declared ones, and each use applies the group
to the slot's type there. `Value`'s parameters then mention `Value`, which the certificate writes
as a `mu`; a `Con` at a `mu` type is converted to it and a `match` on one converts the scrutinee to
its unrolling (`V_Conv`). `describe` is `fun _ -> trap`, a term of type `a -> Value`
for every `a`, as a trap is certified as `diverge` (#1089). No rule changed.

A group's own recursion is written by the group type, so a list is not a `mu` and list programs
certify.

S1's host tags. A tag with no declared group (`Circle`, `Tick`, `Line`, the host's vocabulary) is
typed by the checker as an open variant row. The exporter declares one closed group for all of a
program's host tags, a parameter per tag that has a payload, and writes every open variant type
as that group. No row is written: a tag that a closed variant does not name takes `Unit`, and a tag
that an open variant does not name takes a type variable fixed by the row variable and the tag, which
is generalized, instantiated and sorted as the row variable is. So one host value can be used at two
sets of tags. A `match`
on host tags that does not name every tag of the group gets an `else` that is a `trap`, which the
calculus types at any type, so the checker's "handle a subset" reading stays a total `match`. No
rule changed: the calculus still has no open variant. The exporter's seam grows by this reading.
Of the 29 programs that failed on a host tag, 28 certified
when this reading was added, and the last, a value used at two tag sets, certifies since the open
variants' type variables; 9 of the 10 that failed on an unwritable `match` arm also certify, since
they matched host tags.

### Re-measured, 2026-12-21

`cargo run --release -p goat_testkit --bin corpus -- --certify`, over 32,481 distinct accepted
programs. "Before" is `main` at `28032630`; "after" adds the exporter changes below. No typing
rule or verifier code changed.

| outcome | before | after | what the exporter now writes |
|---|---:|---:|---|
| certified | 32,378 | 32,407 | |
| recursive type (#1086) | 74 | 74 | |
| operands with no signature: `==` and ordering on tags, lists, records that hold them, and foreign values | 18 | 0 | the operands as they are; the verifier judges the signature |
| numeral of 2^30 or more | 4 | 0 | the numeral (the bound is the differential's) |
| rest pattern with no fields | 2 | 0 | the record itself |
| function used before its binding | 1 | 0 | a `letrec` of one, placed after what it mentions |
| several names against one declared slot (`tag Pair(_)`) | 1 | 0 | each name as a projection of that slot's record |
| whole payload of several values passed back to its tag | 1 | 0 | one `let` of the payload and a `Con` of its projections |
| a group parameter only inside a compound slot (`tag Bag([_])`) | 1 | 0 | `Unit` for the parameter, which no slot names |
| one host tag value used at two tag sets | 1 | 0 | a type variable for each tag an open variant does not name |

The 74 programs left all hold a recursive type the certificate cannot yet express.

### Re-measured, 2026-12-22: the recursive-type remainder

Same command and corpus. Of the 74 programs counted as `recursive type`, 18 needed only the
exporter. The count labels any failure of a certificate that holds a `mu`, so some of them had no
recursion of their own.

| cause | programs | what the exporter now writes |
|---|---:|---|
| a value of a recursive type applied, spread, restricted or matched, and a function at one | 9 | `unfold` before the use, `fold` around the function |
| records divided field by field | 5 | the variable only `/` constrains, when `Float` for it does not verify |
| the rest of a record no `let` generalizes, spread again | 3 | (the first pass no longer stops at it) |
| an `Int` in a list of `Float`s | 1 | `ToFloat` in the slot, where lowering widens it |

The 56 left (32,425 of 32,481 certify) need a rule `vtyping` does not have:

| cause | programs | rule |
|---|---:|---|
| a method: `V_Obj` wants each method's parameter to be `teq` to the receiver's record, and the checker's is the recursive type itself | 40 | `meths_shared` read up to `geq` |
| the same type written two ways under an arrow (a channel or `spawn` as a value, a function reading its receiver) | 6 | `V_Conv` over `geq` |
| the same, under a record field or a group's argument (a function that takes a handle, objects with several methods) | 9 | `geq` congruent under records and groups |
| a `letrec` member of a recursive type, which is also the third kind once written as a function | 1 | the same |

### Re-measured, 2026-12-22: object literals, without a rule change

Same command, over 32,738 distinct accepted programs: 32,682 certified before these exporter
changes and 32,712 after, with no program newly failing.

The "a method" row above does not need `meths_shared` read up to `geq` for an object literal. The
exporter puts the `mu` around each method's arrow instead of around the record, so each method
unrolls to a function of the receiver's record itself. A `match` that joins an `Int` arm with a
`Float` arm now writes `ToFloat` in the arm, as lowering widens it; no program of the corpus had
one.

The types grow steeply with the number of distinct method types, so the exporter does this for up
to three. A record with more keeps its `mu` and does not certify. The 26 programs still failing
are those, channel and task handles used as values, objects nested in or built from a method, and
one recursive `letrec` member.

### Re-measured, 2026-12-22: one spelling for each recursive type

`main` at `8ec5b9b7` against the change below, over the 32,757 accepted programs of `main`'s
corpus: 32,729 certified before and 32,750 after, with no program newly failing. No typing rule or
verifier code changed.

The checker's types are equal when their infinite unrollings are equal, and `V_Conv` compares them
as written. The exporter now writes equal types alike (`checker/src/export/spelling.rs`), so that
one unfold, conversion and fold at the root of a type relates any two readings of it. It takes the
types as inferred first, which costs less and is enough for most programs.

| cause | what the exporter now writes |
|---|---|
| a method called through a function's parameter, or a method that passes its receiver on | the one spelling |
| a function generalized over a recursive type, all of whose uses agree | the function at that instance |
| `channel`, `bounded_channel` or `spawn` as a value, and a function that takes a handle | the host function at its own type, unfolded where it is used |
| an `Int` divided by, or into, a variable only `/` constrains | `ToFloat` on the `Int` |

Seven programs are left. Six use `dict`, whose methods would need a type larger than the exporter
writes (50,000 nodes); they need `meths_shared` read up to `geq`. In the seventh, `[x, w]` with
`x: Float` and `w: Int` has the type `[Int]` in the checker's output, which the verifier refuses.

A function over recursive types that a program uses at two different ones does not certify either;
the corpus has no such program. Neither does an object of three methods that each return their
receiver in three or more fields, which certified before this change (in 9 seconds).

### Re-measured, 2026-12-22: a method's parameter written as the receiver folded

`main` at `dd0dd133` against the change below, over the 32,761 accepted programs: 32,754 certified
before and 32,760 after, with no program newly failing. No typing rule changed.

`meth_receiver` now unrolls a leading `mu` on a method's parameter before comparing it with the
shared row, which `unroll_eq` already allows (`proofs/Certificate/ReceiverUnroll.v`). So the
exporter gives an object literal's record the first `mu` of its knot, where it kept that record
without one, and `dict` is small enough to write. `meths_shared` did not need `geq` for it. The one
program left is `[x, w]` above.

### Re-measured, 2026-12-24: programs quoted in the tests

Until now the corpus did not read the programs quoted in the test directories outside `checker/`
and `parser/`, and it judged each program under the turtle's host alone. `corpus --certify` now
reads both, which takes it from 32,852 accepted programs to 34,486. One of the 1,634 added did not
certify: a method that hands back `{...self}`, called through an object that spreads the first.
All 34,486 certify with these exporter changes, and no typing rule or verifier code changed.

When no usual way of writing a program's recursive types verifies, the exporter tries one more,
which does two things. Some programs verify only this way and others only the usual way, so neither
replaces the other.

- A use of a generalized row that reads none of its entries does not stop the row from being
  fixed at the instance its other uses give it.
- The type of an entry a spread adds to an object gets a `mu` of its own, so the object's type is
  spelled as the instance of its row that holds the entry.

A spelling in that attempt has at most 2,000 nodes. On 10,000 generated programs whose objects
spread each other, it certifies 163 that did not certify and loses none. On the ones that still
fail it roughly doubles the time `certify` takes, from 47-50 ms to 114-122 ms for the slowest.

Known not to certify, from variants of that program that no source in the corpus holds: a function
applied both to an object and to one that spreads it, and an object that spreads an object that
spreads an object with a method that hands back its receiver.

### Re-measured, 2026-12-25: one writing for each program

Since the verifier converts between any two types that are equal once unrolled, the attempts
described above that fixed variables at one instance, gave a spread's entries or methods a type of
their own, or wrote a method's result or a parameter's methods as an instance of the checker's
types are gone, with their size limits. The exporter writes each program once: recursive types in
one spelling when a record literal in it has a method and as inferred otherwise, with no second try
of the other. A type under two or more `mu`s is now unrolled through all of them where its shape is
read; without that, a method a spread adds that calls itself fails with `a projection of a
non-record`. A program with a variable only `/`
constrains is written a second time, with the variable in place of `Float`, when the first does not
verify.

What remains was needed by some program. Over generated programs, 19 failed without the one
spelling (`a method does not take the shared receiver`) and 29 without the second writing of a `/`
variable. Over 196,923 generated programs from earlier and new runs, 106,975 of them accepted,
this exporter and the previous one certify the same 106,946. The other 29 did not certify before
either (`V_Conv: the types are not convertible`): 15 generated functions that pass each other
recursive values, and 14 that divide records.

### Re-measured, 2026-12-25: group members held by a `let`, and `/` per variable

Both causes of the 29 are in the exporter, and all 29 now certify. The 15 named a function of a
recursive group in a `let`'s value, as in `r0 = f0`. The term read the function as a field of the
group, which `is_gen_value` does not count as a value, so the `let` did not generalize where the
checker did. Such a function is now written `program(x) do f(x) done` there. The 14 needed `Float`
for one function's variable and the variable for another's. The exporter now chooses for each
variable from the types the checker's uses give it, and writes the program once, so the second
writing of a `/` variable above is gone.

No program that certified before stopped certifying: 20,130 accepted programs from earlier runs, the
34,672 of `corpus --certify`, and 14,955 generated around these two shapes, of which the previous
exporter certified 7,479.
