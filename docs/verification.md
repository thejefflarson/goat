# Verification

goat's guarantees come from five layers. Each states a different claim, about a different artifact,
and each has its own gate in CI. This document says what each layer proves, what it assumes, and
where the detail lives. It links to those places and does not repeat them.

| Layer | Artifact it is about | Tool | Gate |
| --- | --- | --- | --- |
| 1. The calculus | A Rocq model: the typing rules, the semantics, soundness, and `vtyping_sound` | Rocq | `coq` |
| 2. The real unifier and the certificate checker | The shipped Rust in `unify/` and `cert/` | Verus | `verus` |
| 3. Certified acceptance | Every program the shipped checker accepts | `goat_cert` (layer 2) over `vtyping` (layer 1) | every check (enforced) |
| 4. Differential testing | The shipped lexer and parser against the extracted Rocq ones | OCaml drivers | `coq` |
| 5. The proof gate | The pairing of language changes with proof changes | a shell script | `proof-gate` |

[ADR 0037](adr/0037-the-proofs-cover-the-whole-language.md) sets the goal of the proofs,
[ADR 0044](adr/0044-verify-the-real-unifier-with-verus.md) the Verus work on the unifier, and
[ADR 0045](adr/0045-certified-acceptance.md) certified acceptance.

## Layer 1: the calculus in Rocq

[`proofs/`](../proofs/) holds a mechanized development of the type system. It sits outside the
cargo workspace; [`proofs/README.md`](../proofs/README.md) gives the layout, the build and the
gates. The directories name subjects:

| Directory | What it establishes |
| --- | --- |
| `Calculus/` | The calculus: the declarative `typing` relation (`Typing.v`) and small-step semantics (`Step.v`, which imports `Typing.v` because the rule for a polymorphic host name carries a typing premise), both re-exported by `Defs.v`, rows, presence, conversion, tag groups, iso- and equi-recursive types, `typing_eq`, elaboration (`Elab.v`). |
| `Soundness/` | Progress and preservation for `typing` and for `typing_eq`. |
| `Syntax/` | The grammar, the PEG semantics, the lexer, precedence, denotation of a parse tree as a term, the printer and the round trip. |
| `Certificate/` | `vtyping`, the checkable reading of `typing`, and what the certificate checker relies on. |
| `Examples/`, `Extract/` | Worked programs; the files extracted to OCaml for the differential tests. |

What is proved, by theorem (the list is `proofs/assumptions.expected`):

- **Soundness of `typing`.** `progress`, `preservation` and `soundness` (and the `_host` forms):
  a well-typed program does not get stuck.
- **Elaboration.** `erase_step`, `erase_traps`, `coerce_typing`: a program with explicit folds and
  unfolds behaves as its erasure.
- **Equi-recursive soundness.** `typing_typing_eq`, `soundness_q`, `soundness_fold_free`: the
  fold-free calculus `typing_eq`, in which a recursive type equals its unrolling anywhere in a
  type, is also sound, and `checked_sound` proves a finite check for that equality sound. Certificates
  are checked against it ([design](design/equi-recursive-conversion.md)).
- **The syntax.** `peg_deterministic` (a token stream has at most one parse), `parse_denotes_lc`
  (a parse tree lowering accepts denotes a locally closed term; `?` denotes the `match` it is
  rewritten to, and no mark of one is left in the term,
  [ADR 0051](adr/0051-question-mark-is-rewritten-to-match.md)), `try_at_head` with `take_success`
  and `take_failure` (that `match` goes on with a success's payload and hands a failure back),
  `list_forms_fit` and `list_forms_fail` (the two terms a list destructuring can be, a `match` and
  a chain of one read per cell, reach the same rest of the block with the same values, and neither
  returns on a wrong length; the denotation admits both and does not say which the checker picks,
  [ADR 0003](adr/0003-binding-semantics.md)). A `match` on list patterns denotes one term,
  `lmatch`, which writes each arm once
  ([ADR 0016](adr/0016-tags-declared-not-capitalized.md)); no theorem says it runs the first arm
  that fits.
  `print_parse_roundtrip`, and the lexer results
  (`lex_concat`, `step_longest`, `word_boundary`, `edits_preserve_parse`).
- **Certificates.** `vtyping_sound`: a `vtyping` derivation gives a `typing_eq` derivation.
- **No completeness theorem and no model of inference.** The minimum proof structure is the
  calculus with its soundness (the specification), `vtyping_sound`, and the enforced Verus
  certificate checker ([ADR 0037](adr/0037-the-proofs-cover-the-whole-language.md), 2026-12-19
  amendment). A Rocq model of the checker's inference (Algorithm W) and its completeness proof were
  retired; wrong rejections and order-independence rest on the differential tests, the fuzzers and
  the Verus unifier proof (layer 2).

### Assumptions

Three mechanisms keep the list of assumptions short and visible.

1. **`make check-axioms`** (`proofs/check-axioms.py`) reads the `.glob` files the build writes
   and fails on any axiom or parameter except the lexer's two Unicode parameters (`xid_start_hi`,
   `xid_cont_hi`). It also fails on any admit, `Abort`, switch that turns off guard, positivity
   or universe checking, `Declare ML Module` or `Load` in `proofs/**/*.v`, and on tracked build
   output, plugins, or a `.vo` with no source in `_CoqProject`.
2. **`make check-assumptions`** (`proofs/check-assumptions.py`) generates a `Print Assumptions`
   script from the fully qualified names in `proofs/assumptions.expected`, compiles it, and fails
   unless every listed theorem is "Closed under the global context". The one exception is
   `parse_text_denotes_xid`, which rests on exactly the two Unicode parameters. It then re-checks
   every pinned module with `rocqchk`, so a forged `.vo` fails.
3. **`make check-names`** (`proofs/check-names.py`) fails when two files define the same global
   name, so a pinned name cannot point at a decoy; `proofs/names.allow` lists the intentional
   duplicates. `make check-gates` (`proofs/gates-test.sh`) feeds all three gates injected cheats
   and fails unless each is rejected.

## Layer 2: Verus, on the real Rust

[Verus](https://github.com/verus-lang/verus) proves properties of Rust code written in the crate
itself, inside `verus!` blocks. On a normal stable build the macro erases every specification and
proof, so both crates still build for `wasm32-unknown-unknown`.
[`proofs/verus/README.md`](../proofs/verus/README.md) holds the theorems' statements, what the
specifications mean, and the registry of trusted items.

- **`unify/`** ([ADR 0044](adr/0044-verify-the-real-unifier-with-verus.md)). The plain fragment of
  the unifier (`unify/src/plain/`) is sound over the real store and the real `Ty`, most general
  and refutable up to `req` on a defined class of inputs, and keeps the store finite. The
  surrounding pieces are verified too: the trail-stamped table, the store and its invariant,
  instantiation, generalization, the environment index, numeric widening, recursive groups.
  What Verus does not cover is the rest of `unify/src/unifier/` (knots, receivers, rows with entries of
  uncertain presence) and the checker's use of the unifier above it; the verification README
  lists both.
- **`cert/`** ([ADR 0045](adr/0045-certified-acceptance.md)). The certificate checker `check`
  implements the Verus specification `vtyping` in `cert/src/spec/`, rule for rule. The audit table
  that maps each Rocq constructor to its Verus variant is
  [`docs/design/vtyping-audit.md`](design/vtyping-audit.md). A certificate lists each type once, so
  verifying it costs what the table holds and not what its types come to written out. A call inside
  a group of functions projects the group's record, and the projection rule wants that member's
  field first. The exporter writes those rows so that they share their rests, `n log n` nodes for
  `n` members, and `cert/src/table/groups.rs` checks each against the group's row in time linear in
  its new nodes, without sorting it.

Run them with `proofs/verus/install.sh` once, then `proofs/verus/run.sh unify` or
`proofs/verus/run.sh cert`. A change to `unify/**` or `cert/**` needs the `verus` check green; the
`no-semantics-change` label does not waive it, because even a performance edit there can need a
proof repair.

### Trusted items

Verus checks everything inside `verus!` except the bodies of `#[verifier::external_body]` functions
and the specifications of `external_derive` types, which it takes on trust. The registry in
[`proofs/verus/README.md`](../proofs/verus/README.md#trusted-items) lists every one, with its
file and what it claims. Every `external_body` or `assume` not already in that registry must be
justified in the PR that adds it (ADR 0045, decision 7). A grep finds the current set:

```
grep -rn 'external_body\|assume' unify/src cert/src
```

### The Rocq side of the audit

Verus restates the calculus's rules by hand, and nothing machine-checks the restatement against
Rocq. The check is a human audit: the correspondence table in
[`proofs/verus/README.md`](../proofs/verus/README.md#relation-to-the-rocq-calculus) maps each
Verus specification function to the Ott rule or Rocq definition it restates, and a PR that changes
either side MUST update the table (ADR 0044, decision 2).

## Layer 3: certified acceptance

The claim worth having about the shipped checker is narrower than "the checker is correct":
**every program it accepts is well typed in the calculus.** [ADR 0045](adr/0045-certified-acceptance.md)
gets that claim program by program.

1. The checker, untrusted, exports each accepted program as a term of the calculus and a
   certificate (`checker/src/export.rs`): the type of every node, the instantiation at every use of
   a polymorphic name, and the sorts and row kinds chosen at every generalizing `let`.
2. `goat_cert::check` (layer 2) re-checks the certificate rule for rule against `vtyping`.
3. A Rocq theorem (`vtyping_sound`, layer 1) turns a `vtyping` derivation into a `typing_eq`
   derivation, and `typing_eq` is sound.

**Status: enforced.** `goat_checker::check` certifies every program it would accept, and accepts
it only when `goat_cert` does (`checker/src/export/enforce.rs`). Every path that runs, builds or
reports a program as fine goes through `check`: the CLI's `check`, `run` and `build`, the native
and embedded targets, the web compiler and the Apple engine. Nothing turns it off. A certificate
the verifier refuses, or one the exporter cannot write, is an error that says goat has a bug, the
program is not at fault and to report it; the verifier's or exporter's own words follow as a note.
It blames the whole program, because neither says where it failed. A program the checker rejects
is not certified, and editor queries over a half-typed program (`goat_checker::query`) do not
certify.

`checker/tests/certified_paths.rs` and `goat/tests/certified_paths.rs` hold each path to one
certification per check. `certify.rs` also certifies every accepted program the other test
directories quote, and the corpus tool's `--certify` mode
(`cargo run -p goat_testkit --bin corpus -- --certify`) counts the accepted and refused programs
of its corpus. The inventory of which HIR node maps to which rule is
[`docs/design/certified-acceptance-inventory.md`](design/certified-acceptance-inventory.md).

Certifying may add 25 ms or a third of checking time, whichever is larger. No timed test holds it:
check it by hand when the exporter or `cert/` changes. Two shapes are over it: about 8,000 second
names for one value, and one function of more than about 2,000 parameters.

A certificate attests that the program's term is well typed, at the checker's types. Where the
exporter's derivation of a node has another type than the checker gave that node, it writes a
conversion to the checker's type and the verifier judges it (`checker/src/export/cert.rs`). The
exporter compares no types itself, so a wrong checker type is refused as a conversion that does not
hold (`checker/tests/certify.rs` types a record, a function and an object wrongly, one node at a
time, and each is refused). "The checker's type" is its type as the exporter writes it:

- Recursive types that unroll alike may be written one way, in a program with a method in a record literal
  (`checker/src/export/spelling.rs`). They are equal types.
- A variable that only `/` constrains is written `Float`, and the certificate then attests the
  program at `Float`. One that some use gives a type that is not a number, directly or through
  other such variables, as when a record is divided through it, is written as the variable
  (`checker/src/export/quotients.rs`). The choice is made per variable, from the checker's types,
  and the program is written once.
- A variable no `let` generalizes is written as a type of its sort: `Unit`, `Int` or `Float`.
- A variable that a `let` or a recursive group quantifies is named by its place among the names in
  scope, so definitions that differ only in the checker's numbering of their variables are written
  alike (`checker/src/export/names.rs`). Renaming a quantified variable leaves the scheme the same.

The term differs from the program in one way a `let` needs. A function of a recursive group is
read as a field of the group, which the calculus's `let` does not generalize. Where a `let`'s value
holds one, as in `g = f` or `{v: f}`, the term holds `program(x) do f(x) done`, which does what `f`
does (`checker/src/export/read.rs`).

Some nodes' types are not read at all: a `let` block's (its last value's is), a trap's, a `foreign`
declaration's (the certificate takes the declared signature), and that of the record of a tag's
several values (each value's is).

That every program the checker would accept has a certificate is not proved, and one without is
refused. The exporter gives up on a recursive type whose one spelling would pass 50,000 nodes
(`checker/src/export/spelling.rs`).

What it does not cover: a program the checker rejects but `typing` accepts. Completeness of the
checker is not scheduled; the differential tests, the fuzzers and the Verus unifier proof are the
evidence.

## Layer 4: differential testing

Differential tests run the shipped Rust and the extracted Rocq artifacts on the same inputs.
`make -C proofs differential` (part of `make ci`) does three comparisons:

- **Lexer.** The extracted lexer against `goat_parser`'s lexer (`differential/lex_driver.ml`), on
  every source the corpus `testkit/src/bin/corpus/` writes.
- **Parser.** The extracted PEG parser against `goat_parser`
  (`differential/parse_driver.ml`).
- **The `?` rewrite.** The extracted model of it against `checker/src/tries.rs`
  (`differential/tries_driver.ml`), on programs that hold a `?`.

The extracted Algorithm W and its row fuzzer are retired with Rocq W (ADR 0037, 2026-12-19
amendment).

[`differential/README.md`](../differential/README.md) describes the corpus format and what each
driver skips. Beside these, per-PR property tests run in `parser`, `checker` and `cli`
(`checker/tests/fuzz_check.rs`, `order_fuzz.rs`). There is no scheduled fuzz job (ADR 0037,
2026-12-16 amendment).

## Layer 5: the proof gate

[ADR 0037](adr/0037-the-proofs-cover-the-whole-language.md), decision 4: a PR that changes
`grammar/goat.peg`, anything at or under `checker/src/infer`, `checker/src/lower` or
`checker/src/ty`, or `prelude/prelude.goat` MUST also change the calculus's rule or its soundness case or the certificate clause, all under
`proofs/` (ADR 0037, 2026-12-19 amendment). The `proof-gate` check
([`.github/scripts/proof-gate.sh`](../.github/scripts/proof-gate.sh)) enforces it today as a change
under `proofs/`; ADR 0037's narrowing of it to the calculus and `vtyping` is not done.

- **Waiver.** A PR that touches a gated file but changes no typing rule, grammar or evaluation
  semantics (a diagnostic's wording, a performance change, a host-reason rejection outside the
  calculus) may carry the `no-semantics-change` label and a body line starting
  `No semantics change:` with the reason.
- **Not waivable.** `unify/**` and `cert/**` need the `verus` check green whatever the label says.
- **The gate cannot go stale.** `gate-paths.sh` fails when a gated pattern matches no tracked
  file, so a rename cannot silently switch the gate off, and `proof-gate-test.sh` checks the
  verdicts on every PR.

The `coq` check runs on every PR and skips its build when nothing it depends on changed. The
`verus` check reports on every PR and verifies only when `unify/**`, `cert/**`, `proofs/verus/**` or
`Cargo.lock` changed. The path groups that decide this are in
[`.github/path-groups`](../.github/path-groups).
