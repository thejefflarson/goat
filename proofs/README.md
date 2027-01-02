# goat proofs

The mechanized development of goat's type system, in Rocq with the Ott and metalib libraries
([ADR 0008](../docs/adr/0008-formal-verification-strategy.md), [ADR 0037](../docs/adr/0037-the-proofs-cover-the-whole-language.md)).
This directory is outside the cargo workspace on purpose: it holds no Rust and no manifest, so
the workspace's `members` never lists it and the `wasm32-unknown-unknown` job never reaches it.
Its own CI job, [`.github/workflows/coq.yml`](../.github/workflows/coq.yml), builds it.

How the pieces fit together, and how Rocq, Verus, certified acceptance and the differential tests
divide the work, is in [`docs/verification.md`](../docs/verification.md). The Verus proofs of the
shipped Rust live inline in `unify/` and `cert/`; their README is [`verus/README.md`](verus/README.md).

## Layout

One `-R . Goat` mapping in `_CoqProject` gives every file a logical name from its path:
`Calculus/Defs.v` is `Goat.Calculus.Defs`. Each directory names a subject.

| Directory | Holds |
| --- | --- |
| `Syntax/` | The grammar (`Grammar.v`, generated from `grammar/goat.peg`), the PEG semantics (`Peg/`), the lexer (`Lexer/`), operator precedence (`Precedence/`), the shape of parse trees (`Shape.v`), the denotation of a parse tree as a term (`Denotation/`, `Groups/`), the printer (`Printer/`) and the round trip (`Roundtrip/`). |
| `Calculus/` | The calculus. The declarative type system and small-step semantics are in `Defs.v`, which re-exports `Types`, `Values`, `Operators`, `Unroll`, `Typing`, `Step` and `Multistep`. Around it: rows (`Rows`, `RowKinds`, `RowNormalForm`, `Presence`), conversion (`Conversion`), substitution (`Subst`, `SubstHM`), tag groups, iso-recursive types (`IsoRecursive`, `UnrollEqb`, `UnrollInv`) and their elaboration (`Elab`), renaming of a binder's variable (`Renaming`), equi-recursive types (`ConvEq`, `ConvEqCheck`, `TypingEq*`), spread, restrict and record arithmetic. |
| `Soundness/` | Progress and preservation for `typing` (`Meta.v`, `Sound.v`, each re-exporting the files that hold its parts) and for `typing_eq` (`TypingEqMeta.v`, `TypingEqSound.v`). |
| `Certificate/` | `VTyping.v`, the checkable reading of `typing_eq`, with its soundness (`vtyping_sound`); `CanonicalForms.v` and `ReceiverUnroll.v`, which justify the certificate checker's decision procedures. |
| `Examples/` | Worked programs, one file per feature; each states what has a derivation and what has none. |
| `Extract/` | The files `make differential` extracts to OCaml: the lexer and the parser. |

Files at the top level:

| File | Role |
| --- | --- |
| `goat.ott` | The typeset specification, the twin of [`docs/semantics.md`](../docs/semantics.md). A source for the typeset rules, not for Rocq. |
| `goat_ln.ott` | The mechanization source: the locally-nameless core that `Goat_ott.v` is generated from. |
| `Goat_ott.v` | Generated from `goat_ln.ott` by Ott, and committed. |
| `assumptions.expected`, `check-assumptions.py` | The headline theorems, fully qualified (`Goat.Soundness.Sound.soundness`), and the gate that generates and compiles their `Print Assumptions` and re-checks each pinned module with `rocqchk`. |
| `Makefile`, `_CoqProject`, `cache.sh`, `check-axioms.py`, `check-links.py`, `check-names.py`, `names.allow`, `gates-test.sh`, `timeit.sh` | The build, the compiled-proof cache, the axiom ban, the one-definition-per-name gate and its allowlist, the gates' self-test, per-file timing. |

## How the development is built

### The two Ott files and the single-binder core

`goat.ott` is the readable specification and stays in lockstep with `docs/semantics.md`. The Rocq
generation needs two things the specification does not carry: the term variable marked
`repr-locally-nameless` for metalib, and a concrete encoding of the n-ary binder. `goat_ln.ott`
holds both, so the typeset specification stays clean.

- **The binder is single.** Surface `program(x1, ..., xk)` is k-ary. In the core, `program` binds
  one parameter, application is unary and the arrow `(T1) -> T2` is unary, because metalib's
  `open`, `close`, `subst`, `fv` and the cofinite `lc` predicate are built for single binders. The
  surface-to-core gap is a k-fold currying, which the denotation (`Syntax/Denotation/`) makes.
- **Type and row variables are not binders.** They are free-variable names (`nat`) with named
  substitution.
- **A record literal is a cons-list.** The field sequence `fs` is a mutually recursive cons-list in
  the same inductive block as `exp`, not a Rocq `list (label * exp)`: given a `list`-valued subterm,
  Ott 0.34 aborts its locally-nameless code generation (`only native lists supported`).
- **`Goat_ott.v` is committed**, so the development builds without Ott and diffs are reviewable.
  `make check-gen` regenerates it into a scratch file and fails on a difference. LNgen, which would
  emit the infrastructure lemmas, needs a Haskell toolchain, so `Calculus/OttLemmas.v` proves the
  few it needs by hand.

### The calculus has no rank-2 rule

goat has no type-annotation syntax, and [ADR 0027](../docs/adr/0027-rank1-hm-inference-ceiling.md)
declines annotation-free rank-2 inference, so programs like `both` and `use2` are untypeable
(`docs/semantics.md`, section 8). The calculus has no rank-2 typing rule.

## What is proved

The headline theorems are the list in `assumptions.expected`. By subject:

- **Type safety.** `progress`, `preservation` and `soundness` for `typing`, and the `_host` forms
  for programs that call the host. They rest on the row theory (`Calculus/Rows.v`), the two
  canonical Hindley-Milner lemmas `typing_weaken` and `typing_tsubst_fix` (`Soundness/TypeSubst.v`, re-exported by `Sound.v`),
  and term substitution for monomorphic and polymorphic bindings. The rows' per-label
  characterization is proved in the soundness direction only, which is all the record cases of
  canonical forms, row surfacing and projection need.
- **What the host is trusted for.** A host name is a context entry the program never defines. A
  foreign function is a monomorphic arrow over the boundary types (`host_ty`); it steps to a
  literal, a foreign tag or a constant function (`host_val`), or traps. The built-ins of ADR 0048
  (`channel`, `bounded_channel`, `spawn`, the schemes `host_poly`) are polymorphic in the message
  type. Their rule `st_host_poly` steps the name to any closed value that is typed at every
  instance of its scheme, in every context, and has no `fold`. The calculus has no store typing,
  so nothing ties one call's value to another's: delivery on a channel is trusted to the runtime,
  and the types are guaranteed by the checker and the value restriction, which fixes each channel
  to one message type. Progress never needs the value, because a host name may always trap
  (`tr_host_poly`). The scheme gives a handle's own type as a second quantified variable, since
  each function of a handle takes the handle and ignores it; the checker's recursive handle type
  is an instance, equal to its unrolling in `typing_eq`. A channel's `receive` gives the message
  and a task's gives `Result(a, String)`. `send`, `receive` and `try_receive` are
  fields of the records the built-ins return, not names.
- **Recursive types.** `typing` has iso-recursive `fold` and `unfold`; `typing_eq` has none and
  treats a recursive type as equal to its unrolling, anywhere in a type
  (`Calculus/ConvEq.v`, `geq_conv_eq`: the union of all bisimulations; `checked_sound` in
  `ConvEqCheck.v` proves a finite check for it sound). `typing_typing_eq` carries a fold-free `typing` derivation to `typing_eq`, and
  `soundness_fold_free` states type safety for it
  ([design](../docs/design/equi-recursive-conversion.md)).
- **Elaboration.** `erase_step`, `erase_traps`, `coerce_typing`: a term with the `fold`s and
  `unfold`s of recursive types written in behaves as its erasure.
- **The syntax.** `peg_deterministic` (T2): a token stream has at most one parse.
  `parse_denotes_lc` (T1): every parse of the top rule either is a tree that lowering reports as
  a `Reject` (a spread that is not first or a second one, a `match` that mixes pattern kinds, a
  `?` at the top level or in a loop's body) or denotes a term that is locally closed and has no
  mark of a `?` left in it. A `?` denotes
  the `match` the checker rewrites it to
  ([ADR 0051](../docs/adr/0051-question-mark-is-rewritten-to-match.md)):
  `Denotation/Tries.v` models that rewrite, and T1 holds for every assignment of option or result
  to each `?`, which types decide and a parse does not. `try_at_head`, `take_success` and
  `take_failure` (`Denotation/TryStep.v`) say how the rewritten term reduces: on a success it goes
  on with the payload, on a failure its value is that failure. They do not cover reaching a `?`
  nested in a larger expression or after a branch. A list destructuring in a block has two
  readings, as the checker lowers it two ways: a `match` with the rest of the block inside its
  arm, or a chain that checks and reads one cell at a time and binds each name as a link of the
  block (`DK_chain_list`), so a line above may call a function below. The relation admits both
  and does not say which the checker picks. Around the same rest of the block and the same list,
  `list_forms_fit` (`Denotation/ListChain.v`) says both reach that rest with the same values, and
  `list_forms_fail` that on a length the pattern does not take neither ever returns (the calculus
  has no trap message); `chain_links_in_order` says the links are that chain when nothing is
  called across them. A `match` on list patterns denotes `lmatch`: a tree of matches on `Empty`
  and `Link`, with each arm written once. Where the tree would run an arm from two leaves, it is
  walked from that depth down to choose: that arm runs after it, reading again the cells below that
  depth which it names, or the tree is walked again with every other arm at its leaf (`lchoice`,
  `lchosen`,
  [ADR 0016](../docs/adr/0016-tags-declared-not-capitalized.md)). No theorem says `lmatch` runs
  the first arm that fits; `parse_denotes_lc` covers it and `make differential` compares it with
  lowering. `print_parse_roundtrip` (T3): printing a term and parsing
  the result gives it back. A block's names are resolved and its functions grouped by
  `Denotation/Blocks.v` (ADR 0003); `assemble_in_order` says that a block which names nothing
  ahead except a function of the same run reads top to bottom, which is what the printer emits. The lexer's results (`lex_concat`, `step_longest`, `word_boundary`,
  `edits_preserve_tokens`, `edits_preserve_parse`) and `parse_text_denotes` connect text to terms.
  T3's printer writes no `?`, as it writes no loop.
- **Certificates.** `vtyping_sound`: a `vtyping` derivation, the form the certificate checker
  verifies, gives a `typing` derivation.

### What is not proved

There is no model of the checker's inference and no completeness theorem. The structure is the
calculus with its soundness (the specification), `vtyping_sound`, and the Verus-verified
certificate checker in `cert/` (ADR 0037, 2026-12-19 amendment). A Rocq Algorithm W with its
soundness and completeness proofs lived in `Inference/` and `Completeness/` until that amendment;
git holds them.

## Build

Needs an opam switch with Rocq 9.1.1, Ott 0.34 and metalib. Rocq 9.2 and 9.3 do not build metalib
yet (`CoqListFacts.v` fails). metalib is not on opam; it is pinned from
`github.com/plclub/metalib` at `144ddcd0fff6717229140314cf559d85fad6eae0`. The switch used here
is `rocq-9`:

```
opam install coq.9.1.1 ott.0.34          # the `coq` package pulls in rocq-core
opam pin add -n coq-metalib <plclub/metalib>#144ddcd0fff6717229140314cf559d85fad6eae0
opam install coq-metalib
opam exec --switch=rocq-9 -- make -C proofs ci
```

An opam root records absolute paths, so a fresh root is rebuilt in place and never moved. The main
checkout keeps one at `coq-toolchain/` (gitignored); set `OPAMROOT` to it when it is not the
default. CI builds with the same switch on the self-hosted runner image and fails with the expected
versions when the switch is missing.

### Make targets

| Target | What it does |
| --- | --- |
| `make` / `make all` | Regenerate `Goat_ott.v` from `goat_ln.ott`, then compile. |
| `make coq` | Compile the committed `.v` files, restoring and saving the cache. |
| `make check-gen` | Fail if the committed `Goat_ott.v` differs from what Ott generates. |
| `make check-grammar` | Fail if `Syntax/Grammar.v` differs from what `goat_parser`'s `emit_coq` example emits for `grammar/goat.peg`. `make gen-grammar` rewrites it. |
| `make check-admits` | Fail if any `Admitted.` appears in `proofs/**/*.v` (the expected count is 0). |
| `make check-axioms` | Fail on any axiom or parameter in the `.glob` files other than the lexer's two Unicode parameters, on any admit, `Abort`, guard/positivity/universe-checking switch, `Declare ML Module` or `Load` in the source, on tracked build output or plugins, and on a `.vo` with no `.v` in `_CoqProject` (`check-axioms.py`). It fails, rather than skips, when git cannot list tracked files. |
| `make check-assumptions` | Generate a `Print Assumptions` script from the fully qualified names in `assumptions.expected`, compile it, and fail unless every theorem but `Goat.Syntax.Lexer.Text.parse_text_denotes_xid` prints "Closed under the global context" and that one rests on exactly `xid_start_hi` and `xid_cont_hi`; then run `rocqchk` on every pinned module (`check-assumptions.py`). Each pinned module must be a `_CoqProject` file. |
| `make check-names` | Fail when a global name is defined in two files, read from the `.glob` files; `names.allow` lists the intentional duplicates as `name FileA.v FileB.v  # reason` (`check-names.py`). |
| `make check-links` | Fail when a `docs/…md` path cited in a `.v` or `.ott` comment does not exist (`check-links.py`). |
| `make check-gates` | Run `check-names.py`, `check-axioms.py` and `check-assumptions.py` on a scratch project with injected cheats and fail unless each is rejected (`gates-test.sh`). |
| `make differential` | Extract the lexer and the parser to OCaml and compare them with the Rust ones (`differential/README.md`). |
| `make check-cache` | Self-test `cache.sh` on a two-file project. |
| `make ci` | `check-gen`, `check-grammar`, `check-admits`, `check-links`, `check-cache`, `check-gates`, `coq`, `check-names`, `check-axioms`, `check-assumptions`, `differential`, then `check-axioms.py` again so that no step leaves compiled files beside a source. |

`FILETIMES=1` prints `TIME <seconds> <file>` after each compiled file, and `ci` prints a
`==> <time> <phase>` line before each phase; CI writes both to the job summary.

### Memory

Each `.v` file compiles in one `rocq compile` process. The largest, `Syntax/Printer/Table.v`, uses
about 1.0 GB; the next ten use 0.5 to 0.7 GB. The CI pod has a 6 GiB limit and also runs the OCaml
and cargo steps, so a single file above about 3 GB is a defect in that file: look for a
`cbn`, `simpl` or `vm_compute` that unfolds a fuel-indexed function such as `unify_rD` at a concrete
fuel, or a `Qed` that re-checks the unfolded term. Build flags do not help. Measure a suspect file
with `/usr/bin/time -l rocq compile -R . Goat File.v` (`-v` on Linux).

### Compiled-proof cache

`make coq` restores each unchanged file's `.vo`, `.vos`, `.vok` and `.glob` from a shared cache
before it compiles, and saves what it compiled afterwards, so a fresh worktree rebuilds only the
files that differ. `cache.sh` does the work. The cache is `.coq-cache/` at the root of the main
checkout (gitignored, shared by every worktree), or `$GOAT_COQ_CACHE`.

- **The key** is the SHA-256 of the Rocq version, a digest of every library `.vo` under
  `rocq c -where`, the `_CoqProject` flags, the file's text, and the keys of the files it
  `Require`s (from `rocq dep`). Editing a file changes its key and its dependents' keys, and
  nothing else.
- **An entry also records the digest of every dependency `.vo` it was built against**, because two
  builds of one source need not produce the same bytes. `restore` skips an entry unless the
  dependencies in the tree match. Rocq itself also refuses a `.vo` whose dependencies' digests
  differ.
- **Failures are harmless.** A cache error never fails the build; `save` skips a file whose `.vo`
  is older than its source; entries are renamed into place, so concurrent builds never see a
  partial one.

```
make COQ_CACHE=0 coq        # ignore the cache
proofs/cache.sh status      # how many files the cache would restore
proofs/cache.sh prune 30    # drop entries not restored for 30 days
```

### CI

`coq.yml` runs on every PR and push to `main`, so the `coq` check always reports and can be
required. It skips the build, and still succeeds, when nothing in the `coq` group of
[`.github/path-groups`](../.github/path-groups) changed (the proofs, the grammar, the crates and
the corpus the differential runs). It carries `.coq-cache/` between runs with `actions/cache`.

## The gates

| Gate | Fails when | Where |
| --- | --- | --- |
| `coq` | any `make ci` step fails | `coq.yml` |
| `proof-gate` | a PR changes `grammar/goat.peg`, `checker/src/{infer,lower,ty}` or `prelude/prelude.goat` without changing `proofs/` | `.github/scripts/proof-gate.sh` |
| `verus` | `unify/**` or `cert/**` changed and `run.sh` does not verify | `verus.yml`, [`verus/README.md`](verus/README.md) |

The proof gate waives a PR that carries the `no-semantics-change` label and a body line starting
`No semantics change:` with the reason. The label does not cover `unify/**` or `cert/**`.
