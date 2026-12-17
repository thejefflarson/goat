# ADR 0044 — Verify the real unifier with Verus

- Status: accepted (2026-11-30). Aeneas was the first plan; Verus replaced it on 2026-12-01. The
  title says Verus since the owner approved the retitle on 2026-12-16.
- Amends: [ADR 0037](0037-the-proofs-cover-the-whole-language.md) decision 6 (the Rust checker
  is tied to the proofs by testing). The unifier is tied by proof instead.
- Superseded in part by: [ADR 0045](0045-certified-acceptance.md), which replaces the leftover
  proof work (amendment 2026-12-14, fifth part) with certified acceptance.
- Design history: [docs/ideas/aeneas-verified-unifier.md](../ideas/aeneas-verified-unifier.md).
  What is built, what each theorem says and every trusted item are in
  [`proofs/verus/README.md`](../../proofs/verus/README.md).

## Context

The proofs cover a hand-written Rocq model of Algorithm W, not the shipped Rust checker. A
differential test over about 50,000 programs ties the two. Semantic fixes land twice: from
2026-11-01, 14 of the 68 commits that touched the checker's inference also changed `proofs/`. The
owner wants the theorems to be about the code that ships.

## Decision

1. **Verus verifies the real unifier.** The crate `unify/` (`goat_unify`) holds the unifier, with
   specifications and proofs inline in `verus!` blocks next to the code. A normal stable build
   erases them, so the crate still builds for `wasm32-unknown-unknown`.
2. **The calculus stays in Rocq.** The Verus specifications restate the calculus's rules, and
   nothing machine-checks the restatement against Rocq. A human audits it: the correspondence
   table in `proofs/verus/README.md` ("Relation to the Rocq calculus") maps each Verus
   specification function to the Ott rule or Rocq definition it restates. A PR that changes a
   specification function in `unify/src/`, or the matching rule in `proofs/goat.ott` or
   `proofs/Calculus/Defs.v`, MUST update the table in the same PR.
3. **Proofs claim error-free calls.** A theorem says what holds when a call succeeds. Failure
   values carry no soundness claim beyond well-formedness (`wf`) and that the substitution only
   grew (`extends`).
4. **A trail store.** Bindings live in a store with a trail: each write takes the next position
   and nothing is deleted, so the store can be read as it stood at an earlier mark. The store has
   no rollback; a trial run uses a unifier that holds only the slice it can reach.
5. **The gate.** A PR that touches `unify/**` requires the `verus` check. The
   `no-semantics-change` waiver does not apply, because a performance edit there still needs a
   proof repair.
6. **One pins file.** `proofs/verus/PINS` holds the Verus release, its sha256 per platform and
   its rustc. Only a PR bumps it.
7. **Targets.** Soundness against `teq`/`req` and `sat`/`kres`, finiteness of the store, and
   most-general and refutation results up to `req`. Knots, receivers and methods stay in the
   code and keep `wf`, but the soundness theorem excludes them.

## Consequences

- The most change-heavy part of the checker has theorems about the code that ships. The proof
  found a real bug in the old table (a variable far from the dense cells was shadowed when the
  cells grew over its index).
- Edits to verified code, performance-only ones included, need proof repair. That cost is
  accepted.
- The Verus dependency is `vstd`; the clean dev build of the crate takes about 10 s instead of
  0.3 s.
- The rest of `unifier.rs` and the checker above it are unverified, and
  `proofs/verus/README.md` lists every call from the checker that bypasses the verified fragment.

## Amendment 2026-12-01: Verus

Decided by the owner. **Verus replaces Aeneas.** The spike ran both tools on one crate (#743,
#745, #746). Both proved the base-and-function fragment in about one session; the choice turned on
churn and friction:

- Changing the code under proof (path compression, label-ordered rows) cost minutes in Verus. In
  Aeneas it cost about 12 minutes and 25 compile iterations in one case, and rejected six
  constructs in the other (no early `return` in a loop, no `is_none`, `err`, `is_empty` or
  `&mut [T]`), so the Rust had to be bent.
- Verus also covers memory safety, overflow and termination for the whole crate; Aeneas covered
  the fragment's soundness only.
- Aeneas needed a pinned nightly, Charon built from source, scripted fixups and a patched
  `Primitives.v` with leftover axioms.

The cost the owner accepted is decision 2 above: the audit of the restated rules is by hand.

## Amendment 2026-12-05: the whole engine, in slices

Owner: "start in on it". The pieces of the inference engine move under proof one slice at a time,
each behind the existing checker API, each with a Verus specification restated from the calculus
and audited by hand. Escapes to unverified code are trait calls (`Outside`, `Env`, `Withheld`) or
caller-supplied lists. Built:

- **A1** instantiation (`inst.rs`), **A2** generalization (`quantify.rs`), **A3** the environment
  index and its sync (`envindex.rs`, `resolve.rs`, `envtrack.rs`);
- **A4** held equations: reachability for the cycle cut (`cycles.rs`), deciding a presence only
  shrinks what a type ends in, and `reheld_ty` (in `inst.rs`);
- **A5** numeric widening (`flow.rs`), **A6** recursive groups and introducing `Rec`
  (`quantify.rs`, `rec.rs`), and that bindings are never replaced and variable-to-variable
  bindings are acyclic (`store.rs`).

A7, retiring the Rocq W's soundness proofs, was not done: Rocq W stays as the model the differential
tests run (ADR 0045, decision 4).

## Amendment 2026-12-11: Coq stops at the row unifier; Verus carries it

Decided by the owner. **Phase 7 stops the Coq proof that W's unifier is complete over rows with
entries of uncertain presence.** An entry of uncertain presence is `l^p: T`, a field that exists
only if its presence `p` is `Unit`. Statement A, the completeness theorem for W, takes the
unifier's behaviour on such rows as a named hypothesis, `UnifierMostGeneral`, which the Verus
proofs of the real unifier carry. This supersedes the owner's 2026-12-03 choice to finish statement
A in Coq. It does not change ADR 0037 decision 2 (W must infer principal types); it changes how
that is evidenced.

Unification with presence variables is not unitary in general: `{l^p: a | r}` against
`{l^q: b | r}` has two incomparable families of solutions, so "most general" holds only over a
restricted class of substitutions, and each round of the Coq row induction produced a new
counterexample. Coq keeps W's soundness, the closed completeness theorems that need no absent
entries, and the corollaries of statement A; 57 files (22,392 lines) of the row induction were
deleted. The last commit that builds them is `351df872`.

- **Absent fields' types are ignored** (owner, same day): an optional field keeps one type
  whether or not it is present, so the checker's rules already ignored the type of an absent
  field.
- **The gap above the unifier.** An inventory of what the checker does around the unifier that no
  Verus theorem covers is in `proofs/verus/README.md` ("The gap above the unifier").

## Amendment 2026-12-12: `nodupT` is a premise of `UnifierMostGeneral`

`UnifierMostGeneral` gains `nodupT T1` and `nodupT T2` (no label repeats on any record spine).
The stronger `rows_wf` is false at W's calls (`fn(r) r.0` builds `{0:a | r5}` with a fresh `r5`
that lacks nothing). `nodupT` held at all 328,278 `unify_tD` and `unify_rD` calls on every fifth
program of the corpus. A proof of `StatementA` owes it at every call. Verus states the premises
on the inputs with the store's bindings applied, because W applies its substitution before it
unifies and the Rust unifier meets inputs unresolved.

## Amendment 2026-12-14: the premises of `UnifierMostGeneral`, in three parts

Decided by the owner (#1021). Each part widens a premise or a conclusion so the hypothesis is
true of every input W accepts. None changes a checker verdict.

- **The re-choice ranges over dead-only atoms** ("ignore dead-only vars"). The conclusion may
  give any image to an atom that occurs in both inputs only inside fields the witness reads
  absent (`ReChoice`).
- **Entries that meet through a variable agree** ("an optional field keeps one type whether or
  not it's present"). A new premise `MeetsAgree` says that entries which meet only once a
  variable is bound have agreeing types under some re-choice.
- **A re-choice re-reads bound variables.** In Verus, the re-choice may also move a variable bound
  in the store before the call. Rocq has no prior store, so it needs no such clause.

## Amendment 2026-12-14, fourth part: V3 stops, and the gap is named

Decided by the owner (#1021): V3 ships what is proved. In Rocq, `UnifierMostGeneral` splits into
`UnifierMostGeneralCertain`, the class Verus proves (`mg_arm`: a variable against a type that is
neither it nor a record, or two inputs with no entry of uncertain presence, no tag group and no
recursive type), and `UnifierMostGeneralUncertain`, the rest, which nothing proves and
`differential/rowfuzz` tests. The split keeps the gap at the unifier, where it can be named;
an exception stated over W's run would not be a statement about the program. On the differential
corpus of 51,862 programs, 4,801 (9.3%) make a call outside `mg_arm` because of an entry of
uncertain presence, and 6,533 more (12.6%) make one only because of a recursive type (the checker
types a list as a recursive type).

## Amendment 2026-12-14, fifth part: the Verus proof work winds down

Decided by the owner. V4 closes with its gaps named, and V5 is not done. What stands:
`plain_on_fragment` says a run on statement A's fragment is `plain` unless the run names why. The
remaining sites (the mirrored order, row variables with row kinds, entries of uncertain presence,
lists, the entry point's restatement) protect inputs the corpus never produces, and the
differential keeps checking the shipped unifier on everything the corpus does produce.
[ADR 0045](0045-certified-acceptance.md) replaces the leftover work.

## Amendment 2026-12-14, sixth part: loops through an open row

Decided by the owner (#992). The "both absent" loop rule does not apply to a loop through an
optional entry whose rest is an open row (a row bound to a parameter that no entry lacks). The
checker keeps accepting such programs and gives the entry a recursive type where it cannot cut, so
no verdict changes. `CutLoops` is a hypothesis of statement A, so a program whose loop only an open
row could cut sits outside the theorem, not against it.

## Amendment 2026-12-16: the file layout

Splitting `unify/src/plain.rs` into `unify/src/plain/` and the Rocq files into subject
directories ([ADR 0046](0046-clean-architecture-and-file-size-policy.md)) moved the code the
proofs name; the paths in `proofs/verus/README.md` and `docs/verification.md` are the current ones.
