# ADR 0045 — Verify the shipped checker by certified acceptance

- Status: accepted (2026-12-14).
- Supersedes: [ADR 0044](0044-verify-the-real-unifier-with-verus.md), "Amendment 2026-12-14,
  fifth part" (the Verus proof work winds down). The rest of ADR 0044 stands.
- Amends: [ADR 0037](0037-the-proofs-cover-the-whole-language.md) decision 3 (recursive types are
  iso-recursive in the calculus) and decision 2's second theorem (the checker's completeness).
- Inventory: [docs/design/certified-acceptance-inventory.md](../design/certified-acceptance-inventory.md).

## Context

The proofs cover `typing` in `proofs/Calculus/Defs.v`, a calculus, and a Rocq model of Algorithm W
that is sound and (for a fragment) complete against it. The shipped checker is Rust. ADR 0037 ties
the two by a differential test, and ADR 0044 started tying the unifier by proof, with Verus.

Proving the whole Rust checker, `infer/` included, correct is expensive: it is about 4,700
lines of mutable state, held equations, flows and budgets, and ADR 0044 already measured the
repair cost of proof-covered code. The owner does not need the checker proved. The
claim worth having is narrower: **every program the shipped checker accepts is well typed in the
calculus**. That claim is soundness of acceptance, and it can be checked one program at a time.

This technique is called translation validation or certified acceptance. The untrusted checker
emits, with each acceptance, a certificate: evidence a much smaller program can verify. Only the
small verifier needs a proof. The checker can then change freely, because a wrong change makes a
certificate fail to verify, which is visible, instead of making a bad program run.

## Decision

1. **Every acceptance emits a certificate.** It holds:
   - the program as a term of the calculus (`exp` in `proofs/Calculus/Defs.v`);
   - the type of every node;
   - for each use of a polymorphic name, the instantiation of the scheme's quantified variables;
   - for each generalizing `let` and `letrec`, the variables generalized, and the sort and row
     kind chosen for each;
   - the kinding environment: each type variable's sort (`Any`, `Eq`, `Numeric`, `Literal`,
     `Quot`), each row variable's row kind (a sort plus the labels it lacks), and the tag groups
     the program declares.

   The certificate is data. It does not say how the checker found it.

2. **A small checker, proved in Verus, re-checks it.** It lives in a new crate, `cert/`
   (`goat_cert`), which builds for `wasm32-unknown-unknown` like the other compiler crates. Its
   specification is a relation `vtyping`, written in Rocq beside `typing`. `vtyping` is the
   algorithmic reading of `typing`: every premise is decidable and reads only what the
   certificate carries. A Rocq theorem proves `vtyping` sound against `typing`. A Verus proof
   shows the Rust code implements `vtyping`. Together they say: if `goat_cert` accepts a
   certificate, the program is well typed in `typing`, and `typing` is already proved to
   prevent stuck states (`proofs/Soundness/Sound.v`).

3. **Shadow first, enforce last.** Milestones S2 to S5 run the verifier next to the checker and
   only report disagreement (in CI and in the nightly fuzz). S6 enforces it: a program whose
   certificate fails to verify is rejected with a spanned diagnostic that says the compiler has
   a bug. The diagnostic follows the repo's rule that a user sees errors only from the checker
   (CLAUDE.md), with the same shape as the resource-limit exception: it is spanned, and it is
   an internal-bug report, not a verdict about the user's program.

4. **Completeness is deferred, not planned (phase C).** Proving that `infer` in Rust accepts
   every program `typing` accepts is not scheduled. Rocq's Algorithm W and its completeness
   theorem, statement A, and the differential test over about 50,000 programs stay as the
   evidence that the checker rejects only what it should. The unifier leftovers parked by
   ADR 0044's fifth part (#1078) stay parked. If phase C resumes, one decision is already made:
   flag variables (the method/plain markers on a record field) become a pool separate from type
   variables, kept as an invariant of the store.

5. **The calculus gains an equi-recursive conversion.** Today `typing` has `mu a. T` with
   explicit `fold` and `unfold` (`T_Fold`, `T_Unfold`), and ADR 0037 decision 3 states an
   elaboration theorem that inserts them. The checker's types are equi-recursive: a recursive
   type equals its one-step unfolding, and nothing marks where. A certificate that had to carry
   folds and unfolds would need an elaborator inside the trusted base. Instead `typing` gains
   a conversion rule (extending `T_ConvD`) under which a recursive type is convertible to its
   unfolding. Convertibility is decided by Brandt and Henglein's coinductive algorithm over
   contractive types (every path from the binder to an occurrence crosses a constructor, which
   the checker's types already guarantee). The change is additive: `T_Fold` and `T_Unfold`
   stay, no existing derivation changes, and the elaboration theorem stays true. What it
   amends in ADR 0037 is the claim that the calculus is *only* iso-recursive.

   *Amendment 2026-12-16.* The conversion cannot be added to `typing` while `T_Fold` and
   `T_Unfold` stay. `fold` and `unfold` are runtime boxes, and under a conversion that equals
   `mu B` with `B`'s unfolding a box can sit at a type whose head is not a `mu`: for
   `B = Int -> Int`, `fold (fun x -> x)` gets the type `Int -> Int`, so `(fold (fun x -> x)) 1`
   types at `Int` and is stuck (`docs/design/equi-recursive-conversion.md`). The route is
   therefore fold-free. A new relation `typing_eq` omits `T_Fold` and `T_Unfold`, and converts
   over `ceq`, an equality under which a recursive type equals its unfolding. Type safety is
   re-proved for `typing_eq`, `typing` implies `typing_eq` on terms without `fold` and
   `unfold`, and the exporter emits conversions where it would have emitted folds. `typing`,
   `teq` and the completeness development stay untouched, so every existing theorem keeps its
   statement, and the elaboration theorem stays true of `typing`. The sentence
   above, "`T_Fold` and `T_Unfold` stay, no existing derivation changes", now describes
   `typing` only; `typing_eq` has neither rule.

   *Amendment 2026-12-25.* The conversion of `typing_eq` is a congruence everywhere: two types
   convert when writing both out forever gives the same tree, including under record entries, tag
   groups and `mu`, with rows read at the row-variable kinds (`geq_conv_eq D`,
   `proofs/Calculus/ConvEq.v`). It replaces both `ceq` and the earlier relation, which compared
   record and group components without unrolling. The narrower relation cannot equate two
   spellings of one recursive type that differ inside a method, and a certificate built by hand
   must then pick spellings that agree (#1086). No other rule of the calculus changes, and the
   safety theorems keep their statements. `checked_sound` (`proofs/Calculus/ConvEqCheck.v`)
   proves a finite check for the equality, in place of the coinductive algorithm over
   contractive types named above: it needs no contractiveness, only that both sides of an
   assumed pair have a head. The certificate checker does not use this equality yet.

   *Amendment 2026-12-25 (the certificate relation).* `vtyping` reads `typing_eq`, not `typing`:
   it has no `V_Fold` or `V_Unfold`, its one conversion rule takes a `checked` set of pairs, and
   `vtyping_sound` concludes `typing_eq`. Decision 2's "sound against `typing`" now reads
   `typing_eq`. A certificate does not carry the set; the certificate checker builds it, so the
   certificate's size does not grow with the types a conversion unrolls.

6. **Trusted seams.** The proof leaves these on trust, and each is named so it can be shrunk:
   - **The exporter from HIR to `exp`.** It turns the checker's tree into the certificate's
     term, inserting `float` where the checker widens an `Int`, curry functions, and desugar
     `and`, `or`, `not`, patterns and function groups. It is the same function as the
     s-expression writer in `checker/examples/core_corpus.rs`, so the differential test
     against Rocq W already exercises it on every corpus program. A bug in it that makes a
     program well typed when the checker's tree was not is possible, and is the largest seam.
   - **vstd, Verus and Rocq**, as in the "Trusted items" section of `proofs/verus/README.md`.
   - **The backend honouring the certificate's float sites.** The certificate says where an
     `Int` is widened; mono and codegen must widen exactly there.

   The conversion from the checker's types to the certificate's is not on this list. A wrong
   conversion can only make a certificate fail to verify, never make a bad program verify,
   because the verifier reads the certificate alone.

7. **Stop rule, per milestone** (S0 is #1081, through S6, #1087):
   - The first counterexample to a specification halts that session, and is committed as an
     example or test.
   - A repair internal to the verifier or the exporter is the orchestrator's call.
   - A repair that touches a premise or conclusion mapped to Rocq's `vtyping`, or that changes
     any verdict, diagnostic or scale budget, goes to the owner, with at most two options and a
     recommendation.
   - A second escalation in one milestone stops it for re-planning.
   - At twice the estimate, the milestone halts and escalates.
   - A function over about 600M of Verus rlimit after one split halts the milestone.
   - Every `external_body` or `assume` not already listed in `proofs/verus/README.md` must be
     justified in the PR that adds it.

8. **Proof gate.** `cert/**` joins ADR 0044's gate: a change to it must pass `verus`, and the
   `no-semantics-change` label does not apply. The Rocq side (`vtyping` and its soundness
   theorem) lives under `proofs/` and is gated by `coq` as before.

## What the certificate asks of the checker

The inventory lists, for every HIR node, which `typing` rule would type it; for `Typed`'s fields,
which certificate field they fill; and, over the corpus, how many accepted programs use a
construct with no rule. Three findings shape the milestones:

- Builtins (`describe`, the write functions, `trap`), `foreign` declarations, host tags and the
  interactive contract have no rule in `typing`. They need a rule, or a host environment `D`
  the calculus is told about, before the verifier can accept programs that use them. The
  inventory counts how many accepted programs reach one. S1 decides the representation.
- `Typed` does not keep the store's sorts, row kinds or lacks. They are dropped when
  `infer_program` returns, apart from `number_vars`. S2 exports them.
- Instantiations are not recorded. They are derivable by matching a scheme against the type at
  the use, which the exporter can do, and the verifier then checks.

## Consequences

- The verified claim is exactly the one the owner wants: an accepted program is well typed. It
  holds for the shipped Rust, and it survives changes to `infer/`, because those can only
  break certificates, which the shadow phase and the fuzzers show.
- Verified code is small (the certificate checker), not 4,700 lines of mutable inference.
- A rejected program the checker should have accepted is not covered. That is phase C, and the
  differential keeps watching it.
- The certificate costs time and memory on every check. S2 measures it against the scale
  budgets before S6 enforces anything.
- The calculus gets a new conversion rule, so `proofs/Soundness/Sound.v` (progress, preservation) and the
  differential need re-proving over it. The rule is additive, so the work is a new case in each
  induction, not a rewrite.

## Amendment (2026-12-16): shadow disagreement goes through CI only

Decision 3 says the shadow verifier reports disagreement "in CI and in the nightly fuzz". The
nightly fuzz is retired (ADR 0037, 2026-12-16 amendment), so a disagreement is reported through CI
alone: the per-PR tests and the differential.

## Amendment (2026-12-25): the exporter attests the checker's types

The exporter derives a node at the checker's type by a conversion the verifier judges, and compares
no types itself. It MUST NOT add a writing that types a program at an instance of the checker's
types to make it verify, beyond the substitutions listed under "Layer 3" in
[`docs/verification.md`](../verification.md). A program that would need one stays uncertified until
the verifier's rules cover it.

## Amendment (2026-12-29): enforcement is on

Decision 3's last step is taken, on the owner's approval. `goat_checker::check` accepts a program
only when `goat_cert` verifies its certificate, in every target, and shadow mode with its
`GOAT_CERT_SHADOW` switch is gone. Nothing turns enforcement off.

- A refused certificate and an exporter failure are one error: goat has a bug, the program is not
  at fault, please report it. It blames the whole program, and a note carries the failure.
- A program the checker rejects is not certified, so its errors are what they were. Editor queries
  over a half-typed program do not certify.
- No shipped code can force a refusal. The test of one builds a `Checked` with a wrong type inside
  `goat_checker`.
- The owner's limit on cost replaces the earlier 25%: certifying may add 25 ms or a third of
  checking time, whichever is larger. About 8,000 second names for one value and one function of
  more than about 2,000 parameters are over it.
- A group of functions that all call each other is within the limit. Projecting member `l` of the
  group's record needs a row with `l` first, and writing each such row out costs the square of the
  group: 1.4 GB at 8,000 functions. The exporter now shares the rows of the other members, and
  `goat_cert` decides those conversions by a check proved sound against the same `converts`
  specification. A ring of 8,000 takes 0.3 s of CPU and 138 MB, against 0.24 s and 106 MB without
  certifying.

