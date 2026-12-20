# ADR 0037 — The proofs cover the whole language, and CI blocks a feature without one

- Status: accepted (2026-11-13)
- Amends: ADR 0030 ("the parser is verified for the core fragment only"), ADR 0032
  §5 ("neither proof route is needed now").
- Context: issue #435. `proofs/goat.ott` and `goat_ln.ott` define the core
  calculus; `proofs/Soundness/Sound.v` proves `progress`, `preservation` and
  `soundness` for it with 0 admits; ADR 0030's T1–T3 verify the parser for the
  same fragment.

## Context

The core calculus has numbers, booleans, n-ary functions, let-generalization,
and records as scoped-label rows with construction and projection. Everything
else goat ships is outside it: Unit, strings, `if`, arithmetic, comparison,
recursion, the value restriction (ADR 0027), tags, variants, `match`, lists,
spread update-or-extend (ADR 0033), inferred recursive record types (ADR 0032),
methods and `self` (ADR 0034), dot calls on any receiver (ADR 0031) and
structural ordering (ADR 0036). The proofs say nothing about any program that
uses them, which is nearly every program a kid writes.

A completeness proof (decision 2) would have caught the method-chaining refusal
(#432) before merge: the checker rejected programs its own rules (ADR 0033) say
are well typed.

## Decision

1. **Scope: the whole language.** Every construct in `grammar/goat.peg` is in
   the calculus, with its typing rules and a small-step semantics. Out of scope:
   reference counting and memory layout (Perceus), mono and codegen
   correctness. Those are compiler-correctness claims, not type-system claims.
2. **Two theorems per feature.** (Amended 2026-12-19, below: soundness plus an
   enforced certificate; the second theorem is retired.)
   - **Soundness of the rules.** A program the typing rules accept can't get
     stuck (progress and preservation), as `proofs/Soundness/Sound.v` proves for the core.
   - **The checker matches the rules.** A formal model of the checker's
     inference algorithm is sound (every type it infers is derivable from the
     rules) and complete (it infers a principal type for every program the
     rules accept). A checker that refuses a well-typed program, as in #432,
     breaks completeness.
3. **Recursive types are iso-recursive in the calculus, with an elaboration
   theorem.** The calculus has `mu a. T` with explicit fold and unfold. The
   checker keeps its equi-recursive types (a type equals its unrolling), which
   need no annotations. The theorem that aligns them: every program the
   checker's algorithm accepts elaborates, by inserting folds and unfolds, into
   a program the iso-recursive rules accept, with the same behaviour. That is
   where the checker and the proof meet, and the checker-model proof of
   decision 2 is stated over that elaboration.
4. **Hard gate in CI.** Once this ADR is accepted:
   - the `coq` workflow runs on every PR, not only on PRs that touch
     `proofs/` (a PR that touches nothing it builds finishes in seconds), and
     becomes a required check on `master`, because a path-filtered required
     check never reports on other PRs and blocks them;
   - a `proof-gate` job, also required, fails a PR that changes
     `grammar/goat.peg`, the checker's typing (`checker/src/infer.rs`,
     `lower.rs`, `ty.rs`) or the prelude's language surface without changing
     `proofs/`, unless the PR carries the `no-semantics-change` label and its
     body says why (for example a diagnostic-wording change);
   - a PR that changes the grammar, a typing rule, or the evaluation semantics
     must update the `.ott` files, `docs/semantics.md` and the proofs in the
     same PR, with 0 admits (`make -C proofs ci`, `EXPECTED_ADMITS = 0`);
   - the existing gaps are a backlog worked in the phase order below; until
     a phase lands, a PR that touches a construct in it must close that phase
     first. A change that only rejects more programs for a host reason (for
     example ADR 0035's "the model can't hold a plain function") is outside the
     calculus and not gated.
5. **Phase order**, each phase a ticket that ends with both theorems for its
   constructs and the parser fragment extended to match:
   1. Unit, strings, `if`, arithmetic, comparison of base types.
   2. Recursion and the value restriction.
   3. Tags, variants, `match`, lists.
   4. Spread update-or-extend with presence variables.
   5. Iso-recursive types, the elaboration theorem, methods, `self`, `.` and
      `::` on any receiver. (Amended 2026-11-20, below: the calculus half of
      iso-recursive types moves ahead of phase 3.)
   6. Structural ordering as a typed primitive.
   7. The algorithm proof for the core (decision 2's second theorem), then
      extended phase by phase; and the parser over the full grammar.

6. **The proven algorithm is tied to the Rust checker by differential testing.**
   (Retired 2026-12-19, below, for inference; the lexer and parser differentials stay.)
   The algorithm proof of decision 2 covers a model of inference written in
   Coq. That model is extracted to an executable and run against
   `checker/src/infer.rs` on the whole test corpus in CI (the nightly fuzz that
   also ran it was retired 2026-12-16, see the amendment at the end). Any disagreement, in accept or reject
   or in the inferred type up to renaming, fails the run. A disagreement is
   caught only on programs that are tested; that is the accepted gap.
   - Rejected for now: replacing the Rust checker with the extracted Coq one
     (it must build for `wasm32-unknown-unknown`, keep spanned kid-facing
     diagnostics and match today's speed, a large rewrite), and verifying the
     Rust directly (the tools for Rust code of this kind are immature). The
     first is reconsidered once the algorithm proof covers the whole language.

## Amendment (2026-11-20): iso-recursive types move ahead of phase 3

Decision 3 put iso-recursive types in phase 5. Issue #488 moves the *calculus*
half forward, so the phase order reads:

1. Unit, strings, `if`, arithmetic, comparison of base types.
2. Recursion and the value restriction.
3. **Iso-recursive types in the calculus** (decision 3's `mu`, `fold` and
   `unfold`, with guarded recursion). Done in #488.
4. Tags, variants, `match`, lists.
5. Spread update-or-extend with presence variables.
6. **The elaboration theorem**, methods, `self`, `.` and `::` on any receiver.
7. Structural ordering as a typed primitive.
8. The algorithm proof for the core, then extended phase by phase; and the
   parser over the full grammar.

Why the reorder: tags and lists are recursive (`mu t. <Empty | Link: {0: a, 1: t}>`),
and a phase that adds a binder to `typ` after the tag rules exist would change
their statements (the phase-2 lesson: a type-system change made late rewrites
every lemma already written). Doing it before tags costs one pass over the
existing files. Decision 3's elaboration theorem needs variants, methods and the
algorithm model, so it stays with the later phase.

What #488 settled, with the owner (`docs/archive/recursive-types-plan.md` has the
options weighed):

- `fold(e)` and `unfold(e)` are explicit terms, `fold` is unannotated, and
  `unfold(fold(v)) ⟶ v` is the only new redex.
- Recursion is **guarded**, as ADR 0032 has it (under a record field and a
  function type): `T-Fold` and `T-Unfold` require it, so `mu t. (t) -> t` has no
  term. A variant payload will guard on its own in the tag phase.
- Type equality on `mu` is congruence only: no unrolling equation, so the
  recursion is iso.
- The binder is a de Bruijn index in the grammar (`typ_Bvar n`, `typ_Mu T`),
  with unrolling and closure written by hand. The bound index has no sort, and a
  `mu` satisfies only `Any`.
- The parser fragment does not change: `mu`, `fold` and `unfold` have no surface
  syntax.
- Algorithm W does not produce a `mu`: it rejects `fold` and `unfold`, and its
  occurs check refuses to bind a variable to a type with a free index. Extending
  it is a follow-up (#497).
- The type of an open-extensible recursive receiver (ADR 0034 decision 3) waits
  for methods and `self`; the intended reading is `forall r. mu t. {moved: (t) -> t;
  x: Int | r}`.

## Amendment (2026-11-22): what the elaboration theorem states

Decision 3's "with the same behaviour" is made precise, in `proofs/Inference/Elaboration/Elab.v`
and `docs/archive/phase5-proof-plan.md` section 2.3.

- **The theorem is the soundness of W, with W returning the elaborated term.**
  `infer_elab fuel e = Some (D, e', T)` implies `typing D nil e' T` and
  `erase e' = e`. There is no second, equi-recursive typing relation.
- **`erase` drops `fold` and `unfold`.** `erase_step` says a step of an
  elaborated term is a step of its erasure, or an `unfold(fold v) --> v` that
  erasure cannot see; `erase_traps` says the same of a trap.
- **Head coercions only.** A mismatch between a mu type and its unrolling is
  repaired by one `fold` or `unfold` at the node (`coerce_typing`), so
  `erase e' = e` holds exactly. A program that needs a coercion below a function
  type or a record field would need an eta-expansion; it is outside the theorem
  and counted under `DeepCoercion`. The measurement behind this choice is in the
  plan, section 3, Q3.
- **The equality W's unifier decides** is the bounded-unrolling relation
  `T ~~[n] T'`, not a coinductive bisimulation.

## Amendment (2026-11-22): what phase 5 proved, and what it did not

Phase 5 (#454, stages 1 to 7) landed the elaboration theorem as the amendment
above states it, with these additions that the work settled.

- **W ties knots and returns the elaborated term.** `infer_elab_sound` and
  `infer_guarded` (every recursive type W returns is guarded) are checked closed
  in `proofs/Assumptions.v`, 19 theorems in all, with 0 admits and no axioms.
  `unify_grp` ties the members of a recursive group, and `unify_pw` is gone.
- **Head coercions, as the amendment chose.** A difference below a function type
  or a record field is refused, not eta-expanded.
- **Methods are in the rules.** `T_Obj` gives every method of a literal one
  receiver (ADR 0034 decision 2, the owner's answer to the plan's question 1),
  and W's literal case infers each method with that receiver in scope.
- **The parser fragment covers a dot call on any receiver** (ADR 0031 decision 2),
  and `::`.
- **The differential test compares the result.** Of the 42 recursive-type programs
  in the corpus, 31 are compared with 0 mismatches. `differential/README.md` holds the
  per-feature skip counts.

Not proved, and still open. Each is sound (W or the calculus refuses more than the
checker accepts) and the differential test counts it:

- 11 recursive programs W refuses (#606; corpus lines 7, 18, 291, 254, 299, 300,
  288, 292, 301, 312, 315): a row variable meeting a row that contains it (3) and
  a tail variable inside the other row (3), both refused after a prototype row
  knot because the sides differ by an unrolling below a record with an open row,
  which has no coercion; a deep coercion (3); two mus for one regular tree
  (`step(ball).x`), which needs a coinductive equality (1); and a group member
  that needs a `fold` around its whole lambda (1).
- No `lacks` sort on a row variable, so a spread over a row-variable tail has no
  derivation (#564).
- No theorem that `{...lit, x: 1}.a()`, a method literal spread and then called,
  has no derivation; the checker and W both reject it.
- (Closed by #628.) The 65 programs with a recursive group a value binding uses
  before its last member are compared: the checker now infers and generalizes
  the group before it types that value.

Decision 3's elaboration theorem is therefore proved for the programs W accepts,
and W's completeness against the checker is measured and not proved, as
decision 6 accepts for the algorithm.

## Amendment (2026-11-23): what phase 8 proved, and what it did not

Phase 8 (#457, stages 1 to 8) extended the parser claim from the core fragment to
the whole grammar except `foreign` declarations and the structured type syntax
(phase 6b).

- **T1 over text, as a dichotomy.** A source the lexer model and the PEG accept
  denotes a locally closed term or is a shape lowering reports (`Reject`).
  `parse_text_denotes` and `parse_fuel_denotes_lc` are in `proofs/Assumptions.v`; the
  first rests on the two Unicode identifier predicates only
  (`parse_text_denotes_xid`, last in the file).
- **T2** is for any grammar; **T3** covers the printable core, grown through
  stages 3 to 7 to the operators, tags and `match`, lists and recursive groups,
  over a tag table.
- **The parser is executable.** `parse_fuel` with `pf_sound` is extracted and
  compared with `parser::interp::parse` (decision 6's stance: tied by testing,
  not verified). The lexer is tied the same way.
- **Not proved.** Lowering, the Rust interpreter and lexer, recovery (a Rust test
  holds that valid input recovers to the strict tree), the Unicode tables, the
  formatter's style, `foreign` and the structured type syntax, and the equality of `Den`'s
  function groups with the checker's `settle` (`proofs/Syntax/Groups/`).

## Amendment (2026-11-25): what the completeness theorem proves, and what it does not

Phase 7 (#456) proved algorithm W complete for a fragment of the language, as
`infer_complete_core_plain` (`proofs/Assumptions.v`, closed under the global
context).

- **Proved.** Take a closed program built from variables, constants, `program`,
  a call, `if`, the operators, a comparison, `float(e)` and `let`, and a
  derivation of it in the monomorphic core (`mtyping`, `proofs/Completeness/Fragment/Collapse.v`): the
  rules of `typing` at `d_any` with every `let` binding a monotype (a binding of
  a value too, so long as it is used at one type) and the conversion rule, over
  any types, records and recursive types included. Then the algorithm succeeds
  from some fuel on, its elaborated term erases to the program, and its result
  `T'` is record-free with a substitution, respecting the sorts the run ends
  with, that sends `T'` to `psi T`, where `psi` replaces each record, recursive
  type and tag group in the derivation's type `T` by `Float`. On a record-free `T`
  the substitution sends `T'` to `T` itself. The collapse is sound because
  `Float` satisfies every sort, `teq` keeps the head of a type (so two
  convertible types have one image), and a program without records, tags,
  `fold` or `unfold` never builds or takes apart a value of such a type.
- **Not proved.** A `let` whose binding is used at two types (a scheme with a
  quantifier), the `Numeric`- or `Eq`-polymorphic `let`, `letrec`, records and
  their projection, spread and restrict, tags and `match`, recursive types and
  methods. The algorithm's incompleteness table (`docs/archive/phase7-proof-plan.md`
  section 3) stands for them, and so does its measurement: the corpus
  differential (`make differential`) and the nightly fuzz (stage 7.10) compare
  the checker with the extracted algorithm on what the theorem does not reach.
  A rejection by the algorithm of a program outside the fragment is therefore
  still a finding for those tests, not a theorem.
- **Why the collapse stops at the monomorphic core.** A scheme is a type with
  quantified variables, and sending every record to `Float` is a substitution
  only on monotypes: under a quantifier it changes which variables occur, hence
  which atoms the `let` generalizes and which the premise's environment sorts.
  The polymorphic `let` needs a collapse that keeps the quantifier and a
  renaming of a scheme's atoms; neither is in this stage.

## Consequences

- Language work slows by the cost of each proof, and the first PR to touch a
  construct in an unproven phase carries that phase.
- `docs/semantics.md` becomes the single readable statement of the language,
  kept in lockstep with the `.ott` files by the gate.
- Making `coq` a required check makes the Coq Docker job's time and flakiness
  part of every merge.

## Amendment (2026-11-30): the polymorphic `let`

Stage 7.9b added `infer_complete_core_poly` (`proofs/Assumptions.v`, closed
under the global context) for the polymorphic `let`.

- **Proved.** A closed program built from the same constructs, with a derivation
  in `ptyping` (`proofs/Completeness/Fragment/PolyLet.v`): the record-free core over contexts of
  schemes and an arbitrary kinding environment, where a `let` of a value
  generalizes every atom of its binding's type that the context lacks, at any
  sorts the binding's derivation is checked under (`Numeric`- and
  `Eq`-polymorphic bindings included), and each use instantiates the scheme at
  record-free types. Then the algorithm succeeds from some fuel on, its
  elaborated term erases to the program, and the derivation's type is an
  instance of the result under a substitution that respects the result's sorts.
- **Hypotheses, named.** Every type in the derivation is record-free (the
  class's own premise); a generalized atom is unsorted (`Any`) in the enclosing
  environment, and the generalization pins nothing (the unit type, `Tm = Unit`,
  in `T_Let`), so every atom of the binding's type the context lacks is
  generalized.
- **Why the collapse of `proofs/Completeness/Fragment/Collapse.v` does not extend.** Under a
  quantifier, sending a record to `Float` changes which atoms occur, hence which
  atoms a `let` generalizes: an atom held only under a record in the context
  is pinned in the original derivation and free (so generalized) after the
  collapse, and its sort in the enclosing environment need not be generalizable.
  The polymorphic class therefore keeps record-freeness as a premise instead of
  collapsing, and the monomorphic theorem keeps its collapse.
- **Still not proved.** Pinned generalization (`Tm` other than the unit type),
  `letrec`, records, tags and `match`, recursive types and methods.

## Amendment (2026-11-30): records without spread, first part

Stage 7.9c has not produced a closed theorem and adds no entry to
`proofs/Assumptions.v`. `proofs/Completeness/Fragment/RecordFreeCore.v` proves the induction's
cases for a projection and a restriction over the fragment (`DoneQ_proj`,
`DoneQ_restrict`) and the reading of a record-free core run as a premise
(`DoneQ_of_DoneW`), each from the already-proved unifier at the fragment. The
statement of completeness is unchanged: the proved fragment is the one of the
polymorphic-`let` amendment above, and records, tags, `match`, `letrec`, spread,
recursive types and methods remain covered by the differential check and the
fuzzer. The plan note (`docs/archive/phase7-proof-plan.md`, "stage 7.9c") lists
what a closed record theorem still needs.

## Amendment (2026-12-01): records, tags and `match` in the induction

Stages 7.9d and 7.9e add no entry to `proofs/Assumptions.v`. The induction
over the fragment (`infer_complete_Q`, `proofs/Completeness/Fragment/Induction.v`) now covers,
besides the 7.9d cases, a record literal without methods or spread
(`proofs/Completeness/Fragment/RecordLiteral.v`), tag construction (`proofs/Completeness/Fragment/TagConstruct.v`) and `match`
(`proofs/Completeness/Fragment/Arms.v`, `proofs/Completeness/Fragment/Match.v`), each from the already-proved
unifier at the fragment. The named hypotheses of the class `ctypingQ` are: types
are even and in the fragment (`PQ`), contexts bind monotypes, no generalizing
`let`, a method-free literal, a group whose parameter list has the declared
length (`length Ts = nparams w`) with the group's spine in the fragment, a match
the algorithm's well-formedness check accepts (`arms_wf_b`), and the arithmetic
premise that the operand is not a record when the operator's sort is Numeric or
Quot (the record-arithmetic gap). Not proved: the generalizing `let` and
variables at schemes, `letrec`, spread, absent entries, methods, recursive
types, the embedding of `ctyping` and `ptyping` into `ctypingQ`, and the
conversion from `typing`, so the closed headline for records waits. The
statement of completeness is unchanged.

## Amendment (2026-12-01): variables at schemes in the induction

Stage 7.9f adds no entry to `proofs/Assumptions.v`. `ctypingQ` now reads a
variable at an instance (`instQ`) of any scheme its context binds, and
`infer_complete_Q` covers it (`Q_var`). Two named class premises are new. First,
an instance sends every quantified presence atom to `Unit` (`PresI`): the
algorithm's run states `ps` of its type, so an instance that makes an entry
absent is outside the class, and conversion does not force the choice (a scheme
may have an instance with `Bool` there), so the class asks for it. Second, the
run's context is no longer required to bind monotypes. Not proved: the
generalizing `let`. Two things block it, and the plan's stage 7.9f note states
both as decisions for the owner: the bound `Av` cannot name the atoms of the
equations an inner derivation holds, and a `let` whose bound term holds an
equation on a presence the context owns takes the algorithm's absent
speculation, which the fragment has no `Bool` presence to describe. The
statement of completeness is unchanged.

## Amendment (2026-12-01): the presence-free `let` is staged

Stage 7.9g adds no entry to `proofs/Assumptions.v` and no rule to `ctypingQ`.
It proves `rh_t_nil` (a use of a scheme with no quantified presence atom holds no
equation) and records, in the plan's stage 7.9g note, why the ratified invariant
(run types hold no presence variable) is a unifier lemma over `rewrite_row`'s
pending presence variables, not a fact the existing steps carry. The statement
of completeness is unchanged.

## Amendment (2026-12-01): run types hold no presence variable

Stage 7.9g1 adds no entry to `proofs/Assumptions.v` and no rule to `ctypingQ`. It proves
the invariant the previous amendment named: the unifier's composed substitution leaves no
presence variable in a type whose presences are all `Unit` (`proofs/Completeness/Fragment/NoPresenceUnifier.v`). The proof
is the pending-presence measure through `rewrite_row`'s step: an intermediate substitution may
bind a row variable to `l ^ p : a ; r'`, and any substitution that sends the entry's presence
to `Unit` composes with it to one without presence variables, so the induction over the fuel
carries one pending atom and discharges it at the presence unification. The invariant is
threaded through `QS` (as `GNvP` on the run's context), through every unifier-calling case,
and through `DoneQ`, which now concludes with the held equations `nil`. The generalizing
`let` is stage 7.9g2. The statement of completeness is unchanged.

## Amendment (2026-12-01): the generalizing `let`, what blocks it

Stage 7.9g2 is partial. It adds no entry to `proofs/Assumptions.v` and no rule to
`ctypingQ`. `proofs/Completeness/Fragment/LetDerivationReads.v` proves the environment moves the `let` case needs
(`LiveG_dd`, `CIP_env`, read on the atoms of canonical representatives), and
`proofs/Completeness/Conversion/GenMono.v` exposes the instance `gen_monoT` builds (`gmT_inst_w`).

Two things the earlier notes expected to need decisions turned out not to. The class premise
that no scheme quantifies a presence atom is a theorem: the bound term's run type is `nv`
(stage 7.9g1), so its generalization has no presence atom and `ps` holds under every
substitution. The avoid-set quantifier needs no bound clause in `SemW`: the images of the old
live atoms under the premise's extension avoid the generalized atoms, because `SIg` gives `pf`
and `ps` of each `s1 x`, so `er_ap_sub` puts the atoms of the representative of an image
inside those of the representative of `Sg x`, which the avoid-set bounds.

## Amendment (2026-12-01): stage 7.9g3, partial

`CQ_Let` is still not in `ctypingQ`, and no entry joins `proofs/Assumptions.v`. The stage proves pieces the
comparison scheme needs: `CIP_frozen`, `pf_img`, `teq_pf_er`, `er_ap_lct`; `instAt` now states `prf` of its row
images. The ratified `pf`-of-live-images state clause is replaced by a derivation: `teq` relates a `mu` only to a
`mu`, so a type whose image is convertible to a type in the fragment has its atoms' images in the fragment.

What blocks the case is `PQ` of the comparison scheme's instance. The instance `gen_monoT`
builds sends a generalized atom to `ap_typ st' sr' (erT (sT S2 b))`, and `instQ PQ` asks that
image to be `pf`. Nothing gives it: `instAt` requires only `EvR` of the derivation instance's
row images, and `LiveG` says nothing about whether the images of live atoms and rows are `pf`.
The statement of completeness is unchanged.

## Amendment (2026-12-01): stage 7.9g4, the generalizing `let` is in `ctypingQ`

`ctypingQ` gains `CQ_Let`, and `infer_complete_Q` its case; `infer_complete_Q` and `infer_complete_Q_closed` stay
closed under the global context. No entry joins `proofs/Assumptions.v` and the statement of completeness is
unchanged.

`CQ_Let` carries the ratified avoid-set quantifier: the bound type `T1`, the sorts `k`, the kinds `rk` and the pin
type `Tm` are functions of a finite set `B` of atoms, and every premise (the pin and sort facts, the avoidance of `B`
by the generalized atoms and rows, the bound term's derivation in the extended environment, the body's derivation at
the scheme) is stated for every `B`. The induction picks `B` as the atoms of the images of the live set under the
current extension, so the extended environment agrees with the state's on everything live, and no other case changes.

The comparison `gen_mono_letQ` is `gen_monoT` run at `EvT` with a closed representative, then upgraded to `sch_leQ`:
the comparison instance's images are in the fragment (`pf_img`), its row sorts come from `Drow`, `NNI` from the
`NNL` clause of `LiveG`, and `PresI` from `nv` (`qpr_ap_mut`). The state moves between the two environments by
`QS_env`, `SemW_av` and `AvF` (the avoid-set on atoms and row variables, preserved by `AvF_limg`); the body runs from
`QS_bind_sch`; the run's step is the bound term's followed by the identity step `dis` returns for no equations
(`SemW_sid_after`).

Not done: embedding `ptyping` and `ctyping` into `ctypingQ`, so that `infer_complete_core_closed` and
`infer_complete_core_poly` become corollaries. `ctyping` has one derivation per `let`, not one per `B`, so only
`ptyping` embeds, by renaming each `let`'s generalized atoms away from `B` as `ptyping_ctyping` does, plus the
equivalence of derivations under pointwise-equal environments and contexts for `ctypingQ`.

## Amendment (2026-12-01): stage 7.9h, the polymorphic core embeds in `ctypingQ`

`ptyping` (the record-free core with polymorphic `let`) embeds in `ctypingQ`: `ptyping_ctypingQ` in
`proofs/Completeness/Fragment/PolyCore.v` redoes `ptyping_ctyping_n` for the `B`-indexed `let`. `infer_complete_core_poly` is now a
corollary of `infer_complete_Q_closed`; its old proof is deleted and the statement is unchanged. One entry joins
`proofs/Assumptions.v`, `infer_complete_records_poly`, so the list grows from 31 to 32 closed theorems (the
lexer's `parse_text_denotes_xid` stays last).

The embedding needs the generalized atoms of a `let` renamed away from `B`, for every `B`, so the swap is a function of
`B`. `swap_g` rebuilds the renamer of `proofs/Completeness/Core/Freshen.v` with a witness in `Type`: `fresh_even_sig` takes the least
even atom outside a finite set by `constructive_indefinite_ground_description_nat`, which adds no axiom. A variable is
read at `instQ`; for a record-free scheme the row-sort, numeric-record and presence clauses are vacuous
(`pinst_instQ`). `ctypingQ` needs no invariance under pointwise-equal environments or equivalent contexts, because
each premise's environment is moved on the `ptyping` side (`ptyping_pw`, `ptyping_al`) before the induction
hypothesis applies.

`infer_complete_records_poly` is the closed headline over the fragment: for `ctypingQ d_any nil e T`, the closed entry
point succeeds from some fuel on, the result erases to `e`, and its type has an instance, under a substitution that
respects the environment's sorts and row kinds, convertible to `T`. Every limit is a premise of a `ctypingQ` rule
rather than a hypothesis of the theorem: no spread, no `Bool` presence (`PresI`), no arithmetic on a record
(`CQ_Arith`, issue #720), no `letrec`, and types in the even fragment (`PQ`).

`infer_complete_core_closed` stays, with its dependents `infer_complete_core_plain` and the monomorphic
`rtyping` conversion. It is stated for `ctyping`, whose `let` carries one derivation fixed at a bound `Av`, not one per
avoid-set, so `ctyping` does not embed in `ctypingQ`; deleting it would also delete the plain headline's proof.

## Amendment (2026-12-01): stage 7.9i, the monomorphic core and `typing` convert to the fragment

`rtyping` (the monomorphic core) embeds in `ptyping` (`proofs/Completeness/Fragment/MonoEmbed.v`), so `infer_complete_core_plain` is a
corollary of `infer_complete_core_poly` and of `infer_complete_Q_closed`, with its statement unchanged. The old
induction over `ctyping` is deleted: `infer_complete_core`, `infer_complete_core_closed`, `infer_complete_core_mono`,
`rtyping_ctyping`, `ptyping_ctyping`, and the lemmas only they used. This supersedes the 7.9h line that
`infer_complete_core_closed` stays.

`qtyping` (`proofs/Completeness/Fragment/FromTyping.v`) is the fragment of `typing` that `ctypingQ` covers, in `typing`'s own premises, with
each limit a named premise of one rule: types in `PQ`, no `Bool` presence (`PresI`), `NoRecordArith` (issue #720),
conversion by `teq`, a `let` of a value that generalizes nothing (`NoGenLet`), and no rule for spread, `letrec`, methods,
`fold` or `unfold`. `qtyping_typing` shows it is a restriction of `typing`; `qtyping_ctypingQ` converts it;
`infer_complete_typing_records` is the headline over a closed derivation. It joins `proofs/Assumptions.v`, so the
list grows from 32 to 33 closed theorems (the lexer's `parse_text_denotes_xid` stays last). No axiom and no admit.

Stage 7.9j closes one of the two gaps. `atyping` (`proofs/Completeness/Fragment/AnyRenaming.v`) drops the premises that fix a derivation's
atoms and renames a derivation over rows, tags and `match` (`atyping_ren_mut`); `proofs/Completeness/Fragment/AnyConversion.v` converts it to
`ctypingQ` by swapping each node's invented type to fresh even atoms. A `let` is read at the binding's own type, which
also covers `T_LetMono` at a value. `infer_complete_typing_records_any` is the headline beside
`infer_complete_typing_records`, which it subsumes (`qtyping_atyping`); the list grows to 34. No axiom and no admit.

Stage 7.9k closes the other gap, the generalizing `let`. `atyping` gains `AT_LetG` and contexts of schemes, renaming is
by a pair of involutions (type atoms and row atoms share a namespace that a `let` must split), and the `let` case
(`proofs/Completeness/Fragment/AnyLet.v`) builds `CQ_Let`'s avoid-set family from the `let`'s own swap: one swap makes the atoms its
scheme leaves free even, then for each avoid-set a swap sends the generalized atoms to fresh even ones. The bound term
moves by `atyping_mono` (the renamed environment only refines the original's sorts), the body by `atyping_al`. `qtyping`
drops `NoGenLet`, and `infer_complete_typing_records` becomes a corollary of `infer_complete_typing_records_any`
(`qtyping_atyping`); `qtyping_ctypingQ` is deleted. The list stays at 34. No axiom and no admit. The plan's 7.9j note
lists what remains of statement A.

Stage 7.10a covers the recursive group. `ctypingQ`, `atyping` and `qtyping` each gain a `letrec` rule shaped like the generalizing `let` (members under `LEnv` with the group name at the monotype of its row, body at `gen` over the context), and the conversion renames it twice (`cv_letrec`). The run gives each member a fresh variable, `unify_grp_cpl` shows the plain unifier meets every member with its variable on the fragment (so the lambda-coercion fallback in `unify_mem` is never taken), and the body runs from the generalized group. No premise was added: W accepts every function group the rules type in the fragment. `infer_complete_typing_records_any` now covers `letrec`; the list stays at 34. No axiom and no admit.

Stage 7.10b covers the object literal, and finds that no object literal is in the fragment. `T_Obj` gives every method of a literal the receiver `Rs`, the literal's own row with a tail, and asks the method's type to equal a function from `Rs` up to unrolling (`meths_shared`). `Rs` holds the method's own entry, so the type contains itself and its equality needs a `fold` or `unfold` step: the fragment's types have no recursive type. `meths_flat` is `meths_shared` without the unrolling (`teq` in its place). `teq_sz` shows `teq` keeps a count of a type's constructors, an absent entry as nothing, so `meths_flat_no_meth` shows a literal that meets the receiver by `teq` has no method field. `qtyping` gains `QT_Obj` with `meths_flat` as the named premise, `qtyping_typing` reads it as `T_Obj`, and `qtyping_atyping` discharges it, so `atyping` and `ctypingQ` gain no rule and the headline list stays at 34. The line to statement B is exact: the premise would be `unroll_eq` itself if two `pf` types that are `unroll_eq` were `teq`, which is not proved (the inversion lemma ADR 0034's proof addendum names), and the object literals the checker accepts need `mu`, `fold`, `unfold` and the knot-tying unifier. W's completeness for them is statement B's. No axiom and no admit.

## Amendment (2026-12-03): the unifier is tied by proof

Decision 6 ties the proven algorithm to the Rust checker by differential testing. For the unifier
that is no longer the whole story. ADR 0044 (2026-12-01 amendment) verifies the real
`unify/` crate with Verus, inline in `unify/src/*.rs`, and the shipped unifier runs that verified
code first: `unify_plain` in `unify/src/plain/mod.rs` handles every pair inside its fragment and hands
the rest to the old code. On the equivalence corpus, 1,152 of 1,167 row pairs sit wholly inside
the verified kernel (`checker/tests/plain_coverage.rs`). For those, soundness is a theorem about
the code that runs, not a test result. The Coq model and the differential test stay: they cover
everything the Verus kernel does not.

What the theorem does not cover, stated plainly:

- **Recursive types (knots).** A run that unfolds a recursive pair, or meets one again, carries
  soundness, well-formedness and finiteness only. The most-general and refutation claims are
  withheld from it (`Run::unclaimed`), because `apply` and `reads` treat a recursive type as a
  constant. Tying a knot (the occurs check hitting) goes to the old code.
- **Receivers and methods.** `unify_selves` and the `(r.f)(x)` method slots are not verified. A
  pair whose head is a receiver variable escapes to the old code, which is trusted only to keep
  the store well formed.
- **Presence (`Maybe`).** A run that unifies an entry of uncertain presence carries soundness
  only. `absent_lacks`, the surface through `Maybe`, and `req.rs` for `Maybe` are open (#756).
- **Everything outside the kernel.** A pair that escapes claims nothing; the rest of the unifier
  has unit tests and the differential test, as before.
- **Trusted assumptions.** The proofs rest on the table in `proofs/verus/README.md` ("Trusted
  items"): vstd's specifications, the `Outside` trait's contracts for the old code, and
  the finite store at entry, among others.

The gate follows. A PR that changes `unify/**` must pass the `verus` check
(`.github/workflows/verus.yml`), a required check. The `no-semantics-change` label does not apply to
`unify/**`: its ground (no typing rule, grammar or evaluation semantics changed) says nothing about
a file whose code is the proved artifact. The label still waives the Coq-gated paths (grammar,
`checker/src/{infer,lower,ty}.rs`, prelude) in a PR that also changes `unify/**`; `verus` alone
gates the `unify/**` part.

## Amendment 2026-12-14: the calculus gains an equi-recursive conversion

[ADR 0045](0045-certified-acceptance.md) adds a conversion under which a recursive type equals its
unfolding, beside `T_Fold` and `T_Unfold`, which stay. Decision 3's calculus is no longer only
iso-recursive, and decision 2's completeness theorem for the Rust checker is deferred.

The design and re-proof plan are in `docs/design/equi-recursive-conversion.md`: the conversion
is a new relation beside `teq` (not an edit of it), added to `typing` as one rule, so every
existing derivation stays valid.

## Amendment (2026-12-16): no nightly fuzz differential

Decision 6 no longer includes "the fuzzer's programs nightly". The `nightly-fuzz.yml` workflow, the
`fuzz/` crate and the driver's `--serve` mode are removed, because a scheduled check nobody watches
is worse than a red one. The differential against the extracted algorithm runs on the corpus in
every `coq` build, as before, and the per-PR bolero tests in `parser`, `checker` and `cli` stay.

## Amendment (2026-12-16): a gated path is a file or a same-named directory

Decision 4's gated paths are each a file or a directory of the same name: `checker/src/infer.rs`
or anything under `checker/src/infer/`, and likewise for `lower` and `ty`, so splitting a file
into a module directory ([ADR 0046](0046-clean-architecture-and-file-size-policy.md)) keeps it
gated. `checker/src/inferx.rs` is not gated. The patterns and the verdict live in
`.github/scripts/proof-gate.sh`; `proof-gate-test.sh` checks the verdicts on every PR, and CI's
`gate-paths.sh` fails when a pattern matches no tracked file. `cert/**` is gated by `verus` as
`unify/**` is (ADR 0045, decision 8), and the gate's notice says so.

## Amendment (2026-12-19): soundness plus an enforced certificate; Rocq W and completeness are retired

Decision 2 now asks of each feature:

1. **Its typing rule and soundness case** in the Rocq calculus (`proofs/Calculus/`,
   `proofs/Soundness/`): progress and preservation, the specification.
2. **The matching certificate-checker clause.** `vtyping_sound` (`proofs/Certificate/VTyping.v`)
   says a valid certificate implies a typing, and the Verus-verified checker in `cert/` is
   enforced on every program the checker accepts (ADR 0045; the enforcement lands with S5 and S6).

The second theorem of the original decision, a Rocq model of inference (Algorithm W) proved sound
and complete, is retired, not frozen: `proofs/Inference/` (13,735 lines) and `proofs/Completeness/`
(29,251 lines) are deleted, and git holds their history. They proved a model, not the shipped Rust,
and cost about 43,000 lines to keep current. Wrong rejections and order-independence (the question
completeness answered) are carried by the differential tests, the fuzzers and the finished Verus
unifier proof (ADR 0044), which stays and takes no new work.

Consequences for the rest of the ADR:

- Decision 6's differential against the extracted algorithm is gone, with `Extract/Inference.v`,
  `differential/driver.ml`, the row fuzzer and the loop comparison. The lexer and parser
  differentials stay.
- Decision 3's elaboration lemmas that read an iso program as its source (`erase_step`,
  `erase_traps`, `coerce_typing`) stay as `proofs/Calculus/Elab.v`; the converse and the
  checker-side elaboration went with W.
- Decision 4's gate now means the calculus and the certificate: a PR that changes the grammar, the
  checker's typing or the prelude's language surface must change the typing rule, its soundness case
  or the certificate clause (all under `proofs/`, or `cert/`, which `verus` gates). The script
  (`.github/scripts/proof-gate.sh`) still tests for any change under `proofs/`; narrowing it to the
  calculus and `vtyping` lands with S6.
- The completeness amendments above (2026-11-25 and the stage amendments after it) describe a
  development that no longer exists. They stay as the record of what was proved.
