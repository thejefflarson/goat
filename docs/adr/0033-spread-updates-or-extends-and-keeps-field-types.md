# ADR 0033 — A spread updates a field it has, extends with a field it lacks, and never changes a field's type

- Status: accepted (2026-11-11). The spike (see "Spike evidence") showed the
  typing carries the rule. It also showed that one knot per receiver is not
  enough for several methods; ADR 0034 addresses that by typing each method
  against its own record.
- Context: ADR 0011 (a shadowed field gets one layout slot; `lacks` constraints
  keep rest patterns sound), ADR 0028 (pure-extension spread recursion is
  rejected), ADR 0032 (methods on any receiver), PR #403 (two methods whose rows
  differ).

## Context

Today `{...r, x: e}` is typed as Leijen scoped-label extension: the new `x`
sits on top of `r`'s `x`, so the type is `{x: T_new, x: T_old | ρ}`. At run
time there is one `x` (ADR 0011), but the type remembers the shadowed one, and
the new `x` may have a different type.

Two consequences:

- A method that returns an updated copy of itself (`{...self, x: self.x + 1}`)
  returns a different type from the one it received. Every such method adds a
  shape that the recursive self type of ADR 0032 must cover. With three methods
  whose shapes differ, the nested knot of #403 grows past every budget.
- A kid can write `{...ball, x: "hi"}` when `x` is a number and get a record
  whose `x` changed type, which is never what they meant.

## Decision

1. **A spread over a field the record has is an update.** The new value must
   have the field's existing type, and the result has exactly the base's type.
2. **A spread with a field the record lacks is an extension.** The result is
   the base's type plus that field.
3. **A spread never changes a field's type.** `{...ball, x: "hi"}` when `x` is a
   Number is a type error that names the field and both types.
4. **Inference stays annotation-free with principal types.** When the base's
   type is not yet known (`set_x = program(r) do {...r, x: 1} done`), a field
   carries a presence variable, in the style of Rémy: in `r`, `x` is either
   absent or present at `Number`, and in the result it is present at `Number`.
   That is the single most general type, and it serves both an `r` with an `x`
   and one without.
5. **No record type ever holds two fields with one label.** Shadowing
   disappears from the type system and from layouts.

## Consequences

- ADR 0028 is superseded. `go = program(s) do go({...s, stop: true}) done` is
  an update or extension of `stop` at `Bool` and type-checks.
- ADR 0011 is simplified. With no shadowed fields, its one-slot rule is the only
  case. The `lacks` guard on rest patterns stays: spread can no longer reach
  it, but unification can. After `{x, ...r} = p`, returning `{x: 1}` where `r`
  is expected would need a row with two `x` fields, and the guard rejects it
  with "`x` was taken out of this record with `...`, so a record that has `x`
  can't be put back in its place". Rest patterns keep their meaning.
- ADR 0032's knot gets one shape per receiver: a method that updates `self`
  returns `self`'s type. The spike showed that this does not make #403's nested
  knots unnecessary: each method still has its own open self row.
- The Coq record model (`goat_ln.ott`, the row lemmas) changes from scoped
  labels to presence-annotated rows. This is the largest cost.
- Mono layouts get simpler: a record's labels are distinct.

## What the spike must show

- The typing rules and the unifier change for presence variables, and that the
  checker stays principal and annotation-free.
- A three-method model (`nudge` and `update` returning updated copies, `draw`
  reading `x`) type-checks and runs, through the interpreter and wasm, without
  #403's nested knots.
- `{...ball, x: "hi"}` is rejected with a message that names the field.
- Every existing spread, destructuring and rest-pattern test still passes, or is
  changed deliberately and listed.
- The cost of the change to the Coq records model, estimated (not done).

## Spike evidence (2026-11-11)

Branch `spike/404-spread-update`, cut from master `321103f`. A second branch,
`spike/404-on-403`, is the same change on top of #403's nested knots. Neither
is meant to merge.

**Verdict.** The typing rule carries. Presence rows give a principal,
annotation-free update-or-extend, a field-type change is a spanned error, and
#147 type-checks. The expectation that one knot per receiver then suffices does
**not** hold: the three-method model still does not finish checking, on master's
knot and on #403's. **Recommendation: accept the rule (items 1 to 5 of the
Decision), and drop the claim that #403 becomes unnecessary.** Rescope #403
rather than close it, and track the three-method blow-up as its own problem.

### What the spike built

- `Row::Maybe { label, pres, field, rest }` in `checker/src/ty.rs`: a field that
  is there or not, by a presence variable. The variable is an ordinary type
  variable id, bound in the same substitution to one of two constants,
  `PRESENT` or `ABSENT`. Generalization, instantiation and mono's `match_ty`
  therefore carry it with no second substitution. `resolve_row` turns a
  bound `Maybe` into an `Extend` (present) or drops it (absent).
- Spread typing, `infer_spread` and `override_field`: walk the base's row to
  the label. A present field is updated, and the new value must have its type. A
  presence-variable field is made present, by the same rule. A closed row
  without the label is extended. An open row (it ends in a row variable) that
  may have the label becomes `{l?: T | ρ'}` in the base and `{l: T | ρ'}` in
  the result. So `set_x = program(r) do {...r, x: 1} done` gets the one
  principal type `({x?: Number | ρ}) -> {x: Number | ρ}` and serves a record
  with an `x` and one without.
- Unifier: `surface` replaces `rewrite_row` and returns presence along with the
  field. A `Maybe` unified against a row that lacks the label has its flag bound
  to absent, and against a present field to present. The `lacks` table is
  Rémy's "this row variable never holds `l`" constraint. It now also records
  every label in front of a row variable, so no row gains a second `x`.
- Mono: `flatten_row` and `match_row` bind and read the presence constant. A
  spread already copied fields by label, so lowering is unchanged, and
  `layout_fields`' "first of each label" filter is now a no-op that could go.
- The error, spanned at the new value and free of type variables:
  `` `x` is `Number` in this record, and `...` keeps a field's type, so it can't become `String` ``.
  When either type still holds a variable it falls back to the plain mismatch.

### Findings

| # | Question | Result |
|---|----------|--------|
| 1 | Checker change, principal and annotation-free | Done. About 360 changed lines in `infer.rs`, 46 in `ty.rs`, 26 in `mono.rs`, 12 elsewhere. No annotation syntax. `set_x`, `go` (#147) and update methods each get one most-general type. One loss against full Rémy: an absent field's phantom type is still unified, so two absent `x?` fields at different types in one row force them equal. Dropping the type when the flag goes absent would fix it. |
| 2a | `{...ball, x: "hi"}` with a numeric `x` | Rejected with the message above. |
| 2b | #147 `go = program(s) do go({...s, stop: true}) done` | Checks (`pure_extension_spread_recursion_checks`). ADR 0028's remark that presence typing alone would not remove the regress holds only for stacking extension; with update-or-extend the equation `ρ = {stop: Bool \| ρ}` never arises, because the result shares `ρ` with the base. |
| 2c | Three-method model checks and runs on master's single knot | **No.** `m.nudge().update().draw()` over a record with `x, y, update, nudge, draw` does not finish. It is CPU-bound: 160 MB resident after 10 s in a debug build, still running at 30 s. Without `draw` it checks in milliseconds. The two-method model (`update`, `draw`) is rejected with master's "the type of `draw` would have to contain itself". Both are pinned as `#[ignore]`d tests in `checker/tests/spread_update.rs` and `cli/tests/spread_update.rs`. |
| 2d | The same on top of #403 (`spike/404-on-403`) | The two-method model checks. The three-method model still does not finish. |
| 2e | One-method update model, update-or-extend over an unknown record, recursive spread, run through interpreter and wasm | Pass: `cli/tests/spread_update.rs` (3 tests) and the `differential` and `wamr` suites. |
| 3 | Existing spread, destructuring and rest-pattern tests | 1552 pass, 0 fail, 2 ignored (the three-method pair; the two-method test, added after that run, makes 3). 12 tests changed on purpose; list below. |
| 4 | Cost | No measurable change (below). |
| 5 | Coq rework | Estimated below: 2 to 3 days to forbid duplicates in the current model, 3 to 5 weeks to model presence and spread. |

#### Why one knot is not enough

`update` is inferred as `({x: Number | ρa}) -> {x: Number | ρa}`, `nudge` as
`({y: Number | ρb}) -> {y: Number | ρb}`, and `draw` as `({x, y | ρc}) -> Number`.
Each method's self type is its own **open** row, with its own row variable and
its own label prefix. Calling a method on `m` binds that method's row variable to
the rest of `m`'s row, and the rest holds the other methods, whose types mention
*their* row variables. The knot for `ρa` then has a body with mentions of `ρb`
and `ρc` at other prefixes (`{x | ρa}`, `{y | ρb}`, `{x, y | ρc}`), and each
needs its own binder. ADR 0033 removes the duplicate-label prefixes: `{x, x | ρ}`
becomes `{x | ρ}`, so three update methods contribute three prefixes where they
contributed six. The prefixes still differ by method, and one knot needs every
mention of a variable to share one prefix, which a record of methods over
different fields never gives.

Separately, in the failing two-method case on master's knot, two mentions of one
row variable differ only in how an earlier knot is written (`update: μ497. …`
beside `update: 497` inside it). `find_mention` compares rows structurally, so
equal types count as different mentions. #403's unfolding comparison fixes this,
which is why `spike/404-on-403` checks that case.

What would fix the three-method case is not in this ADR: methods typed against
the record they live in (a receiver type fixed when the record literal is
built) instead of an open row per method, or a knot over several row variables
at once. Both belong to ADR 0032's follow-up.

#### Measurements

Debug builds (release not built), this machine, master `321103f` against the
spike:

| Measure | master | spike |
|---------|--------|-------|
| `goat check` on 25 `examples/*.goat`, mean of 20 runs each | 24.6 to 52.7 ms (process start dominates; median 26.0) | 25.4 to 52.0 ms (median 26.4) |
| `checker/tests/scale.rs` (5 tests, 2 000 and 8 000 statement programs) | 0.78, 0.78, 0.79, 0.78 s | 0.78, 0.79, 0.79, 0.90 s |

One example (`arrow_draw`) read 43.8 ms against 102.9 ms in the first sweep and
30 ms against 30 ms on three re-runs: a cold-cache outlier. Memory:
the recursion-heavy three-method program was run only under `timeout`
(10 s, then 30 s), because macOS refuses `ulimit -v`; its resident size stayed
under 200 MB. The full workspace suite ran twice, about 20 minutes each, in debug.

#### Existing tests that changed (all deliberate)

| Test | Change | Why |
|------|--------|-----|
| `checker/src/lib.rs` `spread_adds_a_field` | expects `{x: Number, y: Bool}` | An added field now sits behind the base's fields instead of in front. Display order only; mono sorts fields by label, so layouts are the same. |
| `lib.rs` `spread_override_replaces_the_field_even_at_a_new_type`, now `..._updates_the_field_and_keeps_its_type` | a type-changing override is an error | Decision rule 3. |
| `lib.rs` `spread_of_an_unknown_record_stays_polymorphic_in_the_rest` | `bump({x: "s", z: 2})` became `bump({x: 4, z: 2})` | The string `x` changed the field's type. |
| `lib.rs` `rest_refuses_a_label_a_spread_override_hid`, now `rest_after_a_spread_update_names_each_label_once` | the "`x` is in this record twice" error no longer arises | No record holds two fields with one label (rule 5). The type-changing inputs are now ordinary mismatches. The `lack` check that raised it is unreachable from spread but reachable by unification (see Consequences), so it stays, with a reworded message. |
| `checker/tests/constraints.rs` `spread_recursion_that_only_adds_a_field_gets_a_targeted_error`, now `..._checks` | the program type-checks | ADR 0028 superseded. `pure_extension` and `spread_regress_message` are now dead. |
| `constraints.rs` `other_infinite_record_types_keep_the_generic_message`, now `..._stay_rejected` | still rejected; the message now reads "cannot construct the infinite type …", not the record-specific wording | `f = program(s) do f({a: {...s, b: 1}}) done` fails on the type-variable path first. The message names type variables, a kid-wording gap that predates the spike. |
| `checker/tests/structural_recursion.rs` `pure_extension_spread_recursion_stays_rejected`, now `..._checks` | the program type-checks | ADR 0028 superseded. |
| `cli/tests/differential.rs` `spread_adds_overrides_and_retypes_fields`, now `spread_adds_and_overrides_fields` | two retyping assertions removed | Rule 3. |
| `differential.rs` `spread_shadowing_a_field_hidden_behind_a_row_variable_frees_it`, now `spread_over_an_unknown_record_updates_or_extends` | rewritten for update-or-extend | The shadowed layouts it covered no longer exist. |
| `mir/tests/mono.rs` `spread_update_and_override_values` | retyping assertion removed | Rule 3. |
| `mono.rs` `a_known_override_leaves_one_slot_for_the_label` | override at the same type; layouts have at most two slots | Rule 3. |
| `mono.rs` `a_shadowed_field_behind_a_row_variable_is_dropped_from_the_layout`, now `a_spread_over_a_row_variable_that_has_the_field_adds_no_slot` | spread over an unknown record that has and lacks the field | Shadowing is gone; the test checks both cases add no slot. |

#### Coq records-model rework (estimated, not done)

Read `proofs/goat_ln.ott`, `proofs/Calculus/Rows.v` and the files that mention rows
(`GoatDefs`, `GoatMeta`, `GoatSubst`, `GoatSound`, `GoatRank2`, `GoatProofs`).
The proof core has records as literals and projection only; it has **no spread**.
So ADR 0033 does not invalidate anything that is proved today, and the two
sizes below are different jobs.

- **Small: forbid duplicate labels in the existing model (about 2 to 3 days).**
  Rows keep `nil | r | l : T ; R`; add a well-formedness predicate (no label
  twice, a row variable's `lacks` set). `pi l R` becomes an `option` instead of a
  `list`. Lemmas that change: `pi`/`rtail` (definitions), `req_pres`,
  `req_pi`, `pi_head`, `req_surface` (all in `proofs/Calculus/Rows.v`, about 60 of its 216
  lines), plus the `T-Proj` case in `proofs/Soundness/Sound.v` that calls `req_surface`. The
  `swap` rule of `req` already needs `l <> l'`, so it is unchanged. The
  `Forall2_teq_*` lemmas disappear. This buys the "one label, one slot" fact
  that `layout_fields` assumes today, and nothing about spread.
- **Large: presence rows and a spread that updates or extends (about 3 to 5
  weeks).** Needed only if the proof is to cover spread, which the plan does not
  currently ask for.
  1. Grammar: a presence sort (`pre`, `abs`, presence variable) and either
     `l : T^p ; R` or a `Maybe` row form. Ott regenerates the locally-nameless
     `open`/`close`/`subst`/`fv`/`lc` for the new sort, a new atom kind, and a new
     expression form for spread with its field list (the same cons-list trick
     the record spine uses).
  2. `teq`/`req`: three new rules (a `pre` head, an `abs` field that drops out,
     presence-variable congruence). `teq_req_refl`, `teq_shape`, `teq_Record_inv`
     and every inversion lemma gain cases.
  3. `proofs/Calculus/Rows.v`: `pi` over presence, `req_pres` restated (a present field is
     preserved, an absent one disappears), `req_surface` restated, plus a new
     lemma that unifying a presence flag is sound.
  4. `proofs/Calculus/Subst.v` (661 lines, 10 row mentions): substitution and its
     commutation lemmas get a presence case, and substituting a presence
     variable is new.
  5. `proofs/Soundness/Sound.v`: new `T-Spread` rule with update and extend premises, the
     preservation and progress cases, and the canonical-forms lemma for records.
  6. `GoatRank2.v`: row mentions rechecked (11).
  The parse-and-print roundtrip files are untouched until spread is a surface
  form in the proof core.

Whichever size is chosen, the **checker's** `lacks` set is already the
Rémy "this row variable never holds l" constraint, so the Rust and Coq models
meet at the same predicate.

### Recommendation

**Accept** the rule in the Decision. It costs about 450 lines of non-test code, makes a type
change a kid-readable error, removes ADR 0028's limitation and ADR 0011's
shadowed-slot case, and shows no compile-cost change. **Do not** accept the
consequence that "#403's nested knots are expected to become unnecessary": the
spike shows they stay necessary, and that nesting alone does not rescue the
three-method model either. Rescope #403 to the nested-knot machinery (it makes
the two-method model check) and open a new issue for the three-method blow-up.
The Coq work is not on the critical path: the proof core has no spread, so the
small job (forbid duplicate labels) can follow the Rust change and the large
job waits for spread to enter the proof core.

## Amendment: a sort that no field type can meet makes an open entry absent (2026-11-23)

A sort that reaches a record (`==` takes `Eq`, arithmetic `Numeric`, `/` `Quot`)
reads each entry by its presence: a present field must meet the sort, an absent
one is no field and is skipped. An entry whose presence is still a variable took
the sort on its field as if it were present. So `r == r` over `{id^p: fn | ρ}`
was refused when it came before the statement that settled `p` absent, and
accepted after it: the verdict depended on unification order.

Decision (owner, 2026-11-23: verdicts must not depend on unification order):

1. **An open entry whose field type can never meet the sort is absent.** The
   field fails the sort by its own shape (a function, or a `String` where a
   number is needed), whatever its type variables become and whichever of its own
   open entries end up present. The record can satisfy the sort no other way, so
   the sort binds the presence to absent at once. `forced` and `perm_b` in
   `proofs/Inference/Infer.v` decide it; the checker's `constrain_row` and
   `never_meets` do the same, through records and `mu` bodies and not through
   tag groups.
2. **A variable field still takes the sort.** `l^p: x` with `x` a variable gets
   `x` sorted as before, because the sort would have to wait on `p` (be
   discharged on the field when `p` settles present, dropped when it settles
   absent) and the calculus has no way to say so: `sat`, the substitution lemma,
   the renaming of kinding environments (`dperm`), the schemes' recorded sorts
   and the unifiers' invariant `Good` would each need a constraint conditional
   on a presence variable, and `typing_tsubst_gen_mut` would need it respected by
   every substitution. The cost is the order dependence that remains: a
   function passed for `x` after `r == r` came before the statement that settles
   `p` absent is refused (`a_variable_field_keeps_the_sort_it_took_before`),
   accepted when `p` settles first.
3. **Variables inside an absent entry's field are not sorted.** The sort is
   pushed onto the variables of the type a variable binds to (`push_sort`),
   leaving out those that sit only in the field of an entry whose presence is
   `Bool` (`ftv_live`, `frv_live`), as the checker never sees them.
4. **The refusal keeps its words.** When a later use needs the field the sort
   took as absent (`r.id` after `r == r`), the checker reports the comparison's
   own error, at the comparison, with a note at the use, rather than the hidden
   label error the absent field would raise.

Algorithm W binds first as before and, when that fails, binds the presence
variables `forced` names to `Bool` (the sort of each must allow `Bool`) and binds
again (`bind_prop`, `bind_row`; soundness as for the presences `bind_row` already
binds for a label the row variable lacks: `bind_prop_sound`, `bind_row_sound`).
Nothing is accepted that was accepted before with another type: the four corpus
programs that changed (two orders of a function field compared before and after
the presence settles, two with a second spread) were all refused.

## Amendment: two open entries whose field types clash are absent (2026-11-24)

Two records that may both have a field `a`, whose presences nothing has settled,
meet in one type:

```
program(p, q) do
  x = {...p, a: 1}
  y = {...q, a: "x"}
  if true then p else q done
done
```

`p` has `a^pp: Number` and `q` has `a^pq: String`. The program has a typing: `p` and
`q` both lack `a`, so the spreads only extend them, and the `if` joins two
records without the field. The checker's `unify_row` compared the two field types
as soon as it paired the entries, before anything could make the presences
absent, and refused. A later statement that settled `p` absent first (`p == {k:
1}`) made the same program check, so the verdict depended on the order (owner
decision 2026-11-23: it must not).

Decision:

1. **Two open entries of one label whose field types can never be the same are
   absent.** Both presences are joined and bound absent, the field types are not
   unified, and the rests are unified as before. "Can never be the same" is
   decided by shape, with no unification attempted (a failed attempt would leave
   bindings behind): the two types are scalars or a function or a record with
   different heads (`Int` against `String`, `String` against a function), or one
   is a variable whose constraints a scalar cannot meet (a numeral's type, a
   `Number`, against `String`). The shape test is `clash` in
   `proofs/Inference/Infer.v` and `heads_clash`/`fields_clash` in the checker.
2. **Both rests must lack the label.** An absent entry is no field only when the
   rest of its row has no entry of the label (`req_abs`). A spread gives its
   rest that fact (its row variable lacks `a`, as the checker already records),
   so algorithm W's spread now declares it too (`spread_present`).
3. **A later use of the field says why it is absent.** `p.a` after the `if`
   reports "`a` is a `Number` in one record and a `String` in the other, so
   neither can have it", at the join, with a note at the use.
4. **The order dependence that remains is the variable field.** Two entries
   whose field types could still become the same (two type variables, a numeral
   against a function) are unified when they meet, as before: unifying them
   makes the two variables one, so a later use that needs them different is
   refused, where it is accepted if a statement settles the presences absent
   first (`variable_fields_are_still_joined_before_a_presence_settles`). A
   deferral of the unification to the moment a presence settles present would fix
   it, but the calculus has no judgment that holds an equation on a presence, for
   the reason the sort amendment above gives; and `a_variable_field_keeps_the_sort_it_took_before`
   is not a case of it at all (see below).

`a_variable_field_keeps_the_sort_it_took_before` stays pinned. It never unifies
two open entries: the sort lands on the field type of `{...r, id: x}`, which is
`x`'s own type, because the spread's new value and the entry it updates share one
type. Deferring a unification of two entries does not touch it. Making it
order-independent needs the entry to keep a field type of its own and the
equation `field ~ x` to wait on the presence, the held constraint of the
calculus, which is a separate stage.

Nothing is accepted that was accepted before with another type: the one corpus
program that changed (the program above) was refused.


## Amendment (2026-11-24, issue 667): held equations

The two programs the previous amendment left order-dependent (a sort on a
variable field, and two variable fields that meet before a presence settles)
share a cause: the entry `l^p: y` that a spread leaves in an open row shared its
field type with the spread's value, so a sort or a unification reached the value
whether or not `p` ever turned out present. Owner decision 2026-11-24: fix it
holistically.

Decision (checker, `held` in `infer.rs`):

1. **An open entry's field is its own variable `y`.** A spread onto an open row
   or an open entry writes `l^p: y` and holds the equation `p => y = T`, where
   `T` is the spread value's type. The result of the spread has `l: T`. Sorts
   land on `y` unconditionally, so two open entries meeting unify `y` with `z`.
2. **Discharge by the final state of `p`.** Present: `y` is unified with `T`
   (the error is ADR 0033's "keeps each field's type", at the spread value).
   Absent: the equation is dropped. Joined with `q`: the equations of the
   representative are decided together. A monotone clash test (`fields_clash`,
   now also a sorted variable against any type its sort can never meet, such as
   `Eq` against a function) over the items of those equations decides `p` absent
   when the rests lack `l`. The checker sweeps after each statement and before
   generalizing; the eager checks in `constrain_row` stay for the message.
3. **Instantiation re-holds.** A use of a scheme gives each entry whose presence
   the scheme quantifies a fresh `y'` and holds `p' => y' = F'`.
4. **At a generalizing binding, free presences are decided once.** A presence
   the environment does not mention and that is still open is treated as possibly
   present: its remaining equations are unified together and a conflict is an
   error. A value-restricted binding decides nothing. The end of the program is a
   binding with an empty environment.
5. **Equations whose presence the environment owns travel with the scheme.** A
   function that spreads onto a parameter of its caller keeps the equation in
   its scheme (`carried`), and the original stays held for the caller. A use
   adds its own equation, so `g(1); g("s")` is accepted in either order when the
   caller's record turns out to lack `l`, and refused in either order when it has
   it. If the presence settles present, the original equation binds the scheme's
   quantified variable, which stops being generalizable (`instantiate` skips
   bound quantified variables).
6. **A spread whose value mentions its own record's row keeps the old path.** The
   field is the value itself and the knot error is unchanged.

Printed types and messages keep their form (`{id?: T | ...}`, no guards).

R1 stays: a function generalized with an open, constrained presence gets one
deterministic, non-principal type (rule 4 chooses "possibly present"); it does
not depend on order.

Programs. The three pinned tests (`a_variable_field_keeps_the_sort_it_took_before`,
`variable_fields_are_still_joined_before_a_presence_settles`,
`a_function_field_against_a_numeral_is_still_unified`) now hold in both orders,
and the instantiation program and the nested-function program do too. The corpus
before and after differ in exactly one program (`ERR` to `OK`).

Proofs status. The calculus conversion `req_absf` (an absent entry's field type
is irrelevant), algorithm W holding the equations (rules 1, 2 and 4), W's
soundness over them, and the restated completeness have landed. W also does
rule 3: a use re-holds the equations of its scheme's open entries.

Rule 5 is proven in the case where the presences end absent. A `let` whose bound
term holds an equation on a presence of the environment generalizes the bound term
with those presences read as `Bool` and holds, in place of the equations, the
requirement that they end `Bool` (`absent_req`, `V_let_own` in `proofs/Inference/Held/OwnPresence.v`).
`infer_closed_elab` runs with that bet first and, when it fails (a presence did not
end absent), again with such a `let` kept monomorphic. This accepts
`g(1); g("s")` with `g = program(x) do {...r, id: x} done` when `r` turns out to
lack `id`, in either order, as the checker does. It does not model the checker's
pinning when the presence ends present: there the checker keeps generalizing the
variables the equation does not mention, and W makes the whole function
monomorphic. A program that needs that, or one with two such `let`s whose
presences end differently, is a W gap in the README's known class (the checker
accepts, W refuses). Closing it needs the soundness statement over contexts
realized at the solution (`proofs/Inference/Held/`).

## Amendment (2026-12-11, issues 1000 and 667): rule 4 becomes R1''

Rule 4 decided a free presence "possibly present" and refused when its equations
failed. On the program of issue 1000 (four spreads whose values cannot all hold)
the checker accepted 6 of the 24 statement orders and refused 18, which breaks
the rule that a verdict does not depend on statement order. Owner decision
2026-12-11: replace rule 4 with R1'', a rule that decides all the presences a
`let` frees together and never re-infers the code after it.

R1'' replaces rule 4. At a generalizing `let`, a recursive group, or the end of
the program (`decide_held`), take the presences the environment does not mention
and that are still open, the *free* presences:

1. **Strict present run.** Decide the free presences as before: `cut_self_holding`
   and `cut_cycles` first, each made on the state before any equation is
   applied. Then unify the remaining equations. The run fails if a
   unification fails, or if applying the equations decides any free presence
   absent. A presence the pre-cuts decided is exempt, because those decisions do
   not depend on the order the equations are applied in. `cut_cycles` now reads an
   open row variable as a variable of its loop graph, so a row that would have to
   contain itself through an optional entry is cut before the equations, not by the
   unifier part way through.
2. **Fallback.** If the present run fails, nothing it did is kept, and every free
   presence of that `let` is decided absent, which needs its sort to allow `Bool`
   and each rest to lack the label. If that is impossible, the present run is made
   for real and its error stands.
3. **Error.** When the fallback is impossible the error is the present run's, with
   its span.
4. **No re-inference.** The code after the `let` is not inferred again.

The checker has no rollback (the store only keeps its history and reads at a
mark), so the present run is tried first on a unifier that holds only what the
equations can reach (their variables, followed through the bindings, with those
variables' kinds, banned labels and receiver definitions, and the equations still
held for the presences they reach) and made for real only when it holds. Unifying
visits only variables of the types it is given, so the trial ends as the real run
does. A `let` whose equations each bind a variable nothing else mentions cannot
fail and skips the trial.

Why the verdict does not depend on order: the choice is over the set of presences
that become free at the `let`, which statement order inside the bound term does not
change, and it is all or nothing; the one step of the present run that depended on
the order equations were applied in (a presence decided absent during the run) now
fails the run, and the loop cuts that used to happen there are made before it.
Checked on issue 1000 and a second family of its shape in all 24 orders, and by
fuzzing 400 groups of four spreads, joins and reads in all 24 orders for two
generators: no group varies in verdict or type (`checker/tests/order_fuzz.rs`).

Consequences. Every program the checker accepted keeps its type (one prints
without a `mu` binder whose body never mentions it). Programs refused only because
their equations cannot all hold, such as two spreads of one label whose values
differ below the top, are accepted with that label absent; a read or a call that
needs the field is still refused. Issue 999 stays refused. Algorithm W's per-let
runs differ from this rule (`proofs/Inference/ElaboratingW.v`).
