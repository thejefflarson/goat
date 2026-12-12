# Phase 7 proof plan: the inference algorithm is complete, and a nightly fuzzer tests it (design pass)

> **2026-12-11: the row induction stops.** The owner decided that Coq no longer proves W's
> unifier complete on rows with entries of uncertain presence. Statement A takes that step as a
> named hypothesis, `UnifierMostGeneral`, and the Verus proofs of the real unifier carry it. The
> 7.8 stages from 7.8l on that build the row induction (`TRIS`/`TRISA`, `URFS`, `ld`, the
> re-choice, `FieldClass`, the loop simulation) are history from here; stage 7.8dg's questions on
> R1′ stay open with the owner. What stays, what is deleted and the remaining Verus stages are in
> [ADR 0044, amendment 2026-12-11](../adr/0044-verify-the-real-unifier-with-aeneas.md#amendment-2026-12-11-coq-stops-at-the-row-unifier-verus-carries-it).

Status: DRAFT for the architect, with owner questions in section 9. Issue #456,
part of #435, governed by ADR 0037 (decisions 2 and 6, and the amendments), ADR
0038 (sorts) and the decision recorded on #456 (2026-11-14): no immediately
applied function literals get let-polymorphism, so `T_AppPoly` and rank-2 are out
and completeness is stated against the rules the checker implements. Written
against `master` at 9f03ec0, after phases 1 to 6 (and the soundness half of
phase 7, which is `infer_closed_sound` and `infer_elab_sound`). The owner
delegated the proof-model choices to this pass; each is recorded in section 3. No
`proofs/`, `checker/`, `fuzz/`, workflow or ADR file changes in this PR.

Terms. **W** is the Coq model of inference (`GoatInfer.v`, `GoatInferKnot.v`,
`GoatCoerce.v`, `GoatInferW.v`): Hindley-Milner algorithm W with Leijen's row
unification, a sort on each type variable, a knot-tying unifier for recursive
types, and head coercions. **The rules** are the inductive relation `typing D G e
T` in `GoatDefs.v`. A **sort** is the constraint a type variable carries (`Any`,
`Numeric`, `Literal`, `Eq`); a **kinding environment** `D` maps each type variable
to its sort (ADR 0038). **`kres D D' S`** says the substitution `S` sends each
variable of `D` to a type that satisfies that variable's sort in `D'`. **An
instance** of a type `T'` in `D'` is `S T'` for some `S` with `kres D D' S`.
**`erase`** drops `fold` and `unfold` from a term (`GoatElab.v`). **`unroll_eq n
T T'`** is the calculus's equality of recursive types: a finite chain of at most
`n` unfoldings and foldings (`GoatDefs.v`). **A mgu** is a most general unifier.
**Fuel** is the natural-number argument that makes W's recursion structural; a
run that exhausts it returns `None`. **The corpus** is the 44,380 programs
`checker/examples/core_corpus.rs` writes; **the driver** is `differential/driver.ml`,
which runs the extracted W on them (`make -C proofs differential`).

## 1. What exists and what is missing

**Soundness is done.** `infer_closed_sound`: if `infer_closed_elab fuel e = Some
(D, T, e')` then `typing D nil e' T` and `erase e' = e`. `infer_guarded` adds that
every recursive type W returns is guarded. All are checked closed
(`GoatAssumptions.v`), with 0 admits.

**Completeness is not started.** ADR 0037 decision 2 asks W to infer "a principal
type for every program the rules accept". Today the evidence is the differential
test: of 44,380 corpus programs, 42,958 are compared with 0 mismatches, and the
rest are skipped for named reasons (`proofs/README.md`, "Known incompleteness").
That is a measurement of the programs the corpus holds, which is what decision 6
accepts for the tie to the Rust checker but not for decision 2's theorem about W.

**The fuzzer does not reach W.** `.github/workflows/nightly-fuzz.yml` runs four
bolero targets for 20 minutes each on `ubuntu-latest`
(`differential_interp_vs_wasm`, `check_never_panics`, `compile_never_panics`,
`parse_recovery_holds_its_invariants`). None runs the extracted W. ADR 0037
decision 6 says the differential runs "on the fuzzer's programs nightly"; no job
does that yet.

## 2. The theorem

### 2.1 What the rules derive, and what "the same program" means

The checker's types are equi-recursive (a type equals its unrolling); the rules'
are iso-recursive (`fold` and `unfold` are terms). The phase 5 amendment settled
that the bridge is `erase`: W returns an elaborated `e'` with `erase e' = e`. So
the declarative side of completeness is not `typing D nil e T` on the source
`e`, which has no `fold`; it is the existence of an elaboration the rules accept:

```
typable e T  :=  exists e', erase e' = e /\ typing d_any nil e' T
```

`d_any` is `Any` everywhere (the program judgment, ADR 0038). `T` may hold free
variables of sort `Any` and nothing else free.

### 2.2 Statement A (the plain fragment), proved first

A term is **plain** when it holds no `fold`, no `unfold` and no method field
(`fs_meth`). For a plain term `erase e' = e` forces `e' = e`, so no coercion
enters and no `T_Obj`, `T_Fold` or `T_Unfold` is used.

```
Theorem infer_complete_plain : forall e T,
  lc e -> plain e -> typing d_any nil e T ->
  exists fuel D T' e'',
    infer_closed_elab fuel e = Some (D, T', e'') /\
    exists S, kres D d_any S /\ teq (apT S T') T.
```

Read: if the rules type a plain closed program, W accepts it, and the type `T`
the rules gave is an instance of the type `T'` W returned, up to `teq` (record
fields in any order, a presence `Unit` read as a present field). `T'` is
principal. Three corollaries follow without more proof:

1. **Typable if and only if accepted** (with `infer_closed_sound`): on plain
   programs W accepts exactly what the rules derive. This is the sentence ADR
   0037 decision 2 wants, and it makes a non-derivation theorem out of every W
   rejection: W rejects, so no derivation exists. The README's open item
   ("no theorem that `{...lit, x: 1}.a()` has no derivation") closes this way
   once statement B covers methods.
2. **Principal types are unique up to renaming:** two principal types are
   instances of each other.
3. **The differential test has an oracle with a proved meaning:** a plain program
   where the checker accepts and W rejects is a bug in the checker, in the
   corpus reader, or in the rules, never in W's search.

`∃ fuel` is deliberate. W's recursion is fuel-indexed, and a polynomial bound on
the fuel does not exist (principal types of Hindley-Milner terms can be
exponentially large, and `unify_t` spends one unit of fuel per node it visits). The
theorem says some fuel is enough; `infer_fuel_mono` (section 4, L0) says more is
too. The driver runs at 100,000.

### 2.3 Statement B (recursive types and methods), a later tier

```
Theorem infer_complete : forall e T,
  lc e -> typable e T ->
  exists fuel D T' e'',
    infer_closed_elab fuel e = Some (D, T', e'') /\ erase e'' = e /\
    exists S n, kres D d_any S /\ unroll_eq n (apT S T') T.
```

The only change is that `teq` becomes `unroll_eq n`: the rules' `T_Fold`,
`T_Unfold` and `T_Obj` equate a recursive type with its unrolling, so a derivation
may use a recursive type where W's principal type has the unrolled one. Section 6
says what this needs and why it is a separate tier.

### 2.4 The fragment

Statements A and B cover every term of `goat_ln.ott` as it stands after phase 6:
the core and operators (phase 1), `letrec` groups (2), tags, `match` and lists (3),
spread and restrict with presence (4), `mu`, methods and `self` (5), comparison
at the sort `Eq` (6). The parser's reader (`core_corpus.rs`) and the printer are
not part of the theorem; their agreement with the checker is the differential
test's job (the trusted bridges in `proofs/README.md`).

Foreign calls (phase 6b) are inside statement B for programs whose foreign names
are context entries at boundary arrow types: `infer_closed_host_sound` shows the
algorithm run in that context yields a typing derivation, and
`infer_closed_host_not_stuck` adds that the elaboration never gets stuck for any
host results. Whole-program T3 over programs with free foreign names is open.

## 3. Where W is known to be incomplete, and what to do about each

Each entry lists what the gap is, whether the rules derive the program (that
decides whether it falsifies completeness), and the decision. **Fix first** means
the theorem is false while the gap stands; **outside** means the hypothesis of
the theorem already excludes the program, so the gap costs nothing.

| Gap | Size today | Derivable in the rules? | Decision |
| --- | --- | --- | --- |
| Sort propagation, #623 | 5 hand-written programs; 0 of 24,295 checker-accepted corpus programs | Yes (`f = program(x) do same({p: x}, {p: x}) done`, `f(1)`) | **Fixed** (stage 7.3, sort half): the unifiers return the environment and push the sort (`push_sort`) |
| No sort on a row variable (the checker kinds `Eq` on a row tail) | 0 corpus programs; `program(a, b) do (if a == b then 1 else 2 done) + a.x done` shows it | Yes: `rsat` reads the row variable's sort | **Fixed** (stage 7.3b): a sort pushed onto a type variable's binding reaches its row variables (`push_sort_r`) |
| `lacks` on a row variable, #564 | 222 corpus programs (`LacksOnTail`) | Yes (`T_SpreadL`, stage 7.2) | **Fixed** (stage 7.3b): the unifier passes lacks and sort to a fresh tail, `restrict` gives its tail the label, a spread tries `T_SpreadL` first; the skip is gone and the 222 programs compare |
| `sat_b` answers `Any` only for `mu` and tag groups | 0 in the corpus (the reader skips tags, 185) | Yes: `sat` holds of a comparable tag group, W refuses to bind an `Eq` variable to it | **Fixed** (stage 7.4): `sat_b_iff` proves `sat_b` decides `sat`, `mu` and groups included; the reader's group-comparison skip is gone |
| `T_Let` takes any pin `Tm` | `r = {a: 1}  {x: r.a + 1.5, y: r.a // 2}`, about 2 corpus programs, 3,100 before ADR 0038's addendum | Yes, with `Tm = Unit`: the rule generalizes the record's `Literal` variable; the checker and W reject | **Fix first, in the rule**: add the premise that `Tm` holds every `Literal` variable of `T1` unless `e1` is a function, a bare numeral or a `letrec` (stage 7.1). The checker is the language (ADR 0038 addendum), so the rules narrow, not W widen |
| Duplicate record labels, #632: `{a: 1, a: 2}` | 0 corpus programs (lowering rejects it before the reader) | Yes: `FT_cons` and `FT_meth` did not ask for distinct labels | **Fixed** (stage 7.1 audit, below): `T_Record` and `T_Obj` take `NoDup (fs_labels fs)`, `fn_group` asks for distinct labels, and W rejects a duplicate literal. The checker is the language, so the rules narrow |
| Deep coercion (3 programs, #606), the row knot (6), a group member that needs a `fold` around its lambda (1) | 10 corpus programs | No `e'` has `erase e' = e` (it would need an eta-expansion; `T_Letrec` forbids `fold` of a lambda) | **Outside**, because `typable` demands such an `e'` |
| Two `mu` types for one regular tree, `step(ball).x` (#606) | 1 program | No finite `unroll_eq` relates them (the issue's measurement), so no `e'` | **Outside** |
| `unroll_eqb` is a bounded search, "not complete" (`GoatInferKnot.v`) | not measured | Yes, whenever some `unroll_eq n` holds and the search budget is below `n` | **Statement B only**; this is the hard part of tier B (section 6) |
| 65 `SplitGroup` programs: a value binding uses a group member before the group's last member | 65 corpus programs | The reader hoists the group into one `letrec`, which the rules generalize; the checker uses the member at its monomorphic type, so the two disagree by construction | **Outside**: the reader skips them, the term is not in the fragment. Whether the checker's behavior is intended is owner question 2 |
| Mixed `Int`/`Float` (`float(e)`), `Ordered`, `Appendable` | the reader's job (`differential/README.md`) | Not in the rules | **Outside**; the differential test checks `float(e)` placement, and these are not theorem hypotheses |

Two lessons the table carries. First, **completeness is false against the rules
as written** because of `T_Let`: the rules derive a program the language rejects.
Soundness cannot see this; only completeness's mirror image, "the rules derive no
more than the checker accepts", does. Section 4's stage 7.1 audits every rule for
the same shape before the proof starts. Second, **the 11 refusals of #606 cost
nothing in statement A**: a program that needs a recursive type has no plain
derivation, so the theorem never mentions it, and statement B excludes them by its
`erase e' = e` hypothesis rather than by proving non-derivability.

## 4. Proof strategy

The proof is the standard completeness proof of algorithm W (Damas and Milner
1982; mechanized in Coq by Dubois and Menissier-Morain 1999, in Isabelle by
Naraschewski and Nipkow 2000 and Nipkow and Urban's AFP entry), adapted to four
things this calculus adds: sorts, rows with scoped labels, presence, and `Tm`
pins. Leijen's "Extensible records with scoped labels" (2005) proves the row
half on paper; nothing mechanizes it for this calculus, so that is new work.

**The induction.** By mutual induction on the derivation of `typing` and
`field_typing`, generalizing over the algorithm's state, prove the principal-type
statement the classical proofs use:

> If `S1` respects the sorts (`kres D D1 S1`), `G1` is an instance of `S1 G`
> (`ctx_le`, below), and `typing D1 G1 e T1`, then for some fuel
> `infer fuel D G e n = Some (s, D', T, n', e')`, and there is `S2` with `kres D' D1
> S2`, `S1` agreeing with `S2 . s` on every variable below the supply `n`, and
> `teq (apT S2 T) T1`.

The closed theorem is the case `G = G1 = nil`, `D = D1 = d_any`, `S1 = id`. The
lemmas, in the order they are needed:

**L0, fuel and supply.** `infer_fuel_mono` and `unify_fuel_mono`: a `Some` result
at fuel `f` is the same at `f + 1`. Every case of the induction sums fuel over its
sub-runs, so the fuel of the whole run is the sum plus one. The fresh-variable
supply invariant `DOk` (D is `Any` beyond `n`) is already proved for soundness
and is reused as is. About 250 lines.

*As built (stage 7.5, `GoatCompleteFuel.v`).* The statement above is true of
`unify_t` and `unify_r` and false, or at least not provable, of everything that
calls them. `None` means both "no unifier" and "out of fuel", and four places
branch on `None`: `coerce_dec` (`teq_dec` first, then unfold, then fold),
`unify_co` (`unify_t`, then `unify_k` and `coerce_dec`), the two-`mu` case of
`unify_k` (the bodies, then an unrolling) and `infer`'s own `spread_present`
fallback and `unify_mem`. A larger fuel can turn the first branch's `None` into a
`Some` that replaces the fallback's answer, so `infer f = Some r` does not give
`infer (S f) = Some r`. What is proved instead:

- `unify_t_mono`, `unify_r_mono`: `f <= g` and `Some r` at `f` give `Some r` at
  `g`. `teq_dec_mono` follows.
- `Stable P`: `P` holds at every fuel from some point on. It is closed under
  conjunction (`Stable_and`), under weakening (`Stable_mono`) and under the step
  from sub-calls at fuel `f` to a caller at `S f` (`Stable_below`).
- `unify_co_stable`: a `unify_t` success at one fuel is a stable, coercion-free
  `unify_co` success. The plain fragment (no `fold`, `unfold` or method) reaches
  `unify_co` only this way.
- `infer_app_stable`: the composition for one construct, to show the shape every
  L3 case takes. L3 states each case as "the sub-runs are `Stable`, so the run is
  `Stable`", and L2 supplies `Stable` unifier runs from `unify_t_stable`. The
  closed theorem then asks for one fuel in `Stable`, which exists.

So `infer_fuel_mono` is not a lemma of the development and `∃ fuel` in statement A
is read as `Stable`. The theorem's statement does not change.

**L1, instance order on contexts and schemes.** `sch_le s' s`: every instance of
`s'` (under the sorts the scheme records) is an instance of `s`; `ctx_le G' G` is
the pointwise order. Two lemmas: `typing_ctx_le` (a derivation under a context of
more general schemes stays a derivation under any instance of it) and `gen_mono`
(generalizing a more specific type over a more specific context gives a scheme
that is no more general, with the recorded sorts carried by `kres`). The `Tm` pin
joins both: `pin_ctx Tm G` is a context with one more binding, so `gen_mono` is
proved for `gen (pin_ctx Tm G)`. This is where the rewritten `T_Let` of stage 7.1
helps: its premise says which variables the pin holds. About 900 lines.

*As built (stage 7.5, `GoatCompleteInst.v`, `GoatCompleteGen.v`,
`GoatCompleteMono.v`, `GoatCompleteLet.v`).* The orientation is the existing
`ctx_more_gen`'s: `sch_le D s s'` reads "`s` is an instance of `s'`" (`s'` is the
more general), and `ctx_le D G G'` is pointwise, same names. Three changes from
the text above.

1. `sch_le` is stated up to the environment on the scheme's *free* variables
   only: every `D'` that agrees with `D` on them gives the same inclusion of
   instances, and the free variables of `s'` are free in `s`. The `let` rule's
   premises live in `ext D V k` and `extr`, so the order has to survive an
   extension on variables the context does not mention (`sch_le_ext`,
   `sch_le_extr`); a plain "every instance in `D`" does not. The containment is
   what the `T_Let` case of `typing_ctx_le` needs: a context of more general
   schemes may not mention a variable the derivation generalizes. It is part of the
   definition, so `ctx_le_ftv` and `ctx_le_frv` are one-liners.
2. `typing_ctx_le` runs from the instance to the more general context (`ctx_le D
   G G'`, `typing D G e T`, so `typing D G' e T`). The plan's sentence ("a
   derivation under more general schemes stays a derivation under an instance")
   has the direction backwards: a variable the derivation instantiates at the
   instance's scheme is instantiated at the more general one, never conversely.
   The proof is `typing_ftv_mono`'s with the instance order in place of
   `sch_more_gen`; `sch_more_gen_le` embeds the old relation, and `gen_more_gen`
   gives the `T_Let` and `T_Letrec` generalizations. The completeness induction
   does not call it (its hypothesis is "the derivation's context is an instance of
   `S1 G`", so each rule is read at that context); it is the statement that makes
   `ctx_le` the right order.
3. `gen_mono` compares the derivation's `gen (pin_ctx Tm Gd) (S2 T') k rk` with
   `apS S2 (gen_ren Dal (pin_ctx Ta Ga) T')`, the algorithm's scheme under the
   substitution the induction carries (`sch_le D` of the first to the second).
   Comparing it to `gen_ren` directly is wrong: the algorithm's quantified
   variables are odd atoms `S2` leaves alone, and the derivation's instance sends
   the odd atom standing for `a` to what it sends `S2 a` to. The hypotheses are
   `OkS S2`, `kres` and `rkres` of `S2` into the environment the derivation's first
   premise lives in (`extr (ext D V k) Vr rk`), `even_ctx Ga`, and `frozen S2 Ga Gd`
   (`S2` sends each free variable of the algorithm's context to a type over the
   derivation's free variables). `T1 = S2 T'` is literal equality: `teq` can
   drop a variable (an absent presence field), which would change which variables
   the derivation generalizes. `gen_mono_let` takes the pin as `let_pin` and
   discharges its half of `frozen` from the derivation's `lit_pinned` premise
   (`let_pin_frozen`: a numeral variable the algorithm pins maps to a `Literal`
   variable the derivation cannot have generalized). The L3 `let` case therefore
   owes `frozen S2 Ga Gd`, which is the induction's "`Gd` is an instance of `S2
   Ga`" read through `ctx_le`.

Sizes: about 1,100 lines in all (`GoatCompleteFuel.v` 148, `GoatCompleteInst.v` 338,
`GoatCompleteGen.v` 180, `GoatCompleteMono.v` 366, `GoatCompleteLet.v` 60), against
the 1,150 estimated.

**L2, the unifier is a most general unifier.** The heart of the proof, split by
what it unifies:

- *Types without rows or `mu`.* If `S1` makes `T1` and `T2` equal, `unify` succeeds
  and returns `s` with `S1 = S2 . s`. The occurs check never rejects when a
  unifier exists, because an image `S1 a` has finite size and `S1 T2`, with `a`
  inside `T2`, is strictly larger. This also shows `unify_k`, which ties a knot
  where `unify_t` fails the occurs check, behaves as `unify_t` whenever a finite
  unifier exists, so statement A needs no knot reasoning. Measure: the pair
  (number of unbound variables, size), as in every classical proof. About 600
  lines.
- *Rows with scoped labels and presence.* `rewrite_row` and `unify_r` must satisfy
  Leijen's two theorems: termination (the side condition that the tail variable of
  the row being rewritten is not in the substitution's domain) and completeness
  (if a unifier makes two rows `req`, `unify_r` finds a more general one). The
  `req` relation is already characterized per label (`GoatRows.v`, used by the
  soundness proof); L2 needs its converse, the inversion that a `req` of two
  `row_Ext` spines rewrites one into the other. A label can occur twice (scoped
  labels stay, section 3 of phase 4's plan), which is why the proof follows
  Leijen's measure (the count of labels not yet matched) and not a structural one.
  Presence adds one rule: a presence type `P` is unified like any type, a closed
  row without the label supplies `Bool`, a row that has it supplies `Unit`. About
  900 lines, the largest single lemma.
- *Sorts.* `unify_sorted` returns the updated kinding environment (the #623
  design, `docs/design/phase6-proof-plan.md` section 2.4, Q3-B): binding a
  variable `a` of sort `k` to `T` replaces each variable of `T` whose sort is
  coarser than the sort `k` forces on it by a fresh variable of the forced sort.
  The completeness half: `sat D1 k (S1 T)` and `kres D D1 S1` give `D'` and `S2`
  with `kres D' D1 S2` and `S2 . s` agreeing with `S1`. The forced sort on a
  position is `Eq` through a record field, a `mu` body and a tag payload, and
  `Numeric` through a record field. About 500 lines, after stage 7.2 and 7.3.

*As built (stage 7.6, `GoatCompleteRows.v`, `GoatCompleteUnify.v`).* The
fragment is base types, variables, arrows and, with `b = true`, records of closed
rows (a spine of `Ext` fields, no tail variable, no presence entry) whose fields
are in the fragment; substitution images are arbitrary. `unify_t_complete`,
`unify_r_complete` and `unify_co_complete` say: if `S` makes two such types (rows)
`teq` (`req`) and respects the sorts (`kres D D1 (sT S)`), then from some fuel on
(`Stable`) the unifier returns an `s` in the fragment through which `S` factors
(`Fac S s`: `teq (S x) (S (s x))` for every `x`). Four adaptations.

1. **No renaming, so `S2 = S`.** Nothing in the fragment makes `push_sort`,
   `push_sort_r` or the fresh row variable of `rewrite_row` run (a sort is pushed
   only onto a record's variables, and a closed row is never rewritten through a
   variable), so the environment and the supply come back unchanged and `S`
   factors through the answer itself. The `S2 . s` of the plan's statement
   appears only when a variable is invented, which is the part that is not
   proved.
2. **The measure is the size of the image, made `teq`-invariant.** `tsz` and `rsz`
   count `Arrow`, `Record` and `Ext` nodes and give an absent presence size zero,
   so `teq` and `req` preserve them (`teq_req_size`, a case per rule). The plan's
   (variables, size) pair is not needed: the second call of the arrow case
   unifies `s1 B` and `s1 B'`, whose image under `S` is `teq` to that of `B`, so
   its size is that of `B`, below the whole.
3. **The `req` inversion is the field-list characterization, by swaps.** For a
   closed spine, equal field lists at every label (`pi`) make two rows `req`
   (`req_of_pi`): the first entry of a label surfaces by `req_swap`
   (`surface_req`), the rest is the induction. This is the converse of
   `req_pres` that `GoatRows.v` leaves open, and it is what cancels the head in
   `unify_r`'s recursion (`req_cancel`). It needs no Leijen-style measure: the
   rows are closed, so the label count falls by one at each step.
4. **Sorts are general for types without records and trivial with them.** For
   `b = false` the sort environment is arbitrary: a sorted variable binds to a
   scalar only if the scalar has the sort (`sat_scalar`), and to an arrow only at
   `Any`, which `kres` forces. With records (`b = true`) every variable must be
   `Any`.

What is not proved, and why. Each item is a fact about the definitions, so it
wants a decision before the proof, not more proof.

- **`sat` is not invariant under `teq`.** `Record {l^Unit : Int}` is `teq` to
  `Record {l : Int}` (`req_pre`) and only the second is `Eq`
  (`sat_not_teq_invariant`). A sorted variable bound to a record then pushes its
  sort onto the field variables, and `S` need not respect the pushed sort on them,
  so `S` does not factor through the answer in `kres`. The sorted-variable-under-a-
  record half of the plan's sort bullet needs `sat` to see through presence, or
  the completeness statement to assume that the images satisfy the sorts up to
  `teq`.
- **`rewrite_row` fails at a row variable that lacks the label**, where `Bool`
  presence (the label is absent from it) would do (`rewrite_row_lacks_gap`).
  `l^p : a | r'` against `m : B | r` with `r` lacking `l` has the unifier
  `p := Bool, r' := m : B, r := {}` and `unify_r` returns `None`. Row-tail
  completeness is false until `rewrite_row` returns `(Bool, a, r, sid)` there.
- **`bind_row`'s occurs check rejects an absent presence.** `r` against
  `l^p : a | r` has the unifier `p := Bool, r := {}` (`req_abs`), and `occR`
  returns `None`.
- **`sat_b` is conservative on `Grp` and `Maybe`**: it is `false` for an `Eq` or
  `Numeric` sort where `sat` can hold, so a sorted variable bound to a tag group
  or to a row with a presence entry is refused. Tag groups are therefore left out
  of the fragment.

Sizes: `GoatCompleteRows.v` 177 lines and `GoatCompleteUnify.v` 498, against the
2,000 estimated for the whole of L2. Left for later stages: rows with a tail
variable and presence entries (`rewrite_row`'s fresh variables, `bind_row`'s
`rk_join`, the invention of `S2` on them), sorts pushed under a record, and the
mu-free tag group.

*As built (stage 7.6b, `GoatSatTeq.v`).* PR 656 listed four gaps and the
architect's ruling is the decision procedure: build the smallest goat program for
each, run the checker on it, and **if the checker accepts it, fix W; if it
rejects it, tighten the calculus**. The differential target compared each program
against the extracted algorithm (`checker/examples/core_corpus.rs` with a source
list in place of the corpus), so "the checker accepts" is the checker's verdict
on the exact program, and "W refuses" is the driver's `w-refuses`. A random search
(four seeds of 3,000 programs, about 2,970 accepted each: functions,
applications, restricts, spreads, `if`, `==`) found the four findings below and
three more. Before the fixes 56 of 2,969 programs of one seed disagreed; after,
2 do, and both are findings 2 and 7.

| # | Finding | Smallest program | Checker | Call |
| --- | --- | --- | --- | --- |
| 1 | `sat` is not `teq`-invariant under an absent presence | `program(w) do t = {...w, x: program(z) do z done}; u = if true then w else {} done; w == w done` | accepts: an `ABSENT` presence is peeled, so the function field is never compared | `sat` reads through presence, in the calculus (`GoatDefs.rsat`) and in W (`rsat_b`); proved `teq`-invariant (`sat_teq`) |
| 2 | `rewrite_row` is `None` at a row variable that lacks the label | `f = program(q) do {...q, x: 1} done; g = program(p) do {x, ...r} = p; f(r) done` | accepts (`unify_row`'s `Maybe` arm: `surface_bounded` finds nothing, so `pres := ABSENT` and the rest unifies) | the ruling says fix W; **not done**, see below |
| 3 | `bind_row`'s occurs check on `r ~ {l^p: a \| r}` | none found | the equation reaches `occurs_row_deep`, then `tie_row_knot` (a recursive row, a driver skip) or "would have to contain itself" | no program needs it; recorded, no change |
| 4 | `sat_b` is `false` on `Maybe` | `program(q) do e = q == q; {...q, x: 1} done` | accepts: the field of an unresolved presence takes the sort, the row is `Eq` | `sat_b` decides the clause finding 1 defines; `sat_b_iff` re-proved |

**Finding 1, and 4 with it.** The calculus said `rsat D k (Maybe l P T R)` only at
`Any`, so `Record {l^Unit: Int}` (`req_pre` equals `Record {l: Int}`) was not
`Eq`. It is now `(P = Bool \/ sat D k T) /\ rsat D k R`: an absent entry is no
field, any other presence (`Unit`, or a variable the checker has not settled)
holds a field the sort reaches. `sat_teq_mut` proves `sat` and `spine_sat` agree
on `teq` types and `rsat` on `req` rows, a case per rule; the `Bool` presence
comparison goes through `teq_Bool_inv`. The change reaches the sort lemmas that
inspect a `Maybe` entry (`sat_finer_mut`, `sat_ap_mut`, `sat_mono_mut`,
`sat_pw_mut`, `sat_loc_mut`, `sat_ext_out_mut`, `sat_open_mut`, `sat_b_iff_mut`,
`rm_sat`), and `row_sig` of record arithmetic, which now has a `Maybe` clause
(`rm_row_sig`, `rm_ext_req` take the `rm_maybe_inv` case). It is the checker's
reading: `constrain_row` constrains the field of every `Maybe` that `resolve_row`
leaves, and `peel` drops an `ABSENT` one. `Numeric` follows `Eq` (the checker has
one `constrain_row`).

**A fifth finding, found by the search: `unify_r` compares the field type of an
absent entry.** `f0 = program(q) do {...q, x: 1}; q done` then
`v3 = f0({y: 1}); {...v3, x: "s"}`: `v3 : {x^Bool: Int | {y: Number}}` meets
`{x^p: String | r}` and W unifies `Int` with `String`. The checker has peeled the
absent entry. `drop_abs` removes an entry whose presence is `Bool` and whose rest
lacks its label (`req_abs`, so the rows stay `req`), and `unify_t` (records) and
`unify_r` (the recursive call, after the substitution made an entry absent) call
it on both rows. `unify_sound` and `unify_t_gsub` carry `req_drop_abs`,
`EvR_drop_abs`, `mgr_drop_abs`; `unify_r_complete` carries `drop_abs_crow` (a closed
row has nothing to drop). `unify_k`/`unify_kr` (the knot unifier) are unchanged: a
recursive-type program with an absent entry stays a driver skip.

**Finding 2, why it is not fixed here.** The program is derivable in the checker
and in no calculus rule: the argument `r : Record r0` (`r0` lacks `x`) must meet
`Record {x^Bool: a | r0}`, and `req_abs` keeps the syntactic `rlacks`, which is
`false` on a row variable (`GoatRows`, stage 7.2: "`req_abs` is unchanged"). So
W returning `(Bool, a, Var r, sid)` at a lacking variable would give a unifier
whose result is not `req` to anything, and `unify_sound` could not state it. The
fix is a conversion that reads `rlacksD D`: a `teqD D` (or two typing rules,
`T_Absent` in both directions, with `rlacksD D l R = true`) used by `T_Conv`, and
`unify_sound` stated in it; every induction on `typing` (progress, preservation,
substitution, `GoatElab`, the cases of W) gains the case. That is a stage of its own
(7.6c) and the ruling's "fix W" cannot be met without it. Stage 7.6c fixes it
another way (below): `rewrite_row_lacks_gap` is gone and the program is in
`HANDWRITTEN`.

**Two more W gaps the search found, same shape (checker accepts, W refuses), not
fixed.**
- *Sorted row tail.* `rewrite_row` is `None` when the variable's sort is finer
  than `Any`. With the finding-1 clause the rewrite can be made: the fresh field
  variable takes the sort and the fresh tail keeps the kind
  (`rsat D' k (Maybe l p a r')` holds for `D' a = k`). `f0 = program(q) do
  {...q, y: true} done; program(w) do e0 = w.x; e1 = w == w; f0(w) done` hits it
  (`w`'s tail is `Eq`, and the call rewrites it to present `y`). Needs
  `rewrite_row_sound` to carry an `upd` of the field variable through `GoodU`.
- *Operand order of a comparison.* `infer` unifies the left operand with the
  sorted result variable, then the right; the checker unifies the operands first
  (`join_operands`) and then requires `Eq` of the joined type. `program(w) do t =
  {...w, x: program(z) do z done}; w == {} done` is accepted by the checker and
  refused by W (the sort reaches `w`'s unresolved `Maybe` before `{}` settles it).
  Arithmetic requires the sort of the left operand first in the checker too, so
  only the comparison order differs.

*As built (stage 7.6c).* The three gaps above are closed; each witness is in
`HANDWRITTEN` and compares with 0 mismatches.

**Finding 2, by refining the row variable instead of converting.** The ruling asked
for a conversion that reads `rlacksD D`. A smaller change does the same work:
`rewrite_row` at a row variable `r` that lacks `l` returns `(Bool, a, r', s, ...)`
with `s = [r := l ^ Bool : a ; r']`, where `r'` is fresh and has the kind of `r`.
The two rows then agree syntactically (`req_refl`), so `unify_sound` keeps its
statement in `req`, and neither `T_Conv`, nor `typing`, nor any induction on it
changes. Two definitions follow the refinement. `rlacksD D l R` now reads an absent
entry (`Bool` presence) for `l` as no field, so `l ^ Bool : a ; r'` still lacks
`l` and `rkok` holds of the new binding (`rlacksD_ap`, `rlacksD_mono` gain the
case); `spread_step_typing_L` no longer goes through `rlacks` and uses `rlacksD_pi`
(a row that lacks a label has no field-carrying entry for it) instead.
`lacks_ok` allows an absent entry for a lacked label for the same reason. The
refinement keeps the checker's answer: the driver prints a `Bool` entry as nothing,
so `r'` is `r` up to renaming. It is also the most general unifier: a `S` that
unifies the rows sends `r` to a row `R` that lacks `l`, and `l ^ Bool : a ; R` is
`req` to `R` by `req_abs`.

The same refinement is needed when the *other* row is the variable. `r` against
`l ^ p : a ; R'` (`unify_r`'s `row_Var` arms, `bind_row`) used to fail `lacks_ok`
before it could ask for `p := Bool`. `bind_row` is now a wrapper: it binds each
presence variable of an entry for a label `r` lacks to `Bool` (`abs_vars`,
`bool_sub`, kept only when the variable's sort admits `Bool`), then pushes the sort
of `r` onto the row variables inside `R` (`push_sort_r`, as `bind_prop` does for a
type), then calls the old definition (`bind_row_core`). `bind_row_sound` and
`bind_row_gsub` keep their statements. The witness is `f = program(q) do {...q, x:
1} done; g = program(p) do {x, ...r} = p; f(r) done`.

**Sorted row tail.** `rewrite_row` at a row variable of any sort binds it to `l ^
p : a ; r'`; the fresh field variable `a` takes the sort of the row variable
(`upd`) and `r'` keeps its kind (`rupd`). `rewrite_row_sound` carries both through
`GoodU` (`Good_upd`, `Good_rupd`, `Good_lift`); the new clause of `rsat` for a
`Maybe` entry is what makes `rkok` hold of the binding.

**Operand order.** A comparison (`is_cmp_op`) unifies the two operands first and
then unifies the left operand's joined type with a fresh variable of sort `Eq`, as
the checker's `join_operands` does; the arithmetic operators keep the sort of the
left operand first. `infer_sound` has a case for it (`sig_cmp`, the coercions of the
two unifications composed on the left operand) and `infer_guarded` one.

*A fourth gap, found by the search: a variable's sort reaches the row variables
inside its row.* `bind_row` pushed the sort onto the type variables of `R` and
not onto its nested row variables, so `f0 = program(q) do e = q == q; {...q, z: 2}
done; program(w) do f0({x: {...w, y: 1}}) done` was refused. It is fixed with the
`push_sort_r` above.

*What stays open.* Four of the ~12,500 accepted programs of the random search (four
seeds, about 3,100 accepted each, `if`, `==`, spreads, restricts, rest patterns,
functions and calls) still disagree, all `w-refuses`, all one shape: an absent
entry against its own tail. After `f0(r0)` binds `r0`'s row to `z ^ Bool : N ; r'`,
a later unification meets `z ^ Bool : N ; r'` and `r'` (the smallest:
`f0 = program(q) do {...q, z: 1} done; program(w) do {z, ...r0} = w; v1 = f0(r0);
if true then w else v1 done done`), or meets two absent entries for one label with
different field types (`f1 = program(q) do {...q, z: "s"} done; f0 = program(q) do
{x, ...r} = q; {...r, z: 1} done; program(v0) do {z, ...r1} = v0; v2 = f1(r1);
f0(r1) done`). The checker peels the absent entry whenever its tail lacks the label.
Neither side can be rewritten to the other: `req_abs` needs the syntactic `rlacks`,
and `bind_row`'s occurs check (finding 3) refuses `r' := z ^ Bool : N ; r'`. This
is the conversion the ruling described (`teqD D`, or `req_abs` reading `rlacksD D`),
and it is not built: the refinement above removes the entry from the rows W builds
at a rewrite, but not from the rows two earlier calls left behind. Finding 3 is
therefore not "no program needs it".

**What L2 gains.** `sat_teq` removes the first of the two definitions that stopped
L2 (sorted variables under a record: a pushed sort now survives any
representative). Rows with tail variables stay out: they need finding 2 (the
rewrite at a lacking variable), the sorted-tail rewrite above, and the invention
of `S2` for `rewrite_row`'s and `bind_row`'s fresh variables. Tag groups stay
out: `sat` on a group is `sat_b`-decidable (stage 7.4) but the fragment's
`Res`/`Fac` need the group's spine in the induction.

*As built (stage 7.6d, `GoatConv.v`).* The residual of stage 7.6c is closed: an
absent entry against its own tail, and two absent entries of one label with
different field types, now unify. The fuzz failure of the 30,000-iteration gate is
fixed as well.

**The fuzz failure.** `g1 = program(p4) do g1(p4) done; {lab0: g1((1 // 1)), lab1:
g1()}` has W accept what the checker rejects (a call with no argument to a function
of one parameter). The gap was the corpus reader, not W and not the calculus: it
writes `f()` as a call of `f` on `unit`, and it compared the checker's rejection with
W's verdict for every program that had only one-parameter functions and calls
(mode `U`). A rejected program carries no node types, so the reader cannot tell
`f()` at the arity of `f` from `f()` that the checker refuses for its arity, and W
reads the unit argument as an ordinary one. A zero-parameter function or call in a
rejected program now clears `unary`, so the driver skips its rejection (mode `N`);
an accepted program is read as before. The nightly fuzz runs to date (the
latest scheduled one is 2026-11-22) list four targets and do not include
`differential_checker_vs_w`, so this failure had not turned the nightly red; the
scheduled runs failed in the `goat_wamr` C build.

**Conversion at the environment.** `nfT D` normalizes a type: inside arrows and
records it drops each `Maybe` entry whose presence is `Bool` and whose normalized
rest `rlacksD D` its label. `teqD D T T'` is `teq (nfT D T) (nfT D T')`, so it holds
of every `teq` pair (`teq_teqD`: `req_abs` is the case of an entry whose rest lacks
the label by syntax, and the swap and presence cases need the order of dropping,
which is inner entry first) and of an absent entry against a tail variable `D` gives
the label to. `T_Conv` is `T_ConvD`, whose premise is `teqD D`; `T_Conv` the lemma
keeps every construction that has a plain `teq`. `mu` and tag groups are opaque to
`nfT`: a binder's body has bound indices that `rlacksD` cannot read, so a recursive
type or a tag payload converts as `teq` does, and the unifier keeps the plain
`unify_t` for a payload. The two choices cost the same corner, an absent entry
inside a tag payload or a recursive type, which stays a driver skip or a refusal
as before.

What the proofs needed is in `GoatConv.v` and the first-field lemmas of `GoatSpread.v`: the relation is an equivalence
containing `teq`; a type's own normal form is `teqD` to it (`nfT_idem`); `sat`, the
operator signatures, `pi`, `rm` and the first field of a record read the same
before and after normalizing (`sat_nf`, `row_sig_nf`, `pi_nf`, `rm_nf`); and the
inversions of `teq` (arrow, record, `mu`, group, a base type) have `teqD` versions
(`teqD_Record_inv`, `teqD_Record_pi`). Canonical forms return the literal's row
equivalent to the normal form of the type's row (`canon_record`); preservation of a
spread, a restrict and a field access normalizes both sides and ends in `req` on
normal forms (`presence_invD`, `spread_step_typing`, `restrict_step_typing`);
the substitution lemma needs `teqD D' (ap T) (ap T')` from `teqD D T T'` under
`rkres D D'` (`teqD_ap`: an entry dropped at `D` is dropped at `D'`, `rlacksD_ap`).

**W.** `unify_tD` and `unify_rD` are `unify_t` and `unify_r` with `nfR D` for the
`drop_abs` of 7.6b and 7.6c, taken at the environment the comparison runs in;
`unify_tD_sound` says the two types are `teqD` at the environment returned, from the
`Good` facts of the steps (`lift_teqD`, `req_via_nfD`, `row_step_reqD`). `unify_coD`
puts the coercions after that conversion (`chainD D cs T T'` is a `teqD D` and then
`chain`); `coerce_typingD` and `chainD_apT` carry it through a substitution, and
`infer` calls `unify_coD` everywhere except where a recursive group or a method
literal meets its slots. Those keep the plain unifier, because a method's type is
related to its slot's by `unroll_eq`, which has no environment. `infer_sound`
and `infer_guarded` are re-proved against `unify_coD`. `drop_abs` and the
completeness results of 7.6 stay stated about `unify_t`, which the algorithm no
longer calls for plain unification; moving them to `unify_tD` is the next step of
the completeness induction.

**Results.** The two programs of the 7.6c residual are in `HANDWRITTEN` and compare
with 0 mismatches; the whole corpus compares 43,358 programs with 0 mismatches. A
fresh random search (seeds 11 to 14, 3,000 programs each, functions, calls,
restricts, rest patterns, spreads, `if`, `==`, projections) compared 11,869 programs
with 0 mismatches, where 7.6c left 4 of about 12,500. The 30,000-iteration fuzz
target passes, and so does a 120,000-iteration run.

**Sort order and an open presence (`checker/tests/absent_field_sort.rs`).** A sort
that reaches a `Maybe` entry whose presence is still a variable constrains the
field, in the checker and in `rsat_b` alike, because the entry may turn out
present; one that arrives after the presence is `ABSENT` finds the entry peeled
and never touches the field. So `program(r) do s = {...r, id: program(v) do v done}; a = r == r; b = r == {k: 1}; 1 done`
is rejected and the same body with `b` first is accepted, and a field type that
took an `Eq` sort while its entry was open keeps it after the entry goes absent.
The verdict is sound (the program that is refused is one the sorts could not
justify at that moment). The checker and the algorithm agree on the record
programs above and on the rejected order of the field-type program; its accepted
order (`f = program(r, x) do s = {...r, id: x}; b = r == {k: 1}; a = r == r; 1 done`,
called with a function for `x`) is a `w-refuses` the algorithm still has, so it
is a checker test and not a corpus program. Making it principal needs a sort held on the presence variable and
discharged when the presence settles, which changes `rsat_b` and `sat_b` and
their soundness lemmas; it is not done.

*As built (stage 7.6e, `GoatCompleteUnify.v`, `GoatCompleteSorts.v`,
`GoatCompleteFuel.v`).* The ratified next step, retargeting L2 to the unifier W
calls, is done; the row-tail half of L2 is not, and what is proved of it is the
invention of the factoring substitution, in pieces.

**Retarget.** `unify_tD_mono`/`unify_rD_mono` (`unifyD_mono_pair`: the group arm
hands the payload to the plain unifier, so it leans on `unify_t_mono`),
`unify_tD_stable`, `unify_rD_stable` and `unify_coD_stable` replace
`unify_co_stable`. `unify_tD_complete`, `unify_rD_complete` and
`unify_coD_complete` assume `teqD D1 (S T1) (S T2)` (`reqD D1` for rows) and
conclude `FacD D1 S s`: `teqD D1 (S x) (S (s x))`. They come from the 7.6
induction by one substitution rather than a second induction: `nfS D1 S` sends `x`
to `nfT D1 (S x)`, and on a type of the fragment `nfT D1 (S T)` is `nfS D1 S`
applied to `T` (`nf_ap`; a fragment type is its own normal form, `nf_cp`), so
`teqD D1` of the images is `teq` of `nfS`'s images, `kres` transfers by `sat_nf`,
and `FacD` is `Fac` of `nfS`. The induction itself changed in the names
(`unify_tD`, `unify_rD`) and in `nfR D` for `drop_abs`, which is the identity on
a closed row of the fragment.

**Adaptation: tag groups stay out.** A group's payload is compared by `unify_t`
and by plain `teq` (`nfT` does not go inside a group, 7.6d), so the group arm of
`unify_tD` needs completeness of the plain unifier on the payload and a
`teq`-hypothesis on it. The `nfS` step above breaks there: `nfT D1 (S (Grp w A))`
is `Grp w (S A)` with `S A` not normalized, which is not `Grp w (nfS .. A)`, so
`FacD` does not follow from `Fac` of `nfS`. The two ways out both cost a second
induction (state L2 for `unify_t` and `unify_tD` together, or prove `unify_tD`
and `unify_t` agree on the fragment, which needs every run to preserve it). The
cost is not the group: `tsz` would count a payload and `cp` gain one clause.

**What is proved of the invention.** `GoatCompleteSorts.v` (283 lines) has the
extension `S2` for each place W makes a fresh variable, each stated on its own,
with the supply and environment facts the induction will thread.

- `push_sort_complete` and `push_sort_r_complete`: if each variable `push_sort`
  renames has an image of the pushed sort (`sat D1 k (S b)`, `rsat D1 k (S q)`),
  then `S2` (the image of the variable on the fresh one) respects the extended
  environment (`KR D' D1 S2`), keeps the other component, and composes with the
  renaming to give `S` back on the atoms below the supply. This is the part of
  "sorts pushed under records" that needs invention; the reading of the sort off
  `S a`'s image is `sat_teq` (7.6b), which the caller applies.
- `rewrite_row_var_complete`: if `S r` is `req` to `l ^ P0 : T0 ; R0` and the
  variable is not in the guard `av`, `rewrite_row` at `Var r` succeeds in both of
  its branches (the variable lacks `l`, or does not), and `S2` sends the fresh
  presence, field and tail to `P0`, `T0`, `R0`. The row kinding is `rkok_req` and
  `rkok_maybe_tail`/`rkok_maybe_abs` (a row of a kind has a tail of the kind; a
  label the kind lacks has an absent entry); `rlacksD` is what makes the lacking
  branch go through.
- `bind_row_tail_complete` and `rk_join_ok`: `S2` for the fresh variable at the
  tail of the row `bind_row_core` binds, which has the join of two kinds.

**DECISION NEEDED: the sort of an absent field.** `rewrite_row_var_complete`
carries one hypothesis (`Hfield`) that the sort of the row variable does not give.
At a row variable that does not lack `l`, the fresh field variable takes the sort
of the row variable; the declarative `rsat` leaves an absent entry
(`l ^ Bool : T0`) unconstrained. A substitution that sends the presence to `Bool`
and the field to a function, under a row variable of sort `Eq`, is a unifier the
calculus admits and no W run factors through (the fresh field variable is `Eq`
and `S2` would have to send it to a function). W agrees with the checker here
(it constrains the field of a presence it has not resolved, and peels one it has),
so this is the checker's order-dependence against the calculus's, not a W bug:
the options are to state statement A with the corner excluded (a hypothesis on
the derivation's substitution), or to make `rsat` constrain the field of every
entry. Not run against the checker; the corner is read off the definitions.

**Not done, and where it stops.** Each is a gap in a different lemma.

1. *Req inversion for rows with a tail.* `rewrite_row_var_complete` takes `req (S
   r) (l ^ P0 : T0 ; R0)` as given. The induction needs it from `req (S R1) (S
   R2)`, which is the cancellation `req (l : A ; X) (l : B ; Y)` gives `teq A B`
   and `req X Y` for rows with a tail and presence entries. For a closed spine it
   is `req_cancel` (field lists, `req_of_pi`). With a tail variable, and with
   presence variables, the field-list characterization is not enough (`l ^ p : a`
   and `l ^ q : b` have equal field lists and are not `req`), so it needs a normal
   form for rows and `req`'s soundness and completeness against it. This is the
   Leijen rewriting lemma, and it is the largest missing piece (the plan's 900
   lines were for it).
2. *Leijen's side condition.* `unify_r` refuses `rewrite_row` when the tail of the
   second row is in `frv_row R1` (any row variable of the first, nested ones too).
   Completeness has to show that when a unifier exists the tail is not there, by a
   size argument on `S` (the label count falls by one only if `S r` cannot contain
   the row it is bound inside). `rewrite_row_var_complete` assumes the guard.
3. *`bind_row` end to end.* `abs_vars`/`bool_sub` (an entry for a lacked label
   has presence `Bool` under `S`), the second occurs check on the renamed row, and
   `lacks_ok`; `bind_row_tail_complete` is only the fresh tail.
4. *The induction with `S2`.* The statement threads `(D', n', S2)` through each
   call, with the freshness of the atoms of the types and of `S`'s images, and the
   `Res`/`Fac` composition (`Fac` carried from `S` to `S2` by the factoring
   lemmas above). Nothing here is hard, and none of it is written.
5. *`bind_prop` with sorts.* The assembly of `push_sort_complete` into a
   `bind_prop` completeness (the sort reaches every variable of a type that
   satisfies it, `sat` back to the renamed type, the occurs check after renaming)
   is what removes the `b = true` restriction (every sort `Any`) from the
   records of the fragment.
6. *Tag groups, `mu`, methods* (above, and statement B).

*As built (stage 7.6f, `GoatRowNf.v`, `GoatCompleteSide.v`).* Item 1 is done.
Item 2 is refuted as stated, and the refutation changes what items 3 to 5 can
claim. Items 3 to 6 are not started: the induction needs W's guards settled
first (below).

**Item 1: the row normal form (`GoatRowNf.v`, about 400 lines).** `raw l R` is
the list of entries of label `l` in `R`, each a (presence, field type) pair, a
plain field having presence `Unit`. `ents l R` is `raw l R` with the absent
entries at the end of the list dropped when the tail is closed (`rtail R` is
`row_Empty`): `req_abs` drops an absent entry exactly when nothing of its label
follows it and the tail is closed, so the trailing run goes, and an open tail
keeps every entry. `req_iff_nf` says `req R1 R2` iff `rtail R1 = rtail R2` and,
at every label, `Forall2 ent_eq (ents l R1) (ents l R2)` (`ent_eq`: `teq` on the
presence and on the field type).

- *Soundness* (`req_nf`) is an induction on `req` in the style of `req_pres`,
  carried by `cons_t` (the list after putting an entry in front, which drops it
  again if it is absent and last under a closed tail).
- *Completeness* normalizes both rows (`nf_exists`: each row is `req` to one whose
  `raw` lists are its `ents`, by dropping the absent entries `req_abs` allows) and
  then compares rows with no droppable entry entry by entry (`req_of_raw`) by
  surfacing the first entry of a label (`extract_req`, with `req_swap_em`,
  `req_swap_mm`, `req_pre`). This is the swap-congruence obligation the 7.1 plan
  left out, with presence entries and a tail variable.
- *Cancellation* (`row_cancel`): `req (l ^ P : A ; X) (l ^ Q : B ; Y)` gives `req
  X Y` and either `teq P Q` and `teq A B`, or both presences are `Bool`. The
  second disjunct is not slack: `l ^ Bool : Int ; {}` and `l ^ Bool : String ; {}`
  are both `req` to `{}`, so an absent field's type carries no information (the
  reason `unify_rD` drops absent entries before comparing, 7.6c). `row_cancel_ext`
  (plain fields: `teq A B`, `req X Y`) and `row_cancel_mixed` (a presence entry
  against a plain field: the presence is `Unit`) follow. The theory has no
  hypothesis on the tail or on the presences, so it covers a tail variable and
  presence variables (rigid: `req` has no substitution).

**Item 2: Leijen's side condition does not hold of the checker's `av`.**
`rewrite_row` refuses the tail variable of the second row when it is in
`frv_row R1`, every row variable of the first row. `leijen_tail` proves the
original condition: when both rows end in the same variable, the second has no
entry of `l`, and the first has a present one, no substitution makes them `req`
(`cnt`, the number of present entries of a label, is `req`-invariant, `raw_ap`
says a substitution adds the same entries to both through the common tail, and
the first has one more). Two unifiable pairs `unify_rD` refuses show the guard is
wider than that, both proved by `unify_rD ... = None` and an explicit `req` of the
images:

- `side_blocks_nested`: `{l0: Int, l1: {...r}}` against `{l1: c, ...r}`, unified
  by `r := {l0: Int}`, `c := {l0: Int}`. The variable occurs in a field type of
  the first row, not in its tail, and there is no cycle. (The first row's head is
  `l0`, the second has no `l0`, and its tail is in `frv_row R1`.)
- `side_blocks_absent`: `{l0^p: Int, ...r}` against `{l1^q: Int, ...r}`, unified
  by `p := Bool`, `q := Bool`, `r := {}`: the substituted rows are both `{}`.

So "the side condition never blocks a unifiable pair" is false of W. The size
argument works for a present head and a common tail (`leijen_tail`) and fails for
a nested occurrence and for a head whose presence a unifier makes absent.

**Item 3: the occurs checks have the same shape.** `bind_row_blocks_absent_tail`:
`r` against `{l0^p: Int, ...r}` is unified by `p := Bool`, `r := {}`, and
`bind_row`'s first `occR` check refuses it. `bind_prop_blocks_absent`: `a` against
`{l0^Bool: a}` is unified by `a := {}`, and `bind_prop` refuses it (`unify_tD`
normalizes a record only against a record, so the type `bind_prop` gets is not in
normal form). These are the occurs check reading a variable inside an absent entry
as an occurrence, where the calculus reads the entry as no field.

**DECISION NEEDED: what does completeness of the unifier claim for rows with
absent entries?** Statement A's induction (item 4) needs, at each `rewrite_row`
and `bind_row`, that the guard passes when `S` unifies. The four theorems above
say it does not, in two ways. Options:
  (a) Change W so the guards read the normal form: `rewrite_row`'s `av` becomes
      `{row_tail R1}` when the first entry is present (the original Leijen
      condition, which `leijen_tail` justifies), and the occurs checks in
      `bind_row`/`bind_prop` run on `nfT`/`nfR` of the bound type, so an
      absent entry is not an occurrence. W is the proof's model of the checker, so
      the Rust checker takes the same change (or is shown to agree), and the
      differential and soundness proofs are redone for the new guards. This keeps
      statement A as written. I recommend it.
  (b) State statement A for derivations whose rows meet neither shape: a
      hypothesis on the unifier `S` that no absent entry of the problem has a
      variable of the problem behind it. It keeps W and the checker and weakens
      the theorem by a premise no program can be checked against.
  What I chose: neither is in this PR; the four theorems record the gap, and
  items 3 to 5 wait on the owner's choice, because (a) changes `GoatInfer.v` and
  the soundness lemmas that name `rewrite_row`'s `av` (`rewrite_row_sound`).
  Whether the Rust checker is blocked on the same pairs is not run; the shapes
  need a presence variable that a later constraint makes `Bool`, and the checker
  peels absent entries as it goes (`peel`), which may bind them before the
  guard sees them. #667 is the place to find out.

**Not started: items 3 to 6.** With the guards in question the induction with
`(D', n', S2)` would be proved for the wrong statement. The pieces that do not
depend on the choice are in `GoatCompleteSorts.v` (the invention) and now
`GoatRowNf.v` (the cancellation `rewrite_row_var_complete` takes as a hypothesis:
`row_cancel` gives it, from `req (S R1) (S R2)` once the first row's front entry
is surfaced).

*As built (stage 7.6g, `GoatCompleteBind.v`, `GoatCompleteSide.v`, `GoatInfer.v`).*
The triage the 7.6f ruling asked for is done, one of the four pairs moved W, and
item 5 is proved for plain types. Items 3, 4 and 6 are not started.

**Triage: the four blocked pairs run as goat programs.** Each row says what
`goat check` does and what the extracted W does on the program.

| pair | program | checker | W (before) | decision |
|---|---|---|---|---|
| `side_blocks_nested` | `program(u) do {b, ...w} = u; v = {a: 1, b: w}; if true then v else u done done` | accepts, `({b: {a: Number}, a: Number}) -> ...` | refuses (`w-refuses` mismatch) | option (a), done |
| `side_blocks_absent` | none found | not reached | refuses | option (b) |
| `bind_row_blocks_absent_tail` | none found | not reached | refuses | option (b) |
| `bind_prop_blocks_absent` | none found | not reached | refuses | option (b) |

The nested pair is `{a: Int, b: {...r}}` against `{b: c, ...r}`, reached by a
rest pattern (`w` has the row `r`, the tail of `u`) and a record that puts `w` in
a field. The checker's own probe (a temporary `eprintln!` in `unify_row`, not
committed) printed exactly that pair, and the two-parameter and one-parameter
forms of the program are now in `HANDWRITTEN`.

For the other three, every route a program has to a presence variable goes
through a spread (`{...p, a: v}` gives `p` the row `{a ^ pres: type of v, ...r}`)
or a rest pattern, and each such variable's row tail is fresh at the point the
entry is made. A common tail with two different fronts then needs a unification
that binds it, and the binding resolves the presence (to present, or by the
checker's `peel`) before the pair can be formed. I tried about fifteen programs
(spreads of two parameters then merged, spreads then rest patterns, a spread
whose new field is the record itself) and instrumented the checker over the
51,587-program corpus plus those: no program formed a blocked pair of the
second, third or fourth kind. What the instrumentation did find were programs
with infinite types (`g2 = program(p) do {lab0: p, lab1: g2(p)} done`) where the
guard's shape appears and the checker refuses for the infinite type, which is
no evidence against W. The checker also has no guard to compare against in
these three: where a variable occurs behind an entry, it ties a recursive type
(`{...s, next: s}`) or refuses (`this record would have to contain itself`).
So there is no verdict to post to #667 for them. They stay as hypotheses in
statement A (option (b)), and the corpus search is the place to look again.

**Option (a), the guard.** `side_av R1` (`GoatInfer.v`) is the tail variable of
the first row and nothing else; the four call sites of `rewrite_row` in
`unify_t`/`unify_r` and their copies in the guard, knot and soundness files read
it in place of `frv_row R1`. Every lemma about `rewrite_row` is generic in `av`
(`rewrite_row_sound`, `rewrite_row_gsub`, `rewrite_row_mg` all quantify over it),
so the soundness proofs needed no change beyond the name. The differential
compares the same 50,158 programs with 0 mismatches, so no program the checker
refuses is now accepted by W. A first-row front with a variable presence takes
the same `av`; if its presence is made absent the pair is the second one above,
and a run that does not resolve it recurses until the fuel runs out.

`GoatCompleteSide.v`: `side_blocks_nested` is replaced by `nested_sub_unifies`
(the unifier) and `side_passes_nested` (`rewrite_row` does not meet the guard);
`rewrite_row_total` says `rewrite_row` fails only at the guard; and
`side_guard_passes` is the completeness of the guard: if `S` unifies two rows and
the first starts with an entry `S` makes present (`teq (S P) Unit`), then
`rewrite_row l (side_av R1) D R2 n <> None`, by `leijen_tail` when the tails
agree. The hypothesis on the front entry is the option (b) hypothesis, and it is
all the statement needs of the second pair.

**Item 5: `bind_prop` with sorts (`GoatCompleteBind.v`).**
`bind_prop_sorted_complete`: if `S` unifies `a` and `T`, `T` is plain (`pf`: no
recursive type, group or index), the atoms of `a` and `T` are below the supply,
`a` is not in `T`, and `T` is locally closed, then `bind_prop D a T n` succeeds
and the extension `S2` of `S` to the fresh variables respects the new
environment (`KR D' D1 S2`), `S x` is `teq` to `S2 (s x)` for every old type
variable, and `S r` is `S2 (s r)` for every old row variable. Parts:

- `push_sort_facts`, `push_sort_r_facts`, `push_sort_dok`, `push_sort_r_dok`:
  what the two renamings leave behind (they send a variable to a variable, a row
  variable to a row variable, the fresh ones are at or above the supply, the sorts
  of old atoms are unchanged, and every renamed variable's image has the sort).
- `sat_reach_mut`: the sort reaches the variables of a type that satisfies it, so
  `push_sort_complete` and `push_sort_r_complete` get their sort hypotheses.
- `sat_ren_mut`: a plain type whose variables are sent to variables of the finer
  sort satisfies the sort when its image does, which is how `sat_b` on the
  renamed type succeeds. Both lemmas take the field condition `fld`.
- `lcb_ap_var`, `ftv_ren`: the occurs check after the renaming.

**The field condition (`fld`), a second form of the #667 corner.** For every
entry `l ^ P : F` of `T`: if `S` makes `P` absent then the image of `F` satisfies
the sort, and the image of `P` satisfies it. The first half is the `Hfield`
hypothesis of `rewrite_row_var_complete` at `bind_prop`: `rsat` leaves the field
of an absent entry unconstrained and `sat_b` checks it, so an `S` that makes the
entry absent over a function field, under `Eq`, unifies a pair `bind_prop`
refuses. The second half is new and comes from the presence variable being in
`ftv T`: `push_sort` renames it to a variable of the sort, whose image `Unit`
does not satisfy `Numeric`. The calculus has no arithmetic on records (the
corpus skips them: "arithmetic on non-primitive operands"), and `Eq` holds of
`Unit` and `Bool`, so the second half is automatic for `Any` and `Eq`. Both
halves stay hypotheses of statement A until #667 settles the first.

**Not done.**
3. *`bind_row` end to end.* The pieces: `abs_vars`/`bool_sub` (an entry for a
   lacked label has presence `Bool` under `S`, from `rlacksD` of `S r`, so `S`
   factors through `bool_sub`), one `push_sort_r` on the row, the tail renaming
   (`bind_row_tail_complete`, done), one `push_sort` on the field variables, and
   three occurs checks. The same machinery as `bind_prop_sorted_complete` carries
   it: the composite renaming, `sat_ren_mut` on the row, and the agreement
   lemma. The occurs checks are the third and fourth blocked pairs: a row whose
   tail is `r` itself and whose entries are all absent unifies and is refused, so
   the lemma takes the option (b) hypothesis (the row has a present entry, or `r`
   is not its tail).
4. *The induction with `S2`*, and the `unify_tD`/`unify_rD` completeness it
   threads through `row_cancel` and `GoatCompleteSorts.v`. Nothing in the
   plan changed here: `unify_complete_aux` is stated for closed rows and every
   sort `Any`, and carrying `(D', n', S2)` through each call is the largest step
   left. It needs items 3 and 5 as lemmas, which is why they come first.
6. *Groups outside `mu`.*

*As built (stage 7.6h, `GoatCompleteBindRow.v`, `GoatCompleteSide.v`).* Item 3 is
done. Items 4 and 6 are not started, and L2 is not closed. This stage measured the
guard's cost, proved `bind_row` end to end, and found one more pair W refuses.

**The `side_av` guard's cost.** Stage 7.6g's guard recurses until the fuel runs
out where the old one blocked, so the differential's W run was measured on the
same 51,590-program corpus before and after (the extracted `driver` alone, one
core each, run side by side on one machine; the 7.6f tree is the "before").

| tree | `driver corpus.tsv`, wall (user) |
|---|---|
| 7.6f (before the guard moved) | 365.5 s (357.6 s) |
| 7.6g (`side_av`) | 369.1 s (361.0 s) |

The guard costs 1.0% (user time 1.0%), well under the 25% bar, so no early exit
is added. (The nested-occurrence program is the one mismatch on the 7.6f tree, as
expected; the 7.6g tree compares all 50,161 programs with 0 mismatches. The two
extra full runs on one machine at once gave 369 s and 366 s against 358 s on the
7.6g tree alone while it shared the machine with a Rocq build, so the noise is
larger than the difference.) The driver dominates the differential's wall time:
about 6 minutes of the 6.4 minutes the whole `make differential` takes.

**Item 3: `bind_row` (`GoatCompleteBindRow.v`, about 700 lines).**
`bind_row_sorted_complete`: if `Sg` respects the environments (`KR D DT Sg`) and
unifies `r` with `R` (`req (sR Sg r) (apR Sg R)`), then `bind_row D r R n`
succeeds, and the extension `S2` of `Sg` to its fresh variables respects the new
environment (`KR D' DT S2`), `DOk D' n'` holds, and `Sg` factors through the
result: `teq (sT Sg x) (apT S2 (sT s x))` and `req (sR Sg q) (apR S2 (sR s q))`
for every atom `x` and `q` below the supply. The steps have a lemma each, in the
order the algorithm runs them:

- *`bool_sub`/`abs_vars`.* An entry of `R` for a label `r` lacks has presence
  `Bool` under `Sg` (`abs_vars_bool`, from `rlacksD` of `Sg r` read through
  `req_rlacksD`), so `sat_b D (D p) Bool` holds for each presence variable
  (`KR` gives `sat` of the image) and `Sg` factors through `bool_sub`
  (`bool_sub_agree`). After the substitution every entry of a lacked label is
  absent (`lacks_ok_bs`), whether its presence was a variable or `Bool`.
- *`bind_row_mid_complete`.* One `push_sort_r` on the row variables of the
  result, completed by `push_sort_r_complete` with the reach from `sat_reach_mut`
  (row part). `push_sort_r_new` records where a renamed variable goes (to itself
  or to a fresh atom below the new supply), which the later agreement needs.
- *`bind_row_core_complete`.* The tail is renamed to a fresh variable of the join
  of the two kinds. `bind_row_tail_ext` is `bind_row_tail_complete` with the
  extension spelled out (`sT` unchanged, the fresh variable gets `Sg q`, the old
  row variables keep their images), because the composite needs those equations.
- *`bind_row_fin_complete`.* One `push_sort` on the type variables of the
  fields, then `rsat_b` on the renamed row (`sat_ren_mut`, row part) and
  `lacks_ok` (preserved by a renaming of variables, `lacks_ok_vren`).

The field condition travels across the three renamings by `fld_pull`: a
substitution `u` that `S'` after `u` agrees with `S` on keeps `frld` (the
equations `apT S' (apT u X) = apT S X` come from `ap_agree`).

**Hypotheses of `bind_row_sorted_complete`.** The atoms of `R` are below the
supply, `R` is plain (`prf`), locally closed, and `frld` holds at the sort of
`r`'s kind (the #667 corner, as in `bind_prop_sorted_complete`). The two
occurs-check pairs of the 7.6f ruling (`bind_row_blocks_absent_tail` and the
nested occurrence behind an absent entry) are one hypothesis: `r` is not in
`frv_row R`. It also excludes an occurrence under a *present* entry, which no
unifier admits (`leijen_tail` for the tail; for a field, the `tsz_occ` argument
of the closed fragment); that size argument is not proved for rows with
variables, so the hypothesis is stronger than the ratified one by exactly those
cases, and statement A will need the lemma that discharges them. Adaptation:
the sort condition on the row variables of `R` (`finer (rk_sort (drk D q))
(rk_sort (drk D r))`) is not a hypothesis of the theorem. `push_sort_r`
establishes it (`push_sort_r_facts`), and it is a hypothesis only of
`bind_row_core_complete` and `bind_row_fin_complete`, which run after it.

**One more pair W refuses: `field_blocks_absent`.** `l0^p: Int` against
`l0^q: String` is unified by `p := Bool` and `q := Bool` (both rows are the empty
row), and `unify_rD` returns `None` for every fuel: it pairs the two entries,
unifies the presences, and then compares the field types. `row_cancel` says an
absent field's type carries no information, so this is the second disjunct of the
cancellation, and it is a fourth member of the option (b) family (the first three
are `side_blocks_absent`, `bind_row_blocks_absent_tail` and
`bind_prop_blocks_absent`). It is not run against the checker: reaching it needs
two presence variables of one label compared before a later constraint makes both
absent, and the corpus search of stage 7.6g found no program that makes one
absent after the comparison. DECISION NEEDED, same shape as the 7.6f ruling:
statement A takes a hypothesis that no two compared entries are absent under the
unifier with different field images, or W compares the field types only when the
presences are not both unresolved. Chosen here: the hypothesis (option (b)); no
change to W.

**What remains of 7.6** (as of 7.6h; stage 7.6i below supersedes it).

1. *`rewrite_row` for a whole second row.* `rewrite_row_var_complete` is the
   leaf at a row variable. The closed leaf (a row with no entry of the label
   gets presence `Bool`), the steps at an `Ext` and a `Maybe` entry, and the
   guard at the tail variable remain: surfacing the entry through the spine with
   `extract_req` and the swap lemmas, and carrying `S2` through the recursion
   (the first `S2` from `rewrite_row_var_complete`, the entries in front read
   back through it).
2. *Conversion at the environment in the induction.* The recursive calls of
   `unify_rD` run on `nfR D2` of the substituted rows, and the hypothesis at a
   call is `reqD D1` of the images, so the induction needs `nfR D1 (apR Sg (nfR D
   R)) = nfR D1 (apR Sg R)` (an entry `nfR D` drops is dropped by `nfR D1`
   after `Sg`, from `KR`). `bind_row_sorted_complete` takes plain `req`, which
   `reqD` does not give for a bare variable against a row; the induction states
   its entry hypothesis as plain `teq`/`req` (what a derivation has) and carries
   the normal form as an invariant.
3. *The induction (item 4).* `unify_complete_aux` for rows with variables and
   presence entries, with `(D', n', S2)` threaded: the atoms of both types and of
   the images of `Sg` below the supply, a measure that does not fall at an absent
   entry (`rsz` counts none, so a lexicographic measure with the entry count),
   `Stable` fuel, and the four arms of `unify_rD` (`bind_row` on either side, the
   rewrite). The leaves are `bind_prop_sorted_complete`, `bind_row_sorted_complete`
   and item 1.
4. *Groups outside `mu` (item 6).* The group arm of `unify_tD` hands the
   payload to the plain `unify_t`, so it needs the plain unifier's completeness
   beside the environment-reading one (the 7.6e adaptation).
5. *The occurrence under a present entry,* above, and the hypotheses of statement
   A: the four pairs, `fld`, and the presence variable at `Numeric`.

*As built (stage 7.6i, `GoatCompleteRewrite.v`, `core_corpus.rs`).* Item 1 of the
7.6h list is done and `field_blocks_absent` is triaged. The unifier induction
(items 3 and 4) is not started, and L2 is not closed.

**Triage: `field_blocks_absent` run as a goat program.** The pair is
`l0^p: Int` against `l0^q: String` with both presences unresolved when the two
entries are compared. Two spreads give the entries (`{...p, a: 1}` puts
`a ^ pres: Number` in the row of `p`), and `if true then p else q done` unifies
the two rows.

| program | checker | W |
|---|---|---|
| `program(p, q) do {...p, a: 1}; {...q, a: "x"}; if true then p else q done done` (statements on separate lines) | refuses: `type mismatch: expected Number, found String` at `q` | refuses (the field types differ) |
| the same with `a: 2` | accepts, `({a: Number \| t5}, {a: Number \| t5}) -> {a: Number \| t5}` | accepts |

The checker compares the field types of two fronts unconditionally: the `Maybe`
arm of `unify_row` (`checker/src/infer.rs`) calls `unify_presence`, then
`unify_ty` on the fields, then recurses. A later constraint cannot make the
presences absent before a comparison that has already run, and `peel` drops an
entry only when its presence is already absent when the row is read. So the
checker refuses every program that forms the pair, and the verdict is the
option (b) one: no program reaches the pair with the checker accepting, W is
unchanged, and statement A keeps a hypothesis excluding it. Both programs are in
`HANDWRITTEN` (50,161 programs compared, 0 mismatches).

*Update (2026-11-24, #667 step 3).* Both programs above now check in the checker
and in W when the field types clash: the `a: 1` against `a: "x"` program is
accepted, in either order of the spreads and either order against a statement
that settles the presence. W decides the two entries absent (`absent_clash`) when
the field types clash by shape and both rests lack the label, and its spread
declares the lack on its tail. `field_blocks_absent` is the pair W still unifies,
two variable field types; the hypothesis of statement A stays for it.

*Update (2026-11-24, #667 held equations).* W now holds the spread's equations,
re-holds them at each use of a scheme, and generalizes a `let` under a parameter's
row when the presences it holds end absent (`absent_req`, `V_let_own`); the
differential has no mismatch left on the held-equation corpus programs. What
stays open is the case where such a presence ends present and a variable the
equation does not mention needs two types, and a program mixing two such `let`s
whose presences end differently (`proofs/README.md`, "Held equations", step 5).

*Update (2026-12-02, #717 as built).* Both cases are closed in W. A `let` whose bound term
holds owned equations is generalized as if the presences were absent, as before; if the
body of that run leaves one of them present, or the run fails, the `let` is generalized
again after `dis` unifies all the bound term's equations as present, which pins exactly the
variables the equations join to the context. The choice is made per `let`
(`let_absent`, `let_present`, `keep_absent`, `pick_let`); the soundness and guard proofs
take each run on its own (`V_let_own`, `V_let_dis`), and completeness is unchanged
because a `let` holding no equation is the absent run alone. Two programs per gap, in both statement orders,
are in `HANDWRITTEN`; the differential compares them with the checker (0 mismatches).

*Update (2026-12-02, #717 unsettled presences, as built).* A presence nothing settles, still
open when the `let`'s body ends, no longer fails: the `let` takes the present run, which is
as general as the checker's scheme (the equation's field variable absorbs the value's type,
and the function's scheme re-holds the field at each use), and falls back to the absent run
when the present one fails, i.e. when two uses of the bound term disagree. `dis` decides the
held requirement `Bool` for that case once the owning context is closed (`decides_bool`).
The carried-equation design of README step 5 (a scheme with a held equation, `V` over a
context realized at the solution) was not built: the differential shows W and the checker
agree without it, and each run is proved alone (`pick_let`). `gm` and the second run of
`infer_closed_elab` are removed; `GoatAssumptions` is unchanged. What the differential does
not prove: that the present run is as general as the checker's carried scheme in every
program; the argument is that the equation's field variable occurs only in the entry (an
absent entry's field is no information), so unifying it early loses nothing.

**Item 1: `rewrite_row` on a whole second row (`GoatCompleteRewrite.v`).**
`rewrite_row_spec` quantifies over the row: if `Sg` respects the environments
(`KR D D1 Sg`), the atoms of `R` are below the supply, `Sg R` can present `l`
(`Surf l (apR Sg R)`) and `rewrite_row l av D R n = Some (P', T', R', s0, D0,
n1)`, then there is an `S2` with `KR D0 D1 S2`, `n <= n1`, `DOk D0 n1`, `Sg`
factoring through `s0` (`teq` on type atoms, `req` on row atoms below the
supply), and the invariant `req (apR Sg R) (l ^ S2 P' : S2 T' ; S2 R')`. The
caller reads presence, field and rest off the invariant with `row_cancel`
(`rewrite_row_front`). Design points:

- *The invariant, not a target.* Stating the result as an equation to a given
  `l ^ P0 : T0 ; R0` would need the entry surfaced through every skipped entry
  with `extract_req` and a swap lemma per constructor, and would break at a
  closed tail where `req_abs` drops absent entries. The invariant carries the
  entry in front at every step: the `Ext` and `Maybe` steps are `req_head` or
  `req_maybe` (the skipped entry's type converts by `ap_factor`) followed by
  `req_swap_em` or `req_swap_mm`; the found entry is `req_pre` or `req_refl`;
  the closed end is `req_abs`.
- *`Surf`.* `Surf l Q` (`Q` is `req` to some `l ^ P : T ; R0`) holds exactly when
  `raw l Q <> nil` or the tail is `row_Empty` (`Surf_iff`, from `req_nf`,
  `extract_req` and `rlacks_iff`), so an entry for another label passes it down
  (`Surf_ext`, `Surf_maybe`). Only the row-variable leaf uses it, to get the
  `req (sR Sg r) (l ^ P0 : T0 ; R0)` that `rewrite_row_var_complete` needs.
- *The guard is a separate fact.* `rewrite_row_spec` takes success as a
  hypothesis; `side_guard_passes` (7.6g) supplies it. `rewrite_row_complete`
  combines them for the call `unify_rD` makes: given `Sg` unifying `R1` and `R2`
  and a front entry of `R1` that `Sg` makes present, the rewrite of `R2` at
  `side_av R1` succeeds, presence and field of the rewritten entry equal `Sg`'s
  image of the front entry up to `teq` (the absent-pair alternative of
  `row_cancel` is contradicted by the present front), and the rests are `req`.
- *Field condition at the tail.* The one hypothesis beyond the unifier's: at the
  tail variable `r`, for each presentation `l ^ P1 : T1` of `Sg r`, if `r` does
  not lack `l` and `P1` is `Bool` then `T1` satisfies the sort of `r`. This is the
  `Hfield` corner of `rewrite_row_var_complete`, the same #667 shape as `fld`.
- `ap_cong_on`: substitutions that agree up to conversion on the atoms of a type
  give converted images (the factoring of a skipped entry's type; also what the
  induction's composite factoring needs).

**Item 2: the conversion at the environment.** The commutation the 7.6h list
asks for holds up to `req` and is already an instance of `teqD_ap_nf_mut`
(`nfR_ap_nfR`: `req (nfR D1 (apR Sg (nfR D R))) (nfR D1 (apR Sg R))`); the
induction states its hypothesis as `reqD D1` of the images and does not need
syntactic equality. What does not follow is the plain `req (sR Sg r) (apR Sg R)`
that `bind_row_sorted_complete` takes: `reqD D1` of a bare variable's image
against a row is `req` only after `nfR D1` on both sides, and `nfR D1 (sR Sg r)`
need not equal `sR Sg r`. Two ways to close it, neither done: state
`bind_row_sorted_complete` at `reqD D1` with its factoring conclusion at `reqD
D1` (the shape `FacD` has in the closed fragment), or replace `Sg` by a
substitution whose row images are `nfR D1` of `Sg`'s (`nfS` normalizes the type
images only) and show it still respects the environments.

**What remains of 7.6** (as of 7.6i; stage 7.6j below supersedes it).

1. *The induction.* `unify_tD`/`unify_rD` complete for mu-free types and rows
   with variables and presence entries, with `(D', n', S2)` threaded. Leaves,
   all proved: `bind_prop_sorted_complete`, `bind_row_sorted_complete` (modulo
   item 2 above), `rewrite_row_complete`, `row_cancel`, and
   `push_sort_complete`. To do: the invariant over the atoms (both types and the
   images of `Sg` below the supply, `old`), a measure that does not fall at an
   absent entry (`rsz` counts none, so a lexicographic measure with the entry
   count), `Stable` fuel (GoatCompleteFuel.v), and the four arms of `unify_rD`
   (`bind_row` on either side, `Empty` against `Maybe` by the swap, the
   rewrite). The arm after the rewrite recurses on the rests with `S2 ∘ s1 ∘ sp ∘
   s0` threaded, so each recursive call needs `KR`, the atoms and the entry
   hypothesis for the new substitution (`ap_factor` and `ap_agree`).
2. *Groups outside `mu`.* The group arm of `unify_tD` hands its payload to the
   plain `unify_t`, so it needs the plain unifier's completeness beside the
   environment-reading one (the 7.6e adaptation).
3. *The occurrence under a present entry.* `bind_row_sorted_complete` assumes
   `r` is not in `frv_row R`, stronger than the ratified hypothesis by the cases
   no unifier admits (`leijen_tail` for the tail; a field needs the `tsz_occ`
   size argument extended to rows with variables). Statement A needs the lemma
   that discharges them.

**Statement A's hypotheses, as they stand.**

- *The four absent-entry pairs (option (b), ratified).* A unifier `Sg` of the two
  rows never (i) makes the front entry of `R1` absent through a presence
  variable while the tails of `R1` and `R2` share a variable the guard then
  blocks (`side_blocks_absent`; the proved `side_guard_passes` assumes
  `teq (apT Sg P) Unit`); (ii) binds a row variable `r` to a row ending in `r`
  whose entries it makes absent (`bind_row_blocks_absent_tail`); (iii) binds a
  type variable to a record holding the variable behind an entry it makes absent
  (`bind_prop_blocks_absent`); (iv) unifies two entries of one label that it makes
  absent with different field images (`field_blocks_absent`, triaged above; since
  2026-11-24 W finds the pair when the field types clash, `field_clash_absent`, and
  the hypothesis is needed only for two variable field types).
- *`fld`/`frld`* at `bind_prop`, `bind_row` and the tail of `rewrite_row` (the
  field of an entry `Sg` makes absent satisfies the sort of the variable; #667).
- *The presence variable at `Numeric`* (`fld`'s second half): `push_sort` renames
  it to a variable of the sort, whose image `Unit` does not satisfy `Numeric`.
- *The occurs-under-present condition* (stage 7.6j): every occurrence of the
  bound variable in the type or row is under a present entry (`po`, `pos` in
  `GoatCompleteOcc.v`). This is the ratified exclusion of the pairs (ii) and
  (iii) above, stated as a hypothesis on `Sg`; the size lemma turns it into the
  occurs check passing. An occurrence in a presence position does not count (the
  sizes do not read a presence), so a variable bound to a type holding it only as
  the presence of one of its own entries is excluded too.
- *Plainness:* the types and rows are mu-free and group-free (`pf`/`prf`),
  locally closed, with every atom below the supply.

*As built (stage 7.6j, `GoatCompleteOcc.v`, `GoatCompleteUnifyPlain.v`,
`GoatCompleteRf.v`).* The row induction (items 1 and 3 of the list above) is not
done and L2 is not closed. What is done is the restatement at the environment,
the size lemma, plain completeness on the closed fragment, and the induction on
the record-free fragment, which carries the threading the row arms will reuse.

**Restatement at the environment.** `bind_row_sorted_complete` takes
`reqD DT (sR Sg r) (apR Sg R)` and concludes `reqD DT (sR Sg q) (apR S2 (sR s q))`
for the old row variables (the type atoms stay plain `teq`, which implies
`teqD`). `bind_prop_sorted_complete` takes and concludes `teqD`, because the
record arm of the induction calls it on a field of a row that `unify_rD` has
normalized, where `teqD` is what the hypothesis is. `rsat_reqD`, `rkok_reqD` and
`sat_teqD` carry a sort and a kind across the conversion (`nfR`/`nfT` only drop
absent entries, which no sort reads). `bind_prop_sorted_complete` also concludes
`n <= n'` and `DOk D' n'`, which the next call needs and the old conclusion left
to `bind_prop_sound`.

**The occurs-under-present size lemma (`GoatCompleteOcc.v`).** `po S vt vr T`:
a type variable satisfying `vt`, or a row variable satisfying `vr`, occurs in `T`
with every entry above it present under `S` (its presence image is not `Bool`);
`pos` is the same through at least one present entry. `po_size` and `pos_size`
bound `rsz`/`tsz` of the image below by the size of the variable's image, and
`nf_sz` says `nfT`/`nfR` leave `tsz`/`rsz` alone, so `bind_row_occ` and
`bind_prop_occ` conclude `r notin frv_row R` and `a notin ftv_typ T` from the
unifier (`reqD`/`teqD`) and the occurrence hypothesis. `bind_row_pres_complete`
and `bind_prop_pres_complete` are the two theorems with the hypothesis in place
of the stronger one. The lemma needs the entry to be present: `Maybe l p T (Var r)`
with `p := Bool` is the blocked pair (ii), and `pos` is false of it.

**Plain completeness on the closed fragment (`GoatCompleteUnifyPlain.v`).**
`unify_t_complete` and `unify_r_complete`: the same fragment (`cp`, `crow`) and
substitutions (`Res`) as `unify_complete_aux`, with `drop_abs` for `nfR D` and
plain `teq`/`req` hypotheses. It is a copy of the induction with the function
names changed (about 170 lines): the arms differ only in the row normalization,
which is the identity on a closed row of fields. The group arm of `unify_tD` needs
it for the payload, but does not follow from it alone: the `nfS` reduction of
`unify_tD_complete` (the induction runs for `nfS D1 S`) does not give the payload
call its plain hypothesis (`nfT` does not go inside a group, so `apT (nfS D1 S)
(Grp w A)` is not `apT S (Grp w A)`). The induction has to carry `S` for the
payload calls and `nfS D1 S` for the rest, or state the group case at `S`.

**The induction on record-free types (`GoatCompleteRf.v`).**
`unify_tD_rf_complete`: for types of base types, variables and arrows (`rf`), a
substitution `Sg` with `KR D DT Sg` and `teqD DT (Sg T1) (Sg T2)`, `DOk D n` and
every atom below the supply, `unify_tD` succeeds from some fuel on with `(s, D',
n')`, and an `S2` with `Sem`: `KR D' DT S2`, `DOk D' n'`, `SI n n' s` (the supply
grows, the images of the old variables are record-free over atoms below `n'`, no
row variable moves), `teqD DT (Sg x) (S2 (s x))` for the old `x`, and `S2` agrees
with `Sg` on the old row variables. Neither the occurs check nor the field
condition is a hypothesis: with no entry in a type every occurrence is present
(`rf_po`) and no field is absent. The measure is `tsz (apT Sg T1)`; the arrow case
runs the second call at `(D1, n1, S2)` on `apT s1 B`, with the hypothesis from the
factoring (`ap_factor_rf`) and the atoms and plainness from `SI`
(`SI_comp` composes two steps). `bind_prop_SI` proves `SI` for `bind_prop` (with
`push_sort_new`: a renamed type variable goes to itself or to an atom below the
new supply). Not stated for `unify_t`: the arms are the same, and the copy is
the same size as the one above.

**What remains of 7.6** (as of 7.6j; stage 7.6k below supersedes it).

1. *The row arms of the induction.* Add records to the induction above: the
   fragment gains rows with variables and presence entries, `SI` gains the row
   images (record and row-variable atoms below the supply, plain and locally
   closed rows), and `Sem` is stated at `reqD` for rows. The four arms of
   `unify_rD` call leaves that are proved: `bind_row_pres_complete` (either
   side), `rewrite_row_complete` and `row_cancel` for the rewrite, with `S2 ∘ s1 ∘
   sp ∘ s0` threaded. The measure is lexicographic: `rsz` counts no absent entry,
   so the entry count breaks the tie at one. The fuel is `Stable`. The
   hypotheses on `Sg` are the ones listed above, quantified as predicates on the
   substitution at each leaf (`po`/`pos` for the occurs checks, `fld`/`frld` for
   the field condition); they have to be carried to the recursive calls with the
   new substitution `S2`, by `fld_pull` and an analogue for `po` that has not
   been written.
2. *Groups outside `mu`.* `unify_t_complete` exists for the closed fragment; the
   group arm of `unify_tD` needs the induction to carry `S` beside `nfS D1 S`
   (above), and the plain induction for rows with variables is a second copy of
   item 1.
3. *`unify_t` on the record-free fragment,* the copy of `GoatCompleteRf.v`.

*As built (stage 7.6k, `GoatCompleteRfRows.v`).* Items 1 and 3 of the 7.6j
list are done for a restricted hypothesis set; the full set is open. DECISION
NEEDED, below.

**What is proved.** `unify_tD_complete_full` and `unify_rD_complete_full`: for
mu-free, group-free types and rows (`pf`/`prf`: base types, variables, arrows,
records of plain fields, presence entries and row variables) with every atom
below the supply (`atT`/`atR`), a substitution `Sg` that unifies the two at
plain `teq`/`req`, a trivial environment (`Dtriv`) and `DOk D n`, the unifier
succeeds from some fuel on (`Stable`) and `Pkg Sg n s D' n' S2` holds. Every arm
of `unify_tD` and `unify_rD` is in the induction: the variable and scalar
leaves, `bind_prop`, the record arm, `bind_row` on either side, and the rewrite
with `S2 ∘ s1 ∘ sp ∘ s0` threaded (`rw_arm`). The `Empty`/`Maybe` swap and a
row that is empty against one with an entry are contradictions (`rsz`).

**The two restrictions.**

- *Every entry is present* (`ps`/`psr`). A `Maybe l P T R` entry satisfies `Sg P
  = Unit`; a plain field is present. With every entry present, the four absent
  pairs of the 7.6f ruling cannot arise, the guard never binds, the field
  condition's absent half is vacuous, `nfR` is the identity on every row in play
  (`ps_nf`), `po`/`pos` follow from the entries (`ps_po`, `ps_pos_row`; a
  variable that `Sg` sends to `Unit` is excluded, which the unifier equation
  does: `Unit` is not an arrow or a record), and the measure needs no entry
  count: `rsz` falls by the front entry. The lexicographic measure of the 7.6j
  list is not needed here; it is needed for absent entries.
- *A trivial environment* (`Dtriv`: every type variable has sort `Any`, every row
  variable the kind `rk_any`). No sort is pushed, so `bind_prop` is
  `sbT a T` (`bind_prop_any`), `bind_row` renames only the tail of its row
  (`bind_row_triv_none`, `bind_row_triv_some`), every substitution respects the
  environment (`KR_triv`), and the field condition at a sort is `sat_any`. The
  closed fragment's `unify_tD_complete` makes the same assumption for records
  (`b = true -> forall c, D c = k_Any`). The sorted leaves
  (`bind_row_pres_complete`, `bind_prop_pres_complete`) are not used; only
  `rewrite_row_complete` is, at the trivial environment.

**What carries the hypotheses.** `Pkg Sg n s D' n' S2` is one step's promise: the
supply grows, `DOk` and `Dtriv` hold at the result, the images `s x` of the old
type atoms and `s q` of the old row atoms are in the fragment over atoms below
`n'` with every entry present under `S2`, and `Sg` factors through `s` by `S2`
at plain `teq`/`req`. `Pkg_comp` composes two steps; `pkg_ap_T`/`pkg_ap_R` carry
a type or row of the fragment through a step (`pf_ap`, `atT_ap`, and `ps_pull`,
the analogue of `fld_pull` for the presence hypothesis); `pkg_fac_T`/`pkg_fac_R`
factor `Sg` through it. Plain `teq`/`req` is enough because `Sg`'s images are
never normalized: with every entry present, `nfR` does nothing to the rows the
calls pass, and the plain `rewrite_row_complete` takes a plain `req`, so item 2
of the 7.6i list (the conversion at the environment) does not arise here.
`Pkg_sem` reads a step at `KR`, `teqD`, `reqD`.

**Leaves.** `pkg_bind_prop`, `pkg_bind_row` (tail renamed to `ea n`; `S2` is `Sg`
with `ea n` sent to the old tail's image), and `pkg_rewrite` (`rw_shape`: the type
variables are untouched, and the row variable is bound to an entry of three fresh
variables or nothing; `rw_facts`: the presence, field and rest it returns are in
the fragment, with every entry present under `S2`). `unify_rD_rw` unfolds the
arm.

**What remains of 7.6** (as of 7.6k; stage 7.6l below supersedes it).

1. *Absent entries.* The hypothesis `ps` is the strong side of the ratified
   list. Dropping it brings back (i) to (iv) of the 7.6f ruling as predicates on
   `Sg` at each leaf, the lexicographic measure (an absent entry has size 0;
   `rewrite_row_front`'s absent-pair alternative), the `Empty`/`Maybe` swap arm,
   and `fld_pull`/an occurs analogue to carry them to the recursive calls with
   `S2`. The conversion question of the 7.6i item 2 returns with it: an image of
   `Sg` may then hold an absent entry, so `reqD` is not `req`.
2. *Sorts.* `Dtriv` is the assumption to drop. `bind_prop_sorted_complete`,
   `bind_row_pres_complete` and `rewrite_row_complete` are proved for sorted
   environments, but `Pkg` then needs the fresh variables of `push_sort`
   (`SI` of the 7.6j induction: `bind_prop_SI`, `push_sort_new`) and the
   presence variable at `Numeric` (`fld`'s second half) as a hypothesis carried
   through the steps.
3. *Groups outside `mu`.* The group arm of `unify_tD` hands its payload to the
   plain `unify_t`; the induction needs the plain unifier beside it (the 7.6e
   adaptation) and `S` beside `nfS D1 S`. Not started.
4. *`unify_t` on the fragment,* the copy of this induction for the plain unifier.

DECISION NEEDED: the hypothesis set of `unify_tD_complete_full` is stronger than
the ratified list (every entry present, trivial environment). Options: (a) accept
it as the stage-7.6k result and take absent entries and sorts as separate stages
(chosen: each is a self-contained extension of `Pkg` and the arms, and the
present, trivial case is the one L3's core constructs (variables, application,
`let`, projection) reach first); (b) hold the stage until the ratified list is
covered. The shape of statement A's hypothesis for L3 is the open point: `ps`
and `Dtriv` are properties of `Sg` and the environment at the call, so L3 has to
show them of the substitution it builds, which fails for a program with a numeric
literal or operator in scope (a `Numeric` sort) and for one that restricts a
record.

*As built (stage 7.6l, `GoatCompleteRfRows.v`, `GoatCompleteRewrite.v`,
`GoatCompleteBind.v`, `GoatCompleteBindRow.v`).* The trivial environment is gone
and the plain unifier runs beside the one W calls. Groups are not done.

**What is proved.** `unify_tD_complete_full` and `unify_rD_complete_full` take
`KR D DT Sg` (the sort of each variable's image, the kind of each row variable's
image, the labels it lacks) and `Dsrt D Sg` in place of `Dtriv D`, and `Pkg`
promises `Dsrt D' S2` and `KR D' DT S2` at the environment the step returns. A
type variable may have any of the four sorts. `Dsrt` is two conditions: `Drow D`
(every row variable's sort is `Any` or `Eq`) and `NN D Sg` (`Sg` sends no
`Numeric` variable to a record). The same theorems conclude that the plain
unifier (`unify_t`, `unify_r`) succeeds with the same result at the same fuel
(one `Stable` of a conjunction), which is the prerequisite for the group arm:
`unify_t` reads rows through `drop_abs`, `drop_abs_ps` says it is the identity on
a row whose entries are all present, and each leaf (`stable2_*`) is stated for
both.

**Leaves.**

- *`bind_prop`, `bind_row`: the fresh variables of `push_sort`.* `RenN n n' r`:
  `r` sends each atom below `n` to itself or to a fresh atom in `[n, n')`, types
  and rows alike; `RenN_comp` composes two, `RenN_push`, `RenN_push_r` and
  `RenN_tail` are the three stages. `bind_prop_unfold`, `bind_row_unfold`,
  `bind_row_core_unfold` and `bind_row_fin_unfold` read the stages off a successful
  call, `pkg_close_T` and `pkg_close_R` close the last one (the images of the old
  atoms are renamings except the bound atom, whose image is the renamed type or
  row, in the fragment with every entry present by `ren_ap_T`/`ren_ap_R`/`ren_ps_T`/
  `ren_ps_R`). Existence comes from `bind_prop_sorted_complete` and
  `bind_row_sorted_complete`, which now take a Boolean choosing the conversion of
  their hypothesis and factoring (`teqX`, `reqX`: `true` is the old statement at
  `teqD`/`reqD`, `false` is plain `teq`/`req`); the plain form is what `Pkg`
  needs, because an image of `Sg` may hold an absent entry that `reqD` would
  normalize away.
- *`bind_prop` at `Any` and `Eq`* (`pkg_bind_prop_ae`): the field condition is
  `ps_fld` (every presence is `Unit`, which satisfies both sorts). A variable of
  sort `Numeric` is never renamed at these sorts (`push_sort_keeps`, `finer_b
  Numeric Any = finer_b Numeric Eq = true`), and `push_sort_sorts` says a pushed
  sort is only ever the pushed one, so `NN` passes to `S2`.
- *`bind_prop` at `Numeric` and `Literal`* (`pkg_bind_prop_nl`): the type is `Int`
  or `Float`. An arrow satisfies neither sort, a record satisfies no `Literal`, and
  a record bound to a `Numeric` variable is excluded by `NN`; the other scalars
  fail `sat`. A scalar has no variable, so no sort is pushed and the step is
  `bind_prop_scalar`.
- *`bind_row`* (`pkg_bind_row`): the sort is `Any` or `Eq` (`Drow`), so the field
  condition is `ps_fld` again, `ps_lacks` makes the lacks check and the
  presence-to-`Bool` step vacuous (an entry of a label the kind lacks cannot be
  present), and the joined kind of the renamed tail has a sort `Drow` allows
  (`Drow_join`).
- *`rewrite_row`* (`pkg_rewrite`): `rewrite_row_complete` no longer takes the
  field condition at the tail (`Hfield`). `rewrite_row_spec` takes `SurfP`, a row
  that presents the label with a presence that is not `Bool`, and two presentations
  of one label agree on a present one (`row_cancel`), so the walk never reaches the
  absent presentation whose field the sort of the row variable does not constrain.
  The hypothesis was unsatisfiable at a sort other than `Any` (take the absent
  presentation `l ^ Bool : T1` with `T1` unfit, which `req_abs` makes a
  presentation of any row), so no program with a sorted row variable at the tail
  could have met it. The three shapes of `rewrite_row` (`rw_shape`): the closed
  end and the lacking-label case give presence `Bool`, which the present front
  entry contradicts; the row-variable case binds one row variable to an entry of
  three fresh variables.

**The Numeric presence hypothesis, as carried.** `fld`'s second half asks `sat DT
k (Sg P) = sat DT k Unit` for each presence variable `P` of a type bound at sort
`k`, which holds exactly for `Any` and `Eq`. `bind_prop` at `Numeric` renames a
presence variable to a `Numeric` one, the extension `S2` has to send that
variable to `Unit`, and `Unit` does not satisfy `Numeric`, so no `S2` respects
the new environment. The hypothesis `NN` is stronger than that corner: it excludes every record
bound to a `Numeric` variable, with presences or not (`{x: 1} + {x: 2}`), and
`Drow` excludes `Numeric` and `Literal` rows. The programs it covers are the ones
whose numerals and operators meet scalars, which is what L3's core constructs
(variable, application, `let`, projection, numerals, comparison) build.
DECISION NEEDED: `NN` and `Drow` are sufficient but not necessary. Options: (a)
accept them as the stage-7.6l result (chosen: they are conditions on `Sg` and the
environment that L3 can read off the typing derivation, and the corner they leave
is the numeric record); (b) state the weaker condition (a `Numeric` or `Literal`
variable is not bound to a type with a presence variable), which needs the
extension `S2` to agree with `Sg` on the old atoms through every leaf, and `NN`
over the atoms of the types in play rather than over the environment.

**What remains of 7.6** (as of 7.6l; stage 7.6m below supersedes it).

1. *Absent entries (waits on #667).* The hypothesis `ps` is the strong side of
   the ratified list. Dropping it brings back (i) to (iv) of the 7.6f ruling as
   predicates on `Sg` at each leaf, the lexicographic measure (an absent entry has
   size 0; `rewrite_row_front`'s absent-pair alternative), the `Empty`/`Maybe`
   swap arm, and `fld_pull`/an occurs analogue to carry them to the recursive
   calls with `S2`; the field condition's first half (`apT S P = Bool -> sat DT k
   (apT S T)`) is vacuous under `ps` and returns with them, and so does `Hfield`
   at a presentation `Sg` makes absent. The conversion question of the 7.6i item
   2 returns too: an image of `Sg` may hold an absent entry, so `reqD` is not
   `req`, and the plain forms of the leaves (`teqX false`, `reqX false`) have to
   give way to `reqD` ones or `Sg` has to be replaced by its normalization. A
   principal-verdicts change in #667 changes how W treats an absent presence, so
   none of this is started.
2. *Groups outside `mu`.* The group arm of `unify_tD` hands its payload to
   `unify_t`, which now succeeds beside it on the fragment, so the call has its
   completeness. What blocks adding `typ_Grp w A` to the fragment is not the
   unifier: `pf` (`GoatCompleteBind.v`) excludes `typ_Grp`, and the sorted leaves
   (`sat_ren_mut`, `sat_reach_mut`, `fld`, `lcb_ap_var`, `ftv_ren`) are stated
   for `pf`, so `bind_prop` of a variable to a type with a group inside has no
   completeness lemma; `po` is `False` at `typ_Grp` and `tsz` is 1, so the occurs
   check cannot be derived for a variable inside a payload, and the measure of
   the induction does not fall from a group to its payload. The extension is
   `pf`/`sat`/`po`/`tsz` for groups (the 7.6e closed fragment has `cp` for
   them), then `ps` and `atT` on a payload and the `nfT` identity on a group
   (`nfT` does not enter one, so `S` is carried as it is, with no `nfS D1 S`).
3. *Statement A's hypotheses, as they stand after 7.6l.* Carried through the
   induction and proved of every step: the occurs-under-present condition (7.6j,
   `ps_po`, `ps_pos_row`), the sorts (`KR`), `Drow` and `NN` (the numeric
   hypothesis above), and the presence variable at `Numeric` (`NN` and `Drow`
   together). Dropped: `Hfield` at the tail of `rewrite_row` (for a present front
   entry). Waiting on #667, because each concerns an entry `Sg` makes absent: the
   four pairs of the 7.6f ruling, `fld` at an absent entry, and `Hfield` at an
   absent presentation.

*As built (stage 7.6m, `GoatCompleteBind.v`, `GoatCompleteBindRow.v`,
`GoatCompleteRows.v`, `GoatCompleteOcc.v`, `GoatCompleteRfRows.v`).* Tag groups
outside `mu` are in the fragment. `unify_tD_complete_full` and
`unify_rD_complete_full` keep their statements; `pf` now admits `typ_Grp w A`.

**What is proved.**

- *The fragment.* `pf (typ_Grp w A)` is `pf A /\ spn w 0 A`. `spn w j A` says the
  payload spells the group's parameters: arrows ending in `Unit`, and slot `j`
  (code `6 + j`) is used by some tag of `gtags w`. `spn_ap` keeps the shape under
  a substitution. `ps S (typ_Grp w A)` is `ps S A`; `atT` needs nothing (the free
  variables of a group are those of its payload); `fld D1 S k (typ_Grp w A)` is
  `fld D1 S k A`.
- *The sort at a group.* `sat D k (typ_Grp w A)` is `True` at `Any`, `spine_sat` at
  `Eq`, `False` at `Numeric` and `Literal`. `spine_sat` asks a component to be `Eq`
  only for a slot some tag uses, and `spn` makes every slot used, so it is the
  conjunction of `sat D Eq` on the components. `sat_ren_mut` and `sat_reach_mut`
  are derived from `sat_ren_aux` and `sat_reach_aux`, whose motive for a type is a
  pair: the original statement, and (at `k = k_Eq`) the same statement for
  `spine_sat D w j` of a payload, proved by induction down the arrows. The group
  case of each is that second half at `j = 0`. The renaming and the reach lemmas
  then serve `bind_prop` of a variable to a type with a group inside
  (`bind_prop_sorted_complete` is unchanged). `lcb_ap_var`, `ftv_ren`, `nf_sz` and
  `ps_nf` needed no group case: they are stated for every type, and `nfT` does not
  enter a group (`nfT D (typ_Grp w A) = typ_Grp w A`), so `S` is carried at a group
  as it is, with no `nfS D1 S`.
- *The measure and the occurs check.* `tsz (typ_Grp w A)` is `S (tsz A)`, so it
  falls from a group to its payload, and `po S vt vr (typ_Grp w A)` is `po S vt vr
  A`, so `po_size` and `bind_prop_occ` reach a variable inside a payload (a
  variable bound to a group that contains it has a strictly larger image).
  `ps_po`, `ps_pos` and `ps_fld` follow the payload; `pf_ap`, `pf_lcb`, `ps_pull`
  and `fld_pull` carry a group through a step.
- *The arm.* The group arm of `unify_tD` and of `unify_t` both call `unify_t` on
  the payloads when the declarations agree. `teq_Grp_inv` gives the declaration
  (`w' = w`) and `teq` of the images of the payloads, the measure falls, and the
  induction hypothesis on the payloads at the same `Sg` returns the plain-unifier
  success it needs (the second conjunct of the induction's `Stable`); the arm
  concludes both unifiers from it, with its `Pkg`. `pkg_bind_prop_nl` has a group
  case (a group satisfies no `Numeric` or `Literal` sort). `pf_group_param` is a
  concrete member of the fragment.

DECISION NEEDED: `spn` requires every slot of a group's payload to be used by a
tag. `bind_prop` pushes the sort of the variable it binds onto every free
variable of the type (`push_sort` over `ftv_typ T`), unused slots included, while
`spine_sat` asks `Eq` only of used slots. A variable `a` of sort `Eq` bound to
`typ_Grp w (b -> Unit)` with slot 0 unused is then bound with `b` renamed to a
fresh variable of sort `Eq`; a substitution `Sg` that sends `b` to a function
satisfies `sat D1 Eq (Sg a)` and unifies, but no extension `S2` respects the new
environment, so the unifier is not complete for it. That is a gap between W and the
declarative rule, not a limit of the proof. Options: (a) accept `spn` as the
stage-7.6m result (chosen: it covers every group whose parameters all appear in a
tag, which is what lists and the tag examples are, and it states the corner); (b)
have `push_sort` skip unused slots, a checker change (and a change to
`infer.rs`, which this plan does not touch) that the owner would have to decide;
(c) declare that a group declaration cannot have an unused parameter, if the
checker already enforces it (not checked here), which would make `spn` a lemma.

**What remains of 7.6.**

1. *Absent entries (waits on #667).* Unchanged from 7.6l: dropping `ps` brings back
   (i) to (iv) of the 7.6f ruling as predicates on `Sg` at each leaf, the
   lexicographic measure, the `Empty`/`Maybe` swap arm, `fld_pull` and an occurs
   analogue with `S2`, the field condition's absent half and `Hfield` at an
   absent presentation, and the conversion of the 7.6i item 2 (`reqD` against
   `req`). A principal-verdicts change in #667 changes how W treats an absent
   presence, so none of it is started.

Nothing else is left of the unifier's completeness. Stage 7.6 can be called done
modulo #667: the groups outside `mu` of the 7.6l list are in, the sorted
environments are in, and the plain unifier runs beside the one W calls. The
hypotheses L3 has to meet are the ones carried through the induction and proved of
every step, none of them open: every entry present (`ps`), `KR`, `Drow` and `NN`
(DECISION NEEDED of 7.6l), and `spn` on each group (DECISION NEEDED above).
`unify_coD` needs no copy: `unify_coD_stable` turns a `unify_tD` success into a
coercion-free `unify_coD` one.

**L3, W's cases.** One lemma per construct, each mechanical once L0 to L2 exist
(the soundness proof has the same case list):

| Construct | Cases | Note |
| --- | --- | --- |
| variable, numeral, `Float`, string, `unit`, booleans | 6 | `T_Num` and the instance `S1 a := Int` or `Float` use `kres` |
| `program`, call | 2 | `T_Abs` opens with a fresh name; closing reverses with `cl` (`GoatClose.v`) |
| `let`, `letrec` | 3 | `gen_mono`; `T_LetMono`; the group case sums the unification sequence of `unify_grp` |
| `if`, operators, `float(e)`, comparison | 4 | `bin_sig` and `generic_sort` (the bin rule picks the principal sort) |
| record, projection, spread, restrict | 4 | rows, presence, `rm` |
| tag, `match`, default arm, list | 3 | `typ_Grp w (spine Ts)`; arm bodies in a context with the payload |

*As built (stage 7.7, `GoatCompleteCore.v`, `GoatCompleteSpn.v`).* L3 is proved for
the constructs whose types are base types, variables and arrows: variables,
numerals, `Float`, string, `unit` and boolean constants, `program`, a call, `if`,
the arithmetic operators, `/`, a comparison, `float(e)` and a `let` whose binding
is not a value. `let` of a value and `letrec` are not proved (below), nor are the
record and tag constructs (stage 7.8).

**Statement.** `infer_complete_core`: from `ctyping Dd Gd e T1`, a state
`(D, G, n)` with `DOk D n`, a substitution `Sg` with `KR D Dd Sg`, `GOk n G` (every
binding of `G` is a record-free type over atoms below `n`) and `CI Dd Sg Gd G` (at
each name, the derivation's type is `teqD Dd` to `Sg` of the algorithm's), the run
of `infer` succeeds from some fuel on (`Stable`) at some `(s, D', T, n', e')`, and
`Sem Dd Sg n s D' n' S2` holds (the 7.6j step: `KR D' Dd S2`, `DOk D' n'`, the
images of the old atoms are record-free over atoms below `n'`, `Sg` factors
through `s` at `teqD Dd`), `T` is record-free over atoms below `n'`,
`teqD Dd (apT S2 T) T1`, and `is_gen_value e' = is_gen_value e`.
`infer_complete_core_closed` is the closed case (`G = nil`, `Sg = sid`) with
`erase e' = e` from `infer_closed_sound`. `core_identity` and `core_comparison` run
it on two programs.

Adaptations, each a change from the sketch above.

1. **The unifier's hypotheses are gone, not met.** The core's types are
   record-free, so each unification is `unify_tD_rf_complete` (7.6j), whose only
   hypotheses are the sorts (`KR`) and the atoms. The hypotheses of
   `unify_tD_complete_full` that L3 was to meet (`ps`, `Dsrt`/`NN`, `Drow`, `spn`)
   do not arise: a numeric variable bound to a record is an `Sg` the induction
   never asks about, because the algorithm's types hold no record. They return with
   the record constructs of 7.8.
2. **`ctyping`, a copy of `typing` for these constructs.** It differs in three
   places. A binder's premise holds at every name fresh for the context and the
   term, because the algorithm opens a binder at the one name `fresh_var` picked and
   the induction hypothesis is about the derivation it was given; `typing`'s
   cofinite premise gives that name only after renaming, and the renaming lemma
   (`typing_rename_var`) is not an induction hypothesis. The context's bindings are
   monomorphic (`C_Var` asks for `sch_mono`). And `sig_quot_rec`, the division of two
   records, is absent: the algorithm unifies the operands of `/` with `Float`, so
   `{x: 1.0} / {x: 2.0}` has a derivation and no run (the corpus skips it as
   "arithmetic on non-primitive operands"). `ctyping_typing` embeds it in `typing`;
   the converse (a `typing` derivation of a core term is a `ctyping` one, by renaming
   the binders, when it does not use `sig_quot_rec`) is the first step of 7.9.
   Stage 7.7b below settles why `sig_quot_rec` stays out.
3. **`teqD`, not `teq`.** The conclusion is `teqD Dd (apT S2 T) T1`, the
   conversion `T_ConvD` uses, because the derivation may reach a type through
   conversion at its environment.
4. **The context relation is `CI`, not `ctx_le`.** `ctx_le`/`sch_le` compare
   schemes by their instances, and an instance of `apS Sg sc` substitutes
   `Sg`'s images under the scheme's binders (`apS` captures). `OkS Sg` rules that
   out (its images are over even atoms), but the derivation's types may hold any
   atom, and the substitutions the unifier's completeness returns carry no such
   fact. With monomorphic bindings there is nothing to capture, and the relation is
   `teqD` of one type.

**`spn` is a lemma (`GoatCompleteSpn.v`).** The ratification of 7.6m (option (c)):
goat has no syntax for an unused group parameter, so `spn` holds for every declared
group. `type_slots_facts`/`cases_slots_facts` show a declaration numbers its `_`
slots `6 .. 6 + m - 1` in order, each in some tag, and `nparams` counts `m`;
`declared_gwf` says every group `decl_entries` reads out has that property
(`gwf`: each `i < nparams w` is used by some tag), and `spn_declared` concludes
`spn w 0 (spine Ts)` for `Ts` of length `nparams w`, which is the spine W builds
(`fresh_tys`). The group constructs of 7.8 use it; nothing in 7.7 does.

**What remains of 7.7** (as of 7.7; stage 7.7c below supersedes it).

1. *`let` of a value and `letrec`.* Both generalize, so the algorithm's context
   holds schemes (`gen_ren`) and the induction compares them with the derivation's
   (`gen`) by `gen_mono_let`. Its hypotheses are the ones the core did not need.
   `OkS S2` (images of even atoms are over even atoms) cannot be had from the
   unifier's step and fails for a derivation whose types hold an odd atom;
   `kres` into the environment the derivation's first premise lives in
   (`extr (ext D V k) ..`) needs `Sg`'s images to avoid the atoms `V` the premise
   re-sorts, which a derivation need not satisfy (its generalized atoms are its own
   choice); and `frozen` is the context relation read through `ctx_le`.
   DECISION NEEDED: how to discharge the first two. Options: (a) rename the
   derivation's atoms to fresh even ones before the induction, a lemma about
   `typing` (substitution of atoms, `typing_tsubst_gen_mut` is the closest) that
   the induction then uses once at the top; (b) carry both as hypotheses of the
   theorem and prove them of the closed case, where the derivation's atoms are the
   program type's alone; (c) state completeness up to a choice of derivation (the
   classical form: some derivation of the same term, with fresh generalized atoms,
   is the instance). (a) is the smallest and keeps the statement. Not started.
2. *The conversion from `typing`* (above, adaptation 2).
3. *Records, spread, restrict, tags, `match`, methods* (7.8), with the
   hypotheses of 7.6 (`ps`, `Dsrt`, `spn`, absent entries waiting on #667).

*As built (stage 7.7b, `GoatInfer.v`, `GoatInferW.v`, `GoatInferSound.v`,
`GoatInferGuard.v`, `GoatCompleteCore.v`).* Stage 7.7b triaged record `/` and
fixed W; the `let` of a value, `letrec` and the conversion are not started.

**Record `/` (`sig_quot_rec`), triaged against the checker.** Ratification of
7.7 ruled: where the checker accepts, W must; where it refuses, tighten the
calculus. `infer.rs` (`type_division`) is neither one nor the other, because its
rule reads the operands' types as they stand when it reaches the operator:

| Program | Checker |
| --- | --- |
| `{x: 1.0, y: 2.0} / {x: 3.0, y: 4.0}` and with `Int` fields | accepts, `{x: Number, y: Number}` |
| a name bound to a record, `a / b` | accepts |
| `f = program(a) do a / {x: 1.0} done`, `f({x: 1.0})`, and with the record on the left | accepts (a record on either side fixes the shape) |
| `{x: 1.0} / 2.0`, `2.0 / {x: 2.0}`, `{x: 1.0} / {y: 2.0}`, `{x: 1.0, y: 2.0} / {x: 3.0}` | refuses |
| `f = program(a) do a / a done`, `f({x: 1.0})` and `f = program(a, b) do a / b done` at records | refuses: no operand is a record at the operator, so `/` fixes `Float` |

So there are two answers. *The record cases the checker accepts: W was
incomplete, and is fixed.* `quot_ty T1 T2` (`GoatInfer.v`) is the type `/` works
at: the record of the same labels at `Float` when the left operand (or, failing
that, the right) is a closed record, and `Float` otherwise. W unifies both
operands with it and returns it; the unifier's coercions turn an `Int` field into
a `Float` one, as the checker widens. `infer_sound` derives it with
`sig_quot_rec` (`quot_ty_facts`: the type is closed under substitution, even and
a `Float` record; `quot_ty_mg` in `GoatInferGuard.v` for the guard invariant). The
corpus reader no longer skips `/` on record operands (it still skips `+ - * // %`
on them), writes no `float(e)` around them, and `HANDWRITTEN` holds the programs
of the table.

*The function cases the checker refuses stay a gap between calculus and checker.*
`program(a) do a / a done` applied to a record has a `typing` derivation (the
parameter at a record type, `sig_quot_rec`) and no checker run, which reads `a`
as a variable at the operator and fixes `Float`. No declarative rule can say "the
operand's head is known here": which names are known depends on the order the
checker walks the term. Tightening `sig_quot_rec` therefore cannot make the
calculus equal the checker. Soundness does not need it (W infers less than the
calculus derives), and the core's L3 is unaffected (`ctyping` has no
`sig_quot_rec`, and `quot_ty_rf` shows that for record-free operand types
`quot_ty` is `Float`, so the division case of `infer_complete_core` changes by one
rewrite). It returns for 7.8: the record constructs' `ctyping` needs a
`sig_quot_rec` rule whose operand type is a record at the operator in W's order
(a closed record literal, or a variable the context binds to one), and
completeness is stated for that rule, not for `typing`'s. DECISION NEEDED: the
owner may prefer instead to make the checker's rule order-independent (join the
operands' shapes after inference, the way `join_operands` joins `+`), which would
let `sig_quot_rec` stand as it is and close the gap; that changes checker
acceptance (`f(a) = a / a` at a record would pass), which this stage does not do.

**The atom-renaming lemma (option (a)), what it has to say.** Renaming a
derivation's free atoms to even ones is `typing_ap` at an injective renaming with
the sorts moved along (`kres`), and is routine. It does not give what the `let`
case needs. The unifier's substitution `Sg` collects the types of every
sub-derivation already walked, so it mentions the atoms a `T_Let` generalizes
inside an earlier `let`, and a later `let` that reuses the same atom as its `V`
meets an `Sg` whose images hold it. The lemma has to produce a derivation in
which every `T_Let`/`T_Letrec` generalized set is disjoint from every atom outside
that binding's own first premise, and even. That is a normal form for `typing`
(prove by induction on the derivation, freshening each generalized set with
`mk_rename`, the way `typing_tsubst_gen_mut` already does for `T_Let`), stated
as a new inductive judgement or as a size-indexed lemma with an avoid set. It is
the first thing 7.7c does.

**Alternatives that lost.** Prove completeness against a separate declarative
principal-type system and show it equivalent to `typing`: it doubles the rule
set and the equivalence needs the same lemmas. Replace W with a constraint-based
inferrer whose completeness is easier: it throws away the soundness proof and the
tie to `infer.rs`, which is W-shaped. Prove completeness only for a decidable
subset of `typing` by a size bound: nothing in `typing` is bounded.

*As built (stage 7.7c, `GoatSound.v`, `GoatCompleteFresh.v`, `GoatCompleteNf.v`).*
Stage 7.7c proved the normal form for `typing` that `let` of a value and `letrec`
need. It did not add those two cases to L3, and it did not prove the conversion
from `typing`; the first section below says why, and the second says what is next.

**The renamer is a parameter (`GoatSound.v`).** `tsubst_gen_core` and
`tsubst_gen_pin` renamed a binder's generalized atoms with `mk_rename`, which
promises only that the new atoms are outside a given set. `renamer P` is the
statement of a renamer whose new atoms all satisfy `P`; `tsubst_gen_core_ren` and
`tsubst_gen_pin_ren` take one, and also say the new atoms are outside the
substitution's support `A`. The originals are the instances at `mk_rename`.

**One binder (`GoatCompleteFresh.v`).** `mk_rename_even` is `mk_rename` with even
fresh atoms (`fresh_even_list`, by pigeonhole on the injection `ea`).
`typing_let_even` and `typing_letrec_even` are the `T_Let` and `T_Letrec` cases of
`typing_tsubst_gen_mut` run at the identity substitution with that renamer: a
binder whose premises hold has another whose first premise is at a renamed type,
whose generalized atoms (type and row) are even and outside any finite set `B`,
and whose body is re-derived under the renamed scheme (`sch_equiv`).

**The normal form (`GoatCompleteNf.v`).** `ntyping Av D G e T` is `typing` with,
at each `T_Let` and `T_Letrec`, generalized atoms that are even and outside
`bg Av G T`, the atoms of the binder's own conclusion and context and of the
set `Av` handed down. Every rule hands its premises the atoms of its own
judgement and of its siblings' types (`bg Av G T` and the premise types), so at a
binder `Av` holds every atom of the judgements that enclose it and of the
siblings beside it. `typing_normal` says a derivation over an environment of
finite support (`supp_ok`) has a normal form at the same judgement and any `Av`;
`ntyping_typing` says a normal form is a derivation, so the judgement is
unchanged. The proof is by induction on the size of the term (`esz`): renaming a
binder's atoms re-derives its premises, so they are not subderivations, and the
induction hypothesis has to be about terms. The binder cases call
`typing_let_even`/`typing_letrec_even` and then the induction hypothesis on the
renamed premise and on the body at each fresh name; every other rule is the
derivation's own induction hypothesis.

Two choices, each a change from the sketch above.

1. **The avoid set is passed down, not a property of the whole derivation.** "Disjoint
   from every atom outside the binding's first premise" would be a set computed
   from the derivation, and a derivation is a proof: no function reads atoms off
   it, so the set cannot be an index of the normal form without a second
   inductive that mirrors `typing`. Handing each premise the atoms of the
   judgements around it gives the atoms that are in play when the binder is
   reached, which is what the induction uses: the algorithm's substitution
   carries the derivation's types for the atoms still in the context and the
   pending types, and those are types of enclosing and sibling judgements. It
   does not give disjointness from atoms deep inside an earlier sibling, which
   the algorithm no longer holds in its context.
2. **No output set.** Threading a set out of each premise would make a
   binder's premise at one name depend on the name, and `typing`'s cofinite
   premises would then need a renaming lemma for the normal form. The passed-down
   set needs none.

**What remains of 7.7** (as of 7.7c; stage 7.7d below supersedes it).

1. *`let` of a value and `letrec` in L3.* Three things stand between the normal
   form and `gen_mono_let`, none of them about the derivation's shape.
   (a) `OkS S2` needs the images of the algorithm's atoms to be over even
   atoms. `unify_tD_rf_complete` returns `S2` existentially and `Sem` says
   nothing about the atoms of its images, so `Sem` has to be strengthened (the
   new images are over atoms of the images already there and of the
   derivation's judgement types) and the derivation's atoms made even. The
   normal form makes the generalized atoms even; the rest are the atoms of the
   judgement types, which a top-level renaming (`typing_ap` at an injective map
   to even atoms) makes even once a finite set holds all of them, and no
   statement in the development bounds a derivation's atoms yet.
   (b) `KR D Dext Sg`, the sorts for the first premise's environment, needs
   `Sg`'s images of the atoms in play to avoid the generalized atoms. That is
   what `Av` gives, once the induction states that the images of the live atoms
   (those in the algorithm's context and pending types) are over atoms of `Av`.
   (c) Working the `let` case through shows that the continuation after the premise runs at `Dd`, not `Dext`, and `S2`
   sends the atoms the binder generalizes (dead once generalized) to types over
   the generalized atoms at their `Dext` sorts, so `KR D1a Dd Sa` fails at them.
   `KR`, `CI` and the factoring `F` have to be restated for the live atoms, the
   ones the context and the result types mention, before a binder can end. This
   changes the statement of `infer_complete_core`, and it is the next stage's
   first step; with it, (a) and (b) are statements about live atoms too.
2. *The conversion from `typing`.* `ctyping` has monomorphic contexts and
   no `let` of a value, so the conversion of a derivation that uses a generalizing
   binder needs `ctyping` to carry schemes (`C_Var` by `inst`, `C_Let`,
   `C_Letrec`, with the normal form's conditions as premises) first; it would
   be the normal form with a binder's premise at every fresh name and no record
   division. DECISION NEEDED (record division): `ntyping`'s `T_Bin` rule takes any
   `bin_sig`, `sig_quot_rec` included. Options: (i) a core normal form whose
   operator rule takes the operand types as record-free (`rf`), which excludes
   `sig_quot_rec` for the whole core and leaves 7.8 to add the head-known rule;
   (ii) keep `typing`'s rule and add a head-known hypothesis to the conversion.
   (i) is the smaller, and is what the conversion should do until 7.8; chosen.
3. *Records, spread, restrict, tags, `match`, methods* (7.8), as before.

*As built (stage 7.7d, `GoatCompleteSorts.v`, `GoatCompleteBind.v`, `GoatCompleteOcc.v`,
`GoatCompleteRf.v`).* Stage 7.7d proved the first of the three things 7.7c's item 1
needs, the bound on the atoms of the unifier's extension `S2`. It did not restate
`infer_complete_core` over live atoms, add `let` of a value or `letrec`, or build
the conversion; the list below says why and what order they go in.

**`Img`, the extension invents no type.** `Img Sg S2` says every image of `S2` is
an image of `Sg`: `forall y, exists z, sT S2 y = sT Sg z`. It is reflexive and
transitive (`Img_refl`, `Img_trans`), and `Img_bound` turns any predicate that holds
of all of `Sg`'s images into one that holds of all of `S2`'s. The unifier's `S2` is
built from `Sg` by `supd` at the fresh atoms `push_sort` makes, each sent to the
image of the atom it renames, so the proof is a conjunct threaded through
`push_sort_complete`, `bind_prop_sorted_complete`, `bind_prop_pres_complete`,
`sem_bind` and `unify_rf_complete_aux` (whose arrow case composes by `Img_trans`).
`unify_tD_rf_complete_img` adds it to `unify_tD_rf_complete` (which keeps its
statement), and `unify_tD_rf_complete_even` is the consequence `OkS` needs: if all
of `Sg`'s images are even, so are all of `S2`'s. `Img` is a conjunct beside `Sem`,
not inside it, because `Sem_supd` takes a step from `supd Sg (ea n) U` to a step
from `Sg`, and `U` is no image of `Sg`; folding `Img` into `Sem` needs a predicate
parameter (`Img` relative to an allowed set of types) that 7.7e introduces with
the live-atom restatement.

**What remains of 7.7.**

1. *Live atoms.* `KR D Dd Sg` is for every atom, but the unifier's completeness
   needs it for every atom and `let` needs it for none of the dead ones: restate
   `KR`, `CI` and the factoring over the live atoms, and rebuild a full `Sg'`
   (agreeing with `Sg` on the live atoms, a witness of each sort elsewhere) before
   each call to `unify_tD_rf_complete_img`. With `Img` relative to an allowed set,
   this is the change to `Sem`, `Done` and the twelve cases of
   `infer_complete_core`; it comes first.
2. *Even derivations.* `OkS S2` needs `Sg`'s images even; the closed case starts at
   `sid`, but `supd Sg (ea n) T1` at an arrow parameter or a `T_Num` instance puts
   the derivation's own types in the images. A top-level renaming of the whole
   derivation to even atoms (`typing_ap` at an injective map, with a bound on the
   derivation's atoms that nothing yet states) is needed.
3. *`let` of a value.* `gen_mono_let` with `frozen` from `ctx_le`, `KR` for the
   premise's environment from the live-atom `KR` and `Av` (7.7c, item 1b), the
   continuation's `KR` at `Dd` (item 1c).
4. *`letrec`.* `T_Letrec`'s premise is `field_typing` at `typ_Record R`, and the
   scheme it binds is over a record type, so a `letrec` is not in the record-free
   fragment; it belongs with 7.8 and needs the hypotheses of 7.6 (`ps`, `Dsrt`,
   `spn`). DECISION NEEDED: the ticket listed `letrec` with 7.7d; it cannot be
   done over `rf` types. Chosen: move it to 7.8.
5. *The conversion from `typing`* through `ntyping` into a `ctyping` with schemes,
   with `rf` operands (so `sig_quot_rec` is out, as ratified); after item 3.
6. *Records, spread, restrict, tags, `match`, methods* (7.8), as before.

*As built (stage 7.7e, `GoatCompleteCore.v`).* Stage 7.7e did the first of the four
items 7.7d listed: `infer_complete_core` is restated over live atoms. The even
derivations, `let` of a value and the conversion are not started; the list at the end
says what each needs.

**Live atoms.** The statement no longer asks the derivation's substitution `Sg` to
respect the sorts at every atom. It takes a finite set `L` of live atoms (the atoms the
context and the pending types mention) and asks `Live P L D D1 Sg`: on each atom of `L`,
`Sg` sends the atom to a type of the sort `D` gives it (read in `D1`) and that `P`
allows. Rows keep the full `rkres`, since the fragment has none. Four notions carry the
restatement.

* `limg s L`, the atoms of the images of `L` under a step `s`, computed from
  `AtomSetImpl.elements` so that membership is decidable (`limg_in`); `lnext s L T`
  adds the atoms of the result type.
* `SemL P L DT Sg n s D' n' S2`, the 7.6j step on `L`: `S2` respects the sorts and `P`
  on `limg s L`, `Sg` factors through `s` by `S2` at `teqD DT` on `L`, and the supply,
  step and row facts as before. It composes (`SemL_comp`, with the middle set a
  superset of `limg s L`, using `limg_scomp`/`limg_chain`), weakens past a fresh atom
  (`SemL_weaken`, `SemL_unfresh`) and restricts to a smaller set (`SemL_mono`).
* `GLive L G`, the context's types lie over `L`; `CI_stepL` and `next_facts` hand the
  next premise its context, live set and `CI` after a step.
* `Done P L D1 G e D n Sg T1` also returns `Live P (ftv T) D' D1 S2`, the sorts at the
  result type's atoms, which the caller adds to its live set.

**The unifier call (`unify_stepL`).** `unify_tD_rf_complete_img` wants a full `KR`.
`restr L Sg` is `Sg` on `L` and `Float` elsewhere; `Float` satisfies every sort (`sat` at
`typ_Float` is `True`; `Int` no longer does, since the `Quot` sort), so `restr L Sg` respects every sort, agrees with `Sg` on `L`
(`restr_in`, `apT_agree`) and has `Float` among its images. The unifier's extension `S2`
then sends every atom to an image of `restr L Sg` (`Img`), so `P` holds of all of `S2`
once `P typ_Float` and `P` on `Sg`'s live images do (`Img_bound`). This is `Img` relative
to an allowed set, inside `SemL`, as 7.7d asked, and no decision on membership in `L`
beyond `AtomSetImpl.mem` is needed (no classical axiom).

**`ctyping P`.** The derivation carries the allowed set: `C_Abs`, `C_Num`, `C_App`,
`C_ToFloat`, `C_Arith` and `C_Cmp` require `P` of the type they invent (the ones the
induction sends a fresh atom to with `supd`). `ctyping_typing` forgets `P`. The closed
case takes `P := fun _ => True`, `L` empty and `Sg = sid`, and its conclusion changes from
`KR D d_any S2` to `Live` on the atoms of the returned type plus `rkres`: the full
`KR` is no longer a consequence, and no caller needed it. With `L` empty the odd
atoms in `sid`'s images are no longer in the way of `P := EvT`.

*As built (stage 7.7f, `GoatCompleteCore.v`, `GoatCompleteCtx.v`, `GoatCompleteDrk.v`,
`GoatCompleteMono.v`, `GoatCompleteLet.v`).* Stage 7.7f did items 1 and 2 of 7.7e's list
except the renaming to even atoms: `ctyping` carries schemes and a `let` of a value, and
`infer_complete_core` proves it.

**`ctyping Av`.** `ctyping` mirrors `ntyping` on the core: each rule hands its premises
the same `bg` set, `C_Var` takes an instance of the context's scheme whose images are
`PEv` (`instP`), and `C_Let` is `N_Let` with `rf T1`. `P` is now fixed: `PEv T` is
`EvT T /\ rf T`, so the derivation's instances and invented types are record-free and
over even atoms. Record-free is what makes `teqD` an equality on everything the
induction compares (`teqD_rf_eq`), which the avoid argument below needs.

**The context carries schemes (`GoatCompleteCtx.v`).** A binding is a monotype or a
scheme `gen_ren` made (`SOk`: well formed, no quantified row, record-free body).
`CI` relates it to the derivation's binding by `teqD` or by `SchI`: `sch_leP` (`sch_le`
on instances whose images are `PEv`) against the algorithm's scheme read at the
substitution with its quantified odd atoms fixed (`sfix`). `SemL` also carries
`OkS s`. Three more invariants ride along: `LEv L` (live atoms are even), `RA D` (every
row variable of the algorithm's environment has the trivial kind), and `Avoid B L Sg`
(the images of live atoms mention only atoms in `B`, the set `ntyping` hands the node).

**Rows.** `unify_tD_rf_drk` (`GoatCompleteDrk.v`): a record-free unification makes no
row variable and changes no row kind. With `RA D`, `rkres` holds at any environment, so
the `let` premise's environment, which re-sorts only type atoms, needs no transfer
lemma for rows.

**`let` of a value.** The premise runs at the derivation's extended environment; the
live atoms' images avoid the generalized atoms, so `Live` moves between the two
environments (`Live_env`, `CI_env`, `SemL_env`). `gen_mono` is restated over what it
uses (`sch_leP`; the quantified atoms fixed; the live images `PEv`), and the body runs
with the extension that fixes the quantified atoms, over the live atoms that are not
generalized. `var_sch_done` is the variable case at a scheme: the extension sends the
fresh instance atoms to the derivation's instance.

**What remains of 7.7.**

1. *Even derivations.* A top-level renaming of a `typing` derivation to even atoms.
   `PEv` must hold of each type a rule invents and of each instance, which is a
   statement about every type in the derivation, not its conclusion. The bound on the
   derivation's atoms that an injective `typing_ap` needs is not stated anywhere; the
   conversion may instead rename on the way down, extending a finite partial renaming
   at each premise.
2. *The conversion* `typing` -> `ntyping` -> `ctyping` for core terms. `C_Let` takes
   `rf T1` and `PEv` instances: a derivation that gives a function a record type
   before generalizing is outside it. `letrec` and records are 7.8.
3. *`let` of a value at a monotype* (`T_LetMono` on a value): the derivation's monotype
   is an instance of the algorithm's scheme, which needs `sch_leP` against `sch_mono`.
4. *`letrec`, records, spread, restrict, tags, `match`, methods* (7.8), as before.

*As built (stage 7.7g, `GoatCompleteConv.v`).* Stage 7.7g did items 1 and 2 of 7.7f's list
for the monomorphic core: the even renaming while descending, and the conversion into
`ctyping`. A `let` of a value is not converted.

**Record-free derivations are a hypothesis.** `typing` lets a derivation choose a record
type for a call's parameter, an operand or a bound variable of a core term (`(fun g => 1)
(fun x => x)` types with `g : {l: Int} -> {l: Int}`), and `ctyping` takes `PEv`, which
includes record-free, at every type a rule invents. Renaming atoms cannot remove a
record, so the conversion's input is the class `rtyping`: the monomorphic core with
`rf` at each invented type. `rtyping_typing` shows it is a restriction of `typing` at
`d_any`. Converting every `typing` derivation of a record-free program would erase the
records of the derivation's inner types, which is not a substitution of atoms; it
belongs with 7.8, where records enter the fragment. DECISION NEEDED: whether 7.8
proves that erasure or extends `ctyping` past `rf`; chosen here: the class.

**Renaming while descending.** The kinding environment of a monomorphic core
derivation is `d_any` throughout, where every atom is sorted `Any`, so any atom map
respects the sorts (`kres_any`) and `rtyping_ren` renames a derivation, context and
all, by `rn g`. At a premise that introduces a type, `swap_even` takes the finite
swap `mk_rename_even` gives for the type's atoms outside the context's and the
judgement's own, and `rtyping_ctyping` renames the premises by it. The renamed
premises are new derivations, not subderivations, so the induction is on the size of
the term (as in `typing_normal`). A binder's premise is renamed per fresh name.

**Record division.** No exclusion remains. `R_Arith` takes `sat d_any (generic_sort o) A`
with `A` record-free, which is the generic `Quot` case for `/`; a record operand is
outside `rf`, so `sig_quot_rec` never arises.

**`T_ConvD`.** `rtyping` has no conversion rule: at record-free types `teqD` is equality
(`teqD_rf_eq`), so a conversion changes nothing.

**What remains of 7.7.**

1. *`let` of a value in the conversion.* `C_Let` needs `rtyping` over a general
   environment (the premise lives at `extr (ext D V k) ..`), a scheme in the context
   and the instance of a scheme at each variable; the swap must fix the sorted atoms
   `V` and the body's context relates to the renamed `gen` by `sch_equiv`, which
   `typing_sch_equiv_ctx` gives for `typing` and is still to be proved for the class.
   `T_LetMono` on a value is likewise not covered.
2. *`typing` to `rtyping`.* Only for derivations that are record-free (above).
3. *`letrec`, records, spread, restrict, tags, `match`, methods* (7.8), as before.

*As built (stage 7.8a, `GoatCompleteHeld.v`).* Stage 7.8 is split; this is its first
piece, the completeness of the discharge of held equations. Records, projection, spread,
restrict, tags, `match` and `letrec` in the L3 induction are not started, and the list at
the end says what each needs.

**The discharge is the unifier iterated.** `dis` skips an equation whose presence is
already `Bool` and otherwise unifies the field variable with the value's type, so
`dis_complete` is `unify_tD_complete_full` down the list, carrying the remaining equations
through each step (`HOkC_step`, by `pkg_ap_T` and `pkg_fac_T`). Its hypothesis on an
equation `dis` unifies is `HEq Sg n h`: field and value are in the fragment (`pf`, `atT`,
`ps`) and `Sg` makes them one type (plain `teq`). The conclusion is the unifier's:
from some unifier fuel on `dis k` succeeds with `(s, D', n')`, and `Pkg Sg n s D' n' S2`
holds, so `Sg` factors through `s` by an extension that respects the environment `dis`
returns. `dis_top_complete` is the case `k = S (length H)`.
`infer_closed_elab_held` is the closed entry point: a `Stable` run of `infer` that
returns `(s, D, T, n, e', H)`, with `HOkC Sg n H` and `atT n T`, gives a `Stable` run of
`infer_closed_elab` returning `apT d T`, and `teq (apT Sg T) (apT S2 (apT d T))`.
(Before #717 the closed run tried a speculating `infer` and then a non-speculating one,
the `gm` pair; there is one run now.) A spread-free program holds `nil`, for which `dis_top_nil` is the
identity and the core theorem already reads it.

**What `HEq` leaves out.** An equation that `Sg` solves only because it makes the
presence `Bool`, with the field and value types differing, is outside `HEq`; `dis` meets
it through the failure of `unify_tD` and then `clash_d`, `sat_b` and `rlacksD`, and proving
that branch needs the unifier's failure on a clash, not only its success. The hypothesis
list of statement A therefore keeps, for held equations: (i) the field of an equation
whose presence ends `Bool` is `teq` to its value (`HEq`'s last conjunct, which the first
half of `fld` and `field_blocks_absent` already assumed in a different form), and (ii) the
two W-stricter cases recorded in the README before #717 (a function bound under a
parameter's row whose presence ends present and whose uses need two types; two such
`let`s of different outcome), which W accepts now. Nothing in the list shrank: held equations made the
discharge a theorem about `dis`, not the first half of `fld`, which belongs to absent
entries (`ps`) and returns when `ps` is dropped.

*As built (stage 7.8b, step 1: what a step promises about the atoms it mentions,
`GoatCompleteEr.v`, `GoatCompleteSorts.v` and the files that carry `Pkg`).* The
plan's first step was to thread `Img` (the extension `S2` sends each atom to an image
`sT Sg z`) through `Pkg`. `Img` is false at `rewrite_row`: the fresh field variable
takes the field type of the entry that `req (sR Sg r) (Maybe l P0 T0 R0)` presents, a
type `teq` to a field of `Sg`'s image but not an image of any atom, and, because
`req_absf` makes the field of an absent entry free, a type that can mention atoms the
image does not. What `Live` and `Avoid` need is only a bound on the atoms, so the step
now promises `Cov` instead:

- `Bnd E F S` says the images `S` gives to types and rows mention only type variables
  satisfying `E` and row variables satisfying `F`; `Cov Sg S2` says `Bnd E F Sg` implies
  `Bnd E F S2` for every `E` and `F`. `Pkg` carries `Cov Sg S2`; `Pkg_comp` composes it
  (`Cov_trans`). The leaves that rename (`push_sort`, `push_sort_r`, the tail variable of
  `bind_row`) have `Img` and its row analogue `RImg`, and `Cov_of_imgs` reads them as `Cov`.
- `rewrite_row_var_canon` picks the canonical representative `erT` of the presented
  field, presence and rest: `erT` replaces the field of each absent entry by `Unit`
  (`GoatCompleteEr.v`), is `teq` to its argument (`er_teq`), mentions no atom its argument
  does not (`er_sub`), and mentions the same atoms for `teq` types (`er_inv`, by
  induction on `teq` and `req`). So the fresh variables' atoms lie in `ftv_row (sR Sg r)`
  and `frv_row (sR Sg r)`, and `rewrite_row_spec` and `rewrite_row_complete` return
  `Cov`. The presence is present (`is_abs P0 = false`), which also rules out the case
  where the row variable lacks the label; the statement it replaces gave the three
  equalities `apT S2 P' = P0` and so on, which the canonical choice weakens to one
  `req` of the rebuilt entry.

With `Cov`, an invariant of the form "every image mentions only even atoms" or "only
atoms in `B`" survives a step: apply `Bnd` with `E` the even atoms, or the members of `B`.

*As built (stage 7.8c, step 1: the step past record-free types, `GoatCompleteLive.v`,
`GoatCompleteRfRows.v`).* Three of the four items the list below named are done; the
induction itself is not rebuilt.

- *`Quot` (option A, ratified).* `NN D S` covers the sorts `Numeric` and `Quot` (`NQ`), and
  `Drow` drops its `Quot` conjunct. `pkg_bind_prop_nl` takes `Quot` (a `Quot` atom is bound to
  `Float`, never `Int`, never a record), the two `NN` proofs push through `nq_old`, and the
  var-var case of the unifier meets a `Literal` atom against a `Quot` atom with `meet_float`
  (`lit_quot_float`, `Pkg_float`, `Pkg_meet`): the two images are one type that is both
  `Literal` and `Quot`, which is `Float`. Record division is excluded from completeness as a
  stated hypothesis; option B (a `Quot` atom bound only to rows of literal entries) is a
  follow-up.
- *Live row variables.* `RLive LR D Dd S` (a live row variable goes to a row of its kind) and
  the row half of `BndL` replace the global `rkres` of `SemL`, and `restrG L LR Sg` sends the
  other row variables to the empty row (`rkok_empty`), so `KR_restrG` needs nothing off the
  live sets. The allowed set of images `P` becomes two predicates `E` (type atoms) and `F`
  (row variables) on the atoms an image mentions: the extension renames, so a bound on atoms
  survives a step (`Cov`, `Bnd_restrG`) where "the image is record-free" does not. `limgT`
  and `limgR` are the atoms of the images of the live type atoms and row variables.
- *Live presence atoms.* `PLive LP S` says `S` sends the presence atoms `LP` to `Unit`;
  `psA LP T` (the presence of each entry is `Unit` or an atom of `LP`) gives `ps S T`
  (`psA_ps`), and `PLive_step` carries it through a step: the image of a presence atom is
  `Unit` or a variable the extension sends to `Unit` (`pres_shape`), so `limg s LP` is again
  presence atoms. `PLive_fresh` adds a fresh one.
- *The step.* `unify_stepG` is `unify_stepL` on `unify_tD_complete_full`: from `LiveG`, `pf`
  types over live atoms and rows with every entry present under `Sg`, and `teq` images, it
  returns the unifier's run and a `SemG`. `SemG` is `SemL` with `SIg` (the live images are in
  the fragment, atoms below the new supply, entries present under the extension), the
  factoring on live atoms and rows at plain `teq`/`req`, and `CovL` (a bound on the live
  images of `Sg` survives). `SemG_id`, `SemG_comp` (with the one hypothesis `Hm`, that
  `Sg`'s bounds reach the first step's end on the larger live set the second step reads) and
  `SemG_fresh` with `LiveG_fresh` are the structural lemmas the cases use. `DoneG` is `Done`
  over the fragment: the run's `SemG`, `pf`/`atT`/`ps` of its type, and `HOkC` of the held
  equations it returns; `DoneG_const` is the constants case.

*As built (stage 7.8e, partial, `GoatCompleteBound.v`).* The bound-transfer lemma and
the step lemmas the rebuilt induction needs are proved; the induction itself is not
rebuilt, because the rebuild runs into two obstacles the earlier notes did not see.

- `er_ap_sub`: if `pf T` and every entry of `T` is present under `S` (`ps S T`), the
  representative `erT (apT S T)` mentions every atom that `erT (sT S x)` mentions for a
  variable `x` of `T`, and every atom that `erR (sR S r)` mentions for a row variable `r`
  (rows are the second half of the statement). With `er_inv` this moves a bound across a
  conversion. `AvoidE B L LR Sg` is `Avoid` stated on representatives (type atoms of live
  atoms and of live row variables); `AvoidE_limg` and `AvoidE_next` are the two steps the
  induction takes with it, `AvoidE_mono`, `_sub`, `_empty`, `_fresh` and `_agree` the
  structural ones. They replace `Avoid_limg` and `Avoid_next` and use `teqD_rf_eq` nowhere.
- `SemW` is `SemG` without its last clause, the bound that a bound on `Sg`'s live images
  survives (`CovL`). That clause cannot compose: the second step's live set holds the atoms
  of the first step's result type, which are not images of live atoms (a fresh numeral atom
  is sent to whatever the derivation chose), so `SemG_comp`'s hypothesis `Hm` fails for an
  arbitrary bound. `AvoidE` carries the bound the induction needs. `SemW_of_G`, `_id`,
  `_fresh`, `_mono`, `_weaken`, `_unfresh`, `_comp`, `_live_ap`, `_factor` and the lnT/lnR
  pair (`lnT s L LR T`, `lnR s L LR T`: the live type atoms and row variables handed on)
  are the structural lemmas the cases use, with `LR` threaded beside `L`.

*As built (stage 7.8f, `GoatCompleteSchT.v`, `GoatCompleteMonoT.v`, `GoatCompleteCtxT.v`).*
Item 1 of the list below is done; the induction is not rebuilt.

- `sch_leT Pt D sd sa` compares schemes up to conversion. `instT Pt` is `instP` with the
  image class `Pt` in place of `PEv` (`instT PEv` is `instP`), and `sch_leT` says: the free
  atoms of the algorithm's scheme, read on the representatives `erT` and `erR`
  (`ftv_schE`, `frv_schE`), are free in the derivation's, and every instance of the
  derivation's scheme, in an environment that agrees with `D` on those atoms, is `teq` to an
  instance of the algorithm's. It has refl, trans, `_inst`, `_env`, `_ext` and `_extr`, and
  `sch_leP_T` embeds `sch_leP` on record-free schemes.
- `gen_monoT` is `gen_mono` for it. The derivation's type `T1` is only `teq` to the image
  `apT S2 T'`; with `pf T'` and `ps S2 T'` the representatives of the images of `T'`'s
  variables lie inside the representative of the image (`er_ap_sub`, now also on row
  variables of the representatives: `er_ap_sub_frv`), which `er_inv` moves to `T1`
  (`vis_of_ps`). The witness for a quantified atom is the image of its representative, so the
  instance the proof builds differs from the derivation's only inside absent fields, and
  `ap_cong_on` and `teq_ap` show the two instances `teq`. The image class `Pt` is a
  parameter closed under `erT`, `typ_Var` of even atoms and `ap_typ`, so both `PEv` and
  evenness with local closure fit.
- `frozenE` is `frozen` on representatives (`frozen_E`, `frozenE_pin`). `gen_mono_letT`
  restates `gen_mono_let` (`let_frozenT`, `let_pin_frozenT`: a pinned variable's image is a
  number type or a `Literal` variable, which the representative of the image mentions).
- `CIT` is `CI` over `sch_leT`, with a monotype binding compared at plain `teq`. `CIT_env`
  needs no environment hypothesis on monotypes. `CIT_frozen` reads `frozenE Sg G G1` off
  `CIT` given `GPsT Sg G` (well formed schemes whose bodies are `pf` and whose entries are
  present under `Sg` with the quantified atoms fixed) and evenness of the images. `SchIT_inst`
  is the scheme step of `var_sch_done`.

*As built (stage 7.8g, `GoatCompleteCtxW.v`, `GoatCompleteCoreW.v`).* The core's induction is
rebuilt on `SemW`, `LiveG`, `AvoidE` and `CIT`, and the old `SemL`, `CI`, `Done`,
`unify_stepL`, `unify_stepL_G` and the unifier's record-free induction
(`unify_tD_rf_complete_img` and its wrappers) are gone.

- `SemC L DT Sg n s D' n' S2` is a `SemW evA evA L {} DT Sg n s D' n' S2` (no live row
  variable), together with two facts the record-free core reads off a conversion: the step
  sends each live atom to a record-free type, and `Live PEv (limg s L) D' DT S2` holds. A
  convertible pair of record-free types is equal (`teq_rf_eq`), so these two facts are what
  replaces `teqD_rf_eq`. `SemC_id`, `SemC_fresh`, `SemC_unfresh`, `SemC_comp`, `SemC_env`,
  `SemC_agree` and `SemC_sid_after` are the calculus of `SemL`, over `SemW_id`, `SemW_comp`
  and the rest; `unify_stepC` is `unify_stepG` read at record-free types (`rf_back`,
  `unify_tD_rf_rr`).
- `CI_stepW` is the step on `CIT`. A scheme's bodies `apT (sfix q S2) (apT s body)` and
  `apT (sfix q Sg) body` are `teq` by `ap_factor` (`sfix_step_teq`), and `sch_leT_conv` moves a
  `sch_leT` across two schemes with the same quantifiers and `teq` bodies, because `er_inv`
  fixes the atoms of the representatives. `CIT_ftv` is `CI_ftv` over representatives (the
  bodies and images are record-free, so `erT` is the identity: `er_rf`).
- `DoneW` returns the run's step as a `SemC`, `TOk n' T`, `EvT T`, `Live PEv (ftv T)` and
  `teq (apT S2 T) T1`. It does not return `HOkC`: the run holds no equation (its `infer` result
  ends in `nil`), `DoneW_frag` states the `pf`/`atT`/`ps`/`HOkC S2 n' nil` facts of the type, and
  the `let` of a value needs only `dis_nil`. `var_sch_doneT` is `var_sch_done` from
  `SchIT_inst`; `gen_mono_letT` closes the `let`.
- `infer_complete_core_closed` keeps its statement. Its `rkres` conclusion replaces the
  extension's row substitution by the empty row, which satisfies every row kind.

*As built (stage 7.8h, partial, `GoatCompleteCtxP.v`).* The invariants of the core's
induction are generalized past `rf`; the induction itself is not yet rebuilt on them.

- A step needs no new definition: `SemW evA evA L LR` already carries `pf`/`atT`/`ps` of the
  images of the live atoms and the live row variables (`SIg`), and `LiveG evA evA` carries
  their evenness. `DoneP` is `DoneG` with `SemW` in place of `SemG` (which does not compose,
  7.8e) and returns `HOkC` of the equations the run holds; `DoneP_const` is its constants
  case and `DoneP_of_DoneW` embeds the record-free core's conclusion, so the record-free
  theorem will be a corollary of the rebuilt induction rather than a second proof.
- `sfixS sc S` fixes the atoms and the rows `sc` quantifies (`sfix` fixed only atoms). The
  derivation's substitution is `restrG`-shaped off the live sets, so it sends a quantified
  row to the empty row; `SchIP` and `CIP` compare through `sfixS`. `sfixS_step` is
  `sfix_step_teq` for atoms and rows: on the body's atoms and rows `Sg` is the extension after
  `s` up to conversion, because `OkS s` fixes what is odd and the images of live atoms and rows
  are even.
- `SOkP`/`GOkP` (well formed scheme, `pf` body, free atoms and free rows below the supply),
  `GLiveP L LR` (free atoms in `L`, free rows in `LR`) and `GPsP Sg` (each body's entries
  present under `sfixS sc Sg`) replace `SOk`/`GOk`/`GLive`/`GPsT`, with `GOkP_of_GOk` as the
  embedding. `SOkP_apS` keeps a binding inside them under a step; `ps_stepP` moves the
  presence of a body's entries along the step with `ps_pull`; `CI_stepP` is `CI_stepW` on all
  four, and `next_factsP` is `next_factsW` with the row sets `lnT`/`lnR`.

*As built (stage 7.8i, partial, `GoatCompleteVarP.v`).* `var_sch_doneP` is the variable case over the
fragment, concluding `DoneP`. It takes the derivation's instance unpacked (`st`, `sr`, with the
sorts, kinds and evenness `instT` records) and `teq T (ap_typ st sr (apT (sfixS sc Sg) body))`.
`fsubP` is `fsub` for atoms and rows. `SemW_ext` is the identity step to a larger environment and
substitution.

- Under `GPsP` an instance re-holds nothing. `GPsP` asks `apT (sfixS sc Sg) P = Unit` for every
  entry's presence `P`, and `sfixS` sends a quantified atom to itself, so no entry's presence is a
  quantified atom; `rh_t` then returns the instance unchanged (`rh_none_mut`) and `DoneP`'s `H` is
  `nil`. The brief's re-held equations with fresh field variables cannot occur under this invariant.
- DECISION NEEDED: a generalizing `let` of a record with a presence atom outside the context
  would quantify that atom, and `GPsP` fails for the new scheme. Either `GPsP` skips entries whose
  presence is quantified (then `rh_t` does re-hold, and the derivation's instance must send the
  quantified presence to `Unit`, which `instT` does not record), or the `let` pins such atoms.
- DECISION NEEDED: `instT`/`sch_leT` do not record that a quantified `Numeric`/`Quot` atom is not
  sent to a record (`NNL`), nor the kind of each quantified row; `var_sch_doneP` takes both as
  hypotheses. They belong in the class `Pt` or in `sch_leT`.
- DECISION NEEDED: `HOkC` does not step along a `SemW` (it needs `Pkg`), because an equation's
  atoms need not be live (a re-held equation's value atoms may occur only in the equation).
  Proposal: return the type packed with the equations' types (`ftv`/`frv` of the pack are the
  live set), so `next_factsP` and `SemW_factor` apply unchanged.

*As built (stage 7.8j; `GoatCompleteSchQ.v`, `GoatCompleteRehold.v`, `GoatCompleteDoneQ.v`, `GoatCompleteVarP.v`, `GoatCompleteCtxP.v`).* The three rulings of 7.8i are carried out and `var_sch_doneP` is replaced by `var_sch_doneQ`, which covers a scheme that quantifies presences.

- Decision 1. `GPsP` is now `ps (sfixU sc Sg) body`, where `sfixU` sends a quantified atom to `Unit`: an entry whose presence is a quantified atom is skipped by the check, and present because the instance sends the atom to `Unit`. `instQ` records, for each quantified atom that is the presence of an entry of the body (`qprT`), that the image is `Unit` or `Bool` (`PresI`). `rh_t` re-holds one equation per such entry; `rhf_t` lists the original fields in the order of the equations, `fvx` sends the field variable `ea (m + j)` to the image of the `j`th field, and `rh_teq` shows that the rewritten type is convertible to the original (`req_maybe` needs no fact about the presence) and that every equation is solved. `rh_struct` and `rhf_atoms` give the fragment and atom facts. `HOkC` of the held equations is then `rh_teq` plus `rh_struct`.
- Decision 2. `instQ` records `RowSorts` (each quantified row has sort `Any` or `Eq`, the `Drow` of the instantiated environment) and `NNI` (a quantified `Numeric`/`Quot` atom is not sent to a record). `sch_leQ` is `sch_leT` over `instQ`; `SchIP`/`CIP` use it, `CI_stepP` carries it through a step (`sch_leQ_conv` asks that the presence atoms do not grow, `qpr_step`), and `instQ_cls` reads an instance of the comparison scheme as the hypotheses of `var_sch_doneQ`. `var_sch_doneQ` no longer takes `HNN`/`HRK` as separate facts of the context.
- Decision 3. `DoneQ` states the type facts of the result of `pack T H` (the result type with the equations' field and value types). `HOkC_stepW` moves the equations along a `SemW` over any live set that contains `heqs_ty H` (`EqLive`), by `SemG_ap_T` and `SemW_factor`; `seq_Q` composes two runs (`SemW_comp` and the equations of the first moved along the second step, beside the second's), which is the step call, `let`, `if` and the operators share.
- DECISION NEEDED: a quantified presence the instance sends to `Bool` makes `ps S2 T` false for the run's type, and `DoneP` (hence `DoneQ`) states `ps`. The equations are solved for any image (`rh_teq` does not look at the presence, and `HOkC` skips an equation whose presence is `Bool`), but `var_sch_doneQ` takes `st a = Unit` for the quantified presence atoms (`HPU`), which `PresI` weakens to `Unit` or `Bool`. A derivation that uses a scheme at a record without the field is outside the fragment as stated. Options: (a) leave the fragment as it is and have the conversion from `typing` choose presence atoms so that every instance is present; (b) let `ps` accept `Bool` and have `unify_tD_complete_full` read the absent entries through `req_absf`. I chose (a), the smaller change.

*Stage 7.8k (partial; `GoatCompletePsA.v`).* The ratified decision (b) is to let absent entries into the fragment. This stage defines the target fragment and finds what the rest of the move costs; it does not change a theorem that already existed.

- `psA S T` is `ps` with the presence of an entry allowed to be `Unit` or `Bool` under `S`; the field of an absent entry is only asked to be in the fragment. `ps_psA` (every `ps` type is `psA`), `presA_shape`, `psA_agree` and `psA_pull` are proved, and `psA_pull` moves a presence along a step by `teq_Unit_inv` and `teq_Bool_inv`.
- I migrated `GPsP`, `ps_stepP`, `DoneP`, `DoneQ`, `rh_struct` and `ps_inst_mut` to `psA` and dropped `HPU` from `var_sch_doneQ`; everything compiled except one clause, and I reverted the migration because that clause cannot be proved without the unifier at `psA`. The clause is `HEq`'s `ps Sg (h_val h)` in `HOkC` (`GoatCompleteHeld.v`). A held equation's presence is a variable until `dis` runs, so `HOkC` asks the equation to be in the fragment even when the instance sends the presence to `Bool`, and `dis_complete` hands its two types to `unify_tD_complete_full`. So `HOkC`, `dis_complete`, `Pkg` (`ps S2 (sT s x)`), `SemG` and `unify_tD_complete_full` must all move to `psA` together with `var_sch_doneQ`; moving `var_sch_doneQ` alone leaves a statement no consumer accepts.
- The four absent-entry pairs cannot be proved away. `side_blocks_absent`, `bind_row_blocks_absent_tail` and `bind_prop_blocks_absent` are Coq proofs that W refuses a pair some substitution unifies, and `field_blocks_absent` proves that W identifies two variable field types a unifier keeps apart. Held equations and `req_absf` do not change the unifier, so under `psA` all four become hypotheses of `unify_tD_complete_full` (they were vacuous under `ps`, where no entry is absent). The first half of `fld` (the sort of an absent field) is also back: `req_absf` frees the field's image, but `push_sort` still checks the field's structure, so it is provable only for a field that is a variable, at sorts `Any` and `Eq`.
- What the `psA` unifier needs, in order: the front entry absent in `row_front` and `rw_arm` (the other row presents the label with presence `Bool`, a plain field is impossible, and scoped duplicates need `cnt`), the `absent_clash` branch of `unify_rD`, `bind_row`/`bind_prop` with `po` replaced by a hypothesis on the absent entries, and `ps_nf` (false for a presence that is syntactically `Bool`, which `nfR` drops). Then `Pkg`/`SemG` change their `ps` to `psA`, which touches `GoatCompleteLive.v`, `GoatCompleteBound.v`, `GoatCompleteHeld.v`, and the DoneQ/CtxP/VarP/Rehold migration above, which compiled and is a mechanical replay.
- DECISION NEEDED: this is several stages, not one, and the four pairs remain hypotheses of statement A (now live ones). Either accept that, or change W's guards (the option (a) of 7.6f, which the owner declined for these three) so that the hypotheses disappear.

*Stage 7.8l (partial; `GoatCompletePsAUnify.v`).* This stage did the part of the `psA` move that needs no new unifier argument, and found what the rest needs. Nothing that already compiled changed.

- `PkgA` is `Pkg` with `psA` for `ps`. `Pkg_PkgA` embeds every `Pkg` (by `ps_psA`), so the proved `unify_tD_complete_full` already yields a `PkgA` at its `ps` inputs. `PkgA_id`, `PkgA_comp`, `pkg_apA_T`/`pkg_apA_R` (the step applied to a `psA` type, by `psA_pull`) and `pkg_facA_T`/`pkg_facA_R` are proved, so a consumer can state its step at `PkgA` and compose steps.
- `row_frontA` reads the front entry of a `psA` row: presence `Unit` or `Bool`, the field in the fragment, and `rsz` is `S (tsz T + rsz R')` when the front is present and `rsz R'` when it is absent. The absent case is why the induction's measure must change: an absent front removes no size, so `rw_arm` cannot take its two recursive calls from `rsz (apR Sg R1) < S m` alone. The measure needs the entry count as a second component (`cnt` of `GoatCompleteSide.v` counts the present entries of a label).
- `na_nf`, `na_drop_abs`: a type with no syntactic `Bool` presence (`na`) is its own normal form under `nfT`/`nfR` and `drop_abs`. This is the `psA` form of `ps_nf`: `ps` implied `na` through `pres_not_abs`, `psA` does not, so the unifier at `psA` has to carry `na` of its types through `PkgA` (not proved: a step that binds a presence variable to `Bool` puts the constant in a presence, so `PkgA` cannot promise `na` of the images unconditionally).

What stops the unifier at `psA`, stated as the next stage's first task and not attempted: `rewrite_row_spec`/`rewrite_row_front` (`GoatCompleteRewrite.v`) assume the entry of the label that `Sg R2` has is not absent (`is_abs P0 = false`, the `Surf` predicate). With an absent front the rewrite has to be read for an entry that is absent in `Sg R2`, which can be the closed row's `Bool` presence, a `Maybe` entry whose presence `Sg` sends to `Bool`, or (if the front label recurs later in `R1'`) a present entry further in; the last is expected to need `cnt`: `req_abs` drops an absent entry only when its rest lacks the label, so an absent front followed by a present entry of its label is not removable, and the two rows have to agree on the number of present entries of the label (not proved here). So `rewrite_row_spec` needs an absent-entry alternative, and `rewrite_row_total` needs the guard hypothesis of pair (i) in place of `side_guard_passes`.

**Statement A's hypotheses after 7.8l.** The ratified list, as live hypotheses of the unifier at `psA` (none is vacuous any more, because `ps` excluded every absent entry):

1. `side_blocks_absent` (guard pair): the front entry of `R1` is absent through a presence variable and the tails of `R1` and `R2` share a row variable, which the guard `side_av` refuses though `Sg` unifies them.
2. `bind_row_blocks_absent_tail`: a row variable `r` is bound to a row ending in `r` whose entries `Sg` makes absent; the occurs check of `bind_row` reads the tail as an occurrence.
3. `bind_prop_blocks_absent`: a type variable is bound to a record that holds it behind an entry `Sg` makes absent; the occurs check of `bind_prop` refuses it.
4. `field_blocks_absent`: two entries of one label, both absent under `Sg`, whose field types are variables `Sg` keeps apart; W unifies the fields before the presences are settled.
5. `fld`'s first half (`apT S P = Bool -> sat D1 k (apT S T)`): `req_absf` frees the field's image but `push_sort` still checks the field's structure, so it is provable only for a field that is a variable, at sorts `Any` and `Eq`.

Pairs 2 and 3 are stated by `po`/`pos` of `GoatCompleteOcc.v` (an occurrence under a present entry only). `fld`'s second half (the presence variable at `Numeric`) is carried by `NN`/`Drow`, as before.

*Stage 7.8m (partial; `GoatCompleteRewriteA.v`, `GoatCompleteAbsPreds.v`).* The architect's ruling for 7.8l (option B: the absent pairs and `fld`'s first half are predicates on `Sg` that pull back along a step; `psA` unchanged) is carried out for the parts that can be, and the unifier at `psA` is not started. Nothing that already compiled changed.

- *`rewrite_row` at an absent front* (`GoatCompleteRewriteA.v`). `SurfA l T0 Q` says `Q` presents `l` absent with field `T0`; `rewrite_row_var_absent`, `rewrite_row_specA` and `rewrite_row_frontA` are `rewrite_row_var_canon`, `_spec` and `_front` for it. The walk takes the field `T0` (the front's field image) as a parameter: an entry for another label in front of the presentation keeps its presence and may be given the field `T0` (`req_absf`), so `SurfA_ext`/`SurfA_maybe` carry the field through. The closed end binds the fresh field variable to `T0` (the entry is read away by `req_abs`). At a row variable the fresh field variable has the sort of the variable, which `rsat` does not constrain for an absent entry, so the walk takes the sort hypothesis `HF` (`sat D1 (rk_sort (drk D r)) T0` for each row variable of `R` that does not lack `l`): this is `fld`'s first half, as a hypothesis of the rewrite. The output is `req (apR S2 R') R0` and either presence and field agree or `apT S2 P'` is absent. `cnt` was not needed here: `row_cancel` equates the rests of two presentations of one label whatever their presences, so an absent front followed by a present entry of its label cancels like any other.
- *Occurrence predicate* (`OccT`/`OccR`). `ao` is an occurrence outside a presence position; `OccT S T` says every variable that has one also has one under present entries (`po`/`pos` of `GoatCompleteOcc.v`). `ps_occ`: every entry present implies it. `occT_pull`/`occR_pull` (through `po_pull`, `pos_pull`, `ao_ap`): `OccT Sg T` gives `OccT S2 (apT s T)` given, for each atom of `T`, `Sg` equals `S2` after `s` and the atom's image satisfies `OccT`/`OccR` at `S2`. The consumers (`bind_row_pres_complete`, `bind_prop_pres_complete`) take `r in frv R -> pos ...` and `a in ftv T -> po ...`; a presence-only occurrence of `a` in `T` is refuted by `psA` (its image is `Unit` or `Bool`, `T` is not a variable), which is a consumer-side lemma not proved here.
- *`fld`'s first half* (`af`/`afr`). An entry `S` makes absent has a field with the sort `Eq` (so `Any` too). `psA_fld`: with `psA` and `af`, `fld DT S k T` holds at `Any` and `Eq`. `af_pull` pulls it back; `ps_af` shows it is vacuous at `ps`.
- *The package* `PkgB` = `PkgA` plus, for each old atom, its image satisfies `OccT`/`af` (row atoms: `OccR`/`afr`) at `S2`. `Pkg_PkgB`, `PkgB_id`, `PkgB_comp` are proved. DECISION NEEDED: `PkgA` alone cannot pull the predicates back, because a variable in an image may sit behind an entry `S2` makes absent, and `PkgA` says nothing of the occurrences in images. The unifier at `psA` therefore has to return `PkgB`; its steps (`pkg_close_T`/`_R`, `pkg_bind_prop`, `pkg_bind_row`, the rewrite) must show the images they build satisfy the two predicates, and the fresh atoms they introduce do.
- *The two pairs that do not pull back.* `SideOk` (pair 1) and `FieldAgree` (pair 4) are stated for a pair of rows and shown vacuous at `ps` (`ps_sideok`, `ps_fieldagree`). They are about the syntax of the two rows at one call (a shared tail variable, the first entry of a label in the second row), and an earlier step can make two tails coincide that the top-level rows keep apart (`q1 := r0`, `q2 := r0`), or bind a tail to an entry whose field `Sg` keeps apart; `PkgA` records neither. DECISION NEEDED: carry them as a predicate on the pair of rows the recursion calls (so the induction states them at every call and the step lemmas establish them for the rows of the next call), or replace them with a statement about `Sg` alone, which needs the intermediate pairs to be unifiable without the guard.
- *The measure.* The plan's `(rsz, cnt)` does not decrease at an absent front: the front's size is 0, and `cnt` counts present entries, so it does not change either. DECISION NEEDED: a second component that counts entries including the absent ones in a form `req` preserves (the sum of `length (ents l R)` over the labels) still stays equal when the rest of the front lacks its label, since `req_abs` drops the entry from the normal form; so the induction at `psA` needs a syntactic count of the first row's entries together with the observation that the rows of the recursive call are substituted images of the rests. Not worked out here.

*Stage 7.8n (partial; `GoatCompleteBindA.v`).* The unifier's leaves at `psA` are done; the induction is not, and three obstructions block it. Nothing that already compiled changed.

- *Proved.* `psA_ftv_ao`/`psA_frv_aor` and the consumer lemmas `occT_ftv_po` (`a ∈ ftv T → po`, from `OccT` and the refutation of a presence-only occurrence: its image is `Unit` or `Bool`, the head of a non-variable type is not) and `occR_frv_pos`. `ren_psA_T/_R`, `ren_occ_T/_R`, `pkg_close_TB/_RB`. `pkg_bind_propA` (both sort cases) and `pkg_bind_rowA` return `PkgB`; hypotheses beyond the `ps` versions: `OccT`/`OccR`, `af`/`afr`, `na T = true`, and for rows `abs_vars (drk D r) R = nil`. `rw_shapeA`, `rw_factsA`, `pkg_rewriteA`: the rewrite of the second row at an absent front (success from `SideOk` through `rewrite_row_total`, the sort hypothesis from `afr_head` and `Drow`, `rewrite_row_frontA`), returning `PkgA`, the front as `Bool`/field-equal or both absent, and equal rests.
- *Obstruction 1: `PkgB` cannot be returned by the rewrite.* A row variable whose kind lacks the label is bound to `l^Bool: a; r'` with fresh `a`; `a` occurs only behind an entry `S2` makes absent, so `OccR S2` of the image fails (`occR_fresh_absent`). Ruling 1 ("fresh atoms satisfy `OccT`/`af`") does not hold. DECISION NEEDED: restrict the predicate to atoms that can still be bound against a type that holds them (needs an invariant on the run), or accept `PkgA` at the rewrite and carry `OccT` only for atoms of the original inputs.
- *Obstruction 2: the measure.* A syntactic entry count of the first row does not decrease along a call: the unification of the fields can bind the tail of the rest to a row with entries. The measure `rsz (apR Sg R1)` is invariant under `req` but does not decrease at an absent front whose rest lacks its label. DECISION NEEDED: a measure over the run, or a named hypothesis bounding the entries the field unification adds to the first row's tail.
- *Obstruction 3: `na`.* `absent_clash` (and the forced branches of `bind_prop`/`bind_row`) apply `bool_sub`, giving a syntactic `Bool` presence that `nfR` keeps when the label recurs later; `bind_prop0` then reads `ftv_live` and not `ftv`. `PkgB` does not promise `na`. Under `FieldAgree` the `absent_clash` branch is not needed by completeness (the fields unify), but the `na` hypothesis of the leaves has to come from somewhere. DECISION NEEDED: add `na` of the images to the package, or reason with live atoms.
- `SideOk`/`FieldAgree` are not re-established step by step (the guard-blocked pair arises at intermediate calls); the fallback is the global hypothesis `forall S R1 R2, psAr S R1 -> psAr S R2 -> req (apR S R1) (apR S R2) -> SideOk S R1 R2 /\ FieldAgree S R1 R2`.

**Statement A's hypotheses after 7.8n.** Unchanged from 7.8l: `side_blocks_absent`, `bind_row_blocks_absent_tail`, `bind_prop_blocks_absent`, `field_blocks_absent` (as `SideOk`/`FieldAgree` and `OccT`/`OccR`), `fld`'s first half (as `af`); plus the leaf hypotheses `na` and `abs_vars = nil` above.

*Stage 7.8o (partial; `GoatCompleteArmA.v`).* The induction is not assembled. Assembling it under the ratified decisions hit a fourth obstruction that the decisions do not cover, and no theorem was shipped on a hypothesis that is false in general. Nothing that already compiled changed.

- *Proved.* `pkg_rewriteU`: the rewrite of the second row for a **present** front at `psA` (`pkg_rewrite` with `rw_shapeA`/`rw_factsA` and `PkgA`; `rewrite_row_complete` already needed no `ps` of the second row). `nf_at` and `nf_pf_psA`: `nfR D`/`nfT D` keep a row in the fragment over the same atoms with presences `Unit` or `Bool` under `S`.
- *Obstruction 4: the recursive rows are normalized at a kind environment, and the invariant is plain `req`.* `unify_rD` recurses on `nfR D2` of the substituted rests, and `nfR D2` drops an entry whose presence is the **syntactic** `Bool` when `D2` says its rest lacks the label (`rlacksD`, by a row variable's kind). Under `ps` no presence is syntactically `Bool`, so `ps_nf` made `nfR` the identity and the plain invariant `req (apR Sg R1) (apR Sg R2)` survived the recursion. At `psA` it does not. Counterexample: `D r` lacks `l`; `Sg r = q` with `q` a variable; `Sg r'' = l^Bool: c; q`; `X1 = l^Bool: a; r`, `X2 = r''`, `Sg a = c`. Then `req (apR Sg X1) (apR Sg X2)` holds (both are `l^Bool: c; q`), every fragment, sort and kind hypothesis holds, and the call is on `nfR D X1 = r` and `nfR D X2 = r''`, where `req q (l^Bool: c; q)` is not derivable, because `req_abs` drops an absent entry only when its rest lacks the label syntactically (`rlacks`, which is `false` for a row variable). The pair is unifiable and W succeeds (it binds `r''` to `r`); what fails is the plain-`req` precondition of the induction hypothesis, and of `pkg_rewriteA`, `pkg_bind_propA` and `pkg_bind_rowA`, which take plain `req`/`teq`. So a global hypothesis "normalizing preserves plain `req` of the images" is false, and a theorem taking it would be vacuous. The syntactic `Bool` presences it needs are not exotic: the absent arm itself creates them (the presence unifier binds a presence variable to `Bool`), and a row variable whose kind lacks the label is rewritten to `l^Bool: a; r'`.
- *What the decisions need in addition.* Decision 3 ("not maintaining `na`") is not enough: with `na` lost, `nfR` is not the identity, and the invariant has to be `reqD` (the kind-aware conversion, `req` of the two `nfR DT` forms), which is what `nfR_ap_nfR` and `GoatCompleteRewrite.v`'s comment on it anticipated. DECISION NEEDED, three options: (A) carry `reqD DT (apR Sg R1) (apR Sg R2)` and `teqD` in `UT`/`UR` and restate `rewrite_row_spec`/`_front`/`_specA`/`_frontA`, `pkg_rewriteU`/`pkg_rewriteA` and the two binding leaves at it (the `row_cancel` step then has to cancel `nfR DT`-normal forms, which drop the front entry exactly when the rest lacks its label); this is the faithful route and is a foundation rewrite of 7.8n and 7.8m; (B) restrict statement A by a named hypothesis `NoLacks` (no row variable's kind lacks a label), under which `rlacksD` is `rlacks` on the rows that matter and `nfR` is plain-`req`-neutral (needs `NoLacks` through `bind_row`/`rewrite_row`'s `rupd`, and removes `x.l` on a polymorphic row from statement A, which is a cut to statement A and not a proof detail); (C) change W so that `nfR` drops by syntax only. I chose none: A is the owner's "foundation rewrite", B changes what statement A says, C changes the checker. I recommend A.
- *Smaller findings for the assembly, not yet built.* (i) `pkg_rewriteA`'s output (`teq (apT S2 P') Bool /\ teq (apT S2 T') (apT Sg T)` or `is_abs (apT S2 P')`) does not say the fields agree in the second case; `FieldAgree` supplies it only for an entry the rewrite *found* in the second row (`s0 = sid` and `P'`, `T'` are that entry), so the output has to be strengthened with a shape fact (found / fresh at `Empty` / fresh at a row variable) before the field unification can be called. (ii) The measure: `rw_arm`'s `rsz (apR Sg R1') < m` does not hold at an absent front; the named hypothesis of decision 2 is best stated as a function `cb : sub -> row -> row -> nat` with `cb S4 R1c R2c < cb Sg R1 R2` at an absent front, over `PkgA Sg n (scomp s1 (scomp sp s0)) D2 n3 S4` and `R1c = apR (scomp s1 (scomp sp s0)) R1'`, and a lexicographic `(rsz, cb)` measure; a present front still decreases `rsz`. (iii) `OccT`/`af` of the recursive rows: the rows of the next call contain the rewrite's fresh atoms (through `s0` applied to the rests when the rewritten row variable also occurs in a field of the first row), and `PkgA` does not carry `OccT` for them (`occR_fresh_absent`), so decision 1 leaves the recursive call's `OccT`/`OccR` hypotheses without a source; they are the same global predicate as pairs 2 and 3, and need either the global named hypothesis `forall S T, pf T -> psA S T -> OccT S T` (false whenever a variable sits only behind an absent entry, so it too is vacuous as a global statement) or the pull-back at a package that records fresh atoms' occurrences. Both (i) and (iii) are inside the work option A rebuilds.

**Statement A's hypotheses after 7.8o.** Unchanged from 7.8n; no theorem was closed, so none is added.

*Stage 7.8p (investigation only; `checker/tests/absent_entries.rs`; no proof change).* The owner's rules (finish statement A in Coq, no permanent premises, verdicts independent of order) require checking each of 7.8l's four "cannot be proved away" pairs against the real checker before building on it. The finding is that three of the four pairs are programs the rules type and the checker refuses. By the owner's rule that is a checker completeness bug to fix in the checker and the proofs together, so the (A) rewrite below is **not started**: the fix changes what `rewrite_row`, `bind_row` and `bind_prop` must model.

| Pair | Smallest goat program | Rules | Rust checker |
| --- | --- | --- | --- |
| 2 (`bind_row_blocks_absent_tail`) | `f = program(u) do a = {...u, l0: 1}; {l0, ...r} = a; if true then u else r done done` (statements on separate lines). `u : {l0^p: Number, ρ}`, `r : {ρ}`, `ρ` lacks `l0`. | typed: `p := Bool`, `ρ` unchanged | refused, "this record would have to contain itself" |
| 1 (`side_blocks_absent`) | Two parameters, `a = {...u, l0: 1}`, `b = {...w, l1: 1}`, `{l0, ...ra} = a`, `{l1, ...rb} = b`, `if true then ra else rb`, then `if true then u else w`. After the first join `u : {l0^p: Number, ρ}`, `w : {l1^q: Number, ρ}`, one tail `ρ` that lacks both labels. | typed: `p := Bool`, `q := Bool` (`ρ` free) | refused, same message, in either statement order |
| 3 (`bind_prop_blocks_absent`) | `k = program(s) do {...s, next: s} done` then `k({a: 1})`. `s : {next^p: T, ρ}` with `T = s`'s own type. | typed: `p := Bool`, `T = {a: Number}`, result `{next: {a: Number}, a: Number}` | refused, same message (the deliberate test `a_spread_that_stores_its_own_base_is_a_plain_error` in `spread_update.rs` expects this) |
| 4 (`field_blocks_absent`) | `x = {...p, a: u}; y = {...q, a: v}; z = if true then p else q done; u + 1; if v then 1 else 2 done` and its reordering | typed: both presences `Bool` | accepted, the same verdict in both orders |

Why pair 4 is fine and the others are not. `override_field` holds the equation "the entry's field is the new value's type" until the presence settles (`Held`), so the entry's own field variable stays unconstrained and the join of the two entries identifies two free variables. The two clashing types attach to `u` and `v`, the held equations then force the presence absent. No user program was found that constrains an open entry's field variable directly, so W's unification of the fields is harmless for what the checker produces; `field_blocks_absent` stays a statement about a substitution the checker never makes. Pairs 1 and 2 share a cause: `Unifier::unify_row` binds the row variable's `lacks` labels (which sets the presence of an entry absent) and then runs `occurs_row_deep` on the row it computed before, which still counts the entry as an occurrence. The fix is to read the row again after `lack` (drop the entries whose presence is now absent) before the occurs check, or to skip an occurrence behind a presence bound absent. Pair 3 reaches the type-variable walk (`occurs_deep`) the same way, which was read from the code and not isolated, and it also carries a design question.

*Resolved in stage 7.8q (below): the owner's standing rule (#667) makes a wrongly refused program a checker bug, so the occurs checks were fixed, in the checker and in W together.*

*Stage 7.8q (the three refused pairs fixed; `unify/src/unifier.rs`, `checker/src/infer.rs`, `proofs/GoatInfer.v`, `GoatInferUnify.v`, `GoatInferGuard.v`).* **Rust.** `occurs_in_row` skips the field of an entry whose presence resolves to `Bool` (absent). The `unify_row` variable arm re-reads the row after `lack` (`resolve_spine`, which drops the entries `lack` just made absent) before the occurs check, and returns when the row it binds is the variable itself: that was the whole cause of pairs 1 and 2, the occurs check read the row computed before `lack`. For pair 3 the spread no longer bypasses `hold` when the field mentions the record's own row variable (`override_field`), and `decide_held`, which treats a presence the environment does not mention as possibly present, decides it absent instead of unifying the field when the equation would be cyclic and the entry's rest lacks its label (`must_be_absent`); if the presence is present (`k({a: 1, next: 2})`) the equation is applied and refused as before. `a_spread_that_stores_its_own_base_is_a_plain_error` became `a_spread_that_stores_a_base_without_the_field_nests_it` (`{next: {a: Number}, a: Number}`), and `k({a: 1, next: 2})` is still refused. The verified `occurs_plain`/`occurs_row_plain` are unchanged: a hit there escapes to the code above, so they only see fewer programs than the checker accepts, and `proofs/verus/run.sh` stays at 0 errors.

**W.** `rewrite_row`'s guard blocks the tail of the first row only when that variable does not lack the label (a variable that lacks it is bound to an absent entry, which drops out of the rest). `unify_tD`/`unify_rD` bind through `bind_propD`/`bind_rowD`, which try `bind_prop`/`bind_row` first and, when they refuse, bind the presence variables that make the entry absent to `Bool` (`bind_row_nf`: the entries for labels the variable lacks, as `abs_vars`; `bind_prop_nf`: the entries of a record whose field mentions the variable, `occ_pres`), normalize at `D` (`nfR`/`nfT`, which drop the absent entries) and bind that. Soundness is `bind_rowD_sound`/`bind_propD_sound` (up to `reqD`/`teqD` at the environment returned, through `lift_reqD`/`lift_teqD` and `reqD_nf`/`teqD_nf`) and `bind_rowD_gsub`/`bind_propD_gsub`; `rewrite_row_sound` and `rewrite_row_gsub` only drop a case. The plain unifier (`unify_t`/`unify_r`/`unify_k`) is unchanged. The differential corpus holds the three programs (pair 2 and its mirror, pair 1 in both statement orders, pair 3) and compares at 0 mismatches. Pair 4 needed no change: the checker accepts it and W agrees.

**7.8q status.** Closed: the checker change, W's soundness and `gsub` for the new binders, the differential corpus (0 mismatches), `make -C proofs ci`. The completeness files follow the changed definitions without a new theorem: `rewrite_row_var_av` (a variable the guard passes is one `av` does not name, or one that lacks the label, for which the guard never reads `av`), `bind_propD_of`/`bind_rowD_of` (a `bind_prop`/`bind_row` success is a `bind_propD`/`bind_rowD` success), `bind_propD_rf` (on a record-free type `bind_propD` is `bind_prop`), and `RS_bind_rowD`/`RS_bind_propD` (the no-variant fragment). Open, stated precisely:

1. `side_blocks_absent` now carries the hypothesis `rk_lacks (drk D r) 0 = false`. Without it W unifies the pair (the variable lacks the label, so the guard lets it through), so the theorem only describes a variable that does not lack the label. `bind_row_blocks_absent_tail` is stated for `bind_row` alone; `unify_rD` accepts that pair through `bind_row_nf`. `bind_prop_blocks_absent` is about `bind_prop` and is unchanged; `bind_prop_nf` is the path that accepts it. None of the three is a premise of a completeness theorem that was closed; each is still a premise of the open statement A.
2. The 7.8m predicates `OccT`/`OccR` and the hypotheses `side_blocks_absent`/`bind_row_blocks_absent_tail`/`bind_prop_blocks_absent` of statement A (`GoatCompleteAbsPreds.v`, `GoatCompleteBindA.v`) are not removed. They say the occurs check `occT`/`occR` of `bind_prop`/`bind_row` finds nothing in the unifier's image; W now has a second route (`bind_propD`/`bind_rowD`) that does not need that, but the completeness induction (`unify_tD_complete_fullA`/`unify_rD_complete_fullA`) is not assembled, so there is nothing yet to discharge them against. Retiring them means reading the leaves `bind_prop_complete`/`bind_row_complete` through `bind_propD`/`bind_rowD` at `teqD`/`reqD`: the first route, when `occT`/`occR` is false; the second, when the only occurrences sit in entries the unifier makes absent, with the `abs_vars`/`occ_pres` presences decided `Bool` and `nfR`/`nfT` dropping the entries.
3. `bind_prop_nf` drops only the entries of the top record whose field mentions the variable (`occ_pres`), and only those whose rest lacks the label at `D` (`nfT`); the checker skips an absent entry anywhere. A program whose cycle sits behind an absent entry of a nested record is accepted by the checker and refused by W; none is in the corpus, and no ticket's program needs one.

*Stage 7.8r (partial; `GoatCompleteRewriteD.v`, `GoatCompleteArmD.v`; option (A) of 7.8o, first slice).* The rewrite of the second row restated at the invariant `reqD DT (apR Sg R1) (apR Sg R2)`. Nothing that already compiled changed; the plain lemmas stay, so every consumer builds.

- *A present front needs no new walk.* `nfR` only drops absent entries, so `SurfP l (nfR D X) -> SurfP l X` (`SurfP_of_nf`) and `rewrite_row_spec` applies; `rewrite_row_specD` is that, with plain `req` conclusions (stronger than `reqD`). `rewrite_row_completeD` reads the front off two `reqD` rows (`row_cancel` on the normal forms): `apT S2 P' = Unit`, `teqD DT (S2 T') (Sg T)`, `reqD DT (S2 R2') (Sg R1')`, with the factorization of `Sg` through the step still plain. `side_guard_passesD` (through `leijen_tailD`, which counts present entries of the normal forms, `cnt_raw_nf`) shows the guard never blocks a `reqD` pair with a present front. `pkg_rewriteUD` (`GoatCompleteArmD.v`) is `pkg_rewriteU` at `reqD` and returns `PkgA`.
- *An absent front is where `reqD` differs from `req`.* A row variable whose kind lacks the label is bound to an absent entry in front of itself; that is `reqD` to the image the variable had (`reqD_absD`) and not `req` (`req_abs` needs a syntactic lack). `AbsD D l T0 Q` says `Q` presents the label absent with field `T0`, or lacks it. `rewrite_row_var_absentZ` replaces the variable's image by a row `Z` that is `reqD` to it (its normal form, or the image behind an absent entry) and reuses `rewrite_row_var_complete`; `rewrite_row_specAD` is the walk, `rewrite_row_frontAD` reads the entry off (`reqD_maybe_inv`: rests `reqD`, presences and fields agree or both absent). The factorization of the row variables is `reqD` at the output, so the walk compares fields through `ap_factorD`/`ap_cong_onD` (congruence of `teqD` under a substitution).
- *Finding: `teqD` does not see inside a tag group.* `teqD` is `teq` of normal forms and `nfT` leaves a `Grp` alone, so the congruence needs `ngT`/`ngR` (no `Grp` in the fields compared). The unifier compares group contents with the plain `unify_t`, so a lacking row variable inside a group is a real difference, not a proof artifact. DECISION NEEDED: either statement A carries `ngR` on the rows the rewrite walks (a premise on `Grp` fields next to a row variable that lacks the label), or the plain-teq factorization is kept inside groups by an invariant on the run. I took the first, as a hypothesis of `rewrite_row_specAD`/`_frontAD` only.
- *`bind_prop_nf` depth.* The induction needs the deep version only for a cycle behind an absent entry of a nested record (7.8q item 3); none of the leaves restated here reads it, so it is not fixed.

**Statement A's hypotheses after 7.8r.** Unchanged: no occurrence hypothesis is discharged (the binding leaves are not yet restated at `bind_propD`/`bind_rowD`), and `ngR` is the one new premise, on the absent-front walk.

**Remaining after 7.8r.** (1) `PkgD` (`PkgA` with `teqD DT`/`reqD DT` in the factorization), with `psA_pullD`, `pkg_apD_T/R`, `PkgD_comp`, `PkgA_PkgD`; (2) `pkg_rewriteAD` (`pkg_rewriteA` at `reqD`, using `rewrite_row_frontAD`, `AbsD_of_reqD`, and a `rw_factsA` over `PkgD`); (3) the binding leaves at `teqD`/`reqD` (`pkg_bind_propD`/`pkg_bind_rowD` through `bind_propD`/`bind_rowD`: the first route when `occT`/`occR` is false, the second through `bind_prop_nf`/`bind_row_nf` otherwise, which retires `OccT`/`OccR`, `side_blocks_absent`, `bind_row_blocks_absent_tail` and `bind_prop_blocks_absent`); (4) the induction (`unify_tD_complete_fullA`/`unify_rD_complete_fullA`) with the measure of 7.8o (ii); then everything under "after 7.8o".

*Stage 7.8s (partial; `GoatCompletePkgD.v`, `GoatCompleteArmAD.v`, `GoatCompleteBindD.v`; option (A) of 7.8o, second slice).* Items 1 and 2 of 7.8r's list are done and item 3 is done for its first route only. Nothing that already compiled changed.

- *`PkgD`* is `PkgA` with `teqD DT`/`reqD DT` in the factorization of the old substitution. `PkgA_PkgD` and `PkgD_id` are immediate; `psA_pullD` is `psA_pull` with the presence read through `teqD_Unit_inv`/`teqD_Bool_inv`, and `pkg_apD_T/R` follow as for `PkgA`.
- *The group premise moves from `ngT` to `gokT`.* A type's factorization through a step needs `ap_cong_onD`, and `teqD` does not look inside a tag group, so 7.8r's `ngT` excluded groups altogether. `gokT S S' T` asks only that every group of `T` has contents `teq` under `S` and `S'` (`ngT_gok`: no group meets it for nothing), and `ap_cong_onG` is `ap_cong_onD` under it. `pkg_facD_T/R` and `PkgD_comp` take `gokT` on the types they pull back (for `PkgD_comp`: `gokT S2 (scomp S3 s2)` on the images `sT s1 x`, `gokR` on `sR s1 q`). That premise is the run invariant 7.8r asked for, stated at the point it is used; the induction owes it. It holds when no group occurs, and for a group it says the plain `unify_t` call on the contents (the unifier's `Grp` arm) gave a plain-`teq` factorization.
- *`pkg_rewriteAD`* is `pkg_rewriteA` at `reqD DT`, through `rewrite_row_frontAD`, `AbsD_of_reqD` and `rw_factsD` (`rw_factsA` over `PkgD`). It returns `PkgD`: the type variables factor plain, the row variables `reqD`. It keeps `SideOk` and takes `ngR R2` (the local premise of `rewrite_row_specAD`), so `ngR` still does not reach statement A.
- *`pkg_bind_propD`/`pkg_bind_rowD`* are `pkg_bind_propA`/`pkg_bind_rowA` through `bind_propD_of`/`bind_rowD_of`, with the package also as `PkgD`. They keep `OccT`/`OccR`, `na`, `abs_vars = nil` and the plain `teq`/`req` of the bound variable. **The second route is not done, and it is not a restatement.** `bind_prop0_sorted_complete` and `bind_row0_sorted_complete` are proved from a plain `teq` of the variable with its type; at `teqD` they have to be re-derived (the factorization of the bound variable is then only `teqD`, so the renaming argument of `pkg_close_TB`/`pkg_close_RB` needs `gokT` on the bound type). `bind_prop_nf`/`bind_row_nf` then need an invariant the run does not yet carry: an entry the old substitution makes absent has a rest that the environment `D` (not only `Sg`) says lacks its label, because `nfR D` drops an entry only then. That is where `bind_prop_blocks_absent`/`bind_row_blocks_absent_tail` live, and it is a statement about `D` against `Sg` that no package here records.
- *`ngR` investigation.* Eleven programs that put an absent or lacking row inside the payload of an inferred tag (`tag Box = Wrap(_)`, spreads inside `Wrap(...)`, the 7.8p pairs with `Wrap` around one side) were run through the checker. Those that type are accepted and those that fail fail for a reason the rules agree with (a field present on both sides, a record that has the label put back where `...` took it out, a closed `{}` against a record with the label). None is a program the rules type and the checker refuses, so W was not changed. This does not prove the invariant: that is the induction's job.

**Statement A's hypotheses after 7.8s.** Unchanged: `side_blocks_absent`, `bind_row_blocks_absent_tail`, `bind_prop_blocks_absent`, `field_blocks_absent` (as `SideOk`/`FieldAgree` and `OccT`/`OccR`), `fld`'s first half (as `af`), `na` and `abs_vars = nil` at the leaves. New local premises, none yet in statement A: `ngR` (on the absent-front walk and `pkg_rewriteAD`) and `gokT`/`gokR` (on `PkgD_comp` and `pkg_facD`), both owed by the induction.

**Remaining after 7.8s.** (3) the second route: `bind_prop0_sorted_complete`/`bind_row0_sorted_complete` at `teqD`/`reqD`, the `D`-lacks invariant above, `bool_sub` threaded through `RenN` for `bind_row`; this retires `OccT`/`OccR` and the three `*_blocks_absent` hypotheses. (4) the induction (`unify_tD_complete_fullA`/`unify_rD_complete_fullA`) with the measure of 7.8o (ii), returning `PkgD`, and discharging `ngR` and `gokT` from the run: the contents of a group come from plain `unify_t` (`unify_t_complete`), which gives a plain factorization for the variables of the contents. Then everything under "after 7.8o".

*Stage 7.8t (partial; `GoatCompleteBindE.v`, `GoatCompletePkgE.v`, `GoatCompleteBindN.v`; option (A) of 7.8o, third slice).* The second route of the binding leaves, at the level of `PkgD`. Nothing that already compiled changed; no Rust change.

- *The leaves were already at `teqD`/`reqD`.* `bind_prop0_sorted_complete`/`bind_row0_sorted_complete` take `teqX bx`/`reqX bx`, so `bx = true` is the `teqD`/`reqD` reading; what 7.8s called a re-derivation is the renaming closure. `pkg_close_TD`/`pkg_close_RD` (`GoatCompleteBindE.v`) are `pkg_close_TB`/`pkg_close_RB` at `teqD DT`/`reqD DT` returning the `PkgD` clauses (no `OccT`/`af` outputs). A renamed type needs no `gokT`: the renaming sends every old atom to a variable or `Float`, so `psA_pullD` reads only the `teqD` of the images.
- *First route without `OccT`/`OccR`.* `pkg_bind_propE`/`pkg_bind_rowE` take the plain occurs check (`a notin ftv_typ T`, `r notin frv_row R`) in place of the occurrence predicates and return `PkgD`. `bool_sub` is threaded through the renaming for a row whose `abs_vars` is not `nil` (`bind_row0_unfold_gen`, and `pkg_close_RD`'s second clause: a presence variable `bind_row0` sent to `Bool` has image `Bool`, and `bs_ftv_out` keeps it out of the renamed row); `NNA` for such a variable follows from `sat DT (D p) Bool`, since a sort `Bool` satisfies is not `NQ`.
- *The D-lacks invariant, `PkgE` (`GoatCompletePkgE.v`).* `ldT D S T`: every entry of `T` that `S` makes absent has a rest `D` says lacks its label (`nfR D` drops an entry only then). `PkgE D Sg n s D' n' S2` is `PkgD` plus `kres`/`rkres` of the step and `ldT D' S2` on the images of the old atoms. `ldT_ap` pulls the invariant back along a step (an absent presence after the step was absent before, `is_abs_pull`; the lack survives the step by `rlacksD_ap`, which needs `rkres D1 D2 (sR s)`), and `PkgE_comp`/`PkgE_id` compose and start it.
- *Second route, type variable (`pkg_bind_propE2`).* The variable `a` occurs in a record type; `bind_prop` refuses (`occT`), and `bind_prop_nf` decides `occ_pres a R` `Bool`, normalizes at `D` and binds. Three facts carry it, all proved: `nf_ap_teqD` (substitution respects `nfT D`: the lack that drops an entry at `D` survives the substitution into `DT`, so `teqD DT (apT Sg (nfT D T)) (apT Sg T)`), `nf_noa` (once the presence variables are `Bool`, `nfR D` drops exactly the entries with `a` in their field, so `a` is out of the normal form), and `PkgD_bs` (deciding `Bool` presence variables that `Sg` already sends to `Bool` changes nothing). Hypotheses: `topabs Sg a R` (every occurrence of `a` is in the field of an entry whose presence variable `Sg` sends to `Bool`), `ldtop D a R` (those entries' rests lack at `D`; `ldtop_of_ldR` derives it from `ldR`, hence from `PkgE`), and `na` of the normalized row.
- *Second route, row variable (`pkg_bind_rowE2`).* The tail occurrence: `r` is the tail of `R` behind entries for labels its kind lacks (`spine_lacks`, the well-kindedness of the spine in `D`). Size shows every such entry absent (`spine_pos`, `spine_allabs`, through `bind_row_occ`), `bind_row` refuses (`bind_row_tail_none`), and `bind_row_nf` reduces the row to the variable itself and returns `bool_sub ps` at the same `D`, `n`, `Sg`.

**What 7.8t retires.** `OccT`/`OccR` are premises of none of the new leaves, and the packages they return carry no occurrence component (`PkgD`/`PkgE`). `bind_row_blocks_absent_tail` is replaced, for the tail occurrence, by `spine_lacks`, which is not a statement about `Sg`: it is the well-kindedness of the row in `D`. `bind_prop_blocks_absent` is replaced, for an occurrence in the fields of the top record's entries, by `topabs`/`ldtop`. None is removed from statement A itself, because statement A is not restated until the induction exists (item 4). `side_blocks_absent` and `field_blocks_absent` are about the rewrite and the field condition, not the binding leaves, and stand.

**What 7.8t does not close.**
1. *The deep occurrence (7.8q item 3) is a gap in W, not in the proof.* `occ_pres` reads only the top record's entries. If `a` sits behind an absent entry of a nested record, and the enclosing entry is present, `bind_prop_nf` decides nothing for the nested presence variable and `bind_prop` then refuses; if the enclosing entry's presence is a variable `Sg` sends to `Unit`, `occ_pres` would decide it `Bool`, which is wrong for `Sg`. `bind_prop_nf` also returns `None` on a type that is not a record, so an arrow whose record argument has an absent entry mentioning `a` is refused. DECISION NEEDED: deepen `bind_prop_nf` so it cuts each occurrence at its deepest absent-capable entry (a presence variable stays a variable when a deeper cut exists, so the result is the most general one) and descends through arrows. That is a change to W (`GoatInfer.v`) and to `bind_propD_sound`/`bind_propD_gsub`; the checker already accepts these programs. I did not make it, since it changes what the verified algorithm does and redoes the soundness lemmas. `topabs` is exactly the shallow case.
2. *Row occurrence in a field.* `abs_vars` lists only the presence variables of entries for labels the kind lacks, so a variable in the field of an absent entry for another label is not cut. Only the tail occurrence is done.
3. *`na` of the normalized type is a premise.* Types reach a binding unnormalized (the unifier normalizes at a `Record`/`Record` comparison only, not under an arrow), so a syntactic `Bool` presence can reach `bind_prop0`. Under `ldT` of the whole type the normal form has none, but that needs the contents of a `Grp` handled (`nfT` does not enter them), so it stays the premise `nar (nfR D (apR (bool_sub ps) R)) = true`.
4. *Producers of `PkgE`.* `PkgE` is defined and composes, but no step returns it yet: each step must show `kres`/`rkres` of its own substitution and `ldT` of its images (bind, both routes, and `pkg_rewriteAD`).
5. *The induction (item 4) is not started.*

**Statement A's hypotheses after 7.8t.** As after 7.8s for statement A itself. New local premises, none yet in statement A: `topabs`/`ldtop` (type second route), `spine_lacks` (row second route), and the `na` premise of the normalized row.

**Remaining after 7.8t.** (3a) the deep `bind_prop_nf` (decision above) and the row field occurrence; (3b) `na` from `ldT` over the whole type; (3c) the `PkgE` producers; (4) the induction (`unify_tD_complete_fullA`/`unify_rD_complete_fullA`) with the measure of 7.8o (ii), returning `PkgE`/`PkgD` and discharging `ngR` and `gokT` from the run (the contents of a group come from plain `unify_t`). Then everything under "after 7.8o".

*Stage 7.8u (partial; `GoatInfer.v`, `GoatInferUnify.v`, `GoatInferGuard.v`, `GoatCompleteBindN.v`, `GoatCompleteProdE.v`; option (A) of 7.8o, fourth slice).* The architect's ruling on 7.8t item 1 is carried out: W's `bind_prop_nf` is deep, and the second route of the type binding is re-proved at it. No Rust source change.

- *W, deep `bind_prop_nf`.* `occ_ex a T` says `a` still occurs in `T` after every cut; `occ_pres a T` lists the presence variables to decide `Bool`, found at any depth through arrows and records. An entry whose presence is a variable is cut when `a` still occurs in its field after the cuts inside that field (`occ_ex`); otherwise the cuts inside the field stand and the presence variable stays a variable, which is the most general result. An entry that is already absent is skipped, and an entry that is present (`Unit`) is descended into. `bind_prop_nf` now reads an arrow as well as a record. Soundness: `bind_prop_nf_inv` (the shape of a success, one statement for both types) and `occ_pres_ftv` (every cut variable is a variable of the type) are all `bind_propD_sound` and `bind_propD_gsub` read; both proofs got shorter. `GoatCompleteNvU.v` and `GoatCompleteDrk.v` follow the new definition (a record-free type has no cuts and is its own normal form: `rf_occ_pres`, `rf_nfT`).
- *Corpus.* Three HANDWRITTEN programs, all accepted by the checker (`checker/tests/absent_entries.rs` has the nested and the arrow case): `t = {...s, next: x}` makes `s`'s row `next^p: f | r` with the held equation `p => f = type of x`; then `x` is unified with `s` itself (the shallow case), with `{w: s}` (the cycle behind an absent entry of a nested record), and with an arrow whose argument is `s` (the arrow case). The differential compares them with W: 0 mismatches over 50267 programs.
- *Completeness of the type route (3a, 3b).* `pkg_bind_propE2` takes any `T` that is an arrow or a record (`ra`). Its hypotheses replace `topabs`/`ldtop`/`nar`: `occ_ex a T = false` (nothing but cut entries holds `a`), every cut variable is `Bool` under `Sg`, and `ldT D Sg T` (the `PkgE` invariant, now on the whole type). `nf_noa` is the mutual induction on types and rows; `na_nf` derives `na` of the normal form from `ldT`, and so is no longer a premise.
- *DECISION NEEDED: group contents.* `nfT` does not enter a tag group, so an entry `Sg` makes absent that sits in a group's contents survives normalization, and `na` is false there (`ftv_live` reads the contents). `ldT` cannot say anything about it: an image of an old atom may sit in a group's contents, so a clause "no entry of a group's contents is absent" is not pulled back by `ldT_ap`. The remaining premise is `ngc Sg T` (every group of `T` has contents with no entry `Sg` makes absent). It holds when no group occurs, and it is owed by the induction. Options: (1) take it as an invariant of the run and prove it at each step (needs the group contents of every image tracked); (2) make `nfT` enter the contents of a group, which changes `teqD` and so the calculus; (3) accept that a program with an absent row in an inferred payload bound to an outside variable is out of statement A. I chose none; I recommend (1).
- *Producers (3c, partial).* `PkgE_bs` (deciding presence variables `Bool` that `Sg` already sends there) and `pkg_bind_rowE2E` (the row normalizing route, whose substitution is `bool_sub`) return `PkgE`. Not done: the first route of both bindings (`pkg_bind_propE`/`pkg_bind_rowE`) and so the composite type second route, and `pkg_rewriteAD`. The kind facts of a step come from soundness (`GoodU`/`Good_rkres`); what is missing is `ldT` of the image of the bound variable, which needs `pkg_close_TD`/`pkg_close_RD` to say the other images are variables (`ldT_ap` then reads the step itself, since the bound variable is not in its own type).
- *Row field occurrence (3a, second half) not done.* `bind_row_nf` decides only the presence variables of entries for labels the kind lacks (`abs_vars`). A row variable in the field of an absent entry for another label is cut by neither route. The same cut as for types applies (`occ_ex`/`occ_pres` over `frv`, with the row tail as the leaf); it changes `bind_row_nf` and redoes `bind_row_nf_after`, `bind_rowD_sound`/`_gsub` and `pkg_bind_rowE2`. No corpus program reaches it yet.

**Statement A's hypotheses after 7.8u.** As after 7.8s for statement A itself. Local premises of the type second route: `occ_ex a T = false`, the cut variables are `Bool`, `ldT`, `ngc`; of the row second route: `spine_lacks`.

**Remaining after 7.8u.** (3a') the row field occurrence (W and its soundness, then `pkg_bind_rowE2`); (3b') `ngc` (decision above); (3c') the `PkgE` producers for the first routes of both bindings and for `pkg_rewriteAD`; (4) the induction (`unify_tD_complete_fullA`/`unify_rD_complete_fullA`) with the measure of 7.8o (ii), returning `PkgE`/`PkgD` and discharging `ngR`, `gokT` and `ngc` from the run. Then everything under "after 7.8o". Item 4 is not started.

*Stage 7.8v (investigation only; `checker/tests/absent_entries.rs`, `checker/examples/core_corpus.rs`; no proof or Rust source change).* The architect's flag on 7.8u was whether the deepest-cut choice of `bind_prop_nf` is principal. It is not, and neither is any other choice, so the slice stops here with a principality question for the owner (rule #667: verdicts must not depend on order). Nothing else of the 7.8u remaining list was started: `ngc`, the producers and the row field cut are all stated against one cut choice, and the choice is open.

- *No most general unifier.* Take `a` occurring in `T = {e1^p1: {e2^p2: a | r2} | r1}`, two entries that can each go absent, `e2` inside the field of `e1`. A substitution unifies `a` with `T` only if it breaks the cycle: `p1 := Bool` (drops `e1`, so `p2` is free and `e2` goes with it) or `p2 := Bool` (drops `e2`, `p1` stays). The unifiers are the union of these two sets. A most general one would have to be an instance-ancestor of both: if it sends `p1` to `Bool`, the unifier that sends `p2` to `Bool` and leaves `p1` free is no instance of it, and symmetrically. W's deepest cut picks the second set, so a unifier `Sg` that sends the shallower presence to `Bool` and the deeper to `Unit` is not an instance of W's result whenever the deeper presence occurs outside `T`.
- *Programs.* Two independent spreads, `t1 = {...s1, next: y}` and `t2 = {...s2, next: x}` (held equations `p1 => f1 = y` and `p2 => f2 = x`), then `y` is unified with `s2` and `x` with `{w: s1}`, inside a function `g` whose generalization settles the presences. The checker settles the entry whose held equation is processed last, i.e. the later spread: with `t1; t2` it loses `s2`'s `next` (`g : ({next: {…}, …}, {…}, {w: {next: {…}, …}}, {…}) -> …`), with `t2; t1` it loses `s1`'s (`g : ({…}, {next: {w: {…}}, …}, {w: {…}}, {next: {w: {…}}, …}) -> …`). The two types are incomparable, and the verdict of a later call depends on the statement order: `g({}, {next: {w: {}}}, {w: {}}, {next: {w: {}}})` is refused after `t1; t2` and accepted after `t2; t1`; `g({next: {}}, {}, {w: {next: {}}}, {})` is accepted after `t1; t2` and refused after `t2; t1`. Checker tests: `two_entry_cycle` in `absent_entries.rs`. Without the intermediate generalization (the cycle and a force of `s2`'s `next` in one body) both orders of the cycle and the force are accepted, so a later use of a generalized `g` is what exposes it.
- *W against the checker.* W's deepest cut is the checker's choice for `t1; t2` and not for `t2; t1`. The differential, run with all six programs, gives 2 mismatches, both with `t2; t1` (the type of `g`, and the first call: the checker accepts, W refuses). Those two programs are not in `core_corpus.rs`, since `make ci` requires 0 mismatches; the four that agree are. The mismatch is a consequence of the open choice: W picks a rule the checker does not follow, and the checker's own rule (the last held equation) is order-dependent.
- *DECISION NEEDED (owner).* Options: (1) accept a deterministic non-principal choice, as at a `let` (R1), and make W and the checker agree on it. The deepest cut is statement-order independent and so satisfies #667's letter, but then the checker must change (it picks by held-equation order) and `t2; t1` above becomes refused where it is accepted now; the shallowest cut is the other order-independent choice. (2) Keep the checker's rule and model it in W: the cut is the entry whose held equation is last, which W would have to read from the held list; the verdict stays order-dependent. (3) Settle neither at the bind: keep both candidate cuts open as a disjunction in the type (a new construct, not in the calculus). I chose none; I recommend (1) with the deepest cut, since W, `bind_propD_sound` and `bind_prop_nf_inv` already implement it; I have not measured how large the checker change is.

**Statement A's hypotheses after 7.8v.** Unchanged from 7.8u.

**Remaining after 7.8v.** Unchanged from 7.8u, behind the owner's ruling on the cut choice: (3a') the row field occurrence, (3b') `ngc`, (3c') the `PkgE` producers, (4) the induction.

*Stage 7.8w (`GoatCompleteGcInv.v`; no W change, no Rust change; independent of the two-record cycle cut).* The run invariant for `ngc`, as far as the unifier gives it. Every lemma is closed and none mentions how a cycle through optional fields is cut: the pull-back and normalization lemmas take any list of presence variables the target sends to `Bool`, and the group-free theorem reads `bind_prop_nf` only through `bool_sub` of a list.

- *Pull-back along a step.* `noabsT_ap`/`ngc_ap` are `ldT_ap` for the group premise: an entry present before a step is present after it (`is_abs_pull`, read contrapositively), and the entries an image brings in are covered by a premise on the image. The premise is split in two. An atom outside every group needs `ngc S3 (sT s x)`; an atom inside the contents of a group needs the stronger `noabsT S3 (sT s x)`, since nothing normalizes there. `gimg S3 s T` names the second kind of premise.
- *The run invariant.* `GcI S2 s n` says the images of the old atoms meet `ngc` under the target that is left to find. `GcI_id` starts it and `GcI_comp` composes two steps from `PkgD` of each, `GcI` of each, and `gimg` of the second step on the first step's images.
- *W's own normalization keeps it.* `nf_ngc`/`nf_noabs` (`nfT D` only drops entries and leaves a group alone) and `bs_ngc` (deciding presence variables `Bool` that the target already sends there). So the type `bind_prop_nf` binds, `nfT D (apT (bool_sub ps) T)`, meets `ngc` whenever `T` does.
- *The group-free fragment is closed.* `unify_tD_ngsub` (a copy of `unify_tD_gsub` with `ngT` for `mg`) says every substitution a run builds from group-free arguments has group-free images, including through `bind_propD`, `bind_rowD` (both normalizing routes), `rewrite_row` and the `absent_clash` branch. `unify_tD_run`/`unify_rD_run` turn that into the premises: for every type the run builds from group-free input, `ngc`, `gokT` and `ngT` hold, so do `ngR` and `gokR` for rows, and `GcI S s n` holds for every target `S`. That discharges `ngR`, `gokT` and `ngc` of the induction for a program none of whose types has a tag group.
- *Finding: `ngc` is not an invariant of a run with groups.* `GcI_comp` needs `gimg`, the premise that the second step's images of the atoms inside a group of the first step's images have no absent entry. No step guarantees it. The absent-front branch (`rewrite_row` then `absent_clash`) gives a row variable the image `{l^Bool: T | r'}`, an absent entry on purpose. If that variable later lands in the contents of a group (`Wrap(x)` unified with another group), the contents hold an absent entry that `nfT` does not drop and `teqD` does not read. Whether the target `Sg` makes it absent is a fact about `Sg`, which the unifier only reads. So `gimg` is a hypothesis on the target substitution, not a consequence of the run: no entry that `Sg` makes absent sits inside the contents of a group of any type the run builds. It is the same hypothesis as option (3) of 7.8u, stated on `Sg` instead of on the program.
- *`gokT` is not discharged.* It asks plain `teq`, not `teqD`, of the factorization on the atoms inside a group's contents (`ap_cong_onG`). The group arm of the unifier gives that for the atoms of the contents (plain `unify_t`), but a binding by `bind_propD` gives `teqD` only (`PkgD`), so an atom bound that way and later used inside a group has no plain factorization. Closing it needs a `PkgD` variant that records plain factorization on the atoms a step binds outside groups, or the same hypothesis on `Sg`. Nothing in the unifier decides which.

**DECISION NEEDED (owner or architect): the group premise.** Options: (1) add `gimg`-style hypothesis to statement A on the target (a typing derivation in which an entry inside a tag group's contents is absent is out of statement A); (2) make `nfT`/`teqD` enter group contents, which changes the calculus and then `ngc`, `gokT` and `ngR` all disappear; (3) restrict statement A to programs whose inferred tag payloads carry no optional field. I recommend (2) if the calculus can take it, and (1) otherwise; I chose none. This does not depend on the cycle-cut ruling.

**Statement A's hypotheses after 7.8w.** As after 7.8u. `ngR`, `gokT` and `ngc` are discharged for the group-free fragment only; for programs with groups they stay premises on the induction, and the open part is `gimg` (above) and plain factorization inside groups.

*Stage 7.8z (option 2, slices a, b and the `Complete*` nf lemmas together; no W change, no Rust change).* `nfT` enters the contents of a tag group, so `teqD` on groups is `teqD` on contents. The slices could not be separate PRs: changing `nfT` breaks every lemma that inducts on it, so (a), (b) and (d) of 7.8y land together, and (c) (W) follows.

- *Calculus-side proofs* (`GoatDefs`, `GoatConv`, `GoatUnrollInv`, `GoatTags`, `GoatMeta`, `GoatElabConverse`, `GoatSound`, `GoatPhase3`, `GoatSubst`): `nfT D (Grp w A) = Grp w (nfT D A)`; `teqD_Grp`/`teqD_Grp_inv`/`teqD_Grp_teq` speak `teqD`; `nfT_other` excludes groups; `sat_nf_mut` carries `spine_sat` (the contents of a group are an arrow chain); `GoatTags` gets `teqD` versions of the spine, nth, slot and payload lemmas; `canon_grp` returns `teqD D A (spine Ts)`, and its users (`cmp_total`, `cmp_unerase`, preservation) convert with `T_ConvD`. `teqD_spine_exists` recovers the spine from `nfT D A`.
- *`Complete*` nf lemmas:* `spn_nf`, and the `Grp` case of `pf_nf`, `psA_nf`, `nf_ap_teqD`, `af_nf`, `nf_noa` (the contents' variables are a subset of the bound type's), `na_nf`, `ps_nf`, `nf_nv`, `na_nf` (PsAUnify), `nf_pf_psA`, `nf_sz`, `mg_nf_mut`, `teqD_ap_nf_mut`, `nf_pw_mut`; in `GoatCompleteGcInv.v`, `nf_noabs`/`nf_ngc`.
- *What this does not yet remove.* `gokT` stays in `ap_cong_onG`/`PkgD_comp` (it asks plain `teq` of the contents, which implies the `teqD` the congruence needs now), and `ngc` stays a premise of `na_nf`/`pkg_bind_propE2`. Both go once the unifier compares contents at `teqD` (slice c) and `ldT`/`psA` read group contents (the follow-up): then `gokT`, `ngc` and `ngR` leave the induction's premises.
*Stage 7.8x (investigation; `checker/tests/absent_entries.rs`, module `in_a_tag_payload`; no proof change).* The architect ruled out options 1 and 3 and asked for option 2 only if the checker already treats an absent entry inside a tag payload like one outside it.

- *Checker evidence.* With `tag Box = Wrap(_)` and `a = {...u, l0: 1}` the checker accepts `Wrap(u)` against `Wrap({})`, against `Wrap({b: 1})`, under a record field, and against `Wrap(r)` for a row variable `r` whose kind lacks `l0` (both orders). The same programs without the tag are accepted. So the checker drops the entry in a payload as it does elsewhere, including the kind-based lack (`rlacksD`), which plain `teq` does not see.
- *What the probes do not show.* Each of those payload comparisons goes through `rewrite_row` on an empty row or a lacking row variable, which already sets the presence `Bool`, so the plain `unify_t` of the group arm may accept them too. I found no program yet that W refuses and the checker accepts; the differential corpus skips tag programs ("tags and match"), so W was not run on them. A distinguishing program needs an entry already `Bool` in the contents (decided by a held equation elsewhere) compared against a row variable that lacks the label, where plain `bind_row` has no `D`-based drop.
- *Cost of option 2, measured by trying it.* Adding `typ_Grp w A => typ_Grp w (nfT D A)` to `nfT` breaks, in order: `teq_nf_mut`, `nfT_other`, `nf_idem_mut`, `OU_nfT`/`OL_nfT`/`obs_nfT` (small), then `sat_nf_mut`, which needs the statement strengthened to `spine_sat`; `teqD_Grp`/`teqD_Grp_inv` change statement (contents are `teqD`, not `teq`), so every consumer of the group inversion (`GoatSound`, `GoatMeta`, `GoatPhase3`, `GoatInferUnify`) needs `teqD` versions of `teq_spine_inv`, `teq_nth` and `teq_tag_payload` (written, in `GoatTags.v`, and compile). Past `GoatConv` I did not get: the `Complete*` files have a `nfT` Grp case in `pf_nf`, `nf_ftv_sub`, `psA_nf`, `af_nf`, `nf_noa`, `na_nf` and more. I reverted the proof edits; none is on this branch.

*Stage 7.8y (evidence; `core_corpus.rs`, `absent_entries.rs`; no proof change).* The differential reads tag programs (the "tags and match" skip class only names what a failed read hit), so W was run on the group case.

- *A program W refuses and the checker accepts.* `tag Box = Wrap(_)`, `f = program(u) do a = {...u, l0: 1}; {l0, ...r} = a; if true then Wrap(u) else Wrap(r) done done; f`. The checker accepts it (`in_a_tag_payload::against_a_row_variable_whose_kind_lacks_the_label`, both orders); the extracted W returns an error (one-program differential: 1 mismatch). The payload `u` is `{l0^p: f | q}` and `r` is a row variable whose kind lacks `l0`. Outside a group W binds `r` by `bind_rowD`, whose normalizing route drops the entry at `D`. Inside the group the arm calls plain `unify_t`, whose `bind_row` has no such route, so it refuses. The program is not in the corpus (CI requires 0 mismatches).
- *Programs that agree.* An entry decided absent by a held-equation clash (`{...u, next: 1}` against `{...w, next: "s"}`, both payloads of `Wrap`), then compared with a lacking row variable in either order; the same clash alone; `Wrap(u)` against `Wrap({})`. W and the checker accept these, so they are in the corpus (4 programs).
- *Consequence.* Option 2 is needed: the group arm must compare contents with `unify_tD`, and `teqD` must enter contents. The smaller route (plain `rewrite_row`/`bind_row` already cover groups) is false.
- *Slice plan for option 2.* (a) `GoatDefs`/`GoatConv`/`GoatUnrollInv`/`GoatTags`: `nfT` enters `Grp`; `teqD_Grp`/`teqD_Grp_inv` at `teqD`; `teqD` versions of `teq_spine_inv`, `teq_nth`, `teq_tag_payload` (written and compiling in the aborted attempt: `nfT_spine`, `teqD_spine_inv`, `teqD_spine`, `teqD_nth`, `teqD_slot_ty`, `teqD_slots_row`, `teqD_tag_payload`); `sat_nf_mut` strengthened to carry `spine_sat`. (b) `GoatSound`/`GoatMeta`/`GoatPhase3`: the consumers of the group inversion take `teqD`. (c) W: the `Grp` arm of `unify_tD` calls `unify_tD`; `unify_tD_sound`/`_gsub` and `unify_tD_ngsub` get the arm by their own induction hypothesis. (d) the `Complete*` nf lemmas with a `Grp` case (`pf_nf`, `nf_ftv_sub`, `nf_frv_sub`, `psA_nf`, `af_nf`, `nf_noa`, `na_nf`, `nf_ngc`, `nf_noabs`); `gokT`, `ngc`, `ngR` then drop out of the induction's premises. Each of (a) to (d) is a slice; (a) is first.

*Stage 7.8aa (option 2, slice c).* The group arm of `unify_tD` calls `unify_tD` on the contents (it called plain `unify_t`). `unify_tD_sound` and `unify_tD_gsub` take the arm from their own induction hypothesis, and the completeness induction in `GoatCompleteRfRows.v` keeps both statements for the contents. The separating program of 7.8y (and its mirror) is in `core_corpus.rs`; the differential gives 0 mismatches over 50293 programs with them included, and the test's note is flipped.

*Stage 7.8ab (option 2, slice d: the group premises go).* With `nfT` entering group contents and the unifier comparing them at `teqD`, the premises of 7.8r to 7.8w that existed for groups are gone, and the file that proved them is deleted.

- `ngR`, `ngT`: `ap_cong_onD` holds for every type of the fragment (its `Grp` case is `teqD_Grp` of the induction hypothesis); `ap_factorD`/`ap_factor_rowD`, `rewrite_row_specAD`/`_frontAD` and `pkg_rewriteAD` lose the premise.
- `gokT`/`gokR`, `ngT_gok`, `ap_cong_onG`: deleted; `pkg_facD_T`/`_R`, `PkgD_comp` and `PkgE_comp` take no group premise.
- `ngc`, `noabsT`, `na_noabs`: deleted. `ldT` reads the contents of a group, `ldT_ap` has the `Grp` case, `na_nf` derives `na` of the normal form from `ldT` alone, and `pkg_bind_propE2` takes no group premise.
- `GoatCompleteGcInv.v` (the pull-back of `ngc`, `GcI`, and the group-free fragment) is deleted: nothing consumes it.

**Statement A's hypotheses after 7.8ab.** The three local premises `ngR`, `gokT` and `ngc` of 7.8r to 7.8w are discharged for programs with groups; nothing replaces them. The decision recorded in 7.8w is closed by option 2.

**Remaining after 7.8w.** (3a') the row field occurrence and (3c') the `PkgE` producers, both behind the cut ruling; (3b') `ngc` for programs with groups, behind the decision above; (4) the induction.

*Stage 7.8ac (the cycle cut: every entry on the cycle; `checker/src/infer.rs`, `proofs/GoatInfer.v`, `proofs/GoatCompleteBindN.v`, `proofs/GoatInferUnify.v`, `checker/tests/absent_entries.rs`, `checker/examples/core_corpus.rs`).* The owner ruled on 7.8v's question (2026-12-05): when a type would contain itself through entries that can go absent, **every absent-capable entry on the cycle is cut** ("both absent"). The earlier ruling, "the inner field", is withdrawn: "inner" is ill-defined when two records each sit inside the other, and W's cut then depended on the statement that closed the cycle.

- *Checker.* `decide_held` still applies the held equations of the presences nobody else owns in hold order, and an equation whose field would have to hold itself is still the one that closes the cycle. It now decides absent every entry on the paths from its value back to its field (`decide_cycle_absent`, `cycle_entries`): the entries with an undecided presence that is among the free equations and whose rest lacks the label, together with the closing equation's own entry. An equation whose presence an earlier cut settled is skipped. The diagnostic is unchanged (`Forced::Cycle`, "this record would have to contain itself, which can't be built"), one per cut entry. A single-entry cycle cuts its one entry, as before.
- *W.* `occ_pres` cuts the presence variable of every entry with a variable presence that has `a` anywhere in its field outside entries already absent (`occ_any`), and recurses into the field as well, so every absent-capable entry on the path to `a` is `Bool`. The set depends on the resolved type only. `occ_ex`, the occurrences that no cut removes (behind neither an absent nor a variable-presence entry), stays and is the hypothesis of `pkg_bind_propE2`; `occ_ex_any` says it implies `occ_any`. `bind_propD_sound` and `bind_prop_nf_inv` are unchanged: they read `occ_pres` as a list of presences (`occ_pres_ftv` has the new case). `nf_noa` takes the new cut list, and `pkg_bind_propE2` keeps its statement; what it assumes of `Sg` (`forall p, In p (occ_pres a T) -> sT Sg p = Bool`) now says that `Sg` cuts every entry on the cycle, which is the unifier W is complete for.
- *Evidence.* Both orders of the two spreads of 7.8v, with `u` before `v` and with `v` before `u` (the case #847 found W cutting `s1` for), are in `core_corpus.rs`: 0 mismatches, so the extracted W gives the same type and verdict as the checker on every one. In `absent_entries.rs` both orders give the same `g` (neither spread keeps `next`), the four calls of 7.8v pass `next` in either spot and are refused, a symmetric two-spread cycle gives the same type in both orders, and a record that holds itself through two nested optional entries loses both.
- *Left open.* Two different cycles that share an entry, closed by different equations, are still cut cycle by cycle in hold order.

**Statement A's hypotheses after 7.8ac.** Unchanged from 7.8ab. **Remaining after 7.8ac.** As after 7.8ab, with the cut now fixed: (3a') the row field occurrence, (3c') the `PkgE` producers, (3b') `ngc`, (4) the induction.

*Stage 7.8ai (the cycle cut is joint in the checker; `checker/src/infer.rs`, `checker/tests/absent_entries.rs`, `checker/examples/core_corpus.rs`; no proof change).* 7.8ac left one corner open: two cycles that share an entry, closed by different equations, were cut cycle by cycle in hold order, so once an earlier cut settled the shared entry the later equation's cycle no longer existed and its other entries survived.

- *The program.* `ta = {...s1, next: {a: s2, b: s3}}`, `tb = {...s2, next: {w: s1}}`, `tc = {...s3, next: {w: s1}}` has two cycles through `s1.next`: via `s2.next` and via `s3.next`. Under 7.8ac's rule the entries kept depended on the order of the three spreads (in the form with `x` and `y` as parameters, the checker stopped on the resource limit); `two_cycles_sharing_an_entry` fails on it.
- *Checker.* `decide_held` now calls `cut_cycles` before applying any equation. Each free equation `p => f = value` with an undecided presence and a variable field points at every equation whose field variable its value reaches (outside entries settled absent); the entries whose equations can reach themselves, which is the union of every cycle, are decided absent when their rest lacks the label. The equations are then applied in hold order, and an equation whose presence was cut is skipped. A cycle the application itself creates is still cut by the single-equation test, as in 7.8ac. All six orders of the three spreads give one type, cut `s1`, `s2` and `s3`, and refuse a call that passes `next` to any of them.
- *W is not joint.* The differential finds W leaving one entry uncut in four of the six statement orders of the inline form (`ta; tb; tc`, `ta; tc; tb`, `tb; ta; tc`, `tc; ta; tb`: W keeps `s3`'s or `s2`'s `next`). W unifies as the statements run: the first cycle it closes cuts the entries on that path and `s1`'s entry with them, and the second cycle then does not exist in the type W sees. The other two orders, and the same program with `x` and `y` as parameters (the cycles close at `u` and `v`, all six orders), agree. Those four programs are not in `core_corpus.rs`. Making W joint needs a cut of the cycles of all held equations at the generalization, which is a change to `unify_tD` and the lemmas over it, not to `bind_prop_nf`.
- *Owner decision (2026-12-05).* W stays per-let. Statement A takes one named exception for loops through optional fields, which covers W's order dependence across lets on cycles that share an entry. A joint W was built (`dis` cutting the union of the cycles of its equations, sound and complete) and dropped: `infer`'s `e_let` never hands `dis` the equations of different lets together, so it changed no verdict.

*Stage 7.8aj (the row-variable occurs check cuts optional entries; `unify/src/unifier.rs`, `unify/src/unifier_tests.rs`; no proof change).* W's `bind_row_nf` cuts every variable-presence entry whose field has the row variable `r` at any depth. The checker's `unify_row` variable arm now does the same before it reports a row cycle: when `r` would sit inside the row it is bound to and no recursive type ties the knot, `cut_row_cycle` decides absent every entry on a path to `r` whose presence is undecided and whose rest lacks its label, and the row is bound if `r` no longer occurs in it. An entry that cannot be absent leaves the cycle an error. The unit tests are in `unifier_tests.rs`. I found no source program that reaches this arm: the equations held for optional entries are applied at generalization, after the last unification that could bind a row variable, so the corpus has no program for it.

*Stage 7.8ad (3a' and 3c'; `GoatInfer.v`, `GoatInferUnify.v`, `GoatInferGuard.v`, `GoatCompleteNvU.v`, `GoatCompleteBindE.v`, `GoatCompleteBindN.v`, `GoatCompleteProdE.v`; no Rust change).* The row field occurrence and the `PkgE` producers of the binding leaves, against the cut of 7.8ac. All lemmas are closed; `make ci` is green and the differential gives 0 mismatches.

- *W: the row cut.* `bind_row_nf` decides `cut_vars D r R = abs_vars (drk D r) R ++ rocc_pres_row r R`: the presence variables of the entries for labels the kind of `r` lacks (as before), and the presence variable of every entry with a variable presence that has `r` somewhere in its field (`rocc_any`, any depth, through arrows and records; the tail of the top row is not a field occurrence). It is `occ_pres` with the row variable as the leaf (`frv` for `ftv`, a row-variable leaf `row_Var q` for `q = r`). Nothing else in W changed. Soundness is untouched in substance: `bind_rowD_sound`, `bind_rowD_gsub` and `RS_bind_rowD` read the list `ps` only through `bool_sub_ok`, and `cut_vars_ftv` (every cut variable is a variable of `R`) replaces `abs_vars_ftv`.
- *Completeness of the row cut (3a', `pkg_bind_rowE3`).* `r` occurs in `R` only in fields behind cut entries (`rocc_ex_row r R = false`, which also says the tail is not `r`), every cut presence is `Bool` under `Sg` (the hypothesis on `rocc_pres_row`, the row form of 7.8ac's "Sg cuts every entry on the cycle"; the `abs_vars` half follows from `KR` and the equation, as before), and `ldR D Sg R`. `bind_row_occ_none` shows `bind_row` refuses (`bs_frv_keep`: deciding presences never removes a row variable), `bind_row_nf_call` reads the call, `nf_norow` (the port of `nf_noa`) takes `r` out of the normal form, `ld_nf` keeps the D-lacks invariant through deciding and normalizing, and the first route (`pkg_bind_rowE`) finishes. The spine case (`pkg_bind_rowE2`, `pkg_bind_rowE2E`) gained the one premise `forall p, In p (rocc_pres_row r R) -> sT Sg p = Bool`, since the extra cut variables are now decided there too; it is vacuous when no field of the spine mentions `r`.
- *The `PkgE` producers (3c').* `pkg_bind_propE` and `pkg_bind_rowE` (the first routes), `pkg_bind_propE2` (the type second route) and `pkg_bind_rowE2E`/`pkg_bind_rowE3` (the row second routes) all return `PkgE DT D Sg n s D' n' S2`. `kres`/`rkres` of the step come from soundness (`bind_prop_sound`/`bind_row_sound`, `GoodU_Good`), so the leaves take `EvT (typ_Var a)`/`EvT T` (`EvR` for rows): every atom of the bound variable and the type is an inference variable, which the run's types are and which soundness needs anyway. The images meet `ldT`/`ldR` by `ld_close_TD`/`ld_close_RD`: every image of an old atom is a variable, `Float` or `Bool`, except the bound variable's, which is the renamed type read through the step, and `ldT_ap` carries `ldT D Sg T` to it (the step itself supplies `rkres`; the renaming `rho` is replaced by `s` on the atoms of the bound type, which agree). `ld_nf` moves `ldT D Sg T` to the normal form of the type after `bool_sub`, and `PkgE_bs` (moved into `GoatCompleteBindN.v`) is the first half of every second route.
- *Finding: `pkg_rewriteAD` cannot return `PkgE` on its own.* When the row variable `r` of the second row does not lack the label `l`, the rewrite binds it to `l^p: t; r'` with `r'` fresh and of `r`'s kind, which does not lack `l`. The factorization may read `p` as absent (the `is_abs (apT S2 P')` disjunct of `pkg_rewriteAD`), and then `ldR D0 S2 (l^p: t; r')` asks `rlacksD D0 l (row_Var r')`, which is `rk_lacks (drk D r) l = false`. The invariant is false after this step and becomes true only after the rest unification, which binds `r'` to the front's rest `R1'`; `R1'` lacks `l` at `D` by `ldR D Sg R1` (the front entry of `R1` is absent under `Sg`), the lack survives the later steps by `rlacksD_ap`, and `reqD_rlacksD` moves it to the image of `r'`. So the absent-front arm of the induction has to prove `ldT` of the composite step directly (rewrite, presence unification, field unification, rest unification) and cannot compose `PkgE` stepwise through the rewrite. The other cases of `rw_shapeA` (`s0 = sid`, and `r` lacking `l`, where `r'` lacks `l` in `D0` by `rupd`) are routine and are not stated separately. The present-front arm has no such entry: `pkg_rewriteUD` binds `r` to a present entry, which `ldR` does not constrain.
- *DECISION NEEDED (statement A): the cut premise is global.* `pkg_bind_propE2` and `pkg_bind_rowE3` take "every cut presence is `Bool` under `Sg`" at the one `(a, T)` or `(r, R)` that the run binds. For the induction that is a premise about the derivation's substitution at every cycle the run meets: the ruling of 7.8ac makes W complete for derivations that cut every entry on a cycle, and a derivation that cuts only one entry (the inner of two nested entries, say) is a valid typing that is not an instance of W's result. So either the typing relation of statement A is restricted to such derivations (a cut rule, as a condition on the presences of `ps`-typed spreads), or statement A takes a named hypothesis `CutAll Sg` of the form `forall a T, a in ftv T -> teqD (sT Sg a) (apT Sg T) -> forall p, In p (occ_pres a T) -> sT Sg p = Bool`, and the same for rows. I took the second, as a local premise of the two lemmas; the owner's "no permanent premises" says it must be discharged by the first. I did not choose.
- *DECISION NEEDED (checker): the row cut.* The checker's cut is `decide_held`, which reads a field *type* variable that would hold itself (`must_be_absent`, `occurs_deep` on the field variable). A row variable that occurs in a field behind an optional entry is refused by the occurs check in `unify_row`, and W now accepts it (it decides the cut presences `Bool`, normalizes and binds). No program of the 50293-program corpus reaches it, so the differential is unchanged, but the two now disagree on such a program if one exists, and by the rule of #667 the checker is the one to change: `unify_row`'s variable arm must cut the entries on the path to the occurrence as `decide_cycle_absent` does for a type variable. I did not touch the checker (another change owns `infer.rs`).

**Statement A's hypotheses after 7.8ad.** Unchanged for statement A. Local premises of the producers: `EvT`/`EvR` of the bound variable and type (supplied by the run), `ldT`/`ldR` (the invariant the producers now maintain), and the two cut premises above.

**The induction (4): statement and case split (not started).** Statement, at the invariant bundle of 7.8s to 7.8ad:

```
unify_tD_complete_fullE : forall DT D Sg T1 T2 n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> pf T1 -> pf T2 -> atT n T1 -> atT n T2 ->
  psA Sg T1 -> psA Sg T2 -> af DT Sg T1 -> af DT Sg T2 -> ldT D Sg T1 -> ldT D Sg T2 ->
  EvT T1 -> EvT T2 -> teqD DT (apT Sg T1) (apT Sg T2) ->
  exists s D' n' S2, Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\ PkgE DT D Sg n s D' n' S2
```

and `unify_rD_complete_fullE` the same for `reqD` of rows. The measure is the lexicographic `(tsz/rsz of the images, entry count of an absent front)` of 7.8o (ii). Cases of `unify_tD`, with what each consumes:

1. Equal scalars, equal variables: `PkgE_id`.
2. Two variables of different sorts: `sbT`/`meet_float` steps; `kres` from `KR`, every image is a variable, `ldT` trivial.
3. A variable against a type (either side): `bind_propD`. `a` not in `ftv T`: `pkg_bind_propE` (needs `na T`, which `ldT` plus normalization gives only after `nfT`: call it on `T` when `na T = false`, else the leaf as is). `a` in `ftv T`: `pkg_bind_propE2` with the cut premise and `occ_ex a T = false`. The remaining `a` in `ftv T` with `occ_ex a T = true` is impossible by size (`bind_prop_occ`-style argument over `tsz`).
4. Arrow: IH on the arguments, then on `apT s1` of the results; `PkgE_comp`. Consumes the invariants of the images: `pkg_apD_T` (fragment, atoms), `af_pull`, `ldT_ap`, `EvT_ap`, and the arrow `teqD` splitting (`teqD_Arrow` inverted).
5. Record/Record: `unify_rD` on `nfR D R`/`nfR D R'`. Consumes `nf_ap_teqD` (the rows `teqD` at `DT` are `reqD` of the normal forms), `ld_nf` at `ps = nil`, `af_nf`, `psA_nf`, `pf_nf`.
6. Group/Group: IH on the contents; `PkgE` unchanged.
7. Anything else: `teqD` forbids it (`teqD_thead`).

Cases of `unify_rD`:

1. Row variable against a row: `bind_rowD`. `r` not in `frv R`: `pkg_bind_rowE`. `r` the tail of `R` behind absent entries: `pkg_bind_rowE2E`. `r` in a field behind cut entries: `pkg_bind_rowE3`. Same variable: `PkgE_id`.
2. `Empty` against `Maybe`: swap.
3. A row with a front entry: `row_head`, `rewrite_row` (present front: `pkg_rewriteUD` and a `PkgE` for a present entry, which is routine; absent front: `pkg_rewriteAD`, with the finding above), then `unify_tD` on the presences (`absent_clash` when the field unification fails and the front is absent), the fields, and `unify_rD` on the normal forms of the rests. Consumes the entry-count measure at an absent front, `rw_factsD`, `PkgD_comp`.

Not started: the induction needs `ldR`/`ldT` pulled back to the rests `apR s1 (apR sp (apR s0 R1'))` (`ldT_ap` again) and the cut premise as `CutAll`.

*Stage 7.8ae (investigation only; no proof or Rust change): the cut-all restriction of the typing relation.* The ruling is that a typing that cuts only one entry of a cycle is not a goat typing, and that the calculus must say so. Reading `typing` (`GoatDefs.v`) shows the restriction is not a local rule.

- *A derivation has no cycle.* Types in `typing` are finite trees. `T_Spread` types `{...e1, l: e2}` from `e1 : {l^P: T | R}` and `e2 : T`, for any `P`; with `P = Bool` the field type `T` is free up to `teqD`, so the derivation breaks what W sees as a cycle by choosing `T` as a finite tree (for example the type of `x` with the absent entry spelled out at any field type). The cycle exists only in W's held equations (`p => f = value`) and in the unifier's occurs check, where an atom stands for a type that must contain itself. So "cuts only one entry" has no meaning in a single node of the derivation: it is a property of how the presences of several spread nodes, instantiated from one generalized scheme, relate.
- *What a rule would have to say.* For a derivation `d`, take the graph whose nodes are the spread entries `l^P` of `d` with `P` a presence the derivation chose (a generalized presence variable instantiated to `Unit` or `Bool`) and whose edge `a -> b` says the field type of `a` contains, behind `b`'s entry, an occurrence of the type that `b`'s field was chosen equal to. Cut-all says: on every cycle of that graph (cycle in the sense of the equations, not of the finite trees) every node has `P = Bool`. The graph is defined by the equations `e2 : T` of the spread nodes read through the instantiation, so it needs the unifier's variables, which `typing` does not have; stating it in `typing` needs either an auxiliary relation `cuts d` over the derivation's instantiations, or a rule on `T_Let` (the place where a presence variable is generalized and its equations are decided: the checker's `decide_held`).
- *Consequence for the plan.* Restricting `typing` makes soundness trivially closed (a subrelation), but completeness then has to prove that the conversion from `typing` to `ctyping` (7.8l item 4, which chooses the presence atoms) produces a `Sg` with `forall p, In p (occ_pres a T) -> sT Sg p = Bool` at every bind. That is exactly the premise of `pkg_bind_propE2` and `pkg_bind_rowE3`, so the restriction has to be stated as the *conjunction of that premise over all binds the run meets*, which is `CutAll`. A cleaner route is to put `cuts` on the `T_Let` rule as a condition on the instantiation of the generalized presence variables (decide them `Bool` exactly when the held equations of the let form a cycle through them), which is the checker's behavior and local to one rule.
- *DECISION NEEDED (owner or architect).* Choose between (a) `cuts` as a side condition on `T_Let`/`T_Letrec` (my recommendation: local, matches `decide_held`, requires defining the held-equation graph of a let body in the declarative setting); (b) an auxiliary relation `cuts d` on derivations used only by statement A (not in `typing`, so the "calculus" is unchanged and `CutAll` is stated on `Sg` of the conversion); or (c) `CutAll Sg` as a named hypothesis of statement A. Rule (a) changes `GoatDefs.v`, so it needs the `proof-gate` and every rule consumer; I have not started it because the shape of the condition (what counts as the equations of a let) is a language-design decision, not a proof detail.

*Ruling on 7.8ae and why it is not yet implemented.* The ruling is (a): at `T_Let`/`T_Letrec`, the equations are the presence-guarded field equalities of the spread nodes in the bound expression whose presence `p` is generalized at this let; equation `E1` points at `E2` when `E1`'s value type contains `E2`'s field variable outside absent entries; every `p` on a cycle is `Bool` (mirroring the checker's `cut_cycles`). Two obstacles stop a closed slice, and both need a decision before work starts.

1. *The condition is about the derivation of the bound expression, not about its type.* The spread nodes, their presences and their field and value types are inside the derivation `typing D' G e1 T1`; a Prop derivation cannot be traversed to produce data. The rule needs either an output index on `typing` and `field_typing` (the set of equations of the derivation, threaded through all 25 rules, touching the 30 files that match on `T_Let`/`T_Letrec` and every inversion), or a parallel judgment that recomputes the equations (which can pair a derivation with equations computed from a different derivation of the same `(e, T)`, so it does not restrict the derivation it is meant to).
2. *Soundness is not automatically closed.* A subrelation preserves progress and preservation only if it is closed under what their proofs do: substitution of types for atoms (`GoatSubst.v`, `GoatMeta.v`, the instantiation in `T_Var`, the group relabeling files). The cycle graph depends on the instantiation of the presences, so a type substitution that sends a presence on a cycle to `Unit` takes a restricted derivation out of the relation. Every such lemma then needs the side condition to be preserved (or shown irrelevant because it only constrains generalized presences, which a substitution of the context's atoms does not touch). That is provable for substitutions that fix the let's own generalized atoms, but it is a new obligation in each lemma, not a free consequence of restriction.

*DECISION NEEDED (architect).* Confirm the cost (output index on `typing`, preservation of the condition through every substitution and renaming lemma), or choose a cheaper statement of the same rule, for example the condition on the *principal type* of the bound expression (decide `p` on a cycle of the unifier's equations, i.e. `cuts` as a property of `(e1, T1)` computed from W's result rather than from the derivation), which needs no index but ties the calculus to W. I did not start the change.

*Decision on 7.8ae and the slice plan.* The architect confirmed the cost and chose the output-index route: defining the rule through W's principal type would make statement A circular (the rules would say what W says). Slices, each its own PR, 0 admits, differential 0:

- *(i) Thread the equations through `typing`/`field_typing`, no side condition (pure refactor).* Add an output `E : list eqn` (one entry per spread node: the guarding presence, the field variable or type, the value type) to the mutual inductive in `GoatDefs.v`. The existing name `typing D G e T` must keep working for the 30 consumers, so it becomes `exists E, typing_e D G e T E`, with each constructor re-proved as a lemma under the old name, and every `induction`/`inversion` on `typing` moves to `typing_e` (the files that do: `GoatSound.v` (17 rule uses), `GoatSubst.v` (9), `GoatInferRen.v`, `GoatPhase4.v`, `GoatCompleteQAnyRen.v`/`QTyping.v`/`QAnyHead.v`/`Inst.v`/`Nf.v`, the `GoatGroup*` relabeling files, `GoatMeta.v`, `GoatMethods.v`, `GoatSpread.v`, `GoatRowKinds.v`, `GoatInferHeld.v`, `GoatHeldV.v`). Statement A and the closed theorems keep their statements. Estimate: 3 to 5 sessions, mostly mechanical; risk is the places that build a derivation by `eauto` and need the equations existentially.
- *(ii) The side condition.* At `T_Let` and `T_Letrec`, the equations of the bound derivation whose guarding presence is generalized at this let (free in the bound type, not in the context) form a graph (`E1 -> E2` when `E1`'s value type contains `E2`'s field outside entries decided absent); every presence on a cycle is `Bool`. Then prove the condition preserved by every lemma soundness uses that moves a derivation: substitution of types for atoms, instantiation at `T_Var`, weakening of `D`, the relabeling and renaming files. Where a lemma is false for a substitution that sends a cycle presence to `Unit`, restrict it to substitutions that fix the let's own generalized atoms, and say so at the lemma. Estimate: 5 to 10 sessions; this is the slice that can fail, since a use of a type-substitution lemma that substitutes generalized atoms would need a different argument (for example proving the instance of a cut derivation is cut by the instance's own cycles).
- *(iii) The conversion from `typing` yields the cut premise.* `ctyping`'s presence atoms (7.8l item 4) are chosen so that `forall p, In p (occ_pres a T) -> sT Sg p = Bool` and its row twin hold at every bind the run makes. Estimate: 3 to 5 sessions.
- Then (4) the induction, 8 to 15 sessions by the size of 7.8n to 7.8ad.

*Finding on starting (i): the equations index cannot carry the rule.* Before touching `GoatDefs.v` I wrote down what a derivation's equations would be, and the index does not give the checker's graph.

- *Cofinite binders.* An output index `E` on a rule with a cofinite premise (`T_Abs`, `T_Let`, `T_Match`, ...) must be one list for all fresh `x`; `typing D G e T := exists E, typing_e ...` then cannot re-prove `T_Abs` from `forall x notin L, typing ...` (the witnesses may differ per `x`). That part is repairable (a renaming lemma shows the index does not depend on the term variable, so consumers move to `typing_e`), but it makes (i) a rewrite of every consumer, not a carried index.
- *The checker's graph needs variables a derivation does not have.* In `T_Spread` the new field and the old field are the same type `T` by the rule, so `p => f = v` holds trivially in a derivation: the derivation has already chosen a finite `T` (the value's type with the absent entry spelled out up to `teqD`). A concrete presence `Unit` on a "cycle" makes the infinite type impossible, and a concrete `Bool` breaks it, so *both* entries chosen in a derivation are decided, and a presence generalized at the let (free in the bound type, not in the context) is by construction not on a cycle of finite types. The one-cut derivation of 7.8v (`p1 = Bool`, `p2 = Unit`) therefore passes any side condition of the form "every generalized presence on a cycle is `Bool`": `p2` is not generalized in it, it is fixed `Unit`. The condition that rejects it is not about cycles in the derivation but about *generality*: `p2 = Unit` is a less general instance than the checker's, which keeps `p2` open and cuts it.
- *What would express it.* (1) Maximal absence: a derivation is a goat typing when no presence it fixes `Unit` could have been `Bool` in some derivation of the same program with the same types elsewhere. That quantifies over derivations and is not local. (2) Constraint-based declarative typing (HM(X) style): the rules generate the equations `p => f = v` over constraint variables and the typing is a solution that cuts every cycle of the generated graph; this is W's structure written as a relation, and is a calculus redesign, not a side condition. (3) State statement A against instances of the most general typing (principal-type completeness), which the architect ruled circular.
- *DECISION NEEDED (architect and owner).* The index route is not enough; (1) or (2) is needed. I did not start (i): a refactor of 30 files that cannot express the rule would be wasted. I recommend (2) for the final theorem and keeping `typing` as is for T1/T2/T3, with statement A's hypothesis stated as a solution of the generated constraints.

*Stage 7.8af (first slice of (4); `GoatCompleteUnifyE.v`).* `pkg_ldE_T`/`pkg_ldE_R`: `ldT`/`ldR` of the image `apT s T`/`apR s R` from `ldT`/`ldR` of `T`/`R` and the step's `PkgE` (through `ldT_ap`, reading the images of the old atoms off `PkgE`), and `PkgE_comp3` for three composed steps. These are the invariant transfers every case of the induction uses between its two recursive calls (the arrow's argument and result, the row's presence, field and rest). Closed, 0 admits. Remaining for (4): the measure and the case-by-case assembly above, the Var/Var and scalar leaves at `PkgE`, `af` and `EvT` of the images (`af_pull` is at plain `teq`; the `teqD` form is needed), and the absent-front composite.

*Owner decision on 7.8ae and stage 7.8ag (`GoatCompleteCut.v`).* The owner chose option 3: statement A keeps today's `typing` and carries ONE named hypothesis, `CycleCutAll DT Sg`, for programs whose held equations form a cycle through optional entries. It is stated at every binding (`forall a T, a in ftv T -> teqD (sT Sg a) (apT Sg T) -> every p in occ_pres a T is Bool under Sg`, and the row twin through `rocc_pres_row`), so the cut of an entry shared by two cycles, possibly across lets, is a cut of every cycle through it; this is the cross-let case the joint-cut W cannot see in one binding and the checker can. `pkg_bind_propE2_cut`, `pkg_bind_rowE3_cut` and `pkg_bind_rowE2E_cut` replace the local cut premise of the binding leaves by it. It is a permanent hypothesis of statement A by the owner's decision; it is documented in `proofs/README.md` under "Statement A's named hypotheses" and is not an axiom (`check-assumptions` is unchanged). Options 1, 2 and the index route are not pursued.

*Stage 7.8ah (second slice of (4); `GoatCompleteLeafE.v`).* The variable leaves of `unify_tD` at `PkgE` and `teqD DT`: `PkgE_sbT_var` (a variable bound to a variable that is at least as fine; images are variables, `kres` is the sort order), `PkgE_float` (a variable the old substitution sends to `Float`, bound to `Float`; every sort is satisfied by `Float`), and `PkgE_meet` (`meet_float` as two `PkgE_float` steps, with `lit_quot_floatD`, the `teqD` form of the fact that a `Literal` and a `Quot` type that are one type are `Float`). Equal variables and equal scalars are `PkgE_id`. Closed, 0 admits. Remaining for (4): the `teqD` form of `af_pull`, `EvT` of the images, the measure and case assembly, the absent-front composite.

*Stage 7.8ai (third slice of (4); `GoatCompleteAfE.v`).* `af_pullD`: the field condition pulled back along a step whose factorization is at `teqD DT`/`reqD DT` (`af_pull` needs plain `teq`). `PkgF` is `PkgE` plus `af`/`afr` of the images of the old atoms, with `PkgF_id`, `PkgF_of_PkgE` (for steps whose images are variables, `Float` or `Bool`, where `af` is trivial), `PkgF_comp`, and `pkg_afF_T`/`pkg_afF_R` (`af` of `apT s T`). `PkgE` and `PkgD` do not say `af` of the images and the next call needs it (`pkg_bind_propE` takes `af`), so the induction carries `PkgF`. The leaf and bind producers return `PkgE`; lifting them to `PkgF` is `PkgF_of_PkgE` for the variable leaves (the images are `Var`/`Float`) and `af_pullD` along the renaming for the bindings. `EvT`/`EvR` of the images is not added to the package: `PkgE` has no `OkS`, and the induction has the run in hand, so `unify_tD_sound` gives `OkS s` and `EvT_ap` the transfer. Closed, 0 admits. Remaining for (4): the lift of the bind producers to `PkgF`, the measure and case assembly (arrow, group, record, rows), the absent-front composite.

*Stage 7.8aj (fourth slice of (4); `GoatCompleteBindE.v`, `GoatCompleteBindN.v`, `GoatCompleteProdE.v`, `GoatCompleteCut.v`).* The binding producers return `PkgF`, not `PkgE`: `pkg_bind_prop_aeE`/`_nlE`/`pkg_bind_propE` and `pkg_bind_rowE` (first routes), `pkg_bind_propE2`, `pkg_bind_rowE3`, `pkg_bind_rowE2E` (second routes) and the three `_cut` wrappers. `ld_close_TD`/`ld_close_RD` now also give `af`/`afr` of every image of an old atom (through `af_pullD` along the step, whose images on the atoms of the bound type are variables or `Float`), and take the row factorization of the old substitution and `af`/`afr` of the bound type. `PkgF_bs` is the first half of every second route, and `PkgF_comp` composes it with the first route. Closed, 0 admits. Remaining for (4): the measure and the case assembly (arrow, group, record, rows), the lift of the rewrite and field steps, and the absent-front composite.

*Stage 7.8ak (fifth slice of (4); `GoatCompleteAfE.v`, `GoatCompleteBindE.v`, `GoatCompleteBindN.v`, `GoatCompleteArrowE.v`).* Two things. (a) `PkgF` also carries `DsrtA D' S2` (the sorts of the new environment, which `PkgD` weakens to `DrowW`): the induction's hypotheses are stated at `DsrtA`, so every call after a step needs it; the producers already had it and now say it (`PkgF_id` takes `DsrtA`). (b) The arrow and group cases' glue, closed: `pkg_next_T` (what a call after a step reads of a type: fragment, atoms, `psA`, `af`, `ldT` of the image, and the old `teqD` moved across the step), `arrow_second_call` (the two results after the argument step with the `teqD` the second call is stated at), `arrow_inv` (the argument and result `teqD` from the arrows'), and `grp_inv` (a group's hypotheses are its contents'). The arrow case's package is then `PkgF_comp` of the two calls', and the group case's is the contents' call's, since `unify_tD` calls the contents at the same `D` and `n`. Remaining for (4): the record case (`unify_rD` on the normal forms: `nf_ap_teqD`, `ld_nf` at `nil`, `af_nf`/`psA_nf`), the row cases (variable, rewrite, present and absent front), the absent-front composite, the measure and the induction itself.

*Stage 7.8al (sixth slice of (4); `GoatCompleteRecE.v`).* The record case and the row-variable cases. `rec_inv` gives the `unify_rD` call on `nfR D R`/`nfR D R'` its hypotheses (fragment, atoms, `psAr`, `afr`, `ldR`, and `reqD DT` of the images, from the records' `teqD` and `nf_ap_teqD`); the step returned is the records' step. `row_var_bind` is the variable arms of `unify_rD`: `r` not in `frv R` goes to `pkg_bind_rowE`, every occurrence behind a cut entry (`rocc_ex_row r R = false`) to `pkg_bind_rowE3_cut`, and the spine to `pkg_bind_rowE2E_cut`, all returning `PkgF`. **Premise the equation does not give:** `rocc_ex_row r R = true -> spine_lacks D r R`. Size makes every entry before a surviving tail absent, but that the labels of those entries are labels `r`'s kind lacks at `D` is the well-kindedness of the spine in `D`, a run invariant (the kinds `rewrite_row` and `bind_row` give fresh variables). The induction must carry it, or prove it from `KR` and the rows' provenance; I carry it as a hypothesis of `row_var_bind` and list it under statement A's local premises. Closed, 0 admits. Remaining for (4): the rewrite and present/absent front, the absent-front composite, the measure, and the induction.

*`spine_lacks` as a run invariant: not preservable as stated (finding, after 7.8al).* The ruling is that the spine premise of `row_var_bind` must be a run invariant carried by the package, not a premise of statement A. The invariant would be `WK D R`: for a row whose tail is a variable `r`, every entry before the tail is for a label `r`'s kind lacks at `D`. It is not preserved by `rewrite_row`: when the second row's variable `r` does not lack `l`, the rewrite binds `r := l^p: a; r'` with `r'` fresh and of `r`'s kind, which does not lack `l`, so the new spine `l^p: a; r'` has an entry for a label its tail's kind does not lack, immediately after the step. Establishing it at the start from `KR` fails the same way: `KR D DT Sg` says the kinds `D` gives are *among* those `DT` gives (`rkok DT (drk D r) (Sg r)`), not the converse, so `DT` may know `Sg r` lacks `l` while `D` does not.
- *Where it bites.* Take `Sg r = {}` (closed and empty: it lacks every label in `DT`), a state row `R = l^p: a; r` with `r` not lacking `l` in `D`, and the call `unify_rD r R`. `Sg r = {}` and `Sg R = l^Bool: _; {}`, which are `reqD`, so the derivation unifies them. W's `bind_row_nf` decides `p := Bool`, but `nfR D` drops the entry only when `D` says the rest lacks `l`, and `D` does not, so `R` keeps its tail `r`, `bind_row` fails the occurs check, and W returns `None`. I have not found a program of the language that makes W call `unify_rD r (l^p: a; r)` (the rewrite produces that spine from a row variable and the next step should unify the fresh tail with the front's rest, which lacks `l`), so I cannot call it a counterexample to statement A; I cannot rule it out either, and the proof cannot use a state invariant that the rewrite breaks.
- *Options.* (1) Weaken the invariant to the state that holds in the induction: the spine is well-kinded *at the call of the binding*, which the arms of `unify_rD` establish by their own order (the rewrite is followed by the unification of the fresh tail with the front's rest before any bind sees the spine); then `row_var_bind`'s premise is a lemma about those calls, proved when the row cases are assembled, not a package field. This is where I am heading. (2) Change W: when `bind_row_nf` decides every entry of a spine absent, record the lack in the kind of `r` (`rupd D r (rk_lacks + l)`) before normalizing, so `nfR` drops the entry. That is the unifier's own knowledge (the equation says `r` lacks `l`), it changes `GoatInfer.v`, and the checker's `unify_row` would need the same. DECISION NEEDED (architect): confirm (1) first, with (2) as the fix if the assembly shows the premise unreachable.

*Search for a program that reaches `unify_rD r (l^p: a; r)` (after 7.8al).* Four handwritten programs in the shape "a spread onto a row that later meets itself" are in `core_corpus.rs` (`y = {...x, a: 1}` then `if true then x else y`, with a second spread, with the spread in the branch, and with a projection of another label first). The checker accepts all four and W agrees on every one (50303 programs compared, 0 mismatches), so none reaches a W refusal. The reason is the order of the arms: the rewrite of `x`'s row to `a^p: f; r1` is followed by the front's field and rest unification before any bind sees the spine, so the spine `a^p: f; r1` is never compared with `r1` itself. No gap found; the work continues under option 1 (the premise of `row_var_bind` is established in the row-case assembly), and option 2 stays the fix if the assembly cannot establish it.

*Stage 7.8am (seventh slice of (4); `GoatCompleteRwE.v`).* `pkg_rewriteUF`: the rewrite of the second row for a present front at `PkgF` (`pkg_rewriteUD` at `PkgA`, plus the kinds of the step from `rewrite_row_sound`, `ldT`/`ldR` and `af`/`afr` of the images, and `DsrtA` of the new environment). The rewritten entry's presence is read `Unit` by the extension (`apT S2 P' = Unit`), so neither the D-lacks invariant nor the field condition constrains it: that is why the present-front arm composes through `PkgF_comp` while the absent-front arm cannot (7.8ad). Takes `EvR R2` (the second row's atoms are inference variables, as the run's rows are). Closed, 0 admits. Remaining for (4): the absent-front composite (rewrite, presence, field and rest unification as one step, with `ldT` proved directly), the measure, and the induction.

*Stage 7.8an (eighth slice of (4); `GoatCompleteAbsE.v`).* The two facts the absent-front composite needs, closed. `ld_absent_tail`: if the front's rest `R1` lacks `l` at `D` (the front is absent under `Sg`, so `ldR D Sg R1` says it), a step `s` that respects the row kinds keeps the lack (`rlacksD_ap`), and the unified rests `apR s R1`, `apR s R2` are `reqD` (`reqD_rlacksD`), then `apR s R2` lacks `l`. `ldaf_absent_composite`: for the rewrite `s0 = sbR r (l^p: a; r')` of the fresh atoms `ea n`, `ea (S n)`, `ea (n+2)`, the images of the old atoms under `scomp s' s0` meet `ldT`/`ldR` and `af`/`afr`, given `PkgF` of the later composite `s'` from the environment after the rewrite (`n+3`) and two facts: the rest lacks `l` when the presence's image is read absent, and the field is `Eq` when it is. The composite is the rewrite, the presence unification, the field unification (or `absent_clash`), and the rests; the first fact is `ld_absent_tail` applied to the rests' call, the second is `HsatT` of `pkg_rewriteAD`. What remains of the absent-front arm is the assembly: the three sub-branches of `unify_rD` (field unification succeeds; it fails and `absent_clash` decides the presence `Bool`; the front is found in the second row) with each branch's `PkgF`, and the measure. Remaining for (4): that assembly, the measure and the induction.

*Stage 7.8ao (ninth slice of (4); `GoatCompleteRwF.v`).* `rw_ldafF`: what the rewrite's field `T'` and rest `R'` satisfy at `PkgF`, by the walk of `rewrite_row` (like `rw_factsD`): `af`/`ldT` of the field, `afr`/`ldR` of the rest, and that the rest lacks every label other than the pulled-out one `l` that the image `apR s0 R` of the whole second row lacked. The last is what turns the rewritten entries' lack clauses (stated of `apR s R`) into lack clauses of the rest `R3` (the rewrite removes the `l` entry and keeps the others). These are the inputs of the calls after the rewrite, for both the present and the absent front. Closed, 0 admits. Remaining for (4): the assembly of the present arm (rewrite, presence, field, rests) from the pieces now closed (`pkg_rewriteUF`, `rw_ldafF`, `arrow_second_call`-style transfers, `PkgF_comp`), the absent arm's three branches, the measure and the induction.

*Stage 7.8ap (tenth slice of (4); `GoatCompleteArmE.v`).* The induction's statements and the front of a row. `UTF m`/`URF m` are the induction hypothesis at measure `m` (`tsz`/`rsz` of the first image below `m`): the unifier succeeds from some fuel on, with `PkgF`, given fragment, atoms, `psA`/`psAr`, `af`, `ldT`, `EvT`, `DsrtA`, `KR`, `CycleCutAll` and the old `teqD`/`reqD`. The group arm calls `unify_tD` on the contents, so no plain `unify_t` run accompanies the statement (the old `UT`/`UR` carried one). `row_frontF`: the pieces of the front entry of a row whose first presence the substitution reads `Unit` meet every invariant, and `rsz` of the image is one more than the sizes of the field and the rest. `pres_triv`: a presence read `Unit`/`Bool` meets `psA`, `af`, `ldT` for nothing. Closed, 0 admits. Remaining for (4): the present arm (`rw_armF`: this slice's pieces, `pkg_rewriteUF`, `rw_ldafF`, `arrow_second_call`, `PkgF_comp`, the soundness of each call for `OkS` and so `EvT` of the images, the third call on `nfR D2` of the rests through a pair-of-rows version of `rec_inv`), the absent arm's three branches, the measure and the induction.

*Stage 7.8aq (eleventh slice of (4); `GoatCompleteTransE.v`).* The transfers between the calls of an arm. `stable_okS_T`/`stable_okS_R`: `OkS s` and `GoodU` of a step from the `Stable` run of its call (through `unify_tD_sound`), which is how the induction gets `EvT`/`EvR` of the images (`EvT_ap`) without putting `OkS` in `PkgF`. `nf_pair`: the hypotheses of the call `unify_rD` makes on `nfR D R`, `nfR D R'`, from those of the rows and the old `reqD` (`rec_inv` without the record wrapper, with `EvR`), and `rsz (apR Sg (nfR D R)) = rsz (apR Sg R)` for the measure. Closed, 0 admits. Remaining for (4): `rw_armF` (the present arm, from the closed pieces), the absent arm's branches, the measure and the induction.

*Finding while starting `rw_armF` (after 7.8aq): `CycleCutAll DT Sg` is not preserved by the extension `S2`.* `UTF`/`URF` take `CycleCutAll DT Sg` and the arm's later calls (`IHt S2 D0 ...`) need `CycleCutAll DT S2`, where `S2` is the extension of `Sg` to the atoms the step made fresh (the rewrite's `ea n`, `ea (S n)`, `ea (n+2)`, the bindings' renamed atoms). `CycleCutAll` quantifies over every pair `(a, T)` with `Sg a` `teqD` to `apT Sg T`, so a pair that mentions a fresh atom is a pair `Sg` says nothing about, and `S2` is an existential of the completeness lemmas (`rewrite_row_frontAD`, `bind_prop0_sorted_complete`, ...), not a function of `Sg`. So the hypothesis cannot be passed to the next call from the one before it; with only `Sg`'s property the induction cannot show the cut premise of `pkg_bind_propE2`/`pkg_bind_rowE3` for a bind that mentions a fresh atom (a bind of the fresh tail `r'`, or of a fresh field, which the absent-front arm does make).
- *What would make it provable.* (A) State the owner's hypothesis once, on the substitution of the whole derivation `Sd` over all atoms (including the ones W makes fresh, which the conversion from `typing` assigns up front), and thread `Sd` itself through the induction, with the steps proving only that each `S_k` agrees with `Sd` on the atoms in play (`Cov`-style). The package then needs no extension per step. This changes the statement of the induction (`Sg` fixed, `S2` replaced by an agreement fact) and the conversion from `typing` (it must name images for the fresh atoms in advance), but not the producers' content. (B) Prove `CycleCutAll DT Sg -> CycleCutAll DT S2` for the extensions the completeness lemmas build: the images of the fresh atoms are determined up to `teqD` by the factoring facts (`Sg x` is `S2 (s x)`), so a cycle through fresh atoms is the image of a cycle through old ones. This needs the shape of every producer's extension and is the larger proof.
- *DECISION NEEDED (architect).* (A) or (B). I recommend (A): the statement is the owner's ("the derivation's substitution cuts every cycle"), the conversion already builds one substitution for the derivation, and the induction becomes simpler. I did not start either; `rw_armF` and the absent arm wait on it, since their later calls are exactly the ones that need the premise.

*Ruling (A) and stage 7.8ar (`GoatCompleteCutAg.v`).* The architect ruled for (A): `CycleCutAll` is stated once, of the substitution `Sd` of the whole derivation, and the induction threads `Sd`, each call's `Sg` agreeing with it on the atoms in play. It is still statement A's only named hypothesis (`proofs/README.md`, "Statement A's named hypotheses", reads: of the substitution the derivation yields). Closed here: `AgreeOld n Sg Sd` (`Sg` is `teqD`/`reqD` to `Sd` on the atoms below `n`) and `cut_of_agree`/`rcut_of_agree`, which read the premise of `pkg_bind_propE2`/`pkg_bind_rowE3` at `Sg` off `CycleCutAll DT Sd`: the variable `Sg` makes equal to a type below `n` is one `Sd` makes equal to it (`ap_cong_onD`), so `Sd` cuts every presence on the way and `Sg` agrees (`teqD_Bool_inv`). What is left of (A), and is the real cost: `UTF`/`URF` replace `CycleCutAll DT Sg` by `CycleCutAll DT Sd` and `AgreeOld n Sg Sd`, and every step must hand the next call `AgreeOld n' S2 Sd`. For the old atoms that is `Cov`; for the atoms the step made fresh it says the extension `S2` agrees with `Sd` there. The completeness lemmas build `S2` as an existential, so they must be re-read as taking `Sd` and proving `AgreeOld`: for a fresh presence `p`, `S2 p` is `Unit` or `Bool` and is fixed by the front the factoring reads (so agreement is forced); for a fresh field or tail it is fixed up to `teqD`/`reqD` by the same factoring when the entry is present, and free when it is absent (where agreement is by choice, since an absent field image is unconstrained and `Sd`'s may be taken). The cut premise only reads presences, so agreement on presences is what is needed; the rest can be taken from `Sd`. The remaining work is that re-reading, producer by producer (`PkgD`'s fresh-atom images), plus the conversion from `typing` handing the induction the whole `Sd`.

*Stage 7.8as (twelfth slice of (4); `GoatCompletePkgC.v`, `GoatCompleteArmE.v`).* The obligation of (A) is localized in the package. `PkgC` is `PkgF` plus `CycleCutAll DT Sg -> CycleCutAll DT S2`, and `UTF`/`URF` now return `PkgC`; `PkgC_comp` passes the cut hypothesis from one call to the next, so the arms (`rw_armF`, the absent branches, the arrow, the record) need no cut reasoning of their own. Each producer owes one lemma `PkgC` from its `PkgF`: it is immediate for the steps whose extension is the old substitution (`PkgC_same`, with `PkgC_id`, `PkgC_bs`, `PkgC_sbT_var`, `PkgC_float`, `PkgC_meet`, all closed here), and it is the re-reading of ruling (A) for the steps that make atoms fresh. Both discharges the ruling allows prove it: from `CycleCutAll DT Sd` and `AgreeOld n' S2 Sd` (`cut_of_agree` for the pairs the binds meet), or directly by showing a cycle through fresh atoms is the image of an old one. **Still owed, producer by producer:** `PkgC` of `pkg_bind_prop_aeE`/`_nlE`/`pkg_bind_propE`, `pkg_bind_rowE`, the second routes `pkg_bind_propE2`/`pkg_bind_rowE3`/`pkg_bind_rowE2E` (their extension is the bound renamed copy), `pkg_rewriteUF`, and the absent-front composite. Closed, 0 admits.

*Stage 7.8at (thirteenth slice of (4); `GoatCompleteArm2E.v`).* `rw_armF`, the present-front arm of `unify_rD`, closed against `PkgC`. It composes `pkg_rewriteUF`'s step, the presence call, the field call and the rest call (on `nfR D2` of the rests, through `nf_pair`): each call's hypotheses come from `row_frontF`, `rw_ldafF`, `pkg_next_T`/`pkg_next_R`, `arrow_second_call`, `stable_okS_T` (for `OkS` and so `EvT`/`EvR` of the images) and the factorizations, each call's step from the induction hypotheses `UTF m`/`URF m` at the sizes the `rsz`/`tsz` accounting gives, the stable equation from `unify_rD_rw`, and the package from `PkgC_comp`. Also closed: `teqD_tsz`, `reqD_rsz`, `pkg_next_R`, `PkgF_basic`, and `EvT P` in `row_frontF`. The arm takes `RewriteUC` as a hypothesis, which is `pkg_rewriteUF` returning `PkgC`: that is the producer lemma owed (plan 7.8as); nothing else in the arm is assumed. Closed, 0 admits. Remaining for (4): the producers' `PkgC` lemmas, the absent arm's branches (found in the second row; field unification succeeds; `absent_clash`), the measure and the induction (the case split of `unify_tD`/`unify_rD` from this file, `arrow_second_call`, `rec_inv`, `row_var_bind`, the leaves).

*The absent-front arm: what it needs that no closed lemma gives (after 7.8at).* The present arm closed because every premise of its pieces is an invariant the package carries. The absent arm (front presence read `Bool`) is `pkg_rewriteAD`'s arm, and its hypotheses include two named premises from 7.8l that the owner's rule forbids in statement A, and which the 7.8n/7.8s notes record as not re-established step by step:
- `SideOk Sg R1 R2` (pair 1): the first row's front is absent, the second row has no entry of its label, and both end in one row variable; the guard `side_av` refuses though `Sg` unifies them. It is about the syntax of the two rows at one call.
- `FieldAgree Sg R1 R2` (pair 4): the front and the first entry of its label in the second row are both absent, and their fields agree under `Sg`. When W unifies two absent entries' fields (the field call succeeds) a derivation that keeps them apart is not an instance of W's result; `absent_clash` only handles the case where the field call fails.
Neither is an invariant of `PkgC`: an earlier step can make two tails coincide that the top-level rows keep apart, or bind a tail to an entry whose field `Sg` keeps apart. So the arm cannot be closed by assembling pieces. DECISION NEEDED (architect and owner), three options, in order of cost: (1) *change W* so the absent arm does not unify fields of two entries that are both settled absent (the checker already peels them: "an absent entry against its own tail, or two absent entries of one label"), and drop the guard for the pair-1 shape; then `SideOk`/`FieldAgree` are vacuous, the soundness lemmas redo (`unify_rD` changes), the checker's `unify_row` must match, and the differential re-runs; (2) carry both as predicates on the pair of rows the recursion calls and prove each step establishes them for the rows of the next call (the 7.8n option; large, and may be false for `FieldAgree`); (3) accept them as named hypotheses of statement A, which the owner's rule excludes. I recommend (1). Until it is decided the absent arm, and so the induction, cannot close.

*Ruling (1) and what the checker does (read from `unify/src/unifier.rs` and `checker/tests/absent_entries.rs`).* The checker's `unify_row` handles an entry whose presence is already `ABSENT` by `peel` (it drops the entry, `Peel::Rest`, whatever its rest is). Two entries of one label whose presences are both still open go through `must_be_absent`: only when their fields clash by head and both rests lack the label are they `settle_absent`ed without unifying fields; otherwise presences and fields are unified, exactly as W does. Both shapes of the ruling are already accepted: pair 1 is `two_rows_with_one_tail_and_an_open_entry_each` (and the two statement orders, both in `core_corpus.rs`), pair 4 is `field_types_held_until_the_presences_settle_give_one_verdict_in_either_order`. W also accepts every one of them (differential, 0 mismatches). So there is no verdict gap: `SideOk`/`FieldAgree` are premises about a *substitution* (the derivation's `Sg`) that W's step does not factor, not about a program W refuses.
- *Why the ruled W change is not a drop-in.* "Peel a front whose presence is syntactically `Bool` without unifying fields" is what the checker does, but the checker drops the entry whatever its rest is. In the proofs' conversion an absent entry equals its rest only when the rest lacks the label (`req_abs`, `nfR D`); `unify_rD_sound` would have to conclude `reqD D' (apR s (l^Bool: T | R1')) (apR s R2)` from `reqD D' (apR s R1') (apR s R2)`, which needs `R1'` to lack `l` at `D'`. Without that the peel is unsound for the calculus.
- *The sound version of the same change.* Peel an absent front **and record the lack**: when the front's presence is `Bool` and the rest does not yet lack the label, refine the kind of the rest's tail variable to lack it (`rupd D r (lacks + l)`: a `Good` step, `KR D D' sid` holds because the new kind is finer) and then drop the entry (`nfR` drops it: the rest now lacks `l`). That is the unifier's own knowledge (the entry is absent, so its label is not in the rest), it makes `SideOk` and `FieldAgree` vacuous for the same reason (no front stays absent without its lack, so no guard blocks and no absent field is compared), it only accepts more than W does today, and the checker needs nothing. It also answers the spine question of 7.8al in one move (the same refinement gives `spine_lacks`). Cost: `unify_rD` changes (one new arm and its fuel), `unify_rD_sound`/`_gsub`/`RS_` and the extraction redo, the differential re-runs. I recommend this over the unconditional peel and have not started it: it is a W change the architect should confirm before I redo the soundness lemmas.

*Stage 7.8au (the peel with a recorded lack; `GoatInfer.v`, `GoatInferUnify.v`, `GoatInferGuard.v`, `GoatCompleteSide.v`, `GoatCompleteRfRows.v`, `GoatCompleteNvU.v`, `GoatCompleteArm2E.v`, `core_corpus.rs`).* W: `unify_rD` has a new first arm. `absent_front D n R` returns `Some (D1, R')` when `R` is an entry `l^P: T; R'` with `P` absent (`is_abs P`), `D1` is `D` with the kind of `R'`'s tail variable extended by the lack of `l` (`lack_tail`, only for a tail below the supply `n`, so `DOk` is kept), and `R'` then lacks `l` at `D1`; the arm unifies `R'` with the second row at `D1` and never looks at the entry's field. It only fires where W used to rewrite the second row for an entry the substitution makes absent, so it accepts at least what W accepted. Proofs: `lack_tail_good` (the step is `Good D n sid D1 n`: the environment gains a lack and `DOk` is kept because the tail is below `n`), `absent_front_inv`, the new case of `unify_tD_sound` (`reqD_drop_abs` once `rlacksD_ap` carries the lack to the final environment), `unify_tD_gsub` (the induction hypothesis for the rest), and the case splits that unfold `unify_rD` (`unify_rD_maybe_step`, `unify_rD_rw` and its callers take `is_abs P = false`, which `unit_not_abs` gives from `apT Sg P = typ_Unit`; `unify_nv_aux` reduces `absent_front` on the present fronts it meets). Differential: 0 mismatches, with both orders of the pair-4 program added to `core_corpus.rs` (pair 1's two orders were already there).
- *Correction: the peel covers syntactically absent fronts only, so `SideOk`/`FieldAgree` are not yet vacuous.* `absent_front` fires on a front whose presence is the type `Bool` in the row W holds (a presence already settled, which W's eager substitution makes visible). `SideOk` and `FieldAgree` speak of `apT S P = Bool` for a presence *variable* `P` the derivation will make absent. Those fronts still take the old arm: `rewrite_row`'s guard refuses pair 1's shape (a tail shared with a second row that has no entry for the label) and the field call unifies the fields of two entries that are both to be absent (pair 4). The checker decides such a front absent when the other row has no entry for its label (`Ok(None) => bind_ty pres ABSENT`, then the rests). The matching W step is a second new arm in the `rewrite_row = None` case of `unify_rD`: when the front's presence is a variable `p` with `sat_b D (D p) Bool`, `raw l R2 = nil`, and the rest lacks `l` once `lack_tail` is applied, decide `p` absent (`bool_sub (p :: nil)`, as `absent_clash` does) and unify the normal forms of the rests at the refined environment. Its soundness is `absent_clash`'s plus the lack step of `lack_tail_good`; it needs the same cases in `unify_tD_gsub`, `unify_nv_aux`, the fuel lemmas and the extraction. I have not made it. DECISION NEEDED (architect): confirm this second arm (the first arm alone does not remove the two premises).
- *What the checker's `Ok(None) => bind_ty pres ABSENT` does (read from `surface_resolved`), for the condition "absence must be forced".* `surface` returns `None` only for a closed end or a row variable that lacks the label (or whose kind is appendable): the second row can never gain the label, so a front entry that must meet it can only be absent. That is forced, and it is the shape W's guard must not refuse. For a row variable that does not lack the label the checker does the other thing: it extends the variable (`v := l^pres': f; rest`) with the fresh `rest` made to lack the label (`banned.insert(label); self.lack(&rest, &banned)`). So the checker never decides absence where it is not forced, and no principality issue arises from `Ok(None)`.
- *The forcing argument for the second arm.* W's guard blocks only when the walk of the second row reaches a row variable `r` that is also the tail of the first row (`side_av`) and does not lack the label. Then the second row is `Y ++ r` with no entry for `l` in `Y`, and the first row is `l^p: T; X ++ r`. Any unifier `S` that made the front present would give `S(R1)` an entry for `l` that `S(R2) = S(Y) ++ S(r)` can only have inside `S(r)`, which is also inside `S(R1)`'s rest: `side_guard_passes`/`leijen_tailD` (`GoatCompleteSide.v`, `GoatCompleteRewriteD.v`) prove exactly that the guard never blocks a unifier whose first entry is present. So the guard blocks only where every unifier makes the front absent, and the rest must lack `l` for the entry to vanish (`req_abs`): forced as well. Deciding `p` absent and recording the lack there loses no unifier.
- *Why that is not enough, and the cheaper principled fix (new finding).* The checker's fresh rest always lacks the label (above); W's `rewrite_row` gives the fresh rest the kind of `r`, which may not lack it (shape 3). That is the one difference that makes the guard blockable and `ldR` fail at the rewrite (stage 7.8ad). If `rewrite_row` gave the fresh rest `rk_lack (drk D r) l` the guard `negb (rk_lack ...)` could not block on a tail W itself created, the rest would lack `l` at the entry's creation (so the absent-front arm of 7.8ad needs no composite argument), and `spine_lacks` would hold for every spine W builds. It only changes the kind of one fresh variable, but completeness of the rewrite (`rewrite_row_var_complete` and the walk's `Surf`) then needs the rest of the derivation's row to lack `l`, which holds when the surfaced entry is the first of its label (`SurfP`). I recommend it over the second arm.
- *Pair 4 (`FieldAgree`) is a different matter and no arm fixes it.* Two open entries of one label whose fields could still unify are unified by W *and by the checker* (`must_be_absent` fires only when the heads clash and both rests lack the label). The principal solution would leave the fields apart until the presences settle, and a derivation that makes both entries absent with different fields is not an instance of W's result; no user program reaches it (an open entry's field is constrained only through a held equation that holds when present), so no checker test can show the case, and verdicts agree. The premise is about the old atoms' images, which the extension `S2` cannot change. Closing it needs the factoring invariant relaxed to "up to atoms that occur only in absent fields" (a derivation substitution can be re-chosen there without changing any type up to `teqD`), a statement-level change to `PkgD`. DECISION NEEDED (architect): (i) approve the fresh-rest lack in `rewrite_row` over the second arm; (ii) decide how to close `FieldAgree`: relax the factoring invariant (my recommendation), or accept it as a named premise (the owner's rule excludes that).
- *Trying (i), the fresh-rest lack in `rewrite_row` (attempted locally and reverted).* The W edit is one line (`rupd ... (ea (n + 2)) (rk_lack K l)`, with `rk_lack` moved before `rewrite_row`) and `rewrite_row_sound` redoes in two lines (`Good_rupd` at `rk_lack (drk D r) l`, and the lack of the other labels read through `rk_lack`). Compilation then stops at `rewrite_row_var_complete` (`GoatCompleteSorts.v`): the extension must give the fresh rest `R0` the kind `rk_lack (drk D r) l`, which needs `rlacksD D1 l R0 = true`, and nothing in its hypotheses says the rest `R0` of `req (sR Sg r) (row_Maybe l P0 T0 R0)` has no second entry for `l`. The rows of the calculus are not required to have each label once (`req` is a congruence on rows, `NoDup` is a premise of `T_Record` only, `T_Spread` takes any `R`), so the lemma, and every lemma above it that builds an extension (`rewrite_row_spec`, `rewrite_row_complete`, `_specD`, `_specAD`, the front lemmas, `pkg_rewriteUD`/`AD`/`UF`), needs a new invariant on the rows the run holds: **each label occurs at most once in an image row** (`LabelsOnce`), carried by the package and established from the derivation. It is true of every row the language builds, and it is also the premise that makes the 7.8al spine premise and `ldR` at the rewrite provable, but it is a new invariant of the same size as `ldT`, so (i) is a slice of its own, not a one-line change; I have not started it.
- *Stage 7.8av, the second arm (made; `GoatInfer.v`, `GoatInferUnify.v`, `GoatInferGuard.v`, `GoatCompleteSide.v`).* Ruling: decide absence only where forced. In the `rewrite_row = None` case of `unify_rD` (the guard blocked) W now tries `absent_forced D n P l R1'`: the front's presence is a variable `p` with `sat_b D (D p) Bool`, and the rest `R1'` lacks `l` once the lack is recorded on its tail (`lack_tail`). It decides `p` absent (`bool_sub (p :: nil)`, as `absent_clash` does) and unifies the normal forms of the rests at the refined environment, result `scomp s2 (bool_sub (p :: nil))`. Soundness (`unify_tD_sound`: `lack_tail_good`, `bool_sub_ok`, `req_via_nfD`, `reqD_drop_abs` with `rlacksD_bool_sub` and `rlacksD_ap`) and `unify_tD_gsub` are closed; `side_blocks_absent` now states what remains true, that the guard returns `None` on the pair-1 shape (W no longer refuses the pair as a whole). Differential: 0 mismatches. **The forcing argument** (to be used by the completeness of the arm): `rewrite_row` returns `None` only through the guard, i.e. the second row is `Y ++ r` with no entry for `l` in `Y`, and `r` is the tail of the first row; by `side_guard_passes`/`leijen_tailD` no unifier whose first entry is present meets that guard, so every unifier makes the front absent; and `l^Bool: T | R1'` equals the second row only if `R1'` lacks `l` (`req_abs`), so the recorded lack is also forced. The arm therefore loses no unifier. With this arm the completeness case split is: `rewrite_row = Some`: the old arm, whose hypotheses no longer include `SideOk` (a blocked guard is the other case); `rewrite_row = None`: this arm, using the forcing argument. `SideOk` is thereby removed; `FieldAgree` remains for ruling (ii).
- *Ruling (ii), `FieldAgree`: what the natural derivation looks like, and why the relaxation is not a `PkgD` edit.* In the pair-4 program (`x = {...p, a: u}; y = {...q, a: v}; z = if true then p else q done; u + 1; if v then 1 else 2 done`), `T_Spread` forces the old entry's field type `T` to be the type of the new value (`e1 : {l^P: T | R}`, `e2 : T`), so the natural derivation makes the two absent entries' fields `Number` and `Bool`. W's `unify_rD` joins the two open entries and unifies their field variables `f1`, `f2` (the checker does too: its `must_be_absent` needs a head clash, and `f1`, `f2` are free variables). The merged variable is then unconstrained (the held equations `p => f = Number` and `p => f = Bool` are decided absent by the clash), W accepts, and the verdict agrees with the derivation, but **`Sg f1 = Number` and `Sg f2 = Bool` cannot both factor through `f1 := f2`**: that is `FieldAgree` failing for the derivation's own substitution. So the premise is false for natural derivations, not just unprovable, and the relaxation is needed: the factoring must hold for a re-chosen `Sg'` that differs from `Sg` on the field variables of absent entries only.
- *Why it is a state-level statement.* "Differs only on atoms that occur only in absent fields" is about every type of the state (the context, the other bindings), not about the two types a unifier call sees; `T_Spread`'s other uses of `T` (the result field, `e2`) are different atoms in W, which is what makes the re-choice sound, but a call of `unify_rD` has no way to say it. The relaxation therefore lives in the conversion from `typing` and in the induction's final state, not in `PkgD`: the extension and factoring statements keep their form, and the conversion constructs `Sg'` by re-choosing the absent-field atoms (it may, since they occur in no present position of the derivation's types). Two ways to take that: (a) the induction's statements gain a parameter `Free : atoms` (the atoms the conversion declares re-choosable), `PkgD`'s factoring reads `teqD (sT Sg x) (apT S2 (sT s x))` for `x` not in `Free`, and the conversion shows the atoms of `Free` occur only in absent fields of the state's types; (b) change W so it does not unify the fields of two open entries (hold `pres => f1 = f2` like a spread's equation), after which no merge happens and the invariant stays as it is, at the price of `unify_rD` returning held equations. I recommend (a) for the induction and the conversion to carry. DECISION NEEDED (architect): (a) or (b). This is the largest remaining item; I have not started either.
- *Decision on (a)/(b), made after reading the checker.* `unify_row`'s optional-entry arm (`unify/src/unifier.rs`, both `front` arms) does `must_be_absent`; if it holds, `settle_absent` (no field unification); otherwise `unify_presence`, `unify_method`, then **`unify_ty(field, b_field)` immediately**. `Held` entries are pushed only by `override_field` (the spread's own equation `pres => field = value`) and re-held at a scheme's use; `unify_row` never holds an equation, and the test `field_types_held_until_the_presences_settle_give_one_verdict_in_either_order` is about the spread's equations (`u + 1`, `if v ...` attach to the values, not to the merged entry fields). #667's step 3 ("defer field-type unification of two unsettled entries") is what was built as `absent_clash`/`must_be_absent`, for *clashing* fields only; the plan's own 2026-11-24 note says the pair W still unifies, two variable field types, keeps `field_blocks_absent`. So the checker merges the two variables eagerly and W matches it. By the standing rule (W matches the checker) I take **(a)**: the `Free` parameter, proof-internal. The final theorem is unchanged in what it claims about programs: it says W (hence the checker) accepts every program the rules type; `Free` only changes which substitution the induction factors, and the conversion that builds it from a derivation re-chooses the images of atoms that occur only in absent fields (the field atoms of the two joined entries), which no present type of the derivation constrains and which the rules do not distinguish (`req_absf`: an absent field's content is irrelevant). No premise reaches statement A.
- *How (a) is built, smaller than a `Free` parameter on every package.* The relaxation is needed at one place only, the absent arm's field call (and the same call in `pkg_rewriteAD`), where W merges the two absent entries' field variables `a`, `b`. At that call replace `Sg` by `Sg' = Sg` with `a` and `b` re-chosen to one canonical type (`Float`: it satisfies every sort, so the field condition `af`/`fld` holds). The lemma to prove, `rechoose_ok`: if `a` and `b` occur in the call's types only inside the fields of entries `Sg` makes absent and whose rests lack the label at `DT` (`OnlyAbs`), then for every such type `X`, `teqD DT (apT Sg X) (apT Sg' X)` (the absent entries are dropped by `nfT DT` on both sides, `req_absf`), and `KR`, `psA`, `af`, `ldT` are unchanged. The induction then runs the rest of the arm with `Sg'`, and the packages it returns factor `Sg'`; since `Sg'` and `Sg` are `teqD` on every type of the call, the call's caller (the arrow, the record, the rest call) reads the factoring of `Sg` up to `teqD` of those types, which is all `pkg_next_T`/`pkg_next_R` use. The statement of the induction gets one added hypothesis class, `OnlyAbs` on the types of the call (closed under a step's image: an atom inside an absent field stays inside an absent field), and the conversion from `typing` must show it for the atoms it declares re-choosable. Estimate: `OnlyAbs` and its closure under steps, 2 sessions; `rechoose_ok`, 2 sessions; wiring into the absent arm, 1 to 2 sessions; the conversion side belongs to the 7.8l item 4 work.
- *Stage 7.8aw (`GoatCompleteRechoose.v`; first piece of (a), closed).* `OaT Sg a T`/`OaR Sg a R` (with `DT`): `a` occurs in `T` only inside the field of an entry `Sg` makes absent whose rest lacks its label at `DT` (an absent entry's field is skipped, every other position must not mention `a`). `oa_teqD`: any `Sg'` that differs from `Sg` only at the type atom `a` reads such a type up to `teqD DT` (and such a row up to `reqD DT`); the proof drops both absent entries by `reqD_absD` and carries the rest by `reqD_rlacksD` and the induction hypothesis. Applied once for each of the two joined field variables it is the `rechoose_ok` the plan asked for at the type level; what is left of (a) is the induction's side (the hypothesis `OaT` on the call's types, its closure under a step's image, and the absent arm using `Sg'`) and the conversion's.
- *Stage 7.8ax (`GoatCompletePeel.v`, closed).* The two arms are reached for every absent front of the run. `lack_tail_mono` (recording a lack only adds lacks), `absent_front_some`/`absent_front_of_ld` (a front whose presence is the type `Bool`, with `ldR` at the front entry, is peeled: `ldR` gives `rlacksD D l R'` at `D` itself), and `absent_forced_some` (a front whose presence is a variable the derivation's `Sg` sends to `Bool`, with `KR` for the sort and `ldR` for the lack, satisfies `absent_forced`). So the old rewrite arm for an absent front is reached only through `rewrite_row = Some`, and `SideOk` never enters.
- *Stage 7.8ay (`GoatCompleteMeasure.v`, closed).* The induction's measure and the two arms that need no extension. `URFL m k` is the row induction hypothesis at the pair (`rsz` of the first row's image, `rlen R1 + rlen R2`), compared lexicographically; `URFL m 0` is `URF m`, so `rw_armF` is unchanged (the present arm shrinks `rsz`). `lack_pkg` records a lack on a tail variable as a `PkgC` whose extension is the old substitution (`KR_lack_tail` from `rlacksD_ap`, `DsrtA_lack_tail`, `ld_lack_mono`). `peel_armF`: a front with presence `Bool` is dropped; the call is on the rest at the same substitution (measure: same `rsz`, one entry fewer). `forced_armF`: a front whose presence is a variable `Sg` reads `Bool` and for which `rewrite_row` returns `None` (the forcing argument: `side_guard_passesD` shows a `Unit` presence never meets the guard); the call is on the normal forms of the rests after `bool_sub [p]` (`rlen_nfR_le`, `rlen_apR_bs`).
- *A limit on `CycleCutAt n` found while scoping it (needs your decision before it is built).* Restricting the cut to pairs `(a, T)` with `old n a` and `atT n T` does not make the rewrite step's obligation provable by a size argument alone. After the rewrite, `atT n' T` admits any type that mentions the fresh presence `P'` (which `S2` reads `Unit`) in front of a field that mentions `a` only under an absent entry; `occ_pres a T` lists `P'` and `S2 P' = Unit`, so `CycleCutAt n' S2` is false for such a pair, though the pair is a legitimate cycle (cut by the absent entry). The copy argument repairs it when the front presence `P` is a variable `v` (rename `P'` to `v`: the pair becomes an old pair at `Sg`, where `Sg v = Unit` contradicts nothing because `CycleCutAll` would then demand `Sg v = Bool` for a cycle that does not exist). It does not repair a front whose presence is the literal type `Unit` (a `Maybe` entry made present by a substitution): no atom reads `Unit` to copy, and `CycleCutAll` constrains literals not at all. Options: (1) state `CycleCutAll`/`CycleCutAt` over the presences that are not literal `Unit` (the strong form currently demands `Bool` of every presence variable with the atom in its field, even a present one); (2) weaken the demand to the paths that actually close the cycle (one `Bool` presence per path), at the cost of a path-indexed `occ_pres`; (3) restrict the pairs to the ones the calls make (types reachable from the program's originals), which needs a reachability invariant. I recommend (2): it is what the owner's "both absent" ruling says, and it makes the rewrite step's obligation the size argument.
- *Ruling on the limit above (option 3).* `CycleCutAll` stays as stated. Dropping presence variables read `Unit` from the demand (or demanding one `Bool` per path, option 2) admits a derivation that keeps an entry on a cycle present while cutting a deeper one; W cuts every entry with the atom in its field (`occ_any`), so the hypothesis would sit below W and completeness would fail. Such a typing is not a goat typing under the owner's rule. `CycleCutAt n` is therefore restricted to the pairs W's calls meet, carried by the package as a reachability invariant: a call's types are images of the program's original types, so the fresh presence `P'` appears only where it stands for the front entry the derivation has present (`Sg` reads its front `Unit`), and a derivation cannot put such an entry on a cycle present. What this needs, still to be built: the invariant (a call's types are `apT s_acc` of originals, closed under each step), the copy argument for the bind steps, and the rewrite step's argument that `P'` occurs only in the matched entry.
- *Two things the induction still needs, found while writing the absent arm (not yet built; both need your decision).* (1) **The measure.** `URF m` measures `rsz (apR Sg R1)` alone. The peel arm calls `unify_rD` on the rest of an absent front, whose `rsz` is the same (an absent entry is not counted), so `rsz` does not decrease there and the second arm's call on `nfR (bool_sub ...)` of the rests does not either. The statement needs a lexicographic measure `(rsz (apR Sg R1), rlen R1 + rlen R2)` (`rlen` the number of entries): a present arm decreases `rsz`; a peel and the second arm shrink `R1` by an entry (`bool_sub` and `nfR` never lengthen a row); the `Empty`/`Maybe` swap keeps both and is handled inline by one more unfolding. `UTF`/`URF` and `rw_armF` change accordingly (the IH is stated for every smaller pair). (2) **`PkgC`'s cut field is not provable for the existential extension.** `CycleCutAll DT S2` quantifies over all atoms, but `S2` is an existential of the completeness lemmas on atoms beyond the supply, where it can be any substitution; the property can only be claimed for pairs below the supply (`CycleCutAt n'`: `old n' a`, `atT n' T`), and for those the fresh atoms of a renaming step are copies of old atoms (`S2 y` is `teqD` to `Sg x`), so a cycle through copies is the image of one through originals (replace each fresh atom by its original; presence variables correspond one to one), while the rewrite's fresh atoms (the new entry's `p`, field and tail) are pieces of `Sg r`'s image and need the structural argument of ruling (A). I recommend restating `UTF`/`URF`/`PkgC` with `CycleCutAt n`, proving the renaming steps by the copy argument, and the rewrite step by the front's structure (a fresh presence is `Sg`'s front presence, `Unit` or `Bool`; a cycle through a present entry is impossible by size).
- *What the first arm does to them.* They are premises of `pkg_rewriteAD`, which still runs for a variable-presence front and for a syntactic `Bool` front the new arm declines: the front is absent but the rest does not lack the label even with the lack recorded (the rest contains an entry for `l`, or its tail variable is not below the supply). The completeness induction owes: **for a row of the run, an absent front is peeled** (`absent_front D n R <> None`), from the rows' well-formedness (an old tail variable, no entry for the label in the rest). Then the arm that needs `SideOk`/`FieldAgree` is unreachable and those names go. That lemma, the `PkgC` of the peel step (`Good`, the extension is the old substitution, so `PkgC_same` applies once `PkgF` of a `Good` environment refinement is shown), and the check that the spine premise of `row_var_bind` follows from the recorded lack are the remaining work; the same refinement (`lack_tail`) is what gives `spine_lacks` for a spine the peel just normalized.

*Stage 7.8az (`GoatCompleteCut.v`, `GoatCompletePkgC.v`; step 1 of the ruling on `CycleCutAt`, closed).* `reach` is a pair of predicates on the types and rows below a supply (`rcT RC n T`, `rcR RC n R`); `CycleCutAt DT RC n Sg` is `CycleCutAll` restricted to pairs with `old n a`, `pf T`, `atT n T` and `rcT RC n T` (rows alike), and `CycleCutAt_of_All` gives it for any `RC`. `PkgC DT RC D Sg n s D' n' S2` now reads `CycleCutAt DT RC n Sg -> CycleCutAt DT RC n' S2`; `PkgC_comp` is unchanged in shape (the middle supply `n1` is shared). `PkgC_same` and `PkgC_of_triv` now fix `n' = n` (a same-substitution step that raises the supply would expose `Sg` on atoms it does not constrain); every user of them already had `n' = n`. `UTF`/`URF`/`URFL`, the arms and the bind wrappers (`pkg_bind_*_cut`, `row_var_bind`) take `RC` and the reachability hypothesis of the pair they read. What stays owed, producer by producer: the `PkgC` of the bind routes and `pkg_rewriteUF`, and the choice of `RC` the final induction instantiates. For the bind routes the leaf `bind_prop0_sorted_complete` already returns `Img Sg S2` (every type atom of `S2` reads as some `Sg z`) and `Cov Sg S2`, which is the copy property; what it does not return is the correspondence between the fresh atoms and the old atoms they copy (`RenN`), which the leaves `pkg_bind_prop_aeE`/`_nlE`/`pkg_bind_propE` hold locally and drop.

*Stage 7.8ba (`GoatCompleteOccRen.v`, closed; first piece of the bind-step `PkgC`).* `RenShape s` says every old type atom goes to a variable or `Float` and every row atom to a row variable (what `RenN` gives). Under it: `is_abs_ren`, `occ_any_ren_mut` (`occ_any b (apT s T)` gives an atom `z` with `sT s z = Var b` and `occ_any z T`) and `occ_pres_ren_mut` (each `p` in `occ_pres b (apT s T)` is `sT s x` for an `x` in `occ_pres z T`, with `sT s z = Var b`). So a cycle at the extension through a renamed type is the image of a cycle at the old substitution, and the cut's demand `S2 p = Bool` is the old demand `Sg x = Bool`. **What the bind step still owes.** The step substitution is not a pure renaming: it is `sbT a T'` after the renaming, so the bound atom `a` goes to the renamed copy `T'` and `RenShape` holds only for the renaming part `rho`. The cut transfer therefore splits an atom of `apT s T0` into the part from `rho` (this lemma) and the part inside `T'` (a copy of the bound type, whose occurrences of `a` are excluded by the occurs check `a notin ftv T'`, or cut by `bind_prop_nf`). The leaves `pkg_bind_prop_aeE`, `pkg_bind_prop_nlE` and `pkg_bind_propE` hold `RenN n n' rho` locally and must export it, with `Es : s = sbT a (apT rho T) after rho`, for that split.

*Stage 7.8bb (`GoatCompleteBindE.v`, `GoatCompleteBindN.v`, `GoatCompleteCut.v`; step 1 of the bind-step `PkgC`, closed).* `pkg_bind_prop_aeE`, `pkg_bind_prop_nlE` and `pkg_bind_propE` now conclude `exists s D' n' S2 rho, bind_prop D a T n = Some (s, D', n') /\ PkgF ... /\ RenN n n' rho /\ s = scomp (sbT a (apT rho T)) rho`: `rho` is `scomp sr sp` (the two pushes) for the sorted routes and `scomp sid sid` for the scalar leaf (where `apT rho T = T`). `pkg_bind_propE2` concludes the same with `RenN n n' rho` and `s = scomp (scomp (sbT a (apT rho T2)) rho) (bool_sub ps)`, where `ps = occ_pres a T` and `T2 = nfT D (apT (bool_sub ps) T)` is the type the inner route binds; so the E2 step is the bind of `T2` composed after the presence decision `bool_sub ps`, which is not a renaming (it maps presence variables to `Bool`). `pkg_bind_propE2_cut` discards the new conjuncts. No consumer other than that wrapper and `pkg_bind_propE2`'s own call of `pkg_bind_propE` changed; 0 admits, no axioms, differential 0 (cold `make -j1 ci` on the branch before this stage).

**What step 2 (the bind-step `PkgC`) needs, found while reading.** The cut for `CycleCutAt DT RC n' S2` at a pair `(a', T')` with `rcT RC n' T'` reads `T' = apT s T0` for the closure hypothesis the ruling fixes (`rcT RC n T0`, `pf T0`, `atT n T0`). The pull-back to `Sg` is not a pair at `(a, T0)` but at `(z, apT (sbT a T) T0)`: a cycle at `a' = rho z` through `apT s T0` passes either through atoms of `T0` renamed by `rho` or into the copy `apT rho T` of the bound type, and in the second case the old cycle runs `z -> T0 -> a -> T -> z`, i.e. it is a cycle of the type `apT (sbT a T) T0`, not of `T0`. So the closure hypothesis must also give `rcT RC n (apT (sbT a T) T0)` (RC closed under the bind of any held pair, before the renaming), or the cut must be applied twice (at `(z, T0)` and at `(a, T)`, which `CycleCutAt` at `Sg` gives if `T` is also reachable at `n`; that is a second obligation on the final `RC`, not yet checked). The second route needs no new closure but a path-splitting lemma on `occ_pres` through `apT (sbT a T)`; the first is one hypothesis. Not decided: both are conditions on the final `RC`, which is fixed with the final induction; neither is proved.

*Stage 7.8bc (`GoatCompleteOccRen.v`, `GoatCompleteBindE.v`; closed; second piece of step 2).* `rocc_any_ren_mut` and `rocc_pres_ren_mut` are the row-variable twins of the type-variable lemmas (each `p` in `rocc_pres r (apT s T)` is `sT s x` for an `x` in `rocc_pres q T` with `sR s q = row_Var r`), so the row conjunct of `CycleCutAt` transfers the same way. `RenShape` now lives in `GoatCompleteBindE.v` (with `RenShape_sid`, `RenShape_comp`, `RenShape_push`, `RenShape_push_r`) and the four type leaves export it next to `RenN`. **Ratified closure** for the bind-step lemma: `rcT RC n' T'' -> exists T0, T'' = apT s T0 /\ rcT RC n (apT (sbT a T) T0) /\ pf T0 /\ atT n T0`; the final `RC` discharges it for W's calls. **What the type conjunct still needs, in order.** (i) `sT rho a = typ_Var a` exported by the sorted leaves (the push skips `a` because its sort is already `k`; the scalar leaf has `rho = sid`), so that `s a = apT rho T`; (ii) for old `x <> a`, `sT rho x = typ_Var a` is impossible (`rho x` is `x` or a fresh `ea m`, and `a` is old), so `s x = rho x` and `apT s T0 = apT rho T1` for `T1 = apT (sbT a T) T0` (`ap_agree`, `apT_comp`); (iii) `a'' in ftv (apT rho T1)` gives `z` by `ftv_ren1` and `occ_pres_ren_mut` gives `z'`, `x` with `x` in `occ_pres z' T1`; a lemma `In x (occ_pres z T) -> z in ftv_typ T` (through `occ_any`, not yet proved) puts `z'` in `ftv T1`, hence old and not `a`; (iv) `teqD (Sg z') (apT Sg T1)` from `S2 a'' = apT S2 (sT rho z')` equal to `Sg z'` by `PkgD` and `apT S2 (apT rho T1)` equal to `apT Sg T1` by `ap_cong_onD` and `PkgD`'s per-atom equalities; (v) `CycleCutAt` at `Sg` for `(z', T1)` gives `Sg x = Bool`, and `teqD_Bool_inv` on `teqD (Sg x) (S2 p)` gives `S2 p = Bool`. The row conjunct is the same with `rocc_*`. The E2 route first composes with `bool_sub ps`, whose atoms `S2` already decides `Bool` (the cut premise), so its transfer is the inner route's plus that fact. Still owed after that: the row bind leaves' exports, the rewrite-step `PkgC` (step 3), the absent-variable arm (4), the spine premise (5) and the final induction (6).

*Stage 7.8bd (`GoatCompleteBindStep.v`, `GoatCompleteBindPkgC.v`; closed; the bind of a type variable carries the cut).* The type and row conjuncts of `CycleCutAt` transfer through any step of the form `s = u` after a renaming `rho`, where `BindShape n rho s u` collects the only facts about the binding `u` that the transfer reads (`u` keeps `pf`/`atT` and `prf`/`atR` of the held pairs, `apT s T0 = apT rho (apT u T0)` on rows and types, and `s` agrees with `rho` on every old atom of an image of `u`). `cut_step_T` and `cut_step_R` are the two conjuncts: an atom `a''` of a reachable `T'' = apT s T0` is `rho z` for an atom `z` of `T1 = apT u T0` (`occ_pres_ren_mut`, with `occ_pres_src` putting `z` in `ftv T1`), the equation at `S2` pulls back to `teqD (Sg z) (apT Sg T1)` through the step's `PkgD` equalities and `ap_cong_onD`, `CycleCutAt` at `Sg` for `(z, T1)` gives `Sg x = Bool` for each presence `x` on the cycle, and `teqD_Bool_inv` carries it to `S2 p = Bool`. `bind_shape_T` instantiates `BindShape` for `u = sbT a T` (needs `sT rho a = typ_Var a`, now exported by the leaves). `PkgC_bind_propE` is `pkg_bind_propE` with `PkgC` in place of `PkgF`, under the ratified closure hypothesis (stated for every renaming `rho` the leaf could return, since `n'` and `rho` are existential in the leaf). **Still owed in step 2.** The row-variable binds (`pkg_bind_rowE`, `pkg_bind_rowE3`, `pkg_bind_rowE2E`): their step is `sbR r (apR rho R0)` after `rho` after `bool_sub ps`, so `u = scomp (sbR r R0) (bool_sub ps)` and the same `BindShape` facts need `r` old with `sR rho r = row_Var r`, and `bs_ftv_out`/`bs_frv_in` for the presence decision; the E2 route of `propE2` (`bool_sub (occ_pres a T)` then `nfT`) is `u = scomp (sbT a T2) (bool_sub ps)` the same way, with `T2 = nfT D (apT (bool_sub ps) T)` standing for `T`. Steps 3 to 6 are unchanged.

*Stage 7.8be (`GoatCompleteBindStep.v`, `GoatCompleteBindPkgC.v`, `GoatCompleteBindE.v`, `GoatCompleteBindN.v`, `GoatCompleteProdE.v`; closed; step 2 done).* Every bind route now returns `PkgC`. `BPre b` says `b` sends each type atom to itself or `Bool` and fixes row atoms (`bool_sub` and its compositions); `bind_shape_pre` turns the `BindShape` of a binding `u0` into that of `scomp u0 b` when the atoms `u0` inserts are ones `b` fixes, and `bind_shape_R` is the row-variable twin of `bind_shape_T` (needs `sR rho r = row_Var r`). `StepClosure RC n n' s u` names the ratified closure and `cut_step` packages `cut_step_T`/`cut_step_R`. The leaves `pkg_bind_rowE`, `pkg_bind_rowE3` and `pkg_bind_propE2` export the renaming, `RenShape`, the fixed bound atom, the bound row's (type's) `prf`/`atR`/non-occurrence facts and the step's pointwise form (`s` agrees with `scomp (scomp (sbR r (apR rho R0)) rho) b`); `pkg_bind_rowE2E` now names its extension (`Sg`, supply `n`). `PkgC_bind_rowE`, `PkgC_bind_rowE3`, `PkgC_bind_rowE2E` (by `PkgC_same`) and `PkgC_bind_propE2` are closed, each under the closure hypothesis stated for the canonical step. 0 admits, no axioms.

*A finding while scoping step 3 (DECISION NEEDED, architect and owner).* `CycleCutAll DT Sd` as stated quantifies over every type `T`, not only the program's, and it is false for most programs that use optional entries both ways. Witness: atoms `a`, `p`, `q` with `Sd a = {R}` for a closed row `R` lacking `k`, `Sd p = Unit`, `Sd q = Bool`; take `T = {k^q: {l^p: a | R} | R}`. Then `a in ftv T`, `apT Sd T = {k^Bool: _ | R}`, which `reqD_absD` makes `teqD` to `{R} = Sd a`, and `occ_pres a T = [q; p]` demands `Sd p = Bool`. So statement A holds vacuously for those programs. The restriction `CycleCutAt` (pairs with `T` reachable) is what the induction uses, but the rewrite step shows that a restriction on `T` alone is not closed under W's steps either: after `rewrite_row` binds a tail `r` to `l^P': T' | r'`, the image `apT s0 T0` of a reachable `T0` that holds `r` behind an absent entry forms the pair `(T', apT s0 T0)` whose `occ_pres` lists `P'` (read `Unit` by the extension) although no call ever binds `T'` against that type (the field call binds `T'` to the old field). So `PkgC` of `pkg_rewriteUF` is not provable with `RC` = images of the original types.


*Stage 7.8bf (design only; no proof or Rust change): the cut hypothesis tied to the program.* The owner's decision (2026-12-06, "tie it to the program"): restate statement A's one named hypothesis over the program's own spread equations, the held equations `p => field = value` that each spread `{...r, l: v}` creates, so that it excuses only real self-containing loops in that program. The constraints: it stays the only named hypothesis; it does not mention W's run; a program with no loop through optional fields satisfies it with nothing to check; and it discharges the per-step cut obligations, the rewrite step included.

**The short answer.** The goal is reachable, but not as a restated hypothesis alone. A loop of the program's spread equations is a fact about *which types are the same variable*, and a derivation has no variables to say it with: 7.8ae showed that a derivation's types are finite trees in which every equation `field = value` already holds, and that a one-cut derivation is not distinguished from a both-cut one by anything in it. So the equations have to come from the program text, with one variable per position of the program, which is a constraint generator for the whole calculus. The generator does not have to be a second typing relation (option 2's solution semantics and its soundness are not needed), but W's atoms must then be related to the generator's positions, which is a provenance map threaded through the induction and through `infer`. That is the cheapest correct option I found, about 15 to 24 sessions; it is set out below with a stop point after its first 5 to 7.

**(1) The statement and where its data comes from.** A new W-free file (working name `GoatLoops.v`) holds the program side; nothing in it mentions `infer`, `unify_tD` or a substitution of W.

- *Positions and the generator.* `gpos` is a path into the *let-expanded* program (a use of a let-bound value at path `u` regenerates the bound value's equations at path `u`, so each instance of a generalized scheme gets its own copy, as W's instantiation re-holds a scheme's equations at each use) together with a role (the type of the node; for a spread, its presence `π`, its old field `φ` and its value `ν`). `gty`/`grow` mirror `typ`/`row` over `gpos` variables, plus the derived row terms `gfld R l`, `gpres R l`, `grest R l` (the field, presence and rest of label `l` in row `R`), which stand where W's `rewrite_row` makes fresh atoms. `cgen : exp -> geqs` is a `Fixpoint` over the syntax: `hard` is the list of equations the rules impose (application, `if`, operators, record, projection, restriction, spread, match, letrec groups, instantiation copies), `held` is the list of `(π, φ, ν)`, one per spread instance. A `Fixpoint` on the program text cannot pair with anything else, so the equations need no index on `typing` and no parallel judgment.
- *Loops.* `gsim E` is the least congruence on `gty`/`grow` containing every equation of `hard E` and the equation `φ = ν` of every held triple, closed under label decomposition of rows (`R1 ~ R2` gives `gpres R1 l ~ gpres R2 l`, `gfld R1 l ~ gfld R2 l`, `grest R1 l ~ grest R2 l`; a closed row that lacks `l` gives `gpres R l ~ Bool`). `gin E P S T` says `T` contains `S` in one step up to `gsim E`: as the field of an optional entry with presence `P`, or through an arrow or a required field (`P = Unit`). These are the edges `occ_any`/`occ_pres` follow. A loop is a closed `gin` walk: `loop_pres E P` says `P` is the presence of an optional step of some walk from a type back to a `gsim`-equal of itself. Every held equation is in the walk's equality, whatever its presence: the loop is the cycle of the equations, as the checker's graph reads it (`E1 -> E2` when `E1`'s value contains `E2`'s field), not of the equations the derivation happens to keep.
- *The hypothesis and the theorem.*

  ```coq
  Definition CutLoops (e : exp) (Sd : gpos -> typ) : Prop :=
    forall P, loop_pres (cgen e) P -> gev Sd P = typ_Bool.
  Definition LoopFree (e : exp) : Prop := forall P, ~ loop_pres (cgen e) P.

  Theorem W_complete : forall e T Sd,
    atyping nil nil e T Sd -> CutLoops e Sd -> (* W accepts e, and T is an instance of its type *).
  Corollary W_complete_loopfree : forall e T,
    typing nil nil e T -> LoopFree e -> (* the same conclusion *).
  ```

  `gev Sd` reads a generator term through `Sd` (a derived `gpres R l` reads the presence of `l` in `gev Sd R`, `Bool` when that row lacks it). `atyping D G e T Sd` is `ctypingQ` (the induction's own normal form, still to be rebuilt for records: 7.8l item 4) with one more index, the type the derivation chose at each position: at a spread node `Sd π`, `Sd φ`, `Sd ν` are its `P`, its `T` and its `T`; at an instantiated use the copy's positions read the instance substitution applied to the bound value's annotations (so contexts carry, with each let-bound name, the annotation of its value). Two lemmas tie it to the calculus: `atyping_typing` (erase the index) and `typing_atyping : typing nil nil e T -> exists Sd, atyping nil nil e T Sd` (the conversion that is owed anyway; positions are syntactic, so the cofinite-binder problem of 7.8ae's index does not arise: the annotation of a binder's body does not depend on the name chosen for the binder). **The pairing objection does not apply**: the hypothesis speaks of `Sd`, `Sd` is an index of the `atyping` derivation the theorem quantifies over, and the induction runs on that same derivation; the plain `typing` premise of the corollary is turned into one by `typing_atyping`, and `LoopFree` holds for whichever `Sd` comes back. The generalized atoms of a let's definition copy are names chosen per avoid set `B` in `ctypingQ`; the demand `= Bool` is invariant under renaming them, so the annotation may fix one `B`.

**(2) Why it meets the four constraints.**

- *Only named hypothesis.* `CutLoops` replaces `CycleCutAll`; `LoopFree` is a property of the program, not a hypothesis of the theorem (the corollary is the case where `CutLoops` is free).
- *Not circular.* `cgen`, `gsim`, `gin`, `loop_pres` and `gev` are defined on the program text and on `Sd`; W, its fresh atoms and its substitutions do not occur. The loops are those of the equations, so W's choice of where to cut cannot change what the hypothesis demands (unlike `CycleCutAt`, whose pairs were images of W's run).
- *Not vacuous; "no loop" holds trivially.* `LoopFree e -> forall Sd, CutLoops e Sd` is one line (no loop, nothing demanded). What `LoopFree` means is fixed by one lemma, `loopfree_of_solution`: *if some assignment satisfies every equation of `cgen e`, hard and held, with finite types, where an absent label keeps its field as a subterm of the row (rows read as finite maps from labels to presence and field), then `LoopFree e`.* Proof sketch: a loop is a class that contains itself through `gin` steps; under such an assignment each step goes to a strict subterm (an arrow part, or the field of an entry, absent or not, since the field is kept), so the image of the class would be a strict subterm of itself. An ordinary program meets it with its natural derivation: `T_Spread` already makes each old field equal to its value, and every absent entry's field can be chosen as its held equation's value (`req_absf`: an absent field is irrelevant), which is a finite choice unless that value contains the field, that is, unless there is a loop. So a program has a loop exactly when some spread's record would have to contain itself even with its entry absent, which is the owner's "real self-containing loop". `LoopFree` is decidable (a finite closure over the let-expanded positions and the program's labels), so it can be computed on examples and checked against the checker's `Forced::Cycle` diagnostic on the corpus (slice S2).
- *Strong enough.* The induction carries a provenance map `h` from W's atoms to generator terms with two invariants: (H1) every pair a unifier call is given, and every equality of W's substitution, is `gsim` under `h` (W only ever unifies a rule's equation or a held equation, and its cuts set presences that the hypothesis already demands `Bool`); (H2) for every presence atom `p` in play, `sT Sg p` is `gev Sd (h p)` (both are `Unit` or `Bool`). At a bind `a := T` with `a` in `T` behind optional entries, the path in `T` to `a` maps under `h` to `gin` steps from `h T` to `h a`, and (H1) gives `h a ~ h T`, so the walk is closed and every `p` in `occ_pres a T` maps to a presence on a loop; `CutLoops` gives `gev Sd (h p) = Bool`, and (H2) gives `sT Sg p = Bool`, which is the premise of `pkg_bind_propE2`/`pkg_bind_rowE3` (the row twin through `rocc_pres_row` is the same). *The rewrite step* extends `h` canonically: `rewrite_row`'s fresh entry `l^P': T' | r'` in a tail `r` gets `h P' = gpres (h r) l`, `h T' = gfld (h r) l`, `h r' = grest (h r) l`; label decomposition gives `gpres (h r) l ~ h P` for the front's presence, and (H2) for `P'` is the extension reading the front's presence. Nothing quantifies over "reachable pairs" any more, so the pair of 7.8be (`T'` against an image holding `r` behind an absent entry) is no obligation: only W's actual binds need a closed walk, and (H1) supplies it. *The bind steps* extend `h` to a renamed copy by `h (rho z) = h z`, which is what the leaves' exported `RenN`/`RenShape`/`rho` already give.
- *Two places this is conservative, stated so they are not mistaken for gaps.* (a) A held equation whose presence is forced absent for another reason still closes a loop in `gsim`; W, which drops such an equation without unifying it, may then keep another entry of that loop present, and `CutLoops` demands it absent. The theorem says nothing about that derivation; it is never too weak. (b) Sort-driven bindings to `Float` (`meet_float`) are not equations of `cgen`; they bind to a scalar, which has no `gin` steps, so (H1) holds up to them and no walk changes.

**(3) Slice plan.** A session is one agent run of the size of 7.8t to 7.8be. Each slice is closed, 0 admits, no axioms.

| Slice | Content | Sessions |
|---|---|---|
| S1 | `gpos`, `gty`/`grow`, let-expansion, `cgen` for every construct of `ctypingQ` (records, spread, restrict, methods, groups, `Mu`, letrec groups) | 3–4 |
| S2 | `gsim`, `gin`, `loop_pres`, `CutLoops`, `LoopFree`, `loopfree_of_solution`, a decision procedure with its correctness, and a differential: `LoopFree` against the checker's `Forced::Cycle` over `core_corpus.rs` | 2–3 |
| — | **Stop point.** S1 and S2 give the W-free statement and the evidence that it is the owner's rule. If the differential disagrees, the definition of a loop is wrong and nothing after it should start. | — |
| S3 | `atyping` (annotated `ctypingQ`), `atyping_typing`, `typing_atyping` (as an increment of the owed conversion, 7.8l item 4) | 3–5 |
| S4 | The unifier side: `PkgC`'s cut field becomes (H1)/(H2) for an extended `h`; the producers (bind routes, `pkg_rewriteUF`, the absent composite, peel, forced arm) redone against it; `RewriteUC` discharged | 3–5 |
| S5 | The `infer` side: `h` and (H1)/(H2) through every construct (spread and its held triple, `decide_held`, let generalization and instantiation copies, letrec, records, projection, restriction, match), meeting the final induction (step 6) | 4–7 |

Total 15 to 24 sessions, against the 1 to 2 that option 3 cost when it was chosen. Steps 4 (absent-variable arm) and 5 (spine premise) of the earlier list are unchanged; step 3 (the rewrite step's `PkgC`) becomes part of S4; step 6 (the final induction) absorbs S5. The 11-to-16-session estimate of option 2 (7.8ae) did not include the cut: its "cut premise for free" needs this same `h`, so option 2 in full is S1 to S5 plus a solution semantics and its soundness, strictly more.

**(4) What survives of steps 1 and 2 (7.8az to 7.8be).**

- *Kept as is.* `occ_pres_ren_mut`, `occ_any_ren_mut`, `rocc_*_ren_mut`, `occ_pres_src`, `is_abs_ren` (they map a path in a renamed type back to a path in the original, which is how `h` is read through a copy); `RenShape` and its lemmas; every leaf export of 7.8bb/7.8bc/7.8be (`RenN`, `rho`, the fixed bound atom, the step's pointwise form, `prf`/`atR` and non-occurrence of the bound row), which are exactly the data to extend `h`; the `PkgC` slot in the package with `PkgC_comp`/`PkgC_same` and its threading through `UTF`/`URF`/`URFL`, the arms and the measure; the `_cut` wrappers, with their premise read from the walk instead of from `CycleCutAt`.
- *Reused in shape.* `cut_of_agree` (7.8ar) is (H2)'s reading; `cut_step_T`/`cut_step_R` and `BindShape` (a cycle through the new state is the image of one through the old) become the lemma that the extended `h` maps the step's paths to walks, about half of the proof carrying over.
- *Dropped.* `CycleCutAll`, `CycleCutAt`, `reach`/`RC`, `StepClosure` and the ratified closure, `AgreeOld`, and the plan's open question on the final `RC`. `proofs/README.md`'s "Statement A's named hypotheses" is rewritten for `CutLoops`.

**Alternatives that are cheaper and break a constraint, for the record.** (X) State the cut at the binds W actually makes (2 to 3 sessions): circular, as the architect ruled. (Y) Keep `CycleCutAll` as it is: vacuous for most programs with optional entries (7.8be). (Z) A purely syntactic over-approximation of loops without types: cannot see flow through higher-order code, so it either misses loops (unsound for the theorem) or calls ordinary programs loops (vacuous).

**DECISION NEEDED (architect, then owner on cost).** Approve the generator route with the stop point after S2, or choose otherwise. I have not started S1.

*Amendment to 7.8bf (2026-12-06, approved by the architect after the S2 go/no-go): live held triples.* The definition of a loop in (1) changes in two places. (i) A held triple `(pi, phi, nu)` is *live* when the rule equations alone (`hard`, closed under the same rules) do not make `pi` equal to `Bool`. Only live triples join the equality: `gsim` is the closure of `hard` plus `phi = nu` for the live triples, not for every triple. (ii) A loop presence is the presence `pi` of a live triple whose field `phi` reaches itself through one or more steps up to `gsim`. A step goes into an arrow's parts, a group's arguments, or a record's field `gfld R l` whose presence `gpres R l` is not `Bool`; no step is required to be optional. Why: with every triple in the equality, a spread onto a record that lacks the label (T_SpreadL) puts the shared absent field `gfld Empty l` equal to the spread's value, and a legitimate knot through that value then reads as a loop. The corpus program `ball = {x: 1, moved: program(self) ...}; other = {...ball, again: program(self) do self.x done}; other.again()` was the one disagreement out of 30,756. The checker holds no equation for a spread onto a lacking row and skips presences already decided absent, which is what (i) says. (H1) survives: when `pi` is `Bool` from the rule equations alone, W's substitution sends `pi` to `Bool` too, so W drops that held equation and never unifies it. Reading (ii) against the checker's graph: an equation points at another when its value reaches the other's field, and an entry is cut when its equation reaches itself, which is the closed walk from `phi` to `phi`; it also covers a value that holds its own field through a required entry, which the checker cuts as well (`must_be_absent`). The conservative case (a) of (2) stands for live triples only.

*Stage 7.8bg (`GoatLoops.v`; slice S1 of 7.8bf, closed).* The route was approved with the stop point after S2. `GoatLoops.v` imports `Goat_ott.v` and `GoatDefs.v` only; nothing in it names `infer`, a unifier or a substitution of W.

- *Positions.* `gpos` is `(gpath * grole)`. A path lists child indices from the node up to the root (child `i` of `u` is `i :: u`), which keeps the generator structural. The roles are `ro_ty` (the node's type), `ro_arg` (a function's parameter), `ro_res` (a method's result), `ro_pres`/`ro_fld` (a spread's `pi`/`phi`, and a restriction's dropped field), `ro_rest` (the base row's rest at `l`), `ro_opnd` (an operator's operands), `ro_par j` (a group's parameter `j`) and `ro_tail` (an object receiver's open tail).
- *Terms.* `gty`/`grow` mirror `typ`/`row` over position variables, with the derived `gfld R l`, `gpres R l` (types) and `grest R l` (a row). There is no `Mu`: the program names no recursive type, and a knot is a loop of the equations.
- *The generator.* `cgen env u e : geqs` (`hard` pairs of `gty`, `held` triples `(pi, phi, nu)`) is a mutual `Fixpoint` with `cgen_fields` and `cgen_arms`; `cgen_prog e := cgen nil nil e`. Binders are de Bruijn indices into `env`, whose entries are `gb_mono T` (a parameter, a non-value `let` (T_LetMono), a match payload, a group inside itself) or `gb_poly copy`, a function from a path to the bound value's equations generated there; a use at `u` of a generalized name is `copy u`, so the copy's root type is the use's own `tv u`. A generalized `let` also keeps its definition's copy at `0 :: u`. A recursive group is `tv v = {l_i: tv (i :: v)}` with the members generated under `gb_mono (tv v)`, copied per use in the body. The rule equations: application `tv f = tv a -> tv u`; abstraction `tv u = arg -> tv body`; `if` (condition `Bool`, both branches `tv u`); operators (both operands `opnd`, result `opnd` or `Bool` for a comparison); `tofloat` (`Float`); projection `tv e = {l: tv u | rest}`; restriction `tv e = {l: fld | rest}`, `tv u = {rest}`; record literal `tv u = {l_i: tv (i :: u)}` closed; a method field `tv (i :: u) = {l_i: tv (i :: u) | tail} -> res` (T_Obj); `con` and `match` over `gpars u (gnparams w)` and the tag payload (`gtag_payload`, the `gdecl` slot codes read over `gty`); spread `tv e1 = {l^pi: phi | rest}`, `tv u = {l: tv e2 | rest}`, held `(pi, phi, tv e2)`. T_SpreadL has no separate case: a base that lacks `l` forces `pi` to `Bool` through the row, and `phi` then sits in no entry, so its held equation adds no step to a walk. `fold`/`unfold` equate a node with its operand (one infinite tree). Sorts (Literal, Numeric, Quot, Eq) are not equations, as 7.8bf (2)(b) says.
- *Examples (computed, `LoopExamples`).* 7.8v's two-spread function gives exactly two held triples, and the equations tying them (`tv s1-use = {next^pi1: phi1 | ..}`, `nu1 = y = s2 = {next^pi2: phi2 | ..}`, `nu2 = x = {w: s1}`) are in `hard`. A generalized `let` of a spreading function used twice gives three triples (definition and two copies), a non-value `let` one shared triple; a recursive group used twice gives three, with the member's self call reading its own copy's root; a method's receiver equation is checked on a two-field object.
- *One difference from W, recorded for S2.* A non-function value `let` keeps its `Literal` variables shared in W (`lit_pinned`); the generator copies them. A `Literal` variable only meets `Int` or `Float`, which have no steps, so no walk changes.

0 admits, no axioms; `make -C proofs ci` green. Next: S2 (`gsim`, `gin`, `loop_pres`, `CutLoops`, `LoopFree`, the decision procedure, `loopfree_of_solution`, and the differential against the checker's `Forced::Cycle`), which is the go/no-go point.

*Stage 7.8bh (`GoatLoopFree.v`, `GoatLoopsDec.v`, the loop differential; slice S2 of 7.8bf as amended).* The go/no-go is GO: on every program of the corpus the checker accepts, the extracted decision procedure and the checker agree on whether there is a loop (30,757 programs, 18 of them with a cycle cut, 0 mismatches; a first OCaml prototype with every held triple in the equality had 1 mismatch, which led to the amendment above).

- *Definitions (`GoatLoopFree.v`, W-free).* `gsimT ax`/`gsimR ax` are the least congruence over the equations `ax` with decomposition (arrows, records, groups of one declaration) and the row-reading rules (`gpres`/`gfld` of an `Ext`/`Maybe` at its own label and past another, `gpres Empty l ~ Bool`, `grest` past another label and at its own). `live E P` is `~ gsimT (ax_hard E) P Bool`; `ax_live E` is `hard` plus the live triples' `phi = nu`; `gstep` is the step relation of the amendment; `loop_pres E P`, `LoopFree e` and `CutLoops e Sd Sr` are as there, with `gevT Sd Sr` reading a term through the derivation's types (`Sr` for row positions, which the design's single `Sd` left implicit). `cutloops_of_loopfree` is the one-line lemma.
- *`loopfree_of_solution` (closed).* If an assignment of finite solution trees, whose records are total maps from labels to a presence and a field (so an absent entry keeps its field), satisfies every rule equation and every live held equation, the program has no loop. Proof: every `gsim` fact holds in the model up to pointwise equality `seq` (no functional extensionality); a step goes to a part of the solution; a closed walk would make a tree equal to a proper part of itself, which `no_cycle` refutes by structural induction.
- *Decision procedure (`GoatLoopsDec.v`).* `loops_count e` interns the terms of `cgen_prog e` into nodes (a trie over positive keys), closes by union-find with decomposition (records label by label over the program's labels) and a congruence pass repeated to a fixpoint, first over the rule equations alone (to find the live triples) and then with the live held equations, and counts the live triples whose field reaches itself. Fuel `2^20` bounds every loop. Two computed examples: 7.8v's program has 2 loop triples, `poly_let` none. Its correctness against `loop_pres` (that the union-find partition is exactly `gsim` on the interned nodes) is half proved. *Soundness* (`GoatLoopsDecOk.v`, `closure_sound`): two interned terms that the closure puts in one class are `gsimT`-equal under the equations it was given. A node denotes the term its trie key spells through its children (`ndT`/`ndR`); the invariant `Inv` says every parent edge, recorded shape and queued pair is a `gsim` fact between denoted terms. To make this hold at any fuel, `entry` at fuel 0 now interns the opaque presence and field (`opaque_entry`) instead of returning the row node itself; with enough fuel nothing changes. *Completeness* (the partition is closed under the `gsim` rules, through a term model that covers terms never interned and labels outside the program's) and the fuel side condition it needs are **not yet proved**; the differential is the evidence for that half.
- *Differential.* `Typed::cycle_cuts` (the checker's `Forced::Cycle` count, with a checker test), `core_corpus -- --cycles`, `driver --loops` in `make differential`, failing on a mismatch or on fewer than 18 agreeing cycle programs; the 18 cycle programs and the `ball`/`other` program are pinned in `HANDWRITTEN`.

0 admits, no axioms; `make -C proofs ci` green. Remaining for S2: the decision procedure's completeness. Then S3 (`atyping`). `CycleCutAll` stays statement A's hypothesis, and `proofs/README.md` keeps describing it, until `CutLoops` replaces it in S4/S5.

*Stage 7.8bi (`GoatLoopsDec.v`, `GoatLoopsTyping.v`, `GoatLoopsTypingRen.v`, `GoatLoopsTypingConv.v`, `GoatLoopsStatement.v`; slice S3 of 7.8bf).* The architect deferred the decision procedure's completeness: statement A reads the definitions `LoopFree` and `CutLoops`, and the procedure only backs the differential.

- *Fuel check.* `loops_fuel_out e` retraces every fuelled loop of `loops_count` (`find`, `entry`, `run`, `close`, the label passes and `reach`) on the same states and is `true` when one of them hit fuel 0 where more fuel would have changed its result. `reach` now returns `Reached`, `Unreached` or `OutOfFuel`. `make differential` fails on any program that runs out; none of the 30,757 does. `fuel_short_closure` checks at fuel 3 that the check fires.
- *Open item: the procedure's completeness.* That the union-find partition is closed under the `gsim` rules (through a term model that covers terms never interned and labels outside the program's), and that the fuel check being `false` is enough fuel for it, is not proved. Statement A does not depend on it; until it is proved, the differential's agreement is evidence about the procedure, not a theorem.
- *The annotated relation is over `typing`, and is named `ptyping`.* 7.8bf asks for `ctypingQ` with one more index, but `ctypingQ` is the spread-free fragment, so its annotation would have no held triple to read and `CutLoops` would hold of every derivation. The rebuild of `ctypingQ` for records (7.8l item 4) has not happened, so the index sits on `typing` itself, where every construct is, and the rebuilt `ctypingQ` will be reached from `ptyping` with the index carried along instead of from `typing`. The name `atyping` is taken (`GoatCompleteQAnyRen.v`).
- *`ptyping D G A u e T Sd Sr`* is `typing` for the node at path `u`, with `Sd`/`Sr` holding the type the derivation chose at each position of `cgen`: a node's `ro_ty` is its type after conversions (`P_ConvD` changes `Sd` only there), and each rule pins its own roles (a parameter, the operands, a spread's `pi`/`phi`/rest, with `pi = Bool` for `T_SpreadL`, a restriction's field and rest, a group's parameters, an object's receiver tail and its methods' results). Children sit at `i :: u` as in `cgen`; fields from index 0, arms from 1. `A` maps a name bound by a `let` of a value (by `T_Let`, or by `T_LetMono` when `cgen` copies it) or by a recursive group in its body to its definition's path, and a use at `v` reads every position under `v` as the instance substitution applied to the same position under the definition (`Copy`), except the two roles a parent gives a node (its type and a method's result). Arms are structural (`parms`), where `typing` reads them through `arms_find`.
- *Closed.* `ptyping_typing` (erase the index); `ptyping_local` (a derivation reads only its subtree and its copies' definitions); `ptyping_pw`, `ptyping_sch_equiv_ctx` and `ptyping_rename_var` (one annotation serves every name a binder opens with); `typing_ptyping : typing D G e T -> exists Sd Sr, ptyping D G nil nil e T Sd Sr`. The conversion builds the annotation node by node from a start that it keeps outside the positions the node owns (its subtree less the method result its parent gives it): a node sets its own roles, then its children left to right; a `let` builds its definition before its body, so a use's copy reads the definition's annotation; a binder builds its body at one fresh name and renames it.
- *The statement.* `StatementA` (a `Definition`) is `lc_exp e -> plain e = true -> ptyping d_any nil nil nil e T Sd Sr -> CutLoops e Sd Sr -> W_accepts e T`, where `W_accepts` is the conclusion of `infer_complete_typing_records_any` less `pf T'`, and `plain` is section 2.2's (no `fold`, `unfold` or method field). `statementA_loopfree : StatementA -> typing d_any nil e T -> LoopFree e -> W_accepts e T` (with `lc_exp` and `plain`) is proved from `typing_ptyping` and `cutloops_of_loopfree`. `ptyping_typing`, `typing_ptyping` and `statementA_loopfree` are in `make check-assumptions`.

0 admits, no axioms. Next: S4, the unifier side, against `ptyping`'s `Sd`/`Sr`.

*Stage 7.8bj (`GoatLoopsCut.v`, `GoatLoopsBind.v`; first part of slice S4, closed).* The bind's cut premise now comes from the program's loops.

- *The map and the theorem.* `ht`/`hr` send W's type and row atoms to generator terms; `hT`/`hR` read a whole W type through them. `cut_of_loops`: if every loop presence of `E` is `Bool` in the derivation's choice (the body of `CutLoops`), the two sides of a bind are equal in the program's equality (`gsim E (ht a) (hT T)`, which is (H1) at the bind), and the bound type satisfies the invariants below, then every `p` in `occ_pres a T` has `sT Sg p = Bool`, which is the premise of `pkg_bind_propE2`. Proof: the entry of `p` has a field `F` that reaches `a` (`occ_any`), so under the map `hT F` walks to `ht a`, which is `gsim`-equal to `hT T`, which steps down to `hT F` again; that closed walk, moved to the triple's `phi`, is `loop_pres` of the triple's `pi`. `rcut_of_loops` is the row twin (the premise of `pkg_bind_rowE3` and `pkg_bind_rowE2E`): the walk from the field ends at a record whose row ends in `r`, and that record reads the entry of `R` through `r`. `GoatLoopsBind.v` restates the three bind leaves with these premises in place of `CycleCutAt`. Nothing quantifies over reachable pairs.
- *What (H1)/(H2) do not give, so S4/S5 must carry it as invariants of the types W holds* (each is a hypothesis of `cut_of_loops`):
  - (H2) *with the entry's provenance* (`EntProv`, `eok`): for each entry `l^p: F` with a variable presence, some live held triple `(pi, phi, nu)` has `gsim (ht p) pi`, `gsim (hT F) phi`, and `teqD (sT Sg p) (gevT Sd Sr pi)`. The design's (H2) reads `p` at `h p`; `loop_pres` names the triple's own `pi` and `phi`, so the invariant has to name the triple. A spread's entry has it by construction; a rewrite's fresh entry gets it from the entry of the other row it is unified with (label decomposition).
  - (H3) `pok`: no presence of an entry on the walk is `Bool` in the program's equality unless it is already `Bool` in W's type. Without it the walk breaks at an entry W still holds open. A probe supports it: a program where a later statement forces the second entry of a cycle absent (`w = if true then s2 else {} done` after the two spreads) gets the same type from the extracted W and the checker in both statement orders, because W keeps a held equation whose presence is a variable of the context (`owned_h`) until the enclosing `let`.
  - `Hub`: `Unit` and `Bool` are not `gsim`-equal (required entries are steps). It follows from a solution of the program's equations, which `ptyping` supplies; that lemma (solution soundness of `ptyping`) is owed to S5.
  - `ndT`: no label repeats in a row, so the entry is the one `gfld R l` reads. Shadowed entries are invisible to `gstep`.
  - `gok`/`rgokR`: `occ_any` counts any free occurrence inside a group's arguments, including one behind an absent entry, where the walk cannot follow. **Open:** either W's types never hold such an occurrence when a bind cuts, or `occ_any` over-cuts there. That has to be checked against the checker before S5 relies on it. (Closed for groups by 7.8bk.)
  - `tlR`: a record whose row ends in the bound row variable shows none of the bound row's labels (the row twin's analogue of `ndT`).
- **DECISION NEEDED (architect): a row eta law in `gsimR`.** The rewrite step binds a tail `r` to `{l^P': T' | r'}` and the design extends the map by `h P' = gpres (h r) l`, `h T' = gfld (h r) l`, `h r' = grest (h r) l`. For (H1) to survive the step, `hr r` must be `gsim`-equal to `gw_Maybe l (gpres (hr r) l) (gfld (hr r) l) (grest (hr r) l)`, and no rule of `gsimR` derives that: there is no rule that turns a row into its entry at `l` and its rest. The walk itself only reads rows by label, so a weaker invariant would do if `gstep` could be moved along it, but `gstep` is defined through `gsimT` and that needs inversion of `gsim`, which is not available. Options: (a) add `sR_eta : gsimR R (gw_Maybe l (gpres R l) (gfld R l) (grest R l))` to `gsimR`. It holds in `loopfree_of_solution`'s model, where records are total maps from labels, and `closure_sound` survives because it only needs the closure's classes to be inside `gsim`. It enlarges `gsim`, so `live` and `loop_pres` can change. They should not change on real programs, but the loop differential would have to be re-argued, and the procedure's unproved completeness would then have to cover eta. (b) Keep `gsim` and give the rewrite atoms their own generator positions, which needs the generator to know W's rewrites. That is circular, so it is not recommended. I recommend (a). The rest of S4 (moving `PkgC`, `UTF`/`URF` and the producers from `CycleCutAt` to (H1)/(H2)/(H3)) depends on this answer and is not started.
- **`plain` must not survive into the final theorem.** `StatementA` assumes `plain e = true` (no `fold`, `unfold` or method field). The owner chose full statement A. The plan for lifting it: methods and `fold`/`unfold` already have `cgen` equations (7.8bg: T_Obj's receiver equation, `fold`/`unfold` equate a node with its operand). They reach W through the recursive-type route (statement B's `Mu` coercions, section 6). So the restriction is dropped when that route's completeness meets the S5 induction: `hT` of a `Mu` (now read as `Unit`) becomes the knot's generator class, and `gok`'s `Mu` case (now "the bound atom does not occur") becomes a walk through the unrolling. This is tracked here and in `proofs/README.md`'s statement A entry until it is done.

0 admits, no axioms.

*Rulings on 7.8bj (architect, 2026-12-06) and what followed.*

- *Row eta: (a), done.* `gsimR` has `sR_eta : gsimR R (gw_Maybe l (gpres R l) (gfld R l) (grest R l))`. `gsim_sound` (and so `loopfree_of_solution`) is unchanged in proof: the model reads rows pointwise by label. The loop differential still reports 30,757 agreeing programs and 0 mismatches. It cannot move, because it runs the decision procedure `loops_count`, which this change does not touch. What eta changes is the relation the procedure is meant to compute: **the deferred completeness of `loops_count` (partition closed under the `gsim` rules) must now cover `sR_eta` too.** Soundness (`closure_sound`) needs only that the classes lie inside `gsim`, so a larger `gsim` keeps it.
- *`gok`: probed, and it found a W/checker mismatch (#667 class, to fix).* A cycle through optional entries that closes through a tag group's arguments is cut by the checker, and W ties a recursive knot instead. On `f = program(s, x) do t = {...s, next: x}; u = if true then x else [s] done; u done`, the checker gives `{| v0} -> (List {| v0}) -> List {| v0}`: `next` is cut absent. W gives `{next^p: (mu m. List {next^p: m | r}) | r} -> ...`: `next` stays optional, inside a `mu`. W never reaches the cut because `occ_pres` stops at a group, and the knot-tying unifier binds through it. `[{w: s}]` in place of `[s]`, and a one-slot tag `Box(s)`, show the same thing. An absent entry inside a list's element that holds the spread base agrees (no cycle, nothing cut). These programs are **not** in `core_corpus.rs`, because they would fail `make differential` until the mismatch is fixed. The fix goes in W (`occ_any`/`occ_pres` and the bind route must treat a group's arguments as the checker does), with the matching change in the proofs. Until then `gok` stays a hypothesis of `cut_of_loops`, and it cannot be discharged for these programs.
- *`ndT`: chosen route.* The walk already respects scoping: `rent` finds only the first entry of a label, so a shadowed entry is never on a walk. `ndT` is used for one thing only: showing that the entry `occ_pres` collects is the first of its label. Making it unnecessary would mean W never cuts a shadowed presence, which is the same fact. So the route is to show that **`ndT` holds for the rows W holds at a cut**, not to assume it for typable programs. Why it should hold: W builds every row with entry rests that lack the entry's label at the environment. A spread gives `{l: T2 | rho}` with `rho` of kind lacking `l`; `rewrite_row` and `restrict` do the same. `rlacksD D l R' = true` implies no syntactic `l` entry in `R'`, which is `ndT`'s clause. That invariant is like `ldT`, but for every entry rather than only absent ones, and it is carried through the unifier steps. That is S4/S5 work; `ndT` stays a hypothesis until it is closed.

*Stage 7.8bk (`GoatInfer.v`, `GoatInferKnot.v`, `GoatLoopsCut.v`; W moves to the checker's cut through a tag group).* The architect ruled that the checker is right on the group programs of the 7.8bj probe (the owner's "both absent" rule cuts every optional entry on a loop), so W moves.

- *The checker side, read rather than assumed.* `cut_cycles` (checker/src/infer.rs) links a free held equation to every equation whose field variable its value reaches; `reached_fields` walks functions, records, variants and recursive types, skipping only entries already absent. A tag group's value type is a variant whose payloads hold the group's arguments, so the walk reaches every argument (a group parameter always sits in some slot; there is no phantom parameter). `must_be_absent` uses `occurs_deep`, which walks the same way.
- *The W change.* `occ_any`, `occ_pres` and `occ_ex` enter a group's arguments (`typ_Grp _ A` reads `A`) instead of counting any free occurrence (`occ_any`) or none (`occ_pres`). `bind_prop_nf` now also fires on a group type. The knot-tying fallback `bind_k` cuts first: when the bound variable occurs in the type, the presences `occ_pres` collects are decided `Bool` (each must allow it, and the variable must not be one of them), and the knot is tied through what is left. With no such presence it is the old knot (`tie_k`). This is what the checker does on `Box({a: x, b: s})` after `t = {...s, next: x}`: `next` is cut and `x` gets a recursive type through `a`.
- *Soundness.* `bind_k_sound` reads the cut through `bool_sub_ok`, as `bind_propD_sound` does; `bind_k_gsub` gains the `bool_sub` composite; the `occ_*` lemmas of `GoatInferUnify.v`, `GoatCompleteBindN.v`, `GoatCompleteOccRen.v` and `GoatCompleteDrk.v` gain a group case, and `ra` (the types the cut route reads) includes groups.
- *`gok` is discharged for groups.* `occ_any` now enters a group the way the walk does, so `gok`'s group clause is `gok a A`, which holds whenever the arguments' own clauses do; `occ_pres_entry` has a group case, and `eok` enters groups. What remains of `gok` is its `Mu` clause (the bound atom does not occur inside a recursive type), which is the `plain` item above. The row twin (`rocc_any`, `rocc_pres`, `rgokT`) is unchanged: the checker's row cut is not this walk, and no corpus program disagrees there.
- *The differential.* Twelve programs are now in `core_corpus.rs` `HANDWRITTEN`: the cycle closed through `[s]`, `[{w: s}]`, `Box(s)`, `Pair(1, s)` and `Box({a: x, b: s})`; `[s]` and `Box(s)` with the closing statement first; two spreads whose cycle closes through a list and a box, in both orders; the rest of the spread restricted and put in a list (no cycle, nothing cut); and the `[s]` program applied to two arguments. Before the change, seven of them disagreed. `make differential`: 0 mismatches; the loop differential: 30,769 accepted programs agree (29 with a cycle cut), 0 mismatches.

0 admits, no axioms.

*Stage 7.8bl (`GoatLoopsSim.v`; amends 7.8bf (2) and 7.8bj; second part of slice S4).* (H1) as 7.8bf (2) stated it, "every pair a unifier call is given, and every equality of W's substitution, is `gsim` under `h`", does not survive two steps of the unifier, so it is replaced. The architect approved the replacement below (2026-12-06).

- *Why pairwise `gsim` fails.* (i) The cut: `bind_prop_nf`/`bind_row_nf` send each cut presence `p` to `Bool`. `CutLoops` makes the derivation's `p` `Bool`, but `gsim` does not make `ht p` equal to `gt_Bool`, and for a live entry it must not. After `a := {next^p: F | r}` with the cut, `s a` is `{next^Bool: F' | r}`, and no pair holding it is `gsim`-equal to one holding `ht a`. (ii) Normalization: `unify_tD` compares `nfR D R` with `nfR D R'`, which drop an entry `l^Bool: X | R''` whose rest lacks `l` (and `absent_front` peels one). Even with `sR_eta`, that needs `gfld (hR R'') l ~ hT X`, which is false: W treats an absent entry's field as arbitrary, while `gsim` keeps fields.
- *The replacement: a simulation.* `hsim G T` says the generator term `G` simulates W's type `T`: the same shape down to the variables, which `G` reads through `ht`/`hr`. A record's row `GR` gives every entry `T` holds present its presence and field (`gpres GR l`, `gfld GR l`), with the presence not `Bool` in the program's equality, and the row continues at `grest GR l`. An entry whose presence is syntactically `Bool` asks for nothing. A tail row variable `r` asks, at every label its kind in `D` does not lack, for `gpres GR m ~ gpres (hr r) m`, and for the fields to agree when that presence is not `Bool`. (H1) for a pair is one `G` that simulates both sides. Making an entry absent (the cut, `absent_clash`, `absent_forced`), dropping it at normalization and recording a lack (`lack_tail`) only weaken what `hsim` asks for, and a substitution keeps it when each atom's image is simulated by the atom's own generator term.
- *`EntProv` is folded in.* A present entry whose presence is a variable `p` names a live held triple `(pi, phi, nu)` whose `phi` is the entry's field generator, with `teqD (sT Sg p) (gevT Sd Sr pi)` (`Prov`). The rewrite's fresh entry gets it from the other row's entry at the same label, which has the same field generator. When that front is a plain field, the fresh presence has no triple; it is bound to `Unit` by the very next call, so `rw_armF` treats the rewrite and that presence bind as one composite step.
- *`pok`, `ndT`, `eok`, `tlR` and row eta are no longer used by the cut.* `pok` and `eok` are clauses of `hsim`. The row twin's `tlR` is replaced by the tail clause: the record the walk ends at reads the bound row's entry through `r` at a label `r` does not lack, and `Hk` (what `r`'s kind lacks, `R` lacks: the bind's kind check) says the entry's label is one. `ndT` is weakened to "no present entry repeats an earlier label", and that now follows from `hsim`: each entry continues at `grest GR l`, and `gpres (grest GR l) l` is `Bool`, so a later present entry for `l` would need a presence both `Bool` and not `Bool`. It is therefore part of (H1), discharged where (H1) is (S5). The W change that would make every entry's rest lack its label at `D` (giving `rewrite_row`'s fresh rest `rk_lack K l`) is **not** made: the derivation side admits repeated labels (`T_Spread` takes any `R`), and the probes for it turned up a checker over-cut instead (below).
- *What the steps do to it (`GoatLoopsSimSub.v`).* `hsimR_agree`: a row's simulation moves to any generator row that reads the same at every label the row does not lack. `hsim_nf`: normalization at `D` keeps it. `hsim_ap`: a substitution keeps it, at a new map, environment and substitution, when every atom in a type position is simulated by its own generator term, every row atom likewise, every lack of a row atom's kind holds of its image (`rkres`), and every atom in a presence position has an image that is `Bool` (nothing asked), `Unit` with a `Unit` generator term, or a variable with the atom's generator term and the same derivation choice (`PresImg`). The split by position matters: a cut presence goes to `Bool` while its generator term is not `Bool`, so the package must know that presence atoms occur only in presence positions. That is the one new invariant the `PkgC` slice carries on the types W holds (presence atoms, a set that grows with the fresh presences of a rewrite, occur only as presences, and no other atom does).
- *What is proved.* `cut_sim`: with `CutLoops`' body, `G ~ ht a`, `hsim G T` and `gok a T`, every presence in `occ_pres a T` is `Bool` under `Sg`. `rcut_sim`: with `hsimR GR (row_Var r)`, `hsimR GR R`, `rgokR r R` and `Hk`, the same for `rocc_pres_row r R`. Both still assume `Hub` (`Unit` and `Bool` are not `gsim`-equal), owed to S5. `GoatLoopsBind.v` restates the three bind leaves with them. The `hT`-based `cut_of_loops`/`rcut_of_loops` and their invariants are deleted.
- *Probes.* Eleven programs that spread over a label the row already has, through row variables, are in `core_corpus.rs` `HANDWRITTEN`; the checker and W agree on all of them. One family disagrees: `f = program(s) do w = {...s, b: 2}\n v = if true then w else {...{...s, a: 1}, b: 3} done\n v done\nf({a: 1, b: 5})` is typable (`s : {a: Number, b: Number}`), W accepts it, and the checker refuses it ("this record would have to contain itself"). Without the call, the checker cuts `b`, and the loop differential reports `checker cuts 1, loops false`. The architect ruled this a checker bug, fixed separately.

0 admits, no axioms. Next: `PkgC` carries (H1) as `hsim` (`Inv n Sg ht hr` to an extended map at the extension, with each old atom's image simulated by its generator term), the producers and `RewriteUC` (with the composite step) are redone against it, and `CycleCutAll`, `CycleCutAt`, `reach`, `StepClosure` and `AgreeOld` are deleted.

*Stage 7.8bm (`GoatLoopsPkg.v`, `GoatLoopsLeaf.v`, `GoatCompleteArmE.v`, `GoatCompleteArm2E.v`, `GoatCompleteMeasure.v`, `GoatCompleteRecE.v`; third part of slice S4).* The unifier induction carries the simulation of 7.8bl instead of `CycleCutAt`.

- *The presence atoms and what a step keeps.* `PA` is the set of presence atoms. `Pos PA T` says they occur in `T` only as an entry's presence and no other atom does there (`tok` now has a third predicate, for row tails, which `Pos` leaves free). `Ptw D PA PA' ht ht' hr hr' n Sg s D' S2` says the step `s` keeps the simulation: for every atom below `n` outside `PA`, `ht x` simulates `sT s x` at the new map, environment and substitution, and `Pos PA'` holds of the image; every row atom likewise; and every presence atom's image is `Bool`, `Unit` with a `Unit` generator term, or a presence atom of `PA'` with the same generator term and derivation choice (`PresImg`). `Ptw_ap` moves a simulated type across a step whose package is `PkgF` (through `hsim_ap`, with `rkres` of `PkgE` for the lacks), and `Ptw_comp` composes two steps. `Ptw_id` and `Ptw_bs` are the identity (at any environment) and the absence decision on presence atoms.
- *What a call promises.* `XT D Sg n s D' S2 T1 T2`: for every map `ht`/`hr`, presence set `PA` and generator term `G` with `hsim G T1`, `hsim G T2`, `Pos PA T1` and `Pos PA T2`, some `ht'`, `hr'`, `PA'` make `s` a `Ptw` step. `XR` is the row twin. `UTF`/`URF`/`URFL` conclude `PkgF` and `XT`/`XR`; `PkgC`, `CycleCutAt`, `CycleCutAll`, `reach`, `StepClosure` and `AgreeOld` are deleted with their files (`GoatCompleteCut.v`, `GoatCompletePkgC.v`, `GoatCompleteBindStep.v`, `GoatCompleteBindPkgC.v`, `GoatCompleteCutAg.v`).
- *The arms.* `peel_armF` and `forced_armF` move the first row's rest from `grest GR l` to `GR` (`hsimR_agree`: the rest lacks `l` at the environment with the new lack) and both rows to that environment (`hsim_lacks`: an environment that lacks more asks less), then through `bool_sub` (`Ptw_bs`, the presence is in `PA` because it is a presence) and `nfR`. `rw_armF` reads the front entry through `front_sim`, moves the field and rest across the steps with `Ptw_ap`, and composes the four transfers. `row_var_bind` takes the generator row that simulates both sides and reads the cut routes' premises off `CutLoops` (`GoatLoopsBind.v`).
- *`RewriteUC` is restated as one composite step*: the rewrite and the presence call, with the package of each and a transfer for their composite that also simulates the rewritten field and rest. The composite is needed when the first row's front is a plain field: the rewrite's fresh presence `p'` sits in the image of the tail `r` as `row_Maybe l p' a' r'`, and no held triple names `p'` until the presence call binds it to `Unit`, so the rewrite alone is not a `Ptw` step. It stays a local hypothesis of `rw_armF` until its producer is proved.
- *`hsim` of `Int` and `Float` is `True`.* A literal's type is a sort, not an equation, and the sort pushes turn a variable into `Float` with no equation behind it, so a generator term cannot be asked to equal `gt_Float`. The walk never steps through a scalar, so nothing used it.
- *The variable leaves* (`GoatLoopsLeaf.v`): `sbT a (typ_Var a')` keeps the map, since the pair's generator term makes `ht a` and `ht a'` equal; `sbT a typ_Float` and `meet_float` ask nothing.

0 admits, no axioms. Next: the bind producers as `Ptw` steps (the cut through `bool_sub`, `nfT` and the sort pushes' renaming `rho`, with `ht'` reading a fresh atom through the atom it renames, which needs the pushes to be injective on the atoms they rename and to leave the presences fixed), the rewrite producer with the presence leaf (discharging `RewriteUC`), and the absent-clash arm.

*Stage 7.8bn (`GoatLoopsBindPtw.v`, `GoatLoopsBind.v`, `GoatCompleteRfRows.v`, `GoatCompleteBindE.v`, `GoatCompleteBindN.v`, `GoatCompleteProdE.v`, `GoatCompleteRecE.v`; fourth part of slice S4).* The bind producers are `Ptw` steps.

- *The pushes are injective where they rename.* `LInvT n rho f` says `f` reads every variable image of an old atom back to the atom (`LInvR` for rows). `push_sort_linv`, `push_sort_r_linv` and `LInvR_tail` give one for each push and for the tail renaming of `bind_row_core`; `LInvT_comp`/`LInvR_comp` compose them across a `RenN` step. `pkg_bind_propE`, `pkg_bind_rowE`, `pkg_bind_propE2` and `pkg_bind_rowE3` now also return the left inverses of their renaming `rho`, and that `rho` fixes every atom outside the fields of the bound type (`ftv_fld`, `ftv_fld_row`; `ftv_fld_rren` moves this across the row renamings). `pkg_bind_rowE2E` returns its step, `bool_sub (cut_vars D r R)`.
- *The presence atoms stay put.* `tok_fld`: a `Pos PA` type of the fragment has no presence atom among its field variables, so `rho` fixes the presence atoms. `occ_pres_tok`, `rocc_pres_tok`, `abs_vars_tok`, `cut_vars_tok`: every presence a bind decides absent is a presence atom.
- *The cores.* `Ptw_bindT`: a step `s` equal pointwise to `sbT a (apT rho T0)` after `rho` after `b`, where `b` decides presence atoms absent and fixes everything else (`Bs`) and fixes `T0`'s atoms, is a `Ptw` step at `ht' y = ht (f y)`, `hr' q = hr (g q)` and `PA' = PA` restricted to the old atoms, when `ht a` simulates `T0`. `Ptw_bindR` is the row twin: `GR` simulates `row_Var r` and `R0`; the bound row `apR rho R0` is simulated by `GR` after the step (`hsim_ap`) and moves to `hr r` by `hsimR_agree`, because every label `r`'s kind lacks the bound row lacks after the step, which is the `rkres` of the step's package at `r` (the bind's kind check).
- *The producers.* `pkg_bind_propE_X` and `pkg_bind_rowE_X` (the first routes) and `pkg_bind_propE2_loops`, `pkg_bind_rowE3_loops`, `pkg_bind_rowE2E_loops` (the cut routes, `GoatLoopsBind.v`) return `XT (typ_Var a) T` or `XR (row_Var r) R` beside the package. `bs_transfer` carries the simulation across `bool_sub` at the same map without a package, and `hsim_nf` across `nfT`. `row_var_bind` returns `XR`.
- *`Hk` at the row binds.* The first route no longer needs it: the core reads it off the package after the step. The cut routes still take it, for `rcut_sim` (the cut premise), not for the transfer.

0 admits, no axioms. Next: the rewrite producer with the presence call as one composite `Ptw` step (discharging `RewriteUC`), the absent-clash arm with `URF`, and `Hk` for `rcut_sim`.

*Stage 7.8bo (`GoatLoopsRw.v`, `GoatCompleteArm2E.v`; fifth part of slice S4).* `RewriteUC` is discharged: `rw_armF` takes no hypothesis beyond the induction's.

- *The presence call comes from the induction hypothesis.* `rewrite_ucF` takes `UTF m` (and `2 <= m`, which `rw_armF` has from the front's size) instead of being a hypothesis. The rewrite's package is `pkg_rewriteUF`; the presence call's `Stable` run and `PkgF` are `UTF`'s, as before 7.8bm. Its `XT` is not used: the rewrite alone is not a `Ptw` step, so no map exists at which to ask for it.
- *What the presence call does.* `pres_call_shape`: when both presences are `Unit` or variables, the call binds presence variables only, each to `Unit` (only when one side is `Unit`) or to the other side's variable; `meet_float` is excluded because the package would read `Float` where `S2` reads `Unit` (`HU3`). `bind_propD` with `Unit` is `bind_prop0`'s first route (`bind_prop_unit_inv`).
- *The two shapes of the rewrite.* `rw_pre`: either the label is found in the second row (`s0 = sid`), or the tail `r` does not lack it and is bound to `l^p0: a0; r0` with all three fresh, and then the generator row reads like `hr r` at `l` (`agree GR (hr r) l`, from `r`'s tail clause). A lacking tail or an empty row gives presence `Bool`, which `apT S2 P' = Unit` excludes.
- *The map.* Found: the map is unchanged; every atom of the two presences is simulated by `gpres GR l` (the front's `hpres` and the found entry's), which is `Unit` when either presence is. Tail: `ht' p0 = gpres GR l`, `ht' a0 = gfld GR l`, `hr' r0 = grest (hr r) l`, and `p0` joins the presence atoms. `r`'s image `l^(sp p0): a0; r0` is simulated by `hr r`: the presence through `agree` and the front, the `Prov` of `sp p0` from the front's `Prov` (both atoms read `Unit` under their substitutions, so the derivation choice transfers), the field through `agree`, the rest by reflexivity. `Ptw_pres` assembles the step from these facts and the row atoms' clause.
- *The field and the rest after the step.* `Ptw_ap` carries the second row across the composite; `hsim_rm` (any substitution after the rewrite) reads the rewritten entry and rest off it, with `hsimR_agree` moving each passed entry's rest past the label (`agree_swap`); `rok_rm` is the same for `Pos`.

*Design read: the absent-clash arm (not built; needs a decision).* The arm is the branch of `unify_rD` after a rewrite whose front presence is a variable `p` the derivation reads `Bool`: the presence call succeeds, the field call fails, `absent_clash D1 l (sp p) T T' R1' R2'` returns `Some p'`, and the rests are unified after `bool_sub [p']` and `nfR D1`.

- *What fits.* (1) The package: `pkg_rewriteAD` is at `PkgD` and takes `SideOk` only to show `rewrite_row <> None`, which the arm already has. `PkgE` cannot be composed through the rewrite (7.8ad: when the tail `r` is bound to `l^p0: a0; r0` and `p0` is read absent, `ldR` of `r`'s image needs `r0` to lack `l`, true only after the rest call), so the arm proves `PkgF` of the whole composite, rewrite, presence call, `bool_sub [p']` and the rest call, with `ldaf_absent_composite` (7.8an) for the old atoms' `ldT`/`af` and `URF` for the rest call, which needs no package of the earlier steps. (2) The simulation: after `bool_sub [p']` the rewritten entry is `Bool`, so `hsim` asks nothing of it; the map takes `hr' r0 = grest (hr r) l`, and `grest GR l` simulates both rests (`hsimR`'s rest clause holds whatever the presence, and `hsim_rm`'s rest half does not need the presence present). The rest call's `XR` composes as in `rw_armF`. Both are routine with the pieces of 7.8an and 7.8bo.
- *What does not fit: the branch is not reached from the derivation's side.* Completeness must show that `absent_clash` returns `Some` whenever the field call returns `None` on a derivable pair. `absent_clash` asks `sat_b D1 (D1 p') Bool` (from `KR`, since the derivation reads `p'` `Bool`), both rests lacking `l` (from `ldR`, since the front and the found entry are absent), and `clash D1 T T'`: a head clash, or a variable against a scalar its sort refuses. The field call's failure gives only that no unifier of `T` and `T'` factors the derivation (`UTF`'s contrapositive), and an absent field's image is unconstrained by `reqD`, so the derivation says nothing that forces a head clash. Two fields that disagree below the head (`{b: Int}` against `{b: String}`) make the field call fail with `clash = false`, and W fails on a pair the derivation types. Whether such a pair is reachable is a property of W's runs (an open entry's field is created as a fresh variable by a spread or by the rewrite, and the sort pushes can turn it into `Float`), not of the invariants `UTF`/`URF` quantify over.
- *Options.* (A) *Change W and the checker:* drop the head-clash test, so a failed field call between two open entries decides the presence absent whenever `Bool` is allowed and both rests lack the label. Absence is then forced by the failure itself (a present entry would need the fields to unify), the arm needs only `KR` and `ldR`, and it fits the current invariants. Cost: `absent_clash` and its soundness, `unify_tD_gsub`, the fuel and extraction lemmas, the checker's `must_be_absent` (which must try the field unification and fall back, so it needs a rollback where it now has a head test), and the differential. (B) *Keep W; add an invariant:* every entry whose presence is a variable has a field that is a variable or `Float`, and such a field variable occurs only in such fields. Under it the field call between two open entries never fails (variable against variable or `Float`), so the arm is vacuous. It is a new package invariant of the size of `ldT`, closed under every step, and the conversion must establish it from `cgen`; it overlaps the rechoose invariant `OaT` of 7.8aw, which the field-succeeds arm needs anyway. (C) Carry "the field call fails only on a clash" as a named premise: excluded by the owner's rule.
- *Recommendation: (B), built together with `OaT`.* Both speak of the atoms of open and absent fields, the field-succeeds arm needs `OaT` regardless, and (B) changes neither W nor the checker. (A) is smaller in the proofs but is a checker change with a rollback, which the owner should weigh. Either way the routine half above (the composite's `PkgF` and `Ptw`) does not depend on the choice.

0 admits, no axioms. Next: the decision on the absent-clash arm; `Hk` for `rcut_sim` on the cut routes; carried for S5: `Hub`, `gok`'s `Mu` clause, `rgokR`, (H1).

*Stage 7.8bp (`GoatLoopFree.v`, `GoatLoopsStatement.v`, `core_corpus.rs`; statement A's second named hypothesis).* The owner's decision on 7.8bo's design read (2026-12-07): "Keep refusing". The checker and W stay as they are, and statement A gets a second named exception for the case they refuse. Statement A now has exactly two named hypotheses, `CutLoops` and `HeadClashOnly`.

- *The program both refuse.* It is typable: the rules make both `a` entries absent, and an absent entry's field type is irrelevant (`req_abs`).

  ```
  f = program(p, q) do x = {...p, a: {b: 1}}
   y = {...q, a: {b: true}}
   z = if true then p else q done
   z done
  f
  ```

  `z` makes `p` and `q` one type, so the two spreads' entries for `a` are one entry with one field. The values the spreads put there, `{b: Int}` and `{b: Bool}`, have the same head (a record) and differ below it. W decides an open presence absent after a failed field call only on a head clash (`absent_clash`, `clash`), and so does the checker (`must_be_absent`); here neither applies, and both refuse ("`a` is a `{b: Number}` in `q`, and `{...q, a: …}` keeps each field's type"). The diagnostic also shows the open entry's field already holding the value's type when the two entries meet, so 7.8bo's option (B), "an entry whose presence is a variable has a variable or `Float` field", does not hold of W's runs.
- *In plain words.* When a typing makes an optional field absent, and the program's own equations make that field the same field as another optional one of the same label, the two values the spreads would put there must have the same type, or two different scalar types other than `Int` against `Float` (a number against a boolean, a string against unit). Values that agree on the outermost constructor and differ inside it, like `{b: 1}` against `{b: true}`, are the case the language refuses, and statement A says nothing about a typing that relies on it. As narrowed in 7.8bq, statement A also says nothing about values that differ at a non-scalar head, a number against a record or a function against a boolean, nor about an `Int` against a `Float`.
- *The definition (`GoatLoopFree.v`).* `HeadClashOnly e Sd Sr`: for any two live held triples `(P1, F1, V1)` and `(P2, F2, V2)` of `cgen_prog e` whose fields are `gsim`-equal, if the derivation reads `P1` as `Bool` (`gevT Sd Sr P1 = typ_Bool`), then `gevT Sd Sr V1` and `gevT Sd Sr V2` are `teqD d_any`-equal or `head_clash`. `head_clash` compares `thead`, which numbers the scalar heads as W's `head_code` does (`Int`, `Float`, `Bool`, `Unit`, `String`), and holds of two different scalar heads other than `Int` against `Float` (as narrowed in 7.8bq; it first also numbered arrows and records); every other type clashes with nothing. Groups clash with nothing because W's `clash` gives a group no head, and the checker agrees: with a `tag` value against a value of another `tag`, a record or a boolean in place of `{b: 1}` against `{b: true}`, it refuses each program. Like `CutLoops`, it reads the program's equations (`held`, `live`, `gsim`) and the derivation's annotation, and never W's run.
- *Not vacuous.* `headclash_of_agree`: if every such pair of values has `teqD`-equal types, the hypothesis holds. `JoinFree e` says no two different live held triples have `gsim`-equal fields; it reads the program alone, and `headclash_of_joinfree : JoinFree e -> HeadClashOnly e Sd Sr` for every annotation. A program with one spread per label class satisfies it with nothing to check, and so does any program where spreads of one label never share a base.
- *The statement.* `StatementA` takes `HeadClashOnly e Sd Sr` after `CutLoops e Sd Sr`. `statementA_loopfree` takes `LoopFree e` and `HeadClashOnly` for every annotation `ptyping` gives the program; `statementA_joinfree` is the corollary with `LoopFree e` and `JoinFree e`, both properties of the program alone. Both corollaries are in `make check-assumptions`.
- *Where it is conservative.* (a) `typing` gives the literal `1` the type `Int` only, so `{b: 1}` against `{b: 2.5}` differs below the head and the hypothesis fails, while W and the checker accept (the literal's variable takes `Float`); statement A is silent on that program, never wrong. (b) The hypothesis asks about every pair of joined triples, whether or not W's run brings the two entries together.
- *The boundary, pinned in `core_corpus.rs` `HANDWRITTEN`.* The program above; `{b: 1}` against `{c: true}` (a row clash below the head) and `X(1)` against `Y(1)` (two tags), both refused; `{b: 1}` against `{b: 2}`, `{b: 1}` against `{b: 2.5}` and `1` against `{b: true}`, all accepted by both. `make differential` compares only programs the checker accepts, so the three refused programs record the behaviour rather than test W's refusal; the three accepted ones are compared and agree.
- *What the absent-clash arm still needs (not built).* The routine half is 7.8bo's: the package of the composite (rewrite, presence call, `bool_sub [p']`, rest call) through `ldaf_absent_composite` and `URF`, and its `Ptw` step, where the rewritten entry is `Bool` and `hsim` asks nothing of it. The other half shows the branch is reached: a failed field call between the two open entries ends in `absent_clash = Some`. At the arm both rows are simulated by one generator row `GR`, so the two fields are simulated by `gfld GR l` and the two presences' `Prov` name two live held triples with fields `gsim`-equal to it, the first read `Bool`. `HeadClashOnly` then speaks of their values' types. But nothing yet ties W's field types to those values: `hsim` asks nothing of `Int`, `Float`, sorts or the empty row, so a failed field call cannot be traced back to the program through `hsim` alone. **DECISION NEEDED (architect): the carried invariant that ties them.** The candidate, (H4): there is one re-choice `Sg'` of `Sg` on the atoms that occur only in absent fields (`OaT`, 7.8aw) with `teqD DT (apT Sg' F) (gevT Sd Sr V)` for every open entry `l^p: F` read absent whose `Prov` names `(P, F0, V)`. Under (H4) and the hypothesis, equal values make the field call succeed at `Sg'` (by `UTF`), so W takes the field-succeeds branch; values with different heads make two non-variable fields clash at the head. One case is still open: a field that is a sorted variable (a literal's `Literal` variable) against a record is a head clash for the derivation but not for `clash`, and W accepts `1` against `{b: true}`, so on that program W's run never reaches that state. (H4) would have to say why, or the arm has to show it. (H4) is S5 work in the way (H1) is.

0 admits, no axioms. Next: the decision on (H4); then the absent-clash arm and the field-succeeds arm (which needs `OaT` either way); `Hk` for `rcut_sim` on the cut routes; carried for S5: `Hub`, `gok`'s `Mu` clause, `rgokR`, (H1).

*Rulings on 7.8bp (architect, 2026-12-07).* (H4) is adopted as a carried invariant, owed to S5 alongside (H1): one re-choice `Sg'` of `Sg`, changed only on atoms that occur only inside absent fields (`OaT`), reads every open entry `l^p: F` the derivation makes absent as its triple's value, `teqD DT (apT Sg' F) (gevT V)`. The arm takes it as a premise, the way `row_var_bind` takes the simulation. The Literal-sorted-variable gap must be resolved, either by showing (H4)'s states never reach it or by refining `head_clash`; and the plan notes that `HeadClashOnly` is conservative on an Int literal against a `Float` value.

*Stage 7.8bq (`GoatCompleteAcE.v`; sixth part of slice S4).* The absent-clash arm, and what the Literal gap turned out to be.

- *Only the found rewrite reaches the arm.* `rw_found_or_fresh`: when `absent_clash` returns `Some`, the rewrite found the label in the second row. A rewrite that binds the tail `r` to `l^p0: a0; r0` leaves a rest ending in `r0`, which has `r`'s kind, and that kind does not lack `l` (that is why the rewrite took this branch); `absent_clash`'s test that the second rest lacks `l` therefore fails. A rewrite that yields the presence `Bool` (an empty row or a lacking tail) makes the presence call bind the front's variable to `Bool`, and `absent_clash` asks for a variable. So the arm has no fresh atoms, the rewrite is the identity, and the package is the composite of three `PkgF` steps (the presence call from `UTF`, `PkgF_bs`, the rest call from `URFL`). `ldaf_absent_composite` is not needed. This also removes a problem 7.8bo's design read missed: in the tail case the rest call's inputs would hold `r`'s image `l^p0: a0; r0` wherever `r` occurs in a field, with `p0` read absent and `r0` not lacking `l`, so the rest call's `ldR` premise would fail.
- *The arm.* `ac_armF`: given W's presence call and `absent_clash = Some p'`, with the derivation reading the front `Bool`, the arm's run is `Stable`, its package is `PkgF`, and it is a `Ptw` step (`XR`): `Ptw_pres` for the presence call (both presences are variables, by soundness), `Ptw_bs` for `bool_sub [p']` (`p'` is one of the two presence atoms), and the rest call's `XR` at `grest GR l`. The rest call is below the lexicographic measure of 7.8ay: the front is absent, so `rsz` is unchanged, and both rows lose the entry. It takes `UTF 2` for the presence call.
- *The dispatch.* `ac_dispatch`: after a found rewrite with both entries read absent and the found presence a variable, given (H4)'s `Sg'`, `V1`, `V2` and the field-succeeds route at `Sg'` (`UTF` at the re-choice, owed with (H4)), a failed field call whose values are `teqD` is impossible, and one whose values are in `head_clash` ends in `absent_clash = Some p'`. `clash_of_head_clash` is the step from the values to W's `clash`.
- *The Literal gap is wider than literals, so it is resolved by narrowing.* W's `clash` gives a variable a head only against a scalar its sort refuses. When an open field is a W variable, the field call against an arrow, a record or a group fails only by its sort or by the occurs check, and `clash` is then false: a `Literal` variable against `{b: true}` (the case 7.8bp named), any sorted variable (a value compared with `==`, sort `Eq`) against a function, and an unsorted variable against a record it occurs in (fields `a` and `{b: a}` with images `Int` and `{b: Int}`). The derivation's side cannot see whether a field is a W variable, since (H4) reads it through `Sg'`, and whether W's run brings such a pair together depends on when it unifies the held equations, which no invariant of the kind `UTF`/`URF` quantify over records. What is provable is the scalar case: when both values' types are scalars, each field is that scalar or a variable; two variables always unify; a variable against a scalar fails only by its sort, which is a `clash`; two scalars of different heads are a `clash`. `head_clash`, narrowed (below), is that relation.
- *Decided (architect, ratifying #945, 2026-12-07): `head_clash` is narrowed.* It holds of two different scalar heads other than `Int` against `Float` (`GoatLoopFree.v`; `scalar_clash` is folded into it). The `Int`/`Float` pair is out because a literal's W field is a `Literal` variable that unifies with `Float`, so W takes the field-succeeds branch while `typing` gives the literal `Int`, and no re-choice of the literal's atom repairs that when the literal also sits in a present position. Statement A is now silent on joined absent values that differ at a non-scalar head (a number against a record, a function against a boolean, `1` against `{b: true}`, which W accepts) and on `1` against `2.5`, as it already was on `{b: 1}` against `{b: 2.5}`. `HeadClashOnly` stays tied to the program and non-vacuous (`headclash_of_joinfree`), and `ac_dispatch` closes the arm from it and (H4). What remains for the field-succeeds arm: a scalar pair whose W field is an unsorted variable (`true` against `1`) unifies there, and its `OaT` re-choice must handle it.

0 admits, no axioms. Next: the field-succeeds arm with `OaT`; the assembly of `URF` from the arms (it must supply the found rewrite's presence read absent, from `pkg_rewriteAD`, and a found presence that is not syntactically `Bool`, which normal forms give); `Hk` for `rcut_sim`; carried for S5: `Hub`, `gok`'s `Mu` clause, `rgokR`, (H1), (H4).

*Stage 7.8br (design only; no proof change): the field-succeeds arm.* The field-succeeds arm is the branch of `unify_rD` where the front entry `l^p: T` of the first row has a presence variable `p` the derivation reads `Bool`, the rewrite finds (or creates) the label in the second row, and both the presence call and the field call succeed, so W goes on to the rest call. The last implementing agent found it cannot be built under the current statements, for four reasons: (a) the measure of 7.8ay does not decrease on the rest call; (b) `URF` concludes `PkgF` at the caller's `Sg`, but W's field call may bind an atom of an absent field to a type `Sg` reads differently, so no `S2` factors `Sg`; (c) (H4) as ruled in 7.8bp ("an absent entry's field reads as the value of the triple its `Prov` names") cannot survive a field call that merges two entries of different scalar values; and `Hk` in `rcut_sim` fails for the same reason as (b). This stage proposes one design that answers all four. It adds no named hypothesis to statement A and states nothing over W's run in statement A; every new item is internal to the unifier induction or is S5 work of the kind (H1) already is.

**(1) The measure: count atoms first.** `URFL m k` (7.8ay) orders calls by the pair (`rsz` of the first row's image under `Sg`, `rlen R1 + rlen R2`). `rsz` skips absent entries, and in the arm the front is absent, so `rsz` stays equal and the tiebreak `rlen` decides. The field call can bind a row atom `ρ` that the rest `R1'` shares to a row with more entries, so `rlen` grows (fields `{| ρ}` against `{x1..x5: Int | σ}`). There is a second gap the agent did not reach: the field call itself is a `UTF` call on two *absent* fields, and nothing bounds `tsz` of an absent field's image by `rsz` of the row, since `rsz` does not count it.

- *The new order.* Calls are ordered lexicographically by the triple (`ν`, `sz`, `len`): `ν` is the number of distinct atoms (type, row and presence atoms together) occurring in the two inputs; `sz` is the existing derivation size (`tsz`/`rsz` of the first input's image under the current `Sg`); `len` is `rlen R1 + rlen R2` for a row call and `0` for a type call. `UTF` and `URF` become `UTFL v m k`/`URFL v m k` ("below the triple"), proved together by well-founded induction on the triple.
- *The one new lemma, `unify_atoms_progress` (W only, no derivation).* For a successful call `unify_tD`/`unify_rD` with result `s` and any frame of types `Φ` (types that hold the call's input atoms but are not inputs), the atoms of the images under `s` of the inputs and of `Φ` number at most the atoms of the inputs and `Φ`, and strictly fewer unless `s` fixes every input atom. Why it should hold: every bind removes the bound atom (`sbT`, `sbR`, `meet_float`, `bool_sub` remove one or more); a sort push renames one atom to one fresh atom; a rewrite onto a tail `r` creates three fresh atoms `p0`, `a0`, `r0` and removes `r`, but the presence and field calls that follow at once remove one atom each of the pairs (`p0`, `P`) and (`a0`, `T`), and the rest call of the same row call must end by binding either the fresh tail `r0` or the other row's tail, which is the strict step. Proof by induction on fuel over W's code, counting with `AtomSetImpl.cardinal`.
- *Each recursive call is below its caller.* The type arms (arrow, record, group): `ν` does not grow (subterms; the second arrow call by the lemma), and if it is equal `sz` drops. The present arm: `ν` does not grow, and `sz` drops by the field's size. The peel, forced and absent-clash arms: `ν` does not grow (subterm, `bool_sub`, `nfR`), `sz` is equal, `len` drops. The field-succeeds arm, found case: the presence call `sp` binds `p` to `q` (so `ν` drops by one) unless `p = q`; the field call's inputs `sp T`, `sp T'` miss the presence `p` (a presence atom does not occur in the field of an entry it governs, see check C1), so `ν` is strictly smaller and **no size bound at the re-choice is needed for the field call**; the rest call has `ν` reduced by the field call's progress, and when that progress is zero the field call fixed every atom, so the rests are unchanged in shape and `len` drops by one on each side. Tail case: the field call is `a0` (fresh) against `T`, a single bind leaf, not an induction call; the rest call has `ν` unchanged or smaller (`r` traded for `r0`, `p0` and `a0` consumed), `sz` equal (absent front) and `len` one less (the front left `R1`; `R2` keeps its entries with `r0` in place of `r`).
- *Sound against the counterexample.* Binding `ρ` to `{x1..x5 | σ}` removes `ρ`, so `ν` drops, whatever `rlen` does.

**(2) The re-choice: a set of absent-only atoms, carried like the presence atoms.** `OaT` (7.8aw) re-chooses one atom that occurs only inside absent fields of one type. What the arm needs is a re-choice that the caller can accept for *every* type it holds. The design carries it the way 7.8bm carries the presence atoms `PA` with the positional predicate `Pos`:

- *`AO` and `Ao`.* `AO` is a set of atoms; `Ao AO Sg T` (row twin `AoR`) says every atom of `AO` occurs in `T` only below an entry `l^P: F | R` with `is_abs (apT Sg P) = true` and `rlacksD DT l (apR Sg R) = true` (the generalization of `OaT` to a set and to row atoms). `ReAgree AO Sg Sg'` says `Sg'` agrees with `Sg` outside `AO` (type, row and presence atoms). `oa_teqD` generalizes to `ao_teqD`: `Ao AO Sg T -> ReAgree AO Sg Sg' -> teqD DT (apT Sg T) (apT Sg' T)`; and `psA`, `af`, `ldT`, `KR`, `DsrtA`, `rsz`/`tsz` transfer the same way (`ao_psA`, `ao_ld`, `ao_sz`), except that `af` and the sorts need the re-chosen images to meet the sorts, which the re-choice states.
- *The changed statements.* `UTFL`/`URFL` take `AO` and `Ao AO Sg` of both inputs, and conclude `exists Sg' s D' n' S2, ReAgree AO Sg Sg' /\ Stable (...) /\ PkgF DT D Sg' n s D' n' S2 /\ ...`, plus the step condition `AoStep AO AO' s S2` (every old atom outside `AO` has an image in which the atoms of `AO'` sit only below absent entries; the twin of `tok_ap`), so a caller moves `Ao` across the step on every type of its frame and reads each frame type the same under `Sg` and `Sg'` by `ao_teqD`. `PkgF` itself is unchanged.
- *Composition.* `PkgF_pull`: a package `PkgF D Sg1 n s1 D1 n1 S2` and a later re-choice `ReAgree AO1 S2 S2'` (with `AoStep AO AO1 s1 S2`) give `Sg1'` with `ReAgree AO Sg1 Sg1'` and `PkgF D Sg1' n s1 D1 n1 S2'`: take `Sg1'` equal to `S2' ∘ s1` on `AO` and to `Sg1` elsewhere. Then `PkgF_comp` composes as now. Atoms that occur nowhere in the frame belong to `AO` vacuously, which is what lets `PkgF`'s per-atom factorization (it ranges over every old atom) hold at `Sg1'`.
- *Answer to (b).* In the scalar case of 7.8bq (`true` against `1`, W's field an unsorted variable `b` that the field call binds), `b` occurs only in the two absent fields, so it is in `AO`; the arm calls the field call at `Sg'` with `b` re-chosen, and `URF` concludes at a re-choice of `Sg`, which the caller accepts. No `S2` has to factor the caller's `Sg` on `b`.

**(3) The simulation becomes a hypothesis.** The re-choice in the arm depends on which program values the two fields stand for, and that is read through the simulation map `ht`. Today `XT`/`XR` quantify the map *inside* the conclusion (`exists s ... S2, ... /\ forall ht hr PA G, ... -> Ptw ...`), so the arm must fix `S2`, and with it `Sg'`, before it sees a map. The design moves the map to the hypotheses: `UTFL`/`URFL` take `ht hr PA G`, `hsim` of both inputs and `Pos` of both, and conclude `exists ht' hr' PA'`, `Ptw`. This matches (H1) as 7.8bl states it ("one `G` simulates both sides" of every call). The one call made today without a simulation, the presence call after a rewrite (7.8bo), stops being an induction call: **`pres_callF`** proves it directly from `pres_call_shape` and the leaves (variable against variable, `bind_prop0`'s `Unit` route), with `PkgF` and `Ptw` at the map extended by `ht' p' = gpres GR l`. This also removes "`UTF 2` when `m < 2`": the presence call needs no measure.

**(4) (H4) restated per class, at the current substitution.** (H4) as ruled in 7.8bp: one re-choice reads each open entry the derivation makes absent as the value of the triple its `Prov` names. It fails at a merge of `true` and `1`: afterwards one W field stands for both entries and cannot be `Bool` and `Int` at once. The restatement:

- *(H4s).* For every open entry `l^p: F` of the inputs and of the frame with `sT Sg p = Bool`, field generator `GF` (from `hsim`), there is a live held triple `(P, F0, V)` with `sim GF F0` and `gevT Sd Sr P = Bool` such that `teqD DT (apT Sg F) (gevT Sd Sr V)`. Two changes from (H4): the witness is *some* triple of the entry's field class whose presence the derivation reads absent, not the one `Prov` names; and it holds at the current `Sg`, with no re-choice inside it. The second costs nothing: (2) lets every call start by replacing `Sg` with the re-choice, so carrying the re-choice separately buys nothing.
- *`κ`, class-locality.* A map `κ` from the atoms of `AO` to field classes, with each atom of `AO` occurring only in fields of entries of its class (positional, carried with `Ao`). (H4s) and `κ` are per-type predicates, so they transfer across a step on every frame type, as `Pos` does.
- *Why the classes are well behaved.* In a class that has a triple read absent, `HeadClashOnly` makes every member's value `teqD`-equal to that triple's, or a scalar of a different head; so all values of the class have the same `tsz`, and either all are `teqD`-equal or all are scalars.
- *The arm with (H4s).* Front field `F`, found field `F'`, both entries read absent, one class (both are simulated by `gfld GR l`). (H4s) gives `V1`, `V2`; `HeadClashOnly` gives `teqD V1 V2` or `head_clash V1 V2`. If `teqD`: `Sg` already makes `F` and `F'` equal, the field call runs at `Sg` itself, and afterwards every entry of the class reads at `S2` as before (`S2 (s F) ≡ Sg F ≡ V1`). If `head_clash` and W's field call succeeds (a variable against a scalar its sort admits, or two variables), the field call runs at `Sg'` that re-chooses the field variables of `AO` to the surviving scalar; by `κ` they occur only in entries of this class, whose witness switches to the triple with that scalar, which exists because W's field types come from the class's values. If `head_clash` and the field call fails, `ac_dispatch` applies as now, with `Sg' = Sg`.
- *Answer to (c).* The merged entry's witness may be a different triple of the class from either one that `Prov` names; (H4s) allows that, and `Prov` (which drives `PresImg` and the cut) is untouched.

**(5) `Hk` for `rcut_sim`.** `Hk` asks that every label `r`'s kind lacks, `R` lacks syntactically, before the cut. W checks the kind *after* the cut, so an `l`-entry of `R` with a variable presence can sit before it. Replace `Hk` by `HkD`: for every such label, every `l`-entry of `R` is read absent by `Sg` (from `reqD (sR Sg r) (apR Sg R)` and `KR`). Along a walk at a label `r` does not lack, `rcut_sim` is unchanged. At a label `r` lacks, the entry is absent in the derivation, and the presences W cuts below it lie inside an absent field: they are re-chosen to `Bool` by (2). For that, `hsim` must not read `Sg` below an entry the derivation makes absent: `Prov`'s clause `teqD (sT Sg p) (gevT pi)` is asked only at entries reached through entries the derivation reads present. The generator part of `hsim` is unchanged. Affected: `hsim`, `hpres`, `hsim_ap`, `hsim_nf`, `hsimR_agree`, `hsim_lacks`, `front_sim`, `cut_sim`, `rcut_sim` (`GoatLoopsSim.v`, `GoatLoopsSimSub.v`); a new `hsim_reagree` (the simulation is the same at `Sg` and at a re-choice on `AO`).

**(6) The `URF` assembly items 7.8bq left.** (i) No `pkg_rewriteAD` variant is needed: in the found case the rewrite is the identity (`PkgF_id`), in the tail case `pkg_rewriteUF` (7.8bo) applies. (ii) The found presence is read absent by a direct lemma `found_abs` (the `l`-entry of `R2` under `reqD` against a row whose `l`-front is absent). (iii) The found presence is not syntactically `Bool`: add the premise `SpineNoBool R2` (no entry on `R2`'s spine has presence `Bool`) to `URFL`. It holds wherever W normalizes (`nfR` drops a `Bool` entry whose rest lacks its label, and `ldR` gives that lack for every absent entry). It survives the peel arm (the premise is syntactic, so `lack_tail` does not touch it) and the other arms (they normalize after `bool_sub` and after the field call). Without it, a `Bool` found entry would make `absent_clash` return `None` on a failed field call, and W would fail.

**(7) What changes, by file.** `GoatCompleteMeasure.v` (`URFL` to the triple, `rlen` kept, `ν` added), the arm files (`peel_armF`, `forced_armF`, `rw_armF`, `ac_armF`, arrow, record and group arms) for the measure and for the simulation as a hypothesis, `GoatCompleteArmE.v` (`UTF`/`URF` restated), `GoatLoopsPkg.v` (`XT`/`XR` turn into hypotheses plus `Ptw` in the conclusion; `AoStep` beside `Ptw`), `GoatLoopsBind.v` and `GoatLoopsRw.v` (the leaves' wrappers take the map as a hypothesis), `GoatCompleteRechoose.v` (`OaT` to `Ao`, `ao_teqD`, `PkgF_pull`), `GoatCompleteAcE.v` (`ac_dispatch` reads (H4s) at `Sg`), `GoatLoopsSim.v`/`GoatLoopsSimSub.v` (item 5). New: `GoatCompleteProgress.v` (`unify_atoms_progress`), `GoatCompleteFsE.v` (the arm, both cases), `pres_callF`.

**(8) Sessions (one session is an agent run of the size of 7.8t to 7.8be).** `unify_atoms_progress`: 2. The measure refactor: 1. The simulation as hypothesis through `UTFL`/`URFL`, the arms and the leaf wrappers: 2 to 3. `Ao`, `ReAgree`, `PkgF_pull`, the transfers: 1 to 2. `pres_callF`: 0.5. The arm, both cases, with `found_abs` and `SpineNoBool`: 2. `hsim` below absent entries and `rcut_sim` with `HkD`: 2. The `URF` assembly: 1. Total 11.5 to 13.5. (H4s) and `κ` at their sources (the spread, the rewrite, `let`) are S5, as (H1) is.

**(9) What I am not confident of, and the check that settles each.** C1 and C5 read W alone, so they can run on the extracted W over the corpus. C2 to C4 need a derivation: use the checker's accepted typing as one, as the loop differential did.

- *C1, a presence outside its own field* (needed for strictness in (1) when `p = q`). Instrument the extracted `unify_rD`: at each field-succeeds arm with `p = q`, check that `p` is not free in `T` or `T'`. A hit means (1) needs another strict component for that case.
- *C5, `unify_atoms_progress`.* At every successful call, compare the atom count of the inputs with the count of their images. Any increase refutes the lemma.
- *C2, class-locality (`κ`).* At each merge of two entries the derivation makes absent, check that the field atoms not occurring at a present position occur only in fields of entries with the same label whose presences W has joined. A hit means (H4s) needs a joint witness across classes, and the scalar re-choice in (4) can conflict.
- *C3, a non-`AO` variable merged into a different scalar.* Probe family for `core_corpus.rs` `HANDWRITTEN`: two spreads onto bases joined by an `if`, both entries absent, values `x` (a parameter later used as a `Bool`) and `1`, with the `let` arrangement that makes W hold the value's type in the field (the `let_present` path; 7.8bp's diagnostic shows the checker doing so). If W refuses a program that typing accepts and `HeadClashOnly` admits, statement A is false there, and no internal design fixes it.
- *C4, a cut below a label the bound variable lacks.* Log `bind_rowD` cuts where a cut presence lies below an entry whose label `r`'s kind lacks, and check whether that presence also occurs at a present position. If it does and the checker's typing reads it present, the re-choice in (5) is not available, and the cut is wrong there.

**(10) Recommendation and the owner-visible fallback.** Build (1) and (6) first: they are independent of the rest, and (1) closes (a) and the field-call size gap with a W-only lemma. Run C1 to C5 before (3) to (5), because those cost about 6 sessions and C2 to C4 can each sink them. Confidence: (1) about 75%; (2) and (3) about 65%; (4) about 45% (C2, C3); (5) about 50% (C4); the whole design closing with no owner-visible change, about 35%. If C2 or C3 fails, the smallest owner-visible option is **to narrow `HeadClashOnly` to agreement**: drop the `head_clash` disjunct, so the values of joined absent triples must be `teqD`-equal (`headclash_of_agree` already proves the hypothesis from that). Statement A would then also be silent on `true` against `1`. That removes the scalar re-choice and the witness switching in (4): every value in a class is the same type, so (H4) as 7.8bp stated it survives merges, and the absent-clash arm becomes unreachable inside statement A's scope. It does not help C4, and it does not help C3 if C3 fails on two `teqD`-equal values. If C4 fails, the case is a real disagreement between W's cut and typing, and it goes to the owner as a checker question, not a proof question.

**(11) The checks, run (2026-12-08).** Method: the extracted W (`goat_infer.ml`) instrumented outside the tree, run over the differential corpus (51,819 programs; 50,359 compared together with the first 12 probes; 0 mismatches) and 41 hand probes run through both the checker and W. For C2 to C4 the derivation is W's own final substitution after `dis_top`, which gives the checker's type on every program the two compare. Two readings were checked: "principal", where only a presence W made `Bool` is absent, and "ground", where every remaining open presence whose sort admits `Bool` is also read `Bool`. The ground reading is the stress case for absent fields. The frame of a call is the innermost `infer` context under that frame's substitution so far, plus the inputs of every enclosing unifier call. Sibling types held in `infer`'s locals are not in the frame. A W class is approximated by a label and a joined W presence atom. A consistency check confirmed the frame substitution leaves every root call's inputs unchanged on all programs (after accounting for W's two retries, at `let_present` and `spread_present`).

- *C5 holds.* 1,628,241 successful calls (1,277,691 type, 350,550 row): no call raises the atom count of its inputs; 262,558 fix every input atom and keep the count; the other 1,365,683 lower it strictly. No call moves an old atom outside its inputs (checked at every root call and at every call with fewer than 60 atoms issued), so the frame-free count is the frame count.
- *C1 holds.* 192 field calls in the field-succeeds branch have an open presence after the presence call: 16 with `p = q`, 166 with `p ≠ q` after a found rewrite, 10 with `p ≠ q` at a tail. No `p = q` call has `p` free in either field, here or in 22 more `p = q` calls from the probes. With `p ≠ q` the presence *can* sit in a field, in accepted programs, for example `f = program(p, q, u) do x = {...p, a: q}\n y = {...q, a: u}\n z = if true then p else q done\n 1 done\nf` (8 such calls in accepted probes). That case needs no C1: the presence call binds `p` to `q`, so the field call's inputs miss one atom of the rows either way.
- *The measure itself.* At every field call whose presence, after the presence call, is not `Unit`, the field call has strictly fewer atoms than its caller (2,591 tail calls with a `Bool` found presence, 192 open). Only the present arm (`Unit` against `Unit`) keeps the count, in 13,485 of 141,087 calls; that arm drops `sz`. Over 197,597 rest calls the atom count never rises, and when it stays equal the length always drops.
- *C2 holds.* 1,259 merges of two entries read absent (ground; 1,220 principal), holding 2,412 absent-only atoms. Every occurrence of each atom lies in the field of an entry with the merged label and the merged presence atom. One probe has an occurrence below an entry whose presence is literally `Bool` (`x = {...p, a: q}\n y = {...q, a: q}`, then `p` and `q` joined). That field is dead at every re-choice, so the check allows it.
- *C3 holds on the probes.* 21 programs of the family: two spreads onto bases joined by an `if`, the values `x` (a parameter used as a `Bool` before or after the join, through a `let`, a function, a nested record, or a present record field) against `1`, `"s"` or `true`, in both orders, with call sites `f({}, {}, true)`. The checker accepts 18 and W accepts the same 18 with the same types. W never refuses a program the checker accepts.
- *C4 is not exercised.* `bind_rowD`'s cut route (`bind_row_nf`) runs 6 times in the corpus, and none of them cuts a presence below a label the bound variable lacks. The 29 cycle-cut programs of the loop corpus cut through `bind_prop_nf`, not `bind_rowD`. Six probes aimed at such a cut were refused by both the checker and W. C4 is not refuted, and it is not tested either.

By (10), C1 and C5 decide the next slice: build (1) and (6). C2 and C3 did not fail, so the fallback that narrows `HeadClashOnly` to agreement is not needed on this evidence.

No proof change in this stage. Next: the `unify_atoms_progress` slice, the lexicographic order (atoms, size, length), `pres_callF`, the tail-case field call as a leaf, `found_abs` and `SpineNoBool`.

*As built (stage 7.8bs, `GoatCompleteProgress.v`; item (1) of 7.8br, first half).* `unify_atoms_progress` and its row twin `unify_atoms_progress_r` are proved, about W alone, with no derivation and no new hypothesis. The frame `Φ` of 7.8br is taken as two sets of atoms, `A` (type and presence atoms) and `Q` (row atoms), that hold the inputs' atoms and lie below the supply `n` (`OldS n`). A successful call with result `s` and new supply `n'` gives `Prog n n' s A Q`, which is two parts:

- `Base`: `s` fixes every old atom outside the frame, and every atom of the frame's image is a frame atom or a fresh atom (not below `n`) and lies below `n'`.
- `Cnt`: `ν` of the image is at most `ν` of the frame, and **strictly lower unless `s` renames the frame's atoms injectively to atoms** (`RenInj`: each type and row atom of the frame goes to an atom, and no two go to the same one). `ν` counts type and row atoms together (`card` of each set, summed).

The architect ruled that this form replaces 7.8br's "strictly fewer unless `s` fixes every input atom". The proved form is the stronger one for the measure: a sort push renames an atom to a fresh atom, which keeps `ν` and fixes nothing, so "fixes every atom" is false there, while `RenInj` holds. It is also the form (2) can use: when `ν` stays equal, the result only renames atoms to atoms, so it does not change the length of a row.

The proof is one induction on fuel (`unify_progress_aux`, `PT f /\ PR f`). `step_t` takes the type arms (arrow by `Prog_chain`, record and group from the row and type hypotheses, a variable against a variable by `rd_prog`, a binding by `vc_prog`); `step_r` takes the row arms, with `arm_gen` for the general arm. `arm_gen` takes the peel and forced arms directly and splits the rewrite arm by `rewrite_row_cases` into four cases (the label found, a row that ends without it, a tail that lacks it, a tail extended with fresh atoms), each with a lemma for the field call succeeding (`ok_F`, `ok_E`, `ok_L`, `ok_N`) and for the absent clash (`ac_F`, `ac_N`; `ac_E` and the lacking tail are contradictory there). The lacking-tail case with the first row's tail equal to the second's is the one place `RenInj` does more than count: if the rest call kept `ν`, its result renames injectively, so the rest of the first row (which keeps an `l`-entry read absent) and the rest of the second (which lacks `l`) stay apart, and `sound_r` refutes the call.

Next: item (2), the triple order (atoms, size, length) in `GoatCompleteMeasure.v` and the arm updates; then `pres_callF` with the tail-case field call as a leaf; then `found_abs` and `SpineNoBool`.

*Stage 7.8bt (`GoatCompleteMeasure.v`, `GoatCompleteAcE.v`, `GoatCompleteProgress.v`; item (2) of 7.8br, first part).* The order is in place, and the three arms that keep `rsz` (peel, forced-absent, absent-clash) are on it.

- *The order.* `nuR R1 R2` and `nuT T1 T2` count the atoms of a call's two inputs (`nu`: type and presence atoms plus row atoms). `Below3 a b c v m k` is the lexicographic order on triples. `TRI v m k` is the induction hypothesis for every type call below (`v`, `m`, `k`) at (`nuT`, `tsz`, 0) and every row call below it at (`nuR`, `rsz`, `rlen R1 + rlen R2`). `URFL v m k` is what a row arm reads off `TRI` (`TRI_URFL`): the row calls with at most `v` atoms whose pair is below (`m`, `k`). The arms take `nuR R1 R2 <= v` for their own inputs.
- *Atoms do not grow on the three arms.* The peel arm's rest call is on a subterm (`nuR_sub`). The forced arm's is on `nfR (apR (bool_sub [p]) _)` (`Prog_bs`, `nuR_prog`, `nuR_nf`). The absent-clash arm's is on `nfR (apR (bool_sub [p']) (apR sp _))`, where `sp` is the presence call's result: `unify_atoms_progress` gives `Prog` for `sp` over the caller's atoms, `Prog_chain` adds the `bool_sub`, and `nuR_prog` bounds the images. `nuR_prog` is the general step: the images under a `Prog` result of rows inside the frame count at most the frame's atoms.
- *Left of item (2).* (i) The present arm (`rw_armF`, `rewrite_ucF` in `GoatCompleteArm2E.v`) still takes `UTF m`/`URF m`. Moving it needs each of its three calls bounded by the caller's atoms. In the tail case the rewrite adds three fresh atoms and removes the tail, so the bound on the field and rest calls needs the presence and field calls' strict drops (`vcall` in `GoatCompleteProgress.v`, as `ok_N` and `ok_L` use them). The way to get it is a prefix lemma per rewrite case, exported from `GoatCompleteProgress.v`: the frame's image under `s1 ∘ sp ∘ s0` counts at most the frame's atoms. (ii) The absent-clash arm's presence call stays on `UTF 2`. It is a variable against a variable, and `TRI` cannot place it below a row call whose only atoms are the two presences, with `rsz` 0. `UTF 2` should be proved without the induction hypothesis, since such a call never recurses.


*Stage 7.8bu (`GoatLoopsLeaf.v`, `GoatCompleteAcE.v`, `GoatCompleteArm2E.v`; item (ii) of 7.8bt's list and the first half of 7.8br item (3)).* The presence calls are leaves. `vv_callF` proves the call on two variables outright: the three outcomes (the same atom, one bound to the other by the sort order, both bound to `Float` by `meet_float`) are `PkgF_id`, `pkg_sbT_var` and `pkg_meet`, each with its `XT`, and the call is stable from fuel 1. `pres_callF` proves a call on two presences, each `Unit`, `Bool` or a variable: equal scalars give the identity, a variable against a scalar is `pkg_bind_propE_X`, two variables are `vv_callF`, and `Unit` against `Bool` contradicts the `teqD` premise. `ac_armF` no longer takes `UTF 2` (its presence call is `vv_callF`), and `rewrite_ucF` no longer takes `UTF m` and `2 <= m` (its presence call is `pres_callF`; the rewrite leaves the front presence unchanged, `rewrite_row_cases`). `rw_armF` still takes `UTF m`/`URF m` for its field and rest calls.

Next: the rest of item (2), moving `rw_armF` to `TRI` with prefix lemmas exported from `GoatCompleteProgress.v`; the tail-case field call as a leaf; `found_abs` and `SpineNoBool`.

*Stage 7.8bv (`GoatCompleteProgress.v`, `GoatCompleteArm2E.v`, `GoatCompleteMeasure.v`; the rest of 7.8bt's item (i)).* The present arm is on the triple order. `rw_armF` now lives in `GoatCompleteMeasure.v` and takes `TRI v m k`, `rsz (apR Sg R1) <= m` and `nuR R1 R2 <= v` in place of `UTF m`/`URF m`. Each recursive call is below the caller: the field has smaller `tsz` than the row and the rest smaller `rsz`, and the atoms do not grow. The atom bounds are two prefix lemmas exported from `GoatCompleteProgress.v`. `atoms_F` (the label found) bounds the field call's inputs and the rest call's normalized rows by `nuR R1 R2`, from `unify_atoms_progress` on the presence and field calls (`nuT_prog`, `nuR_prog`). `atoms_N` (a tail extended with fresh atoms) bounds the rest call the same way: the rewrite adds the three fresh atoms and removes the tail, and the presence and field calls each remove one fresh atom (`vcall`; the steps are `ok_N`'s first half). The other two rewrite cases give the presence `Bool`, which contradicts a present front. `rewrite_ucF` also returns `PShape` of the presence call, which shows that the presence call fixes the fresh field variable.

The field call after a rewrite onto a tail is not below the triple, and `rw_armF` takes it as the premise `VarLeaf`: `TRI`'s type statement at a second input that is a variable, with no measure. The bound fails when the tail `r` occurs in the front field `T` behind an entry the derivation makes absent. Then the fresh field variable occurs in the field call's first input, and the bind cuts it there. An example: `R1 = {l: T}`, `R2 = {| r}`, `T = {m^Bool: {| r}}`. The caller has one atom (`r`); the field call, `{m^Bool: {l^Unit: a0 | r0}}` against `a0`, has two (`a0`, `r0`). The derivation is consistent: `Sg r = {l: {}}` and `Sg T` is `{}` once the absent `m` entry is dropped. `VarLeaf` is internal to the induction and does not reach statement A. It is discharged after the simulation becomes a hypothesis (7.8br item 3), since its cut route needs the cut presences read `Bool` before a simulation is given; the size argument at the leaf is not attempted.

Next: `found_abs` and `SpineNoBool` (7.8br item 6); then the simulation as a hypothesis, which also discharges `VarLeaf`.

*Stage 7.8bw (`GoatCompleteAcE.v`, `GoatCompleteMeasure.v`; 7.8br item (6), parts (ii) and (iii)).* The found presence is read absent, and it is a variable.

- *`found_abs`.* Take a front entry `l^P: T` whose presence the derivation reads `Bool` (`apT Sg P = typ_Bool`), rows with `reqD DT (apR Sg R1) (apR Sg R2)`, a second row that has the label (`raw l R2 <> nil`), and the rewrite that found it, `rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', sid, D, n)`. Then `apT Sg P' = typ_Bool` and `reqD DT (apR Sg R1') (apR Sg R2')`. The lemma is stated for any found presence `P'`, not only a variable. It is the block `ac_armF` used to inline (`SideOk` from `raw l R2 <> nil`, then `pkg_rewriteAD`, `pkg_facD_T` and `pkg_facD_R`); `ac_armF` now calls it.
- *`SpineNoBool R`.* No entry on the spine of `R` has the presence `Bool` (`is_abs P = false` at each `row_Maybe`). `TRI`'s row statement and `URFL` take `SpineNoBool R2` of the second input. `snb_nf` proves `ldR D Sg R -> SpineNoBool (nfR D R)`: `ldR` gives a lack for every entry whose presence is `Bool`, and `nfR` drops such an entry (`nf_rlacksD`). Every arm supplies the premise for its rest call: the peel arm passes `R2` unchanged; the forced, absent-clash and present arms call on `nfR` of a row whose `ldR` they already hold (`snb_nf`). The premise is internal and discharged at every call site W makes: the record arm of `unify_tD` calls `unify_rD` on `nfR` of both contents, and the `row_Empty`-against-`row_Maybe` swap makes `row_Empty` the second input. So it adds no open name.
- *`found_nobool`, `found_var`.* With `SpineNoBool R2` and `raw l R2 <> nil`, the found presence is not `Bool`. Combined with `found_abs`, `found_var` concludes `P' = typ_Var q` with `sT Sg q = typ_Bool`. No proof uses it yet; its consumer is the field-succeeds arm (`GoatCompleteFsE.v`, 7.8br item 6), where a literal `Bool` found entry would make `absent_clash` refuse a failed field call.

*Stage 7.8bx (design only; no proof change): the simulation map as a hypothesis (7.8br item 3, restated precisely).* Today `TRI`, `URFL` and `VarLeaf` conclude `XT`/`XR`, which quantifies the map inside the conclusion: `exists s D' n' S2, Stable … /\ PkgF … S2 /\ forall ht hr PA G, hsim … G T1 -> hsim … G T2 -> Pos PA T1 -> Pos PA T2 -> exists ht' hr' PA', Ptw … S2`. The extension `S2` is chosen before any map is seen. The restatement moves the map in front of the existential, so `S2` may depend on it. Write `SimT ht hr PA G D Sg T1 T2` for `hsim E ht hr D DT Sd Sr Sg G T1 /\ hsim E ht hr D DT Sd Sr Sg G T2 /\ Pos PA T1 /\ Pos PA T2`, and `SimR ht hr PA GR D Sg R1 R2` for its row twin (`hsimR`, `PosR`).

- *`TRIS v m k`* replaces `TRI v m k`. Its type statement: for all `D Sg T1 T2 n ht hr PA G`, the premises of `TRI` (`Below3 (nuT T1 T2) (tsz (apT Sg T1)) 0 v m k`, `DOk D n`, `DsrtA D Sg`, `KR D DT Sg`, `pf`, `atT n`, `psA Sg`, `af DT Sg`, `ldT D Sg`, `EvT` of both inputs, `teqD DT (apT Sg T1) (apT Sg T2)`) and `SimT ht hr PA G D Sg T1 T2` give `exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\ PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2`. Its row statement is the same with `Below3 (nuR R1 R2) (rsz (apR Sg R1)) (rlen R1 + rlen R2) v m k`, `SpineNoBool R2`, the row premises, `reqD`, and `SimR ht hr PA GR D Sg R1 R2`.
- *`URFLS v m k`* is `URFL v m k` with the same change; `TRIS_URFLS` replaces `TRI_URFL`. *`VarLeafS`* is `VarLeaf` with the same change at `T2 = typ_Var b`.
- *The old form implies the new.* `xt_use`: `exists s D' n' S2, Stable … /\ PkgF … /\ XT … T1 T2` and `SimT ht hr PA G D Sg T1 T2` give the new conclusion: instantiate `XT` at the map. `xr_use` is the row twin. So the leaves (`vv_callF`, `pres_callF`, `pkg_bind_propE_X`, `pkg_bind_rowE_X`, the rewrite wrappers), `UTF`, `URF` and `URF_URFL` are reused unchanged. The converse fails, and that is the point: item (2)'s re-choice and the cut route of the bind leaf both pick `S2` from the map.
- *The arms.* `peel_armF`, `forced_armF`, `ac_armF` and `rw_armF` take the map and `SimR` of their inputs, and each proves `SimR` of its recursive call's inputs *before* the call rather than inside the `XR` it returns. The derivations are the ones the `XR` branches already make, moved earlier: `hsim_lacks` and `hsimR_agree` (peel, forced); `Ptw_bs`, `Ptw_ap`, `hsim_nf`, `Pos_nf` (forced, absent clash); `front_pres`, `front_pos`, `hsim_rm`, `rok_rm`, `Ptw_pres` (absent clash); `front_sim`, the presence call's `Ptw`, `Ptw_ap` (present arm, field and rest calls, the field call at `gfld GR l` and the rest call at `grest GR l`). The composite is `Ptw_comp`, unchanged. No new lemma is expected for the arms.
- *`VarLeafS` discharged.* The variable arm of `unify_tD` at `X` against `typ_Var b`: `b` free in `X` with `occ_ex b X = false` is `pkg_bind_propE2_loops` (`GoatLoopsBind.v`), which needs the map before it picks `S2` (it calls `cut_sim` at `ht`) and has no caller yet; `b` not free in `X` is the no-cut route. Premises that slice must derive and I have not checked: `gsimT (ax_live E) G (ht b)` (from `hsim` of `typ_Var b`, up to `sim`), `gok b X` and `ra X`; `na X = true`, which `pkg_bind_propE_X` takes, fails when `X` has an absent entry, so the no-cut route may need the `bool_sub` variant. `occ_ex b X = false` comes from the derivation, as in the existing variable arm.
- *What reaches statement A.* Nothing new. The top-level caller of the unifier must supply `SimT` of the two inputs at one map: that is (H1) as 7.8bl states it ("one `G` simulates both sides of every call"), S5 work already counted.
- *Order of work.* (i) `SimT`/`SimR`, `xt_use`/`xr_use`, `TRIS`/`URFLS`/`VarLeafS` beside the old definitions; (ii) the four arms onto them, one at a time, keeping the old statements until the last arm moves; (iii) delete `TRI`/`URFL`/`VarLeaf`; (iv) `VarLeafS` discharged. Sessions: (i)–(iii) 1, (iv) 1.

This stage needs ratification before any Coq change: whether `S2` may depend on the map (it is what (2) and the cut route need), and whether `Pos` belongs in `SimT` or stays a separate premise.

*Ratified (architect, 2026-12-07).* `S2` may depend on the map: it is internal to the induction, and statement A's conclusion is existential, so nothing there changes. `Pos` goes inside `SimT`/`SimR`: it always travels with `hsim`, and one bundle keeps the arm signatures small. Before `VarLeafS` is discharged through `pkg_bind_propE2_loops`, its premises are to be checked at the call site and the result recorded here.

*Stage 7.8by (`GoatLoopsPkg.v`, `GoatCompleteMeasure.v`, `GoatCompleteAcE.v`; items (i)–(iii) of 7.8bx).* The map is a hypothesis. `SimT`/`SimR` are in `GoatLoopsPkg.v`. `TRIS`, `URFLS`, `TRIS_URFLS` and `VarLeafS` replace `TRI`, `URFL`, `TRI_URFL` and `VarLeaf`, which are deleted. `xt_use`/`xr_use` turn a step that promises `XT`/`XR` into one at the map in hand, and `URF_URFLS` replaces `URF_URFL` through `xr_use`. The four arms (`peel_armF`, `forced_armF`, `ac_armF`, `rw_armF`) take the map and `SimR` of their inputs and conclude `Ptw` at that map. Each proves `SimR` of its recursive call's inputs before the call, with the lemmas the `XR` branches already used, moved earlier; `rw_armF` takes the presence call's `Ptw` (from `rewrite_ucF`) first, so the field call runs at the map that step returns, and the rest call at the map the field call returns. No new lemma was needed.

*`VarLeafS`'s premises at the call site, checked.* The variable arm at `X` against `typ_Var b`, `X` not a variable (two variables are `vv_callF`), is `bind_propD D b X n`, which is `pkg_bind_propE2_loops` with `a := b`, `T := X`, its section map set to the map `VarLeafS` is given. Its premises:
- `gsimT (ax_live E) G (ht b)`: this is `hsim … G (typ_Var b)` by definition, the second half of `SimT`. Available.
- `gok b X`: `gok`'s only clause that is not `True` or a recursion is `Mu`, and `pf X` excludes `Mu` (and `Bvar`). So `pf X -> gok b X` by mutual induction. Available, one small lemma.
- `ra X`: `pf` excludes `Mu`, the scalars have no free variables, and `X` is not a variable; so `b ∈ ftv X` makes `X` an arrow, a record or a group. Available.
- `occ_ex b X = false`: not a premise of `VarLeafS`, and no existing arm derives it (the earlier note "as in the existing variable arm" was wrong: no such arm exists in the completeness files). It follows by size. `occ_ex b X = true` gives `po Sg (eq b) _ X` (an occurrence behind present entries only: `occ_ex` skips a variable presence and an entry whose presence is syntactically `Bool`, and a presence that is neither a variable nor `Bool` has a non-absent image), and then `bind_prop_occ` (`GoatCompleteOcc.v`) refutes `b ∈ ftv X` from `teqD (sT Sg b) (apT Sg X)`. Available, one small lemma (`pf X` again rules out `Mu`, where `occ_ex` counts any free occurrence and `po` none).
- The rest (`DOk`, `DsrtA`, `KR`, `old n b`, `pf`, `atT`, `psA`, `af`, `ldT`, `EvT`, `b ∈ ftv X`, the equation up to `teqD_sym`) are `VarLeafS`'s own premises or the case split.

So the cut route is open. The open point is the other route, `b ∉ ftv X`: `pkg_bind_propE_X` takes `na X = true`, and the field call's `X` (`apT sp (apT s0 T)`, not normalized by W) can hold an entry whose presence is syntactically `Bool`, which `na` rejects. Whether `bind_prop` needs `na` there, or a `bool_sub`/`nfT` variant covers it, is the next thing to settle before building the discharge.

*Ruled (architect, 2026-12-07): option (a).* Generalize the no-cut route from `na X` to the live variables, proof only: W and the checker do not change. The alternatives were to prove `na` of the field call's input (false in general) or to have W normalize before it binds (a W change).

*Stage 7.8bz (`GoatInferUnify.v`, `GoatCompleteBind.v`, `GoatCompleteRfRows.v`, `GoatCompleteBindE.v`, `GoatCompleteVarLeaf.v`).* `VarLeafS` is discharged (`varleafS`), under the cut hypothesis `CutLoops` (`Hcut`) and `Hub` only.
- *`na` is gone from the no-cut route.* `bind_prop0` pushes the sort onto `ftv_live`/`frv_live`, the variables outside entries whose presence is syntactically `Bool`, and `sat` does not read such an entry's field. `sat_ren_aux` and `sat_ren_live` now ask the renaming only of the live variables (the `fld` form `sat_ren_mut` follows from `live_fld_mut`: the live variables are among the field variables). `bind_prop0_sorted_completeL` and `bind_prop_unfoldL` are the live forms, with no `na` premise; the old names stay as corollaries for their callers. `pkg_bind_prop_aeE`, `pkg_bind_propE` and `pkg_bind_propE_X` no longer take `na`; their `ftv_fld` conclusion follows from the live one. `na_nf` is no longer used by `pkg_bind_propE2`.
- *The discharge.* Two variables are `vv_callF`. Otherwise `unify_tD` is `bind_propD D b X n` (`unify_var_r`). When `b` is free in `X`, `occ_ex b X = false` holds by size (`occ_ex_po`, then `bind_prop_occ`), `gok b X` by `pf_gok`, `ra X` because `pf` excludes `Mu`, and `pkg_bind_propE2_loops` gives the step at the map in hand. When `b` is not free in `X`, `pkg_bind_propE_X`.
*Stage 7.8ca (`GoatCompleteRechoose.v`; design of the field-succeeds arm against the as-built `TRIS`/`URFLS`, 7.8br items (2) and (4) restated).* The field-succeeds arm is the branch of `unify_rD` where the front entry `l^p: T` of the first row is read absent (`sT Sg p = Bool`), the rewrite returns `(P', T', R2')`, the presence call and the field call both succeed, and W goes on to the rest call. Since 7.8by the map is a hypothesis, so the arm sees `ht` before it picks anything. This stage restates what the arm needs, and finds that most of 7.8br's re-choice is not needed.

**(1) The arm splits by rewrite case and, in the found case, by what (H4s) says.** `rewrite_row_cases` gives four cases.

- *Ends without the label* (`P' = Bool`, `T'` the fresh `ea n`) and *a tail that lacks it* (`P' = Bool`, `T'` the fresh `ea n`, the tail bound to `{l^Bool: ea n | ea (S n)}`): the presence call is `p` against `Bool`, which `pres_callF` proves (`sT Sg p = Bool`). The field call is the front's field against a fresh variable, which `varleafS` proves, provided the rewrite package reads the fresh variable as `apT Sg T`. That is the absent twin of `pkg_rewriteUF`'s `teqD (apT S2 T') (apT Sg T)`; for a fresh variable the extension is free, so the twin holds with no condition on the front. The rest call is below the caller: the atoms do not grow (the prefix lemmas of 7.8bv, extended to these cases), `rsz` is equal (the front is absent), and `rlen` drops by one.
- *A tail extended with fresh atoms* (`P' = ea n`, `T' = ea (S n)`): the same, with the presence call a variable against a fresh variable (`vv_callF`).
- *The label found* (`s0 = sid`): `found_var` gives `P' = typ_Var q` with `sT Sg q = Bool`, so both entries are read absent. Here the two fields are arbitrary as far as `reqD` goes, and the field call's `teqD` premise must come from the carried invariant. (H4s) at `Sg` gives values `V1`, `V2` with `teqD DT (apT Sg T) V1` and `teqD DT (apT Sg T') V2`, and `HeadClashOnly` gives `teqD DT V1 V2 \/ head_clash V1 V2`.
  - *Agree* (`teqD DT V1 V2`): `Sg` already makes the fields equal. The field call and the rest call are `TRIS` calls at the current substitution, and the arm concludes at `Sg`. **No re-choice.**
  - *Clash* (`head_clash V1 V2`): `head_clash_scalars` makes `V1` and `V2` scalars of different heads, so each field's image under the presence call is a variable or that scalar (`img_scalar`). W's field call succeeded, so it is a leaf: a variable against a scalar its sort admits, or two variables. The arm does not call `TRIS` on it; the re-choice in (2) runs it.

**(2) The re-choice is needed in one place, and it is narrow.** Only the clash case of the found label re-chooses. There W binds a field variable `b` (`sT Sg b = V1`, say `Bool`) to a scalar or to another field variable whose image is `V2` (say `Int`). `PkgF` at `Sg` asks `teqD (sT Sg b) (apT S2 (sT s b))` at every old atom, which `Bool` against `Int` refutes, so no extension factors `Sg`: the arm must conclude at `Sg'`, `Sg` with `b` read as `V2`. Two facts keep this narrow.

- *Only field atoms move, and only to scalars.* `b` is not a presence atom: `Pos PA` (inside `SimT`) puts only `PA` atoms at presence positions, and a field's image under `Sg` is a scalar only if the field is a variable or that scalar. So `Sg'` agrees with `Sg` on every presence atom and every row atom. Every reader that reads `Sg` only through presences is unchanged at `Sg'`: `psA`, `ldT`, `hsim` (`Prov` is a presence clause), and the `is_abs` parts of `af`. 7.8br item (5)'s change to `hsim` is therefore not needed for this arm.
- *What does change.* `teqD` readings of types that contain `b`, and `af`'s `sat DT k_Eq` of absent fields that contain `b` (a scalar satisfies `k_Eq`), and `KR D DT Sg'` at `b` (W's bind checked `sat D (D b)` of the scalar, so `kres` gives it at the derivation). `ao_teqD` (below) handles `teqD` for every type in which `b` sits only below entries read absent: `b ∈ AO`.

**(3) Where `AO` lives, and how `TRIS`/`URFLS` conclude.**

- *`AO` is a finite set (`atoms`) and a separate premise*, not part of `SimT`/`SimR`. `SimT` is the generator side and moves by `Ptw`; `AO` reads the derivation's absences and moves by `AoStep`. Finite, so a re-choice is defined by cases on membership without classical logic. 7.8br's "atoms that occur nowhere belong to `AO` vacuously" is not needed: `Prog`'s `Base` (7.8bs) makes a step fix every old atom outside its inputs, and a later `AO` lies inside the later inputs, so `PkgF`'s per-atom factorization at an untouched atom holds at `Sg' = Sg` there.
- *The restated hypothesis `TRISA v m k`* is `TRIS v m k` with the extra premises `AoR DT AO Sg R1`, `AoR DT AO Sg R2` (type statement: `Ao` twice), and the conclusion `exists Sg' s D' n' S2 ht' hr' PA', ReOk AO D Sg Sg' /\ Stable … /\ PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ AoStep AO s`. `ReOk AO D Sg Sg'` is `ReAgree AO Sg Sg'`, agreement on every presence and row atom, `KR D DT Sg'`, and `sat DT k_Eq (sT Sg' x)` at each `x ∈ AO` where `Sg'` differs. `AoStep AO s` says each old atom outside `AO` has an image in which the atoms of the step's own re-choice set sit only below entries read absent; it is what lets a caller pull a later re-choice back through an earlier step.
- *`PkgF_pull`*: `PkgF DT D Sg n s1 D1 n1 S2`, `AoStep AO s1` and `ReOk AO1 D1 S2 S2'` give `Sg1'` with `ReOk AO D Sg Sg1'` and `PkgF DT D Sg1' n s1 D1 n1 S2'`: take `Sg1' x = apT S2' (sT s1 x)` for `x ∈ AO` and `sT Sg x` elsewhere. Outside `AO`, `ao_teqD` on the image gives the factorization; inside, it is by definition. The `Cov` part of `PkgD` is the one I have not checked: `Cov Sg1' S2'` asks the re-chosen images' atoms to lie among `Sg1'`'s, which holds when the re-chosen values are scalars (no atoms) and is the first thing to settle when `PkgF_pull` is built.
- *The other arms* change only by threading: each passes `AO` to its recursive calls (the subterm and `nfR` lemmas for `Ao` mirror the `Pos` ones) and pulls the call's `Sg'` back through its prefix steps with `PkgF_pull`. An arm whose calls all return `Sg' = Sg` (no clash below) needs nothing more; that is every call the corpus makes outside the field-succeeds arm.

**(4) (H4s) and `κ`, as the arm consumes them.** The arm needs exactly what `ac_dispatch` already takes, moved to `Sg`: values `V1`, `V2` of the two fields with `teqD DT V1 V2 \/ head_clash V1 V2`, and, in the clash case, that the field variables W binds are in `AO`. The first is (H4s) with `HeadClashOnly`; the second is `κ`'s class-locality (C2: every absent-only atom of a merge lies in fields of entries of the merged label and presence). Both stay S5 obligations, as 7.8br ruled; the arm takes them as one internal premise `FsW` (the two values, the disjunction, and `AO` membership of the field variables in the clash case), tracked below with the other internal names. The hsim of the front gives half of the witness for free: the front's presence is syntactically a variable, so `hsimR` yields `Prov p (gfld GR l)`, a live held triple whose presence reads `Bool`; what (H4s) adds is that the field reads as that triple's value.

**(5) The measure in the found case.** The field call is not bounded by `rsz` (the field is absent), so it must drop the atom count. With `p ≠ q`, the presence call binds one of them to the other (`meet_float` would read `Float` against `Bool` and is refuted by `PkgF`), so the field call's inputs miss one atom of the rows: strictly fewer. With `p = q`, the presence call is the identity and the count drops only if `p` occurs in neither field. Nothing proved so far gives that; C1 (7.8br item 11) found it on every such call in the corpus and probes. The arm takes it as the internal premise `FsPresOut` (`p ∉ ftv T ∪ ftv T'` when `p = q`), tracked below. I record that it is a syntactic fact about W's types, not about the derivation, so it is discharged in S5 alongside `Pos` or by a carried syntactic invariant like `SpineNoBool`.

**(6) What is impossible or unnecessary in 7.8br, as built.**

- *Unnecessary:* re-choosing presence or row atoms; `hsim` stopping below absent entries (item (5)) for this arm; `HkD` for this arm (no cut happens in a scalar leaf); a re-choice in the agree case or in the three non-found cases.
- *Changed:* (H4s) is consumed at `Sg` through `FsW`, with `ac_dispatch`'s interface; `Sg'` appears only in the clash case.
- *Not shown impossible, but open:* `Cov` in `PkgF_pull` (above), and the `p = q` measure (`FsPresOut`).

**(7) Built in this stage.** `GoatCompleteFsE.v` starts with the measure: `nuT_prog_lt` (a result that does not rename the caller's atoms injectively leaves the field call strictly fewer atoms) and `sbT_not_RenInj` (binding `p` to `q` is such a result). `GoatCompleteRechoose.v` gains the set form: `ReAgree AO Sg Sg'` (with `ReAgree_refl`/`_sym`/`_trans`/`_mono`), `Ao`/`AoR` (an atom of `AO` occurs only below an entry `Sg` reads absent with a lacking rest; `AoL` at the leaves), `ao_teqD` (an `Ao` type reads the same, up to `teqD`, at `Sg` and at any `Sg'` that agrees with it outside `AO`), `ao_tsz`/`ao_rsz`, and `Ao_mono` (a smaller set). The one-atom `OaT` stays for `ac_dispatch`'s existing callers.

Next, in order: (i) the three non-found cases and the found agree case in `GoatCompleteFsE.v` at the current `TRIS` (no re-choice), with the absent twin of `pkg_rewriteUF` and the strict atom bound for `p ≠ q`; (ii) `ReOk`, `AoStep`, `PkgF_pull`, and the clash leaf with the re-choice; (iii) `TRISA` and the threading through the other arms; (iv) `URFS` from the five arms.

*Stage 7.8cb (`GoatCompleteFsE.v`; the found agree case of 7.8ca item (i), and a finding about the fresh-tail case).*

- *Built: `fs_agreeF`.* This is the found case when `Sg` already makes the two fields agree. It takes `TRIS v m k`, the found rewrite (`s0 = sid`, `raw l R2 <> nil`), `FsPresOut` as the premise `p = q -> p ∉ ftv T ∪ ftv T'`, and the agree half of `FsW` as `teqD DT (apT Sg T) (apT Sg T')`. The dispatch derives that premise from (H4s)'s `V1 ≡ V2`. The presence call is `vv_callF`, and its `Ptw` is `Ptw_pres`, as in `ac_armF`. The field call is a `TRIS` call that has strictly fewer atoms than its caller. When `p ≠ q`, the two presences have one image, so the call does not rename injectively (`not_RenInj_eq`) and `nuT_prog_lt` gives the strict bound. When `p = q`, the presence call is the identity, and `p` is an atom of `R1` that neither field has (`FsPresOut`). The rest call is below the triple in one of two ways. If its atom count is below `v`, that settles it. Otherwise `nuR_prog_ren` shows that the presence call and the field call together rename the rows' atoms injectively, so they keep the rests' lengths (`rlen_apR_ren`). `rsz` stays equal (the front is absent), and `rlen` drops by two: the front leaves `R1` and the found entry leaves `R2`.
- *Found: the case of a tail extended with fresh atoms cannot be built at the current `TRIS`, because the D-lacks invariant fails after the rewrite.* This is the fourth case of `rewrite_row_cases` (`n1 = n + 3`). 7.8ca said it goes "the same" as the other non-found cases; it does not. `ld` is `PkgE`'s clause `ldR D' S2 (sR s q)` and `TRIS`'s premises `ldR D Sg R1`/`ldR D Sg R2`. It asks every entry the derivation reads absent to have a rest that lacks the entry's label in W's own environment. The rewrite binds the tail `r` to `{l^a: b | c}`, and `c` gets `r`'s kind, which does not lack `l`; if it did, the rewrite would take the lacks case. The derivation reads `a` as `Bool`, because the extension must factor `Sg r`, and `Sg r` lacks `l` (the front is absent and the rests agree). So the rewrite's `PkgF` fails at `r`. When `r` also occurs inside `R1'` or `T`, the inputs of the rest call or the field call carry that entry, and `TRIS`'s `ldR` premise fails there too. An example: `R1 = {l^p: Int, m: {| r} | t}`, `R2 = {m: {| u} | r}`, `D t` lacks `l`, `r` and `u` are unconstrained, `Sg p = Bool`, and `Sg r = Sg t = Sg u = {}`. Every premise of `TRIS` holds at this call. W binds `r` to `{l^a: b | c}`, and the rest call's first row is `{m: {| {l^a': Int | c}} | t}`, with `a'` read `Bool` and `c` not lacking `l`. W still succeeds: the rest call joins `c` with `t`, and the final image of `r` lacks `l`. So `ld` holds before the arm and after it, but not at the calls in between. This changes no statement and no language rule; it is a gap in an internal invariant. Three repairs, for the architect to choose: (a) weaken `ld` to "the rest lacks `l` in `D` up to its tail, and the derivation reads the tail as lacking `l`". `absent_front` and `absent_forced` record the tail's lack (`lack_tail`) before they test, so they need only this. `ac_dispatch`'s two lack tests and `snb_nf` read the full form and would have to be rechecked. (b) Keep `ld` and carry the pending lacks as a finite set of (row atom, label) pairs beside `AO`, discharged when W binds the atom. (c) Treat the fresh-tail case as one composite step with its own invariant; this does not help when `r` occurs inside `R1'`, since the rest call is an induction call. I recommend checking (a) first: it touches the fewest statements.
- *`FsPresOut`, as the architect asked: what proves it.* `Pos PA` (inside `SimR`) proves half of it. The front's presence `p` is in `PA` (`front_pos`), and `Pos` puts only atoms outside `PA` at type positions, so `p` does not occur in either field at a type position. What `Pos` allows is `p` as the presence of an entry nested inside its own field (`T = {k^p: X | ...}`). No invariant carried today excludes that. C1 found no such occurrence. Two candidates would discharge it: a syntactic invariant that a presence atom governs entries of one label only (W creates each presence atom for one label: `rewrite_row`'s fresh presence and the presence atoms of a spread), or the class-locality of `κ` restated for presence atoms. So `FsPresOut` cannot be proved from W alone with today's invariants. It reduces to the nested-presence case, which the first candidate would close as a W-only syntactic fact.
- *Still to build for 7.8ca item (i).* The two non-found cases with presence `Bool` (`R2` ends in `Empty`, and a tail that lacks `l`) remain. Each needs the absent twin of `pkg_rewriteUF`: `rewrite_row_specAD` and `pkg_rewriteAD` should also return `raw l R2 = nil -> apT S2 T' = apT Sg T`. `rewrite_row_var_complete` already gives the lacks case's `apT S2 T' = T0`, and the `Empty` case's extension is `supd Sg (ea n) T0`. That clause gives the field condition `af` of the new absent entry and `varleafS`'s `teqD` premise. These two cases do not have the `ld` problem: the lacks case's fresh tail has the old tail's kind, which lacks `l`.

*Stage 7.8cc (`GoatInfer.v`, `GoatCompleteAcE.v`; `absent_clash` records the lacks it tests).* `absent_clash` (the branch of `unify_rD` where the presence call succeeds and the field call fails) tested `rlacksD D l` on the two rests without first recording the lack on their tails, unlike `absent_front` and `absent_forced`. After a rewrite onto a fresh tail (`r := {l^a: b | c}`, `c` with `r`'s kind, which does not lack `l`), an Int-against-Bool clash at `l` then returned `None` although a unifier exists. The example, with `l = 0`, `k = 1`, and `t`, `w` lacking `l`: `{l^p: Int, k^x: {| r} | t}` against `{k^y: {l^z: Bool | w} | r}`.

- *Fix.* `absent_clash D n l P T T' R1 R2` now returns `Some (p, D1)` with `D1 = lack_both D n l R1 R2` (the lack recorded on both rests' tails), tests the lacks at `D1`, and the rest call runs at `D1`. It is sound for the reason `absent_forced` is: both entries are read absent, so both rests lack `l`. `unify_tD_sound` composes the two recorded lacks (`lack_both_good`) before `bool_sub`; `ac_F`, `ac_N`, `ac_E` and `ac_bool_imp` (`GoatCompleteProgress.v`) and the mirrors in `GoatInferGuard.v`, `GoatCompleteSide.v` and `GoatCompleteNvU.v` follow. `differential/driver.ml` pins the example: the extracted W must unify it.
- *Completeness.* `ac_dispatch` proves the lack tests up to the tail (`lack_tail_mono`). `ac_armF` now takes the found rewrite (`s0 = sid`, `raw l R2 <> nil`) as a premise instead of deriving it with `rw_found_or_fresh`: that derivation used the lack test failing on a fresh tail, which is the bug. Its package starts with the two recorded lacks (`lack_pkg`), then the presence call at the new environment (`unify_vv_env`: a variable-variable call reads only sorts), `bool_sub` and the rest call. The fresh-tail case of the absent-clash arm is owed; the lack the fix records there is the "(a)" repair 7.8cb proposed for `ld`.
- *Reachability from source.* Not found. 40,000 generated programs (spreads, rest patterns, `if` joins of records and of `Wrap(...)` tags over two labels, mirroring the rows above) reached `absent_clash` 196 times, always with both rests already lacking the label. W and the checker agreed on acceptance for every program that finished.
- *Checker parity.* The checker already records the lack: `surface_resolved` (`unify/src/unifier.rs`) gives the fresh rest of a surfaced label the old tail's lacks plus the label, so `must_be_absent`'s `row_lacks` tests see it. No checker change.

*Stage 7.8cd (`GoatInfer.v`, `GoatCompleteProgress.v`; `absent_clash` also drops a pair already read absent).* After 7.8cc, `absent_clash` still answered only when the front entry's presence was a variable. When an earlier step had already bound that presence to `Bool`, the branch returned `None`, although the two entries are no fields and a unifier exists. The counterexample, with labels `l = 0`, `n = 2`, `k = 3`, and `t`, `t2`, `w2`, `w3` lacking `l`: `R1 = {l^p: Int, n: {| {l^p: Bool | t2}}, k: {| {l^z3: Bool | w3}} | t}` against `R2 = {n: {| {l^z2: Int | w2}}, k: {| r} | r}`. The `n` fields clash at `l` and decide `p` absent. The rewrite has bound `r` to `{l^p: _ | _}`, so at `k` the entry `l^z3: Bool` meets an entry whose presence is now `Bool` and whose field is `Int`. The presence call binds `z3 := Bool`, the field call fails, and before this stage W gave up.

- *Fix (W).* `absent_clash` returns `option (list atom * denv)`. Its `typ_Var p` case is unchanged and returns `(p :: nil, D1)`. A new `typ_Bool` case returns `(nil, D1)` when `clash D T T'` holds and both rests lack `l` at `D1 = lack_both D n l R1 R2`. The clash test stays: `absent_clash_tD_none` (`GoatCompleteFuel.v`) needs it to read the failed field call at every fuel. `unify_rD` substitutes `bool_sub ps`, which is the identity for `nil`. `absent_clash_inv` is now a disjunction (a variable presence with `ps = p :: nil` and its sort test, or `Bool` with `ps = nil`) over the shared lack and environment clauses, and `absent_clash_bool` gives what both cases share: `bool_sub ps` reads the presence `Bool` and is a good substitution. `differential/driver.ml` pins the counterexample; W must unify it.
- *Checker parity.* The checker already accepts the program. It drops a `Maybe` whose presence resolves to `ABSENT` when it resolves a row (`unify/src/unifier.rs`, the `absent if absent == ABSENT` arms of the spine and row resolvers, about lines 1287 and 1349) and when it peels one (`Peel::Rest`, about line 1912). `surface_resolved` gives the fresh rest of a surfaced label the old tail's lacks plus that label (7.8cc). No checker change.
- *Atom progress (`GoatCompleteProgress.v`).* The new case must not raise the atom count. In the found case it does not: `ac_F` now takes any `ps`, and `Prog_bs` over `nil` is the identity. In the three fresh-rewrite cases the `Bool` case cannot fire. When the partner is the empty row or a tail that lacks `l`, the presence call is against `Bool` and changes no sort, and the partner's field is the fresh variable `ea n`, whose sort is `k_Any`; a variable of sort `k_Any` clashes with nothing (`ac_fresh`, `clash_any`). When the partner tail does not lack `l`, the presence call reads `Bool` only from a front entry that is already `Bool` (`pcall_bool`). `absent_front` declined that entry because its rest does not lack `l`, and the rest still does not after the rewrite (`rlacksD_false_ap`, `rewrite_row_env`, `inb_old`), so `absent_clash` refuses (`ac_N_bool`).
- *The `ld` invariant, up to the tail (withdrawn in 7.8cf: `ld` keeps its full form).* The repair 7.8cb proposed as "(a)" is the form completeness will carry. For each entry `l^p` the derivation reads absent, with rest `R'`, the spine of `R'` lacks `l` syntactically, the tail of `R'` is free (W has recorded no lack on it that the derivation does not), and `rlacksD DT l (apR S R')` holds: the derivation's own environment reads the rest, under the derivation's substitution, as lacking `l`. W's `rlacksD D` on the tail is then recovered by `lack_tail`, which `absent_front`, `absent_forced` and now both cases of `absent_clash` run before they test.
- *Retired: `SpineNoBool` and `found_nobool` (withdrawn in 7.8cf: both stay, since the full `ldR` they rest on stays).* They do not survive the new case. `snb_nf` proves `SpineNoBool (nfR D R)` from the full `ldR`, and it fails once a syntactic `Bool` entry's tail carries no recorded lack, which is the case the up-to-tail form admits. `found_nobool` used `SpineNoBool` to rule the found `Bool` presence out; it is now a reachable case of the arm. Both go when the arms move to the up-to-tail form.
- *Tracked non-local obligation (withdrawn in 7.8cf with the up-to-tail form).* The up-to-tail form leaves one thing to show across calls: a tail with no recorded lack is bound only to a partner rest whose matched `l` entry is read absent. It is what makes the image of a free tail lack `l` in the end, as the final image of `r` does in 7.8cb's example. It is not a premise of any lemma yet; it is tracked here until the arms carry it.
- *Ruled out: recording the fresh tail's lack in `rewrite_row`.* Giving the fresh tail `c` the lack of `l` when `r` is rewritten to `{l^a: b | c}` would repair `ld` locally, but it is unsound for the language. `goat.ott` uses Leijen's scoped labels, which allow a row to hold `l` twice, and `c` may receive a second `l` entry later. A recorded lack would refuse that.
- *Residual gap.* W still refuses a `Bool`/`Bool` pair whose field call fails while `clash` does not hold, and the checker accepts such a pair, since it drops both entries. This is outside statement A: `HeadClashOnly` (7.8bp) narrows the failed field calls the arm must handle to scalar-head clashes, and `clash` decides exactly those. No change to statement A or the language.

*Stage 7.8ce (`GoatInfer.v`, `GoatInferUnify.v`, `GoatCompleteBindN.v`; every site where W decides an entry absent records the lack first).* 7.8cc and 7.8cd fixed two instances of one bug: W decided an entry absent without recording that its rest lacks the entry's label, and then a lack test or a normalization at `D` read the rest as not lacking it. The third instance is the cut route of the bindings. Counterexample, with `l = 0`, `k = 1` and `t` lacking `l`: `{l^p: x, k: {| r} | t}` against `{k: x | r}`. The rewrite binds `r := {l^a: b | c}`, where `c` takes `r`'s kind, which does not lack `l`. The rest call then meets `{| {l^p: x | c}}` against `x`. `bind_prop_nf` sets `p := Bool`, but `nfT D` keeps the entry because `c` does not lack `l` at `D`, so the occurs check fails and W returns `None`. A unifier exists: `p` absent, `x = {| t}`, `r = t`. The row twin uses `{| u}` in place of `x` and fails in `bind_row_nf`. The extracted W refused both before this stage.

- *Fix (W).* `lack_pres D n ps T` (and `lack_pres_row`) walks a type. At each entry `l^p` with `p` in `ps`, it records the lack of `l` on the tail of the entry's rest with `lack_tail`, unless that tail already lacks `l` (`tail_lacks`). `bind_prop_nf` and `bind_row_nf` normalize and bind at `lack_pres D n ps T`, where `ps` is the list of cut presences (`occ_pres`, `cut_vars`). `bind_row_nf` returns that environment when the normal form is the variable itself. `lack_tail` is the one primitive every site records through.
- *The audit.* Every site in W that decides a presence absent or drops an entry:

  | Site | Decides absent | Records the lack before it tests or normalizes |
  |---|---|---|
  | `absent_front` | a front entry already `Bool` | yes, `lack_tail` (before 7.8cc) |
  | `absent_forced` | a front entry the side guard refuses | yes, `lack_tail` |
  | `absent_clash`, variable and `Bool` cases | two entries whose fields clash | yes, `lack_both` (7.8cc, 7.8cd) |
  | `bind_prop_nf` | the entries on the way to the variable (`occ_pres`) | yes, `lack_pres` (this stage) |
  | `bind_row_nf` | `cut_vars`: entries the kind of `r` lacks, and the entries on the way to `r` | yes, `lack_pres_row` (this stage) |
  | `bind_row0` (`abs_vars`) | entries for labels the kind of `r` lacks | no test or normalization follows; `bind_row_core` gives the bound row's tail `r`'s kind (`rk_join`), so the rest lacks the label once bound |
  | `bind_prop`/`bind_row` (`forced`) | entries whose field cannot meet a sort | deliberately not recorded: `rsat` accepts a `Bool` entry whatever its rest holds, so the derivation may keep a later entry of that label, and a recorded lack would refuse it; nothing tests a lack at that site |
  | `rewrite_row`, lacks case | the new entry `l^Bool` | its fresh tail takes the old tail's kind, which lacks `l` |
  | `rewrite_row`, `Empty` case | the new entry `l^Bool` | its rest is `Empty` |
  | `bind_k` (`GoatInferKnot.v`, statement B) | the entries on a knot's cycle | unchanged: it drops no entry and tests no lack, it ties a knot through them |

  W has no cut at generalization: it cuts per `let`, inside the binding that closes the cycle (7.8ai), so the two binding rows above cover the let-level cuts.
- *Soundness.* `lack_pres_good` shows that recording a lack is a `Good` step by `sid`. `bind_propD_sound` and `bind_rowD_sound` lift the rest of the route over that step (`Good_lift`). `forallb_sat_sort` carries the sort check across it, because recording a lack changes no sort. `lack_pres_ind` is the induction both proofs use: a relation that holds of the identity, composes, and holds of each recorded lack also holds of `lack_pres`.
- *Completeness.* When every cut entry's rest already lacks its label at `D`, `lack_pres` records nothing (`lack_pres_keep`). Under the full D-lacks invariant, with the cut presences absent under `Sg`, that is the case (`cutC_ld`, `lack_pres_ld`), so the conclusions of `pkg_bind_propE2` and `pkg_bind_rowE3` are unchanged. `pkg_bind_rowE2`, `pkg_bind_rowE2E` and `pkg_bind_rowE2E_loops` gain the premise `ldR D Sg R`; their one caller, `row_var_bind`, already had it. The up-to-tail invariant of 7.8cd (slice A) uses the other branch. There, a cut entry's rest lacks its label in the derivation's environment (`rlacksD DT l (apR Sg R')`), which gives `KR` at the recorded environment through `KR_lack_tail`.
- *Checker parity.* The checker gives every rest of a `Maybe` entry the lack of its label when it creates the entry: the spread case of `override_field` (`checker/src/infer.rs`, the `Row::Var` arm) and `surface_resolved` (`unify/src/unifier.rs`). `cut_cycles` (`checker/src/infer.rs`) cuts only an entry whose rest lacks its label. So a cut entry's rest already lacks the label in the checker, and W now records at cut time what the checker records at creation. W therefore accepts no cut that the checker's lack test refuses. No checker change. I did not build a source program that reaches these rows; 7.8cc's search of 40,000 generated programs found none for the neighbouring case.
- *Pinned.* `differential/driver.ml` pins both counterexamples; the extracted W must unify each.

*Stage 7.8cf (design and tooling; no Coq change; a row-level fuzzer for the extracted W, and the form of `ld` the induction carries).* 7.8cc, 7.8cd and 7.8ce were found by hand, one at a time, and the next slice was to thread `ld` (the D-lacks invariant: an entry the derivation reads absent has a rest that lacks its label) through about 130 sites in a form 7.8cd left open. This stage builds a fuzzer that decides, for small random inputs, whether a unifier exists, and uses it to choose that form. The labels below are `l = 0`, `k = 1`, `m = 2`; `p`, `q` are presences, `x`, `y` types, `r`, `s`, `t` rows.

- *The fuzzer.* It generates `unify_rD` and `unify_tD` inputs over two or three labels: rows of up to three entries, each a present entry or a `Maybe` entry whose presence is a variable, `Unit` or `Bool`; fields that are `Int`, `Bool`, a type variable or a nested record; row tails that are `Empty` or one of up to three row variables, each lacking a random set of labels in `D`. It runs the extracted W. Independently, it searches for a *ground unifier*: an assignment of `Unit` or `Bool` to each presence, of a closed row to each row variable (at most one entry per label, fields `Int`, `Bool` or `{}`, and no label the variable's kind lacks, which is `KR`), and of `Int`, `Bool` or a record of such a row to each type variable. Two ground types are compared as `teqD` compares them: the `nfT` normal forms are equal when, label by label, they hold the same entries in the same order, a `Unit` entry counting as present and a `Bool` entry's field being ignored (`req_pre`, `req_absf`). The search assigns the variable with the fewest consistent values first and prunes a branch as soon as two partial normal forms cannot become equal. When W returns `Some`, the fuzzer also checks soundness (`teqD D'` of the two images, and every lack the input recorded still holds of the image at `D'`) and principality: every admissible ground unifier must be an instance of W's answer, as seen on the two inputs.
- *What counts as a counterexample.* A ground unifier is admissible when it meets `TRIS`'s premises and two stand-ins for statement A's named hypotheses. The premises are `KR`, `psA` (presences read `Unit` or `Bool`), and `ld` in a chosen form; the full form also requires `SpineNoBool` of the second row. The stand-in for `HeadClashOnly` and `FsW` is this: two entries that line up (same label, same position in the label's list) and are both read absent have `teqD`-equal fields or a scalar head clash, and in the clash case the field variables occur only in absent fields. The stand-in for `CutLoops` is that every presence W meets on a cut path is read absent. A W `None` with an admissible unifier is reported as `INCOMPLETE`; one whose only unifiers break a premise or a stand-in is counted under that cause and not reported.
- *Validation against the three known bugs.* I rebuilt each pre-fix W as a mutant of the extracted OCaml: without `lack_both` and the `Bool` case (before 7.8cc), without the `Bool` case (before 7.8cd), and with `lack_pres` the identity (before 7.8ce). On the four pinned examples of `differential/driver.ml`, the current W unifies all four, and each mutant fails exactly the examples of the fixes it lacks, each with a ground unifier found: the pre-7.8cc mutant fails the 7.8cc and 7.8cd examples, the pre-7.8cd mutant the 7.8cd example, and the pre-7.8ce mutant the two 7.8ce examples. Fuzzing the mutants with no example given, the fuzzer finds each class on its own: 24 inputs for the 7.8ce mutant, 2 for 7.8cc and 1 for 7.8cd, in 180,000 inputs per mutant. The first two classes are rare, so the standing check below keeps the pinned examples and the mutant self-test as well as the random run.
- *Result 1: under the full `ldR`, the current W is complete on every input tried.* Over 520,000 inputs (seeds 21, 32 and 101 to 104): no `UNSOUND`, no `INCOMPLETE`, no `NONPRINCIPAL`. 194,082 inputs unified, 281,105 had no unifier, 16,050 had unifiers that all break `ld` on the input, 28,470 broke `SpineNoBool`, 245 were excluded by the `HeadClashOnly`/`FsW` stand-in, 8 by the `CutLoops` stand-in, and 40 exhausted the search budget of 400,000 nodes.
- *Result 2: the weaker forms are not sufficient premises.* The same 60,000 inputs (seed 21) with each candidate form as `TRIS`'s `ld` premise:

  | `ld` form | What an entry read absent needs of its rest `R'` | `INCOMPLETE` |
  |---|---|---|
  | full (`ldR` as built) | `rlacksD D l R'`, in every field, also the fields of absent entries | 0 |
  | up to the tail (7.8cd) | spine of `R'` lacks `l` up to literal `Bool` entries, and `Sg R'` lacks `l` | 1,260 |
  | read-absent chain | `Sg R'` lacks `l` | 1,572 |
  | split, spine `Bool` | literal `Bool`: `rlacksD D l R'`; variable read absent: as up to the tail | 930 |
  | split, chain | literal `Bool`: `rlacksD D l R'`; variable read absent: `Sg R'` lacks `l` | 1,164 |

  The weaker forms do not enter the field of an entry read absent. Their minimal counterexamples are a row variable with no recorded lack meeting an extension of itself: `x` against `{l^Bool: x | r}`, and `{| r}` against `{l^p: Int | r}`, where `r` lacks nothing in `D` and the unifier is `p` absent with `r = {}`. W refuses both, because nothing records that `r` lacks `l`. So `TRIS` is false under every weaker form, unless 7.8cd's "tracked non-local obligation" becomes one of its premises.
- *Result 3: where the full form breaks, and the W change that keeps it.* The fuzzer also logs every internal `unify_tD`/`unify_rD` call of W's run on an input that meets the full form. At each call it asks whether some ground unifier agrees with the input's unifier on the input variables still free there, and whether one also meets a given form. Over 9,170 such inputs (16,757 internal calls, seed 6), the full form fails at some call in 9 inputs; the four weaker forms fail in at most 1. Every failure is 7.8cb's fresh-tail case, which the fuzzer found on its own: `{l^p: {| s}}` against `{m^p: x | s}`, with `s` lacking `m`, reaches `{l^a: b | c}` against `b` with `a` read absent and `c` lacking nothing. The fix is one line in `unify_rD`, after `rewrite_row` returns `(P', T', R2', s0, D0, n1)`: **`D0 := if rlacksD D0 l (apR s0 R1') then lack_tail D0 n1 l R2' else D0`**, in both rewrite branches. In words: when the front's rest lacks `l`, record that the partner's rest lacks it too. It is sound because every later path of the branch (the rest call after the field call, or the rest call after `absent_clash`) unifies `apR s0 R1'` with `R2'`, so every unifier makes `R2'` lack `l`. It loses no unifier for the same reason. 7.8cd ruled out recording the fresh tail's lack in `rewrite_row` because the fresh tail may later receive a second `l` entry. That holds when the lack is recorded unconditionally, but not under this condition: a tail that will be unified with a rest lacking `l` cannot receive one. With the change, the full form holds at all 16,757 calls, and 520,000 inputs under the full form stay clean (that run also had the `lack_pres` fix below; 120,000 inputs with the change alone are clean too). 7.8cd's pinned example no longer passes through `absent_clash`'s `Bool` case: the entry's rest now lacks `l`, so `nfR` drops the entry before the case is reached. No random input reached that case with or without the change, and no internal row call had a `Bool` entry on its second row's spine.
- *Decision.* `ld` stays in the full form, `ldR` as built. 7.8cd's up-to-tail form, its non-local obligation, and the retirement of `SpineNoBool`/`found_nobool` are withdrawn before they are built. W takes the change above. The slice that was to thread the up-to-tail form through about 130 sites becomes one W change and its proof: `unify_rD_sound` composes the recorded lack as it composes `lack_both` (`lack_tail` is a `Good` step by `sid`). In completeness, the fresh-tail case of `pkg_rewriteAD`/`PkgF` gets `ldR` at `r` from the recorded lack (`rlacksD D0 l R1'` comes from `ldR` of the front). 7.8cb's open fourth case of `rewrite_row_cases` then goes as 7.8ca expected.
- *The open question: do read-absent chains with variable presences make W refuse a unifiable pair?* Yes, if one reaches W. A chain here is an entry read absent whose rest's spine has another entry of the same label whose presence is a variable, also read absent. There are two minimal classes. (a) The cut route: `x` against `{l^p: x, l^q: Int}`, with no lacks. Its only unifier is `p` and `q` absent with `x = {}`. `occ_pres` cuts `p` but not `q`, so `nfT` keeps the `l^Bool` entry, and the occurs check fails. (b) The lack tests: `{l^p: Int, l^p: Int}` against `{l^p: Bool}`. `absent_clash` tests `rlacksD` on a rest whose `l` entry has the presence it is about to set to `Bool`; `absent_forced` refuses the same way. Neither can reach W from an input that meets the full form: the full form already refuses a rest whose spine holds an `l` entry with a variable presence (`rlacksD` reads that entry as not lacking `l`). The up-to-tail form held at every internal call even for the current W. So the fuzzer found no fourth instance of the 7.8cc–7.8ce bug. If `ld` is ever weakened, the repair for (a) is to cut, with `p`, the variable presences of the later `l` entries on the rest's spine; every unifier sets them absent, since otherwise the cut entry stays and the variable still occurs in it. In a trial build that repair removed 18 of the 19 cut-route cases (seed 21, split chain form). (b) would also need `absent_clash` and `absent_forced` to test the lacks after `bool_sub`.
- *A separate finding: `lack_pres` enters dead fields.* 7.8ce's `lack_pres` also visits the field of an entry it cuts, and the field of an entry already `Bool`. Fields there are dead: once the entry is dropped, nothing in them matters. Visiting them records lacks for nested cut entries, sometimes on the very variable being bound. `{| r}` against `{l^p: {m^q: {| r} | r}, m: Int}` returns `None`: W records that `r` lacks `m`, so the binding `r := {m: Int}` fails its lack check, although `p` and `q` absent with `r = {m: Int}` unify. `{k^q: {l^p: {l^p: Int | r}} | r}` against `{| r}`, with `r` lacking `k`, succeeds but records that `r` lacks `l`, which `r = {l: Int}` refutes. Neither is a `TRIS` counterexample, because the full `ldR` also enters dead fields and excludes both unifiers. Before 7.8ce, W unified both. The fix: at a cut or `Bool` entry, `lack_pres_row` records the entry's own lack and skips its field. Under the full form it changed no reported result (W unified some more inputs whose unifiers all break `ld`), and it removed both cases. I recommend it as a small W slice of its own, with the two examples pinned, and not as part of this one.
- *Checker parity.* The checker records more than the main change does. `surface_resolved` (`unify/src/unifier.rs`) gives the fresh rest of a surfaced label the old tail's lacks plus the label, unconditionally, and `override_field` gives a `Maybe` entry's rest its label's lack when it creates the entry. The change records the lack only when the partner's rest lacks the label, so W refuses nothing the checker accepts on this account. The `lack_pres` fix records less than today, and the checker never records a lack for an entry nested in a dead field. No checker change for either.
- *A standing check.* I propose moving the fuzzer into the repo as `differential/rowfuzz/`. `fuzz.ml` is the generator, oracle and minimizer. `instr.py` writes an instrumented copy of `goat_infer.ml`: a trace of the refusing primitive, the cut sets the `CutLoops` stand-in reads, the internal-call log, and the three pre-fix mutants. The step would run in `make -C proofs differential` after the driver, in four parts. First, `fuzz -pinned` must show the current W unifying all four pinned examples. Second, each mutant's `fuzz -pinned` must report its own example as `INCOMPLETE`; this keeps the oracle from going blind without anyone noticing. Third, `fuzz -seed 1 -n 50000 -ld full -q` (about 20 seconds) must report no `UNSOUND`, `INCOMPLETE` or `NONPRINCIPAL`. Fourth, `fuzz -preserve -seed 1 -n 20000` (about 10 seconds) must report no internal call where the full form breaks. The nightly fuzz of section 7 can run the same binary with a date seed and a larger `-n`.
- *The standing check as landed.* `differential/rowfuzz/run.sh` runs from `make -C proofs differential`, after the loops comparison, so the `coq` workflow runs it on every change it builds for. `instr.py` writes the instrumented W and the three mutants from the fresh extraction, so no copy of `goat_infer.ml` is committed. Three changes from the proposal above. The random run takes 20,000 inputs, not 50,000: 50,000 took about 50 seconds here, and the whole step now takes about 45 seconds including the four builds. The pre-7.8cd mutant is checked on its own example with a search budget of 2,000,000 nodes, because at the default 400,000 the oracle cannot find the example's unifier and reports `unknown`; the pre-7.8cc mutant is checked on the 7.8cc example only, since the 7.8cd example is the pre-7.8cd mutant's. The preservation run (the fourth part) lands with the W change of the decision above, because the current W breaks the full form at an internal call in 5 of the inputs of `-seed 1 -n 20000`, all of them the fresh-tail case.
- *Limits.* A ground unifier comes from a small universe: closed rows with at most one entry per label, fields `Int`, `Bool` or `{}`, every sort `Any`, and no arrows, groups or `mu`. So the oracle under-approximates which inputs unify. Every `INCOMPLETE` it reports is real, but a clean run is evidence only up to that universe. The 48 internal calls with no agreeing unifier are this limit: each needs a row with a label twice. The `HeadClashOnly`/`FsW` and `CutLoops` stand-ins act at the level of single unifier calls and do not read the program, so a reported case still needs a source-level reading before it becomes an owner question. None of this stage's findings needed one.
- *Confidence.* High that the full form is the right invariant, and that the weaker forms are not, since their counterexamples are minimal and checked by hand. High that the main change is sound and loses no unifier, by the argument above, and clean on every run. Medium that it is the only W change the `ld` slice needs: the internal-call check samples W's states only as far as the generator reaches them, and the fresh-tail case was found once in about a thousand inputs.

*Stage 7.8cg (`GoatInfer.v` and the proofs that read the rewrite; the W change 7.8cf decided).* After `rewrite_row` presents `l` on the second row, both unifiers now record that the second row's rest `R2'` lacks `l` when the first row's rest `apR s0 R1'` does (`lack_rest`, through the wrapper `rewrite_rowD`).
- *Both unifiers (owner-architect ruling, 2026-12-07).* The plain `unify_r` takes the same `rewrite_rowD` as `unify_rD`. `UT`/`UR` and `unify_pres_aux` (`GoatCompleteRfRows.v`) run the two in lockstep through one environment, and `GoatCompleteQGrp.v` reads the plain half; with the lack in `unify_rD` only, the environments would differ after every rewrite whose first rest lacks `l`, and a later `bind_row` lack check could make the substitutions differ too. The other option, splitting the lockstep theorems, was rejected as the larger change for no gain: one W, one rule.
- *The found case too.* The condition reads the first rest, not the shape of the rewrite, so the lack is also recorded when the rewrite found `l` (`s0 = sid`) and the second rest ends in an old tail. Arms that used `D0 = D` in the found case now read `D0 = lack_rest D n l R1' R2'`. When the second rest is closed nothing changes (`lack_rest_closed`), which keeps the closed-row fragments (`GoatCompleteUnify.v`, `GoatCompleteUnifyPlain.v`) as they were.
- *Soundness.* `rewrite_rowD_sound` has `rewrite_row_sound`'s statement: the lack is a `Good` step by `sid`, composed on the right (`Good_liftr`, `lack_rest_good`).
- *Completeness.* `pkg_rewriteL` (`GoatCompleteRfRows.v`) is `pkg_rewrite` for `rewrite_rowD`. `Pkg_lack_rest` extends the package by the lack, given that the derivation's image of `R2'` lacks `l`; that follows from `KR` at `D0`, the package's factoring of `R1'`, and the rests' equation. `KR_lack_tail` and `rlacksD_tail_var` moved from `GoatCompleteMeasure.v` to `GoatCompleteRfRows.v`. The arms read the lack the same way:
  - `GoatCompleteProgress.v`: the arm context `Ctx` holds the `rewrite_rowD` equation. `rewrite_rowD_cases` is `rewrite_row_cases` with `D0 = lack_rest D n l R1' R2'` in the found case; the closed case keeps `D0 = D`, since its rest has no tail (`rewrite_row_closed`), and the lacking-tail case keeps `rlacksD D0 l R2'`, since the lack only adds lacks (`lack_rest_mono`). `rewrite_rowD_env` leaves every old atom's kind alone except the tail of `R2'` (`lack_rest_drk`); the one arm that reads it, `ac_N_bool`, has a fresh tail there.
  - `GoatCompleteArm2E.v`: `PkgF_lack_rest` is `Pkg_lack_rest` for `PkgF`, composed from `lack_pkg` and `PkgF_ext` (a package depends on its substitution pointwise, so `scomp sid s` may stand for `s`); `rw_lack_ok` gives its premise. `rewrite_ucF` runs the presence call after the lack and also returns the raw rewrite with its package, which `rw_ldafF` reads. `lack_pkg`, `ld_lack_mono`, `ldR_lack_mono`, `DsrtA_lack_tail` and `lack_tail_dsort` moved here from `GoatCompleteMeasure.v`.
  - `GoatCompleteMeasure.v`: `rw_armF` carries `ldT`/`ldR` of the rewrite's outputs across the lack (`ld_lack_rest`).
  - `GoatCompleteAcE.v`, `GoatCompleteFsE.v`: in the found case with the front read absent, `ldR` makes `R1'` lack `l` at `D`, so the recorded lack is `lack_tail D n l R2'`, and `rw_found_lacks` makes it hold in the derivation. `ac_armF` and `fs_agreeF` start their packages with it (`lack_pkg`) and move the simulation there with `hsim_lacks`; `ac_dispatch` takes the presence call at that environment.
- *The full `ld` at every internal call.* With the change, the full form holds at every internal `unify_tD`/`unify_rD` call of W that the standing check samples: at `-preserve -seed 1 -n 20000`, 0 of the 4,644 inputs with a top-level unifier break it at one of their 8,761 internal calls (30 calls have no agreeing ground unifier, the limit noted in 7.8cf). Before the change, 5 inputs broke it, all the fresh-tail case. On the pinned example `fl`, `-calls` reports the full form held at every internal call, and the mutant without the lack breaks it there.
- *The fuzzer.* The `-preserve` run joins the standing check: 0 of the 4,644 inputs with a unifier at `-seed 1 -n 20000` break the full form at an internal call (5 before the change). So do the pinned example `{l^p: {| s}} ~ {m^p: x | s}` (`fl`, with `-calls`: the full form holds at every internal call) and a fourth mutant without the lack, which must break it there. With the lack recorded, the three older mutants unify their own examples, so each mutant also drops the lack, as W was when those fixes were made. The plain `unify_r` returns `None` on the `fl` example both before and after the change (it does not decide presences absent), so the fuzzer has no plain-unifier pin; the corpus differential covers `unify_r` through inference.
- *Checker parity.* `surface_resolved` (`unify/src/unifier.rs`) gives the fresh rest of a surfaced label the old tail's lacks plus that label unconditionally, so it records at least what W now records. No checker change.

*Stage 7.8ch (`GoatInfer.v`, `GoatInferUnify.v`; `lack_pres` skips dead fields, the W change 7.8cf recommended).* `lack_pres_row` records the lack of a cut entry's label on its rest and no longer enters the entry's field; at an entry already `Bool` it skips the field too. Those fields are dead: once the entry is dropped, nothing in them is part of the type. Entering them recorded lacks for the cut entries nested there, sometimes on the variable being bound.
- *The two examples, pinned.* With `l = 0`, `k = 1`, `m = 2`: `{| r}` against `{l^p: {m^q: {| r} | r}, m: Int}` now unifies (`p`, `q` cut, `r = {m: Int}`); before, W recorded that `r` lacks `m` and the binding failed its lack check. `{k^q: {l^p: {l^p: Int | r}} | r}` against `{| r}`, with `r` lacking `k`, still unifies but no longer records that `r` lacks `l`, which the unifier `q` absent, `r = {l: Int}` refutes. Both are pinned in `differential/driver.ml` (`pinned_unify`) and in `differential/rowfuzz` (`dv-inc`, `dv-np`). The full `ld` also enters dead fields and excludes both unifiers, so the fuzzer checks the two under `-ld tail`: W gets `ok_some` on both, and the mutant `m_dv`, the pre-fix `lack_pres`, gets `INCOMPLETE` on the first and `NONPRINCIPAL` on the second.
- *Soundness.* `lack_pres_ind` is the one proof that reads `lack_pres`'s clauses; at a skipped field it uses the rest's hypothesis alone. `cutC` still asks the condition of the entries inside a cut field: a stronger premise than the new `lack_pres` needs, and what `cutC_ld` gives from the full `ldR`, so `lack_pres_good`, `lack_pres_sort`, `lack_pres_keep` and `lack_pres_ld`/`lack_pres_row_ld` keep their statements.
- *Completeness.* Unchanged: under the full `ldR`, with the cut presences absent under `Sg`, `lack_pres` still records nothing (`lack_pres_ld`).
- *Checker parity.* The checker records no lack when it cuts. `row_cuts` (`unify/src/unifier.rs`) and `cut_cycles` (`checker/src/infer.rs`) cut only an entry whose rest already lacks its label (`row_lacks`) and write nothing to the lack table, and `row_cuts` already skips the field of an entry settled absent. So no dead field gains a lack there. No checker change.

*Stage 7.8ci (`GoatCompleteRewriteD.v`, `GoatCompleteArmAD.v`, `GoatCompleteArm2E.v`; slice B item 1: the rewrite package for an absent front at `PkgF`).* `pkg_rewriteAF` is the absent-front twin of `pkg_rewriteUF`, for the rewrite the unifiers run (`rewrite_rowD`). It is built from `pkg_rewriteAD` (which returns only `PkgD`) and adds `PkgE`'s `kres`/`rkres` and the `ldT`/`ldR` of the images, `af`/`afr` of the images, and `DsrtA` of the new environment.
- *The new obligation is `ldR` at the bound tail.* When the rewrite binds the second row's tail `r` to `{l^a: b | c}`, `PkgE` asks `ldR D0 S2 (sR s0 r)`: if `S2` reads `a` absent, then `c` lacks `l` at the environment the rewrite returns. In the lacking-tail case `rewrite_rowD_cases` already gives `rlacksD D0 l R2'`, and `rlacksD_tail_var` moves it to the tail. In the fresh-tail case (`n1 = n + 3`) the raw rewrite gives `c` the kind of `r`, which does not lack `l`; the lack comes from `lack_rest`. The front is read absent, so its `ldR` says `R1'` lacks `l` at `D`; `rkres` of the rewrite carries that to `apR s0 R1'` at the raw environment, so `rewrite_rowD` records the lack on `c`. The proof needs no fact about where `r` occurs.
- *The field clause.* `afr` of the bound tail asks `sat DT k_Eq` of the image of the new field variable. `rewrite_row_specAD` (and `rewrite_row_frontAD`, `pkg_rewriteAD`) now also return `raw l R2 = nil -> apT S2 T' = apT Sg T`: when the second row has no entry for `l`, the extension reads the fresh field variable as the front's field exactly (`supd Sg (ea n) T0` for a closed row, `rewrite_row_var_complete`'s `apT S2 T' = T0` for a tail). With the front's `af`, that is the `sat` the clause needs. `rewrite_row_raw_found` gives `raw l R2 = nil` in both tail cases, since a rewrite that finds the label draws no fresh atom. The clause is also the `teqD` premise `varleafS` needs in slice C.
- *Also exported.* `pkg_rewriteAD` returns `DsrtA D0 S2`, which it already proved.

*Stage 7.8cj (`GoatCompleteProgress.v`, `GoatCompleteRwF.v`, `GoatCompleteAcE.v`, `GoatCompleteFsE.v`; slice B items 2 and 3: the two arms after a rewrite onto a fresh tail with the front read absent).* The rewrite binds the second row's tail `r` to `{l^a: b | c}` (`n1 = n + 3`), and the front `l^p: T` has `sT Sg p = Bool`.
- *`fs_armN`, the field-succeeds arm.* The presence call `p` against `a` is `vv_callF`, at the environment `rewrite_rowD` returns. The field call meets the fresh variable `b` and is `VarLeafS` (a premise, as in `rw_armF`; `varleafS` discharges it): its `teqD` premise is `pkg_rewriteAF`'s new clause, since the second row has no entry for `l`. The rest call is the induction call, at the triple order: `atoms_N` bounds its atoms (the rewrite adds three atoms and removes `r`; the presence and field calls each remove a fresh one), `rsz` is the front's rest's (the front is absent), and `rlen` drops by one (the front entry goes; `rewrite_row_rlen_le` bounds the second row, `rlen_apR_tl` keeps the first row's length under the rewrite and the field call, whose row images are variables, `field_var_rows`).
- *`ac_armN`, the absent-clash arm.* Same shape, with `absent_clash`'s lacks and `bool_sub` after the presence call. The two lacks are composed into the presence call's package (`PkgF_ext`), so the step chain is the rewrite, the presence call with the lacks, `bool_sub` and the rest call. `atoms_AN` bounds the rest call's atoms: the rewrite adds three and removes `r`, the presence call removes `a` or `p`, and `bool_sub` removes the presence it decides absent. The count does not grow even if `b` survives `nfR`, so the bound needs no fact about `nfR` dropping the `l^Bool` entries over `c`. Under the arm's invariants `VarLeafS` makes the field call succeed, so the dispatcher reaches this arm only if that call fails; it is built so the dispatch needs no argument about which branch W took.
- *Shared pieces.* `rw_presA_sim` is the simulation step for the rewrite and the presence call when the front is read absent (`rewrite_ucF`'s fresh case, with `Bool` for `Unit`); both arms use it. `rw_ldafFD` is `rw_ldafF` with the package's environment apart from the raw rewrite's, since `pkg_rewriteAF`'s environment also holds the lack `rewrite_rowD` records; `rw_ldafF` is now its corollary.
- *Still to build for slice B.* Nothing; slice C (the two non-found `Bool` cases through `pkg_rewriteAF`) and slice D (`FsPresOut`) remain.

*Stage 7.8ck (`GoatCompleteFsB.v`, `GoatCompleteArmAD.v`, `GoatCompleteArm2E.v`; slice C: the field-succeeds arm in the two non-found cases with presence `Bool`).* The second row has no entry for `l` and ends in `Empty`, or in a tail `r` that lacks `l`. The rewrite returns the presence `Bool` and a fresh field variable `ea n`; in the tail case it binds `r` to `{l^Bool: ea n | ea (S n)}`. The front `l^p: T` has `sT Sg p = Bool`. `fs_armB` proves both cases at once.
- *The presence call is a bind of `p` to `Bool`* (`pcall_vb`): the step maps `p` to `Bool`, fixes every other atom, and keeps the environment and the supply. Its simulation step is `Ptw_triv`, which covers any step that renames no old atom: each old atom is fixed or is a presence atom decided absent, which `PresImg` allows. The rewrite step goes through `Ptw_triv` as well, with the map reading the fresh field as the front's generator field and, in the tail case, the fresh tail as the rest of `r`'s generator row. The rewritten second row's rest keeps the simulation by `hsim_rm_rest`/`rok_rm_rest`, which are `hsim_rm`/`rok_rm` without the condition that the rewritten entry is present.
- *The field call* meets `ea n` and is `VarLeafS`, as in `fs_armN`. Its `teqD` premise is `pkg_rewriteAF`'s clause `raw l R2 = nil -> apT S2 T' = apT Sg T`.
- *The rest call has strictly fewer atoms than the caller* (`atoms_B`), so it is below the triple by its first component and the arm needs no `rsz` or `rlen` bound. The rewrite adds at most one atom net (`ea n` for a closed row; `ea n` and `ea (S n)` less `r` for a tail), the field call removes `ea n` (`vcall`), and the presence call removes `p`. The arm takes `TRIS`, not `URFLS`, to use that component.
- *`SideOk` is not needed here, and can fail.* `pkg_rewriteAF` takes `SideOk` only to show that the rewrite does not refuse. In the tail case the rows may share their tail: `{l^p: Int, m: Int | r}` against `{m: Int | r}` with `r` lacking `l` passes `rewrite_row`'s guard, since the guard refuses only a shared tail that does not lack `l`, and `SideOk` is false there. `pkg_rewriteAD_of` and `pkg_rewriteAF_of` take the rewrite's success instead; `pkg_rewriteAD` and `pkg_rewriteAF` keep their statements and are corollaries. The arm gets the success from W's own run.
- *Still to build for 7.8ca item (i).* Nothing; slice D (`FsPresOut`, 7.8cl) remains, and then the assembly of `URFS` from the arms.

*Stage 7.8cl (`differential/rowfuzz`; slice D: what proves `FsPresOut`; no proof change).* `FsPresOut` is `fs_agreeF`'s premise that, when the front entry `l^p: T` and the entry the rewrite finds, `l^p: T'`, have the same presence atom `p`, `p` occurs in neither field. 7.8cb proposed to prove it from a W-only invariant: each presence atom governs entries of one label only (*OneLabel*). The row fuzzer now checks this at every internal call of W (`-presnest`).
- *OneLabel holds and is carried by W.* Over 193,307 random inputs that meet it (seeds 1 to 3, 100,000 draws each; 451,823 internal calls), no internal call breaks it.
- *OneLabel does not give `FsPresOut`, and neither does PresNest.* PresNest says no entry's field holds the entry's own presence atom; it is what `FsPresOut` needs at one call, but W does not carry it (about 30 of every 64,000 inputs that meet it break it at an internal call). The minimized counterexample, pinned as `fpo`: `{k: x, l^p: x | s}` against `{k: {l^p: Int | s}, l^p: y | s}`, with `s` lacking `l`. The input meets PresNest, OneLabel, the full `ld`, `HeadClashOnly` and `CutLoops`, and has the unifier `p = Bool`, `x = y = s = {}`, which reads the front absent. W's `k` call binds `x` to `{l^p: Int | s}`, so the rest call is `{l^p: {l^p: Int | s} | s}` against `{l^p: y | s}`: the found case with one presence atom, `p` inside the front's field, and the front still read absent. This is more than a missing premise. The field call `{l^p: Int | s}` against `y` has the same three atoms (`p`, `s`, `y`) as the rest call's rows, and its size under the derivation (an absent field) is not bounded by `rsz` of the rows, so it is not below the triple of 7.8br. The arm needs an invariant that excludes this input.
- *The invariant that does: FieldClass.* Every entry that one presence atom governs has the same field, up to `teqD` at the call's environment. The `fpo` input breaks it: `p` governs the fields `x`, `Int` and `y`. Over 175,375 random inputs that meet FieldClass and OneLabel (seeds 1 to 3), no internal call breaks FieldClass, and no internal row call breaks `FsPresOut`, even syntactically. FieldClass gives `FsPresOut` without the derivation: an entry `l^p: X` inside `T` would need `X` equal to `T` up to `teqD` while `X` is a strict subterm of `T` behind an entry whose presence is a variable, which `nfT` keeps. The proof needs a size that `teqD` preserves and that counts such entries.
- *Why W should carry it.* A presence atom is born with one entry (`rewrite_row`'s fresh entry `l^p0: a0`, or one entry of a spread). W joins two presence atoms only in the field-succeeds arm (the presence call), and the field call right after it makes the two fields equal at the new environment (`unify_tD_sound`). The tail case's field call binds the fresh field to the front's. Every other step either keeps both fields' equality under substitution or decides the atom absent (`bool_sub`, `absent_forced`, a cut), which removes it as a governing atom. The equality must hold over W's whole state, not only a call's inputs, since a join moves every entry of both atoms, frame entries included. So FieldClass is carried like `Pos`: as a premise of `TRIS`/`URFLS` over the inputs, with a step condition that moves it across a call on every frame type, and established in S5 at the sources (the spread and `rewrite_row`), where the corpus's C1 (7.8br item 11) already found no `p = q` field call with `p` in a field.
- *Decision.* `FsPresOut` stays a tracked premise of `fs_agreeF`. It is discharged by FieldClass, carried through W as above. OneLabel is not needed for it. The fuzzer keeps three standing checks: OneLabel and FieldClass at every internal call (`-presnest -onelabel`, `-presnest -onelabel -fieldclass`, which also requires no `FsPresOut` failure), and `fpo`, which must still break `FsPresOut` with the front read absent (`-pinned -fpo`), so that the check that finds no failures is known to be able to find one.

*Ruled (architect, 2026-12-07): FieldClass is carried.* FieldClass becomes a premise of `TRIS`/`URFLS` over the call's inputs, with a step condition that moves it across a call on every frame type, as `Pos` is carried. It is owed to S5 alongside (H1) and (H4s): S5 establishes it at the spread and at `rewrite_row`. It is in the tracked list below.

*Stage 7.8cm (`GoatCompleteClash.v`; 7.8ca item (ii): the re-choice and the clash leaf).* The clash case of the found label is the one place the field-succeeds arm re-chooses. This stage builds the pieces 7.8ca named, at the forms below.

- *`ReOk DT AO D Sg Sg'`.* `Sg'` agrees with `Sg` on every atom outside `AO` and on every row atom; at an atom of `AO` it agrees with `Sg` or both read the atom as a scalar (`Int`, `Float`, `Bool`, `Unit` or `String`); and `KR D DT Sg'` holds. 7.8ca asked for `sat DT k_Eq` of each changed value; a scalar meets every `k_Eq` check, so the scalar clause gives it. `ReOk_refl`, `ReOk_trans`, `ReOk_mono` (a larger set) and `ReOk_upd` (one atom moved to a scalar its sort admits) build it; `ReOk_DsrtA` moves `DsrtA` across it (a scalar is not a record), so `DsrtA` is not part of it.
- *`Cov`, settled.* `PkgD`'s `Cov Sg S2` reads only the atoms of the images, and a scalar has none. So under `ReOk`, `Bnd P Q Sg` holds exactly when `Bnd P Q Sg'` does (`ReOk_Bnd`), and `Cov` passes through a re-choice in either direction. This is why `ReOk` asks the scalar clause of both the old and the new value: the pull below needs `Bnd` of the re-chosen `Sg1'` to give `Bnd` of `Sg`.
- *`AoStep DT AO AO1 Sg n s S2`.* It is what a caller's step `s` (at `Sg`, extended by `S2`) owes a later re-choice on `AO1`. `AO` holds only old atoms. Each old atom is re-chosen itself (in `AO`, read by `Sg` as a scalar) or has an image under `s` that is `Ao` for `AO1` at `S2` (the atoms of `AO1` sit only below entries `S2` reads absent with lacking rests). Each row atom's image is `AoR`. No atom of `AO1` sits at a presence position of an image (`NoPres`, `tok` with the presence test `p ∉ AO1`). 7.8ca's one-set `AoStep AO s` could not state the last two clauses, which the pull needs: `psA`, `ldT` and `af` at the re-choice read the presences of the images.
- *`PkgF_pull`.* `KR D DT Sg`, `PkgF DT D Sg n s D1 n1 S2`, `AoStep DT AO AO1 Sg n s S2` and `ReOk DT AO1 D1 S2 S2'` give `ReOk DT AO D Sg Sg1'` and `PkgF DT D Sg1' n s D1 n1 S2'`, where `Sg1' = pull_sub AO Sg s S2'` reads `x` as `apT S2' (sT s x)` when `x ∈ AO` and `Sg` reads `x` as a scalar, and as `Sg` elsewhere. The re-chosen value is a scalar: `Sg x` is a scalar, so `sT s x` is that scalar or a variable that `S2` reads as it (`img_scalar`), and `S2'` reads that variable as `S2` does or as a scalar. The factorization outside the re-chosen atoms is `ao_teqD`. `psA`, `ldT` and `af` at `S2'` come from `S2` by `psA_re`, `ld_re` and `af_re`: the presences are unchanged (`NoPres`), and a field read absent still meets `k_Eq` because `sat_re` replaces atoms by scalars only, and `pf` keeps a group's spine literal (`spn`), so no re-chosen atom sits where a spine needs `Unit`. `KR D DT Sg'` at a re-chosen atom is `kres D D1 (sT s)` composed with `KR D1 DT S2'` (`sat_ap_mut`).
- *`clash_leafF`, the leaf.* Its inputs are two fields `X1`, `X2`, each a scalar or a variable (`ScalSh`); values `V1`, `V2` that are scalars with `teqD DT (apT Sg Xi) Vi`; every variable of the two in `AO`; W's call succeeding at some fuel; and `SimT` of the two at the map in hand. It concludes `ReOk DT AO D Sg Sg'`, the call `Stable`, `PkgF` at `Sg'` and `Ptw` at `Sg'`. The heads of `V1` and `V2` may differ (the clash, `true` against `1`) or agree. `rechoose_leaf` picks `Sg'` by W's case: a variable against a scalar moves the variable to the scalar, and its sort admits it because W's bind checked it (`bind_scal_sat`, from `bind_propD_sound`); two variables move the coarser to the finer one's value (`sat_finer`), or both to `Float` when W meets them there (every sort admits `Float`); two scalars must be equal, or W fails. Then `scal_callF` (`pres_callF` for every scalar) runs the call at `Sg'`, and `stable_unique` identifies its result with W's. `SimT` moves to `Sg'` unchanged, since `hsim` of a scalar or a variable does not read the substitution.
- *Not built here.* The leaf takes the field call's two inputs as `ScalSh`; the dispatch derives that from `FsW`'s values with `img_scalar` at the presence call's extension. `AoStep` is a premise of the pull, not a conclusion of a step: the caller that passes `AO1` to its recursive call proves it, at the `TRISA` threading (7.8ca item (iii)). A twin of `PkgF_pull` for `Ptw` (moving `hsim` from `S2` to `S2'`, which reads only presences) is also owed there.

*Stage 7.8cn (`differential/rowfuzz`; slice 2 of 7.8cl's ruling, checked before it is built; no proof change).* FieldClass does not give `FsPresOut` when the presence atom sits in a dead field. FieldClass compares fields up to `teqD`, and `teqD` drops an entry whose presence is the literal `Bool` and whose rest lacks its label. So a field can hold an entry of its own presence atom inside such a dropped entry, and still equal that entry's field up to `teqD`. The size argument 7.8cl relied on (an entry of `p` inside the field of another entry of `p` would make a type equal to its own proper subterm) holds only along live paths.

- *Pinned as `fcd`*, with `l = 0` and `m = 2`: `{l^p: {m^Bool: {l^p: {}}}}` against `{l^p: {}}`. The front's field normalizes to `{}` once its `m^Bool` entry is dropped (its rest is empty, so it lacks `m`), and the other two fields of `p` are `{}`, so FieldClass holds. The rewrite finds `l^p` in the second row, so this is the found case with one presence atom, and `p` occurs in the front's field. `p = Bool` reads the front absent and meets the full `ld`. The check `-pinned -fpo -only fcd` must give `fpo_absent_fc`: `FsPresOut` fails with the front read absent, and the input meets FieldClass. The field call's inputs hold the same atom as the rows (`p`), and its size under the derivation is not bounded by `rsz` of the rows (the field is absent), so it is not below the triple.
- *What the standing check already shows.* PresNest (no entry's field holds the entry's own presence atom, dead fields included) is `FsPresOut` itself at one call. 7.8cl found W does not carry it alone. Carried together with FieldClass it holds: in the `-presnest -onelabel -fieldclass` run (seed 1, 20,000 draws) no internal call breaks it, against 7 inputs without FieldClass.
- *Proposed, for the architect.* Carry PresNest beside FieldClass, as a second `TRIS`/`URFLS` premise with its own step condition, both owed to S5. `FsPresOut` then follows from PresNest at the call directly, with no size argument, and FieldClass is the fact that makes PresNest survive W's joins. The alternatives are a W change (run the field call on `nfT` of both fields, so dead entries are gone and the size argument holds) or counting only live atoms in the measure's first component (every `Prog` lemma of 7.8bs would move to `ftv_live`). Slice 2 waits on this choice.

*Ruled (architect, 2026-12-07), on 7.8cn: the W change, not PresNest.* Run the field call of the absent and field-succeeds path on `nfT` of both fields, so that a presence atom hidden in a dead entry is gone before the call; build it only after the prototype is fuzzed, checker parity is confirmed, and `FsPresOut` is shown to follow from FieldClass without PresNest. Fall back to PresNest if any of the three fails.

*Stage 7.8co (`GoatInfer.v` and the proofs that read the field call; `differential/rowfuzz`; the W change ruled on 7.8cn).* After the presence call, `unify_rD` now runs the field call on `nfT D1` of both fields, where `D1` is the environment the presence call returns. `nfT` drops each entry whose presence is the literal `Bool` and whose rest lacks its label, so the call no longer sees a presence atom that sits only inside such an entry. The plain `unify_r` is unchanged: the lockstep theorems (`UT`/`UR`) run on fragment types, where `nfT` is the identity (`ps_nf`).
- *The three checks, before it was built.*
  - (a) *Fuzzer.* On a prototype of the extracted OCaml, `fcd` passes: with the front read absent, `p` is in neither field as the field call receives it. The pinned examples, the mutant self-test, the random run under the full `ld` (seed 1, 20,000 inputs) and the `-preserve` run are unchanged. More seeds were also clean: `-ld full` at seeds 21 and 32 (60,000 inputs each) and `-preserve` at the same seeds (30,000 each) report no `UNSOUND`, `INCOMPLETE` or `NONPRINCIPAL`, and no internal call where the full `ld` breaks. With FieldClass and OneLabel on the input, `-presnest -onelabel -fieldclass` at seeds 2 and 3 (100,000 draws each, about 58,500 inputs meeting the premises per seed) finds no internal row call where `FsPresOut` fails. The corpus differential stays at 0 mismatches over 50,363 programs, and the loop differential at 0 over 30,801.
  - (b) *Checker parity.* The checker drops a `Maybe` entry whose presence resolves `ABSENT` wherever it resolves or peels a row (`resolve_spine`, `resolved_row` and `peel` in `unify/src/unifier.rs`), with no lack test. So when it unifies two fields it already compares them with their dead entries removed. W's top-level `unify_tD` already normalized a record's rows on entry (`nfR`); the change moves that normalization to the whole field, nested entries included. No checker change.
  - (c) *`FsPresOut` from FieldClass, without PresNest.* `fc_out` (`GoatCompleteFsE.v`) proves it. Suppose the front `l^p: T` has class `C p` (so `teqD De T (C p)`), and `p` is in `nfT D1 T`. `Pos` puts `p` only at presence positions. The full `ld` at `D1` makes `nfT D1` drop every entry whose presence is the literal `Bool`, so the entry `k^p: X` that holds `p` sits on a path of entries that `tsz` counts. That gives `tsz X < tsz T` (`fc_live`). FieldClass gives `teqD De X (C p)`, and `teqD` keeps `tsz` (`teqD_tsz`), so `tsz X = tsz (C p) = tsz T`, a contradiction. OneLabel is not needed: FieldClass speaks of every entry of `p`, whatever its label. The found entry's field `T'` is read the same way, through `fc_found`, which takes FieldClass of the second row to the entry the rewrite finds. The field call is then strictly below the measure: its atoms are among the rows', less `p`.
- *Soundness.* `unify_tD_sound` reads the call's `teqD` on normal forms back to the fields with `teq_via_nfD`, the type twin of `req_via_nfD`.
- *The proofs that read the field call.* The monotonicity in fuel (`GoatCompleteFuel.v`) reads `absent_clash` on normal forms (`absent_clash_tD_none_nf`; `clash` only looks at heads, which `nfT` keeps). Progress reads the call's atoms through `IT_nf`, `vcall_nf`, `sound_t_nf` and `unify_atoms_progress_nf` (the atoms of a normal form are among the type's). The completeness arms take the call through `tris_fnf` and `vl_fnf`, which move every premise of `TRIS` and `VarLeafS` to the normal forms (`nf_pairT`, the type twin of `nf_pair`, and `SimT_nf`). The closed and lockstep fragments use `nf_cp` and `ps_nf`. The examples in `GoatCompleteSide.v` reduce `nfT` of a variable.
- *`fs_agreeF` takes FieldClass in place of `FsPresOut`.* Its premise `Hout` is gone. It takes `FcR De C` of both rows, for any environment `De` and class map `C`, and derives `FsPresOut` on the normal forms inside (`fc_out`, `fc_found`).
- *The fuzzer.* `fs_site` now reads the fields as W's field call receives them (`fs_field_view`, which `instr.py` defines as `nfT` at the call's environment). `fcd` is pinned as passing (`fpo_held_fc`). A mutant `m_fcd`, the field call on the raw fields, must still give `fpo_absent_fc`, so that the check is known to be able to fail. `fpo` still gives `fpo_absent`: it breaks FieldClass, which excludes it.
- *FieldClass is not yet threaded through `TRIS`/`URFLS`.* `FcT`/`FcR` are defined as a per-type predicate over a class map `C`, the way `Pos` is a per-type predicate over `PA`. Threading it is the next slice. One fact that slice must handle, found while building this one: between the presence call and the field call, FieldClass fails over W's whole state, since the join `p := q` puts entries of class `T` and of class `T'` under one atom before the field call makes the two classes equal. So the step condition must hold of the composite (presence call, then field call), not of the presence call alone. The field call's own inputs still meet FieldClass for the joined atom. The front's field holds no live entry of `p`, and the found field holds none of `q` (by `fc_out`). The front's field cannot hold a live entry of `q` while the found field holds one of `p`, because then `tsz T > tsz T' > tsz T`.

*Stage 7.8cp (`GoatCompleteURFS.v`, `GoatCompleteAcE.v`; 7.8ca item (iv): the row call assembled from the arms).* `URFS` is the first theorem that covers every arm of `unify_rD`. It takes `TRIS v m k` and concludes, at the map in hand, for a row call whose atoms number at most `v`, whose `rsz` is at most `m` and whose two rows have at most `k` entries. It follows W's own case split.
- *The variable leaves.* A row variable against a row is `row_var_bind` (`var_leafF`); a variable against itself returns `sid`. `row_var_bind`'s cut routes take three premises the equation does not give, bundled as `RvOk`: `rgokR` (carried for S5 since 7.8bo), the kind's lacks that `rcut_sim` needs (open since 7.8bk), and the spine premise (tracked below).
- *`Empty`.* Against `Empty` W returns `sid`. Against a row with a plain field it fails, which `reqD` rules out (`rsz` differs). Against an optional entry W swaps the rows, at the same triple, so `URFS` calls the front dispatch (`front_armF`) on the swapped call directly instead of the induction hypothesis: `nuR` is symmetric (`nuR_comm`), `rsz` is equal on both sides by `reqD_rsz`, and the found-case premises are vacuous because `Empty` has no entry to find.
- *The front dispatch.* A plain field or a presence the derivation reads `Unit` is `rw_armF`. A presence that is syntactically `Bool` is `peel_armF`. A presence variable read `Bool` goes by the rewrite (`absvar_armF`): no rewrite is `forced_armF`; a rewrite that ends in `Empty` or in a tail that lacks the label is `fs_armB`; a rewrite onto a fresh tail is `fs_armN`; a rewrite that finds the label is `found_armF`. `rewrite_row_raw_nil` tells the found case from the others: a rewrite that does not find the label draws a fresh atom.
- *`ac_armN` is not needed.* After a rewrite onto a fresh tail the field call meets a fresh variable, which `VarLeafS` shows succeeds, so W never takes the absent-clash branch there.
- *The found case.* `FsWAt` gives the two fields' values `V1`, `V2` with `teqD DT V1 V2 \/ head_clash V1 V2`. When they agree, `fs_agreeF` takes it, with FieldClass of both rows. When they clash, both values are scalars, so each field the call receives is that scalar or a variable (`img_scalar` through the presence call's `PkgF`, and the normal form keeps it, `nfT_img_scalar`), and the call is a leaf whose answer does not depend on fuel (`leaf_fuel`). If it fails, `ac_dispatch` shows `absent_clash` decides the presence absent and `ac_armF` concludes. If it succeeds, the result is the premise `ClashLeafAt`.
- *`ac_dispatch` restated.* It was unused, and still read the field call on the raw fields from before 7.8co. It now takes the failed call on normal forms and only the clash case: the agree case goes to `fs_agreeF` before it, so `Hre` is gone.
- *The internal premises of `URFS`, each about the one call.* `RowVarAt` (`RvOk` at whichever side is a variable), `FsWAt` (the agree-or-clash values at the found rewrite: (H4s) with `HeadClashOnly`, as 7.8ca's `FsW` without its `AO` half), `ClashLeafAt` (the found case's result when the values clash and W's field call succeeds), and `FcR De Cl` of both rows. `ClashLeafAt` is there because that result holds only at a re-chosen typing `Sg'` (`ReOk`, `clash_leafF`), and `TRIS` does not conclude at one yet; the `TRISA` threading discharges it. Statement A's named hypotheses are unchanged: `CutLoops` (here as `Hcut`, which `varleafS` and `row_var_bind` read) and `HeadClashOnly`.
- *What the induction still needs from here.* Per-call premises become invariants only when the induction carries them across calls: FieldClass with its step condition over the composite of the presence and field calls (7.8co), (H4s) as `FsWAt` at every found rewrite, and the `RvOk` facts at every bind of a row variable. `TRIS` itself is not yet assembled from `URFS` and the type cases.

*Stage 7.8cq (`GoatCompleteTrisA.v`, `GoatCompleteRechoose.v`; 7.8ca item (iii), slice 1: the induction hypothesis with the re-choice set, and the tools the threading uses).* The threading of 7.8ca item (iii) lands in slices. This one states the hypothesis, shows it gives the old one, and builds the pieces every arm will use. No arm changes yet, and `URFS` still takes `ClashLeafAt`.
- *`TRISA v m k` and `URFLSA v m k`.* They are `TRIS` and `URFLS` at a finite set `AO` of atoms the caller allows to be re-chosen. Three premises are new: every atom of `AO` is old, none is a presence atom of the map (`~ PA x`), and each sits in the two inputs only below entries read absent (`Ao`/`AoR`). The conclusion is `exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\ Stable … /\ PkgF DT D Sg' n s D' n' S2 /\ Ptw … n Sg' s D' S2`. 7.8ca also put `AoStep AO s` in the conclusion; 7.8cm made `AoStep` a premise of the pull that the caller proves about its own step, so the conclusion does not carry it.
- *`TRISA_TRIS`.* At `AO = empty` a re-choice reads every atom as `Sg` does (`ReOk_empty`), and `PkgF` and `Ptw` read their base substitution only atom by atom (`PkgF_base`, `Ptw_base`). So `TRISA` gives `TRIS`, and the arms proved at `TRIS` keep their proofs while they are threaded one at a time.
- *`Ptw_pull`, the twin of `PkgF_pull` for the simulation.* `hsim` reads a substitution only through `Prov`, at a presence atom (`hsim_re`), and `AoStep`'s `NoPres` keeps the later set off presence positions. `PresImg` reads the base at an old presence atom and the extension at its image, so the pull also needs `AO` and the later set `AO1` to miss the presence sets before and after the step. `Pos_NoPres` derives `NoPres` from `Pos` once `AO1` misses the presence set.
- *`pull_step`.* An arm's prefix step (`PkgF`, `Ptw`, `AoStep`), then a recursive call that concludes at a re-choice on `AO1` of the step's extension, gives the arm's conclusion at a re-choice on `AO` of its own substitution: `PkgF_pull`, `Ptw_pull`, `PkgF_comp`, `Ptw_comp`.
- *`Ao_ap`.* A step whose images of the atoms outside `AO` avoid `AO` keeps `Ao` from `Sg` to the extension: an atom of `AO` sits only in fields read absent, and the factorization keeps those entries read absent (`teqD_is_abs`, `reqD_rlacksD`). The image of an atom of `AO` is unconstrained, since it lands only in such fields.
- *Found: `AoStep`'s row clause, as built in 7.8cm, could never hold at the clash leaf.* It asks `AoR DT AO1 S2 (sR s q)` of every old atom `q`, and `AoR` asked `q ∉ AO1` of a row variable. A step leaves the row image of almost every atom alone (`sR s q = row_Var q`), and type and row atoms share one name space, so the clause made `AO1` miss every old atom. The clash leaf re-chooses old field atoms, so `PkgF_pull` could not pull its re-choice back through the presence call. A re-choice never moves a row atom (`ReOk` keeps all of `sR`), so `AoR` now asks nothing of a row variable, and `ReAgree` agrees on every row atom. `ao_teqD` and `PkgF_pull` keep their statements.
- *Next, slice 2: discharge `ClashLeafAt`.* `URFS` takes `TRISA` and concludes at a re-choice. `FsWAt` regains 7.8ca's `AO` half: in the clash case the two fields' atoms are in `AO`. The clash case with a successful field call becomes `clash_leafF` at the presence call's extension `S3`, which re-chooses to `S3'`, then the rest call through `URFLSA` at `AO2`, the atoms of `AO` that `S3'` reads as scalars, pulled back through the leaf and then through the presence call with `pull_step`. The filter is what makes `AoStep` hold: of an old atom `x` the step leaves alone it asks `x ∈ AO` with a scalar reading, or `x ∉ AO1`. The leaf's own set is likewise the atoms of `AO` that `Sg` reads as scalars, which holds the field atoms, since their values are scalars. `Ao_ap` moves `AoR` of the rests across the presence call (it touches only presence atoms, which miss `AO`) and across the leaf. Then the other arms, one slice each, pass a set to their recursive calls and pull back with `pull_step`.

*Stage 7.8cr (`GoatCompleteClashArm.v`, `GoatCompleteTrisA.v`, `GoatCompleteURFS.v`; 7.8cq slice 2: `ClashLeafAt` discharged).* `URFS` now takes `TRISA` and a re-choice set `AO` (old atoms, none a presence atom, `AoR` of both rows) and concludes at a re-choice of `Sg` on `AO` (`RConcl`). Every arm but one concludes at `Sg` itself and is lifted by `ReOk_refl` (`RConcl_of0`); the arms proved at `TRIS` reach it through `TRISA_TRIS`. `Print Assumptions URFS` is closed.
- *`FsWAt`'s `AO` half.* In the clash case the atoms of the two fields `T`, `T'` lie in `AO`. Nothing else changed in `FsWAt`.
- *`clash_armF`, the clash with a successful field call.* Built from a copy of the tail of `fs_agreeF`. The field atoms are not presence atoms, so the presence call fixes them and the field call is on `T`, `T'` themselves. The leaf is `clash_leafF` at the presence call's extension `S3`, on `AOl`, the atoms of `AO` that `Sg` reads as scalars, which holds the field atoms. The rests' facts move from `S3` to the re-choice `S3'` with `psA_re`, `ld_re`, `af_re`, `ao_teqD` and `hsim_re`; `NoPres` of the rests comes from `Pos_NoPres`. The rest call goes through `TRISA` at `AO2`, then `pull_step` pulls its re-choice back through the leaf (`AoStep AOl AO2`), `ReOk_trans` joins it to the leaf's own re-choice, and `pull_step` pulls the composite back through the presence call (`AoStep AO AOl`; the presence call moves only presence atoms, which miss `AO`). `PkgF_ext` and the new `Ptw_ext` reassociate the composite substitution.
- *Found: `AO2` must leave out the atoms the leaf moves.* The plan said `AO2` is the atoms of `AO` that `S3'` reads as scalars. `TRISA` asks `~ PA2 x` of every `x` in `AO2`, where `PA2` is the leaf's presence set after the step, which `clash_leafF` returns as an existential. For an atom the leaf leaves alone, `Ptw`'s first clause gives `Pos PA2 (typ_Var x)`, which is `~ PA2 x`; for an atom the leaf binds, nothing does. So `AO2` is the atoms of `AOl` that `S3'` reads as scalars and that the leaf fixes (`fixb`). A bound atom is then outside `AO2` while its image (another field atom) may be inside, so `Ao_ap` now takes two sets: it carries `Ao` at `AO` to `Ao` at a smaller `AO'`, asking only that the images of the old atoms outside `AO` avoid `AO'`. Its row clause asks `AoR` of each row image instead of disjointness, since a row image `row_Var q` shares its name space with the type atoms. The alternative was to restate the leaf lemmas so that the presence set only shrinks (`PA2 ⊆ PA`, true of every leaf case); it would have touched `vv_callF`, `pkg_bind_propE_X` and `scal_callF`.
- *New transport lemmas (`GoatCompleteTrisA.v`).* `Ao_re` (a re-choice keeps `Ao` where no atom of the set is a presence; it needs `pf`/`psA` so that a presence is `Unit`, `Bool` or a variable), `Ao_nf` (the normal form keeps `Ao`), `Ao_rw` (a rewrite that finds its label keeps `AoR` of the rest), `Ptw_ext`, `scomp_assocT`/`scomp_assocR`.
- *Next.* The other arms, one slice each, pass a set to their recursive calls and pull back with `pull_step`, as 7.8cq planned; with that, `URFS` assembles `TRISA` at the next triple. Leaving the bound atoms out of `AO2` costs nothing later: the step replaces them in the rests, so no later call sees them.

*Stage 7.8cs (`GoatCompleteThread.v`, `GoatCompleteURFS.v`; 7.8cr "Next", slice 1: the set a step passes on, and the three arms whose only recursive call is the rest call).* The peel arm, the forced-absent arm and the absent-clash arm now pass a re-choice set to their rest call through `URFLSA` and pull its re-choice back with `pull_step`. `URFS` reaches them as `peel_armA`, `forced_armA` and `ac_armA`, with no `RConcl_of0`.
- *`AOk AO B s A Q`, the set a step passes on.* For a step `s` at base `B` whose inputs have atoms `A` (types) and `Q` (rows), it is the atoms `z` of `AO` that `B` reads as scalars, that `s` leaves alone, and that occur in no image `s x` of an input atom `x` unless `AO` re-chooses `x` itself (`x ∈ AO`, read as a scalar), and in no row image `s q`. It is a finite filter, so the re-choice can still be defined by cases without classical logic.
- *`AOk_step`.* From the step's `PkgF`, `Ptw` and `Base` (the atoms outside `A`, `Q` are fixed), it gives what `pull_step` and `Ao_ap` ask: `AoStep AO (AOk …)`, the new set old and off the presence set after the step (an unmoved atom keeps `Pos` through `Ptw`), images of atoms outside `AO` that avoid it, and `AoR` of every row image. An atom of `AO` read as a scalar has a scalar or variable image (`img_scalar`), so it is never at a presence position. `AOk_keep` states the converse: every atom of `AO` that meets the conditions is in the set, so the set is the largest that `AoStep` allows, not merely a safe one.
- *Why the image condition.* A step may join an atom `x` outside `AO` to an atom `z` of `AO` (the field call binds `x := z`). Then `z` occurs live in the rests through `x`'s image, and `AoStep` would need `Ao` of `typ_Var z` at the later set, which fails. Leaving `z` out is right: from then on it is live.
- *The three arms.* The peel arm's step moves nothing (`AOk_sid`: the set is the atoms of `AO` read as scalars). The forced arm's step is the lack and `p := Bool`, with `A`, `Q` the atoms of the two rows (`Prog_bs`). The absent-clash arm's step is the lacks, the presence call and `p' := Bool`, the composite whose `Prog` the measure already used. Each moves `Ao` of the rests to the new set with `Ao_ap`, `Ao_rw` (the found entry removed) and `Ao_nf`.
- *Next.* The arms with a field call before the rest call (`rw_armF`, `fs_armB`, `fs_armN`, `fs_agreeF`): the field call goes through `TRISA`'s type half at `AO`, which re-chooses; the rest call takes `AOk` of the field call's step at the re-chosen base; the re-choices compose with `pull_step` and `ReOk_trans`, as in `clash_armF`. Then `URFS` has no `RConcl_of0` left but the leaves, which make no recursive call.

*Stage 7.8ct (`GoatCompleteThreadF.v`, `GoatCompleteURFS.v`; 7.8cs "Next", slice 4a: the present arm).* The present arm passes a re-choice set to its field call and to its rest call. `URFS` reaches it as `rw_armA`, with no `RConcl_of0`; `rw_armF` stays for the arms not yet threaded.
- *The prefix.* The rewrite and the presence call form one step `scomp sp s0` from `Sg` to `S3`. Its `Base` over the atoms of the two rows is `Base_comp_eq` of the rewrite's (`Prog_sid` when it finds the label, `Base_sbR` when it extends a tail) and the presence call's (`unify_atoms_progress` on the rewrite's images). The set passed on is `AOf := AOk AO Sg (scomp sp s0) A Q`, and `AOk_step` gives what `Ao_ap` and `pull_step` ask.
- *`Ao_rw_gen`, the rewrite's outputs.* For any later step `s`, `AoR` of `apR s (apR s0 R)` gives `AoR` of `apR s R'` and, when the found presence is not read absent, `Ao` of `apT s T'`. It covers both cases at once: a found entry (`s0 = sid`) and a fresh tail (`s0` binds the tail to the new entry, which the rest drops). The rows' facts come from `Ao_ap` on the input row `R2` at `S3` with `s := sp`, so no separate lemma relates `R2'` to `apR s0 R2`. The non-absence premise is `rewrite_ucF`'s `apT S2 P' = typ_Unit`, carried to `S3` with `pkg_facD_T` and `teqD_is_abs`. It replaces the draft `Ao_rw_fld`, which covered only the found case at `sid`.
- *The field call.* Found: `trisA_fnf`, `TRISA`'s type half on normal forms, at `AOf`; it re-chooses `S3` to `Sg3`. Fresh tail: the variable leaf `vl_fnf`, which moves nothing, lifted with `ReOk_refl`.
- *`rest_afterA`, the rest call after a re-choosing field call.* Given the field call's `ReOk AOf D1 S3 Sg3`, `PkgF`, `Ptw` and `Base` (from `unify_atoms_progress_nf`), it moves the rests' facts from `S3` to `Sg3` (`psA_re`, `ld_re`, `af_re`, `ao_teqD`, `Ao_re`, `hsim_re`; `NoPres` by `Pos_NoPres`), makes the rest call through `URFLSA` at `AOk AOf Sg3 s1 …`, pulls it back through the field call with `pull_step` and joins with `ReOk_trans`. The measure premise is the arm's own (`atoms_F`/`atoms_N`, and `rsz` of the rest). The remaining arms reuse it.
- *Next, slice 4b.* `fs_agreeF`, `fs_armB` and `fs_armN` the same way, each with its own prefix, then `rest_afterA`.

*Stage 7.8cu (`GoatCompleteThreadB.v`, `GoatCompleteThreadF.v`, `GoatCompleteURFS.v`; 7.8ct "Next", slice 4b, first half: the absent-field arms).* The two arms whose rewrite gives the entry a fresh field variable pass a re-choice set to their rest call. `URFS` reaches them as `fs_armBA` and `fs_armNA`, with no `RConcl_of0`. The two arms move from `GoatCompleteFsB.v` and `GoatCompleteFsE.v` into the new file, because they now use `AOk_step` and `rest_afterA`, which come later in the build; their helpers (`pcall_vb`, `atoms_B`, `Ptw_triv`, `hsim_rm_rest`, `atoms_N`) stay where they were.
- *The prefix.* The rewrite and the presence call form one step `scomp sp s0`, as in `rw_armA`. Its `Base` over the atoms of the two rows is `Base_comp_eq` of the rewrite's and the presence call's (`unify_atoms_progress` on the rewrite's images). When the second row ends in `Empty`, the rewrite is `sid` but allocates one fresh atom (`n1 = S n`), so its `Base` is `Prog_sid`'s raised by the new `Base_up` (a `Base` to `n'` is one to any `n'' >= n'`). When it extends a tail, the rewrite's `Base` is `Base_sbR`. The presence call meets `Bool` in `fs_armBA` and the fresh presence `ea n` in `fs_armNA`; `ea n` lies in the rewrite's images by `Base_sbR`.
- *The field call* is the variable leaf `vl_fnf` in both arms, which moves nothing, so the set reaches `rest_afterA` through `ReOk_refl`. `AoR` of the rests comes from `Ao_ap` on `R1'` and, for `R2'`, from `Ao_rw_gen` with `s := sp`.
- *`rest_afterA` now takes `TRISA` and a `Below3` premise* in place of `URFLSA` and the pair (atoms at most `v`; `rsz` below `m`, or equal with fewer entries). `fs_armBA`'s rest call is below the triple by its atoms alone (`atoms_B`), with `rsz` unbounded, which the old pair could not state. `rw_armA` builds its premise with `Below3_le_lt`, `fs_armNA` with `Below3_le`.
- *Next, slice 4b, second half.* `fs_agreeF` the same way. After it, `RConcl_of0` is left only at `URFS`'s two leaves (`Done`, `Bind`), which re-choose nothing.

*Stage 7.8cv (`GoatCompleteThreadB.v`, `GoatCompleteFsE.v`, `GoatCompleteURFS.v`; 7.8cu "Next", slice 4b, second half: the agree arm).* The found case whose two fields the derivation reads alike passes a re-choice set to its field call and its rest call. `URFS` reaches it as `fs_agreeA`, which replaces `fs_agreeF` and moves to `GoatCompleteThreadB.v`; its helpers (`nuT_prog_lt`, `not_RenInj_eq`, `fc_out`, `fc_found`) stay in `GoatCompleteFsE.v`. `RConcl_of0` is now used only at `URFS`'s two leaves, `Done` and `Bind`, which make no recursive call. `Print Assumptions URFS` is closed.
- *The prefix.* The rewrite finds the label, so its substitution is `sid` at `D`; it records that `R2'` lacks `l` (`lack_pkg`, from `D` to `Dz`), and the presence call `vv_callF` joins `p` and `q` at `Dz`. The two form one step from `D` that reads atom by atom as `sp` (`PkgF_comp` and `Ptw_comp`, then `PkgF_ext` and `Ptw_ext`). Its `Base` over the rows' atoms is the presence call's `Prog` (`unify_atoms_progress`), which the measure already used. The set passed on is `AOf := AOk AO Sg sp A Q`.
- *Found: the field call cannot take `AOf` itself.* `trisA_fnf` asks `Ao` of both fields at the set. The front is read absent, so `AoR` of the first row says nothing of its field `T`, and an atom of `AO` may sit live in `T` or `T'`. `AOk` keeps such an atom: the presence call leaves it alone, and the image condition allows it, since its own image is itself and it is in `AO`. So the field call and the rest call run at `AOg := AOfld DT S3 AOf (apT sp T) (apT sp T')`, the atoms of `AOf` that sit in both fields only below entries `S3` reads absent. `aobT`/`aobR` are `Ao` at one atom as a boolean test, so the set is a finite filter like `AOk`, and `aob_Ao` gives `Ao` at the whole set from the test at each atom. Filtering by liveness rather than by occurrence keeps the atoms that sit below absent entries inside the fields, which a clash inside the field call may need to re-choose. The rests' `AoR` moves from `AOf` to `AOg` with `Ao_mono`, and `pull_step` takes `AoStep AO AOg` from `AoStep AO AOf` with the new `AoStep_mono`: a smaller later set asks less of each image (`Ao_mono`, and `NoPres` through `tok_ap` at `sid`).
- *The rest call* is `rest_afterA` at `AOg`, with the arm's own `Below3`: below `v` by its atoms, or at `v` with the presence and field calls renaming the rows' atoms (`nuR_prog_ren`), which keeps their lengths (`rlen_apR_ren`) while the found entries leave the rows; `rsz` of the rest is the front row's, which the front's absence keeps.
- *Next: `TRISA`'s row half from `URFS`.* Assemble `TRISA` at the next triple from `URFS` and the type cases. `FsWAt`, `RowVarAt` and FieldClass (`FcR`) become premises of `TRISA` with step conditions (ruled internal, owed to S5); FieldClass's step condition covers the presence call and the field call together (7.8co).

*Stage 7.8cw (design, and checks in `differential/rowfuzz`; no proof change: the forms of `URFS`'s three per-call premises as `TRISA` carries them).* `URFS` still takes `FcR De Cl` of both rows, `RowVarAt` and `FsWAt`, each about the one call. The architect ruled (7.8cv "Next") that they become premises of `TRISA` with step conditions, internal and owed to S5. This stage picks each form and tests it on W's internal calls before any of it is proved. The fuzzer's new mode `-steps` runs W on random inputs that have a top-level witness meeting the full filter (the full `ld`, the aligned-pair `HeadClashOnly` and `FsW` filters, the `CutLoops` proxy) and two more filters given below, logs every internal call with its fresh-atom counter so the call can be rerun alone, and checks each form at every call.
- *Results.* Seed 1 at 50,000 draws: 11,200 inputs with a top-level witness, 20,083 internal calls. FcStep held at all 19,356 calls that meet FieldClass and that W answers (2,156 of them end with a class that two sources feed). ScalAO held at all 20,043 calls with an agreeing witness (73 with an absent scalar field that holds an atom). The spine premise held at all 7,812 variable leaves; `Hk` failed at 1,502 of them. FsWAt held at all 16 found sites where a witness reads the front absent. Seeds 2, 3, 5, 7, 11 and 13 at 200,000 draws each: 266,543 inputs with a top-level witness, 475,360 internal calls; FcStep held at all 458,457 calls it applies to (52,318 with a class fed twice), ScalAO at all 474,236 (16,601 with an absent scalar field that holds an atom), the spine premise at all 186,429 variable leaves, `Hk` failed at 35,036 of them, and FsWAt held at all 374 found sites where a witness reads the front absent. The CI run (`run.sh`) is seed 1 at 20,000 draws.
- *FieldClass: the premise and its step condition.* Both halves of `TRISA` take a class map `C` and FieldClass of both inputs at the call's environment: `FcT D C T1 /\ FcT D C T2` (rows: `FcR`). The step condition is a new conjunct of the conclusion, about W's answer alone, so a re-choice does not touch it: `FcStep PA n D C s D'`, which says there is a `C'` with (i) `teqD D' (apT s (C a)) (C' b)` for every old presence atom `a` (`PA a`) that `s` maps to `typ_Var b`, (ii) `FcR D' C' (sR s q)` for every old row atom `q`, and (iii) `FcT D' C' (sT s x)` for every old atom `x` outside `PA`. With `teqD_ap` (W's answer respects the kinds, `rkres`), any frame type with FieldClass at `C` and `D` has its image with FieldClass at `C'` and `D'`. Clause (i) is restricted to `PA` because a type atom's class is junk: a field call that binds `x := y` must not equate `C x` and `C y`.
- *How an arm re-establishes it.* The presence call alone breaks FieldClass over W's state (7.8co), so no arm asks it of that call. The field call gets `C1`, which is `C` read through the presence call at every atom but the joined one, and at the joined one takes whichever of the two classes is live in the fields (by `fc_out` and the sizes argument of 7.8co, at most one is). The field call's `FcStep` gives `C2`; the joined atom's two classes meet there because the field call makes the two fields equal at `D2` (soundness) while each equals its class. The rest call takes `C2` and its own `FcStep` composes. A rewrite onto a fresh tail adds an entry `l^e: f` with both atoms fresh: `C'` sends `e` to `f`'s image.
- *The fuzzer's FcStep.* At a call whose inputs meet FieldClass (`field_class_ok` at the call's `d`), rerun W on the call and gather, for each variable `b`, the images `apT s (C a)` of the classes of the input atoms that `s` maps to `b`, and the fields of every entry of `b` in the images of the inputs and of their variables; all must agree at `d'` (`canon_at`). Pinned `fcs`, `{l^p: Int | r} ~ {l^q: x | s}`, holds on W; the mutant `m_fcs`, whose field call returns `sid`, breaks it, so the check is known to be able to fail.
- *RowVarAt, the spine premise: derived, not carried.* `rocc_ex_row r R = true -> spine_lacks D r R` holds at every variable leaf the fuzzer reaches, and it follows at the leaf from `reqD (sR Sg r) (apR Sg R)` and `ldR`: an occurrence of `r` in a field read present makes `Sg R` larger than `Sg r` (`reqD_rsz`), so `r` is the tail of `R`'s spine; every spine entry is then read absent, and `ld` says the rest, whose tail is `r`, lacks the entry's label at `D`. It leaves `RvOk` as a lemma at the leaf.
- *RowVarAt, the kind's lacks (`Hk`): refuted.* `Hk` asks that every label `r`'s kind lacks, `R` lacks syntactically, before the cut. Pinned `hk`, `{l^p: {m: Int} | r} ~ r` with `r` lacking `l`, meets every premise (witness `p = Bool`, `r = {}`), and W cuts `p` and succeeds, but `R` has an `l` entry with a variable presence, so `Hk` fails; 19% of the variable leaves the fuzzer reaches are like it. 7.8br (5) saw this and planned `HkD` in its place (every `l` entry of `R` is read absent), which needs no carrying: it follows at the leaf from `reqD` and `KR`, through `reqD_rlacksD`.
- *Found: with `HkD`, `row_var_bind`'s conclusion at `Sg` fails.* Pinned `hkd`: `r ~ {l^z: {k^p: {| r}} | t}`, `r` and `t` lacking `l`. W cuts `z` (the entry `r` lacks) and `p` (on the path to `r`, inside `z`'s field), and succeeds. A witness meeting `ld` and `HeadClashOnly` reads `p` present, and `CutLoops` does not force `p` absent: the path from `r` back to itself runs through a label `r` lacks, so it closes no generator loop (`hsimR` of `row_Var r` relates no field at a lacked label). `PkgF` asks `Sg` to factor through `s` atom by atom, and `Sg p = Unit` does not factor through `s p = Bool`. `p` sits only below an entry read absent, so a re-choice would settle it, but `AO` excludes presence atoms (`~ PA x`), and `hsim` and `Ptw_pull` read `Sg` at presence atoms. The repair is internal and changes neither statement A nor W. Two forms: (A) admit to the re-choice set the presence atoms that sit only below entries read absent, with `hsim` not reading `Sg` below an entry the derivation reads absent (7.8br (5)'s plan for `rcut_sim`); (B) let `PkgF` skip the atoms that sit only below entries read absent. (A) is chosen: 7.8br (5) already needs `hsim` restated that way, and the re-choice machinery (`ReOk`, `pull_step`, `AOk`) is built; (B) would reopen every `PkgF` lemma.
- *RowVarAt, `rgokR`: carried, not tested here.* `TRISA` takes `forall r, rgokT r T1 /\ rgokT r T2` (rows: `rgokR`), and its conclusion adds the same of the images `sT s x` and `sR s q` of old atoms. `rgokR` speaks only of tag groups and `mu` types, which the row fuzzer does not generate, so this form is untested; its transfer through a substitution needs `rocc_g` to compose through an image, which must be checked (a group-generating fuzzer, or the corpus differential) before it is proved.
- *FsWAt: not carried as it stands.* It is about the one found pair, and the rest call's found pair is another, so it cannot be its own step condition. It splits as 7.8ca (4) planned. The agree-or-clash half comes from (H4s) at both entries, carried as a per-entry predicate on the inputs beside `hsim` (an entry read absent has a field that reads as the value of a live held triple of its field generator), and `HeadClashOnly`, through the common generator `gfld GR l` of the front and the found entry. The `AO` half becomes ScalAO: every atom of the field of an entry read absent whose value is a scalar is in `AO`. Its step condition is the `AOk`/`AOg` filter already threaded: an atom those keep is read as a scalar, left alone by the step, and joined to no live atom. The fuzzer checks ScalAO with "dead" (outside every field read absent, and not a presence atom) in place of `AO`. Open, as in 7.8ca (4): (H4s) across the clash leaf's re-choice needs the re-chosen atoms to sit only in entries of the clash's class (`κ`).
- *The fuzzer's FsWAt, and the class proxy.* At a found rewrite (front `l^p`, the rewrite finds `l^q` and draws no fresh atom), among up to eight witnesses of the call that agree with the top-level one on the variables still free and read `p` absent, one must give fields that agree, or clash at a scalar head with their atoms dead. The first runs found two sites where the fields neither agree nor clash, e.g. `{k: {l^p: Int} | r} ~ {k: {| r}, l^p: {l^Unit: Int | r}}`: both entries have presence `p` and fields `Int` and `{l: Int}`, which `HeadClashOnly` excludes, but the fuzzer's aligned-pair filter misses them because W lines them up only after binding `r`. The top-level filter now also asks `HeadClashOnly` of every two entries of the inputs whose presences W's answer maps to one variable or that share a presence atom (`hco_joined`), a closer model of the program's equality, and ScalAO.
- *Slices after this one.* (1) FieldClass: the premise and `FcStep` through `TRISA`/`URFLSA`, every arm and leaf; `URFS` drops `FcR De Cl`. (2) The spine premise proved at the leaf; `RvOk` loses it. (3) `HkD` with presence atoms below absent entries in the re-choice set, form (A). (4) FsWAt as (H4s) and ScalAO. (5) `rgokR`, after its transfer is checked.

*Stage 7.8cx (proof, `GoatCompleteFcStep.v`; slice (1) of 7.8cw, first part: `FcStep` and its algebra, not yet threaded).* The step condition is defined as 7.8cw fixes it, with the witness map made explicit: `FcStepW PA n C s D' C'` is clauses (i)–(iii) at `C'`, and `FcStep` is its existential. The arms need the witness, because the class map a later call takes is the earlier call's `C'`. Two internal choices are recorded here. The environment argument of 7.8cw's `FcStep PA n D C s D'` is dropped: no clause reads it. The core form `FcStepO Ot Or` replaces `old n` by a predicate on type atoms and one on row atoms, so a lemma can ask the clauses only of the atoms of one type; `FcStepW` is `FcStepO (old n) (old n)`.
- *Proved.* `FcT_apO`/`FcT_ap`: FieldClass of a frame type (`Pos PA`, atoms in the predicates) carries through a step with `FcStepO` and `rkres` of its rows. `FcStepW_id`; `FcStepW_comp` and `FcStepW_comp_Ptw`, which composes two packaged steps from the first step's `Ptw` (presence images stay presence atoms, other images stay off presence positions) and the second's `PkgF` (`rkres`). `FcT_mono` (a larger environment) and `FcT_nf` (the normal form at the same environment).
- *The presence call and the field call (7.8cw "How an arm re-establishes it"), proved.* `JoinAt sp p q z` is the shape of the presence call on two presence variables: it sends both to `z`, one of them, and fixes every other atom and every row atom. Such a step commutes with the normal form (`nf_ren`, through `rlacksD_ren` and `is_abs_ren`). `fc_join`: if the two fields have FieldClass at `C` and equal `C p` and `C q`, then there is a class `K`, the image of `C p` or of `C q`, at which both normalised field-call inputs have FieldClass under `joinC sp C z K` (`K` at `z`, the image of `C` elsewhere). The class taken is `C q`'s when `q` is live in `p`'s field and `C p`'s otherwise; `fc_live`'s sizes rule out `q` live in `p`'s field together with `p` live in `q`'s. `fc_join_meet`: after the field call, its soundness (the two inputs equal under its step) makes the images of `C p` and `C q` equal. `FcStepW_join`: from the field call's `FcStepW` at `joinC sp C z K`, the composite `s2 ∘ sp` has `FcStepW` at the original `C`, although `sp` alone does not keep FieldClass.
- *Next (rest of slice 1).* The leaves' `FcStep`: the type-variable bind (with `FcT_apO` over the bound type's atoms, which the occurs check keeps apart from the bound atom), the row-variable bind and its cuts, and the rewrite's fresh tail (`e` sent to `f`'s image). Then `TRISA`/`URFLSA` take `FcT D C` of both inputs and conclude `FcStep`, every arm composes with `FcStepW_comp_Ptw` and, in the found case, `FcStepW_join`, and `URFS` drops `FcR De Cl`.

*Stage 7.8cy (proof, `GoatCompleteFcLeaf.v`; slice (1) of 7.8cw, second part: `FcStep` at the leaves, not yet threaded).* No leaf renames a presence atom to another variable. A leaf binds one variable, renames field atoms to fresh atoms or `Float` (`push_sort`), renames row atoms to fresh row atoms (`push_sort_r`, the tail rename of `bind_row_core`), and sends presence atoms to `Bool` (`bool_sub`, the cuts). So the class map after a leaf is the old one read through the step, `fun b => apT s (C b)`, and nothing needs choosing. `FcLeaf PA C s D'` says this: an old presence atom that `s` sends to a variable is sent to itself, and every image of a non-presence type atom and of a row atom has FieldClass at the image map; `FcLeaf_W` gives `FcStepW` from it. The presence call is not a leaf of this kind (it joins two presence atoms), which is why 7.8cx handles it with `FcStepW_join`.
- *Proved.* `fc_img`: FieldClass carries through such a step to the image map. `fc_bindT`/`fc_bindR`: when the bound atom's image is the step's image of the bound type (the occurs check keeps the atom out of that type), the step is a leaf; the bound type's FieldClass is the only input FieldClass a leaf reads. `FcLeaf_comp` composes a prefix step (`bool_sub`, a row renaming) with a leaf; `fc_bool0`/`fc_bool` carry FieldClass through `bool_sub` to a larger environment and its normal form. The leaves: `fc_bind_prop0`, `fc_bind_prop`, `fc_bind_prop_nf`, `fc_bind_propD` (the type-variable bind, each premise one `bind_propD_sound` already takes plus `old n a`, `~ PA a`, `pf T`, `Pos PA T`, `FcT D C T`); `fc_bind_row_fin`, `fc_bind_row_core`, `fc_bind_row0`, `fc_bind_row`, `fc_bind_row_nf`, `fc_bind_rowD` (the row-variable bind, its cuts and spreads, with `prf R`, `PosR PA R`, `FcR D C R`); `fc_vv` (the variable-variable leaf, `sbT a b` and `meet_float`); `fc_rewrite_row` (the rewrite: `sid` when it finds the label or the row is closed, and onto a fresh tail `l^p: a` the class map sends `p` to `a`, any environment).
- *The row-variable bind's form.* 7.8cy states it as the type bind's: `FcLeaf` at the image map. It needs no fuzzer check of its own: it is the type form, the fuzzer's `FcStep` check already runs at every row-variable leaf (7.8cw "Results"), and the proof shows the form holds at every call, not only where its premises do.
- *Next (rest of slice 1).* `TRISA`/`URFLSA` take `FcT D C` of both inputs and conclude `FcStep`; every arm composes with `FcStepW_comp_Ptw` and, in the found case, `FcStepW_join`; the leaves use the lemmas above; `URFS` drops `FcR De Cl`.

*Stage 7.8cz (proof, `GoatCompleteFcArm.v` and the arm files; slice (1) of 7.8cw, done: FieldClass threaded through `TRISA`).* Both halves of `TRISA` and `URFLSA` take a class map `Cf` and FieldClass of both inputs at the call's environment (`FcT D Cf`/`FcR D Cf`), and conclude `FcStep PA n Cf s D'`; `RConcl` concludes it too. `URFS` no longer takes the per-call `FcR De Cl` of an arbitrary environment: its FieldClass premises are `TRISA`'s, at `D`. `TRISA_TRIS` is gone: `TRIS` has no FieldClass premise, so `TRISA` no longer specialises to it, and nothing used it. `Print Assumptions URFS` is closed.
- *How each arm concludes it.* A prefix that only sends presence atoms to constants is a leaf (`FcLeaf`): the lack (`sid`), `p := Bool` (`forced_armA`), the join followed by `p' := Bool` (`ac_armA`, `fc_flat_leaf`), a rewrite onto a tail whose fresh presence the presence call sends to `Unit` or `Bool` (`fc_flat_leaf`, `fc_flat_leaf2`). A presence call that joins two old presence variables goes through `fc_join_arm` (`fs_agreeA`, `clash_armF`, `rw_armA` found): `fc_join` picks the joined class, the field call runs at `joinC`, and its soundness makes the two classes meet (`fc_join_meet`), after which `FcStepO_join` gives the composite at the original map. A join of the front's presence with the fresh presence of a rewrite onto a fresh tail goes through `fc_join_fresh` (`fs_armNA`, `rw_armA` fresh): the rewrite's class map sends the fresh presence to the fresh field, and the join is stated over the atoms the rewrite's images use (`FcStepO` with `old n` plus the three fresh atoms), so no clause asks about an atom the presence set says nothing of. The field call is `TRISA`'s type half (`trisA_fnf`, which now takes FieldClass of the normalised inputs) or a leaf (`fc_vleaf`, `fc_scal_leaf`, both `FcLeaf`). `rest_afterA` takes the field call's `FcStepW` and FieldClass of the rests after it, and hands back the composite's `FcStepW` with the rest step's `rkres`, which the join arms need to push the meet through the rest. FieldClass of a rewrite's rest comes from `fc_rw_rest` (found) and `fc_rw_gen` (through any later step). The variable leaf is `fc_bind_rowD`; the `sid` answers are `FcStepW_id`.
- *Internal choices.* `FcStepO_comp` generalises `FcStepW_comp` to a second step stated over any atom predicates the first step's images satisfy; `FcStepW_seq` composes two packaged calls when the second's base is a re-choice (only `rkres` of the second is read). `rewrite_row_raw_nil` moved from `GoatCompleteURFS.v` to `GoatCompleteFcArm.v`, which the arms read before `URFS`.
- *Next.* Slices (2)–(5) of 7.8cw: the spine premise proved at the leaf; `HkD` with form (A); `FsWAt` as (H4s) and ScalAO; `rgokR` after its transfer is checked.

*Stage 7.8da (proof, `GoatCompleteSpine.v`; slice (2) of 7.8cw: the spine premise proved at the leaf).* `RvOk` no longer carries `rocc_ex_row r R = true -> spine_lacks D r R`; `var_leafF` proves it from the leaf's equation `reqD (sR Sg r) (apR Sg R)`, `ldR`, `prf` and `psAr` (`spine_of_req`). `Print Assumptions URFS` is closed.
- *How.* `rocc_spine`: an occurrence that `rocc_ex_row` counts is either on the spine or under an entry the derivation reads present (`pos`). The second makes `Sg R` larger than `Sg r` (`pos_size`), which `reqD_rsz` refutes. On the spine, an entry read present also gives `pos` (through the tail), and an entry read absent gets its label lacked by `r`'s kind from `ld` (the rest lacks it, and a spine's rest lacks a label only if `r`'s kind does: `spine_rlacks`).
- *Found: inside a tag group the form is false, and W refuses.* `rocc_ex` counts any free occurrence inside a group's arguments (the row cut does not enter groups, 7.8bk), but the size argument needs one that no optional entry hides. On `r ~ {l: G({k^p: {| r}} -> Unit)}`, with no lacks, the extracted W returns `None` (checked by running it), and `p := Bool`, `r := {l: G({} -> Unit)}` unifies: the normal form drops the absent entry inside the group, so both sides are `{l: G({} -> Unit)}`. `prf`, `psAr`, `ld`, `rgokR` (whose `rocc_g` counts the entry with a presence variable) and `CutLoops` (`p` is on the loop and read absent) all hold. So the spine premise is not derivable from the leaf's equation alone, and this input, if a program reaches it, is a W incompleteness: the type-variable cut was moved into groups in 7.8bk to match the checker, and the row cut was not.
- *Internal choice: the group residue is carried, beside `rgokR`.* `rgexR r R` (new, `GoatCompleteSpine.v`) says that every tag group that `rocc_ex_row` reaches and whose arguments hold `r` holds it at a position `rocc_ex` counts, that is, behind no entry whose presence is a variable or `Bool`. It is Sg-free, so a re-choice does not touch it, and it says nothing of groups behind an entry the cut takes away. `RvOk` is `rgokR /\ Hk /\ rgexR`. Like `rgokR`, it speaks only of tag groups, which the row fuzzer does not generate, so it is untested; slice (5) tests `rgokR` and `rgexR` together. If a program reaches a state that breaks `rgexR`, the fix is in W (the row cut enters groups, as 7.8bk did for types), and the owner decides it.
- *Next.* Slice (3): `HkD` with form (A).

*Stage 7.8db (checks in `differential/rowfuzz`; no proof change: the check before slice (3) of 7.8cw).* Form (A) needs, at every variable leaf, that each presence atom W cuts is read `Bool` by the derivation or sits only below entries the derivation reads absent, where the leaf can re-choose it to `Bool`. `-steps` now checks this at every leaf, row and type, that cuts. It reruns the leaf alone, takes as cuts the input presence atoms W's answer sends to `Bool`, and asks it of up to eight witnesses of the call that meet the full `ld` and agree with the top-level witness on its type and row atoms. Presence atoms are left free, because the top-level CutLoops proxy (`cutloops_ok`, every presence W cuts is read absent) would settle the question in advance. CutLoops is taken instead in the form the restated simulation can still use (`loop_cuts`): a presence of an entry whose field holds the bound variable, reached through entries the witness reads present, and for a row leaf at an outermost label the variable's kind does not lack, is read `Bool`. Only calls that meet FieldClass are checked; without it a cut atom can govern a live entry whose field does not hold the variable (10 such hits on four seeds before the filter, for example `x ~ {l^q: Int, l^p: {m^q: x | r}}`). The new flag `-loopcut` puts the same loop form in place of `cutloops_ok` in the top-level filter.
- *Results.* Seeds 2, 3, 5, 7, 11 and 13 at 200,000 draws each, with the top-level proxy as before: 20,536 row leaves and 2,403 type leaves cut and have a witness; at 34 row and 36 type leaves some witness reads a cut present and the cut sits only below absent entries; no cut is read present at a live position. With `-loopcut`: 75 row and 68 type leaves need the re-choice, and again no cut is read present at a live position. The claim holds.
- *Found: the re-choice breaks the full `ld`.* With `-loopcut`, at 41 of the 75 row leaves and 32 of the 68 type leaves, the witness with the re-chosen cuts fails the full `ld`. Pinned `hkd2`: `r ~ {l^z: {k^p: {| r} | s} | t}`, `r` and `t` lacking `l`, `s` lacking nothing. `ldR` enters the field of an entry read absent (`GoatCompletePkgE.v`), so it asks that the `k` entry, once read absent, have a rest that lacks `k`, and `s` does not. Under the old proxy these inputs have no top-level witness, which is why the earlier runs never showed them. A random internal example: the type leaf `a16 ~ {l^p: {m: a13, m^a15: a13, l^a15: a16 | a17}}` with `p` read absent cuts `a15`, whose `m` entry's rest ends in `a17`, which does not lack `m`. So form (A) as 7.8cw states it does not close: the bind leaves (`pkg_bind_propE2`, `pkg_bind_rowE3`, `pkg_bind_rowE2E`) take `ldT`/`ldR` at the substitution they conclude at, and that substitution is the re-choice. The type leaf needs the re-choice too: under the restated simulation `cut_sim` loses `Prov` below an entry read absent, exactly as `rcut_sim` does.
- *Options, all internal (statement A, W and the checker unchanged).* (i) Restate `ldT`/`ldR` not to enter the field of an entry read absent (the fuzzer's new `Live` form; `-preserve -loopcut`, seed 1 at 20,000 draws, finds it held at every internal call, as is the full form there). Then a re-chosen cut below an absent entry is out of `ld`'s reach. It touches every use of `ld` (about 280, in about 30 files). (ii) Keep `ld`, and give the bind leaves the cut premise "read `Bool`, or only below entries read absent" at `Sg`, proving their steps at `Sg` and moving to the re-choice only in the conclusion. `PkgE` asks `ldT D' S2` of the images of the old atoms, so this works only if the re-chosen atoms' entries never reach an image; the pinned `hkd3` (two fields holding `hkd2`'s row) shows W normalizes them away before the next call, but no lemma says so. (iii) Form (B) of 7.8cw: `PkgF` skips atoms that sit only below entries read absent; it meets the same `ldT D' S2` question as (ii).
- *Next.* Slice (3) waits on the choice among (i)–(iii).

*Stage 7.8dc (`GoatInfer.v`, `GoatCompleteSpine.v`; W moves to the checker's row cut through a tag group, the row twin of 7.8bk).* A probe reached the input 7.8da found, from a real program, so `rgexR` is not a residue to carry but a W incompleteness, and the architect ruled that W moves (the checker's walks already read a group as its arguments, 7.8bk).

- *The program.* `f = program(s, y, z) do {x0, ...rest} = s; {a: {...y, k: rest}, b: {...z, j: rest}, c: {...z, j: {m: [y]}}} done; f`. The checker types it; it meets `CutLoops`. W sends the unowned held equations to `dis` and unifies `{| r}` with `{m: List({k^p: {| r} | r3})}`; `bind_row_nf`'s `cut_vars` misses `p` because `rocc_pres` stops at the group, and W refuses. The driver hid it: the checker's type has a recursive type over an open row, so the line is mode `K`, and a `K` refusal is counted, not failed.
- *The W change.* `rocc_any` and `rocc_pres` enter a group's arguments (`typ_Grp _ A` reads `A`), as `occ_any` and `occ_pres` have since 7.8bk. `rocc_any` no longer counts an occurrence behind an absent entry inside a group, and `rocc_pres` now collects the presences inside one.
- *Soundness and the lemmas that read them.* `rocc_pres_ftv_mut` (`GoatInferUnify.v`), `rocc_any_ren_mut`/`rocc_pres_ren_mut` (`GoatCompleteOccRen.v`; `ren_other_r` is gone, `ren_other` serves), `rocc_pres_tok` (`GoatLoopsBindPtw.v`) and `rocc_pres_sim` (`GoatLoopsSim.v`, through `st_grp` as `occ_pres_sim` does) gain a group case. `rgokT`'s group clause becomes `rgokT r A`, as `gok`'s did in 7.8bk, so `rocc_any_g` follows the walk into the group.
- *`rgexR` is gone.* `rocc_ex` enters groups too (`GoatCompleteBindN.v`; `nf_norow` reads the group's arguments by induction instead of refusing any occurrence there). Every clause of `rgexR` was then `True`, so it is deleted: `rocc_ex_po`, `rocc_spine` and `spine_of_req` no longer take it, and `RvOk` is `rgokR /\ Hk`.
- *The differential.* The program is in `core_corpus.rs` `HANDWRITTEN`; W now accepts it with the checker's type, and the line is compared, not refused. The variants that call `f` are left out: they trip a separate loop-differential mismatch (#992). `make differential`: 50,364 programs compared, 0 mismatches; 12 recursive-type programs refused, all marked `K` and all methods on `self` (none a group program); the loop differential: 30,802 accepted programs agree (42 with a cycle cut), 0 mismatches. The driver still counts a `K` refusal rather than failing on it, because those 12 remain; a regression on this program would show as a thirteenth refused line, which the driver prints but does not fail on.

0 admits, no axioms.

*Stage 7.8dd (checks in `differential/rowfuzz`; no proof change: the form of `ld` that slice (3) of 7.8cw carries).* The architect ruled for 7.8db's option (i): restate `ldT`/`ldR` so that a re-chosen cut is out of their reach. The ruled form was the fuzzer's `Live`, which does not enter the field of an entry read absent. Fuzzing refutes it; the form carried instead is `full_oa`, with one named obligation, `BoolLacks`. Statement A, W and the checker are unchanged. The labels are `l = 0`, `k = 1`, `m = 2`.

- *The fuzzer now takes the premise form from `-ld` everywhere.* Before this stage only the top-level filter read it; `-preserve`, `-steps`, `-calls` and HkD's re-choice test used the full form. `-fieldclass` and `-onelabel` also filter random, `-preserve` and `-steps` inputs, since FieldClass is a premise `TRISA` carries. SpineNoBool of the second row stays a top-level premise beside every form that keeps the full form's check at live entries.
- *`Live` is too weak as a premise.* W refuses inputs that have a `Live` witness and meet FieldClass and SpineNoBool: 7 inputs in 140,000 (seeds 1, 2, 3, 5, 7, 11 and 13 at 20,000 each). Pinned as `lv`: `x ~ {l^q: {l^Bool: x | s}}`, no lacks, with the unifier `q = Bool`, `x = s = {}`. W cuts nothing and fails the occurs check. The full form excludes the unifier, because the inner `l^Bool` entry's rest `s` does not lack `l`. W's cut route and `nfT` read inside the field of an entry the derivation reads absent, and a literal `Bool` entry there whose rest does not lack its label stops the cut: 7.8cf's class (a), one level down. So any form adequate as a premise constrains literal `Bool` entries inside dead fields.
- *W does not keep `Live`.* With `Live` and FieldClass at the top, `Live` breaks at an internal call in 3 of 4,262 inputs (seed 1). W unifies the field of an entry it drops against a fresh variable (the call `{m^Unit: Int, k^q: Int | s} ~ a12`), so a dead field becomes a call's input.
- *`live_b` is dropped too.* `live_b` is `Live` that, inside a dead field, still asks the lack of every literal `Bool` entry. It is clean at the top level, but W breaks it at an internal call on `{k^p: {m^Unit: Int, k^q: Int | s}} ~ {l^q: Int}` (seed 7), an input that meets FieldClass but not OneLabel; OneLabel is not carried (7.8cl), and adding it would add a premise.
- *The form carried: `full_oa`.* The full `ld`, except at an entry whose presence is a variable in the re-choice set `O`: the presence atoms that occur only in fields of entries the derivation reads absent, fixed at the top-level input and its witness (`OaT`, 7.8aw). `O` is a parameter, not recomputed per call: a field call can bring a dead field to the top of a call (`{l^p: {l^q: {l: Int, m: y | r}, m^Unit: y | r}, k: {| r}} ~ {k: {} | r}`, seed 13, reaches `{l^q: …, l^a12: a13 | a14} ~ a13`), and recomputing `O` there breaks the form at 1 input in 21,460. A re-choice changes only atoms of `O`, so it keeps `full_oa` by definition, and the bind leaves' conclusions (`pkg_bind_propE2`, `pkg_bind_rowE3`, `pkg_bind_rowE2E`) stand at the re-chosen substitution. `full_oa` also admits the unifiers `dv-inc` and `dv-np` need (7.8cg), which the full form excluded; they are now checked under it, and the mutant `m_dv` fails both.
- *The named obligation, `BoolLacks`.* `BoolLacksT D T`: every entry `l^Bool: F` of `T` with rest `R'`, at any depth, the fields of entries read absent included, has `rlacksD D l R'`. It reads no witness. Lemma shape (`boollacks_calls`): if the two inputs of a top-level `unify_tD` call meet `BoolLacksT D` and FieldClass, then the two inputs of every internal call of `unify_tD` and `unify_rD` meet `BoolLacksT` at that call's environment. `full_oa` at the top gives `BoolLacksT`, since it skips only variable presences. It is what `full_oa` needs after a re-choice: W's cut substitutes `Bool` for a re-chosen atom, which `full_oa` then no longer skips, and `BoolLacks` gives the lack there. This is the claim 7.8db's options (ii) and (iii) rested on ("W normalizes such entries away"), stated syntactically; all three options needed it, so it no longer separates them. It is proved in Coq as part of the `full_oa` refactor, not after. The expected route: W normalizes every recursive call's inputs (`nfT`/`nfR`), `lack_pres` records the lack for each cut entry outside a dead field, and a cut entry inside one is dropped with the dead entry that holds it, whose rest lacks its label.
- *Results* (`full_oa`, FieldClass required, seeds 1, 2, 3, 5, 7, 11 and 13 at 100,000 draws each). Top level: no `INCOMPLETE`, `NONPRINCIPAL` or `UNSOUND` (about 27,000 `ok_some` per seed). `-preserve`, with and without `-loopcut`: over 148,495 inputs with a top-level witness and 246,858 internal calls, `full_oa` and `BoolLacks` never break. `-steps -loopcut`: 12,107 row leaves and 1,382 type leaves cut and have a witness; at 32 row and 35 type leaves a witness reads a cut present below absent entries, and the re-choice keeps `full_oa` at every one, now a real check, since `O` is fixed at the top and a re-chosen atom need not be in it. HkD, FcStep, ScalAO and the spine premise never break. `-presnest -onelabel -fieldclass`: no break of PresNest, OneLabel or FieldClass and no `FsPresOut` failure over about 58,500 inputs and 128,000 internal calls per seed.
- *Not a W bug.* `-ld full` without FieldClass reports `INCOMPLETE` on seed 5 for `{k^p: {k^q: {l: Int}}} ~ {k^q: {k^p: {}}}`. The input breaks FieldClass (`p` governs the fields `{k^q: {l: Int}}` and `{}`), so it is outside the premises; `run.sh`'s unfiltered top-level run uses seed 1 and does not meet it.
- *`run.sh`.* New step: `lv` under `Live` (`INCOMPLETE`) and `full_oa` (`nold`); `dv-inc`, `dv-np` under `full_oa`, with `m_dv` failing both; the top-level run, `-preserve` (which checks `BoolLacks` and fails on a break under `full_oa`), `-preserve -loopcut` and `-steps -loopcut` under `full_oa` with FieldClass at seed 1, 20,000 draws; `hkd` and `hkd2` re-chosen and `hkd3` held under `full_oa`.
- *Next.* Restate `ldT`/`ldR` as `full_oa` with the parameter `O` in closed PRs (a new definition with a bridge lemma from the full form, then the consumers), with `boollacks_calls`; then form (A) on top.

*Stage 7.8de (`GoatCompleteLdO.v`, new; checks in `differential/rowfuzz`; no consumer changes yet).* The definitions 7.8dd asks for, and two checks that bear on how the induction can carry them. Statement A, W and the checker are unchanged.

- *The definitions.* `ldoT D S O`/`ldoR` is `ldT`/`ldR` less the entries whose presence is a variable in `O` (`oskip O P`). `blT D`/`blR D` is BoolLacks: every entry whose presence is literally `Bool`, at any depth, has a rest that `D` says lacks its label. The lemmas: `ldT_ldoT` (the full form gives `ldoT` at every `O`), `ldoT_ldT` (at `O = {}` it gives the full form back), `ldoT_mono` (a larger `O` gives a weaker form), `ldoT_blT` (`ldoT` gives BoolLacks, since a literal `Bool` is never skipped) and `ldoT_rechoose` (a substitution that reads absent no presence outside `O` that the old one reads present keeps `ldoT`). 0 admits, no axioms.
- *Found: `O` cannot be a free parameter of the induction.* With every presence atom in `O`, `ldoT` is BoolLacks alone, and W is incomplete under it. Pinned `oa`: `{l^p: Int | r} ~ {| r}`, no lacks, with the unifier `p = Bool`, `r = {}`; W cannot cut `p`, because `D` does not say `r` lacks `l`, and fails the occurs check. The full form excludes the unifier, and so does `full_oa` with `O` computed at the top level, since `p` is live there. The new flag `-oa_all` skips every presence atom; with it, seed 5 at 20,000 draws gives 218 `INCOMPLETE` and 1 `NONPRINCIPAL` (none without it). So `TRISA` cannot take `ldoT D Sg O` for any `O`: it needs a premise that ties `O` to the call. 7.8dd rules out the obvious one, that `O`'s atoms occur at the call only in fields of entries read absent, because a field call brings such a field to the top and recomputing `O` there breaks the form (1 input in 21,460).
- *Found: W binds an atom of `O` to a live presence.* Pinned `ol`: `{l^v: {k^p: Int | s}, m: {k^q: Int | t}} ~ {l^v: {k^q: Int | t}, m: {k^q: Int | t}}`, `t` lacking `k`. A witness reads `v` absent, so `p` is in `O`; W answers `p := q`, `s := t := a12`. `full_oa` holds at every internal call (`-calls`, `ld_held`), but only because `s` is unified with `t` after `p` is bound. So the pull-back `ldT_ap` does not lift to `ldoT` with BoolLacks alone: at an atom of `O` whose image is a variable outside `O` that the witness reads absent, no fact local to the step gives the lack. The random generator does not reach this: over seeds 1, 2, 3, 5, 7, 11 and 13 at 20,000 to 60,000 draws, W's final substitution sends every atom of `O` to itself or to `Bool` (an uncommitted probe).
- *Why the fields of absent entries are free at the top.* `nfR` drops an absent entry whose rest lacks its label, field and all. Under the full form at the entry that holds them, the witness's choice of `O`'s atoms does not change `teqD` of the inputs; W unifies those fields anyway, which is what `ol` shows.
- *`run.sh`.* New step: `oa` under `-oa_all` (`INCOMPLETE`) and under `full_oa` (`nold`); `ol` under `full_oa` (`ok_some`) and at its internal calls (`ld_held`).
- *Next.* The induction's premise on `O` is a design choice the consumers' migration needs first; 7.8df fuzzes two candidates.

*Stage 7.8df (checks in `differential/rowfuzz`; no proof change: the premise on `O`).* The architect asked for two candidates side by side. (a): every re-choice of `O`'s atoms, each to `Unit` or `Bool`, keeps `Sg` a unifier of the call; `ldoT` is carried at the images of the old atoms in `PkgE`, as `ldT` is now. (a′): (a), with `ldoT` carried only at the inputs of each call. Neither survives, for a reason that is not about the re-choice: once W binds an atom of `O` to a live atom, `full_oa` itself breaks at the next call's input. Statement A, W and the checker are unchanged.

- *New flags.* `-rechoose` adds (a) to the `full_oa` premise, at the top level and at every internal call that `-preserve` checks; the re-choices are enumerated, since `O` has at most four atoms. `-oa_rand` takes as `O` a random set of presence atoms, drawn per input, so (a) is tested at sets other than the top-level re-choice set. `-olgen` generates `{l^v: F1, k: F2 | t} ~ {l^q: F2, k: F2 | t}` (or `F1`, `F2` swapped), where `F1` is `F2` with its presence atom and row variables renamed, or an independent row: with `v` and `q` read absent, `F1`'s presence is in `O`, and W's field call binds it to `F2`'s, which is live under `k`. The two `l` entries take different presences, so that FieldClass does not ask `F1` and `F2` to agree. The random generator of 7.8dd never reaches this binding; `-olgen` does.
- *(a) as a premise: it holds up.* It excludes `oa` (re-choosing `p` to `Unit` leaves `{l: Int}` against `{}`). W is complete under it. With `-rechoose`, `-fieldclass` and `O` taken as every presence atom, as a random set, or as the top-level re-choice set: seeds 1, 2 and 3 at 100,000 draws each on the standard generator give no `INCOMPLETE`, `NONPRINCIPAL` or `UNSOUND` (about 27,000 `ok_some` per seed). The same holds on `-olgen` at 2,000 draws per seed with a search budget of 20,000 (about 1,250 `ok_some`, 34 to 41 `unknown`), except for one `NONPRINCIPAL` on seed 2. That input is `np1` below, and it fails under the full `ld` too, so it says nothing about `O`. Seed 5 was cut short; the runs are slow on `-olgen`, where most of the cost is the oracle's search on inputs W refuses.
- *(a′), and `full_oa` at internal calls, fail.* Pinned `ol2`: `{l^z: {k^v: Int, m^v: Int | w}, k: {k^p: Int | s} | r} ~ {l^q: {k^p: Int | s}, k: {k^p: Int | s} | r}`, `r` lacking `l`, `k`, `m`, and `s` lacking `k`, `m`. With `z` and `q` read absent, `v` is in `O` and `p` is live. W's field call binds `v := p`, then calls `{m^p: Int | w} ~ s`. Every unifier reads `p` absent (W cuts it), and `w` lacks nothing, so that input breaks `full_oa` at every witness that agrees with the top-level one (`-calls`, `ld_broken`). The `m^v` entry was skipped at the top because `v` is in `O`; after the binding its presence is `p`, which is not. On `-olgen`, `-preserve` (without `-rechoose`) finds `full_oa` broken at an internal call in 1 input on seed 1, 1 on seed 2 and 0 on seed 3, of about 2,760 inputs per seed with a top-level witness and 45,000 internal calls. So 7.8dd's "`full_oa` never breaks at an internal call" held only because its generator never bound an atom of `O` to a live one. (a′) asks `ldoT` at exactly this input, so it fails. (a) fails too: the induction hypothesis is applied at this call, with this input.
- *(a′) also fails on the re-choice alone.* With `-rechoose`, `-preserve` on the standard generator reports breaks (5, 7 and 8 inputs on seeds 1, 2 and 3 at 20,000 draws, of about 4,100 with a top-level witness; 16 and 25 on `-olgen` on seeds 1 and 2) where W unifies a dead field with a fresh variable (`{k^p: {k^q: Int}} ~ {}` reaches `{k^q: Int} ~ a12`): re-choosing `q` changes one side, and the witness's value for the fresh `a12` is fixed. A form of (a) that may also re-choose the fresh atoms would avoid this; it does not help with `ol2`.
- *What does hold at `ol2`'s call.* The witness's image of the rest `w` lacks `m` (7.8cd's image-lacks form), and the entry descends from one whose presence was in `O`. A form that decides skipping by an entry's origin rather than by its current presence, or one that lets `O` grow by the atoms W binds its atoms to, would skip it. The second loses (a) at this call, since `p` must be read absent.
- *Found, not about `O`: W unifies fields nested inside a dead field, and HeadClashOnly does not see them.* `-olgen` reaches inputs the standard generator does not, and two fail under the full `ld`, the form the proofs now carry.
  - Pinned `np1` (`NONPRINCIPAL`): `{l^v: {k: {}, m^p: {| s}}, k: {k: {}} | s} ~ {l^q: {k: {}, m^z: {}}, k: {k: {}} | s}`, `s` lacking `l`. The witness `p = q = v = z = Bool`, `s = {m: Int}` meets the full `ld`, CutLoops' proxy, HeadClashOnly and FieldClass. The `l` entries are dropped, and so are the `m` entries inside their fields, so the witness leaves `s` free. W binds `v := q` and `p := z`, unifies the fields, and binds `s := {}`; the witness is not an instance. HeadClashOnly's check (`hco`) compares the two `l` fields after `nfT`, which drops the `m` entries, so they are equal and the pair passes.
  - Pinned `ic1` (`INCOMPLETE`, outside FieldClass): `{l^v: {l^p: {l: x}}, k: {}} ~ {l^q: {l^z: x}, k: {}}`, no lacks, witness every presence `Bool` and `x = Int`. W reaches `x ~ {l: x}` inside the dead fields and fails the occurs check. With FieldClass required it does not appear in these runs, but FieldClass is owed, not a hypothesis of statement A.
  - Whether a program reaches either input is not checked. If one does, the fix changes what W accepts or what HeadClashOnly says, which is the owner's call; the hand-back says so.
- *`run.sh`.* New step: `oa` excluded under `-oa_all -rechoose`; the top-level run under (a) with `O` every presence atom (seed 1, 20,000 draws), and with a random `O` on `-olgen` (seed 1, 500 draws at a search budget of 20,000); `ol2` breaking `full_oa` at its internal call; `np1` (`NONPRINCIPAL`) and `ic1` (`INCOMPLETE`) under the full `ld`.
- *Next.* Handed back to the architect: 7.8db's options (ii) and (iii), against everything learned since, and `np1`/`ic1`, which come first if a program reaches them.

*Stage 7.8dg (design only; prototypes in scratch, nothing merged: issues #999 and #1000).* The owner decided on 2026-12-09 that the checker and W accept two programs they refuse today: #999, where two spreads onto one base give an optional field values that clash only once the function is called, and #1000, where W already accepts and the checker does not. The constraint is #667's: a verdict must not depend on statement order. This stage designs both and reports what prototypes of the design do. It finds that neither decision can be built as stated, proposes one rule that covers both, and leaves three questions for the owner. Statement A, W and the checker are unchanged.

Terms used below. A *held equation* is `p => y = T`: a spread onto an open row gives the entry `l^p: y` and holds that `y` equals the value's type `T` if `p` ends present (ADR 0033, 2026-11-24 amendment). A presence is *owned* at a `let` when the environment mentions it, and *free* when it does not. *R1* is that amendment's rule 4: at a generalizing `let`, the free presences are decided "possibly present", that is, their equations are unified now. W's *per-let runs* are its handling of owned equations at a generalizing `let` (`GoatInferW.v`): first an absent run (the presences read `Bool` in the bound term's type, `absent_req` held), taken if every presence ends `Bool`; otherwise a present run (the equations unified first); and if that fails, the absent run again (`keep_absent`).

**Findings.**

1. *W already accepts the programs the owner ruled to keep refusing on 2026-12-07 (7.8bp).* The 7.8bp program (`{...p, a: {b: 1}}`, `{...q, a: {b: true}}`, then `if true then p else q`) is accepted by W at `{| v0} -> {| v0} -> {| v0}`, in all three statement orders tried, and so is the one-base form `x = {...p, a: {b: 1}}`, `y = {...p, a: {b: true}}`. The per-let runs do it: the present run fails on the field clash below the head, and the absent run is kept. The differential never saw this, because a program with several parameters is compared only when the checker accepts it, and the checker refuses these. So 7.8bp's "both refuse" holds of the checker only, and the `HeadClashOnly` comment in `GoatLoopFree.v` that says W refuses them is wrong about W.
2. *#1000 as stated is order-dependent in both directions.* Over the 24 orders of #1000's four spreads (`t1` to `t4`), W accepts all 24, but at two incomparable types, 12 orders each: type A (`p`'s `l` absent, `a`'s and `b`'s open) and type B (`a`'s and `b`'s `l` absent, `p`'s present). The checker today accepts 6 orders (those that put `t1` last, at type B) and refuses 18, which is already a #667 violation. A random search found a second family of the same kind (`{...q, l: {l: x}}`, `{...p, l: c}`, `{...q, l: c}`, `{...p, l: x}`): the checker refuses 12 orders and accepts 12 at two types. Copying W's per-let runs into the checker would therefore give it order-dependent types, and it would also copy their dependence on how the program is split into `let`s: #1000's no-`let` form (`t5` in the issue) is refused by both while the `let` form is accepted.
3. *#999's clash is not visible where anything decides.* In `f = program(a, c, d) do t1 = {...a, m: c}; t2 = {...a, m: d}; 0 done`, `c` and `d` are variables inside `f`; they become `Number` and `String` only at the call `f({}, 1, "s")`, after `f` is generalized. The checker decides `m` at `f`'s `let` (R1: `c = d`). W decides it earlier, at `t1`'s and `t2`'s `let`s inside `f`, whose present runs succeed because nothing in `f`'s body disagrees. Neither point sees the call. So "decide absent when the two values clash" can only be built as a choice at `f`'s `let` that looks at what follows the `let`: a retry over its body.
4. *Statement A is false today on #999's program without the call.* Take `f = program(a, c, d) do t1 = {...a, m: c}; t2 = {...a, m: d}; 0 done; f`. A derivation may type `f`'s body with `c : Int`, `d : String` and `m` absent, giving `{| r} -> Int -> String -> Number`. By my reading of the definitions it meets `CutLoops` (no loop) and `HeadClashOnly` (the entry is read `Bool` and `Int` against `String` is a `head_clash`). W accepts at `{m^p: y | r} -> y -> y -> Number`, of which that type is not an instance (`y` would have to be both `Int` and `String`). No rule that returns one type can fix this: choosing absent instead fails the derivation that reads `m` present with `c = d = Int`, which `HeadClashOnly` does not restrict. The program has no principal type, and the `head_clash` disjunct asks W for one. This is independent of #999 and #1000; it has to be settled in statement A.
5. *The checker has no rollback.* `Inferer` and `Unifier` are not `Clone`, and `envtrack` assumes bindings are never undone. Any retry needs a snapshot of the inference state, or an undo log, and re-inference of the rest of the block.

**The proposed rule, R1′ (replaces R1; the same in the checker and W).**

1. *Where.* The decision is made where the checker makes it now: at the generalizing `let` (or recursive group, or the end of the program) at which a held equation's presence becomes free. W moves there. An owned `let` whose absent run does not settle holds its equations and passes them up, as a non-generalizing `let` does, instead of choosing between its present run and `keep_absent`, provided holding them changes nothing in its scheme: no owned presence occurs in the bound term's type, and no variable of the equations would be generalized. Otherwise it keeps today's runs; that is the case ADR 0033 rule 5's `g(1); g("s")` needs, where the scheme itself depends on the presence. Call this *defer*.
2. *Present run.* The free presences are decided as R1 decides them today: `cut_self_holding` and `cut_cycles` (or W's `dis` clash and requirement rules) first, then the remaining equations unified. The run fails if that unification fails, if applying the equations decides any of this `let`'s free presences absent along the way, other than those the loop cut decides before any equation is applied (*strict*: such a cut, through `cut_row_cycle` or `absent_clash`, depends on the order the equations are applied in; W gains the checker's loop cut before `dis` so that both exempt the same presences), or if the `let`'s body then fails.
3. *Absent run.* Otherwise every free presence of the `let` is decided absent (its sort must allow `Bool` and each rest must lack the label), and the body is inferred again. If that also fails, the `let` fails and the error reported is the present run's.
4. *Why the verdict and the type do not depend on statement order.* The choice is over the set of presences that become free at the `let`, which statement order inside the bound term does not change, and it is all or nothing, so no choice depends on which equation is applied first. Strict removes the one order-dependent step left in the present run. Nested `let`s each retry over their own body, so the verdict is "some combination of choices types the program", which is the same in every order; the type is the first such combination in a fixed preference (present before absent, outer `let` before inner), and the checker prototype gives one type in every order on every family tried below. W's prototype varies in 2 of 400 order-fuzz groups, from the loop cut it makes inside `dis` (the corpus row of the table); moving that cut before `dis` is part of the rule.
5. *Interactions.* Generalization and instantiation are unchanged: a present run's scheme is today's, and an absent run's scheme reads the entry absent, so each use of `f` sees one choice, as the rules' one derivation per `let` does. Nested fields need nothing new: an equation whose value is a record is unified or dropped whole. The both-absent loop rule (`cut_cycles`, W's cut) runs inside the present run, as now. R1′ accepts every program R1 accepts at the same type, since the absent run is tried only when the present run fails. It reverses 7.8bp's "keep refusing": two optional fields that differ only below the head are accepted when the `let` that frees them can make them all absent, and refused, as now, when it cannot. It also accepts #1000's no-`let` form, because the decision no longer depends on how the spreads are split into `let`s.

**Prototypes** (scratch patches; nothing committed). W: the extracted `goat_infer.ml` patched with defer, the absent run (`dis_abs`) and strict. Checker: `decide_held` takes an override set of decision points to decide absent, `check` searches the sets breadth-first (at most 64 runs) when the program fails, and strict pushes an error when the present run cuts a free presence. The checker prototype searches globally rather than over each `let`'s body, so it can accept more than the design; on everything below it does not.

| Run | Result |
| --- | --- |
| Probes of 7.8df (#999's `t3`, #1000's `t4`, `t5`) and the five 7.8bp forms, checker R1′ against W R1′ | 15 of 15 agree; `t3`'s calls (#999, with `"s"` and with `true`) accepted at `Number`; #1000 and its nested-function form accepted; `t5` accepted; `t3`'s first program (the `if`-join of `p` and `q`) accepted |
| #1000, 24 orders, checker R1′ and W R1′ | 24 of 24 accepted by both, one type in every order (`a`, `b` and `p` all lack `l`) |
| W with defer alone (no retry), on the probes | refuses #1000, `t4`'s second program and all four 7.8bp forms, like today's checker: W's per-let runs are what accepted them |
| Random order fuzz: 400 groups of four spreads and joins inside one function, all 24 orders each (9,600 programs) | checker today: 1 group's verdict varies; checker R1′: 0 groups vary in verdict or type |
| Corpus, checker R1′ against today's checker (51,842 programs) | 7 change, all refused to accepted: the three refused 7.8bp boundary programs, both orders of the jointly conflicting `{n: 1, s: "a"}`/`{n: "b", s: 2}` pair, and two generated loop programs; no accepted program changes type |
| `cargo nextest run -p goat_checker` with the checker prototype on | 829 of 833 pass; the 4 failures are the tests that pin 7.8bp's refusal (`values_that_differ_below_the_top`, three cases, and `jointly_conflicting_fields_are_refused_in_every_order`) |
| Corpus differential, checker R1′ against W R1′ (50,371 compared) | 7 mismatches, all of one kind: both accept, and W reads every free presence absent where the checker keeps one present. W has no step that cuts a loop before the equations are applied (the checker's `cut_cycles`), so its loop cut happens while `dis` applies them and strict treats it as a failure. The rule needs strict to exempt the presences the loop cut decides; W then computes that cut before `dis`, as the checker does |
| W with defer alone against today's checker (50,363 compared) | 13 mismatches (W refuses or narrows programs its per-let runs accepted), so defer cannot land without the retry |
| W R1′ on the 9,600 order-fuzz programs | verdict varies in 0 of 400 groups; type varies in 2; 744 programs (32 groups) differ in type from checker R1′, the same loop-cut kind as the corpus row (in the varying groups, the orders where W's loop cut falls inside `dis` read everything absent) |

**Consequences for statement A.** Finding 4 means `HeadClashOnly` must change whatever is built. Two forms:

- (S1) *Drop the `head_clash` disjunct*: two joined values must have the same type when the derivation reads the entry absent. Statement A is then silent on every absent entry whose values differ, including #999's call; W still accepts #999 (and is sound on it), but statement A does not promise it. The absent-clash arm becomes unreachable under the hypothesis, so `FsW`'s clash half, `ScalAO` and the clash case of `ac_dispatch` lose their consumer. Small: `GoatLoopFree.v`, `GoatLoopsStatement.v` and the corollaries.
- (S2) *Keep `head_clash` for presences every derivation of the program reads `Bool`* (forced absent). This covers #999's call (no derivation reads `m` present) and excludes finding 4's program. Statement A then needs W to choose absent exactly there, and R1′'s all-or-nothing absent run fails when one `let` frees a forced-absent presence and another that a later use needs present, so a third named hypothesis would be needed (every `let` frees presences that are all forced absent or none). It is a property of all derivations, which no current hypothesis is.

I recommend (S1): it is the smaller statement, it makes finding 4 go away without a new name, and it removes proof obligations rather than adding them. The let-level work in progress is affected either way: `GoatCompleteLet*.v` were built against the per-let runs (`let_present`, `keep_absent`), which defer replaces when the scheme does not depend on the presence. The unifier induction of 7.8db to 7.8df (`ld`, `O`, the re-choice) is not affected by R1′, which changes only the `let` case; under (S1) its clash case gets simpler.

**Cost (sessions of one agent).** W: defer, `dis_abs`, strict and the loop cut before `dis` in `GoatInferW.v`, extraction and fuel lemmas, 2 to 3; W's soundness for defer (equations held past a generalizing `let` whose scheme they do not touch, beside `V_let_own`) and for the absent run, 2 to 3. Checker: snapshot or undo log of the inference state, the retry at `decide_held`'s callers over the rest of the block, strict, a retry budget with the present run's error when it runs out (a failing program with `k` such `let`s in a chain costs up to `2^k` re-inferences), the pinned tests rewritten, 3 to 4. Statement A (S1) and the let-completeness stages moved to defer, 3 to 5. ADR 0033 amendment (R1′ replaces rule 4), corpus additions, 1. Total about 11 to 16.

**PR sequence** (each against `main`, each green alone). (1) Statement A restated (S1 or S2), proofs and docs only. (2) W and the checker together, with the ADR 0033 amendment, the corpus additions (#999's `t3` programs, #1000's `t4` and `t5`, the 7.8bp forms now accepted, and an order-fuzz family) and the rewritten tests: the two cannot land apart, since W alone accepts single-parameter programs the checker refuses and the differential compares those, and the proof gate wants `proofs/` beside `checker/src/infer.rs` anyway. `unify/**` is not touched, so Verus is not involved. (3) The let-completeness stages moved to the new runs.

**For the owner** (direction-level; nothing is built until answered).

1. Adopt R1′ in place of #1000 as written? It accepts #1000 in every order at one type, and #999, but it is not "what W accepts": it moves W's decision to where the checker decides, it accepts #1000's no-`let` form too, and it reverses 2026-12-07's "keep refusing" for fields that differ below the head (W already accepts those today).
2. Restate `HeadClashOnly` as (S1) or (S2)? Statement A is false today on finding 4's program, so one of the two is needed regardless of question 1.
3. Accept that the checker backtracks at a generalizing `let` whose free presences fail, with a retry budget? The cost falls only on programs whose present run fails; an accepted program is inferred once, as now.

*Stage 7.8dh (checks in `differential/rowfuzz`; no proof change: `HeadClashOnly`'s proxy as a congruence, and the form of `ld` the induction carries).* 7.8df left four candidates for the premise that lets a variable leaf re-choose a cut atom (form (A) of 7.8cw: a presence atom W cuts may be read present only if it sits only below entries the derivation reads absent, and the leaf then reads it `Bool`). This stage fuzzes all four on both generators and picks 7.8db's option (ii). Statement A, its two named hypotheses, W and the checker are unchanged; the stage does not depend on the owner's pending answers to 7.8dg, because it changes neither the `let` case nor the `head_clash` disjunct.

- *`HeadClashOnly`'s proxy is now a congruence.* `gsim` is the least congruence containing the program's equations, and it reads a field by label whatever the presence (`sT_fld`), so joining two entries joins the same-label entries nested in their fields, at any depth. The fuzzer's `hco` compared the fields of two aligned absent entries after `nfT` and did not look inside them, and it skipped aligned pairs of which only one was absent. It now asks, at every aligned pair of which one is absent, that the values agree after `nfT` or clash at a scalar head, and it recurses into the fields of every aligned pair. `np1` is now `ok_some` (the witness that left `s` free reads the nested `m` entries absent with values `{m: Int}` and `{}`, which neither agree nor clash at a head) and `ic1` is `excluded_hco_fsw` (the nested `l` entries hold `{l: Int}` and `Int`). Nothing else moved: old and new proxy give identical category counts on seeds 1, 2, 3, 5, 7, 11 and 13, at 20,000 draws under the full `ld` and under `full_oa` with FieldClass, and at 300 `-olgen` draws under the full `ld`.
- *The four candidates and the checks.* Each must be complete as a premise (no `INCOMPLETE`, `NONPRINCIPAL` or `UNSOUND` at the top level), hold at every internal call at a witness that agrees with the top-level one (`-preserve`, `-calls`), and survive the HkD re-choice at every leaf (`-steps -loopcut`), with FieldClass required throughout.
- *(ii) survives.* The premise of every call is the full `ld`, `ldT`/`ldR` as built; a bind leaf takes as its cut premise that each atom it cuts is read `Bool` or sits only below entries read absent (HkD's cuts, checked since 7.8db), and re-chooses only in its conclusion. 7.8db's worry was the conclusion: `PkgE` asks `ldT D' S2` of the images of the call's atoms at an extension `S2` that factors the re-chosen witness through W's answer. `-steps` now checks exactly this at every re-chosen leaf witness: it reruns the leaf, and searches for an `S2` over the images' variables with `apT S2 (sT s x)` equal to the re-chosen witness at every atom `x` of the call and the full `ld` at `D'` of every image; `-steps` fails if none exists. `hkd2`, where the re-choice breaks the full `ld` at the leaf's input, keeps it at the images (`r` and `t` go to a fresh `a12`; the cut entries are not in any image). Why it holds: every presence on the path from an entry to the bound variable is cut with it (`occ_pres`, `rocc_pres`), so the outermost cut entry above a re-chosen atom is cut too and, being read absent, has a rest that lacks its label at `D` by the full `ld`; `nfT`/`nfR` then drop it with everything in its field. Calls after the leaf see only those normal forms, which is what `-preserve -loopcut` under the full `ld` checks.
- *Results for (ii), fuzz budget.* Standard generator, seeds 1, 2, 3, 5, 7, 11 and 13: the top level at 20,000 draws each (about 5,300 to 5,500 `ok_some` per seed, no `INCOMPLETE`, `NONPRINCIPAL` or `UNSOUND`); `-preserve -loopcut` at 20,000 draws each (about 4,100 to 4,350 inputs with a top-level witness and 6,800 to 7,450 internal calls per seed; the full `ld` and BoolLacks never break); `-steps -loopcut` at 100,000 draws each (about 21,000 inputs with a witness and 35,000 internal calls per seed; HkD never reads a cut present at a live position, and no re-chosen leaf witness lacks an image extension). `-olgen` at a search budget of 20,000, 300 draws per seed per mode, same seeds: top level 179 to 194 `ok_some`, 6 to 14 `excluded_hco_fsw` and 4 to 9 `unknown` per seed, nothing worse; `-preserve -loopcut` over 151 to 173 inputs with a witness and 2,460 to 2,980 calls per seed, no break; `-steps -loopcut` clean. The re-choice is rare: 76 leaves in the `-steps` runs read a cut present below absent entries; at 27 of them the re-choice breaks the full `ld` at the leaf's input, as at `hkd2`, and at none does it break it at the images. On `-olgen` the full `ld` excludes `ol2`'s witness (`-calls`: `no_witness`): `ol2` breaks `full_oa` only because `full_oa` skips the `m^v` entry, and the full form does not.
- *(iii) also passes these checks, and is not chosen.* Form (B) lets `PkgF` skip the atoms that sit only below entries read absent, so `S2` need not factor the witness there; `-steps` runs the same image search with those atoms left free, and it never fails either. It is strictly more permissive at the leaf than (ii), and it needs every `PkgF` lemma reopened (7.8cw), where (ii) touches only the bind leaves. By the rule for a tie (fewest consumer changes, no extra unproven claim), (ii) wins.
- *The image-lacks form fails as a premise.* `il` (new `-ld il`) is 7.8cd's form at every call, entering dead fields: an entry whose presence is a variable read absent needs `D`'s lack of its label or the witness's image of its rest to lack it, and a literal `Bool` entry needs `D`'s lack. It does hold at `ol2`'s call (`-calls`: `ld_held`), but W is incomplete under it: seed 1 at 5,000 draws with FieldClass gives 56 `INCOMPLETE`, and the minimal one is `oa`, `{l^p: Int | r} ~ {| r}`, whose witness `p = Bool`, `r = {}` meets it (pinned: `INCOMPLETE` under `-ld il`). It is 7.8cf's chain form again.
- *The origin-based skip fails as a premise, for a reason no fuzzer run changes.* It would skip, at a call, the entries that descend from an entry whose presence was in `O` at the top. At `ol2`'s call `{m^p: Int | w} ~ s` it must skip `m^p`, which sits at the call's top level with `p` a live atom. The induction hypothesis is applied to the call's input alone, so the skip set must be a parameter of it. Tied to the call by "occurs only in fields of entries read absent", it does not contain `m^p`; left untied, it may hold `oa`'s entry, and W is incomplete under that (`oa` under `-oa_all`, 7.8de). Either way it fails one of the three checks.
- *What (ii) costs, and what it retires.* `ldT`/`ldR` keep their full form, so the about 280 uses of `ld` stay as they are. `full_oa`, `O` and the `ldoT` definitions of 7.8de (`GoatCompleteLdO.v`) are no longer on the route; the file stays until the migration shows nothing needs it. The migration: (1) the three bind leaves that cut (`pkg_bind_propE2`, `pkg_bind_rowE3`, `pkg_bind_rowE2E`) take the cut premise and conclude at the re-chosen substitution, with `ldT D' S2` of the images by the path argument above (a lemma: every atom on the path to the bound variable is cut, so the outermost cut entry is in the cut set); (2) the step after a leaf gets the full `ld` of its normalized inputs at `S2` from a drop lemma (an entry cut and read absent whose rest lacks its label at `D` is dropped by `nfR` with its field, so the re-chosen atoms below it are gone); (3) form (A)'s `ReOk` threading through `TRISA` as 7.8cw planned, with presence atoms below absent entries admitted to the re-choice set.
- *`run.sh`.* New step: `np1` (`ok_some`) and `ic1` (`excluded_hco_fsw`) under the full `ld`; `ol2` held under `il` at its call and `oa` `INCOMPLETE` under `il`; `ol2` without a top-level witness under the full `ld`; `hkd2` re-chosen with its images intact under the full `ld` (`hkd_broken_ld`, with the suffix `_images_broken` if the image check fails); `-olgen` at 300 draws: the top level, `-preserve -loopcut` and `-steps -loopcut` under the full `ld` with FieldClass.
- *Next.* The migration, slices (1) to (3), in closed PRs.

*Stage 7.8di (proof, `GoatCompleteCutRe.v`; checks in `differential/rowfuzz`; slice (1) of 7.8dh's migration: the bind leaves that cut, concluded at a re-choice).* The three leaves that cut now have forms that take the cut premise and conclude at the re-chosen substitution. Statement A, W and the checker are unchanged; the old leaves stay until slice (3) moves their consumers.
- *The cut premise, stated syntactically.* `CutRe Sg ps T`: every atom `p` of the leaf's cut set `ps` (`occ_pres a T` for a type leaf, `cut_vars D r R` for a row leaf) is read `Bool`, or is read `Unit` and hidden (`HidT ps p T`): it occurs in `T` only inside the field of an entry whose presence is literally `Bool` or an atom of `ps`. These are exactly the entries `lack_pres` skips and `nfT` drops, so W's answer does not read what sits in their fields. 7.8dh's form is semantic ("only below entries read absent"); the syntactic form is the one W's computation can use, and it follows from the semantic one by 7.8dh's path argument: an entry on the path to the bound variable has the variable in its field, so its presence is cut or literally `Bool`. For the row leaves, `RCutRe` asks it of `rocc_pres_row r R` only, since the equation reads the `abs_vars` part `Bool` (`abs_vars_bool`).
- *Checked first.* `-steps` now also asks, at every leaf and every witness of the call it tries, that each atom of W's cut set the witness reads present is outside every cut or literal-`Bool` entry of the bound type (`hid_check`; `-steps` fails on a break). Seeds 1, 2, 3, 5, 7, 11 and 13 at 100,000 draws each with `-loopcut -fieldclass -ld full`: 76 cuts read present, none outside; `-olgen` at 300 draws per seed reads no cut present. The `run.sh` steps that run `-steps` check it.
- *The re-choice.* `reB Sg ps` reads every atom of `ps` `Bool` and agrees with `Sg` elsewhere. `KR` and `DsrtA` carry over, since a sort admits `Unit` exactly when it admits `Bool` (`reB_KR`, `reB_DsrtA`).
- *Proved.* `pkg_bind_propE2R`, `pkg_bind_rowE3R` and `pkg_bind_rowE2ER` are the old leaves with `CutRe`/`RCutRe` in place of "every cut atom is read `Bool`", concluding `PkgF` at `reB Sg ps`; everything else in their conclusions is unchanged. The route: the cut and the normalization are read at `Sg` with the premise per entry (`lack_pres_re`: W records no lack; `ld_nf_re`, `af_nf_re`, `nf_noa_re`, `nf_norow_re`; `cut_nf_teqD`: the normal form reads at `Sg` as the input does, because each cut entry it drops is read absent with a rest that lacks the label), and the normal form holds no atom of `ps`, so it reads alike at `Sg` and at `reB Sg ps` (`reB_psA`, `reB_af`, `reB_ldT` and their row forms). `pkg_bind_propE`/`pkg_bind_rowE` then run at the re-choice, where `PkgF_bs` holds. The full `ld` is never asked at the re-choice of the leaf's input, which is what failed at `hkd2` (7.8db).
- *Moved.* `bs_ftv_out_T` moves from `GoatLoopsBindPtw.v` to the new file, which needs it earlier; `GoatLoopsBind.v`, its one user, imports the new file.
- *Found: the full `ld` is not kept across a leaf that re-chooses, whatever the factorization.* Pinned `hkd4` (labels `l = 0`, `k = 1`, `m = 2`; `r`, `t`, `u` lack `m`, `s` lacks nothing): `{l: {| r}, k: {m^q: F | u}} ~ {l: {m^v: F | t}, k: {| u}}` with `F = {l^p: {| r} | s}`. W answers (`p`, `q`, `v` cut; `r`, `t` to a fresh `a12`) and is principal (`ok_some` under the full `ld`, `-loopcut` and FieldClass). Every witness meeting the full `ld` reads `p` present, since `s` does not lack `l`, so the `l` leaf `r ~ {m^v: F | t}` re-chooses `p`. But `p` also sits in the `k` field, below `m^q`, which that leaf does not cut, so the `k` call's input holds `{m^q: {l^Bool: {| a12} | s} | u}`: a literal `Bool` entry whose rest does not lack `l`, inside the field of an entry every witness reads absent. The full `ld` fails there at every witness (`-calls`: `ld_broken`, under `full` and `full_oa` alike). This also refutes 7.8dd's `boollacks_calls` and 7.8dh's "calls after the leaf see only those normal forms": the random generators never put one re-chosen atom under two absent entries. It is not about the factorization: the break is in W's next input, which no choice of `S2` changes, so options (ii) and (iii) of 7.8db meet it alike. Statement A and W are not at fault; the induction's `ld` premise is too strong at internal calls. The leaves of this stage stand under any repair, since they take `ld` at their own input only.
- *Next.* Handed back: the form of `ld` the induction carries at internal calls must admit `hkd4`'s `k` call and still exclude `lv` (7.8dd: `x ~ {l^q: {l^Bool: x | s}}`, where a literal `Bool` entry inside a dead field without the lack stops W's cut and W is incomplete). One visible difference, not yet fuzzed as a form: in `lv` the bound variable sits in the literal `Bool` entry's field, and in `hkd4`'s `k` call it does not.

*Stage 7.8dj (design, and checks in `differential/rowfuzz`; no proof change; on hold for the owner's decision on whether this line continues or the Verus proofs cover it, ADR 0044 D8).* 7.8di's `hkd4` showed that W does not keep the full `ld` across a leaf that re-chooses. This stage tried weaker forms of `ld`, found that W's occurs check is inconsistent with its own cut walks, modelled the repair in the fuzzer, and found that the simplest form the repair suggests is still not kept. Statement A, W and the checker are unchanged. It supersedes 7.8dh's slice (2), 7.8dd's `boollacks_calls`, and 7.8dh's claim that the calls after a leaf see only normal forms.
- *The gap, now generated.* `-hkdgen` builds inputs in `hkd4`'s shape. A leaf `r ~ {m^v: F | t}`, with `r` and `t` lacking `m`, cuts the presences on the path to `r` inside `F`. `F`, or a variant that shares its presence atoms, also sits in another field under an entry `m^q` that the leaf does not cut. Labels, the shape of `F`, the lacks and the field order vary. Under the full `ld`, `-preserve` finds it broken at an internal call in 173 of 772 inputs on seed 1 and in 179 of 752 on seed 2. The random generators never reached this.
- *Four weaker forms of `ld`, all refuted.* Each exempts a literal-`Bool` entry inside the field of an entry the witness reads absent from the lack of its rest, under a condition:
  - `fx`: no atom of its field occurs live elsewhere in the call.
  - `fx2`: no atom of its field occurs anywhere else in the call.
  - `fx3`: the call binds no variable that occurs in its field.
  - `fx4`: as `fx3`, or W's cut set for the leaf takes an absent entry around it.

  `fx` and `fx2` keep `lv` out, but W breaks them at internal calls on `-hkdgen` (`fx`: 8 and 15 inputs on seeds 1 and 2; `fx2`: 71 and 80). A typical break is the call `{m: {| u}} ~ {m: {k^z: {l^Bool: {m: {| a12} | u} | a12} | u}}`: the dead entry's field shares `u` with a live tail, and W is fine only because the spine leaf on `u` later cuts `z`.

  `fx3` and `fx4` fail as premises on the new pin `lvr`, which is `lv` one field down: `{k: x} ~ {k: {l^q: {l^Bool: x | s}}}`, no lacks. The outer call binds no variable, so both forms exempt the entry. W then reaches `lv`'s leaf and refuses, although `q = Bool`, `x = s = {}` unifies (`INCOMPLETE`).

  Exempting the entries that a re-chosen atom produced reads an atom's history rather than the call's input. It fails for the reason 7.8dh gives for the origin-based skip.
- *Why: W is inconsistent with itself, and the calculus is not.* W's cut walks (`occ_any`, `occ_pres`) skip the field of an entry whose presence is literally `Bool`, but its occurs check (`occT`, through `ftv`) does not. The full `ld` hid this by asking that every such entry be dropped. The calculus already ignores such a field: `req_absf` (`l ^ Bool : T ; R ~= l ^ Bool : T' ; R`, `goat_ln.ott`) makes `teq`, and so `teqD`, insensitive to it, and the fuzzer's equality does the same. The checker ignores it too: its deep occurs check skips an absent entry's field (`occurs_in_row`), and it drops a resolved absent entry (`resolve_spine`, `peel`). So the owner's ruling of 2026-12-11, that the rules ignore the field of a definitely absent entry, already holds of the rules. No conversion change is needed.
- *The repair, W only.* W's bindings (`bind_prop`, `bind_prop0`, `bind_row`, `bind_row0`) read their type with the field of every literally absent entry erased to `Unit`. The occurs check then skips what the cut walks skip, and the binding stays idempotent. Under `req_absf` the erased type equals the original, so every answer stays a unifier and no program W accepts is refused. `lv` and `lvr`, which W refuses wrongly, are accepted. This is the `er` variant of `instr.py`. The first model also erased in `nfT`, which is unnecessary; it gave the same results on the pins and on seed 1.
- *The form the repair suggests: `fe`.* The full `ld` less the lack of a literal-`Bool` entry inside the field of an entry the witness reads absent. Like the full form, it keeps SpineNoBool of the second row as a top-level premise.
- *Results.* W with the repair is complete on `lv`, `lvr` and `hkd4` (`ok_some`), and `fe` holds at every internal call of `hkd4`, `hkd3`, `ol`, `np1`, `lv` and `lvr` (`-calls`: `ld_held`). With the repair in both places, `-hkdgen` seed 1 breaks `fe` at no internal call of 772 inputs, while the full `ld` still breaks in 173. But `fe` is not kept on random draws: seed 1 at 100,000 draws breaks it at an internal call in 10 inputs, and `-olgen` seed 1 at 300 draws in 1, with the repair in both places or in the bindings only.
- *Found: `fe1`.* `{k^q: {m^Bool: Int | r}} ~ {}`, no lacks. `fe` admits it, since the `m^Bool` entry sits inside `k^q`'s field, which the witness `q = Bool`, `r = {}` reads absent. W's forced-absent rewrite unifies that dead field with a fresh variable, so the call `{m^Bool: Int | r} ~ a12` has the literal `Bool` entry at its top, where `fe` asks the lack. `-calls` gives `ld_broken`, with or without the repair. This is 7.8dd's `Live` failure, one level down: any form that relaxes `ld` inside dead fields has to survive W bringing a dead field to the top of a call. Under the full `ld` this input is excluded at the top level, but the full `ld` is the form `hkd4` breaks.
- *State.* Neither the full `ld` nor `fe` is kept at internal calls, so the induction has no form of `ld` yet. The repair of W's occurs check stands on its own: it is W-internal and fixes `lv` and `lvr`. Proofs are on hold.
- *`run.sh`.* New step: the `er` variant on `lv`, `lvr` and `hkd4` under `fe`; `-calls` on `hkd4` and `lvr` (`ld_held`) and on `fe1` (`ld_broken`); `fx3` and `fx4` pinned `INCOMPLETE` on `lvr` on today's W. The fuzzer keeps the modes `fx`, `fx2`, `fx3`, `fx4` and `fe` and the generator `-hkdgen`.


*Names that must not reach statement A, tracked.* Only `CutLoops` and `HeadClashOnly` (7.8bp) may. The open names are `SideOk`/`FieldAgree` above; `rgexR` (7.8da) is gone (7.8dc). `VarLeafS` (7.8bv, restated in 7.8by) is closed: `varleafS` proves it under `CutLoops` (7.8bz). Internal to the arm, from 7.8ca: `FsW` (the values (H4s) and `HeadClashOnly` give the two found fields, and `AO` membership of the field variables in the clash case; S5, with (H4s) and `κ`; its agree half is `fs_agreeA`'s premise `HTT`) and `FsPresOut` (closed in 7.8co: with the field call on normal forms, `fc_out` derives it from FieldClass, and `fs_agreeA` takes FieldClass of the two rows in its place). `FieldClass` (7.8cl, ruled carried above): every entry that one presence atom governs has the same field up to `teqD` at the call's environment; a premise of `TRIS`/`URFLS` with a step condition, owed to S5 alongside (H1) and (H4s), and established there at the spread and at `rewrite_row`; 7.8cn finds it does not give `FsPresOut` through a dead field; 7.8co moves the field call to normal forms, after which it does. It is defined (`FcT`/`FcR`, a class map `C`) and is a premise of `fs_agreeA`; since 7.8cz it is threaded through `TRISA`/`URFLSA` with `FcStep`, and `URFS` no longer takes it per call. Internal to the clash case, from 7.8cm: `AoStep` (proved by the caller at the `TRISA` threading). Internal to `URFS`, from 7.8cp: `FsWAt` (`FsW`'s values at the found rewrite, and since 7.8cr the clash case's field atoms in `AO`) and FieldClass of the call's two rows. `ClashLeafAt` is gone (7.8cr). Since 7.8cw: the spine premise is proved at the leaf (7.8da), and its residue inside tag groups, `rgexR`, is gone since W's row cut enters groups (7.8dc); `Hk` is refuted (pinned `hk`) and gives way to `HkD`, derived at the leaf, which needs presence atoms below entries read absent in the re-choice set (pinned `hkd`); FieldClass is carried with `FcStep`; `FsWAt` splits into (H4s) and ScalAO; `rgokR` is carried, untested.

**What remains of 7.8, after 7.8ad.** (4) the induction above, with the absent-front arm's direct `ldT` argument and the statement-level decision on `CutAll`; then everything under "after 7.8o". The checker follow-up for the row cut stands.

**What remains of 7.8, after 7.8q.** The checker question is closed (7.8q); everything under "after 7.8o" stands, with the completeness side of 7.8q's W change listed in 7.8q's status below.

**What remains of 7.8, after 7.8p.** The owner's answer on the three refused pairs, with the checker change if it is to accept them; then everything under "after 7.8o". (Answered in 7.8q.)

**What remains of 7.8, after 7.8o.** The decision above (A, B or C) first; then the induction (`unify_tD_complete_fullA`/`unify_rD_complete_fullA`) with the three decisions above and the strengthened rewrite output of (i); `bool_sub` threaded through `RenN` for `bind_row` when `abs_vars` is not `nil`; `ps_lacks` at `psA`; `Pkg`/`SemG` to `psA`, the 7.8k migration replay, the `ctyping` rebuild, constructs, the conversion from `typing` (items 2 to 4 of 7.8l unchanged).

**What remains of 7.8, after 7.8n.** Items 1 of 7.8l's list, less the leaves and the rewrite: the induction (`unify_tD_complete_fullA`/`unify_rD_complete_fullA`) with the three decisions above; `bool_sub` threaded through `RenN` for `bind_row` when `abs_vars` is not `nil`; `ps_lacks` at `psA`; then items 2 to 4 of 7.8l unchanged.

**What remains of 7.8, after 7.8m.** The list below stands, with these changes: the rewrite for an absent entry is done (`rewrite_row_specA`/`_frontA`); `bind_row`/`bind_prop` at `psA` take their occurrence hypotheses from `OccT`/`OccR` (with the consumer-side presence-only lemma); `fld`'s first half comes from `af` through `psA_fld`; the unifier's induction has to return `PkgB` and needs the two decisions above (pairs 1 and 4, the measure).

**What remains of 7.8, after 7.8l.**

1. *The unifier at `psA`.* `rewrite_row_spec` for an absent entry (above); `row_front`/`rw_arm` with an absent front (`row_frontA` gives its shape; the measure gains the entry count); the `absent_clash` branch of `unify_rD` (decide the front absent: `P := Bool`, then the rests under `bool_sub`); `bind_row`/`bind_prop` with `po` replaced by the hypotheses of pairs 2 and 3; `pkg_close_T`/`pkg_close_R` and `ren_ps_T`/`ren_ps_R` at `psA`; `ps_lacks` at `psA` (`abs_vars` is not `nil` when an entry is absent: the labels an absent entry makes absent are the labels the row variable's kind may lack).
2. *Move `Pkg` and `SemG` to `psA`* (`GoatCompleteLive.v`, `GoatCompleteBound.v`), then `HEq`/`HOkC` and `dis_complete` (`GoatCompleteHeld.v`).
3. *Replay the 7.8k migration:* `GPsP`, `ps_stepP`, `DoneP`/`DoneQ`, `rh_struct`/`hok`, `ps_heqs`/`ps_pack`, `ps_inst_mut`, and drop `HPU` from `var_sch_doneQ`.
4. The items under "What remains of 7.8" below (the `ctyping` rebuild, constructs, the conversion from `typing`, `Quot` on records) are unchanged.

**What remains of 7.8.**

Stage 7.8d did the unifier half: `unify_stepG` (`GoatCompleteLive.v`) gives the step in every
case that unifies, and 7.8g's `unify_stepC` reads it at record-free types. `SemG_fresh_row`
and `LiveG_fresh_pres` (`GoatCompleteLiveRf.v`) are the row-variable and presence-atom
analogues of `SemG_fresh`.

1. *Schemes over the fragment* (done in 7.8f).
2. *The induction past `rf`.* Done: the context invariants and their step (7.8h,
   `GoatCompleteCtxP.v`). Left:
   - `var_sch_doneQ`: done (7.8j), including the quantified-presence case (the open question is the `Bool` image above). Originally: a variable at a scheme that quantifies rows and presences. It differs
     from `var_sch_doneT` in three places: `instantiate` also gives the quantified rows fresh
     variables (`inst_den` and the row half of `fsub`, with `rkok` of the derivation's rows), the
     run returns the equations `rh_t (inst_pres sc n)` holds (one `Heq` per entry whose
     presence is a fresh quantified presence, with a fresh field variable the extension sends
     to the entry's field), and `HOkC` of them is the `HEq` clause at that extension.
   - The `ctyping` of `GoatCompleteCore.v` rebuilt over the fragment: `PEv` becomes `EvT` with
     `pf`, `rf T1` in `C_Let` becomes `pf`, and the `Live PEv` and `TOk` clauses of the cases
     become `LiveG evA evA` and `pf`/`atT`/`ps`. Each existing case then reads `SemW` for
     `SemC` (the rf facts `SemC` adds are the part that goes) and `next_factsP` for
     `next_factsW`; `DoneW` becomes `DoneQ`, each binary construct composes its premises with `seq_Q` and applies `next_factsP` to `pack T H` (7.8j), and a general `let` discharges the held equations
     it receives with `dis_complete`. Not started: the `ctyping` rebuild itself, and the `ctyping` cases for `let` (generalization over the fragment, `gen_mono_letT` past `rf`), `if`, call and the operators on `DoneQ`.
3. *Constructs* (next). Record literal and projection (`C_Rec`, `C_Proj` over `ps` types, rows with
   a tail variable by `rewrite_row_complete`; the projection's row unification is
   `unify_tD_complete_full`), spread (`spread_present`'s equation, discharged by `dis_complete`
   at a `let` or the top), restrict, tags and `match` (`spn` is a lemma), then `letrec` through
   `V_letrec`'s shape. `ctyping` extends past `rf` (ratified) instead of proving an erasure.
4. *The conversion from `typing`.* Unchanged from 7.7g, extended with the new rules; it also
   chooses the presence atoms of `PLive`.
5. *`Quot` on records.* Option B, above.

*As built (stage 7.9, `GoatCompletePlain.v`, `GoatCompleteCEq.v`).* The closed
statement is `infer_complete_core_plain`, over the monomorphic core only (ADR 0037's
amendment of 2026-11-25 says what it covers). `ctyping_equiv` moves a `ctyping`
across equal environments, which lets a `let` of a value whose binding is used at
one type convert with nothing generalized (pinning the binding's own type). The
collapse is `psi`, which sends every record, recursive type and tag group to
`Float`: unlike a fresh variable it needs no sort in the environment and no name
that respects `teq`. It does not extend under a quantifier, so the polymorphic
`let`, `letrec` and everything with records stay with the differential and the fuzz.

*As built (stage 7.9b, `GoatCompletePoly.v`, `GoatCompletePolyConv.v`).* The
polymorphic `let` is `P_Let` in `ptyping`, a class over schemes and an arbitrary
kinding environment; the closed statement is `infer_complete_core_poly`. The
conversion renames a generalizing `let`'s binding derivation along an involution
that fixes the atoms the environment sorts above `Any` (so the sorts of the
environment never move), and moves the body's derivation to the renamed scheme
through `ptyping_al`, which compares schemes by free atoms and instances. The
collapse under a quantifier was not built: sending a record to `Float` changes
which atoms are free in the context, hence which a `let` generalizes, so the
class keeps record-freeness as a premise. Pinned generalization (`Tm` other than
`Unit`) is also out; both are stated in ADR 0037's amendment of 2026-11-30.

*As built (stage 7.9c, first part, `GoatCompleteRecs.v`).* The closed statement for records
without spread is not reached; the stage landed the cases that need no new unifier
argument, and measured what is left. `DoneQ_of_DoneW` reads a record-free core run as a
`DoneQ` with no equation. `DoneQ_proj` and `DoneQ_restrict` take a premise `DoneQ` whose type
is convertible to `{l : A | R}` and conclude the `DoneQ` of the projection (restriction): the
run unifies the premise's type with `{l : a | r}` over a fresh atom and row variable, the
extension sends them to `A` and `R`, and `unify_stepG` supplies the unifier's step at the
fragment. What a closed `infer_complete_records` still needs, in order: (1) the `ctyping`
rebuild over the fragment (`ctypingQ`), whose core cases (variable, constants, `program`,
call, `if`, the operators, `let`) are the `DoneW` cases of `GoatCompleteCoreW.v` restated on
`DoneQ`/`next_factsP`/`seq_Q`; (2) the record literal (an induction over `infer_fields`
that threads `seq_Q` through the fields), `con`, and `match` (`infer_arms`, `spn_declared`);
(3) the conversion from `typing`, which has to rename a derivation's record types to even
atoms and cannot use `psi` (a record under a quantifier changes which atoms a `let`
generalizes, as the 7.9b note records), so the class needs record types of the fragment as a
premise, as `ptyping` needs record-freeness; (4) the headline and the amendment. The two
cases here share most of their text; a factored "fresh atom and row, then unify" lemma is the
first cleanup once `con` and `match` (which also unify against a template over fresh atoms)
are written.

*As built (stage 7.9d, `GoatCompleteQKit.v`, `GoatCompleteQCases*.v`, `GoatCompleteQ.v`).* Item (1)
is done for the monomorphic core. `ctypingQ` is `ctyping` with `PQ` (even and in the fragment) in
place of `PEv`, so a record is an admissible premise or result type, no `Av` parameter (only the
generalizing `let` reads it), contexts that bind monotypes, plain conversion `teq` in place of
`teqD`, and an arithmetic premise that the operand is not a record when the operator's sort is
Numeric or Quot. `infer_complete_Q` states that from any state `QS` the run of the term is a
`DoneQ` whose type is convertible to the derivation's, for: variable at a monotype, constants,
numeral, `program` (function), call, `if`, `float(e)`, arithmetic, comparison, `let` of a
non-value, conversion, and the projection and restriction cases of 7.9c. `infer_complete_Q_closed`
runs it from the empty context. The cases share three bundles: `FrQ` (the result type's facts, with
`pack` splitting over its arrow), `QS` (a premise's start state, with `QS_next` as `next_factsP` and
`QS_fresh` for a fresh atom), and `Acc` (the accumulated step, equations and live sets, advanced by
`Acc_step` for a premise's run or a unifier call); `Q_unify_fresh_step` is the factored "fresh
atom, then unify" lemma. Closed under the global context; `GoatAssumptions.v` is unchanged.

What is left of statement A, in order: (a) the generalizing `let` (`C_Let`) and variables bound to
schemes: `var_sch_doneQ` needs presence images `Unit`, while `sch_leQ`'s instances allow `Unit` or
`Bool`, so the scheme case needs either that the class excludes `Bool` presence (the absent-entry
line, paused) or a lemma that conversion forces `Unit`; and `Av` returns with the generalization
bound, which must also bound the atoms of the held equations' types; (b) the record literal (an
induction over `infer_fields` threading `Acc_step` through the fields), `con` and `match`
(`infer_arms`, `spn_declared`); (c) the embedding of `ctyping` and `ptyping` into `ctypingQ`
(a lemma that their types are `PQ`) so the closed core and poly theorems become corollaries, then the
conversion from `typing` (records as a class premise); (d) the headline and the amendment.

*As built (stage 7.9e, `GoatCompleteQRec.v`, `GoatCompleteQTagLib.v`, `GoatCompleteQCon.v`,
`GoatCompleteQArms.v`, `GoatCompleteQMatch.v`).* Item (b) is done. `ctypingQ` gains `CQ_Rec`
(a method-free literal, its fields a mutual judgment `ftypingQ`), `CQ_Con` and `CQ_Match`
(its arms a mutual judgment `armsQ`), and `infer_complete_Q` becomes a mutual induction over
the three. The record case is an induction over `infer_fields` threading `Acc_step`, with
`DoneF` the field list's conclusion (`req` of the run's row, in place of `teq`). `con` and
`match` unify against a template over `nparams w` fresh atoms, which the single-atom
`QS_unify_fresh` cannot state; `QS_unify_fresh_list` is its form for a run of atoms
(`supds` sets them to the derivation's types, `Lx` adds them to the live set, `QS_fresh_list` and
`SemW_unfresh_list` extend and undo the state). A tag's payload is in the fragment, present and
live when the group's spine is (`pf_tag_payload`, `ps_tag_payload`, `ftv_tag_payload`), and the
spine's `spn` carries from the derivation's to the fresh atoms' because it depends only on the
spine's length (`spn_len`); no `gwf` premise is needed. `match` takes one more fresh atom for the
result type and runs `infer_arms`; the induction over the arms carries `ArmsCtx` (the parameters
and result type, in the fragment, live, convertible to the derivation's) and uses `Q_run0`,
`Q_unify_step`, `Acc_step` per arm, binding each arm's payload by `QS_bind`.

Not done in 7.9e, and why. The embedding of `ctyping` and `ptyping` into `ctypingQ` does not
exist as a plain lemma: those classes contain the generalizing `let` and variables at schemes,
which `ctypingQ` does not, so `infer_complete_core_closed` is not a corollary; only its
let-free part embeds, and that needs a syntactic "no `let` of a value" hypothesis on the term
and a bridge from `teqD` (the core's conversion) to `teq` for record-free types, neither
written. The conversion from `typing` and the closed record headline wait on the generalizing
`let` (item (a)) and these.

*As built (stage 7.9f, partial; `GoatCompleteSchQ.v`, `GoatCompleteQKit.v`, `GoatCompleteQCases6.v`, `GoatCompleteQ.v`).*
Item (a) is half done: variables at schemes are in, the generalizing `let` is not.

Done. `ctypingQ`'s `CQ_Var` reads a variable at an `instQ PQ` instance of any scheme the
derivation's context binds, and `Q_var` runs it. The run's entry is a monotype
(`Q_var_monorun`, the old proof) or a scheme (`Q_var_sch`: `sch_leQ_inst` turns the
derivation's instance into one of the comparison scheme, `instQ_cls` reads it on the run's
scheme, `var_sch_doneQ` instantiates). `QS` drops its `GMono` conjunct, since the run's
context may now bind schemes (`QS_bind`, `QS_next`, `QS_fresh` lose a line each).

The `Unit`/`Bool` gap is resolved by a class premise, not a lemma. `PresI` now says an instance
sends each quantified presence atom to `Unit`. A lemma that conversion forces `Unit` is false
as stated: `sch_leQ` compares schemes by instances, and a scheme `forall a. {l?a : F | r}` has
an instance at `Bool` that is a legitimate instance of any scheme above it; nothing in the
instance's type fixes the choice until `ps` is asked of the run's type, and `ps` is the
fragment. Nothing existing constructs a non-monotype `instQ` (`instQ_mono` is vacuous in
`PresI`), so the premise cost no proof; the generalizing `let`'s comparison
(`gen_monoT` read at `instQ`) has to produce `Unit`, which `ps S2 T'` gives.

Not done, with what it needs. The two blockers below are not proof effort; each changes the
class, so they are decisions.

- DECISION NEEDED (the bound `Av`). In `ctyping` the bound `Av` grows by the sibling types
  (`bg`), and the induction keeps `AvoidE (bg Av Gd T) L {} Sg`: the images of the live
  atoms stay inside it, so a generalizing `let`, which re-sorts its generalized atoms in the
  premise's environment, sees the same sorts on everything live. With equations that bound
  cannot be written from the rules. A premise that holds an equation (a variable at a
  scheme, `rh_t`) leaves the equation's field atoms live until a `let` or the top discharges
  it, and those atoms are the images of fields of an instance the sibling's inner
  derivation chose, which no enclosing rule's `bg` mentions (`(\y -> 1) x; let ..`: the
  instance of `x` is a premise of the call, not of the sequence). So "Av must also bound the
  atoms of the held equations' types" cannot be met by bounding judgment types. Options:
  (i) make avoidance a quantifier in the rule: `CQ_Let` takes, for every finite set `B` of
  atoms, a version of the premise (`T1`, `k`, `rk`, `Tm` as functions of `B`) whose
  generalized atoms avoid `B`; the induction picks `B` as the atoms of the images of the live
  set at the `let`, which includes the equations, and no other case changes. The cost moves
  to the conversion from `typing`, which must rename a derivation's bound atoms
  (`ptyping_ren` does this for `ptyping`), and `ctyping` stops embedding as it stands (it
  has one derivation, not one per `B`); (ii) keep a global `Av` that every rule bounds its
  types by (`ats T [<=] Av`) and extend it by the generalized atoms at each premise,
  which keeps `ctyping` embeddable up to those side conditions but threads `AvoidE`
  through every case of 7.9d and 7.9e. I would take (i); the owner decides.
- DECISION NEEDED (owned equations). `infer`'s `let` of a value splits the bound term's
  equations by `owned_h (apC s1 G)`: those on a presence atom free in the context are not
  discharged. The run generalizes the bound term's type
  with each such presence made `Bool` (`own_sub`) and holds `absent_req`, which `dis`
  accepts only if the presence ends `Bool`. Under a derivation whose presence is `Unit` that
  equation is `Bool = Unit` and `HOkC` fails, so completeness is false for a
  `let` that holds an owned equation. A `let` whose bound term holds an equation on a
  presence of a context variable arises in the fragment whenever a scheme with a quantified
  presence atom is used inside it and its instance reaches a context variable's type. The
  README's "spread-free programs hold no equations" is the intended exclusion, but it is a
  fact about programs from the empty context, and `QStmt` runs from any state. Options:
  (i) a class premise that no scheme (in the context or generalized by a `let`) quantifies a
  presence atom, plus the invariant that the run's types and contexts hold no presence
  variable (needs a lemma that the unifier's step introduces none, which `SemW` does not
  state), so the equations are `nil` and `dis_complete` is not needed at the `let`; (ii) the
  absent-entry line (`psA`, paused). I would take (i), and strengthen `DoneQ` with `H = nil`
  so the `let` reads it directly.

What the `let` case itself needs once those are decided: `gen_monoT` read at `instQ`
(`RowSorts` from `Drow` of the run's environment, `NNI` from `LiveG`'s `NL` and the sort
order, `PresI` from `ps`), `gen_mono_letT`'s frozen facts over the fragment (`rf` becomes
`pf`), the environment change `Dg = extr (ext Dd Vt k) Vr rk` on `LiveG`, `CIP` and the
state (`LiveG_env`, `CIT_env` have `PQ`-class analogues to write), `SemW_sid_after` for the
premise's step, and `QS_bind_sch` (`GOkP_cons`, `GLiveP_cons_sch`, `GPsP_cons_sch`,
`CIP_cons_sch`, all present). Items (c) and (d) wait on it: the embedding of `ctyping` has a
generalizing `let` in it, and only its let-free part embeds (it needs `nfT D T = T` on
record-free types for the `teqD`-to-`teq` bridge, and `instP` on a record-free scheme gives
`instQ`: `RowSorts` is vacuous at `s_rq = {}`, `NNI` because a record-free image is not a
record, `PresI` because a record-free body has no presence atom).

*As built (stage 7.9g, partial; `GoatCompleteNv.v`).*
The ratified terms (avoid-set quantifier in `CQ_Let`, no scheme quantifies a presence atom,
`DoneQ` with `H = nil`) are not yet in the induction. What is proved: `rh_t_nil`, a use of a
scheme none of whose fresh presence atoms is the presence of an entry of the body re-holds
no equation. That is the step from "no scheme quantifies a presence atom" to "the run's
equations are `nil`" at a variable.

Why the rest did not fit, so the next stage starts from it. The invariant "run types hold no
presence variable" is what keeps a `let`-generalized scheme from quantifying one (the
generalized atoms are the free atoms of the bound term's type, and a presence atom among
them would make the body's uses hold equations again). It is true, but its proof is a
statement about the unifier, not a fact `SemW` or `Pkg` carries, and the obvious induction
fails: `rewrite_row` binds a row variable to `l ^ p : a ; r'` with a fresh presence variable
`p`, so the unifier's intermediate substitutions hold presence variables, and only the
composition is free of them, because the other row's entry for `l` is present (`Unit`) and
`unify_t` then binds `p` to `Unit`. Proving it needs a measure on the pending presence
variables through `unify_r`'s rewrite step (the shape `rw_arm` and `unify_pres_aux`
already follow), not an induction on the final substitution. The same invariant must then
be in `FrQ` (each result type), in `QS` (the run's context) and in each case that calls
the unifier (call, `if`, operators, projection, restriction, `match`, tag construction),
and `DoneQ` loses its equation list (`H` becomes the literal `nil`, which removes `H1`, `H2`
from every case's patterns). I estimate the nv invariant at 400 to 600 lines and the
`DoneQ` change at 150 lines of churn before the `let` case itself (about 400 lines on the
old `GoatCompleteCoreW.v` model, with `gen_monoT` read at `instQ` and the avoid-set
quantifier). Item (c), the embedding of `ctyping`, waits on the `let` case.

*As built (stage 7.9g1; `GoatCompleteNvU.v`, `GoatCompleteDoneQ.v`, `GoatCompleteQKit.v`, the cases).*
The presence-free invariant is proved and threaded; the `let` case is stage 7.9g2.

What is proved. `nv T` says every presence of an entry of `T` is `Unit`; `NvS s` says `s`
sends every atom and row variable to an `nv` image. `rewrite_row_nv`: if the second row is
`nv` and `rewrite_row` returns the presence `P'`, the entry type `T'`, the rest `R'` and the
binding `s0`, then `T'` is `nv`, and every `NvS` substitution `sp` with `sp P' = Unit` makes
`sp . s0` an `NvS` substitution and `sp R'` `nv`. `unify_pres_unit` supplies `sp P' = Unit`
(the presence is `Bool`, which fails, `Unit`, or a variable the unifier binds to `Unit`). With
the binders of `bind_prop` and `bind_row` (all `NvS` on `nv` inputs, since `bool_sub` binds to
`Bool`, itself `nv`), the induction over the fuel gives: a success of `unify_t`, `unify_r`,
`unify_tD` or `unify_rD` on `nv` inputs has an `NvS` result. No derivation substitution is
needed, which is why it is shorter than `unify_pres_aux`.

Threading. `DoneQ` concludes `NvS s`, `nv T` and the held equations `nil`; `QS` carries
`GNvP`; `QS_next` and `Acc_step` take `NvS s`; `unify_stepQ` takes `nv` of both types and
returns `NvS s` (from the `unify_tD` success `unify_stepG` already returns). A variable at a
scheme reads the older `DoneQH` through `DoneQ_of_H`, with the run shown to hold no
equation by `rh_t_nil` at `nv_NoPres` of the instantiated body (`infer_var_nv`). No premise
stands in for a lemma: every case was cheaper to prove than to assume.

Size. The estimate was 400 to 600 lines for the invariant and 150 for the `DoneQ` change.
Measured: `GoatCompleteNvU.v` is about 550 lines (the unifier lemma itself about 300, the
rest context and presence bridges); the threading is a net change of -14 lines over 17 files
(472 insertions, 486 deletions), because dropping the equations removes more than the
invariant adds.

*As built (stage 7.9g2, partial; `GoatCompleteLetQ.v`, `GoatCompleteMonoT.v`).*
`CQ_Let` and its case are not in. Proved: `sat_er_loc`, `rkok_er_loc`, `LiveG_dd` and `CIP_env`
(the derivation's environment moves from `Dd` to `Dg = extr (ext Dd Vt k) Vr rk` and back when
the generalized atoms avoid what the state's images' representatives mention), `nv_noqpr` and
`PresI_nv`; and `gmT_inst_w`, the instance `gen_monoT` builds with its images named.

Findings for the next stage.
- No class premise on presences is needed: `nv Ta` makes `ps` hold under every substitution and
  the generalized body has no presence atom.
- The avoid-set `B` is the atoms of the images of the live set under `Sg`, rows included. After
  the premise's run the images of the old live atoms avoid `Vt` through `SIg` (`pf`, `ps` of
  `s1 x`), `er_ap_sub` and `SemW_F`; the context's atoms avoid it through `frozenE` and
  `pin_ctx`. `sat` and `rkok` read representatives, so `sat_er_loc` is the move.
- Blocker (DECISION NEEDED). `sch_leQ PQ` needs the comparison scheme's instance to be `PQ`.
  The instance `gen_monoT` builds has images `ap_typ st' sr' (erT (sT S2 b))`, and `pf` of that
  needs (i) `prf` of the derivation instance's row images, which `instAt` does not state
  (`EvR` only), and (ii) `pf` of `erT (sT S2 b)` for live `b`, which `LiveG` does not carry.
  Option A: `instAt` states `prf` of row images, and a `pf`-of-images clause joins `QS`/`SemW`
  (fresh images are `PQ` already; the unifier's extension needs a lemma). Option B: weaken the
  class to `EvT` and `lct 0` for scheme instances and prove `pf` of the run's instantiation
  from its scheme's body. I would take A.
- The `CIP` analogue of `CIT_frozen` (the derivation's context holds every atom the
  representatives of the run context's images mention, over `sfixU`/`GPsP`) is still to write.
- Item (c), the embedding of `ctyping` and `ptyping`, waits on the `let` case.

*As built (stage 7.9g3, partial; `GoatCompleteLetP.v`, `GoatCompleteLetM.v`).* `CQ_Let` and its case are not in.
Proved: `pf_img` and `teq_pf_er` (`teq` relates a `mu` only to a `mu` and reorders or erases only rows, so
conversion preserves whether a representative is in the fragment), which give `pf (erT (sT S b))` for the atoms
of a type in the fragment whose image is convertible to a `PQ` type; `CIP_frozen` (the `CIT_frozen` analogue, using
`GNvP` for the presence premise); `er_ap_lct`; `instAt` states `prf` of its row images; `gmT_inst_w` also names the
row images, and its closedness hypotheses are stated on representatives.

DECISION NEEDED (the ratified `pf`-of-live-images state clause is replaced by a derivation). `QS` and `SemW` need no
new clause, so the unifier's extension needs no new lemma (`Pkg` bounds atoms only, so such a lemma would mean
strengthening the 1,800-line unifier induction). The comparison reads `erT (sT S2 b)` only for `b` in the bound
term's type `Ta`; `pf_img` gets those from `ps S2 Ta` and `pf (erT (apT S2 Ta))`, which `teq_pf_er` gives from the
derivation's `PQ` type. Remaining for the case: `gen_monoQ` (`sch_leQ` from `gen_monoT` at
`Pt := EvT and lct 0 (erT _)`, `HPap` by `er_ap_lct`, then `PQ`, `prf`, `RowSorts`, `NNI`, `PresI` of the
instance by explicit formulas), `SemW_env` and `SemW_sid_after`, an avoid-set on `frv` as well as `ftv`,
`CQ_Let` with its case, then item (c).

*As built (stage 7.9g4; `GoatCompleteLetG.v`, `GoatCompleteLetH.v`, `GoatCompleteQLet.v`).* The generalizing `let` is in.

`CQ_Let` takes `T1`, `k`, `rk` and `Tm` as functions of a finite set `B` and states every premise for every `B`
(decision (i) of the 7.9f note). The induction reads it at `B = limgT Sg L LR ∪ limgR Sg L LR`. The premise's
derivation is in `LEnv`, the environment extended at `LVt` and `LVr`, and `QS_env` moves the state there because the
generalized atoms avoid `B`. `AvF` is the avoid-set on atoms and row variables (the `AvoidE` of the core, plus its
`frv` twin), `AvF_limg` keeps it across a step, and `SemW_av` moves the step back. `gen_mono_letQ` compares the
derivation's scheme with the run's as `sch_leQ PQ`: `gen_monoT` at `PL` (`EvT` with a closed representative; `HPap`
by `er_ap_lct`) gives the instance and its named images, which are `pf` by `pf_img`; `RowSorts` is `Drow`; `NNI`
comes from `NNL` and `finer_NQ`; `PresI` from `nv_noqpr` and `qpr_ap_mut`. The body runs from `QS_bind_sch` with the
extension `sfixS sc Sa`, and the result's step is `scomp s2 (scomp sid s1)` (`SemW_sid_after`).

Size: 217 lines in `GoatCompleteLetG.v`, 306 in `GoatCompleteLetH.v`, 254 in `GoatCompleteQLet.v`, against
the 400 estimated. Open: item (c), the embedding of `ptyping` into `ctypingQ`. It needs `ptyping_ctyping_n`
re-done for the `B`-indexed `let`, with `ctypingQ` invariant under pointwise-equal environments
(`denv_eq`) and equivalent contexts (`sch_mono` against an empty `gen`).

*As built (stage 7.9h; `GoatCompleteQPoly.v`).* Item (c) is in for `ptyping`: it embeds in `ctypingQ`.

`ptyping_ctypingQ` is `ptyping_ctyping_n` with `ctypingQ`'s rules. Two things differ. The `let` that generalizes is read
at every avoid-set `B`, so the swap that renames its generalized atoms to fresh even atoms must be a function of `B`.
`swap_poly` produced it by `exists`, which cannot define a function, so `swap_poly_f` takes the renamer as a
hypothesis (`swap_props`) and `swap_g` supplies one: `fresh_even_sig` picks the least even atom outside a set by
`constructive_indefinite_ground_description_nat`, `mk_rename_even_sig` is `mk_rename_even` with a witness in `Type`,
and the opaque proof still defines a function, so no axiom is needed. `let_swap` collects the facts the premises use
at a `B`. The variable case reads the instance as `instQ`: `pinst_instQ` shows `RowSorts` vacuous (no quantified
row), `NNI` from the instance's images being record-free, and `PresI` from `rf_no_qpr`.

Not needed, contrary to the 7.9g4 note: `ctypingQ` invariant under pointwise-equal environments and under equivalent
contexts. Each premise is moved on the `ptyping` side (`ptyping_pw` to the `LEnv` environment, `Dsupp_eq` for the
support, `ptyping_al` for the alpha-variant scheme) before the induction hypothesis applies, so the induction
hypothesis is always used at the environment the rule names. A `let` of a value whose type generalizes nothing
(`P_LetMono` at a generalizable value) is a `CQ_Let` with constant functions, its scheme equivalent to the monotype
by `sch_al_mono_gen`.

Corollaries. `closed_unpack` reads a closed `DoneQ` as the closed entry point's run (`Stable infer_closed_elab`,
`erase e' = e`, the live atoms' sort facts). `infer_complete_core_poly` is rederived from `infer_complete_Q_closed`
with an unchanged statement, and its old proof is deleted; `rf T'` comes from `pf T'` and `rf (apT S2 T')`
(`rf_of_pf_ap`). `infer_complete_records_poly` states the same for `ctypingQ d_any nil e T` with `pf T'` in place of
`rf T'`; it joins `GoatAssumptions.v` (32 entries, `parse_text_denotes_xid` last). `infer_complete_core_closed` stays:
`ctyping`'s `let` has one derivation at a fixed `Av`, so it does not embed, and `infer_complete_core_plain` rests on it.
Removing it would first need `rtyping` to embed in `ptyping`, which is a separate, smaller stage.

Size: 440 lines in `GoatCompleteQPoly.v` (the estimate was open), and a net 14 lines removed from `GoatCompletePolyConv.v`
(the old headline, 33 lines, removed; `swap_props` and `swap_poly_f`, 19 lines, added).

*As built (stage 7.9i; `GoatCompleteQPlain.v`, `GoatCompleteQTyping.v`).* Two items.

(1) `rtyping` embeds in `ptyping` (`rtyping_ptyping`: a variable is read at `sch_mono T`, whose `pinst` is the identity
substitution). `infer_complete_core_plain` moves to `GoatCompleteQPlain.v` and is `infer_complete_core_poly` applied
to `mtyping_rtyping`'s derivation at `psi T`; its statement is unchanged. Deleted, because nothing reads them any
more: `infer_complete_core` (the 600-line induction over `ctyping`) and `infer_complete_core_closed` with its examples
and `instP_mono`, and the lemmas only they used (`PEv_er`, `AvoidE_Avoid`, `Avoid_AvoidE`, `Live_rf`, `TOk_apC`,
`limg_chainC`, `CIT_ftv`, `fresh_notin_GdT`, `DoneW_const`), all in `GoatCompleteCoreW.v`; `rtyping_ctyping_n`,
`rtyping_ctyping` and `infer_complete_core_mono` in `GoatCompleteConv.v`; `ptyping_ctyping_n` and `ptyping_ctyping`
in `GoatCompletePolyConv.v`. Kept: `ctyping` and its lemmas (`GoatCompleteCore.v`, `GoatCompleteCtx*.v`), which
`ctypingQ`'s cases still use, and the swap lemmas `GoatCompleteQPoly.v` reads. The examples `core_identity` and
`core_comparison` run through `infer_complete_core_poly`. Net: 1,084 lines removed, 99 added.

(2) The conversion from `typing`. `qtyping` (mutual with `qftyping` and `qarms`) is the fragment of `typing` that
`ctypingQ` covers, written in `typing`'s own premises: `bin_sig`, `arms_wf`, `teq`, `no_meth`, a variable's `instQ`.
Each limit is a premise of one rule of the class, named where it is a definition: types in `PQ` (the types that
`QT_Num`, `QT_Abs`, `QT_App`, `QT_ToFloat`, `QT_Bin`, `QT_Proj`, `QT_Restrict`, `QT_Con`, `QT_Match` and `QT_Let`
invent), no `Bool` presence (`PresI`, inside `instQ`), conversion by `teq` only, a `let`
of a value that generalizes nothing (`NoGenLet`) and is a `QT_Let` rather than a `QT_LetMono`, and no rule for spread,
`letrec`, a method literal, `fold` or `unfold`. `qtyping_typing` shows the class is a restriction of `typing`;
`qtyping_ctypingQ` converts it, a `QT_Let` becoming a `CQ_Let` whose functions of the avoid-set are constant (the
generalized sets are empty, so the avoid-set premises hold vacuously), and `arms_wf` becoming the checker's
`arms_wf_b` (`arms_wf_b_complete`). `infer_complete_typing_records` is the headline, joining `GoatAssumptions.v`
(33 entries, `parse_text_denotes_xid` last). 292 lines.

DECISION NEEDED (the class stops at lets that do not generalize, and at types already even). A `let` that
generalizes records is a `ctypingQ` `CQ_Let` read at every avoid-set, so the derivation must be renamed to fresh even
atoms for each one, and `typing` derivations over non-even atoms need the same renaming at every binder. The class
carries no renaming, so both limits stay premises. Options: (a) build `qtyping_ren`, the rename-and-alpha machinery of
`ptyping` (`ptyping_ren`, `ptyping_al`, `swap_g`) over rows, tags and `match`; (b) leave them as named premises for
good. I chose to ship the class without renaming, because a premise that is false of some derivation (non-even
atoms) cannot be discharged by anything but (a).

*As built (stage 7.9j; `GoatCompleteQAnyRen.v`, `GoatCompleteQAny.v`, `GoatCompleteQAnyConv.v`, `GoatCompleteQAnyHead.v`).*
Option (a) of the 7.9i decision, in part. `atyping` is `qtyping` with `pf` in place of `PQ` (no evenness), monotype
contexts, and one `let` rule that reads its variable at the binding's type: a `T_LetMono` at a value, and a `T_Let`
that generalizes nothing, are both in it. `atyping_ren_mut` (about 150 lines, mutual over expressions, fields and arms)
renames along an involution of type and row atoms and moves to a pointwise equal environment, which also gives
`atyping_pw`. `atyping_ctypingQ_ev` is a size induction: a conversion chain collapses to one step (`atyping_anc`), each
rule swaps its invented type to even atoms (`swap_node`, one swap per node because a term's `forall x` premises may
name different atoms per `x`, so no global swap exists), and the sub-derivations move along it. Because the kinding
environment stays pointwise `d_any`, the swap never meets a sort. `infer_complete_typing_records_any` takes any closed
`atyping` derivation at any type (the root type is swapped and the substitution renamed back); `qtyping_atyping` makes
the 7.9i headline its corollary. Discharged: evenness of every invented type, `T_LetMono` at a value. Not discharged: a
`let` that generalizes (`NoGenLet`), which needs `instQ`'s row substitutions, `gen` and `ctypingQ`'s avoid-set functions
renamed. Size: about 1,000 lines in four files against the 2,000 estimate for the whole of (a); the generalizing `let`
is the other half.

*Design of stage 7.9k, the generalizing `let` (no Coq yet; found by reading the 7.9j files against `ptyping`'s).*
Four facts shape it, and the first changes the plan's estimate.

1. **Two involutions, not one.** `rx g` renames type atoms and row atoms by the same `g`. `CQ_Let` asks that every atom of
   `LVt` and of `LVr` avoid `B`, while the context's free type atoms and free row atoms stay fixed. Nothing in a `typing`
   derivation keeps the two namespaces apart, so an atom can be a free row variable of the context and a generalized type
   variable of the binding. One `g` must then fix it (as a row) and move it (as a type). The renaming has to be a pair
   `(gt, gr)` (`ren_typ`, `dperm`, `sat_ren` and `kres_ren` already take two functions), and `swap_ev` is run once per
   namespace. Every `rx g` lemma of `GoatCompleteQAnyRen.v` is restated for the pair.
2. **Contexts bind schemes.** A generalizing `let` binds `gen (pin_ctx Tm G) T1 k rk`, so `atyping` needs a variable rule
   over `instA` (an `instQ` whose images are `pf`/`prf` instead of even), contexts of `scheme`, renaming of a scheme
   (`rsch`: quantifiers, body and the `k`, `rk` functions), and `atyping_al`, the move between contexts whose schemes are
   alpha-variants (`ptyping_al` over rows). `CtxOf` goes away; `atyping_typing` and `qtyping_atyping` get shorter.
3. **The kinding environment is no longer `d_any`.** A `let`'s bound term is typed under `LEnv`, which has sorts and row
   kinds on the generalized atoms, so `denv_eq D d_any` becomes `Dsupp2 D N` (sort and row kind `Any` outside a finite even
   set `N`) and every swap fixes `N`. `LEnv` renames to `LEnv` of the renamed data (`ext_dren` with `extr`).
4. **Every variable node converts its instance.** The instance's images are swapped to even atoms (the swap covers the
   images too, as the quantified atoms that the body omits are free in the instance), giving `instQ PQ`; `NNI` and `PresI`
   are premises of `instA`, `RowSorts` of the scheme.

The `let` case then builds `T1f B = rx (gt_B, gr_B) T1`, `kf B = k . gt_B`, `rkf B = rk . gr_B`, `Tmf B` the renamed `Tm`,
moves the bound term's derivation along the pair (fixing `ftv_ctx G`, `frv_ctx G` and `N`), and moves the body's along the
same pair, through `atyping_al`, to the renamed scheme. `qtyping` then loses `NoGenLet`, its conversion goes through
`atyping`, and `infer_complete_typing_records` becomes the corollary of the `_any` headline. Estimate: about 2,000 lines
(Ren 700, Conv 700, swap and instance lemmas 300, Head 250), more than the 7.9j table's 2,000 for the whole of (a) had
left for this half.

*As built (stage 7.9k part A; `GoatCompleteQAnySch.v`, and `GoatCompleteQAnyRen.v`, `GoatCompleteQAny.v`, `GoatCompleteQAnyConv.v`,
`GoatCompleteQAnyHead.v` reworked).* The first half of the three-part split ratified on the 7.9k design: no generalizing `let`
yet, so the headline and the 34 entries are unchanged. `atyping` now ranges over contexts of schemes. A variable is read at an
`instA` instance: `instQ` with the images `pf`/`prf`, `RowSorts`, `NNI` and `PresI` kept, and no condition on the images'
atoms. `instA_instQ` moves an instance of an even type to the even instance `instQ` reads, by sending the images of the
quantified atoms the body omits to `Float` and the empty row. `rsch` renames a scheme (quantifiers, body, `k`, `rk`);
`sch_alA` and `ctx_alA` relate schemes with the same free atoms and the same instances; `atyping_al` moves a derivation between
contexts so related, and `ctx_alA_rctx` says the renamed context of an involution that fixes the context's free atoms is an
alpha-variant of it. The renaming is a pair `(gt, gr)` throughout (`rxp`, `instA_rsch`, `atyping_ren_mut`, `qpr_rxp` for
`PresI`); `rx g` is the diagonal and the single-involution lemmas the swap uses are its specializations. `CtxOf` is gone:
`atyping_typing` and `qtyping_atyping` read one context. A `let` that generalizes nothing keeps its `sch_mono` rule; the
body's derivation moves to `ctypingQ`'s empty `gen` by `atyping_al` (`sch_alA_gen_mono`). Size: 1,465 lines in the five
files against 997 before (+470), against the note's estimate of 700 for Ren and 300 for the swap and instance lemmas that
part A shares; `Dsupp2`, the paired swaps and the `let` case (parts B and C) are untouched.

*As built (stage 7.9k part B; `GoatCompleteQAny.v`, `GoatCompleteQAnyConv.v`, `GoatCompleteQAnyHead.v`).* The conversion's
invariant `denv_eq D d_any` is now `Dsupp2 D N`: sort and row kind `Any` outside a finite set `N` of even atoms. The induction
`CV` quantifies over `N`, so a sub-derivation can be converted under a larger set. Every swap is a pair `(gt, gr)`: `swap_set`
runs `mk_rename_even` once per namespace, `swap_ev` renames the type atoms of a type by `gt` and its row atoms by `gr`, and
`swap_node` also fixes the context's atoms, `N` and the node's own type (`FixP gt gr (gats G ∪ N)`). `dperm_eq` shows a pair
that fixes `N` leaves a `Dsupp2` environment pointwise equal, and `move_node`, `move_anc`, `move_bind` and `move_arms` take the
pair. Prepared for part C: `Dsupp2_LEnv` gives `Dsupp2 (LEnv ...) (N ∪ LVt ∪ LVr)` from even `LVt` and `LVr`, `Dsupp2_mono`
and `Dsupp2_eq` move between supports and equal environments, and the `let` case that generalizes nothing already converts
its bound term at `Dsupp2_eq` of the empty `LEnv`. Variable nodes need no swap (part A). The let case then converts the
bound term at `N ∪ LVt ∪ LVr` with the let's own pair `(gt_B, gr_B)` moving the derivation. Size: the five
7.9j/7.9k files went from 1,465 to 1,565 lines (+100). No change to the headline or the 34 entries.

*As built (stage 7.9k part C; `GoatCompleteQAnyLet.v`, and `GoatCompleteQAnyRen.v`, `GoatCompleteQAnyConv.v`, `GoatCompleteQAnyHead.v`,
`GoatCompleteQTyping.v` reworked).* `atyping` gains `AT_LetG`, the generalizing `let`: the bound term is typed under
`LEnv D G Tm T1 k rk` and the body under `gen (pin_ctx Tm G) T1 k rk`. `atyping_mono` (an induction over the class) moves
a derivation to an environment that refines sorts (`env_mono`: the new sort equals the old or the old is `Any`); it
subsumes `atyping_pw`. The design note's step "move the bound term along the pair under an equal environment" does not
hold when a generalized atom is also a non-`Any` atom of the support `N` (a nested `let` that generalizes an atom its
enclosing `let` generalized): the swap sends that atom to a fresh one, and the renamed environment reads the original
sort at the old name, which the swapped derivation read as `Any`. The renamed environment refines the swapped one, so
`atyping_mono` is the tool, and the swap need not fix `N`. The conversion is two swaps. `let_norm` moves the atoms
the scheme leaves free (the ones `Tm` or the context pins) to even atoms by one swap that fixes the context, `N` and the
`let`'s type `T2`, moving the bound term (`move_let_bound`) and the body (`move_let_body`) with it. Then for each
avoid-set `B`, `gtB` and `grB` (functions of `B`, from `mk_rename_even_sig2`, whose property `Rn` says the swap sends a
finite set to even atoms outside `B`, moves nothing else except back) send the generalized atoms to even atoms outside
`B`. The body keeps its derivation: `gen_al_swap` shows the renamed scheme has the same instances (`sch_alA`).
`cv_letG` is the `CQ_Let` case, applying the induction at `N ∪ LVt ∪ LVr` (`Dsupp2_LEnv`). `qtyping` loses `NoGenLet`; its
conversion is `qtyping_atyping` (`QT_Let` becomes `AT_LetG`), `infer_complete_typing_records` is a corollary of
`infer_complete_typing_records_any`, and `qtyping_ctypingQ` is deleted. The headline list stays at 34. Size: 1,565 lines in the
five 7.9j/7.9k files before, 1,814 after, plus 421 in the new file (670 in all); against the note's estimate of 2,000 for the half.

*As built (stage 7.10a; `GoatCompleteGrp.v`, `GoatCompleteQGrp.v`, `GoatCompleteQLetrec.v`, `GoatCompleteQAnyLetrec.v`, and
`GoatCompleteQ.v`, `GoatCompleteQTyping.v`, `GoatCompleteQAnyRen.v`, `GoatCompleteQAnyConv.v`, `GoatCompleteQAnyHead.v` extended).*
`ctypingQ`, `qtyping` and `atyping` each gain a rule for a function group, with the unit type as the pinning type so that
`LEnv`, `LVt`, `gen_rsch_equiv` and the avoid-set machinery of the `let` apply unchanged. The members are typed in
`LEnv D G typ_Unit (typ_Record R) k rk` with the group's name bound at `sch_mono (typ_Record R)`; the body reads
`gen (pin_ctx typ_Unit G) (typ_Record R) k rk`. `T_Letrec_unit` reads that as `T_Letrec` (the two environments and schemes
agree as sets). The run's case (`Q_letrec_core`) extends the state with one fresh atom per member (`QS_fresh_list`, as for a
tag's parameters), binds the name to `group_row`, runs the members (`QFields`), meets each with its variable
(`unify_grp_cpl`), and runs the body from the group's generalization; `gen_mono_ctxQ` is `gen_mono_letQ` for contexts without
a pin, because W generalizes the group over the context itself. Finding: W is complete on every function group in the
fragment. `unify_mem` tries the plain unifier first, and on types of the fragment it succeeds whenever the images agree
(`unify_stepQt`, from `unify_tD_complete_full`), so the fallback that puts coercions under a member's lambda is never needed
and `unify_grp` returns the members unchanged. No named premise and no DECISION NEEDED. The conversion's case (`cv_letrec`)
is `cv_letG` with the members' derivation moving as a derivation of fields (`move_rec_fields`). Size: 1,068 lines in four new
files, about 135 in the five extended ones. The headline list stays at 34.

*As built (phase 8, group split; `GoatGroupSplit.v`).* The checker types a run of functions by shared type variables, so a
member that no mention links to the others is typed as its own group where `Den` makes one `letrec`. The member side of the
equivalence is proved over `typing`, not through W: a binding whose scheme has no free variable is dropped from a derivation
whose term does not mention it (`typing_drop_closed_mut`, by the `T_Let`/`T_Letrec` pattern of `typing_ctx_le_mut`: the
generalized set of a `let` is the same with or without such a binding, so no `kup` is needed), the group's mono binding is
below such a scheme (`close_sch`, `mono_below_closed`), and so `group_member_apart` types the member in the group's context
alone at the type its row gives it. Steps one and two of the split/merge lemma are proved in `GoatGroupRestrict.v`: the members `A ++ B` retyped under the row
without the removed field (`group_restrict`; the group's name is read only by projection, so this restricts the record type, and
the induction `typing_restrict_mut` keeps the context's free variables fixed by binding the removed field's type under a fresh
name, dropped afterwards, so the generalized sets of every inner `let` and `letrec` are unchanged), and the member's derivation
moved from the whole row's environment to its own row's (`typing_own_row`, by `typing_tsubst_gen_mut` at the substitution that
sends the variables only the whole row has to `Float` and the empty row, which every sort and kind admits). `group_split_premises`
joins them. The proof of the file took 2 seconds to compile; `GoatGroupSplit.v` went from 815 seconds to 3 by taking `fsetdec` out
of the induction's contexts (small helper lemmas for the cofinite side conditions). Step three, the body forward, is proved in
`GoatGroupBody.v`, `GoatGroupRename.v` and `GoatGroupLetrec.v`: the rewrite `rn` of `m`'s projections to the inner name on a term
with its group name open (`split_body` on the bound term, tied by `open_split`), the induction `typing_rename_mut` (an instance of
the whole scheme restricts to an instance of each part, `inst_gen_sub`, so a use of the outer name at `l' <> l` is a use of the
outer scheme at the row without `l`, and a use at `l` one of the inner scheme), and `letrec_split_fwd` joining it to
`group_split_premises` with one decomposition of the row for the whole cofinite run (`row_app_len_inj`). `GoatGroupDen.v` shows
the shapes `bind_group` gives and states the result for `Den`'s own term (`den_group_split`). Step four, the converse, is proved under a disjointness premise on the generalized variables of the two rows rather than a
renaming apart (`GoatCompleteFresh.v`): the checker generalizes a member once every member it shares type variables with has been
inferred (`settle`), so a member it splits off shares none. `GoatGroupWiden.v` is the reverse of `group_restrict` (`group_widen`,
with `teqD_rows_ins` the converse of `teqD_rows_apart`); `GoatGroupSorts.v` moves each derivation to the whole group's environment
(`typing_wide_env`, by `typing_tsubst_gen_mut` with the variables only the whole row generalizes sent to `Float` and the empty row,
not the identity: a variable the inner row generalizes keeps the sort the ambient environment gave it in the outer derivation, so
the substitution drops it) and defines the joint sorts (`k_join`); `GoatGroupJoint.v` is `inst_wide`, an instance of a part's scheme
as an instance of the whole one; `GoatGroupUnrename.v` is the induction back (`typing_unrename_mut`, with `rn p' p l` undoing
`rn p p' l` by `rn_inv`); `GoatGroupMerge.v` assembles `letrec_split_bwd`, `letrec_split_bwd_typing` and `den_group_merge`. One
residual, the relabelling, is proved afterwards: the checker numbers the members of each of its groups afresh while
`den_group_split` and `den_group_merge` keep the whole group's positions, a label permutation of a group that typing does not
see. `GoatGroupRelabel.v` is `relabel_letrec_typing` (typing invariant under a renumbering one-to-one on the group's labels,
by `typing_relabel_mut`, with the group name's scheme changing only in the labels of its row), `GoatGroupRelabelIff.v` makes it an
equivalence for a map with an inverse (`relabel_letrec_iff`) and lets it act on a nested group's body (`letrec_body_map`), and
`GoatGroupRelabelDen.v` composes it with split and merge under two permutations of the natural numbers (`out_perm`,
`inn_perm`): `den_group_split_fresh` and `den_group_merge_fresh`. The files compile in 1 to 3 seconds each.

*As built (stage 7.10b; `GoatCompleteQObj.v`, and `GoatCompleteQTyping.v`, `GoatCompleteQAnyHead.v` extended).*
The estimate for methods assumed a method fragment that needs no recursive type. There is none. `T_Obj` gives every
method the shared receiver `Rs`, the literal's own row `R` with a tail, and asks `unroll_eq n T (Arrow (Record Rs) Rr)` for
the method's type `T`; `Rs` holds the entry `l : T` itself, so `T` has to contain itself and the equality needs an
`UE_unfold` or `UE_fold` step. `meths_flat` is `meths_shared` with `teq` for `unroll_eq`. `sz` counts a type's
constructors with an absent entry as nothing (`bw`), `teq_sz` shows `teq` keeps it, and `meths_flat_no_meth` follows: a
type `teq` to a function from a record that holds the type would be larger than itself, so a literal whose methods
meet the receiver without unrolling has no method field. `qtyping` gains `QT_Obj` (fields read through `fs_plain`,
`meths_flat` the named premise), `qtyping_typing` reads it as `T_Obj` (`meths_flat_shared`, `field_typing_unplain`),
and `qtyping_atyping` discharges it. `atyping` and `ctypingQ` gain no rule: nothing could reach it. **Where the line
falls.** Every object literal `typing` accepts has a method type that goes through `mu`, which `PQ` excludes, so all of
them belong to statement B (`fold`, `unfold`, `mu`, the knot-tying unifier, `tie_obj` against `meths_shared`). Not
proved: that two `pf` types that are `unroll_eq` are `teq`, which would make `meths_flat` the same premise as
`meths_shared` on the fragment. `GoatUnrollInv.v` (#608) does not give it: it characterizes `unroll_eq` by three
observations it preserves (`OU`, `OL l`, `OD l`; `unroll_eq_obs`, with `req_pres` and `obs_teqD`), which separate
types by which fields a receiver has but do not recover `teq`. It does prove the non-derivation of
`{...lit, x: 1}.a()` where `b` needs `y` (`shared_receiver_rejected`, `GoatMethods.v`). No W gap: W is not asked anything inside the fragment. Size: 129 lines in the
new file, about 15 in the two extended ones. The headline list stays at 34.

*As built (stage 7.10c; `GoatInfer.v`, `GoatInferUnify.v`, `GoatCompleteBind.v`, `GoatCompleteBindRow.v`,
`GoatCompleteRfRows.v`, `GoatCompleteAbsPreds.v`).* Finding 3 of the #720 note is fixed in W. `ftv_fld` and `frv_fld`
(and their `_row` forms) are the variables of a type's fields: `ftv_typ` and `frv_typ` without the presences of
`row_Maybe` entries. `ftv_live_row` and `frv_live_row` drop the presence too, so `bind_prop0` pushes a sort onto the
variables of the fields it reaches and never onto a presence variable, and `bind_row_fin` and `bind_row0` push over
`ftv_fld_row` and `frv_fld_row`. This is what Rust does: `constrain_row` sorts the field type and never the presence.
What it changes in the proofs: `frld`'s `row_Maybe` clause loses its two presence conjuncts (`sat D1 k (apT S P)`,
which was false for `P = Unit` at any sort that `Unit` fails, and `fld D1 S k P`), keeping the one that says an entry
`S` makes absent still has a field that satisfies the sort; `sat_ren_aux` and `sat_reach_aux` quantify over `ftv_fld`
and `frv_fld`; `ps_fld` holds at every sort, not only `Any` and `Eq`; `na_live_mut` reads `ftv_live T = ftv_fld T`;
`bind_row_fin_complete` and `bind_row_core_complete` ask the row-tail sort over `frv_fld_row` (`frv_fld_vren_in` carries
a row variable back through a renaming). The hypotheses `cmpb` and `old` stay over all of `ftv_row` and `frv_row`, which
is stronger than needed. Not done: `NN`, `Drow` and `NoRecordArith` are unchanged, so the model still sends no `Numeric`
atom to a record; findings 1 and 2 stand. The witness is in `checker/tests/presence_sort.rs`. It is not in the
differential corpus: the reader skips arithmetic on non-primitive operands, and `p + p` on an open record is one. The Coq
side is `GoatInferPresence.v`: `presence_not_live` and `push_sort_leaves_presence` show that the list `bind_prop0` pushes
a sort onto holds no presence variable and that `push_sort` leaves such a variable alone (atoms are opaque, so
`bind_prop0` cannot be evaluated on the witness). The headline list stays at 34.

*As built (stage 7.10d; `GoatCompleteRfRows.v`, `GoatCompleteBindA.v`, `GoatCompleteSchQ.v`).* Finding 2 of the #720 note, as
far as it can go without finding 1. `Drow` is the conjunction of two things, and `Drow_split` says so:
`DrowW D` (every row variable's sort is `Any`, `Eq`, `Numeric` or `Quot`, which `RowSort` names) and `NR D` (no row
variable has an `NQ` sort). The first is the widening, and the lemma layer is now stated at it: `DrowW_rupd`,
`DrowW_join`, `push_sort_drowW`, `push_sort_r_drowW` (any `RowSort k`), `rw_shapeW` and `rw_shapeAW` (the `rk_join`
and `rewrite_row` cases), and `RowSortsW` for a scheme's quantified rows. The invariant on images is `NQRowImg`: a row
variable of sort `Numeric` or `Quot` is sent to a row that satisfies the sort (`rsat`: every present field does), and
`KR_NQRowImg` shows `KR` already gives it, so the widening adds no premise on the substitution. What stays narrow, and
why: `NR`. The only place a row's sort becomes the sort of something else is `rewrite_row` at a row variable that does
not lack the label, which gives the fresh field variable the row's sort (`upd D (ea (S n)) (rk_sort K)`); with an `NQ`
row that variable is an `NQ` atom, and `NN` then asks an image for it that nothing supplies. So `rw_shapeW`'s `NQ`
clause and its preservation of `NR` both read `NR D`, and `rw_shape`, `rw_shapeA` (the statements the three consumers in
`GoatCompleteRfRows.v`, `GoatCompleteArmA.v` and `GoatCompleteBindA.v` use) are corollaries at `Drow`. The chains
(`SemG`, `SemC`, `Dsrt`, `instQ`) keep `Drow` and `RowSorts` for that reason; `RowSorts_split` splits the scheme side
the same way. Widening them is not a separate step: it is finding 1, because dropping `NR` from `Dsrt` is the same
change as giving the fresh `NQ` field atoms an image invariant in `NN`. Checked against Rust: `constrain_row` puts
`kind` on a row variable with `add_kind` and on each field type with `constrain_kind`, and never on a presence, as
`rewrite_row` does. No Rust change. The headline list stays at 34.

*As built (stage 7.10e; `GoatCompleteBind.v`, `GoatCompleteBindRow.v`, `GoatCompleteRfRows.v`, the chain from `GoatCompleteLive.v` to `GoatCompleteQAnyHead.v`).*
Arithmetic on a record (#720) is closed: `NoRecordArith`, `NNI`, `NNL` and `NN` are gone from `qtyping`, `atyping`, `ctypingQ`,
`instQ`, `LiveG` and the fresh-atom lemmas, so `infer_complete_records_poly`, `infer_complete_typing_records` and
`infer_complete_typing_records_any` no longer carry them. Three things made that possible, none of them a new premise.
(1) *`NN` is not needed once the record case takes the sorted route.* `KR` already gives an atom of sort `Numeric` or `Quot` an
image that satisfies the sort (`KR_NQ_img`; for a record `sat` reads `rsat`, every present field satisfies the sort), and the fresh
field atoms that `push_sort` and `rewrite_row` make at that sort get as their image the field of the record the old atom is sent to,
which `push_sort_complete` and `rewrite_row_complete` already supply. So `Dsrt D Sg` is `DrowW D`, with `RowSort` (`Any`, `Eq`,
`Numeric`, `Quot`; `Literal` is excluded so the row sorts stay comparable with every sort a record can push) on each row variable,
and `pkg_bind_prop` sends an atom of sort `Any`, `Eq`, `Numeric` or `Quot` through `pkg_bind_prop_ae` (the `bind_prop0` route that
pushes the sort onto `ftv_fld`), keeping the scalar case (`pkg_bind_prop_nl`) for `Literal` only. (2) *A `Literal` field atom pushed
to `Quot` is bound to `Float`.* `finer_b` leaves `Literal` and `Quot` incomparable, so `push_sort` takes its third branch there
(`sbT b typ_Float`), which `push_sort_complete` already proves complete (`quot_literal_float`). `push_sort_shape` states the shape
(`sT sp x` is a variable or `Float`), the `cmpb` premise of `bind_prop0_sorted_complete` and `bind_row_fin_complete` on field atoms is
gone, and `RenN`, `vren`, `lcb_ap_varF`, `ftv_renF` and `sat_ren_aux` allow `Float` as an image; `pkg_close_T`/`_R` and
`ren_ap_T`/`_R` carry it (a closed type satisfies `pf`, `atT`, `ps` trivially). (3) *The chain drops `NR`.* `Dsrt`, `SemG`, `SemC`,
`instQ` (`RowSorts`) and `rw_shapeW` say `DrowW` and `RowSort`; the `rewrite_row` case no longer has the fresh `NQ` field variable
that `NN` could not give an image. `LiveG` loses its `NNL` conjunct and `LiveG_fresh`, `QS_fresh`, `Q_unify_fresh_step` and the
fresh-atom cases lose their `NQ k -> forall R, U <> typ_Record R` premise. Residual: none for statement A. The absent-entry line
(`GoatCompleteBindA.v`, `GoatCompleteArmA.v`, `GoatCompleteAbsPreds.v`, `GoatCompletePsAUnify.v`) is paused and keeps the narrow
conditions under their own names (`GoatCompleteSortsA.v`: `DrowA`, `NNA`, `DsrtA`, `NRA`): its field predicate `af` reads the sort
at `Eq`, so widening it is part of that line's own work (#756), and its `PkgA` states `DrowW` of the new environment. Checked against
Rust: `constrain_row` and `constrain_kind` push the sort onto a record's fields and row variable, and a `Literal` atom constrained
to `Quot` is unified with `Float`. No Rust change. The headline list stays at 34.

**What is left of statement A**, in order, with rough sizes (lines of Coq; the 7.9d to 7.9i stages ran 100 to 450 lines
a file):

| Item | What it needs | Size |
| --- | --- | ---: |
| Spread, `Bool` presence and absent entries | The paused absent-entry line (epic #741, P4 #756): `T_Spread`, `T_SpreadL`, `teqD`'s erasure steps, `row_Maybe` in the fragment (`pf`, `PQ`, `instQ`'s `PresI`), and the 7.8l hypotheses (`side_blocks_absent` and the others) | 3,000 or more |
| Arithmetic on a record (#720) | Done in stage 7.10e (below): `NN`, `NNL`, `NNI` and `NoRecordArith` are gone, `Drow` is `DrowW` throughout the chain, and a `Numeric` or `Quot` atom may be sent to a record | done |
| `letrec` (`T_Letrec`) | Done in stage 7.10a (below) | done |
| Methods and objects (`T_Obj`, `meths_shared`) | Done in stage 7.10b as far as the fragment goes: every object literal needs `mu`, so the rest is statement B (below) | done |
| Knots, coercions, statement B | `fold`, `unfold`, `mu`, `coerce_dec`, `unify_grp` against `T_Letrec`, and the object literal (`tie_obj` against `meths_shared`) (section 6) | 2,500 to 3,500 |
| `infer_complete_plain` | The statement over `typing` with exactly the surviving limits as named premises of the derivation, and the amendment | 300 |


*As built (stage 7.1 audit, record labels, #632; `GoatDefs.v`, `GoatInfer.v`, `GoatInferW.v`, and the files that case on
`T_Record`, `T_Obj` or `fn_group`).* The audit of the rules against the checker found one more rule that derived what the checker
rejects: a record literal with a repeated label (`checker/src/lower.rs`, "duplicate field"). The README had recorded it as a
lowering side condition outside the calculus, which is the gap statement A cannot carry as a premise, so the rules narrow.

- `T_Record` and `T_Obj` gain `NoDup (fs_labels fs)`. The method markers already ride through substitution, opening and
  stepping as `marks`, and `labels_marks` reads the labels off them, so those lemmas needed one line each.
- A `letrec` group unrolls to a record literal, and `fn_group` allowed any labels, so preservation of `st_letrec` would have
  broken. `fg_cons` now also asks `~ In l (fs_labels fs)`; the checker labels a group's members by position, so nothing is
  lost. `is_fn_group` is the same test as a boolean.
- W accepted a duplicate literal (`infer` on `e_rec fs` ran its fields). It now returns `None` unless `nodup_b (fs_labels fs)`,
  the test `match` already uses for its tags. Soundness reads the test through `nodup_b_sound`; completeness proves it with
  `nodup_b_complete` in `Q_rec`, from a `NoDup` premise that `N_Record`, `N_Obj`, `QT_Rec`, `QT_Obj`, `AT_Rec` and `CQ_Rec`
  each carry. No theorem of the headline list changed its statement; the list stays at 34.
- Record arithmetic, spread and restrict build a literal from a literal's fields, so `rec_zip_labels`, `labels_replace` and
  `nodup_labels_drop` show the result's labels stay distinct.
- The differential corpus reader skips a program the checker rejects while lowering, so no hand-written entry was added: a
  duplicate-label program never reaches either side.

*Scoping note on arithmetic on a record (#720; no proof change).* Three findings from reading the
code, before any proof is written.

1. *`NN` has no local fix.* `NN D S` (`GoatCompleteRfRows.v`) is consumed at about 50 sites in 17 files
   (`pkg_bind_prop_nl`, `pkg_bind_prop_ae`, `rw_shape`, the `LiveG` clause `NNL`, `instQ`'s `NNI`,
   and the `(NQ k -> forall R, U <> typ_Record R)` premise of every `QCases*`/`QKit` fresh-atom lemma).
   Binding a `Numeric` or `Quot` atom to a record cannot reuse the scalar case of `pkg_bind_prop_nl`
   ("no sort is pushed, because a scalar has no variable"). It needs the `pkg_bind_prop_ae` route
   (`bind_prop0_sorted_complete`) at sort `k`, and that route creates fresh atoms of sort `k` for the
   field variables, so the new atoms are themselves `NQ` and need their images to be numeric records
   or scalars.
2. *`Drow` must widen.* `push_sort_r` renames a row variable under a record bound to a `Numeric`
   atom to a fresh row variable of sort `Numeric` (or `Quot`). `Drow`, `RowSorts` and `Drow_rupd`
   admit only `Any` and `Eq` row sorts, so every one of the 80 uses of `Drow` and `RowSorts` in 20
   files changes with them, and so does the `rk_join` case in `rewrite_row`.
3. *W and the calculus disagreed on a record with a presence variable. Fixed (stage 7.10c,
   below).* `bind_prop0` and `bind_row_fin` pushed the sort onto `ftv_live`, which for
   `row_Maybe l P T R` included the presence variable `P` when `P` was not already absent. A
   `Numeric` atom bound to such a record therefore gave `P` sort `Numeric`, and `P` could then be
   bound only to `Unit` or `Bool`, neither of which is `Numeric`, so W rejected. The calculus
   accepts it: `rsat` for `row_Maybe` asks `P = Bool \/ sat D k T`, which reads the field and
   never `P`'s own sort, and the Rust checker never puts a sort on a presence variable
   (`constrain_row` in `unify/src/unifier.rs`). The witness `f = program(p) do a = p + p; b = p.x;
   if true then p else {x: 1} done done` checks in Rust with `f : ({x: Int}) -> {x: Int}`.

A first slice, if taken: records whose rows are closed (`row_Ext` and `row_Empty` only) with `NN`
weakened to "an `NQ` atom is sent to no record with a row variable", `NoRecordArith` and `NNI`
weakened to the same. It still needs finding 1 and the fresh-atom clause. The architect's review
of this note adds that the closed-row slice still needs finding 2 (widening `Drow` to `Numeric`
and `Quot` row sorts), so the slice is no cheaper than the note first said; with finding 3 fixed,
findings 1 and 2 are what stand between the model and `#720`.

## 5. Staged PR plan

Sizes are estimates in lines of Coq (Rust or YAML where stated), counting churn in
the files a signature change touches. Stages 7.1 to 7.4 change the rules or W and
are gated by ADR 0037 (they change `GoatDefs.v` or `GoatInfer*.v` and carry
proofs); 7.10 is independent of all of them.

| Stage | Content | Size | Depends on |
| --- | --- | ---: | --- |
| 7.0 | this note | docs | none |
| 7.1 | Tighten `T_Let` with the pin premise; audit every other rule for a side condition looser than the checker (`T_Letrec`'s sort function `k`, `T_Num`, `T_Spread`'s presence, `T_Match`'s defaults, and a record literal's labels, done in #632) and record the audit in the README; re-prove the substitution lemma and W's `let` case against the premise | ~250 | none |
| 7.2 | Row kinding environment (`rden`: a sort on each row variable, `Eq` and a set of absent labels), covering #564 and Q4-B together: extend `sat`, `kres`, `inst` and `casch_inst` to row variables; `T_Spread` and `T_Restrict` use `lacks` of a row variable; W carries the sets in `rewrite_row` | ~1,300 | none |
| 7.3 | Sort propagation, #623: `unify_t`, `unify_r`, `unify_k` and `unify_co` return the updated environment; adds the five hand-written programs to the corpus | ~900 | 7.2 (they share the row environment) |
| 7.4 | `sat_b` is complete: `sat_b D k T = true <-> sat D k T`, adding the `mu` and `Grp` cases, so the stub is gone; the corpus reader's tag programs run through it as phase 3's corpus work lands | ~350 | 7.2 (the iff covers row tails) |
| 7.5 | L0 and L1: fuel monotonicity, `ctx_le`, `typing_ctx_le`, `gen_mono` | ~1,150 | 7.1, 7.3 |
| 7.6 | L2: types, rows with scoped labels and presence, sorts (mu-free) | ~2,000 | 7.3, 7.5 |
| 7.7 | L3 for the core: variables, constants, `program`, call, `let`, `letrec`, `if`, operators, comparison | ~1,500 | 7.6 |
| 7.8 | L3 for records, spread, restrict, tags and `match` | ~1,200 | 7.7 |
| 7.9 | Close statement A: `infer_complete_plain`, the corollaries, `GoatAssumptions.v` (the list grows by 1), the README and ADR 0037 amendment (what is proved, the section 3 table), the corpus skip counts, `make differential` unchanged | ~300 | 7.8 |
| 7.10a | Fuzz step 1: the driver's `--serve` mode, the `coq.yml` upload of the extracted W (section 7c) | ~200 | none |
| 7.10b | Fuzz step 2: the bolero target and the byte-driven generators | ~500 Rust | 7.10a |
| 7.10c | Fuzz step 3: the nightly job, the planted-divergence self-test, the allowlist, docs | ~150 | 7.10b |
| 7.11 | Statement B: knots, coercions and methods (section 6); optional, decided by owner question 1 | ~2,500 to 3,500 | 7.9 |

Order. 7.10a to c can start today and run beside everything else; they pay for
themselves early because the fuzzer finds gap classes the corpus does not. 7.1 is
first on the proof side (a rule change before any completeness lemma mentions the
rule). 7.2, 7.3, 7.4 are a chain: each leans on the row environment and the
reworked unifier signature of the one before. 7.5 can begin once 7.3's signature
is fixed. 7.6 to 7.9 are a chain. Total for statement A (7.1 and 7.2 to 7.9):
about 9,000 lines of Coq, of which the unifier lemmas (7.6) and the row
environment (7.2) are the risk. For scale: `GoatInferSound.v`, the whole
soundness proof, is 1,581 lines, and the whole W development is about 4,000.

## 6. Statement B: what the recursive types need

Statement A skips every program that needs a `mu`, which is the point of splitting
it off. Statement B needs three pieces beyond A:

1. **The unifier is complete for `unroll_eq`.** `unify_k_sound` says a successful
   run gives `s T1 ~~[m] s T2` for some `m`; completeness is the converse for
   some `m`, and it is not a routine extension. Unification of regular trees (the
   checker's equi-recursive types) is unitary (Courcelle 1983). The calculus's
   equality is the finite-budget iso-recursive one, `unroll_eq`, whose chains may
   unfold on either side. I know of no principal-type result for it, and the
   non-unitary case is real: a variable meeting a recursive type can bind to the
   knot or to its unrolling, and the two choices give incomparable elaborations
   when a coercion must follow. The stage opens with a spike (a pen-and-paper
   statement and a counter-example search over small terms, about a week) before
   committing lines. If the spike finds two incomparable principal candidates,
   statement B weakens to "W accepts, with a type of which some derivation's type
   is an instance up to `unroll_eq`", which keeps the typable-if-and-only-if
   corollary and drops uniqueness.
2. **`unroll_eqb` is complete** (or is replaced by a coinductive equality `T ~ T'`
   with `unroll_eq n T T' -> T ~ T'`, plus the reverse direction for guarded
   types): the bounded search W uses must find a chain whenever one exists.
3. **Coercions and methods.** `coerce_dec` produces exactly the head coercions a
   derivation has; `tie_obj` and `T_Obj`'s `meths_shared` agree on the shared
   receiver; `unify_grp` agrees with `T_Letrec` on a group.

Two residuals of stage 7.6d belong to this tier, ratified on the 7.6d review:
`nfT` does not go under `mu` or a tag group (a binder's body has bound indices
`rlacksD` cannot read), so an absent entry inside a recursive type or a tag
payload converts as plain `teq` does; and method literals and the members of a
recursive group still meet their slots through the plain `unify_t`, because a
method's type is related to its slot's by `unroll_eq`, which has no environment.
The group arm of `unify_tD` hands its payload to `unify_t` for the same reason, so
statement A's completeness for tag groups (the 7.6e adaptation) needs the plain
unifier's completeness beside the environment-reading one.

If the spike's result or the cost is bad, ADR 0037's amendment records that
completeness holds on the plain fragment (statement A) and is measured, not
proved, for recursive types, as decision 6 accepts. That is owner question 1.

### 6.1 Stage 7.12: the recursive-type refusals of #606

Measured on `origin/main` at 63fe69f1 (`make -C proofs -j1 ci`, then the driver on
`_differential/corpus.tsv`, 51,736 lines): 5,801 recursive-type programs (modes
`R` and `K`), 5,786 compared with 0 mismatches, **15 refused**. #606's table counted 11
when it was written; the corpus has grown and the refusals have moved, so this
section restates them by cause. Line numbers are lines of that `corpus.tsv`.

| Class | Lines | Count | What W does today |
| --- | --- | --- | --- |
| Row knot (`K`): a method `program(self) do {...self, x: ...} done` in a record that also calls it, or a function applied to a record holding itself | 10, 22, 476, 507, 508, 557, 560, 561, 569, 570, 571, 584, 587 | 13 | `unify_kr` refuses a row variable that occurs in the other row (`occR`), so the type that `self` needs (a record whose method returns that record) is never built |
| A group's payload meets its letrec slot through the plain `unify_t` (`R`) | 86, 87 | 2 | `f = program(xs) do match xs do Next(n) then f(n) done done` needs the slot variable bound to `mu m. Next(m)`; `unify_t` has no knot, and the group arm of `unify_tD` hands its payload to `unify_t` for the same reason (section 6, residuals) |

The issue's 11 programs are not re-identified one for one: its numbering predates the
corpus's growth, and the driver reports only that a program is refused, not why. The
causes below come from reading the programs and the unifier, and steps 3 to 5
are the issue's three changes, unmeasured until step 2 lets the row-knot programs
reach `coerce_dec` (the issue's own prototype found the row knot alone changes no
compared count, because `coerce_dec` then refuses a difference below a record with
an open row).

**Order.**

1. *Slot knots (done).* A letrec member whose parameter meets its slot one
   unrolling away (lines 86 and 87 of the baseline, and one more row-knot
   program) is taken to the slot's type by `unify_mem_par` (`GoatInferW.v`):
   the coercions from the slot's parameter to the member's are written at each
   use of the parameter (`param_co`, `GoatCoParam.v`), so `erase` is unchanged
   and the owner's weaker-`erase` change (3a) is not needed here. What makes
   it sound is one rule change: `is_gen_value` holds of `unfold v` for a value
   `v`, as it does of `fold v`, so `typing_subst` may put `unfold y` for the
   parameter. The rules then generalize a `let` whose binding is an `unfold`
   of a value; only elaborated terms contain one. Counts: refused 15 before,
   12 after; compared 5,786 before, 5,789 after; 0 mismatches.
2. *Row knot in `unify_kr` (design; not yet implemented).* The case is
   `unify_kr (row_Var r) R2` with `occR r R2`, which `bind_row_core` refuses.
   It reduces to the type knot `bind_k` already proves, with no row binder in
   the calculus (`mu` binds a type): when every mention of `r` in `R2 = (l: T | r2)`
   is the tail of one record prefix `S` (a method's `self` and the record
   `{...self, x: e}` it returns share their prefix), pick a fresh type variable
   `a` and bind
   - `a := knot a {S | l: T[{S | r} := a] | r2}`, through `bind_k` (so its guard
     and sort checks apply), and
   - `r := (l: T[{S | r} := a] | r2)`.
   Then `s r` is `(l: T'[K] | r2)` and `s R2` is `(l: T'[unroll K] | r2)` for
   `K = s a`, which `unroll_row 1` relates, so `unify_k_sound` keeps its
   statement. What the proof adds beyond `bind_k_sound` is the row half of
   `bind_row_fin` (the sort pushed onto the fields' type variables, the kind
   and `lacks` of `r` carried to `r2`, `OkS` for a row image that holds a knot),
   and the guard invariants of `GoatInferGuard.v` for it; I estimate 600 to 900
   lines. A prefix that differs between mentions, or a mention as the tail
   itself, stays refused (an infinite row, not a regular one). Whether the
   presence-carrying rows (`row_Maybe`) that `{...self, ...}` produces keep a
   common prefix is the open point; it is checkable on the corpus by printing
   the two rows at the refusal, which needs the refusal reasons the driver
   lacks today.
3. *Deep coercion (change 1 of the issue).* Three designs, in the order I would
   try them.
   - A *parameter* below an arrow needs no weaker `erase`: `param_co` (step 1,
     done) writes the coercion at each use of the parameter, and `unfold y` is a
     syntactic value (`is_gen_value`), so `typing_subst` applies.
   - A *record field* does not have that escape. The value to coerce is an
     arbitrary term `e : {l: T | r}` wanted at `{l: T' | r}`, not a variable the
     body mentions, and the only term of the wanted type that can be built from
     `e` is `{...e, l: coerce (e.l)}` (a spread handles the unknown tail `r`).
     Its `erase` is `{...e, l: e.l}`, not `e`. So this case needs (a) below.
   - (a) *Write the spread in W, relate through a weaker `erase`.* Analysed in
     detail; it does not work as a pure change to `erase`. The wrapper
     `let x = e in {...x, l: C(x.l)}` can be recognized by `erase` (its
     coercion `C` is nonempty, so no source term matches). But as it evaluates
     it passes through terms that no `erase` clause can map back to `e`:
     after `C` has stepped away, `{...v, l: w}` is a spread that a source
     program can also write, so `erase` must keep it, and the simulation
     `erase e'` equals the source term at every step fails. The relation
     between an elaborated and a source term would have to become a
     bisimulation up to the wrapper rather than the function `erase`, which
     changes `erase_step`, `erase_traps`, `erase_converse` and every
     theorem built on them (the T3 corollaries, `GoatDen*`).
   - (b) is therefore the route: a term form that erases to its argument and
     whose single step does the rebuilding, so `erase` stays a function and
     every step of it is a stutter. Cost, measured by grep: `e_unfold` and the
     term induction scheme occur in 35 proof files; the new form needs a deep
     coercion descriptor (record field, function argument and result, fold,
     unfold) with a typing relation `dchain`, a step relation, progress and
     preservation cases, and an `erase` clause. Estimate 2,000 to 3,000 lines,
     and it touches `goat.ott` (so `Goat_ott.v` is regenerated), `GoatMeta`,
     `GoatSound`, `GoatClose`, `GoatElab*`, `GoatDen*` and the statement A
     `GoatComplete*` files that case on terms. It should be done by one
     owner of those files at a time.
   - (c) *A different knot placement* (bind the variable to the unrolled side so
     no coercion arises). Cheapest if it works, but a variable can meet two
     different unrollings in one run, so it is not complete; kept only as an
     optimisation of (a).
4. *Two mus for one regular tree (`step(ball).x`).* A coinductive equality in
   `unify_k` with assumed pairs. Its spec must be stronger than `unroll_eq`
   (no finite `n` relates the two mus), so `unify_k_sound` ends in a new
   `bisim` relation and `coerce_typing` takes `bisim` where it takes `unroll_eq`.
   `bisim` is also what statement B's `T_Fold`-through-`T_Obj` equations need.
5. *A fold around a lambda (change 3 of the issue).* `fn_group` asks each member
   to be `e_abs`. Admitting `e_fold (e_abs _)` changes `fn_group` (GoatDefs.v),
   the letrec step rule, `GoatCompleteGrp*` and the checker's own
   elaboration. Do it last, and only if a program still needs it after step 4.

**Sequencing (owner and coordinator decision, 2026-12-05).** Steps 2 (row knot)
and 4 (bisim conversion) move no compared count without step 3, and step 3
needs the new term form of 3(b), a 2,000 to 3,000 line constructor addition
across about 35 proof files. It is deferred until statement A's induction has
landed, then runs as one exclusive slice, because it cannot share the
`GoatComplete*` files with that work. Steps 2 and 4 follow it.

**Rules that change.** None of steps 1, 2, 3(a), 4 changes which programs the
typing rules accept; they change W and its spec. Step 3(b) and step 5 change the
rules and say so in their PRs.

**Skip counts.** Refused: 15 before any step; each step's PR states the count
it leaves (target 0). Nothing moved in the PR that adds this section.

**DECISION NEEDED (owner).** Step 3: (a) weakens "`erase e'` is `e`" to "equal up
to eta of a coercion lambda", which is the statement the elaboration theorem and
the source-program reading of T3 rest on. I recommend (a), because it leaves the
rules and every completeness proof alone, but the weaker statement is a change to
what the headline theorem says about elaboration, so it is the owner's call.

## 7. The nightly fuzz differential

### 7a What it compares

Programs a fuzzer generates, through the Rust checker and through the extracted
W, with the same oracle the per-PR corpus uses: acceptance, and for an accepted
program the inferred type up to renaming of variables (the driver's existing
comparison, a bisimulation with assumed pairs for recursive types). A program
outside the fragment (the corpus reader's skips) is not compared. A program the
checker accepts and W rejects, or the reverse, or two types that differ, fails the
target.

### 7b Why a long-lived child process, not a file

Two designs were weighed.

- **Dump, then compare (rejected).** The bolero target writes each program's
  corpus line to a file; after the budget the OCaml driver reads the file. It is
  simple, but bolero's coverage guidance and shrinking see only the Rust side, so
  a disagreement is found after the run, unminimized, and the fuzzer never steers
  toward programs W is bad at.
- **A serve loop (chosen).** The bolero target spawns the extracted driver once, as
  a child process, and exchanges one line per program on its stdin and stdout. A
  disagreement panics inside `for_each`, so bolero minimizes the input and saves
  it under `tests/__fuzz__/<target>/crashes/` exactly like the existing targets,
  and the existing `Upload crashes` and `report` steps handle the rest. Cost: one
  pipe round trip per input (tens of microseconds), small against the checker.

### 7c Pieces

**The driver gets a `--serve` mode** (`differential/driver.ml`). It reads one line
in the corpus format (`MODE <TAB> SEXP <TAB> VERDICT`) and writes one reply:
`OK`, `SKIP <reason>` (a mode W's comparison skips, such as a recursive type W
refuses), or `MISMATCH <detail>`. The comparison code is the same function the
batch run uses. A watchdog (`Unix.setitimer`) turns a run longer than 10 seconds
into `SLOW`, which the target logs and does not fail on: a W that runs out of
patience is a different finding from a wrong answer, and the fuel (100,000) is
the proof's `exists fuel` made concrete.

**The extracted W reaches the nightly job as an artifact.** The nightly job runs
on `ubuntu-latest` (the existing exception to the self-hosted rule, which this
plan keeps) and cannot build the 1 GB Rocq switch. `coq.yml` already runs `make
-C proofs ci` on the self-hosted runner on every push to `master` that touches
what the proofs depend on, which is `proofs/`, `differential/`, `checker/`,
`prelude/`, `parser/`, `examples/` and the grammar. On a `push` to `master` it
uploads `proofs/_differential/goat_infer.ml`, `goat_infer.mli` and
`differential/driver.ml` as the artifact `goat-w-extracted` (OCaml source, not a
binary, so the runner's libc and architecture do not matter). The nightly job
downloads the latest such artifact with `gh run download` (needs `actions: read`),
installs `ocaml-nox` and `ocaml-findlib` with `apt`, and builds the driver with
`ocamlfind ocamlopt -package unix`. Staleness is bounded: any push that could
change what the checker or W does reruns the extraction, so the artifact always
matches the last such push. GitHub keeps artifacts 90 days; a repository quiet for
longer finds no artifact, and the step fails with a message saying to dispatch
`coq.yml` (a red nightly is the right outcome for a differential that cannot run).

**The target** `fuzz/tests/w.rs`, `differential_checker_vs_w`, joins the nightly
matrix. It reuses the corpus's reader by including the example with
`#[path = "../../checker/examples/core_corpus.rs"]` (the way `differential.rs`
already includes `cli/tests/support/mod.rs`), after making `line` visible: `line`
turns a source into `MODE <TAB> SEXP <TAB> VERDICT <TAB> SOURCE` or a `Skip`. Three
input sources, chosen by the first byte:

1. **The typed generator** (`TypedGen`, `GroupGen`, `SpreadGen` of the corpus),
   with their `Rng(u64)` replaced by a reader of the fuzz bytes, so the fuzzer
   mutates the choices and not a seed. Programs are mostly well typed, which tests
   the accept direction.
2. **`support::generate`** (the terminating well-typed generator the wasm
   differential uses) for programs with more variety of shape.
3. **A mutation** of a program from 1 or 2: delete, duplicate or swap a token, or
   replace a name or numeral. Most mutants the checker rejects, which tests the
   reject direction (W must reject too); many fail to lower and are skipped by the
   reader, which is the checker's own rejection before typing.

**What counts as a failure, during the proof and after.** The corpus already
carries the known classes as counted skips. The fuzzer reaches new programs in the
same classes, so the target starts with an allowlist keyed by the gap table of
section 3, each entry a predicate over the program and a reference to its stage:

| Allowed until | Class |
| --- | --- |
| 7.3 | the driver's `sort_gap.sh` classification: W refuses only because a sort does not reach an inner variable |
| 7.2 | W refuses only because a row variable has no sort |
| 7.4 | the program compares a tag group or `mu` type (W's `sat_b`) |
| 7.11 | a recursive-type program (`R` and `K` modes) W refuses |
| never (outside) | `SplitGroup`, and the corpus reader's other skips, which are not compared at all |

A stage removes its row when it lands, and the target then fails on that class.
Statement A closes with the plain-fragment rows gone, so any plain disagreement
after 7.9 is a bug the theorem says cannot be in W.

**Per-PR tier.** A bounded run needs OCaml and the artifact, so it stays out of
`cargo test` (the existing `fuzz_check.rs` and `fuzz_differential.rs` need neither).
A `coq.yml` self-test covers the harness instead, as `planted_divergence_is_caught`
does for the wasm target: `driver --serve --plant` flips one verdict and the self-test
requires `MISMATCH`, so the check cannot go vacuous. It also feeds a malformed line and
requires a clean error and not a hang.

**Corpus cache and issue reporting** work as for the other targets: the
`actions/cache` entry is keyed per target, and the existing `report` job opens or
bumps the `nightly-fuzz` issue on a failing leg. A crash the artifact makes
reproducible: the failing leg uploads the extracted sources beside the crash, so a
developer replays the input without rebuilding Rocq.

### 7d What it will and will not tell us

It finds W refusing, or typing differently, a program neither the corpus nor the
proof's cases thought of; it cannot find a mistake the corpus reader makes in the
same way for every program (the trusted bridges), and it adds nothing a proof of
statement A does not subsume for the plain fragment, which is why the allowlist
shrinks to the recursive-type classes. Its lasting job is statement B's gap, the
reader, and the Rust checker's changes after the proof closes.

## 8. Interactions

- **#606, #623, #564, #626.** Absorbed as stages 7.2, 7.3 and the section 3 table;
  closing them is part of 7.9's definition of done.
- **Phase 8 (parser).** Independent. `GoatShape.v` and the reader's fragment may
  grow as phases 3 and 8 land; each new term form adds cases to L3 (7.7, 7.8) and
  a generator weight in 7.10b.
- **ADR 0037 decision 6.** 7.10 is what makes "the fuzzer's programs nightly" true.
  The amendment in 7.9 states that completeness holds for the plain fragment and,
  if owner question 1 goes the cautious way, that recursive types stay measured.
- **`proof-gate`.** 7.1, 7.2, 7.3, 7.4 change `GoatDefs.v` or `GoatInfer*.v` and
  need no label: each changes `proofs/`. 7.10a to c touch no gated file (they edit
  `differential/`, `fuzz/` and workflows), so they need neither `proofs/` changes
  nor the `no-semantics-change` label; the `coq.yml` edit in 7.10a triggers the
  `coq` check's build, which is the check.

## 9. Owner questions

Nothing here changes which programs the language accepts: every stage either adds
a derivation the checker already accepts (7.2, 7.3, 7.4) or narrows the rules to
the checker's behavior (7.1, ADR 0038's addendum). Two questions remain, each
about scope or intent.

1. **Must statement B (recursive types and methods) be proved?** ADR 0037 decision
   2 says "complete for every program the rules accept". Statement A covers every
   plain program and costs about 9,000 lines. Statement B adds 2,500 to 3,500 and
   opens with a research spike whose result I cannot predict (section 6). Options:
   (a) prove A now, run B's spike, and prove B only if the spike is clean; record
   in the ADR amendment that recursive-type completeness is measured by the
   differential and the fuzzer until then; (b) require B before calling phase 7
   done. I recommend (a): A is the part with a known proof and the part ADR 0037's
   "tied to the Rust checker by differential testing" already covers for the
   rest.
2. **Is the checker's monomorphic use of a group member before the group's last
   member intended?** (`SplitGroup`, 65 corpus programs.) The checker types that
   use at the member's monomorphic type, as Haskell types a binding group's
   members inside the group; the reader's hoisted `letrec` types it at the
   generalized type, which is more permissive. If the checker is right, the
   calculus needs a rule for a `letrec` with value bindings between its members
   (a `T_LetrecSplit`, about 600 lines with its preservation case) or these
   programs stay outside the proofs, as the plan assumes. If the checker is wrong,
   changing it changes what the language accepts. I recommend leaving them
   outside and recording the gap, because a mutually recursive group split by a
   value binding is rare in the corpus (65 of 44,380, all from the group
   generator).

## 10. Risks

Most serious first.

1. **The row unifier proof (7.6).** Scoped labels make termination non-structural
   and the presence variable adds a case to `req`'s inversion. Mitigation: follow
   Leijen's proof, whose measure is known; if the inversion fights, restrict `T_Spread`
   and `T_Restrict` derivations to rows whose labels are distinct (the checker's
   rows never repeat a label, ADR 0033 decision 5) by adding that premise, a rule
   narrowing like 7.1's.
2. **7.2 and 7.3 churn.** Every `unify_*` statement and each caller in `infer`
   changes signature, across ten files, as phase 6 stage 1a already did. Mitigation:
   land 7.2 and 7.3 as separate PRs and keep the soundness proof green at each.
3. **Statement B is research.** Section 6. The split makes it a separate decision
   and a separate budget.
4. **The allowlist rots.** A predicate that matches too much hides a real bug.
   Mitigation: each predicate names the stage that deletes it, and the nightly
   counts allowlisted programs per class so a class that grows is visible.
5. **The artifact path is a second moving part.** If `coq.yml` skips the build
   (nothing relevant changed) the artifact is the last one built, which is correct;
   if the 90-day retention lapses the nightly goes red with instructions. Cheaper
   than a second Rocq install on a hosted runner.
6. **Fuel as a stand-in.** The theorem says `exists fuel`; the driver's 100,000 is a
   guess. The `SLOW` and fuel-exhaustion counts in the nightly report say when it
   is too low.

**Record `/` after the principality decision (2026-11-23).** The `quot_ty` rule
above made a verdict depend on unification order (`(program(a) do a / a done)({x:
1.0})` was refused). `/` is now decided like `+`: its operands share one fresh
variable of the sort `Quot`, so `quot_ty` and `float_head` are gone, `sig_quot`
takes the sort, and the checker's `type_division` joins the operands
(`join_operands`). See ADR 0012 and ADR 0038 (amendments).

*Spurious cycle cut (checker fix).* The checker cut an entry on a program with no loop: two spreads of one label hold equations whose values are the same field variable, and the cut treated a value that is a bare field variable as reaching its own field. `must_be_absent` (and the reachability graph of `cut_cycles`) now count only a field that sits under a constructor of the value, so a value equal to the field variable is a plain equation. The cut set is still every optional entry on a real loop, independent of statement order. The case is recorded in `GoatLoopExample.v` and pinned in the corpus.
