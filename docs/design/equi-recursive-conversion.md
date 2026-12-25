# Equi-recursive conversion in the calculus: design (S5)

Governed by ADR 0045 decision 5 and the 2026-12-14 amendment to ADR 0037. Issue #1086.

## Baseline

`core_corpus -- --certify` on `main` (a5ea9b07): accepted 32416, certified 32319, failed 97.
69 failures are `recursive type`; the other 28 are other causes (calculus gaps, one
`V_Conv` mismatch) and are out of scope for S5.

## What the metatheory leans on today

- `teq` (proofs/goat_ln.ott) has no unrolling equation, so `teq (Mu B) T` forces `T = Mu B'`.
  `teqD_Arrow_inv`, `teqD_Record_inv`, `teqD_Mu_teq` and the thirteen-odd `teq_*_inv` lemmas
  (`Calculus/Rows`, `Calculus/Conversion`, `Calculus/TagGroups`, `Soundness/Meta`'s `canon_*`) read that shape off a conversion.
- `typing` is inverted at `T_ConvD` in about 60 files (`Soundness/Meta`, `Calculus/Conversion`, `Soundness/Sound`, the
  `Examples/` files, `Calculus/SpreadRestrict`, the `Syntax/Groups/` files).
- `unroll_eq n` (`Calculus/Defs`, `Calculus/UnrollInv`, `Calculus/UnrollEqb`) already gives a bounded unrolling
  conversion, with observation-preservation inversion (`unroll_obs`) and a verified decision
  (`unroll_eqb_sound`). `T_Obj` uses it. It has no mu/mu congruence for unequal bodies, so
  it is incomplete for the coinductive case (`mu a. A -> a` against `mu b. A -> A -> b`).

## Why `typing_eq` has no `fold` or `unfold`

The first design added an equi-recursive conversion rule to `typing` and kept `T_Fold` and
`T_Unfold`. Type safety is false for that relation.

Counterexample. Take `B = Arrow Int Int`. It has no `Bvar`, so `guarded B` and
`lct 0 (Mu B)` hold vacuously.

1. `T_Abs`, `T_Var` give `e_abs (e_fvar_b 0) : Arrow Int Int`, which is
   `open_typ 0 (Mu B) B`.
2. `T_Fold` gives `e_fold (e_abs (e_fvar_b 0)) : Mu (Arrow Int Int)`.
3. `Mu (Arrow Int Int)` equals `Arrow Int Int` by one unfolding, so the conversion gives
   the `e_fold` term the type `Arrow Int Int`.
4. `T_App` with `e_num 1` types `e_app (e_fold (e_abs (e_fvar_b 0))) (e_num 1) : Int`.

At runtime `e_fold v` is a value (`v_fold`) and the only application rules are `st_beta`
(needs `e_abs`), `st_app1` and `st_app2` (need a step in a subterm). No `htraps` rule
applies. The term is neither a value, nor steps, nor traps: progress fails.

The cause is that `fold` and `unfold` are runtime boxes. Under an equi-recursive conversion a
box can sit at a type whose head is not `Mu`, and no canonical-forms lemma can recover a
lambda from it. `typing`'s own `teq`-based
conversion is safe only because `teq (Mu B) T` forces `T = Mu B'`.

So `typing_eq` omits both rules, and with them every term containing `e_fold` or `e_unfold`.

## Stop conditions recorded

A premise of an existing rule changing, a type-safety failure for the new rule, or a new axiom
goes to the owner.

## Decision 2026-12-16: fold-free equi-recursion

The owner chose the first way out above. The pieces:

- An equality under which `mu B` equals its unfolding (`geq_conv_eq D`, below).
- `typing_eq`, a new typing relation with every `typing` constructor except `T_Fold` and
  `T_Unfold`, plus a conversion rule over that equality.
- Type safety re-proved for `typing_eq`, and `typing e T` implies `typing_eq e T` when `e` has no
  `fold` or `unfold`.
- The exporter emits conversions where it would emit folds, and the certificate checker decides
  the equality (not done; see "What the certificate checker still needs").
- `typing`, `teq` and the `Complete*` development stay as they are. ADR 0045 decision 5 carries
  the amendment.

## The equality: `geq_conv_eq D` (`proofs/Calculus/ConvEq.v`)

Two types are equal when writing both out forever gives the same tree, with rows read at the
row-variable kinds `D`. It is a greatest fixed point, defined as the union of all bisimulations so
that it needs no Rocq coinduction and no axiom. One round, `stepG D S a b`, says:

- every head of `a` is matched by a head of `b` and the other way round, where `hnf T H` means
  `T` unrolls through its leading `mu`s to the head `H`, which is not a `mu`; and
- two matched heads are built by the same constructor, with `S` on the components (`hrel D S`).

Rows are compared label by label (`rrel D S`): the tails agree, and each label's entries, a
presence and a field type, are related in order (`erel`). An entry is absent when its presence
unrolls to `Bool`. When the tail lacks the label (the row is closed, or `D` says the row variable
lacks it), absent entries at the end of the label's list are no fields. This is the reordering of
`req` and the absent entries `teqD D` drops, stated so that presences and field types may be
equal only after unrolling.

The relation is an equivalence, contains `teqD D` (and so `teq`), equates `mu B` with its
unfolding, and is a congruence for arrows, records, tag groups and `mu`. `typing_eq` has one
conversion rule over it (`TQ_Conv`); `TQ_ConvD` (over `teqD`) is a lemma. One relation rather than
two rules, because two rules compose in any order and every inversion would have to read a head
off a chain of mixed conversions.

Two conventions:

- A `mu` with no head, such as `mu a. a`, equals only another one (`no_head_apart`,
  `no_head_equal`). No value has such a type, since every value's type has a head
  (`canon_hnf_q`), so it breaks nothing in the safety proof.
- The congruence for `mu` compares the two bodies with a fresh type variable for the index
  (`geq_mu`). `open_typ` does not shift, so comparing the open bodies directly would capture.

### Records, and why the row lemmas did not have to change

The safety proof reads a record's row with lemmas about `req` and literal presences (`req_surface`,
`presence_invD`, `rm_req`). Under the equality a presence may be written `mu a. Unit`, and entry
types agree only up to unrolling, so two equal records are not `req`. The gap closes at the one
place a row is read, a record literal (`proofs/Calculus/TypingEqRecord.v`):

- `settled R R'`: `R'` is `R` with each presence replaced by its head, `Unit` or `Bool`.
- `record_retype`: if a literal is typed at the row `Rf` and `Record Rf` equals `Record R`, then
  the literal is also typed at a row `req` to a settled form of `R`. Each field is converted to
  the matching entry type of `R`.

Everything after that step is the argument `typing` uses.

### The check (`proofs/Calculus/ConvEqCheck.v`)

The certificate checker needs to decide the equality over a finite set of assumed pairs. `checked
D V` says that every pair in the list `V` unrolls on both sides to heads that match, where the
components are `teqD D` or again in `V`, and records are matched entry for entry after each side
is rewritten to a row `req` to its normal form (`hmatch`). `checked_sound` says a `checked` set,
and anything `teqD D`, holds only of equal types.

A run of the algorithm builds such a set: to compare `a` with `b`, accept if `teqD D a b` or the
pair is assumed; otherwise unroll both to their heads, add the pair, and compare the heads. It
must reject a side with no head before adding the pair. Adding `(mu a. a, Int)` and then
unrolling meets the same pair again, so an algorithm that adds first would accept it.
`has_head` and `no_head_hnf` give the test: strip the leading `mu`s; a closed type has a head
exactly when what is left is not an index.

The check is sound. It is not shown complete.

### Safety

All assumption-free.

| Theorem | Statement |
| --- | --- |
| `typing_eq` | `typing` without `T_Fold` and `T_Unfold`, converting over `geq_conv_eq D` |
| `typing_typing_eq` | `typing D G e T -> fold_free e -> typing_eq D G e T` |
| `progress_q`, `progress_host_q` | a closed (host-context) `typing_eq` term is a value, steps, or traps |
| `preservation_q`, `preservation_host_q` | `typing_eq D G e T`, a step: `typing_eq D G e' T` |
| `soundness_q`, `soundness_host_q` | the combined statement |
| `soundness_fold_free` | `typing d_any nil e T`, `fold_free e`, a run to `e'`: `e'` is a value, steps, or traps |
| `no_fold_q`, `no_unfold_q` | a term with `fold` or `unfold` has no `typing_eq` derivation |

The counterexample of #1104 cannot be written in `typing_eq`: `e_fold f` has no derivation.
Reduction does not need to preserve `fold_free`: a `typing_eq` derivation already says the term
has no `fold`, and `preservation_q` stays inside it.

The soundness proof of `typing` is re-run over `typing_eq`. It is not generic in the conversion:
those lemmas are inductions on the `typing` inductive, so a second inductive needs its own
copies. What does not induct on `typing` is shared.

## What the certificate checker still needs

- `vtyping` (`proofs/Certificate/VTyping.v`) with a conversion rule into `typing_eq`.
- A Verus spec and exec decision for the check, with a Rocq bridge to `checked`.
- The exporter emits a conversion where it emitted a `fold`, and drops `unfold`.
