# goat proofs

The mechanized soundness development for goat's type system (ADR 0008, issue
#70). This directory is **outside** the cargo workspace and the
`wasm32-unknown-unknown` build on purpose: it holds no Rust and no manifest, so
`Cargo.toml`'s `members` never lists it and the wasm32 job's explicit `-p` list
never reaches it. It is built by its own CI job (`.github/workflows/coq.yml`),
independent of the Rust `check`/`wasm32` jobs.

B2 (this directory's first cut) stands up the pipeline and lands two
infrastructure lemmas end-to-end. The soundness proof itself (progress +
preservation) is B3 (#71).

## Layout

One `-R . Goat` mapping gives every file a logical name from its path:
`Calculus/Defs.v` is `Goat.Calculus.Defs`. Directories name a subject, not a
milestone.

| Directory | Holds |
| --- | --- |
| `Syntax/` | The grammar, the PEG semantics, the lexer, precedence, the shape of parse trees, the denotation of a parse tree as a term, group placement (`Groups/`), the printer and the round trip (T1 and T3). |
| `Calculus/` | The calculus itself: the generated syntax's lemmas, rows, presence, the declarative type system and semantics (`Defs.v`, which re-exports `Types.v`, `Values.v`, `Operators.v`, `Step.v` and `Typing.v`), conversion, substitution, tag groups, iso- and equi-recursive types, and `typing_eq`. |
| `Soundness/` | Progress and preservation for `typing` (`Meta.v` and `Sound.v`, each re-exporting the files that hold its parts) and for `typing_eq`. |
| `Inference/` | Algorithm W, its unifiers, elaboration, held equations, and their soundness. |
| `Completeness/` | Completeness of W. `StatementA.v` states the theorem and its named hypotheses; `UnifierSpec.v` what it assumes of the unifier; `Core/`, `Unifier/`, `Conversion/`, `Fragment/`, `Groups/` and `Loops/` are the stages of the proof. |
| `Certificate/` | The checkable reading of `typing` (`VTyping.v`) and what the certificate checker relies on. |
| `Examples/` | Worked programs, one file per feature. |
| `Extract/` | The files `make differential` extracts to OCaml: the algorithm, the lexer, the parser. |
| `assumptions.expected` | The headline theorems, fully qualified (`Goat.Soundness.Sound.soundness`); `check-assumptions.py` generates and compiles their `Print Assumptions` (`make check-assumptions`). |

`GoatDefs.v` and `GoatMeta.v` stay at the top as one-line re-exports of
`Calculus/Defs.v` and `Soundness/Meta.v`, because comments in `unify/` and
`cert/` cite them by those names.

## Files

| File | Role |
| --- | --- |
| `goat.ott` | The typeset spec: the lockstep twin of `docs/semantics.md` (n-ary program/application, n-ary arrow). Source for the typeset rules, **not** for Coq. |
| `goat_ln.ott` | The mechanization source: the locally-nameless core that Coq is generated from. See "Why two Ott files". |
| `Goat_ott.v` | Generated from `goat_ln.ott` by Ott. Committed (see "Generated, committed"). |
| `Calculus/OttLemmas.v` | Hand-written locally-nameless infrastructure lemma (`subst_exp_fresh_eq`) and derived row-equivalence reflexivity. |
| `Calculus/Rows.v` | Row-equivalence theory: L1 (equivalence + congruence), L2 (head-shape "no confusion" + arrow/record inversion up to `≅`), L2′ (the §3 per-label characterization, soundness direction), L3 (row surfacing). Over `typ`/`row`/`teq`/`req` only. |
| `Calculus/Defs.v` | Re-exports the files below, in order; the module the rest of the development imports. The declarative type system and operational semantics (`docs/semantics.md` §4–§6), hand-written over the generated syntax, are split by subject: `Types.v` (type/row substitution, free-variable predicates, sorts, schemes, contexts, instantiation, generalization, tag-group types), `Values.v`, `Operators.v` (base-type operators), `Step.v` (small-step reduction) and `Typing.v` (the typing relation). It covers: type/row substitution, free-variable predicates, schemes, contexts, instantiation, generalization, values, small-step reduction, typing. A method field of a record literal is `fs_meth` (`l :m e`): it steps and substitutes as a plain field, `T_Obj` (with `meths_shared` and `unroll_eq`) types a literal that has one, and `fs_plain` makes the record a spread, restrict or record arithmetic builds a plain one. |
| `Calculus/IsoRecursive.v` | The type algebra of the one binder in `typ`: unrolling `open_typ`, local closure `lct`, how substitution commutes with unrolling (`ap_open_mut`), how type equality respects unrolling (`teq_open`, `teq_unroll`), and the guard `gd`/`guarded` with its closure under substitution and `teq`. |
| `Calculus/TagGroups.v` | Tag groups (phase 3): the algebra of a group type's parameter spine and of a tag's payload (`teq_spine_inv`, `teq_tag_payload`, `ap_tag_payload`), and the arms of a `match` under substitution. |
| `Examples/RecursiveTypes.v` | Iso-recursive types: worked examples. `P = mu t. {moved: (t) -> t; x: Int}`, a `fold`ed ball, a `step` that unfolds its receiver, a run, and what has no derivation (a fold missing its `x`, self-application, a record with no function). |
| `Inference/Elaboration/Elab.v` | Elaboration (phase 5, stage 3). `erase` removes `fold` and `unfold`; `erase_step` and `erase_traps` say a step or trap of an elaborated term is a step or trap of its erasure, or one erasure cannot see (`unfold(fold v) --> v`). `unroll_eq n` is the bounded-unrolling type equality T ~~[n] T' (reflexive, symmetric, monotone in `n`, stable under substitution). `chain` and `coerce` are the head coercions, with `coerce_typing` and `erase_coerce`. The converse of `erase_step` is in `Inference/Elaboration/Converse.v` and a decision procedure for `unroll_eq` in `Calculus/UnrollEqb.v`. |
| `Calculus/UnrollEqb.v` | A decision procedure for the bounded-unrolling equality (phase 5, stage 4, part 2). `unroll_eqb n T T'` compares by shape and unrolls a mu that meets another head, spending the budget; `unroll_eqb_sound` says a `true` answer is a derivation of `unroll_eq n T T'`. It needs no assumed-pairs set, since the budget bounds the search. Not complete: `unroll_eq` may go through a middle type (`UE_trans`) the search never builds, and rows are compared by syntax. |
| `Inference/Knot.v` | Tying a knot (phase 5, stage 4, part 3). `knot x T` is the recursive type the checker's `tie_ty_knot` solves `x` to: `T` with `x` replaced by the new binder's index. `knot_unrolls`: unrolling it once gives `T` with `x := knot x T`, so `x` and `T` differ by one unrolling (`knot_unroll_eq`), and `knot_chain_fold` / `knot_chain_unfold` give the one `fold` or `unfold` that repairs it. `gdb` decides the checker's guard (every mention under a record field and a function type) and `gdb_abs_guarded` says the body of the knot is `guarded`, which `T_Fold` and `T_Unfold` need. |
| `Inference/KnotUnifier.v` | The knot-tying unifier (phase 5, stage 4, part 3). `unify_k` and `unify_kr` are `unify_t` and `unify_r` with three changes: a variable that occurs in the type it meets is bound to a knot when every mention is guarded and the knot has the variable's sort (`bind_k`); a mu that meets another head is unrolled, spending fuel, and two mus are compared by their bodies first; a bound index meets only itself, so a substitution's images stay closed. `bind_k` also refuses a type with a mu inside whose body is not guarded (`mgb`), which never happens to a type W built and gives `Inference/Guarded.v` its invariant without a hypothesis on the unifier's arguments. `unify_k_sound`: a unifier `s` it returns satisfies `OkS s`, respects sorts, and makes `s T1 ~~[m] s T2` for some `m` (rows: `unroll_row`). `infer` calls it through `unify_co` (`Inference/Elaboration/Coerce.v`). |
| `Inference/Guard.v` | Guarded recursive types (phase 5, stage 4, part 4). `mg T` says every `typ_Mu B` inside `T` has a guarded body (`guarded B`: every mention of its index sits under a record field and a function type); `mgb` decides it. `gsub s` says a substitution's images are closed and `mg`; it survives application and composition, and `mg_knot` says a knot of a guarded type whose variable is guarded is guarded. |
| `Inference/Guarded.v` | W's recursive types are guarded (phase 5, stage 4, part 4). `infer_guarded`: if `infer_closed_elab fuel e = Some (D, T, e')` then `mg T`, and `infer_closed_env_guarded` says the same of `infer_closed_env`. The proof follows the algorithm. `unify_k_gsub`: every substitution the knot-tying unifier returns is `gsub`, with no hypothesis on its arguments, because `bind_k` refuses a type with an unguarded mu inside. `unify_t_gsub`: the plain unifier's substitutions are `gsub` when its arguments are `mg`, as is every type W builds from the context. |
| `Inference/Elaboration/Converse.v` | The typed converse of `erase_step` (phase 5, stage 4, part 2). For a well-typed elaborated term `e`, if `erase e` steps to `r` then `e` reaches, by steps that include `unfold(fold v) --> v`, a term whose erasure is `r` (`erase_converse`, and for a run of the erased term, `erase_converse_multistep`). The proof uses canonical forms and `value_reach`: a typed term whose erasure is a value reaches a value by steps erasure cannot see. Untyped it is false. |
| `Inference/ElabResult.v` | W returns the elaborated term (phase 5, stage 4). `infer_elab fuel e = Some (D, e', T)` gives `typing D nil e' T` and `erase e' = e` (`infer_elab_sound`). `e'` is `e` with the head `fold` and `unfold` of the joins written in, so it is `e` only when no recursive type meets its unrolling. `infer_mu_free` and `infer_fold_free` are gone: W builds recursive types now, and `erase e' = e` is proved directly; `infer_guarded` (`Inference/Guarded.v`) states what W's types satisfy instead. |
| `Inference/Elaboration/Coerce.v` | The coercion pass (phase 5, stage 4, part 3b). `coerce_dec` decides which head coercions take one type to another and `coerce_dec_sound` says they form a `chain`; `teq_dec` finds `teq` by syntax or by a `unify_t` run that changes neither type. `unify_co` is the unifier W calls: `unify_t` first (the two types are then `teq` and nothing is inserted), then `unify_k` and `coerce_dec`; a difference below a function type or a record field has no head coercion and the unifier fails (a deep coercion). `unify_co_sound` gives `OkS s`, respected sorts and `chain cs (s T1) (s T2)`, the join lemma W's soundness proof uses. `chain_apT`: a chain survives a substitution. |
| `Inference/Elaboration/Close.v` | Closing a term over a variable (phase 5, stage 4, part 3b). W infers a binder's body opened at a fresh variable and returns the elaborated body closed over it again (`cl`). `lce k e` says the indices of `e` are below `k`; closing and opening undo each other on such a term (`cl_open_mut`), opening a closed body is substitution (`open_cl_mut`), and `erase` commutes with closing (`erase_cl_mut`). |
| `Inference/ElaboratingW.v` | Algorithm W (the algorithm itself, calling the unifiers of `Inference/Infer.v`, `Inference/KnotUnifier.v` and `Inference/Elaboration/Coerce.v`), returning a fifth component, the elaborated term, built from the elaborated subterms alone: no substitution rewrites it. `infer_closed_elab` is the program-level entry and `infer_closed_env` drops the term. `/` is generic like `+`: both operands get one fresh variable of the sort `Quot` (`generic_sort`), which settles to `Float` or to a record of `Quot` types, as the checker's `type_division` joins its operands. A variable of sort `Literal` that a `Quot` sort reaches, or that unifies with a `Quot` variable, is a `Float` (`push_sort`, `meet_float`). A recursive group's members are unified with the slots of their names by `unify_grp`: where `unify_t` fails and the member is a function meeting a function type, the parameters are unified and the head coercions that take the result to the slot's result go under the member's lambda (`unify_mem`, `mem_co`, `pw_co`; `unify_grp_sound` in `Inference/Sound.v`), so `g = program(p) do {a: p, b: g(p)} done` gets a recursive result with a `fold` where the record is made. A record literal with a method field (`fs_meth`) goes through `infer_obj`, which gives every method one receiver (a record of slot variables for the literal's fields and a row variable for what a use adds) and infers each body with it in scope, and `tie_obj`, which then unifies each slot with its field's type, so a method that mentions its receiver gets a recursive type and a field that meets its slot up to unrolling gets the head coercions. `infer_sound` (`Inference/Sound.v`) proves the result is typed by `T_Obj`: `tie_obj_sound`, `meth_rel`, `meths_shared_of`. |
| `Examples/Methods.v` | Methods in the iso calculus, worked: a `ball` with a `moved` method that spreads `self`, `ball.moved()`, `step(ball)`, their runs, the erasure back to the source program, a head coercion, and what has no derivation without the unfold. Then the shared receiver (`T_Obj`, ADR 0034): `ball` with its method marked, typed at the receiver's row empty and at `{size: Int}` (what `big = {...ball, size: 10}` needs, with `big.moved()`), a literal with three methods that share one receiver, and `obj_one_receiver`: a typed literal with a method hands back one row for all its methods. Last, `shared_receiver_rejected`: no derivation types `{a: program(self) do self.x done, b: program(self) do self.y done}` spread with `x` and then `.a()`, because `b` needs `y` in the one receiver and the spread has none. |
| `Calculus/UnrollInv.v` | What `unroll_eq` preserves (ADR 0034, proof addendum). `unroll_eq` is symmetric and transitive through any middle type, so a derivation has no shape to invert; instead `Unf Q T` says T meets `Q` after unrolling leading `mu`s, and three observations are built on it: `OU` (T is `Unit`, a row entry's presence), `OL l` (T is a record with a present `l` field) and `OD l` (T is an arrow whose domain satisfies `OL l`). `unroll_eq_obs` shows `unroll_eq` preserves all three, `req_pres` shows the same of `req`, and `obs_teqD` of `teqD`, the conversion typing uses. Not proved: that two `pf` types that are `unroll_eq` are `teq`, which these observations do not give. |
| `Completeness/Core/Fuel.v` | Completeness of W, stage 7.5, L0 (`docs/design/phase7-proof-plan.md` section 4). `unify_t_mono`, `unify_r_mono` and, for the unifier W calls, `unify_tD_mono`, `unify_rD_mono`: a `Some` at one fuel is the same `Some` at every larger fuel. W, `unify_co` and `coerce_dec` are not monotone (they fall back to a second search when the first returns `None`, which also means "out of fuel"), so the completeness induction states each run as `Stable` (true from some fuel on): `Stable_and`, `Stable_below`, `unify_coD_stable` (a `unify_tD` success is a stable coercion-free `unify_coD` success), and `infer_app_stable` as the pattern of one construct. |
| `Completeness/Core/InstanceOrder.v` | Stage 7.5, L1. The instance order: `sch_le D s s'` (every instance of `s` is an instance of `s'`, the free variables of `s'` are free in `s`, stable under an `ext`/`extr` of `D` that misses them), `ctx_le`, and `typing_ctx_le` (a derivation under the instances' context is one under the more general context, the `typing_ftv_mono` proof with the instance order). Two examples show the order is neither empty nor total. |
| `Completeness/Core/Generalization.v` | Stage 7.5, L1. A sort or kind reads only the variables of the type (`sat_loc`, `rkok_loc`), and an instance of a generalization carries the sorts of a type from the derivation's kinding environment to the instance's (`gm_sat`, `gm_rkok`). |
| `Completeness/Core/GenMono.v` | Stage 7.5, L1. `gen_mono`: the derivation's generalization of `S2 T'` over its pinned context is an instance of `S2` applied to the algorithm's `gen_ren`, given `kres`/`rkres` of `S2` and that `S2` sends the algorithm's free variables to the derivation's (`frozen`). `let_pin_frozen`: a variable the algorithm pins is frozen by the derivation's `lit_pinned` premise. |
| `Completeness/Core/GenMonoLet.v` | Stage 7.5, L1. `gen_mono_let`: `gen_mono` with the algorithm's pin `let_pin`, the let case's comparison as the induction states it. |
| `Calculus/SatTeq.v` | Stage 7.6b. `sat_teq`, `rsat_req`: `sat` and `rsat` are invariant under `teq` and `req` (both directions), spine sorts included; a `Maybe` entry reads through its presence (`Bool` is absent, anything else is a field), so a sorted variable may be sent to any representative of a type's class. |
| `Calculus/Conversion.v` | Stage 7.6d. Conversion at the row environment. `teqD D` (`Calculus/Defs.v`) is `teq` of the normal forms `nfT D`, which drop an absent entry (`Bool` presence) whose rest lacks its label by syntax or by a row variable's kind in `D`, outside `mu` and tag groups. `T_Conv` is `T_ConvD` over it; `T_Conv` is the lemma for a plain `teq`. This file proves the relation an equivalence containing `teq` (`teq_teqD`), the head inversions (`teqD_Arrow_inv`, `teqD_Record_inv`, `teqD_Record_pi`, ...), that normalizing twice is normalizing once, and that sorts, operator signatures and first fields are read the same before and after (`sat_nf`, `row_sig_nf`, `pi_nf`). Canonical forms, the inversion lemmas, spread and restrict preservation, and the substitution lemma (`teqD_ap`) are stated and proved against it. |
| `Completeness/Unifier/Rows.v` | Stage 7.6, L2. The row combinatorics: sizes `tsz`/`rsz` that `teq`/`req` preserve, and for a closed spine of fields `surface_req` (the first entry of a label can be swapped to the front), `req_of_pi` (equal field lists at every label make two rows `req`: the converse of `req_pres` that the plan asked for), `req_cancel` and `rewrite_row_found`. |
| `Completeness/Unifier/Unify.v` | Stage 7.6 and 7.6e, L2. `unify_tD_complete`, `unify_rD_complete`, `unify_coD_complete`: on types of base types, variables, arrows and (with `b = true`) records of closed rows, a substitution that unifies two types up to `teqD D1` (`reqD D1` for rows) and respects the sorts makes the unifier W calls succeed (`Stable`) with a substitution `S` factors through (`FacD`: `teqD D1 (S x) (S (s x))`), with no variable invented. They come from the 7.6 induction (stated for `unify_tD`, `unify_rD`) by substituting `nfS D1 S` for `S` (`nf_ap`). Rows with tail variables, presence entries and tag groups are not covered; see the plan's "As built (stage 7.6e)". |
| `Completeness/Unifier/Sorts.v` | Stage 7.6e. The factoring substitution invented for the variables W makes fresh, each stated on its own: `push_sort_complete`, `push_sort_r_complete` (a sort pushed onto a type's variables or its row variables), `rewrite_row_var_complete` (the fresh presence, field and tail of `rewrite_row` at a row variable, lacking the label or not, with the one hypothesis `Hfield` the sort of an absent field needs), `bind_row_tail_complete` and `rk_join_ok` (the fresh tail of `bind_row_core`). Not yet threaded through the unifier's induction. |
| `Calculus/RowNormalForm.v` | Stage 7.6f. A normal form for rows: `raw`/`ents` (the entries of a label, absent ones at the end dropped under a closed tail), `req_iff_nf` (`req` is equal tails and entry-wise `teq` entry lists, for rows with a tail variable and presence variables), `row_cancel` (a shared front label cancels: `req` of the rests, and equal presences and field types unless both are absent). |
| `Completeness/Unifier/SideCondition.v` | Stage 7.6f and 7.6g. Leijen's side condition: `leijen_tail` (sound for a common tail and a present head), `side_passes_nested` and `side_guard_passes` (the guard `side_av`, the tail of the first row, never blocks a unifier whose first entry is present), and `side_blocks_absent`, `bind_row_blocks_absent_tail`, `bind_prop_blocks_absent`, unifiable pairs with an absent entry that the guards of `unify_rD`, `bind_row` and `bind_prop` refuse. Two open entries of one label are decided absent when their field types clash and both rests lack the label (`absent_clash`, ADR 0033 amendment of 2026-11-24): `field_clash_absent` says W unifies `l0^p: Int` with `l0^q: String`, and `field_blocks_absent` that for two variable field types it makes the variables equal, so a unifier that keeps them different is not an instance of its result. |
| `Completeness/Unifier/BindProp.v` | Stage 7.6g. `bind_prop_sorted_complete`: if a substitution unifies a variable with a plain type, `bind_prop` succeeds and the extension to its fresh variables factors the substitution through the result; with `push_sort_facts`, `push_sort_r_facts`, `sat_reach_mut` (the sort reaches the variables), `sat_ren_mut` and the field condition `fld` (the sort of an absent field). Not yet threaded through the unifier's induction. Stage 7.6l: the statement takes a Boolean choosing the conversion of its hypothesis and factoring (`true`: `teqD`/`reqD`, as before; `false`: plain `teq`/`req`). Stage 7.6m: `pf` admits a tag group (`spn`), and `sat_ren_mut`/`sat_reach_mut` come from `sat_ren_aux`/`sat_reach_aux`, which carry a payload's `spine_sat` component by component. |
| `Completeness/Unifier/BindRow.v` | Stage 7.6h. `bind_row_sorted_complete`: if a substitution unifies a row variable with a plain row (up to `reqD`, the conversion at the environment), `bind_row` succeeds and the extension to its fresh variables factors the substitution through the result, with the kind and the labels the variable lacks. The steps have a lemma each: `bool_sub`/`abs_vars` (`lacks_ok_bs`, `abs_vars_bool`), `bind_row_mid_complete` (the sort pushed onto the row variables, `push_sort_r_new`), `bind_row_core_complete` (the tail renamed to a join of the kinds, `bind_row_tail_ext`), `bind_row_fin_complete` (the sort pushed onto the type variables, then `rsat_b` and `lacks_ok` on the renamed row). Rests on the occurs-check hypothesis (`r` is not in the row) the stage 7.6f ruling keeps and on `frld`. Not yet threaded through the unifier's induction. Stage 7.6l: the statement takes a Boolean choosing the conversion of its hypothesis and factoring (`true`: `teqD`/`reqD`, as before; `false`: plain `teq`/`req`). |
| `Completeness/Unifier/RewriteRow.v` | Stage 7.6i. `rewrite_row_spec`: for a whole second row `R`, if `Sg` respects the environments, `Sg R` can present the label (`Surf`, which holds exactly when the row has an entry for it or a closed tail) and `rewrite_row` succeeds, then the extension `S2` of `Sg` to the fresh variables respects the new environment, `Sg` factors through the rewrite, and `Sg R` equals the rewritten row with the entry in front, up to `req`. The walk has a case per constructor: the closed end (presence `Bool`), the row variable (`rewrite_row_var_complete`), a field, a presence entry, and the found entry. `rewrite_row_complete` is the call `unify_rD` makes (the guard never blocks, `side_guard_passes`; the front entry is present, so presence and field agree and the rests are equal). `ap_cong_on` (substitutions that agree up to conversion on the atoms of a type give converted images) and `nfR_ap_nfR` (the normal form commutes with substitution up to `req`). Not yet threaded through the unifier's induction. Stage 7.6l: the walk takes `SurfP` (the row presents the label with a presence that is no `Bool`) in place of `Surf`, and `rewrite_row_complete` drops the field condition at the tail, because its front entry is present. |
| `Completeness/Unifier/Occurs.v` | Stage 7.6j. The occurs checks by size. `po`/`pos`: a variable occurs in a type or row with every entry above it present under the substitution. `po_size`/`pos_size` bound the size of the image from below by the size of the variable's image, `nf_sz` says the normal form leaves sizes alone, and `bind_row_occ`/`bind_prop_occ` conclude the occurs check passes from the unifier (`reqD`/`teqD`) and that hypothesis. `bind_row_pres_complete`/`bind_prop_pres_complete` are `bind_row_sorted_complete`/`bind_prop_sorted_complete` with it in place of "the variable does not occur". |
| `Completeness/Unifier/Plain.v` | Stage 7.6j. `unify_t_complete`/`unify_r_complete`: the plain unifier on the closed fragment of `Completeness/Unifier/Unify.v`, with `drop_abs` for `nfR D` and plain `teq`/`req` hypotheses. The group arm of `unify_tD` hands its payload to it. |
| `Completeness/Unifier/RecordFree.v` | Stage 7.6j. The record-free pieces of the unifier's completeness: `Sem` (the extension respects the environment, `Sg` factors through the step at `teqD`), `SI` (the images of the old variables are record-free over atoms below the new supply), `Img`, and the lemmas on `rf` types the later stages read (`rf_ap`, `ftv_ap_rf`, `ap_factor_rf`). The unifier's completeness over the fragment is `unify_stepG` (`Completeness/Conversion/Live.v`). |
| `Completeness/Unifier/RecordRows.v` | Stages 7.6k and 7.6l. `unify_tD_complete_full`/`unify_rD_complete_full`: the unifier W calls is complete on mu-free types and rows with variables and presence entries, and on tag groups outside `mu` (stage 7.6m: `spn`, the payload spells the parameters and every slot is used by a tag), when every entry is present under `Sg` (`ps`/`psr`: the presence's image is `Unit`), `Sg` respects the environment (`KR D DT Sg`: sorts, row kinds, lacks sets) and the row sorts satisfy `DrowW` (every row variable's sort is `Any`, `Eq`, `Numeric` or `Quot`; a type variable has any sort, and an atom of sort `Numeric` or `Quot` may be sent to a record). The plain unifier (`unify_t`, `unify_r`) succeeds beside it with the same result at the same fuel. The induction threads `(D', n', S2)` through every arm of `unify_tD` and `unify_rD` (`bind_prop`, `bind_row` on either side, the rewrite with `S2 ∘ s1 ∘ sp ∘ s0`); `Pkg` is one step's promise (supply, `DrowW` and `KR` at the new environment, fragment images over atoms below it, present entries, factoring at plain `teq`/`req`), `Pkg_comp` composes two, `ps_pull` carries the presence hypothesis to a recursive call. The leaves read the stages of `push_sort`/`push_sort_r` off a successful call (`bind_prop_unfold`, `bind_row_unfold`, `RenN`, `pkg_close_T`, `pkg_close_R`) and take existence from `bind_prop_sorted_complete`/`bind_row_sorted_complete`; `pkg_bind_prop` has a scalar case for `Literal` only: an atom of sort `Any`, `Eq`, `Numeric` or `Quot` takes `pkg_bind_prop_ae`, which pushes the sort onto the fields of a record (a `Literal` field atom pushed to `Quot` is bound to `Float`, so `RenN` allows `Float`; `push_sort_shape`). Absent entries are not covered (they wait on #667). |
| `Completeness/Core/Constructs.v` | Stages 7.7, 7.7e and 7.7f. The derivations of the core: `ctyping Av` (`ntyping` restricted to variables at a scheme, constants, `program`, a call, `if`, the operators, a comparison, `float(e)`, `let` of a non-value and `let` of a value; types `PEv`: even and record-free), `ctyping_typing`, and the lemmas the cases of the induction (`Completeness/Conversion/VarScheme.v`) use: `instantiate_mono`, `rh_rf`, `fsub`, `gen_ren_sc`, `apS_sfix_fixed`, `Live_env`. |
| `Completeness/Core/Context.v` | Stage 7.7f. The induction's invariants: `SOk`/`GOk`/`GLive` over schemes (`sfix`), `Live`, `LEv`, `LOld`, `Avoid`, `limg`/`lnext`. |
| `Completeness/Unifier/RowKinds.v` | Stage 7.7f. `RA D` (trivial row kinds) and `unify_tD_rf_drk`: a record-free unification changes no row kind. |
| `Completeness/Core/Freshen.v` | Stage 7.7c, L3: freshening a generalizing binder. `mk_rename_even` (the `mk_rename` bijection with even fresh atoms), `typing_let_even` and `typing_letrec_even` (a `T_Let` or `T_Letrec` derivation has another whose generalized atoms are even and outside any finite set, with the premises re-derived at the renamed type; the `T_Let`/`T_Letrec` cases of `typing_tsubst_gen_mut` at the identity substitution with the renamer parameter of `tsubst_gen_core_ren`, `Soundness/Sound.v`). |
| `Completeness/Core/NormalForm.v` | Stage 7.7c, L3: a normal form for `typing`. `ntyping Av D G e T` is `typing` with, at each `T_Let` and `T_Letrec`, generalized atoms that are even and outside `Av`, where each rule hands its premises the atoms of its own judgement and of its siblings. `typing_normal` (every derivation over an environment of finite support has one, at the same judgement and any `Av`, by induction on the size of the term) and `ntyping_typing` (the converse). |
| `Completeness/Core/MonoConversion.v` | Stage 7.7g. The monomorphic core. `rtyping`: `typing` at `d_any` restricted to variables, constants, `program`, a call, `if`, the operators, a comparison, `float(e)` and `let` (a binding stays monomorphic, of a value too), with every type record-free. `rtyping_typing` forgets the restriction; `rtyping_ren` renames a whole derivation by an atom map; `swap_even` (from `mk_rename_even`) and `sch_mono_gen` are the swap and the scheme equivalence the polymorphic conversion reads. The conversion of `rtyping` to `ctyping` and `infer_complete_core_mono` are gone (stage 7.9i): `rtyping` embeds in `ptyping` (`Completeness/Fragment/MonoEmbed.v`). |
| `Completeness/Conversion/ContextEquiv.v` | Stage 7.9. `ctyping_equiv`: `ctyping` moves across `denv_eq`, `ctx_equiv` and an avoid set equal as a set (`instP_equiv`, `atc_equiv`). The conversion uses it for a `let` of a value that generalizes nothing. |
| `Completeness/Fragment/Collapse.v` | Stage 7.9. The collapse and the headline of the record-free core. `psi` sends a record, a recursive type, a tag group or a bound index to `Float` (which satisfies every sort) and is the identity on a record-free type; `teq_psi`, `teqD_psi`: convertible types have one image, because `teq` keeps the head, so a conversion step needs no counterpart. `mtyping` is the monomorphic core over arbitrary types, with the conversion rule; `mtyping_typing` shows it is a restriction of `typing`, `mtyping_rtyping` collapses it to `rtyping` at the images. `infer_complete_core_plain` (proved in `Completeness/Fragment/MonoEmbed.v`, pinned in `assumptions.expected`): for a closed core program with an `mtyping` derivation, the algorithm succeeds from some fuel on, with a record-free type of which `psi` of the derivation's type is an instance under a substitution that respects the result's sorts; on a record-free type that is the derivation's own type. |
| `Completeness/Fragment/PolyLet.v` | Stage 7.9b. The polymorphic `let`. `ptyping D G e T` is the record-free core of `rtyping` over contexts of schemes and an arbitrary kinding environment, with `P_Let`: a `let` of a value generalizes every atom of its binding's type the context lacks, at sorts `k` (`Numeric`, `Eq`, `Any`) the binding's derivation is checked under, and a use instantiates the scheme at record-free types (`pinst`). `ptyping_typing` shows it is a restriction of `typing` (through `T_Let_nopin`); `ptyping_ren` renames a derivation along an involution of atoms, the environment (`dren`) and the schemes' bound atoms (`rens`) with it; `ptyping_al` moves a derivation between contexts whose schemes have the same free atoms and instances (`sch_al`). |
| `Completeness/Fragment/PolyLetSwap.v` | Stage 7.9b. The swap of `ptyping`. A swap (`swap_poly`) fixes the atoms the environment sorts above `Any` (`nonany`) and moves the rest to fresh even atoms; a generalizing `let` renames only its binding's derivation, and its body moves to the renamed scheme by `ptyping_al` (`sch_rel`, `sch_al_rel`). `swap_poly_f` states the swap for any renamer with the properties `swap_props`, so `Completeness/Fragment/PolyCore.v` can supply one chosen as a function of the avoid-set. The conversion of `ptyping` to `ctyping` that this file once held is gone (stage 7.9i); `ptyping_ctypingQ` replaces it. |
| `Completeness/Core/Spelled.v` | Stage 7.7. `spn` as a lemma: `declared_gwf` (every group `decl_entries` reads out uses each of its `nparams` parameters in some tag, from `type_slots_facts`, `cases_slots_facts`, `nparams_le`) and `spn_declared` (`spn w 0 (spine Ts)` for `Ts` of length `nparams w`). |
| `Completeness/Conversion/Representatives.v` | Stage 7.8b. Canonical representatives of a conversion class: `erT`/`erR` replace the field of each absent entry by `Unit` (`req_absf` makes it free), `er_teq` (the representative is `teq` to its argument), `er_sub` (it mentions no atom its argument does not) and `er_inv` (`teq` types have the same atoms in their representatives). `rewrite_row_var_canon` (`Completeness/Unifier/Sorts.v`) uses it so that a step's extension mentions only atoms the substitution does (`Cov`, carried by `Pkg`). |
| `Completeness/Conversion/Discharge.v` | Stage 7.8a. The discharge of held equations is complete: `dis_complete`/`dis_top_complete` (the unifier's completeness iterated over the equations, `HOkC`/`HEq`/`HOkC_step`), `infer_closed_elab_held` (the closed entry point). |
| `Completeness/Conversion/Live.v` | Stage 7.8c. What a step carries past record-free types. `LiveG E F L LR D Dd S` (the live type atoms and row variables: sort or kind, the atoms the images mention satisfy `E` and `F`; an atom of sort `Numeric` or `Quot` may be sent to a record), `restrG` (the full substitution the unifier needs: `Sg` on the live atoms, `Float` and the empty row elsewhere), `unify_stepG` (the unifier's step on `pf` types from `unify_tD_complete_full`), `SemG` (the step, with `SIg`, the factoring on live atoms and rows and the bounds carried through `Cov`) with `SemG_id`, `SemG_comp`, `SemG_fresh`, `PLive` (presence atoms sent to `Unit`, `psA_ps`, `PLive_step`) and `DoneG` (`Done` over the fragment, returning `HOkC` of the held equations) with `DoneG_const`. |
| `Completeness/Conversion/LiveRecordFree.v` | Stage 7.8d. `rf_back` (a `pf` type whose image is record-free is record-free and its variables go to record-free types) and `unify_tD_rf_rr` (a record-free run moves no row variable), which `unify_stepC` uses to read `unify_stepG`. `SemG_fresh_row` (a fresh row variable) and `LiveG_fresh_pres` (a fresh presence atom). |
| `Completeness/Conversion/Bounds.v` | Stage 7.8e (partial). `er_ap_sub`: under `ps S T`, the representative `erT (apT S T)` mentions the atoms of the representatives of the images of `T`'s variables and row variables. `AvoidE` is `Avoid` on representatives (`AvoidE_limg`, `AvoidE_next`, no `teqD_rf_eq`). `SemW` is `SemG` without its non-composing bound clause, with `SemW_id`, `_fresh`, `_mono`, `_weaken`, `_unfresh`, `_comp`, `_live_ap`, `_factor`. The induction is not rebuilt on them yet (the plan, section 4, says why). |
| `Completeness/Conversion/Schemes.v` | Stage 7.8f. `sch_leT Pt D sd sa`: an instance of the derivation's scheme is `teq` to an instance of the algorithm's (`instT Pt`, the instance of `instP` with the image class `Pt`), with the free-atom inclusions on the representatives `erT`/`erR` (`ftv_schE`, `frv_schE`). `sch_leT_refl`, `_trans`, `_inst`, `_env`, `_ext`, `_extr`; `sch_leP_T` embeds `sch_leP` on record-free schemes (`Pt = PEv`). `frozenE` is `frozen` on representatives (`frozen_E`, `frozenE_pin`). `er_ap_atoms` (the atoms of the representative of an image come from those of the variables' images), `er_ap_sub_frv`, `vis_of_ps`, `er_lc`, `er_rf`. |
| `Completeness/Conversion/GenMono.v` | Stage 7.8f. `gen_monoT`: `gen_mono` for `sch_leT`, with the derivation's type only convertible to the image (`teq T1 (apT S2 T')`), `pf T'` and `ps S2 T'`, over any image class `Pt` closed under the five operations the proof uses (`PEv`, or evenness with local closure). |
| `Completeness/Conversion/Context.v` | Stage 7.8f. `gen_mono_letT` (`let_frozenT`, `let_pin_frozenT`), `CIT` (`CI` over `sch_leT`, monotypes at plain `teq`) with `CIT_env`, `CIT_frozen` (reads `frozenE` off `CIT`), `CIT_cons`, `CIT_cons_sch`, `CIT_dom`, `SchIT_inst`. |
| `Completeness/Conversion/ContextW.v` | Stage 7.8g. `SemC`: a `SemW` on the live type atoms with the record-free facts the core reads off a conversion, and its calculus (`SemC_id`, `SemC_fresh`, `SemC_unfresh`, `SemC_comp`, `SemC_env`, `SemC_agree`, `SemC_sid_after`); `unify_stepC`, the unifier's step from `unify_stepG`; `CI_stepW`, the step on `CIT` (a scheme's bodies `apT (sfix S2) (apT s body)` and `apT (sfix Sg) body` are `teq` by `ap_factor`, and `sch_leT_conv` moves the comparison across); `CIT_agree`, `CIT_lookup`; `next_factsW`, `AvoidC_limg`/`AvoidC_next`/`AvoidC_fresh` (`AvoidE` on representatives); `DoneW`, the induction's conclusion. |
| `Completeness/Conversion/VarScheme.v` | Stage 7.8g. `var_sch_doneT` (a variable at a scheme, from `SchIT_inst` and `fsub`) and `SemC_ext`, which `Completeness/Conversion/VarFragment.v` reads. The induction over `ctyping` (`infer_complete_core`), `infer_complete_core_closed` and the helper lemmas only they used are gone (stage 7.9i): `Completeness/Fragment/Induction.v`'s induction covers the core. |
| `Completeness/Conversion/ContextRecords.v` | Stage 7.8h (partial). The induction's invariants past `rf`: `sfixS` (a derivation's substitution with the atoms and rows a scheme quantifies fixed), `SchIP`/`CIP` (the context comparison over it), `SOkP`/`GOkP`/`GLiveP`/`GPsP` (fragment bodies, live rows, entries present under the extension); `sfixS_step`, `SOkP_apS`, `ps_stepP` and `CI_stepP` (the step on the context, carrying `GPsP` with `ps_pull`); `next_factsP`; `DoneP` (the conclusion on `SemW`, returning `HOkC`), `DoneP_const`, `DoneP_of_DoneW`. |
| `Completeness/Conversion/ImageClass.v` | Stage 7.8j. The image class of an instance: `qprT` (presence atoms of a body), `instQ` (`instT` plus `RowSorts` and `PresI`), `sch_leQ` and its calculus, `sch_leQ_conv` (convertible bodies whose presence atoms do not grow), `qpr_ap_mut`/`qpr_ap_fwd`. |
| `Completeness/Conversion/Rehold.v` | Stage 7.8j. What a use of a scheme re-holds: `rhf_t` (the replaced fields in equation order), `fvx` (the extension that sends each field variable to its field), `rh_teq` (the rewritten type is convertible to the original and every equation holds), `rh_struct`, `rhf_atoms`. |
| `Completeness/Unifier/BindProp.v`, `Completeness/Unifier/BindRow.v`, `Completeness/Unifier/RecordRows.v` (stage 7.10e) | Arithmetic on a record. `push_sort_shape` (a pushed atom goes to a variable or, for a `Literal` atom at sort `Quot`, to `Float`), `bind_prop0_sorted_complete` and `bind_row_fin_complete` without the `cmpb` premise on field atoms, `RenN` and `vren` with `Float` images, `DrowW` and `RowSort` in place of `Drow`, `NN` and `NR`, `pkg_bind_prop_ae` at `Numeric` and `Quot` (the record case), `pkg_bind_prop_nl` for `Literal` only. `NoRecordArith`, `NNI` and `NNL` are gone from the chain and from the headlines. |
| `Completeness/Conversion/Done.v` | Stage 7.8j. `DoneQ` (the induction's conclusion with the equations' types packed into the result type, `pack`), `HOkC_stepW` (held equations along a `SemW`), `seq_Q` (two runs in sequence). |
| `Completeness/Fragment/RecordFreeCore.v` | Stage 7.9c (first part). Record constructs as cases of the induction over the fragment. `DoneQ_of_DoneW`: a record-free core run is a `DoneQ` that holds no equation, so a core subterm can be the premise of a record construct. `DoneQ_proj` and `DoneQ_restrict`: from a premise run whose type is convertible to `{l : A | R}` (`A`, `R` in the fragment and even; for `restrict`, `R` lacking `l`), the run of the projection (the restriction) succeeds, its step composes with the premise's by `SemW_comp`, its equations move along the unifier's step by `HOkC_stepW`, and the result type is `A` (`{R}`). The unifier is the already-proved `unify_stepG` at a fresh type atom and row variable (`LiveG_fresh_rowv`), so no new unifier argument. Not yet a closed theorem: the rest of the `ctyping` rebuild over the fragment and the conversion from `typing` are open. |
| `Completeness/Fragment/Kit.v`, `Completeness/Fragment/Cases.v` to `Completeness/Fragment/CasesVariables.v`, `Completeness/Fragment/Induction.v` | Stage 7.9d. `ctypingQ`: `ctyping` over the fragment (types even and in the fragment, monotype contexts, no generalizing `let`). `infer_complete_Q`: from any state the run of a term is a `DoneQ` convertible to the derivation's type, for variables at monotypes, constants, numerals, function, call, `if`, `float`, arithmetic, comparison, `let` of a non-value, conversion, projection and restriction (7.9e adds the record literal, tag construction and `match`). The kit holds the shared bundles (`FrQ`, `QS`, `Acc`); the cases are one lemma each. |
| `Completeness/Fragment/RecordLiteral.v`, `Completeness/Fragment/TagPayload.v`, `Completeness/Fragment/TagConstruct.v`, `Completeness/Fragment/Arms.v`, `Completeness/Fragment/Match.v` | Stage 7.9e. The record literal, tag construction and `match` as cases of `infer_complete_Q`. `QFields`/`DoneF` run a method-free literal's fields in order (`infer_fields`), threading `Acc_step`; `Q_rec` is the literal. `QTagLib` holds a run of fresh atoms standing for the derivation's group parameters (`supds`, `Lx`, `QS_fresh_list`, `QS_unify_fresh_list`) and the payload lemmas (`pf`/`ps`/free atoms of `tag_payload`); `Q_con` unifies the payload's type with the tag's payload at those atoms. `QArms` carries the parameters and result type through `infer_arms` (`ArmsCtx`, `ArmsStmt`, `DoneA`; one lemma per arm form), `Q_match` unifies the scrutinee with the group, takes one more fresh atom for the result type and runs the arms. `ctypingQ` gains `CQ_Rec`, `CQ_Con`, `CQ_Match` with the field and arm judgments `ftypingQ`, `armsQ`, under one mutual induction. |
| `Completeness/Fragment/CasesVariables.v`, `Completeness/Conversion/ImageClass.v`, `Completeness/Fragment/Kit.v` (stage 7.9f, partial) | A variable at a scheme. `CQ_Var` reads a variable at an `instQ` instance of any scheme the derivation's context binds, and `Q_var` runs it: the run's entry is a monotype (`Q_var_monorun`) or a scheme the derivation's compares with (`Q_var_sch`, by `var_sch_doneQ`). `PresI` is now a class premise: an instance sends each quantified presence atom to `Unit`, which closes the `Unit`/`Bool` gap of 7.9d (the `Bool` instance is the paused absent-entry line). `QS` no longer says the run's context binds monotypes. The generalizing `let` is not proved; the plan's 7.9f note records the two things it needs. |
| `Completeness/Fragment/NoPresenceUse.v` (stage 7.9g, partial) | `rh_t_nil`: a use of a scheme none of whose fresh presence atoms is the presence of an entry of the body holds no equation. |
| `Completeness/Fragment/NoPresenceUnifier.v` (stage 7.9g1) | The unifier leaves no presence variable. `nv`/`nvr` say every presence is literally `Unit`; `NvS s` says a substitution's images are `nv`. `rewrite_row_nv` is the pending-presence step (the fresh presence `p` of `rewrite_row`'s binding is discharged by any `NvS` substitution that sends the returned presence to `Unit`); `unify_nv_aux` is the induction over the fuel for `unify_t`, `unify_r`, `unify_tD`, `unify_rD`, giving `unify_t_nv` and `unify_tD_nv`. `GNvP` is the same invariant on the run's context, and `nv_NoPres` turns it into the hypothesis of `rh_t_nil`. |
| `Completeness/Fragment/LetDerivationReads.v` (stage 7.9g2, partial) | What the generalizing `let` reads of the derivation's environment. `sat_er_loc` and `rkok_er_loc` read a sort or kind off the atoms of the canonical representative; `LiveG_dd` and `CIP_env` move the live clauses and the context relation between two derivation environments that agree there; `nv_noqpr` and `PresI_nv` say a scheme over an `nv` body asks nothing of an instance's presences. `Completeness/Conversion/GenMono.v` gains `gmT_inst_w`, which returns the instance `gen_monoT` builds and its images (`gmT_inst` is derived from it). |
| `Completeness/Fragment/LetRunContext.v`, `Completeness/Fragment/LetScheme.v` (stage 7.9g3, partial) | `nv_ps`; `pf_img` (the images of a type's atoms are in the fragment when its image is); `CIP_frozen` (the derivation's context holds the atoms of the run context's representatives); `teq_pf_er` (conversion preserves fragment membership of representatives); `er_ap_lct`. `instAt` also states `prf` of row images. |
| `Completeness/Fragment/LetComparison.v`, `Completeness/Fragment/LetRunState.v`, `Completeness/Fragment/LetGeneralizing.v` (stage 7.9g4) | The generalizing `let`. `CQ_Let` takes its premises as functions of a set `B` the generalized atoms avoid; `Q_let` is its case of `infer_complete_Q`. `gen_mono_letQ` (the comparison as `sch_leQ PQ`), `AvF`/`AvF_limg` (avoid-set on atoms and row variables), `QS_env`, `SemW_av`, `SemW_agree`, `SemW_sid_after`, `QS_bind_sch`, `gen_ren_scQ`. |
| `Completeness/Fragment/PolyCore.v` (stage 7.9h) | `ptyping` embeds in `ctypingQ`: `ptyping_ctypingQ` redoes the conversion with `CQ_Let`'s avoid-set. `swap_g` is the renamer of `Completeness/Core/Freshen.v` as a function of the avoid-set (a witness in `Type` by `constructive_indefinite_ground_description_nat`, no axiom), `let_swap` its facts at a `let`; `pinst_instQ` reads a record-free instance as `instQ` (`RowSorts` and `PresI` vacuous). Each premise's environment is moved by `ptyping_pw` before the induction hypothesis applies, so `ctypingQ` needs no invariance under equal environments. `closed_unpack` reads a closed `DoneQ` as the closed entry point's run. `infer_complete_core_poly` (pinned in `assumptions.expected`) is now a corollary of `infer_complete_Q_closed`. `infer_complete_records_poly` (pinned in `assumptions.expected`) is the headline over the fragment: for a closed `ctypingQ` derivation, which already excludes spread and `Bool` presence, the closed run succeeds from some fuel on, erases to the program, and its type has an instance under a sort- and kind-respecting substitution that converts to the derivation's type. `infer_complete_core_closed` is gone (stage 7.9i, below). |
| `Completeness/Fragment/MonoEmbed.v` (stage 7.9i) | `rtyping` embeds in `ptyping` (`rtyping_ptyping`: a variable is read at `sch_mono T`, `pinst_mono`). `infer_complete_core_plain` (pinned in `assumptions.expected`) is now a corollary of `infer_complete_core_poly`, hence of `infer_complete_Q_closed`; `core_identity` and `core_comparison` run through the same path. |
| `Completeness/Fragment/FromTyping.v` (stage 7.9i) | The conversion from `typing`. `qtyping` (mutual with `qftyping` and `qarms`) is the fragment of `typing` that `ctypingQ` covers, in `typing`'s own premises (`bin_sig`, `arms_wf`, `teq`, a variable's `instQ`), every limit a named premise of one rule: types in `PQ`, no `Bool` presence (`PresI`), conversion by `teq` only, a `let` of a value is a `QT_Let` (it may generalize), no spread, `letrec`, method or `fold`. `qtyping_typing` shows it is a restriction of `typing`; `Completeness/Fragment/AnyHeadline.v` converts it through `atyping` (`arms_wf_b_complete` and `bin_sig_cases` serve the conversion). `infer_complete_typing_records` (pinned in `assumptions.expected`) is the headline: for a closed `qtyping` derivation the closed run succeeds from some fuel on, erases to the program, and its type has an instance, under a sort- and kind-respecting substitution, that converts to the derivation's type. |
| `Completeness/Fragment/AnySchemes.v`, `Completeness/Fragment/AnyRenaming.v`, `Completeness/Fragment/Any.v`, `Completeness/Fragment/AnyConversion.v`, `Completeness/Fragment/AnyHeadline.v` (stages 7.9j and 7.9k parts A and B) | Renaming over rows, tags and `match`, over contexts of schemes. `atyping` is `qtyping` without the premises that fix a derivation's atoms: invented types are `pf` only (not even), and a `let` reads its variable at the binding's own type, so it covers `T_LetMono` at a value. Its contexts bind schemes and a variable is read at an `instA` instance (`instQ` with images in the fragment but no condition on their atoms); `instA_instQ` moves an instance of an even type to the even one `instQ` reads. `rsch` renames a scheme (quantifiers, body, sort and kind functions), `sch_alA` and `ctx_alA` relate alpha-variants, and `atyping_al` moves a derivation between contexts whose schemes are alike (`CtxOf` is gone). Renaming is by a pair `(gt, gr)` of involutions, one on type atoms and one on row atoms (`rxp`; `rx g` is the diagonal), because nothing in a `typing` derivation keeps the namespaces apart. `atyping_ren_mut` renames a derivation along the pair and moves it to a pointwise equal kinding environment. `cv_anc` swaps each node's invented type to fresh even atoms (`swap_node`), moves the sub-derivations, and applies the induction on expression size; a chain of conversions is one (`atyping_anc`). `atyping_typing` shows the class is a restriction of `typing`; `qtyping_atyping` shows each closed `qtyping` derivation is one of `atyping`. `infer_complete_typing_records_any` (pinned in `assumptions.expected`) is the headline: any closed `atyping` derivation, at any type. The kinding environment satisfies `Dsupp2 D N` (sort and row kind `Any` outside a finite even set `N`) and every swap, a pair `(gt, gr)` of involutions from `swap_node`, fixes `gats G` and `N` (`FixP`); `Dsupp2_LEnv` adds a `let`'s generalized atoms to `N` (stage 7.9k part B). Part C (`Completeness/Fragment/AnyLet.v`, below) adds the generalizing `let`. |
| `Completeness/Fragment/AnyLet.v` (stage 7.9k part C) | The generalizing `let`. `atyping` gains `AT_LetG` (the body reads `gen (pin_ctx Tm G) T1 k rk`, the bound term is typed under `LEnv`), and `atyping_mono` moves a derivation to an environment that only refines sorts (`env_mono`), so `atyping_pw` is its corollary. `let_norm` swaps once, fixing the context, the support `N` and the `let`'s own type, so that the atoms the scheme leaves free are even. Then for each avoid-set `B` a swap `(gtB, grB)` (a function of `B`, from `mk_rename_even_sig2`, which is `Rn`: an involution to even atoms outside `B`) sends the generalized atoms to even atoms outside `B`; the bound term moves by `move_let_bound` (the renamed `LEnv` differs from the original only at atoms the swap sends out of the support, where it refines), and the body keeps its derivation because `gen_al_swap` shows the renamed scheme has the same instances. `cv_letG` is the `CQ_Let` case of the conversion. `qtyping` loses `NoGenLet`, its conversion goes through `atyping` (`qtyping_atyping`), `infer_complete_typing_records` is a corollary of the `_any` headline, and `qtyping_ctypingQ` is gone. |
| `Completeness/Groups/Shape.v`, `Completeness/Groups/Unify.v`, `Completeness/Groups/Letrec.v`, `Completeness/Groups/AnyLetrec.v` (stage 7.10a) | A recursive group (`letrec`) of functions. `ctypingQ` gains `CQ_Letrec`, `atyping` gains `AT_Letrec` and `qtyping` gains `QT_Letrec`, each in the shape of the generalizing `let` with the unit type pinning nothing: the members are typed under `LEnv` with the group's name bound at the monotype of its row, and the body at `gen (pin_ctx typ_Unit G)`. `rll` ties the members' labels to the row, `group_row` to the run's fresh variables, and `supds` sets those variables to the derivation's types. `unify_grp_cpl` shows the plain unifier meets each member with its variable, so `unify_mem`'s fallback is never taken and the members come back unchanged. `Q_letrec_core` runs the members from the extended state, `unify_grp`, then the body from the generalized group (`gen_mono_ctxQ` compares the schemes over any pair of contexts). `letrec_norm` and `cv_letrec` rename an `AT_Letrec` node twice as `cv_letG` does a `let`. `T_Letrec_unit` reads the unit-pinned rule as `T_Letrec`. W is complete on every shape of function group; no premise was added. |
| `Completeness/Fragment/ObjectLiteral.v` (stage 7.10b) | The object literal (a record with method fields). `T_Obj` needs each method's type equal, up to unrolling, to a function from the shared receiver, and the receiver holds the method's own entry, so every derivation of it types the method through a recursive type. `meths_flat` is `meths_shared` with the unrolling taken out (the method's type is `teq` to the function). `sz` and `srow` count a type's constructors, an absent entry as nothing; `teq_sz` says `teq` keeps the count, and `meths_flat_no_meth` follows: a type `teq` to a function from a record that holds the type itself would be larger than itself, so a literal whose methods meet the receiver without unrolling has no method field. `qtyping` gains `QT_Obj` (the fields read through `fs_plain`, `meths_flat` as a named premise), and `qtyping_atyping` discharges it with `meths_flat_no_meth`; `atyping` and `ctypingQ` gain no rule. The line to statement B: the fragment's own premise would be `unroll_eq`, which needs the inversion "two `pf` types that are `unroll_eq` are `teq`", not proved (ADR 0034 names the same gap), and the real object literals need `mu`, `fold` and `unfold`. |
| `Completeness/Conversion/Done.v`, `Completeness/Fragment/Kit.v`, `Completeness/Fragment/Cases*.v`, `Completeness/Fragment/RecordLiteral.v`, `Completeness/Fragment/TagPayload.v`, `Completeness/Fragment/TagConstruct.v`, `Completeness/Fragment/Arms.v`, `Completeness/Fragment/Match.v`, `Completeness/Fragment/RecordFreeCore.v` (stage 7.9g1) | `DoneQ` concludes with the held equations `nil` (the `H` binders are gone from `Q_run0`, `Q_run`, `DoneQ_inv`, `DoneQ_mk`, `Acc` and every case), a step `NvS s` and a type `nv T`. `QS` gains `GNvP` on the run's context, `QS_next` and `Acc_step` take the step's `NvS`, and every unifier call (`unify_stepQ` and its wrappers, the projection and restriction cases) proves its step `NvS` from the unifier lemma. The older conclusion survives as `DoneQH` for `var_sch_doneQ`; `DoneQ_of_H` reads it as a `DoneQ` once the run is shown to hold no equation (`infer_var_nv`). `infer_complete_Q` and `infer_complete_Q_closed` stay closed. |
| `Completeness/Conversion/VarFragment.v` | Stage 7.8j. `var_sch_doneQ`: a variable at a scheme over the fragment, quantified rows and presences included, concluding `DoneQ`; `ps_inst_mut`, `SemW_ext`, `instQ_cls`. |
| `Soundness/Meta.v` | Re-exports `LocallyNameless.v`, `CanonicalForms.v`, `Progress.v` and `ConvInversion.v`. The metatheory: locally-nameless infrastructure (via a computable `lc_at`), `typing_regular`, canonical forms (L7), typing inversions, and **Progress**. |
| `Calculus/Subst.v` | The Hindley–Milner substitution-algebra groundwork: the type/row-substitution algebra and `teq_ap`, the structural L4 lemmas (`typing_sch_equiv_ctx`, `typing_ftv_mono`), the free-variable facts of a bijective renaming, and `gen_more_gen` (generalizing over a smaller context quantifies more, at the sorts the extra atoms already had). What `Calculus/Freshening`/`Calculus/SubstHM`/`Soundness/Sound` build on. |
| `Calculus/Freshening.v` | Freshening infrastructure (finite-atom permutations, `mk_rename`) feeding the T-Let freshening (#151). |
| `Calculus/SubstHM.v` | Capture-avoiding scheme substitution `casch` and its instance-preservation `casch_inst` (#151). |
| `Calculus/Num.v` | The integer arithmetic behind whole-number literals and the 64-bit `Int` range, kept apart because ZArith defines notations that clash with Metalib's `x ~ T`. |
| `Calculus/Literals.v` | Reads the argument of `e_num` as an integer, so `e_num 3` works in a file that never imports ZArith (and in the generated printer table). |
| `Examples/Operators.v` | Phase 1 of ADR 0037: worked examples (and the inference algorithm run on a few of them) for `Unit`, strings, `if`, the operators on `Int`, `Float`, `String` and `Bool`, and the Int-to-Float coercion; and the generic operators: a numeral at `Float`, `float(1.5)`, and a `let`-bound function used at `Int` and `Float` but not at `String`. Which programs type, what they evaluate to, which trap (division by zero, overflow), and which have no derivation (`1 < "a"`, `true + true`, `if 1 then ...`, a numeral-sorted function used at `String`), and a numeral in a record that stays one type across the body's uses (`shared_numeral_not_int`). |
| `Examples/Recursion.v` | Phase 2 of ADR 0037: worked examples for the value restriction (which terms `is_gen_value` accepts), a generalized binding used at two types, a recursive group (its typing, its unrolling, a run) and a group member that is not a function (no derivation). |
| `Examples/TagGroups.v` | Phase 3 of ADR 0037: worked examples for tag groups: `Hit(3)`, a `match` that runs, an `else`, `Link(1, Link(2, Empty))`, and what has no derivation (a match missing a tag, a repeated arm, a tag outside the group, a list that mixes element types). |
| `Calculus/Presence.v` | Presence rows (phase 4): the old row equivalence `req0` (no `pre` or `abs`), the normalizer `nf`, `presence_inv` (a record literal's row equals `l ^ P : T ; R` only when `P` is `Unit`, or `Bool` with the row equal to `R` and no `l`), and `rm` (the first field of a row) respecting `req`. |
| `Calculus/RecordArithmetic.v` | Record arithmetic (ADR 0012): `row_sig` (every field of a row takes the operator), `bin_sig_record`, and `zip_typing`, which pairs the fields of two records typed by rows equivalent to one numeric row and types the record of operator applications that `rec_zip` builds. Progress and preservation use it. |
| `Calculus/SpreadRestrict.v` | Spread and restrict (phase 4): the inversions, and `spread_step_typing` and `restrict_step_typing`, which preservation uses. |
| `Examples/SpreadRestrict.v` | Phase 4 of ADR 0037: worked examples for spread (an update, an extension, one `set_x` for a record with and without `x`), restrict, and what has no derivation (a type-changing update, a restrict on a record without the label). |
| `Calculus/RowKinds.v` | Stage 7.2: worked examples for row kinds: a comparison of two records whose open row has an `Eq` tail, a spread onto a row variable that lacks the label, and `let set_x = program(p) do {...p, x: 1} done in set_x({y: true})`, where the scheme quantifies a row variable that lacks `x`. |
| `Examples/Comparison.v` | Phase 6: worked examples for the `Eq` sort and structural comparison: `()` compares, a function does not, `same = program(x) do x == x done` is used at `Int`, `String` and `Unit`, records compare equal in either field order, by their second field when the first ties, and in label order, nested records compare, a record holding a function is not `Eq`; tags compare by position (`Low < Medium < High`), a list lexicographically with a prefix first, and a recursive tree by `fold`. The differential test covers the algorithm. |
| `Examples/RecordArithmetic.v` | Record arithmetic, worked: a record sum, a nested product with the fields in another order at both levels, a record with a non-number field (no derivation). |
| `Soundness/Sound.v` | The start-here essay and **Soundness**, over `SchemeSubst.v`, `ContextSubst.v`, `TypeSubst.v` and `TermSubst.v` (it re-exports them). The general substitution lemma `typing_tsubst_gen_mut` (freshening the let-generalized variables so `gen` commutes with a capturing substitution, `casch_gen_sch_equiv`, and so the sorts they carry survive), with `typing_weaken` (L4) and `typing_denv_agree` / `typing_inst_gen` (a derivation moves between two kinding environments); then term substitution **L6a/L6b** (`typing_subst_gen_mut`), **Preservation** and **Soundness**. All axiom- and admit-free. |
| `Syntax/Grammar.v` | Generated from `grammar/goat.peg` by `parser/examples/emit_coq.rs` (`make gen-grammar`); `make check-grammar` fails on drift. Never hand-edited. |
| `Syntax/Peg/Peg.v` | Ford-style relational PEG semantics of the generated grammar over a token stream, and **T2** `peg_deterministic`. |
| `Syntax/Denotation/Denotation.v` | The denotation of core-fragment parse trees as Ott terms (curried, locally nameless via `close_exp`, labels interned by first occurrence, a block's leading function bindings grouped as a `letrec` by `bind_group`, a record with a spread as the nest `spread_nest`, a rest pattern as the lets and restricts of `unpack`, tags resolved through a table of declared tags, `match` arms read as the calculus reads them, a list literal as `Link` and `Empty`), and its local closure. |
| `Syntax/Denotation/Runs.v` | Runs of function declarations in a block (phase 8, group placement): the least closed prefix of a run (`run_split`, `run_prefix`), `run_blk` (a run always denotes something, for the totality of T1) and `hoist_run` (a run that uses no earlier value is hoisted, however it splits, which the printer's group needs). |
| `Syntax/Denotation/Runs.v` | Runs of function declarations in a block (phase 8, group placement): the least closed prefix of a run (`run_split`, `run_prefix`), `run_blk` (a run always denotes something, which totality needs) and `hoist_run` (a run that uses no earlier value is hoisted, however it splits, which the printer's group needs). |
| `Syntax/Shape.v` | The forests the core rules can produce, the shape of each core node's children, and totality: every valid, complete core tree whose tags are declared has a denotation. |
| `Syntax/Parse.v` | **T1** `parse_denotes_lc`, with the two-pass tag table (`Den_goat`, `goat_known`). |
| `Syntax/Peg/Exec.v` | The executable parser (phase 8, stage 8): `pf`, the PEG interpreter with a fuel bound on the depth of its recursion, and `pf_sound` (an answer of `pf` is an answer of the relation `peg`); `parse_fuel` is `pf` at the top rule, and `parse_fuel_denotes_lc` is T1 for a stream it accepts. Out of fuel is `None`, so there is no completeness theorem and T1 needs none. |
| `Extract/Parser.v` | Extracts `parse_fuel` and `rule_name` to OCaml for the parser differential (`differential/parse_driver.ml`). |
| `Syntax/Lexer/Lexer.v` | The lexer (phase 8, stage 1, ADR 0030 amendment): `lex` from a list of Unicode code points to tokens. Each class of token is a function that returns how many code points it matches; the lexer takes the longest, the earlier class on a tie, and an unmatched code point is a token of its own. The two Unicode predicates for code points of 128 and up are arguments; ASCII is decided in the model. Tied to `parser::lexer::lex` by `make differential` (`differential/lex_driver.ml`). |
| `Syntax/Lexer/Spec.v` | What makes `lex` a lexer: `lex_concat` (the tokens spell the source, no gap, no overlap) and `lex_nonempty`; `step_longest` (the token is the longest any class matches) and `step_class` (a class matches it, no earlier class matches that much); `word_boundary` (a keyword or `true`/`false` is never followed by an identifier character, so `done` is a keyword and `doner` a name); a name and a whitespace run are maximal (`name_maximal`, `whitespace_maximal`). |
| `Syntax/Lexer/Barrier.v`, `Syntax/Lexer/Step.v` | Whitespace is a barrier: a class of token that holds no whitespace reads the input only up to the first whitespace code point, so two inputs that agree up to it give it the same match (`number_stable`, `name_sm_stable`, `word_len_stable`, `prefix_len_stable`). `step_stab`: the token at the start of `x ++ z` is the token at the start of `x ++ z'` when it ends inside `x` and `z`, `z'` start with whitespace or are empty, with two guards for the classes that can reach into `z'` (a comment, and `start at`). |
| `Syntax/Lexer/Text.v` | T1 over text: `lex_toks` maps the lexer's tokens to the PEG's, `parse_text_denotes` says a source that `lex` and the PEG parse denotes a locally closed term, and `lex_toks_trivia_independent` says the parser's tokens depend only on the tokens that are not whitespace or comments. The two Unicode predicates are declared here (`xid_start_hi`, `xid_cont_hi`), and `parse_text_denotes_xid` is T1 at them, resting on exactly those two. |
| `Syntax/Lexer/Edit.v` | The formatter's link (ADR 0041): `edits_preserve_tokens`. Replace whitespace tokens of the lexed text, one after another, by non-empty runs of whitespace that keep a line break after a comment and do not make `start at` out of `start` and the next token, and the text of the result lexes to the result, so its tokens other than whitespace are the original's; `edits_preserve_parse` says it parses the same. An edit that inserts a gap or leaves none can join two tokens and is not covered. |
| `Extract/Lexer.v` | Extracts `lex` to OCaml for the differential test. |
| `Syntax/Peg/Tactics.v` | Helper tactics (`pok`, `pfail`) that build derivations of the PEG relation. No theorem lives there. |
| `Syntax/Printer/Printer.v` | The printer: a closed core term to its parse tree and token stream, binders named by depth (`v0`, `v1`, ...) and a recursive group's members by the depth of the group (`g0_0`, `g0_1`, ...), mirroring the curried style of `checker/tests/core_roundtrip.rs`. It carries the groups in scope (`Grp`: the depth of each group's binder and its member count). A program is the declarations of the tag groups `D` (a group is a `gdecl`: a name and the slot codes of each tag; the tag at position `tg` is named `k` and `tg` ticks, then `_`, then the group name) and then its expression; a tag built from its payload is a name applied to the slots, and a match writes each arm as the tag's name, the names of its slots and the body. |
| `Syntax/Printer/Chain.v`, `Syntax/Printer/Primary.v`, `Syntax/Printer/Block.v`, `Syntax/Printer/Tags.v`, `Syntax/Printer/Decl.v`, `Syntax/Printer/Parses.v` | The parse side of T3: a printed chain, each primary and postfix, records and bindings, a tag's call and a match with its arms, the tag declarations, and every printed block, each with the ordered choices that could commit wrongly shown not to. |
| `Syntax/Printer/Arm.v`, `Syntax/Printer/Induction.v` | What the printer needs of a match arm: its term is the bindings of the slots of its payload over a body that does not use the payload (`arm_chain`, `unused`), the body is printed past them (`arm_body`), and an induction principle (`exp_fields_mutind_chain`) whose hypothesis for a tag or an arm covers the payload's slots and the body, which are not children of the term. |
| `Syntax/Printer/Instantiate.v`, `Syntax/Printer/Slots.v` | Reading a printed term back: `inst_rec` replaces each bound index by the variable of its binder's name and a projection from a group by the variable of that member; `close_inst` (a binder closes its variable again) and `bind_inst` (binding a group's names turns the member variables back into projections from the group) say the term is recovered. `Syntax/Printer/Slots.v` is the arm: the denotation of `Tag(x0, ..., xm) then body` closes the payload's variable and the slots' names, and that is the arm's term (`arm_close`). |
| `Syntax/Printer/Foreign.v`, `Examples/Foreign.v`, `Inference/Host.v`, `Inference/HostSound.v` | Foreign declarations from text. The printer writes a host type as `x = foreign "m" "n" (P0, P1) -> R`, each parameter a base type or a declared foreign type by name, and a foreign type as `x = foreign type "m" "n"`; `print_foreign_roundtrip` says a signature parses and denotes the entry and the host constant, `print_foreign_type_roundtrip` that a type declaration parses, binds the unit value and makes its name denote the type's group (`named_boundary`, `named_host_ty`). `Examples/Foreign.v` also runs T1 on a program that declares `image` and a function over it. `Examples/Foreign.v` parses `forward = foreign ... forward(10)`, denotes it, and applies T1; it also reads `[Number]`, `{x: Number}` and `(Number) -> Bool` as calculus types and shows two signatures are rejected. `Inference/Host.v` is the algorithm in a context of foreign entries (`infer_closed_host`, the one the differential extracts). `Inference/HostSound.v` proves it sound: `infer_closed_host_sound` says a term it accepts, over foreign names at boundary arrow types, has an elaboration the typing rules derive in the host context (at a kinding environment that constrains finitely many atoms) and that erases to the term; `infer_closed_host_not_stuck` combines that with `progress_host` and `preservation_host`, so the elaboration, run against any host (any value of each foreign function's return type, or a trap), reaches only values, steps and traps. Whole-program T3 still covers closed terms; a program whose free variables are the declared foreign names would need `scoped`, the block printer and the denotation proofs (`Syntax/Printer/Chain.v`, `Syntax/Printer/Block.v`, `Syntax/Printer/Instantiate.v`, `Syntax/Printer/Denotes.v`, `Syntax/Printer/Top.v`) generalised to free names, which this change does not do. |
| `Syntax/Printer/Denotes.v`, `Syntax/Printer/Labels.v`, `Syntax/Printer/Top.v`, `Syntax/Printer/Recover.v`, `Syntax/Printer/Lookup.v` | The denotation side: the printed tree denotes the term (`print_den`; a group's members are the hoisted functions of its block, `DK_hoist`), the label table is the first-occurrence table of the term's labels, the top rule parses it. `Syntax/Printer/Recover.v` and `Syntax/Printer/Lookup.v` read the declarations back: the table a printed group builds is its tags in order by name and the group as written (`decl_entries_print`), a name finds its tag (`lookup_cn`), and no name the printer gives a binder is a tag. |
| `Syntax/Roundtrip/Roundtrip.v` | **T3** `print_parse_roundtrip`, over a declaration table and a term: the text parses, the tree denotes the term over the table its declarations build, and the groups declared are `D`. |
| `Syntax/Roundtrip/Host.v` | **T3 for programs that call foreign names**, `print_parse_roundtrip_host`: an entry of `Ts` that is a foreign type's group (`host_group (nm i)`) is declared `v_i = foreign type "m" "n";` and binds the unit value, and the signatures of the others may name those types (`HostItems`; the table the program denotes under is `tynames 0 Ts`); the program declares the host types `Ts` as `v_i = foreign "m" "n" (P0, P1) -> R;` and then runs a term `e` scoped at depth `length Ts`, so its bound indices below that are the foreign names. The text parses, the tree denotes `hwrap var_of 0 Ts e` (a `let` of each host constant `var_of (host_name (nm i))` around `e`), and the groups declared are `D`. `print_parse_roundtrip_of_host` recovers the closed case. |
| `Examples/Roundtrip.v` | Terms meeting T3's hypotheses (a spread, the unit value, and a pair of mutually recursive functions among them), and one failing the label hypothesis. |
| `Syntax/Precedence/Precedence.v` | Operator runs (phase 8, stage 3): `resolve`, the fold of a flat run of operands and operators into a term by `prec` (`or` loosest, left-associative, `not` at level 3 taking the operand after it), the same stack algorithm as `lower.rs`. The connectives are derived forms: `a and b` is `if a then b else false`, `a or b` is `if a then true else b`, `not a` is `if a then false else true`, so the calculus does not change. `resolve_total` (a run of operands joined by operators always resolves) and `resolve_lc` (it is locally closed). |
| `Syntax/Precedence/Table.v` | Generated by `checker/tests/precedence.rs`: for every operator pending on lowering's stack and every infix operator that arrives next, whether lowering folds the first, observed by lowering real source. Coq proves `prec` gives the same 210 answers, so `prec` and `lower.rs` cannot drift. |
| `Syntax/Printer/TagTable.v` | Generated by `checker/tests/core_roundtrip.rs`: 80 terms that build and match tags (four groups, with every kind of slot, a case with no slots, and an `else`) and the token streams the Rust printer writes after the four declarations; Coq checks its printer agrees. |
| `Examples/TagRoundtrip.v` | T3 through tags: a program that declares `Shape`, builds a `Circle` and matches on the shapes meets every hypothesis and reads back; two groups of one name, and parameters out of order, are not accepted. |
| `Syntax/Printer/Table.v` | Generated by `checker/tests/core_roundtrip.rs`: 200 terms (strings, `Float` literals, `if` with and without an `else`, spreads, operators and recursive groups included) with the token streams the Rust printer writes; Coq checks its printer agrees. |
| `Examples/ParseHypotheses.v` | A fuel-bounded PEG interpreter, sound for the relation, parsing small programs; T1 applied to three of them, the recursive-group program `countdown` shown to denote the `Examples/Recursion.v` term that types as an `Int`, and a rest pattern shown to denote two restricts. |
| `Examples/TagMatch.v` | Tags, `match` and lists, worked (phase 8, stage 4): the tables the `tag` declarations of Examples/TagGroups.v's `list_g`, `level` and `shot` build, a list literal shown to denote the term Examples/TagGroups.v types as a list of Int, and T1 applied to a program that declares a tag and matches on it. |
| `Examples/Loops.v` | Loops, worked (phase 8, stage 5): `repeat`, `for ... from ... to` and `for ... in` each shown to denote the tail-recursive term of `Syntax/Denotation/Denotation.v` (`counted`, `each_term`), and T1 applied to a program that runs each. |
| `Examples/HostCalls.v` | Foreign host calls, worked (phase 6b): a `forward = foreign ... (Number) -> Unit` context entry, the call `forward(10)` typed at `Unit`, run to `()` by `st_host`, `st_app1` and `st_beta`, trapped by `tr_host`, and never stuck by `soundness_host`; a two-parameter type is a `host_ty` and a record parameter is not. It also types the four write builtins as host names (`builtin_ctx`: `(String) -> Unit`, `(Float) -> Unit`, `(Int) -> Unit`, `(Unit) -> Unit`, all `host_ty`), and a `trap` as `diverge` in a branch (`typing_diverge`, `Syntax/Denotation/Denotation.v`). |
| `Examples/Block.v` | The block, worked (phase 8, stage 6): an empty program, a program that ends in a binding, `a; b`, `program()`, `f()`, and a function written after a value it uses, each shown to denote a locally closed term. |
| `Examples/Groups.v` | Function groups, worked (phase 8, group placement): two functions that name each other are one group, hoisted when neither uses a value (`DK_group_hoist`) and placed after the value one of them uses otherwise (`DK_group_late`). |
| `Syntax/Groups/Split.v` | Group placement, the member side of split/merge (phase 8). `typing_drop_closed`: a derivation under a binding whose scheme has no free variable does not use the binding when the term does not mention it; `typing_drop_mono` (a mono binding is `mono_below_closed` such a scheme, by `ctx_le`). `group_member_apart`: in a `T_Letrec` premise over `A ++ [l, m] ++ B`, a member `m` that does not mention the group's name is typed in the context the group sits in, at the type its row gives it; `group_member_joined` is the converse (weakening). `fs_app`, `row_app`, `field_typing_app_inv` split a run of fields and its row. |
| `Syntax/Groups/Restrict.v` | Group placement, the members that stay (phase 8). `group_restrict`: the members `A ++ B` of a group, typed with the group's name at the whole row, are typed with it at the row without the removed field `l`, when no member projects `l` from the name (`pu_fields`: the name occurs only as `e_proj (e_fvar p) l'` with `l' <> l`). `typing_restrict_mut` is the induction behind it: a `let` or `letrec` inside a member generalizes over the free variables of the context, and a record that loses a field loses the variables only that field mentioned, so the proof binds the removed field's type under a fresh name (the context's free variables stay the same set) and drops the name afterwards (`field_typing_drop_mono_mid`). `typing_own_row` / `field_typing_own_row`: a derivation in the environment the whole row extends (`grp_env`) is a derivation in the environment of a sub-row, by `typing_tsubst_gen_mut` at the substitution `drop_t`/`drop_r` that sends the variables only the whole row has to `Float` and the empty row (`own_row_respects`: `Float` satisfies every sort and the empty row has every kind, so the sorts the whole group chose are respected). `group_split_premises` combines them: from the `T_Letrec` premise of `A ++ [l: m] ++ B` at one name, the premise of the group `A ++ B` at the row without `m`, and `m` typed in the group's context at its field's type in the environment of its own one-field row. |
| `Syntax/Groups/Body.v` | Group placement, the body of a split group (phase 8). `rn p p' l`: the rewrite of `e_proj (e_fvar p) l` to `e_proj (e_fvar p') l` on a term whose group name `p` is open, with what the typing rules read of a term's shape preserved (`rn_is_gen`, `rn_fn_group`, `rn_arms_wf`, ...); `po_exp p`: `p` occurs only under a projection; `split_body l`: the same rewrite on the bound term, `open_split` (opening the rewritten term at the inner name and the outer one is the rewrite of the term opened at the outer one). |
| `Syntax/Groups/Rename.v` | Group placement, the body typed through the rename (phase 8). `typing_rename_mut`: a derivation under the whole row's scheme `gen G (Record (RA ++ [l: Tx] ++ RB))`, for a term that reads the name only by projection, is a derivation of `rn p p' l e` under the schemes of the row without `l` (outer name) and of `[l: Tx]` (inner name); `inst_gen_sub`: an instance of a scheme restricts to an instance of the scheme of a part of its body; `teqD_row_hit`: the field at `l` of a converted row is the converted type. |
| `Syntax/Groups/Letrec.v` | Group placement, split/merge forward (phase 8). `letrec_split_fwd`: `letrec (A ++ [l: m] ++ B) in e` types at `T` only if `letrec (A ++ B) in letrec [l: m] in split_body l e` does. The row's decomposition `(RA, Tx, RB)` is fixed once for the cofinite run (`row_app_len_inj`: the length of `RA` is the number of fields of `A`), which lifts `group_split_premises` from one name to `T_Letrec`. |
| `Syntax/Groups/Denotation.v` | Group placement, `Den`'s group split at a member (phase 8). What `bind_group` gives the terms: the group name occurs only as a projection (`pu_bind_mut`, `po_bind_group`), a member that mentions no member is unchanged (`bind_group_free`); `den_group_split`: `wrap_group (xsA ++ x :: xsB) (vsA ++ v :: vsB) b` types at `T` only if the group of the others around the group of `v` alone does. |
| `Syntax/Groups/Widen.v` | Group placement, the reverse of `group_restrict` (phase 8). `group_widen`: members that never project `l`, typed with the group's name at a row, are typed with it at the row that has `l`; `teqD_rows_ins` is the converse of `teqD_rows_apart`. |
| `Syntax/Groups/Sorts.v` | Group placement, the sorts of the whole group (phase 8). `rows_apart`, `k_join`; `typing_wide_env`: a derivation in the environment of one row is one in the environment of a bigger row whose sorts agree on the first's variables. |
| `Syntax/Groups/Joint.v` | Group placement, `inst_wide`: an instance of a part's scheme is an instance of the whole group's. |
| `Syntax/Groups/Unrename.v` | Group placement, the body typed back (phase 8). `rn_inv`, `typing_unrename_mut`: a derivation under the two parts' schemes of the rewritten body is one under the whole scheme of the original. |
| `Syntax/Groups/Merge.v` | Group placement, split/merge backward (phase 8). `letrec_split_bwd`, `letrec_split_bwd_typing`, `den_group_merge`: under disjoint rows, what the checker types as two groups `Den`'s one group types. |
| `Syntax/Groups/Relabel.v` | Group placement, relabelling (phase 8). `rl`, `rlb`: the rewrite of `p.l` to `p.(s l)` on a term whose group name is open, and on the bound term (the group is the index `k`); `lab_fields`, `lab_row`: the same renumbering on the fields and the row. `hproj_mono`, `hproj_gen`: an instance of the group name's scheme that unfolds to a record with a field `l'` is matched by one of the relabelled scheme with a field `s l'`. `typing_relabel_mut`: the induction on the derivation. `relabel_letrec_typing`: `letrec fs in e` types at `T` only if its relabelling by a map one-to-one on the group's labels does, the name read only through projections. |
| `Syntax/Groups/RelabelIff.v` | Group placement, relabelling both ways (phase 8). `relabel_letrec_iff`: for a map `s` with an inverse `t` the two terms type alike (`rlb_inv_mut`, `lab_fields_inv`); `letrec_body_map`, a map on the body of a group inside a derivation; `rlb_lc`, `rlb_open_gt`, `po_notin`, `po_unopen_mut`, the shapes of a bound term. |
| `Syntax/Groups/RelabelDenotation.v` | Group placement, the split group in the checker's numbering (phase 8). `out_perm`, `inn_perm`: the permutations of the natural numbers that move the removed member's label to the end of the outer group and swap the inner group's with `0`. `split_group_fresh`: `den_group_split`'s term numbered afresh, the outer labels `0 .. n-2` in order (`fresh_labels`) and the inner `0`; `split_fresh_iff`: it types as the positional term does; `den_group_split_fresh`, `den_group_merge_fresh`. |
| `Examples/ListPatterns.v` | List patterns, worked (phase 8, stage 8): a `match` of list arms, a destructuring from a value that is not a literal, one from a literal and a function with a pattern parameter each parse, and T1 applies. |
| `Examples/PatternGaps.v` | The gaps phase 8 closes, worked: a record pattern as a parameter and a `match` of `true` and `false` with no `else` denote the terms lowering builds, and T1 applies to a program that has each; a match on literals that needs an `else` and a tag payload that names no type are `Reject`. |
| `Certificate/CanonicalForms.v` | The soundness of the certificate checker's `teq` decision. `canon_typ` and `canon_row` are the canonical form of `cert/src/spec/` (rows sorted by label, equal labels in order, a present `Maybe` written as the field); `canon_teq` says two types with one canonical form are `teq`. No new premise, and no axiom. |
| `Certificate/ReceiverUnroll.v` | The soundness of the certificate checker's method-receiver decision. `unroll_receiver n T Rs` is `T` after at most `n` unrollings of a leading `mu`, a function whose argument is `teq`-decided equal to the record `Rs` (`cert/src/spec/`); `unroll_receiver_unroll_eq` says it implies `unroll_eq n T (Arrow (Record Rs) Rr)` for some `Rr`. No new premise, and no axiom. |
| `Calculus/Equi.v` | Equi-recursive type equality `ceq` (ADR 0045, decision 5, amended 2026-12-16): `mu B` equals its unrolling, so two types are `ceq` when they unfold to the same tree. It is the union of all bisimulations: a round unrolls each side to a head that is not a `mu` (`hnf`) and relates the two heads by `teq`, by the same constructor with `ceq` on the components, or by rows equal up to `req` with `ceq` on the entries (`crow`). Proved: `ceq` is an equivalence, contains `teq`, equates `Mu B` with its unrolling, is closed under type and row substitution, and has head inversions (an arrow is `ceq` only to something that unrolls to an arrow with `ceq` components; arrow, record, group and base heads never meet). `ceqD D` is `ceq` of the `nfT D` normal forms. No new premise, and no axiom. |
| `Calculus/ConvEq.v`, `Calculus/TypingEq.v`, `Soundness/TypingEqMeta.v`, `Calculus/TypingEqSpread.v`, `Calculus/TypingEqSubst.v`, `Soundness/TypingEqSound.v` | Type safety for the fold-free equi-recursive calculus (ADR 0045, decision 5; `docs/design/equi-recursive-conversion.md`). `geq D` is the equality in which `mu B` equals its unrolling, with `teqD D` as the base of a round (records and tag groups are rigid). `typing_eq` is `typing` without `T_Fold` and `T_Unfold`, converting over `geq D`. `typing_typing_eq`: `typing` gives `typing_eq` on fold-free terms. `progress_q`, `preservation_q`, `soundness_q` (and the host forms) re-prove the soundness development over it; `soundness_fold_free` is the combined statement. No new axiom. |
| `Certificate/VTyping.v` | The checkable reading of `typing` (ADR 0045, decision 2). `vtyping` has one constructor per `typing` constructor, and a derivation is a certificate: a binder (`V_Abs`, `V_Let`, `V_LetMono`, `V_Letrec`, and each arm of `varms`) opens its body at the one atom the constructor names, with its freshness a premise; `V_Var` carries the instantiation as finite maps (`csub`, `crsub`, checked by `vinst`) and has the scheme's body under them as its type; `V_Let` and `V_Letrec` carry the generalized variables and the sorts and row kinds chosen for them (`csort`, `crkind`, read as functions that default to `Any`); `V_Conv` is the only rule that changes a type, and carries the target for `teqD`. The header comment says which side conditions are decidable by a procedure over the data and which are not (`teqD`, and `D` itself). `vtyping_sound` (with `vfield_typing_sound`) proves `vtyping D G e T -> typing D G e T` by turning one fresh atom into the cofinite premise with `typing_rename_var` (`Inference/Renaming.v`). |
| `Examples/Certificates.v` | Two certificates for `vtyping`, carried to `typing` by `vtyping_sound`: `let id = program(a) do a done in {l0: id(true), l1: id(())}` (generalization, then `id` instantiated at `Bool` and at `Unit`), and a record spread read at a swapped row through an explicit `V_Conv`. |
| `assumptions.expected` | The single list of theorems, fully qualified: `make check-assumptions` generates a `Print Assumptions` script from it and fails unless all but `parse_text_denotes_xid` print "Closed under the global context" (`make check-axioms` separately bans any axiom, parameter or admit outside the two Unicode parameters, reading the `.glob` files). Formerly: T1, T2, T3, `progress`, `preservation`, `soundness`, `infer_closed_sound`, `infer_closed_host_sound`, `infer_closed_host_not_stuck`, `erase_step`, `erase_traps`, `coerce_typing`, `infer_elab_sound`, `unroll_eqb_sound`, `erase_converse`, `erase_converse_multistep`, `knot_unrolls`, `unify_k_sound`, `coerce_dec_sound`, `unify_co_sound`, `infer_guarded`, `lex_concat`, `step_longest`, `word_boundary`, `parse_text_denotes`, `edits_preserve_tokens` and `edits_preserve_parse` print "Closed under the global context", and `parse_text_denotes_xid` rests on exactly the two Unicode parameters. |
| `_CoqProject`, `Makefile` | Build. |

## Statement A's named hypotheses

**2026-12-11: the row unifier is delegated (ADR 0044, amendment 2026-12-11).** Coq no longer
proves that W's unifier is complete on rows with entries of uncertain presence (a field `l^p: T`
that exists only if its presence `p` is `Unit`). Statement A takes that step as a third named
hypothesis, `UnifierMostGeneral` (`Completeness/UnifierSpec.v`): the shape of `unify_tD_complete_full` (`Completeness/Unifier/RecordRows.v`),
widened from witnesses that read every entry present to witnesses that read each entry present or
absent, and with its conclusion up to a re-choice of the witness at atoms that occur in both inputs only
inside absent fields (`ReChoice`; ADR 0044, amendment 2026-12-14). The Verus proofs of the real unifier carry it (the audit table of `UnifierMostGeneral` in
`proofs/verus/README.md`), and `differential/rowfuzz -agree` tests its class `RowsAgree`.
`UnifierMostGeneral` also asks `nodupT` of both inputs (no label repeats on any record spine; ADR 0044,
amendment 2026-12-12). A proof of `StatementA` owes it at every `unify_tD` call. The evidence until then
is a measurement of the extracted W: 0 violations at all 328,278 `unify_tD`/`unify_rD` calls on every fifth
program of the corpus. The stronger `rows_wf` is false at W's calls (`fn(r) r.0` builds `{0:a | r5}` with
a fresh `r5` that lacks nothing).
**2026-12-14: the hypothesis is split where the Verus proof stops (ADR 0044, amendment
2026-12-14, fourth part).** `UnifierMostGeneral` is `UnifierMostGeneralOn` with no restriction, and
`unifier_most_general_of_parts` builds it from two parts. `UnifierMostGeneralCertain` restricts
the inputs to `verusClass`: a variable against a type that is neither it nor a record, or two
types with no entry of uncertain presence, no tag group and no recursive type (`certainT`). That
is the class the Verus theorem `most_general` restates (`mg_arm`, `unify/src/plain.rs`).
`UnifierMostGeneralUncertain` is the rest: unifying rows that hold an entry of uncertain presence,
or types with tag groups. Nothing proves it; `differential/rowfuzz` tests it. Statement A is not
covered unconditionally for a program whose run reaches such a call. On the checker, 4,801 of the
51,862 programs of the differential corpus make one (1,199 of them accepted), and 6,533 more make
a call kept out of the class only by a recursive type, which is how the checker types a list.
`StatementA` takes `UnifierMostGeneral` as a premise; `statementA_loopfree` and
`statementA_joinfree` take the two parts as separate premises, so they print as closed under
`make check-assumptions`. `HeadClashOnly` is now `JoinAgree`, its form without
the scalar-clash disjunct, and `CutLoops` stays. The predicates the hypothesis needs (`psA`, `ldT`,
`af` and the package `PkgF`) live in the kept `Completeness/UnifierSpec.v`. The 57 files (22,392 lines) that
only the row induction used are deleted: the `TRIS`/`TRISA`/`URFS` induction and its arms, the bind
leaves on the absent route, and the loop simulation. The last commit that builds them is
`351df872` (`git checkout 351df872 -- proofs/`); ADR 0044's amendment of 2026-12-11 lists every file.

Statement A (completeness of the inference algorithm W for `typing`) carries two named hypotheses beyond the program being typable, `CutLoops` and `JoinAgree`, and takes `UnifierMostGeneral` as a premise; its corollaries take that premise as `UnifierMostGeneralCertain` and `UnifierMostGeneralUncertain`.

**`CutLoops` (`Completeness/Loops/Free.v`, `Completeness/StatementA.v`).** In plain words: some programs build a record that would have to contain itself unless an optional field is absent, for example `t = {...s, next: x}` followed by using `x` as something that holds `s`. A typing may settle such a loop by making only some of the optional fields on it absent. The language rules (the owner's ruling of 2026-12-05, "both absent") say every optional field on the loop is absent, and the checker and W both do that, so a typing that cuts only part of a loop is a valid `typing` that the checker refuses. `CutLoops` says the derivation makes absent every presence of the program's own loops: the held equations `p => field = value` of its spreads whose field reaches itself. A program with no loop through optional fields satisfies it with nothing to check. A loop that only an open, parameter-bound row could cut is outside the "both absent" rule (owner, 2026-12-14; ADR 0044, 2026-12-14 amendment, sixth part): the checker keeps that entry possibly present, so the program is not a case the hypothesis speaks to. It is a hypothesis, not an axiom: `make check-assumptions` is unaffected. The plan (`docs/design/phase7-proof-plan.md`, stages 7.8ae, 7.8ag and 7.8bf) records why the typing relation itself cannot say it. The earlier hypothesis over every substitution, `CycleCutAll`, is gone. `StatementA` also assumes `plain e` (no `fold`, `unfold` or method field). That is a restriction the final theorem must drop, because the owner chose full statement A; the plan (stage 7.8bj) records how.

**`JoinAgree` (`Completeness/Loops/Free.v`, `Completeness/StatementA.v`).** In plain words: when a typing makes an optional field absent, and the program's own equations make it the same field as another optional field of the same label, the values the two spreads would put there must have `teqD`-equal types. A program the rules type with a dead field holding `Int` against `String` has no principal type, so statement A without this is false. It is stated over the program's held equations, their equality and the derivation's annotation, never over W's run. `JoinFree` (no two live held triples have fields the program's equality joins) implies it for every annotation (`joinagree_of_joinfree`), and `statementA_joinfree` is the corollary for a program that is `LoopFree` and `JoinFree`. It replaces `HeadClashOnly`, which also let two fields clash at a scalar head; that case is now inside `UnifierMostGeneral`.

## Phase 1: Unit, strings, `if`, and the operators on Int, Float, String, Bool (ADR 0037)

`goat_ln.ott` has the types `Int`, `Float`, `Unit` and `String`, the terms
`unit`, a whole-number literal `n` (an integer), a `Float` value `d` (opaque),
a string literal, `if e1 then e2 else e3`, `e1 o e2` and the coercion
`float(e)`, and the operator syntax `o`. `Calculus/Defs.v` adds:

- the typing rules `T_Num` (an `Int`), `T_Dec` (a `Float`), `T_Unit`, `T_Str`,
  `T_If`, `T_ToFloat` and `T_Bin`, where `T_Bin` asks the operator signature
  `bin_sig` (ADR 0017, ADR 0036) which operand types the operator takes and
  what it gives. Both operands of an arithmetic or comparison operator have one
  type, so an `Int` meets a `Float` only through `float(e)`;
- the reduction rules for `if`, operators and the coercion, with the value of
  an operator given by the relation `bin_step`;
- `Int` is a signed 64-bit integer: `+ - *` and `//` `%` step only when the
  result is in `[int_min, int_max]` (`in_int`), `//` and `%` floor, and a zero
  divisor or a result outside the range is a trap;
- `Float` is opaque. `e_dec d` carries a payload no rule reads, and every
  `Float` operation (`+ - * / // %`, `float(n)`) relates its operands to every
  `Float`, and a `Float` comparison to either boolean. That is an unspecified
  function written as a relation, so it needs no axiom or parameter, and a
  theorem about it holds for any function a compiler computes;
- a trap: `traps e k` says evaluation reaches an integer operation that divides
  by zero (`trap_div_zero`) or leaves the 64-bit range (`trap_overflow`).
  `progress` says a closed well-typed term is a value, steps, or traps, and
  `soundness` carries that along any run.

The coercion `float(e)` is what elaboration inserts wherever the checker accepts
an `Int` for a `Float`: a call whose parameter is a `Float`, an operator with a
`Float` on one side, a literal settled as a `Float`. The calculus has no
subtyping, so the rule is `T_ToFloat`: `float(e)` is a `Float` when `e` is an
`Int`. Preservation and progress cover it like any other term. That the
elaborator inserts it exactly where the checker accepts an `Int` for a `Float`
is not a theorem: the differential test checks it (`differential/README.md`),
by writing `float(e)` from the checker's own node types and requiring the
proven algorithm to accept the result with the checker's type.

`progress`, `preservation` and `soundness` hold with 0 admits, and
`make check-assumptions` checks every theorem in the list under "Theorems checked
closed" below.

What the model leaves out, each checked against `goat check` and `goat run`
(`docs/semantics.md` section 9): the embedded target's 32-bit `Int`, IEEE
rounding, infinities and NaN (a `Float` is opaque), the run-time halt of the `trap()` builtin (it types as `diverge`, `typing_diverge`, which never returns; a halting trap has no term), the
builtins `describe` (one constant of type `forall a. a -> Value`, with no typing
rule of its own: `Value` is a prelude tag group, so it is the tags-and-match
fragment) and `write_text`, `write_number`, `write_whole` and `end_line` (each a
monomorphic constant into `Unit`, so a host name, `builtin_ctx` in `Examples/HostCalls.v`; `print` is prelude code over them, ADR 0012's
2026-12-03 amendment), which the differential corpus skips as a builtin,
IEEE behavior inside a compound (a `Float`
inside a record or tag relates to every result, so a NaN's place in the order is not
modeled) and the `Ordered` sort. A comparison takes the sort `Eq` (`sat`): `Int`,
`Float`, strings, booleans and `Unit`, a record of `Eq` fields, a recursive type
whose body is `Eq`, and a tag group whose parameters are. A function inside a type
makes it not `Eq`. `cmp_rel` is the order (ADR 0036): two records compare field by
field, in the order of their labels, each label read as its first field in either
record, so `{x: 1, y: 2} == {y: 2, x: 1}` (`cr_rec`); two tags of one group compare
by position, then by payload (`cr_con_eq`, `cr_con_lt`, `cr_con_gt`); `fold` compares
its contents (`cr_fold`). `cmp_total` shows two values of one `Eq` type always
compare, by induction on the size of the first value, so a recursive type needs no
well-founded type order; `rec_align` is the record alignment fact it rests on, and
`cmp_unerase` carries it through elaboration.

What phase 6 does not prove, and where each gap is tracked:

- **Sort propagation (#623), closed in phase 7 stage 7.3.** The unifiers return the
  kinding environment and push a sort onto the variables inside the type a
  variable binds to (see "Algorithm W with sorted variables"), so
  `f = program(x) do same({p: x}, {p: x}) done` is accepted by W, as the checker
  accepts it. The five hand-written programs of #623 are in the corpus.
- **NaN inside a compound.** The compiler orders a number by `==`, then `<`, else
  greater, so `{x: 0} > {x: NaN}` and `{x: NaN} > {x: 0}` both hold, which breaks
  antisymmetry and contradicts ADR 0036's "a NaN sorts after everything". The model
  does not decide it (`cr_float` relates to every result) and no order law is
  proved for `Float`-bearing values. This is an open question for the owner
  (`docs/design/phase6-proof-plan.md`, section 9, question 1).
- **`sat_b` on `mu` and tag groups (closed, stage 7.4).** `sat_b_iff` proves
  `sat_b D k T = true <-> sat D k T`, including `mu` (the body at `Eq`), a bound
  index, and a tag group (`spine_sat_b`, which checks each parameter a tag uses),
  so W decides a comparison at a recursive type or tag group as the calculus does.
  The reader no longer skips a comparison in a program with tags.
- **The label bridge.** The calculus orders labels as `nat`, the checker by name.
  The corpus reader numbers labels in sorted-name order (`number_labels_by_name`,
  `testkit/src/bin/corpus/`), so a record comparison in the corpus means
  what the checker means. The differential test compares types, not values, so this
  and mono's derived comparison computing `cmp_rel` are trusted, not proved.
- **Order laws.** Reflexivity, antisymmetry and transitivity of `cmp_rel` on
  `Float`-free values (what `sort` relies on) are not proved; soundness does not
  need them.

One gap is accepted: `5 // 0` typed at `Float` (two bare numerals the
checker settles as `Float`, as in `f(5 // 0)` for `f = program(x) do x + 1.5 done`)
steps as two `Int`s in the calculus, so it traps with `Div_by_zero`, while the
compiled program divides decimals and gives `inf`. `+ - *` and numerals are generic over the sorts `Numeric` and
`Literal`, below. The inference algorithm (`Inference/Infer.v`) covers the
whole of phase 1: `Unit`, strings, Float values, `if`, `float(e)` and the
operators, besides functions, bindings and records, and it infers the generic
operators (below). A comparison unifies both operands with one fresh variable
of sort `Eq` (`generic_sort`), so `x < 1.5` fixes `x` to `Float` and
`program(a, b) do a == b done` is generic.

The parser fragment widens in step: a string, a `Float` literal (a `TDec` token
that denotes the opaque `e_dec`), a conditional with or without an `else` (the
missing branch is `e_unit`), and an operator run of any length (phase 8, stage 3, below).
`Syntax/Denotation/Denotation.v` reads a run through `Syntax/Precedence/Precedence.v`'s `resolve` (`Den_math`; `DM_bin` is
still the one-operator case); the printer parenthesises the operand of an
operator when it is a binding or another operation, so a printed term never
contains a run.

## Phase 2: recursion and the value restriction (ADR 0037)

`goat_ln.ott` has one new term, `letrec x = { fs } e2`: a recursive group. The
group's name `x` is one locally-nameless binder over the record of the group's
functions `fs` and over the body `e2`; a member `f` of the surface group
`letrec f1 = e1, ..., fn = en in e` is the projection `x.l` of its label. The
surface form is the n-ary letrec of `docs/semantics.md`; the single binder is
what the locally-nameless infrastructure handles, as the curried single-binder
`program` is for `program(x1, ..., xk)`. `Calculus/Defs.v` adds:

- `is_gen_value`, the value restriction's predicate (ADR 0027): unit, literals,
  names, functions, and records of those, with `float(v)` of a value and a
  `letrec` around a value (what substituting an unrolled group for its name
  needs);
- `T_Let` generalizes only when `is_gen_value e1`; `T_LetMono` types any `let`
  with a monomorphic binding, and a computed binding has no other rule;
- `T_Letrec`: the members (`fn_group`: all `program` literals) are typed with
  the group's name at the record type of the members, and the body with the
  name generalized against the context, so each use of a member instantiates
  the group afresh;
- `st_letrec`: the group unrolls at once, replacing its name in the body by
  the record of its members, in each of which the name is the group again.

`progress`, `preservation` and `soundness` cover the new terms with 0 admits.
`step_gen` (a syntactic value stays one when it steps) keeps `T_Let` after
`st_let1`; `is_gen_subst` keeps it under the term substitutions of `ST-Beta`,
`ST-LetV` and `ST-Letrec`; `tsubst_gen_core` is the capture-avoiding renaming
that `T_Let` and `T_Letrec` share in the type-substitution lemma.

The inference algorithm covers these forms (`Inference/Infer.v`, `Inference/Recursion.v`,
`Inference/Sound.v`): a `let` of a computed value is typed monomorphically
(`T_LetMono`), and a `letrec` infers its members with the group's name bound
to a row of fresh variables, unifies each member's type with its variable
(`unify_pw`), and generalizes the group's record type for the body
(`T_Letrec`). The grammar has no new
form, but the parser fragment now reads the surface group: the function
bindings that lead a block (`f = program(x) do ... done`, ADR 0003) are one
`letrec`, each member named by its position (`Syntax/Denotation/Denotation.v`, `DK_hoist`). Every
occurrence of a member's name in the members and the rest of the block becomes
the projection of that member from the group (`bind_group`). A function binding
after a value binding is placed by what it uses (phase 8 stage 6, see "The
block"). A binding whose value is a parenthesised function is a plain `let`, so
the printer parenthesises a function that is a binding's value. T1 covers groups, and
`Examples/ParseHypotheses.v` shows one program parsing to the group `Examples/Recursion.v` types. T3
does not (decided: deferred to the tail of phase 8): the printer does not write a
`letrec`, which would need the group's projections printed as bare member names.
The lexer is modelled and tied to `parser::lexer` by a differential test (phase 8
stage 1), and T1 is stated over text.

## Phase 3 (ADR 0037, amended): iso-recursive types

`goat_ln.ott` has two new types, `bv i` (the index of an enclosing `mu`) and
`mu T` (the body counts the `mu` as index 0), and two new terms `fold(e)` and
`unfold(e)`; a `fold` of a value is a value. `Calculus/Defs.v` adds:

- `open_typ k U T` (replace the index `k` by `U`, lower the ones above), the
  closure predicate `lct k T`, and the guard `gd`/`guarded`: every mention of
  the index sits under a record field and under a function type (ADR 0032);
- `T_Fold`: `fold(e) : mu B` when `mu B` is closed, `B` is guarded and `e` has
  the unrolling `open_typ 0 (mu B) B`; `T_Unfold` is its converse. `fold` carries
  no type annotation, so terms stay free of types;
- `st_unfold_fold` (`unfold(fold(v)) --> v`) and the two congruences.

`teq_mu` is congruence only. There is no unrolling equation: that is what makes
the recursion iso, and it keeps `teq_Mu_inv` (a type equal to a `mu` is a `mu`)
a plain induction. The binder is a de Bruijn index written into the grammar, not
an Ott binder: a cofinite `teq_mu` would make `teq_ap` (type equality under
substitution) need a fresh atom the substitution fixes, and so a finite-support
hypothesis on every substitution that reaches `T_Conv`. The index has no sort
(ADR 0038), and a `mu` satisfies only `k_Any`, so `kres` is untouched.

One price: `ap_open_mut` (substitution commutes with unrolling) needs the
substituted types closed. `lc_sub st sr` says so, and it rides along where a
substitution did already: in `inst` (a generic instance has closed images), in
`tr_supp` (so in `OkS`, the algorithm's substitution invariant) and in
`casch_inst`. `Inference/Infer.v` stays sound by construction: its occurs check (`occT`, `occR`)
refuses to bind a variable to a type with a free index (`lcb`), which never
fires on a type the algorithm builds. In this phase W produced no `mu`
(`docs/design/w-recursive-types-plan.md`, option C); phase 5 gave it knots and
retired `GoatInferMuFree.v`, and "Phase 5" below says what W returns now.

`progress`, `preservation`, `soundness` and `infer_closed_sound` hold with 0
admits. `canon_mu` (a value typed at a type equal to a `mu` is a `fold`) joins
the canonical forms; `teq_unroll` (equal `mu`s have equal unrollings) retypes a
fold at an equal type. `Examples/RecursiveTypes.v` shows the guard doing its job
(`no_fold_at_self_application`: a `fold` has no type equal to
`mu t. (t) -> t`, through any conversion). The parser fragment is unchanged:
`mu`, `fold` and `unfold` have no surface syntax, so T1 to T3 only gained the
cases that say a printed term is never one.

The elaboration theorem and the type of an open-extensible recursive receiver
came in phase 5 (below). Phase 3's tag signature keeps closed payload types in
the sense of `lct`, since a payload under a `mu` mentions an index.

## Phase 3 (ADR 0037, continued): tag groups, construction and `match`

The language design this models is `docs/design/closed-tags-plan.md` with the
owner's later decisions on #500: every tag is closed, and a tag belongs to a
group. `tag G = A | B(_, G) | C(Int, _)` declares tags whose payload slots are a
concrete type, the group itself (the recursion), or `_`, an implicit parameter
of the group: a fresh type at each construction, and the same type throughout
one value. A tag without parentheses has no payload. A lone `tag Ping` is a
group of one. A `match` pins its scrutinee to one group and must name every tag
of it unless it has an `else`. Lists are the prelude group
`tag List = Empty | Link(_, List)`, with `[..]` as sugar. The plan is
`docs/design/phase3-proof-plan.md`; its owner answers are on #452.

What the calculus gained, in `goat_ln.ott` (and `Goat_ott.v`, regenerated):

- a type `grp w T`, the type of a value of the group `w`, whose argument `T`
  spells the group's parameters as a spine `(T0) -> (T1) -> ... -> Unit`;
- a term `con w tg (e)`, tag `tg` of the group `w` around the payload `e`, and a
  term `match w (e) with ars`, whose arms `ars` are a list ending in nothing
  (the arms must then be exhaustive) or in `else e`. Each arm
  `tg x => e` binds one variable, the payload. The arms are a third nonterminal
  in the mutual block with `exp` and `fields`, so Ott generates `open`, `lc`,
  `fv` and `subst` for them, and every proof that inducts over terms gained a
  third conjunct.

`Calculus/Defs.v` defines the group declaration `gdecl` (the group's name as bytes,
then a list of tags, each a list of slot codes; the name makes groups nominal, so
two declarations of one shape are two types and `if c then Ping else Pong` with
`tag A = Ping` and `tag B = Pong` has no type, `ping_or_pong_rejected`. The slot
codes are `0` the group, `1` to `5` the concrete `Int`, `Float`, `Bool`,
`Unit`, `String`, and `6 + j` the group's parameter `j`), the payload type of a
tag (`tag_payload`: `Unit` for no slots, else the closed record of the slots,
labelled by position), the arms functions (`arms_find`, `arms_default`,
`arms_idx`, `arms_wf`), and:

- `T_Con`: tag `tg < length (gtags w)` around a payload of `tag_payload w Ts tg` has type
  `grp w (spine Ts)`. This is where the group instantiates its `_`s: `Ts` is any
  list of types;
- `T_Match`: a scrutinee of type `grp w (spine Ts)`; arms that name each tag at
  most once, only tags of `w`, and either every tag or an `else` (`arms_wf`,
  ADR 0037 decision 1, exhaustiveness in the rules); every arm typed with its
  variable at `tag_payload w Ts tg`, and the `else` typed, at one result type;
- `st_con1`, `st_match1`, `st_match_arm` (the arm for a finished construction's
  tag runs on the payload) and `st_match_else`; `tr_con` and `tr_match` carry a
  trap out of the subterm.

`Calculus/TagGroups.v` is the algebra the proofs need: equal parameter spines are equal
lists (`teq_spine_inv`), equal parameters give equal payloads
(`teq_tag_payload`), substitution acts on the parameters alone
(`ap_tag_payload`), and substituting into arms keeps `arms_wf`.

`progress`, `preservation`, `soundness` and `infer_closed_sound` hold with 0
admits and no axiom (`make check-assumptions`). The new canonical form is
`canon_grp_spine` (a value at a group type is a construction of one of its
tags around a value), and `match_inv` and `con_inv` are the inversions
preservation uses. `Examples/TagGroups.v` shows the rules working: `Hit(3)`, a `match`
that runs, an `else`, `Link(1, Link(2, Empty))`, `Empty` at every element type,
and what has no derivation (a match missing a tag, a repeated arm, a tag outside
the group, `Link(true, Link("a", Empty))`).

Modelling calls made for this phase, each the conservative choice, none a
language change:

- **Groups are nominal.** The recursion is carried by the group's declaration,
  not by `mu` and `fold`: `T_Con` and `T_Match` are the fold and unfold of a
  group type, built in. A value of a recursive group needs no `fold` term, and
  `mu` stays what ADR 0032 uses it for (recursive records). The declaration `w`
  sits in the type and in the term, so no tag signature threads through the
  judgment: every `typing` statement is unchanged, and no theorem has a
  well-formedness hypothesis, because the rules are sound for any `w`. (The
  owner's Q1 option A, a signature on the judgment, was written before the
  declaration moved into the group type; the declaration in the type removes
  the threading cost Q1 was about.)
- **Parameters are a spine.** The arguments of `grp w T` are `(T0) -> (T1) -> ... -> Unit`
  rather than a list or a row, so type equality (`teq_grp`) reuses the arrow's
  congruence and `typ` gains no list. A parameter slot beyond the spine reads
  `Unit`; the checker never builds one.
- **Concrete slots are the five base types.** Records, lists and functions as
  concrete payload slots (the checker allows them) need slot codes that name a
  type, not a number; that changes `gdecl`, `slot_ty` and the denotation, so it
  is left to its own ticket.
- **Rank** (ADR 0036) is the tag's position in `w`. No phase-3 rule reads it.
- **Else with full cover** is accepted, as the checker accepts it. A repeated
  arm has no derivation.
- **A payload is the closed record of its slots** (a tag with one slot, too);
  surface `Tag(a, b)` denotes to a construction of the record `{0: a; 1: b}` and
  an arm to projections of its variable, as in the plan's Q7.
- **Literal `match`, list patterns, `for`, destructuring** are not calculus
  forms (plan Q8): they denote to `if v == lit` and to nested `match`es.

Outside the proven fragment, by decision D5(b): the host's event and shape
families (`Tick`, `KeyDown`, `Circle`, `Line`, and the rest of the vocabulary)
stay open rows in the checker and are not modelled here. A `match` on a host
event with an `else` is the checker's, not the calculus's.

The parser and printer proofs (T1 to T3) are unchanged: the printed fragment
never contains `con` or `match` (`scoped` excludes them), and the denotation
functions (`close_exp_rec`, `bind_group_rec`, `inst_rec`) gained the cases that
carry the arms through. Tag declarations, construction and `match` have no
denotation yet, so `rule_map.rs` exempts `e_con` and `e_match`.

### Algorithm W on tag groups

`Inference/Infer.v` infers `con` and `match`, and `unify_t` unifies two group types
when their declarations are equal (`gdecl_eq_dec`) by unifying their spines;
different declarations do not unify. `infer_closed_sound` and `infer_mu_free`
still hold with 0 admits and no axiom (`make check-assumptions`).

- `con w tg (e)`: `tg` must be a tag of `w`. The algorithm infers `e`, takes
  `nparams w` fresh parameters (the largest `6 + j` among the slot codes, less
  five), unifies the payload's type with `tag_payload w Ts tg`, and returns
  `grp w (spine Ts)` under the unifier.
- `match w (e) with ars`: `arms_wf_b w ars` must hold (each tag at most once,
  only tags of `w`, an `else` or every tag; `arms_wf_b_sound`). The scrutinee is
  unified with `grp w (spine Ts)` at fresh parameters. `infer_arms` then walks
  the arms in order against a result variable: an arm's payload binder is typed
  by `tag_payload w Ts tg`, every arm's type is unified with the result so far,
  and the parameters and context are re-applied after each unifier. One binder
  name (`fresh_var` of the whole match) serves every arm, so `T_Match`'s
  `forall x notin L` is stated once.
- `arms_typ` is `T_Match`'s two premises on the arms (each arm under a binder,
  the `else`); `arm_lift` carries an arm's derivation across a later
  substitution, the one new fact beyond the lifts `ite` already needs.
- `mu_free` now looks into a group's spine, so `infer_mu_free` says the
  parameters are `mu`-free too (`mf_tag_payload`).

What waits: the differential test for tag programs. The checker's tag groups
(#517) are not on master, so `testkit/src/bin/corpus/` cannot write them yet;
`differential/README.md` lists what the corpus and the driver must add. The
typeset `goat.ott` and `docs/semantics.md` do not yet state the group rules.

## Phase 4 (ADR 0037, ADR 0033): spread and restrict

The language design this models is ADR 0033: `{...p, x: v}` updates a field `p`
has, keeping its type, or extends `p` with a field it lacks, and the type of a
function that does either, `program(r) do {...r, x: 1} done`, carries a
presence variable (Rémy) so that one function serves both records. The plan is
`docs/design/phase4-proof-plan.md`.

What the calculus gained, in `goat_ln.ott` (and `Goat_ott.v`, regenerated):

- a row entry `l ^ P : T ; R` (`row_Maybe`): the field `l` at `T`, present when
  the presence `P` is `Unit`, absent when it is `Bool`, unknown when it is a
  type variable. `P` is a type, so a presence variable is a `typ_Var` and
  `ftv`, `gen`, `inst` and substitution handle it unchanged; the pun is the
  checker's (`PRESENT = Unit`, `ABSENT = Bool`);
- five rules of row equivalence: congruence, `l ^ Unit : T ; R ≅ l : T ; R`,
  `l ^ Bool : T ; R ≅ R` when `l # R` (the spine of `R` names no `l` and ends in
  `nil`; `rlacks`, embedded before the relation), and the swaps of a `Maybe`
  entry past an `Ext` entry or another `Maybe` entry;
- terms `spread(e1, l, e2)` and `restrict(e, l)`. A multi-field spread is the nest
  of single ones, and a rest pattern with `k` labels is `k` restricts;
- `T_Spread` (`e1 : {l ^ P : T ; R}`, `e2 : T` gives `{l : T ; R}`) and
  `T_Restrict` (`e : {R0}` and `rm l R0 T R` gives `{R}`, where `rm` is the first
  `l` of the row, skipping other entries); `st_spread1`, `st_spread2`,
  `st_spread` (`fs_set`: replace the first `l`, or add one in front),
  `st_restrict1`, `st_restrict` (`fs_drop`), and `tr_spread1`, `tr_spread2`,
  `tr_restrict`.

`progress`, `preservation` and `soundness` hold with 0 admits and no axiom
(`make check-assumptions`); `typing D G e T` is unchanged. Progress needs no new
idea: a finished base is a record literal, and `fs_set` and `fs_drop` are total.
Preservation is where the model pays. `presence_inv` (`Calculus/Presence.v`) answers
which presence the type of a literal's row can have: the normalizer `nf` turns a
`Unit` entry into a field and drops a `Bool` entry whose normalized tail lacks
its label; `nf` commutes with every `req` rule up to `req0`; and a literal's row
has no `Maybe` entry, which `req0` counts. So the literal's row meets
`l ^ P : T ; R` only through `Unit` (the field is there, and an update keeps its
type up to equality) or a lacking `Bool` (no `l`, and the row equals `R`).
`rm` respects `req` by induction on the derivation, both directions for `sym`.
The guard `gd` of a recursive type skips the field type of an absent entry,
because `abs` drops it and a guard that counted it would not survive equality.

Modelling calls made for this phase, each the conservative choice:

- **`lacks` is syntactic in `req`.** `l # R` holds only of a closed spine, so it
  is stable under substitution and `teq_ap` needs no new idea. A row variable's
  lacks facts live in the kinding environment instead and reach the typing
  judgment through `T_SpreadL` (the section on row kinds below), so a spread
  whose base ends in a row variable that lacks the label (the remainder of a rest
  pattern put back) has a derivation.
- **Scoped labels stay.** A row may hold a label twice and the first one wins, so
  a spread or restrict touches the first. The checker's rows never do (ADR 0033
  decision 5); the calculus accepts a superset of types, which is sound.
- **A presence is a type, ill-sorted ones included.** `P` instantiated at `Int`
  is stuck: no rule reads the slot except `pre` and `abs`, so such a row never
  equals a record literal's, and no value has it.
- **Restrict carries its premise.** `T_Restrict` states `rm`, not "`R0` is
  `l : T ; R`", because preservation of the latter needs `req` to cancel an
  entry (the completeness direction `Calculus/Rows.v` does not prove); `rm` commutes
  with `req` instead.
- **The `method` flag of a row entry is not modelled** (phase 6).

Algorithm W infers both terms (`Inference/Infer.v`, `Inference/UnifySound.v`).
`rewrite_row` presents a label with a presence: `Unit` for a field the row has,
`Bool` for a closed row that has none, and for a row variable a binding to
`l ^ p : a ; r'` with `p` fresh. `unify_r` treats a plain field as a presence of
`Unit` and unifies the presences, the field types and the rests. A spread
unifies the base with `{l ^ p : T2 | r}` and returns `{l : T2 | r}`, and a
restrict unifies with `{l : a | r}` and returns `{r}`. `infer_sound`,
`infer_closed_sound` and `infer_mu_free` keep 0 admits and no new axiom, and the
differential test compares spread and restrict programs (`differential/README.md`).
The calculus's syntactic `l # R` holds of a closed row alone; phase 7 stage 7.3b
extends the algorithm with lacks facts on row variables.

A type that would contain itself through entries that can go absent has every such entry on the cycle cut (owner ruling 2026-12-05). The checker cuts the union of all cycles its held equations close at generalization; W cuts per `let`, so the two agree except across lets on cycles that share an entry, which statement A names as an exception (`docs/design/phase7-proof-plan.md`, stage 7.8ai).

What waits, each its own ticket: the typeset `goat.ott`. The parser fragment now reads spread and rest patterns (the
section on the parser claim says how).

## Phase 5 (ADR 0037, amended): the elaboration theorem, methods and dot calls

**What is proved.** The checker's types are equi-recursive (a type equals its
unrolling); the calculus's are iso-recursive (`fold` and `unfold` are terms). The
two meet in Algorithm W, which returns the elaborated term:

- **The elaboration theorem.** `infer_elab_sound`: if W accepts a program `e` it
  returns `(D, e', T)` with `typing D nil e' T` and `erase e' = e`. `erase` drops
  `fold` and `unfold`. There is no second, equi-recursive typing relation, so
  "the same behaviour" is `erase_step` (a step of `e'` is a step of its erasure,
  or an `unfold(fold v) --> v` that erasure cannot see), `erase_traps`, and the
  typed converse `erase_converse` / `erase_converse_multistep` (a step of the
  erasure is reached by `e'`).
- **W ties knots.** `unify_k` binds a variable to a recursive type when it
  occurs in the type it meets and every mention is guarded (`knot_unrolls`,
  `unify_k_sound`). The equality it decides is the bounded-unrolling relation
  `T ~~[n] T'`, searched by `unroll_eqb` (`unroll_eqb_sound`, not complete).
- **Head coercions.** Where a type meets its unrolling, W writes one `fold` or
  `unfold` at that node (`coerce_dec_sound`, `coerce_typing`, `unify_co_sound`),
  so `erase e' = e` holds exactly. A difference below a function type or a record
  field would need an eta-expansion; W refuses such a program (a deep coercion).
- **Guardedness.** `infer_guarded`: every recursive type W returns is guarded
  (every mention of the binder sits under a record field and a function type), so
  `T_Fold` and `T_Unfold` apply. `bind_k` refuses a type with an unguarded mu
  inside, which gives the knot-tying unifier's substitutions this property with
  no hypothesis on its arguments.
- **Recursive groups.** `unify_grp` ties the members of a `letrec` group to the
  slots of their names and puts the head coercions of a member's result under its
  lambda (`unify_grp_sound`), so `g = program(p) do {a: p, b: g(p)} done` elaborates
  with a `fold` where the record is made.
- **Methods and `self`.** `fs_meth` is a field of the record spine that steps and
  substitutes as a plain one. `T_Obj` types a literal with methods and gives all
  of them one receiver (`meths_shared`: each method's type equal up to unrolling
  to a function of one receiver, the literal's row plus a tail): the shared
  receiver of ADR 0034 decision 2 is a rule. A spread, restrict or record
  arithmetic builds a plain record (`fs_plain`). W's literal case (`infer_obj`,
  `tie_obj`) infers each method body with the receiver in scope and unifies the
  slots with the fields afterwards; `infer_sound` types the result by `T_Obj`.
  `Examples/Methods.v` works the `ball` with a `moved` method through, with `big =
  {...ball, size: 10}` typed at a wider receiver.
- **Dot calls in the parser fragment.** `r.f(a)` on any receiver is in T1: a path
  repeats the receiver (`DP_dot_path`), another receiver binds a hidden `let`
  (`DP_dot_bind`), and `r::f(a)` is `(r.f)(a)` (`DP_take`). See "The parser claim".

**Theorems checked closed** (`assumptions.expected`, `make check-assumptions`, 29):
`peg_deterministic`, `parse_denotes_lc`, `print_parse_roundtrip`,
`print_parse_roundtrip_host`, `progress`,
`preservation`, `soundness`, `infer_closed_sound`, `erase_step`, `erase_traps`,
`coerce_typing`, `infer_elab_sound`, `unroll_eqb_sound`, `erase_converse`,
`erase_converse_multistep`, `knot_unrolls`, `unify_k_sound`, `coerce_dec_sound`,
`unify_co_sound`, `infer_guarded`, `cmp_total`, `cmp_unerase`, `lex_concat`,
`step_longest`, `word_boundary`, `parse_text_denotes`, `edits_preserve_tokens`,
`edits_preserve_parse`, `pf_sound` and `parse_fuel_denotes_lc`. 0 admits, no axioms. The lexer theorems hold for any answer
of the two Unicode predicates; `parse_text_denotes_xid` is the same T1 at the two
declared parameters `xid_start_hi` and `xid_cont_hi` (whether a code point of 128
or more may start or continue an identifier: the tables of `unicode_ident`, checked
by the differential test), and `make check-assumptions` requires it to rest on
those two and nothing else.

**What the differential test covers.** `make -C proofs differential` on this
commit: 51590 programs written, 50163 compared with 0 mismatches, 1412 skipped
by the driver, and the lexer differential 88405 sources, 4864168 tokens, 0
disagreements, and the parser differential (phase 8 stage 8: `parse_fuel`
extracted and compared with `parser::interp::parse`, tree for tree) 156357 sources (69025 of which parse), 7875014 tokens,
0 disagreements. Phase 8 stage 8 reads list patterns (below): the reader lowers a
program that needs lists with the prelude's `tag List` declaration (they were
"does not lower"), reads lowering's trap as `diverge` where it is the `else` of a
match, and a generator writes 12000 programs of list patterns. 39 programs of the
repository's sources and 6695 generated ones are compared that were not; 70 more
of the sources use a list in the type of the result: the corpus now writes a group
type `(grp N T0 ...)` (`(mu mK. (grp ...))` when a parameter mentions the group's
own binder) and the driver compares it (`Typ_Grp`), so 69 of those 71 programs are
compared and 2 are recursive-type programs the algorithm refuses; 25 are host tags. Inferring a recursive group before the value bindings between its
members (#628) brought in 59 of the 65 programs it used to skip; the other 6 use
a later feature or are real cycles the checker rejects. The reader numbers labels
in name order, which wrote 206 more programs than before (a corpus line repeats
only if its term, mode and verdict do) and changed no checker verdict. Of the 43
programs whose checker type is recursive, 32 are compared and 11 refused. Phase 8
stage 6 reads a program that ends in a binding (the value of the last binding: the
checker gives `x = 1` the type of `x`), a function or call with no parameters (a
hidden parameter pinned to the unit value, and a call passing the unit value), and
an `if` without an `else` (`ite c t unit`); the three skips are gone and their
programs, 70 of them before this stage, are compared with 0 mismatches. The
corpus reader's skips, by the feature that keeps a program outside the calculus
(the first of a fixed order that it uses):

| Count | Skip |
| ---: | --- |
| 8224 | does not lower (the checker rejects it before typing; 3000 of them generated list patterns with an arm no earlier arm leaves reachable) |
| 124 | tags and `match` |
| 113 | an inferred type the corpus cannot write |
| 41 | `print` or `trap` |
| 23 | the checker rejects a method used as a plain function or the reverse (`MethodFlag`) |
| 7 | arithmetic on non-primitive operands (`+ - * // %` on records and `Unit`; `/` on records is compared since stage 7.7b) |
| 4 | a numeral of 2^30 or more |
| 2 | a rest pattern with no fields |
| 12 | none of the above, among them the real cycles (a group member reading a value that calls the group), which the checker rejects |

`MethodsAndDotCalls`, `SharedReceiver` and `ResourceLimit` are no longer skips
and `RecursiveType` is a compared class, not a skip.

**Known incompleteness.** Every item is on the sound side: W or the calculus is
more restrictive than the checker, never less, and the differential test counts
the programs and records no mismatch.

- **11 recursive programs W refuses (#606).** Each is sound but incomplete:
  the checker accepts, W refuses, and there is no mismatch. The refusals were
  measured again by logging each `None` in the extracted algorithm, and by
  prototyping the fix the first measurement suggested (in the extracted OCaml,
  not committed). Corpus lines below are the current `corpus` numbering.
  - **Row variable occurs, 3 (lines 7, 18, 291).** `occR`: a row variable meets
    a row that contains it, as in `{l1: M, ...} ~ {l0 | r}` where `M` mentions
    `r`. A prototype `unify_kr` case solves it: split the row at the one field
    whose type mentions `r`, put a fresh variable `x` there, solve `r := row[x]`
    with `x := knot x (T[r := row[x]])`, and `unroll_eq` 1 holds between the two
    sides. It does not make any of the three compared: the substitution leaves
    `s T1` and `s T2` one unrolling apart below a record field whose row has a
    variable tail, and `unify_co` fails in `coerce_dec`, which has only head
    coercions. A record with an open tail cannot be eta-expanded, since the
    coercion would have to rebuild labels it cannot name.
  - **Tail occurs, 3 (lines 254, 299, 300).** `rewrite_row` refuses because the
    tail variable is in the other row. Trying the other row first (same rule,
    arguments swapped) reaches the row-variable case above and the same
    `coerce_dec` refusal (line 300), or refuses again (254, 299).
  - **Deep coercion, 3 (lines 288, 292, 301).** `unify_k` succeeds and
    `coerce_dec` refuses, for example `{...ball, size: 10}.moved()`.
  - **Line 312, `step(ball).x`.** Not a `bind_k` fault and not a corpus fault.
    `bind_k` refuses a type with a free index (the one logged refusal) when
    `unify_k` compares two mu bodies, which is only the first attempt: the
    fallback unrolls and meets the same pair (the field's mu against the
    record-level mu of `ball`) again, until the fuel (100000 calls) runs out.
    The two types are one regular tree written with the knot in two places, and
    no `unroll_eq` with a finite budget relates them (there is no mu/mu
    congruence rule), so the algorithm would need an assumed-pairs set and a
    spec stronger than `unroll_eq`.
  - **Line 315, `h = program(r) do ... (r.g)({stop: true, g: h}) ...`.**
    `unify_t` fails on the member's type against its slot variable (the slot
    occurs in the member's type); the slot would be bound to a knot, and the
    member would then need a `fold` around its whole lambda, which `T_Letrec`
    does not allow (`fn_group`).
  Three things would be needed to compare these: a coercion below a record with
  an open row (or a way to place the knot so that no coercion is needed, over the
  record type that carries the row variable), a coinductive type equality
  (assumed pairs) in `unify_k`, and a `T_Letrec` that admits a `fold` of a
  lambda. Each changes the calculus or its spec; none is a local proof.
- **`lacks` on a row variable (#564), closed in phase 7 stage 7.3b.** The calculus
  derives a spread whose base ends in a row variable the checker knows lacks the
  label (`{x, ...rest} = p` then `{...rest, x: 2}`, by `T_SpreadL`), and algorithm
  W now carries the lacks facts (see "Algorithm W carries the kinds"), so the 222
  programs the corpus reader used to skip under `LacksOnTail` are compared.
- **No non-derivation of `{...lit, x: 1}.a()`.** The checker and W both reject a
  method literal spread and then called, but the calculus has no theorem that no
  derivation exists: it needs an inversion lemma for `unroll_eq`.
- **Recursive groups split by a value binding (#628).** The checker infers and
  generalizes a whole recursive group before it types a value binding that sits
  between its members, which is the hoisted `letrec` the reader writes, so the
  65 programs that used to be skipped (`SplitGroup`) are compared.

## Loops and foreign calls (decided)

**Loops need no calculus extension** (phase 6a of #435, a check and not a build). `lower.rs` desugars `repeat`, `for ... from
... to` and `for ... in` to a local function that runs the body and calls itself
(`go = program(i) do if i < stop then _ = B  go(i + 1) else () done done`, then
`go(start)`), as ADR 0013 says: the loop is tail self-recursion, with no loop
node. The proofs read lowered HIR, so a counted loop is `let`, `program`, a
recursive call, `if`, `+` and a comparison: phase 1 and phase 2 already type and
run it, and `progress`, `preservation` and `soundness` cover it. A `for ... in`
loop walks a list with the list tags and `match`, so it is in-fragment once
phase 3's list sugar is. The differential reader reads every loop (a program is
no longer counted under "a loop"; the entry is gone from the skip list). What a loop does need is
elaboration agreement, which the differential test already checks, since the
Rust lowering and the proofs both read the desugared form.

**A `foreign` call is an opaque typed constant** (phase 6b of #435, built). The
checker gives a `foreign "module" "name" (params) -> ret` binding the fixed
monomorphic scheme `(params) -> ret` over the boundary types `Number` (a `Float`),
`Int`, `Bool`, `Unit` and `String`. The calculus models it as a name in the typing
context at that arrow type, curried as every function is, with no body and no
free variables: `host_ty T` says `T` is such an arrow (each parameter a boundary
type, the result a boundary type or the arrow of the remaining parameters) and
`host_ctx G` says every entry of `G` is a `sch_mono` at one. No type and no term
is new. The step relation gains a parameter `G`, the context of foreign names
(`hstep G`, `htraps G`, `hmultistep G`; `step`, `traps` and `multistep` are the
same relations at the empty context, so every theorem about a closed program
reads as before), and two rules:

- `st_host`: `binds x (sch_mono T) G -> host_ty T -> host_val T v -> hstep G x v`.
  Evaluating a foreign name steps to what the host hands back at its type:
  `host_val` is any literal of a boundary type (`Int`: any `e_num`, `Float`: any
  `e_dec`, `Bool`, `Unit`, `String`: any), and at an arrow the constant function
  that returns a `host_val` of the result. A call `x(v)` then runs by
  `st_app1` and `st_beta`, so it reaches any value of the return type, and
  `x(v1)(v2)` reaches any value of the final result type.
- `tr_host`: the same premises give `htraps G x trap_host`. The host may trap at
  any use of the name, as ADR 0023 allows; `trap_host` is a third `trap_kind`.

`preservation_host` holds for any context `G` that contains `G0` (`host_incl`):
`host_val_typing` types what the host returns, at `G`, and a context binds a name
once. `progress_host` holds when `G` is a `host_ctx`: the one stuck-looking case, a
bare foreign name (not a value), always has `tr_host`. `soundness_host` follows:
every state reachable under `hmultistep G` is a value, steps, or traps, whatever
the host returns. The closed theorems `progress`, `preservation` and `soundness` are the
instances at the empty context, `erase_step` and `erase_traps` get an impossible
`st_host` case there, and `Examples/HostCalls.v` shows a call typed, run, trapped
and never stuck.

**What this models, and what it does not.** The host may choose any result at
each *use of the name*: `x(1) + x(1)` gives two independent results. A name that
is first bound (`g = x`) and called twice shares one result, because binding
evaluates the name once to a constant function. The model therefore covers every
sequence of host results for calls through a name, and the argument sequences of
a first-class alias, but not a host that answers one alias differently at each
call; the claim `soundness_host` makes (no stuck state, whatever type-correct
value the host returns) does not depend on that. What the proofs do not say is
what a host function computes, or how many times it is called. A `foreign`
declaration is read from text: `Den_foreign` reads its signature as the context
entry (`Den_ty` and `Den_fn` read the type syntax), `Den_decl` binds the name to the
host constant `var_of (host_name x)` that the entry types, and a module or name
that is not a string is `Reject` (`foreign_ok`). A signature names the boundary
types and the foreign types the program declares. `x = foreign type "m" "n"`
declares a foreign type: `Den_foreign_type` reads it, `Den_decl` binds `x` to the
unit value (`DD_foreign_type`), and `x` joins `ftys`, the foreign-type table of
the `TagTable` that `Den` runs under (as the tags do), so `Den_ty` reads the name
`x` in a signature as the type `typ_Grp (host_group (fcanon x)) typ_Unit`.
`host_group c` is the group whose name is the codes of `c` and whose one tag has
no slots, so every one is a `foreign_group`. A string token carries its decoded
text (`to_tok`, `unescape`), so the tree keeps the module and the name, and a
foreign type is identified by its host name `module.name`, as the checker's
`foreign_types` does: `type_decls` reads each declaration's name and host name
off the tree and `canon_of` sends a declared name to the first name with the same
host name (`fcanon`, a field of the `TagTable`). Two declarations of one host name
are therefore one type and two names in one module are two
(`one_host_name_is_one_type`, `two_names_in_one_module_are_two_types` in
`Examples/Foreign.v`). The printer's programs give each declared type its own
host name, so `fcanon` is the identity there (`FtsOk`). A name that no declaration supplies is not `Known` (`KnownTy`), a
name resolution the totality theorem assumes, as it does for a tag; a foreign type
named like a boundary type is `Reject` (`Rj_type_name`, `decl_type_ok`).
`type_declarations` reads the table off a whole program, at any depth, so a
signature may name a type the table lists wherever the type is declared; the
checker is stricter (declared before, in scope). A use of a type's name as a
value is `Reject` (`Rj_value_use`): `ValueUse ts t` says `t` holds an operand
name that the nearest binding declares as a foreign type, where a block's
bindings scope over the siblings after them (`after`) and a function's
parameters, a destructuring's pattern, a match arm's labels and a loop variable
shadow the name inside the whole construct (`binders`), so a use in such a
construct's own value is unflagged. `a_type_used_as_a_value_is_rejected`,
`a_parameter_shadows_the_type` and `a_rebinding_shadows_the_type` in
`Examples/Foreign.v` work it.
`Syntax/Printer/Foreign.v` prints an entry as a declaration and `print_foreign_roundtrip`
shows it parses back and denotes the entry, over base types and declared foreign
types; `print_foreign_type_roundtrip` does the same for a type declaration.
`print_parse_roundtrip_host`
(`Syntax/Roundtrip/Host.v`) is the whole-program T3 for a program that declares foreign
types and names and calls them. The
differential reader compares foreign programs: it writes `(host (T ...) term)`,
`(h k)` for the `k`th declared function, and the driver types the term with
`infer_closed_host` in the context of the entries. The 18 skipped foreign programs
are now 12 compared ones (the others repeat a source), and the skip is gone.
Lowering reaches an `unreachable!` on a `_` in a foreign signature (a defect in
`lower.rs`, not changed here); the model rejects it.

## Row kinds: lacks and sorts on row variables (stage 7.2, #564)

A row variable has a **kind**, as a type variable has a sort: `RK s ls`, where
`s` is a sort (what the fields of a record it tails must satisfy) and `ls` is
the set of labels it lacks. The kinding environment is a record
`DEnv {dsort; drk}`, coerced to `dsort` so `D a` still reads a sort, and
`drk D r` is the kind of `r`. `k_Any` and `rk_any` (no label lacked) are the
defaults outside a finite support (`supp_ok` says both).

- **Sorts on a row tail.** `rsat D k (row_Var r)` holds when `r`'s sort in `D` is
  at or above `k`, so a record with an open row satisfies `Eq` or `Numeric` when
  its fields do and its tail has the sort. This makes the open-row comparison
  derivable (`Calculus/RowKinds.v`). A `Maybe` entry `l ^ P : T ; R` satisfies a sort
  when `R` does and either `P` is `Bool` (the field is absent, whatever its type)
  or `T` does, which is what the checker does, so `sat` cannot tell `teq` types
  apart (`Calculus/SatTeq.v`, `sat_teq`) and a substitution that sends `P` to `Bool`
  cannot break it. `sat_b` decides the same clause (`is_abs P || sat_b D k T`).
- **Lacks.** `rlacksD D l R` is `rlacks` with a variable tail read from `drk D`;
  `T_SpreadL` gives `{...e1, l: e2} : {l : T ; R}` from `e1 : {R}` and
  `rlacksD D l R`. `req_abs` is unchanged: it keeps the syntactic `rlacks`. For a
  value the row has no variable (`req` preserves the tail, `req_rtail`), so
  `rlacksD` is `rlacks` and `spread_step_typing_L` turns the derivation into a
  `T_Spread` one with `req_abs`; preservation reuses `spread_step_typing`.
- **Substitution.** A row substitution respects the kinds when `rkres D D' sr`:
  `sr r` satisfies `r`'s sort in `D'` and lacks every label `r` lacks
  (`rkok`). `sat_ap`, `bin_sig_ap`, `rlacksD_ap` and `casch_inst` take it beside
  `kres`.
- **Schemes and `let`.** `Sch` records `s_rk`, the kind of each quantified row
  variable, and `gen G T k rk` takes it. `T_Let` and `T_Letrec` type the bound
  term under `extr (ext D V k) Vr rk`, `D` extended on the generalized rows `Vr`
  by `rk`, and `inst` demands `rkok D (s_rk s r) (sr r)` of each quantified row
  variable's image. The shortcut "generalized rows carry no lacks" breaks
  preservation: term substitution removes a binder from the context, which makes
  a row variable generalizable that was free before, and the `let` body's
  derivation then needs a lacks premise the original lacked. So `rk` rides
  wherever `k` does: `casch` (through the row renaming `gr`), `sch_more_gen`
  (`rkup` beside `kup`), `typing_denv_agree` (a row variable the context does not
  mention goes to the empty row, which lacks everything), `typing_inst_gen`,
  `tsubst_gen_core`, and `sch_equiv`.
- **Algorithm W carries the kinds (stage 7.3b).** `DOk D n` says `D` has the
  default sort and the default row kind beyond the first `n` even atoms, and
  `KR D D' s` says `s` respects the sorts and the row kinds (`kres` and `rkres`);
  `Good` carries one for the substitution and one for the refinement of the
  environment, and `KR_comp` composes them (`rkok_ap` is its row half). A row
  variable gets a kind in three places. `bind_row` binds a row variable to a row:
  the variable at the row's tail is renamed to a fresh one whose kind is the
  join of both (`rk_join`: the finer sort, the union of the lacks; a lacks set is
  a function, so the two kinds cannot be compared and the renaming is always
  made), the sort reaches the type variables of the fields (`push_sort`), and the
  row must satisfy the sort and avoid the labels the variable lacks (`lacks_ok`,
  `rlacksD_spine`). A type variable of sort `Eq` or `Numeric` that binds to a
  record pushes its sort onto the row variables in it too (`push_sort_r`: each
  coarser row variable is renamed to a fresh one of that sort that lacks the same
  labels), so `program(a, b) do (if a == b then 1 else 2 done) + a.x done` types
  at an `Eq` row tail; the fuzz target's `GAPS` row for it is gone. `rewrite_row` fails on a row variable that lacks the label
  and gives the fresh tail of `l ^ p : a ; r'` the kind it replaces. `restrict`
  gives its tail the removed label. `gen_ren` records the kind of each
  quantified row variable (`gen_rk`) and `inst_den` gives each fresh one that kind
  back; `T_Let` and `T_Letrec` type the bound term in `Dsc D sc`, `D` extended by
  the scheme's sorts and kinds, which `KR_Dsc_lift` carries across a step.
  A spread tries `T_SpreadL` first: it unifies the base with a fresh row
  variable and, when the result lacks the label, types the spread at
  `{l : T | R}`; otherwise (and when the unifier fails) it falls back to the
  presence-variable `T_Spread` (`spread_present`), so a base that has the field,
  or whose row may gain it, types as before. The extracted algorithm is
  differentially tested on the 222 programs the corpus reader used to skip.
- **Statement B.** The row environment is read by `sat` only at a `row_Var`, so
  it extends to recursive types (a `mu` body's row tails are read the same way,
  `sat_open_mut` is unchanged) and to methods (`T_Obj` is typed against the same
  environment) without another change to the environment; the algorithm side
  (a unifier that updates `drk` and a completeness proof against it) is stage 7.3.

## Distinct record labels (stage 7.1 audit, #632)

The checker rejects `{a: 1, a: 2}` while lowering ("duplicate field"); `T_Record`
and `T_Obj` used to derive it, which made completeness false against the rules.
The rules now say what the checker says.

- **Rules.** `T_Record` and `T_Obj` take `NoDup (fs_labels fs)` as a last premise.
  `fn_group` also asks for distinct labels (`fg_cons` carries `~ In l (fs_labels fs)`),
  because a `letrec` group unrolls to a record literal (`st_letrec`) and preservation
  needs that literal to satisfy `T_Record`. Lowering labels a group's members by
  position, so the premise costs the checker nothing. `T_Letrec` is unchanged.
- **Labels follow the method markers.** `labels_marks` says two field lists with the
  same `marks` have the same labels, so every lemma that already carried `marks`
  across a substitution, an opening or a step (`marks_subst_fields`,
  `marks_open_fields`, `marks_step_fields`) carries the distinctness too
  (`labels_subst_fields`, `labels_open_fields`). `rec_zip_labels`, `labels_plain`,
  `labels_replace` and `nodup_labels_drop` do the same for record arithmetic, spread
  and restrict, whose results are built from a literal's fields.
- **Algorithm W.** W accepted a duplicate literal, so soundness would have failed.
  `infer` on `e_rec fs` returns `None` unless `nodup_b (fs_labels fs)`, and
  `is_fn_group` checks the same of a group's labels. `nodup_b_sound` and
  `is_fn_group_sound` give the premise back to soundness (`V_record`, `V_obj`),
  `infer_fields_labels` says the elaborated fields keep their labels, and
  `nodup_b_complete` lets `Q_rec` run the check.
- **Completeness.** The premise is carried, not assumed: `N_Record`, `N_Obj`,
  `QT_Rec`, `QT_Obj`, `AT_Rec` and `CQ_Rec` each take `NoDup (fs_labels fs)`, and
  `Q_rec` turns it into the `nodup_b` test W runs. The headline statements are
  unchanged and no hypothesis was added to them.
- **Differential.** The corpus reader skips a program the checker rejects while
  lowering (`Skip::Rejected`), so a duplicate-label program never reaches W
  there and no hand-written entry was added. The worked examples in `proofs/`
  keep their literals' labels distinct and prove it with `solve_nodup`.

## Generic operators: sorted type variables (design Q)

The typing judgment carries a kinding environment `D` (`typing D G e T`): a
total map from type variables to a **sort** (`k_Any`, `k_Numeric`,
`k_Literal`), `k_Any` outside a finite support. A type satisfies a sort
(`sat D k T`) when it is `Int` or `Float`, or a variable whose sort in `D` is at
or above `k`. A scheme records the sort of each quantified variable
(`Sch tq rq body sk`), so `gen G T k` quantifies the free variables of `T` not in
`G` at the sorts `k`. `T_Let` and `T_Letrec` type the bound term under
`ext D V k`, `D` extended on the generalized set `V` by `k`, which is why the
sort of a variable lives in the environment and a type variable stays a plain
`typ_Var a`. A numeral has any `k_Literal` type, `float(e)` takes any
`k_Literal` operand, and `+ - *` take two operands of one `k_Numeric` type. A
substitution respects the sorts when `kres D D' st`: each `a` goes to a type
that satisfies `D a` in `D'`.

The substitution lemma needs three things the plain calculus did not.
`sch_subst` and `ctx_subst` quantify over all pairs of environments the
substitution respects, so renaming the generalized variables moves the
environment by the renaming (`dperm`). The target and source environments are
`k_Any` outside a finite set (`supp_ok`), so a fresh name a `let` is renamed
onto is `k_Any` and carries any sort. And a derivation moves between two
environments that agree on the free variables of its context and type
(`typing_denv_agree`), sending the variables it uses internally to `Int`, which
satisfies every sort; term substitution under a `let` needs exactly that, because
the bound term is typed in an extended environment. `sch_more_gen` (for
`typing_ftv_mono`) is indexed by the environment for the same reason.

The program judgment is `typing d_any nil e T` with `d_any` the all-`k_Any`
environment. Defaulting (ADR 0017: a `Literal` variable left unconstrained is
`Int`; `Numeric` has none) is therefore a choice among derivations, not a rule:
in `d_any` a closed derivation instantiates each generalized `Literal` variable
at `Int` or `Float`, and `numeral_binding_is_generic` in `Examples/Operators.v` shows
both choices.

A `let` may keep some variables of its binding monomorphic: `T_Let` takes a
type `Tm` and generalizes over the context extended with a binding of `Tm`
(`pin_ctx`), so the variables of `Tm` stay free. The rule's `lit_pinned`
premise says that, unless the bound term is a function or a bare numeral
(`let_open`), no variable it quantifies has the sort `Literal` in `k`: a numeral
inside a record stays one type across the body's uses, as in the checker
(`r = {a: 1}` is one record, not a fresh one per use). The algorithm pins
exactly the `Literal` variables of such a value (`let_pin` in `Inference/Infer.v`).
A derivation that re-pins after the context shrinks (substituting for a
variable, `typing_ftv_mono`) picks a new `Tm` that stands for the old context's
variables (`repin`). A recursive group as a `let`'s bound term is not `let_open`:
it unrolls to a record, which pins. `shared_numeral_not_int` (`Examples/Operators.v`)
is the non-derivation: `r = {a: 1}  {y: r.a, x: r.a + 1.5}.y` has no derivation
at `Int`. ADR 0038 records the choice.

## Algorithm W with sorted variables

`Inference/Infer.v` threads a kinding environment `D` through the algorithm
(`infer f D G e n` returns `(s, D', T, n')`), so a type variable has the sort
`D` gives it. `D` is `Any` on every even atom from the supply number `n` on
(`DOk`, `Inference/Sorts.v`), and only a fresh variable gets a sort, by `upd`.

- **Unification** (`unify_t f D T1 T2 n`, and `unify_r`, `unify_k`, `unify_kr`,
  `unify_co`) returns `(s, D', n')`. A variable meets a non-variable type only if
  the type satisfies the variable's sort (`sat_b`: an `Int` or `Float` satisfies
  every sort, any other type only `Any`); two variables bind the coarser to the
  finer (`finer_b`), so the survivor keeps its sort. Before the check the sort is
  pushed onto the type (`push_sort`, `bind_prop`): each variable inside the type
  that is coarser than the sort is renamed to a fresh variable of that sort, one
  fresh atom at a time, and `D'` is `D` updated (`upd`) on those atoms. Each
  renaming is a `Good` step (`Good_rename`: the new atom is `Any` in `D` by `DOk`,
  and its sort is finer than the renamed variable's), so `push_sort_good` follows
  by induction on the variable list and the unifier's statement is `GoodU D n s D'
  n'`: the supply grows, and from a well-kept `D` the step is `Good` (the
  implication keeps `teq_dec`, which runs the unifier at supply 0, free of
  `DOk`). A substitution that respects the sorts is `kres D D' (sT s)`.
- **A sort and an open presence entry.** A sort that reaches an entry whose
  presence is a variable and whose field can never meet it (`perm_b`: a function,
  or a type of the wrong shape, whatever its variables) leaves one choice, that
  the entry is absent. `bind_prop` and `bind_row` try the binding first
  (`bind_prop0`, `bind_row0`) and, when it fails, bind the presence variables
  `forced`/`forced_row` name to `Bool`, if their own sorts allow it, and try
  again: the same step `bind_row` makes for a label the row variable lacks
  (`bool_sub_ok`), so `bind_prop_sound` and `bind_row_sound` compose
  `bind_prop0_sound`/`bind_row0_sound` with it and the guard lemmas
  (`bind_prop_gsub`) follow. `bind_prop0` pushes the sort onto the variables
  outside the fields of absent entries only (`ftv_live`, `frv_live`); the
  completeness lemmas carry the hypothesis `na T` (no entry is absent) that makes
  the two lists agree (`na_live_mut`), which `ps` gives them. A sort conditional
  on a presence variable is not in the calculus, so a variable field takes the
  sort as before (ADR 0033, amendment of 2026-11-23).
- **A numeral** is a fresh `Literal` variable, **`float(e)`** unifies its operand
  with a fresh `Numeric` variable, and **`+ - *`** unify both operands with one
  fresh `Numeric` variable, the type of the result. So `1 + 1.5` infers `Float`
  and `program(x) do x * 2 done` infers `a -> a` with `a` `Literal`.
- **`generalize`** (`gen_ren D`) records the sort `D` gives each variable it
  quantifies, on the renamed variable (`gen_sk`), and **`instantiate`** gives each
  fresh variable its scheme's sort (`inst_den`).
- **`infer_closed_env`** returns the type and the kinding environment, so the
  sorts of the variables the type leaves free. `infer_closed_sound` says the
  program has that type in that environment: `typing D nil e T`. A closed program
  is typed in `d_any`, where each such variable stands for any type of its
  sort, so the defaulting of ADR 0017 (a `Literal` variable left free is `Int`) is
  the choice of that instance; the algorithm makes no choice and the theorem
  covers every one. A comparison needs no choice either: it unifies its
  operands at an `Eq` variable.

The soundness proof (`Inference/Sound.v`) carries one invariant per step, `Good D
n s D' n'`: `D` is `Any` beyond `n`, `s` is a substitution of the algorithm, the
supply only grows, `D'` refines `D`, and `s` respects the sorts. A derivation
moves forward through a step by the substitution lemma (`typing_ap`), which
already quantified over the environments a substitution respects. At a `let`
the bound term is typed in `ext D V k`, the environment extended with the sorts
the scheme records on the renamed variables (`typing_gen_ren`,
`kres_ext_lift`).

Record arithmetic (ADR 0012, `Calculus/RecordArithmetic.v`): a closed record whose fields are
all `Numeric` is `Numeric` (`sat`, `rsat`), so `+ - * // %` take two records of
one such type, and `/` takes two records of one `Quot` type (`sig_quot_rec`, from `sig_quot` at the sort `Quot`: a `Float`, or a record of them). Two
records step by `st_binrec`: `rec_zip` pairs each field of the first with the
first field of the second under its label, in the first's order, and the result
is a record of operator applications, which the field rules then evaluate; a
trap in one field is the record's trap. The two operands may list their fields
in different orders. A record is never `Literal`, so `float(e)` takes a
`Literal` operand (`T_ToFloat`), not a `Numeric` one: `float` of a record has
no step. The algorithm binds a `Numeric` variable to a record whose fields all
satisfy `Numeric` (`sat_b`); it does not push the sort onto a variable inside
the record, as the checker does, because a substitution keeps the kinding
environment, so a record that holds a variable of no sort is rejected where the
checker accepts it. It does not infer `/` on records.

Metalib's atoms are opaque to computation, so the Coq examples that run the
algorithm on a numeral (a fresh variable) do not reduce; the differential test
runs the extracted algorithm on them instead.

## Records and projection in the Ott source

`goat_ln.ott` adds the record literal `{ fs }` and projection `e.l` to the term
grammar. The field sequence `fs` is a **mutually-recursive cons-list** baked
into the same inductive block as `exp` (`fs_nil`, `l : e ; fs`), *not* a Coq
`list (label * exp)`. This is deliberate: given a `list`-valued subterm, Ott
0.34 aborts its locally-nameless `lc`/`fv`/`subst` code generation (it prints
`only native lists supported`, then fails with `Not_found`). The mutual
cons-list is the same finite ordered field sequence and lets Ott emit the full
`open`/`subst`/`fv`/`lc` companions (`open_fields_wrt_exp`, `fv_fields`, …) that
the metatheory needs. Type and row variables remain a free-variable set
(`nat`), not binders, exactly as B2 chose.

## Build

Needs an opam switch with Rocq 9.1.1 (the opam `coq.9.1.1` package), Ott 0.34,
and metalib (not on opam — pinned from `github.com/plclub/metalib` at
`144ddcd0fff6717229140314cf559d85fad6eae0`). Rocq 9.2 and 9.3 fail to build
metalib. With those on `PATH` (or under `opam exec --switch=rocq-9 --`):

```
make        # regenerate Goat_ott.v from goat_ln.ott, then compile under Rocq
make ci     # check the committed Goat_ott.v matches the source, then compile
```

metalib installs onto Rocq's `user-contrib` path, so no extra `-R` is needed for
it; `_CoqProject` maps this directory to the logical name `Goat`.

### Memory

Each `.v` file compiles in one `rocq compile` process (the process shows up as
`rocqworker --kind=compile`; there are no proof workers unless `-async-proofs on`
is passed, which makes a file slower and larger). Measured on `main` (macOS,
`/usr/bin/time -l`, 2026-11-24), the largest process is `Syntax/Printer/Table.v` at
about 1.0 GB, the next ten are 0.5 to 0.7 GB, and the whole `make ci` stays
under 1.1 GB. The CI pod has a 6 GiB limit and also runs the OCaml and cargo
steps, so a single file above about 3 GB is a defect in that file: look for a
`cbn`/`simpl`/`vm_compute` that unfolds a fuel-indexed function such as
`unify_rD` at a concrete fuel, or a `Qed` that re-checks the unfolded term.
Build flags do not fix it (`-async-proofs off` and `OCAMLRUNPARAM=o=40`
changed nothing measurable). Measure a suspect file with
`/usr/bin/time -l rocq compile -R . Goat File.v` (`-v` on Linux GNU time).

## Why two Ott files

`goat.ott` is the readable typeset spec and must stay in lockstep with
`docs/semantics.md`. The Coq generation needs two things that spec does not
carry, which `goat.ott` itself flags as "realized in B2, not here":

1. The term-variable metavar must be marked `repr-locally-nameless` for
   metalib/LNgen.
2. The n-ary multi-binder needs a concrete encoding.

Putting those in a separate `goat_ln.ott` keeps the typeset spec clean and lets
the mechanization make its encoding choice explicitly.

## The n-ary binder: internal currying to a single-binder lambda

`docs/semantics.md` §10 names two encodings for `program(x1,...,xk)`: (a)
internal currying to a single-binder lambda, or (b) a telescope /
simultaneous-substitution encoding. **B2 chooses (a).**

Why: metalib/LNgen's locally-nameless machinery — `open`/`close`/`subst`/`fv`
and the cofinite `lc` predicate, plus the full suite of lemmas LNgen emits — is
built for **single** binders. A single-binder core is the one encoding where all
of it, and the large locally-nameless PL-metatheory corpus ADR 0008 wants to
crib from, applies unchanged. In `goat_ln.ott` `program` binds one parameter,
application is unary, and the arrow `(T1) -> T2` is unary; Ott generates exactly
the standard `open_exp_wrt_exp` / `subst_exp` / `fv_exp` / `lc_exp` from it.

The cost, as §10 says, is a surface/core gap. goat's surface function is
genuinely k-ary: `program(x1,...,xk)`, `e(e1,...,ek)`, `(T1,...,Tk) -> T`, and
the sharp-edge examples depend on that arity. The curried core is the k-fold
iteration of the unary core, reconnected to the surface by uncurry/arity lemmas.
B2 does not need that bridge (its lemmas are stated on the core); B3 carries it.

Type and row variables are **not** binders (ADR 0008): a free-variable set with
named substitution. In this B2 core they are `nat`; refining them to metalib
`atom` with atom-set free-variable functions is a B3 step. Neither lemma below
depends on that choice.

## Generated, committed

`Goat_ott.v` is generated but **committed**, so the development builds without
Ott present and so diffs are reviewable. The generation command lives in the
`Makefile`; `make ci` (and the CI job) regenerate into a scratch file and
`diff` against the committed copy, failing on drift. CI pins `ott.0.34` so the
diff is byte-reproducible.

LNgen — which would *emit* the infrastructure lemmas rather than our proving
them — is a Haskell tool not packaged on opam, so it is not in the pipeline.
The one infrastructure lemma below is therefore hand-proved; wiring LNgen in (it
needs a Haskell toolchain in CI) is a later step.

## What is proved (B3, issue #71)

**Status:** Progress, Preservation and Soundness are all proved, assumption-free.
The two canonical Hindley–Milner lemmas — general weakening (L4,
`typing_weaken`) and type/row substitution (L5, `typing_tsubst_fix`) — that the
term-substitution lemmas L6a/L6b rest on are now **closed** (#151), so the whole
development is unconditional.

The soundness statements of `docs/semantics.md` §7 are mechanized here. By
`Print Assumptions`, **`progress`**, **`preservation`** and **`soundness`** are
all *closed under the global context*: no axioms, no admits.

Fully closed, no admits:

- The row theory (`Calculus/Rows.v`): L1, L2 (incl. arrow/record inversion up to
  `≅`), L2′, L3. The §3 characterization is proved in the **soundness
  direction** — `req` respects the tail-and-per-label-list reading — which is
  exactly L2′ and is what the record cases of canonical forms, L3, and
  `ST-ProjRec` need. The *completeness* direction (the characterization implies
  `req`, the swap-congruence obligation ADR 0008 names as the schedule risk) is
  **not** needed for progress/preservation and is not proved.
- Locally-nameless infrastructure (`open`/`subst` commutation, `subst_intro`),
  `typing_regular`, canonical forms (L7), the T-Conv-aware typing inversions,
  **Progress**, all **Preservation** congruence cases, and `ST-ProjRec`.
- **Term substitution** (`Soundness/Sound.v`): `typing_subst` (L6a, monomorphic, for
  `ST-Beta`) and `typing_subst_poly` (L6b, polymorphic, for `ST-LetV`), both
  instances of one lemma `typing_subst_gen_mut`, by mutual induction on the typing
  derivation, prefix-generalized over the context so the induction goes under
  binders. Their `let` cases need no new theory: dropping a binding from the
  context only makes `gen` more general with no new free variables
  (`gen_more_gen`), the good direction for `typing_ftv_mono`. Also
  `typing_inst_gen` (every instance of a generalization is derivable).

- **The two canonical HM lemmas** (`Soundness/Sound.v`), on which the term-substitution
  lemmas (hence Preservation's `ST-Beta`/`ST-LetV` and Soundness) rest:
  - `typing_weaken` (L4): inserting a middle block of bindings preserves typing;
  - `typing_tsubst_fix` (L5): substituting the type/row variables *not* free in
    the context preserves typing (in the all-`k_Any` environment, where
    algorithm W works).

  Both follow from one general lemma, `typing_tsubst_gen_mut`: a type/row
  substitution applied to a derivation, with the context substituted
  capture-avoidingly (the `ctx_subst` relation, which also allows **extra**
  target bindings, so the identity substitution gives weakening). Every case is
  structural except `T-Let`, whose hard point is that generalization does not
  commute with a *capturing* substitution. The fix (approach (a) of the #151
  analysis) is a derivation-level freshness step carried out in the proof, not in
  the typing rule: at each `T-Let` the let-generalized variables are renamed to
  atoms fresh for the substitution and the target context (`mk_rename`), so the
  capture-avoiding substituted scheme (`casch`, `Calculus/SubstHM`) both preserves the
  instance set (`casch_inst`) and equals `gen` of the substituted body over the
  target context (`casch_gen_sch_equiv`, `Soundness/Sound`). The typing rules are
  untouched, so the set of accepted programs is unchanged.

`make ci` runs a frozen-admit guard (`make check-admits`) with
`EXPECTED_ADMITS = 0`: it fails if any `Admitted.` reappears in `proofs/**/*.v`.

`make check-names` (also in `make ci`, after the build) fails when a global name is defined in
more than one `proofs/**/*.v` file. It reads the `.glob` files the compiler writes, so
constructors, projections, `Example`s, `Scheme`s and notation abbreviations count too.
`proofs/names.allow` lists the few intentional duplicates as `name FileA.v FileB.v  # reason`;
the gate fails if a name's definers differ from the listed files. `make check-assumptions` compiles a script generated from the fully qualified names in
`assumptions.expected`, so no file can name a stand-in; `make check-axioms` reads the same
`.glob` files and rejects any `ax` entry beyond the two Unicode parameters; `make check-gates`
runs the three gates on injected cheats.

## What is proved of the unifier (Verus, ADR 0044)

The real `unify/` crate is verified with Verus, inline in `unify/src/*.rs` (`proofs/verus/README.md`
has the theorem, its statements and the table of trusted assumptions). `unify_plain` is sound on
its fragment (variables, base types, functions, records and variants with row variables, lacks,
sorts and recursive types), most general and refutable up to `req` where no recursive type or
entry of uncertain presence is involved, and keeps the store finite. Not covered: knots,
receivers and methods (`unify_selves`, `(r.f)(x)`) and presence beyond soundness (#756). The gate
is the `verus` check; the `no-semantics-change` waiver does not apply to `unify/**`
(ADR 0037, 2026-12-03 amendment).

Since 2026-12-11 the Verus side also owns the completeness of unification on rows with entries of
uncertain presence, which Phase 7 delegates as `UnifierMostGeneral`. V3 stopped on 2026-12-14 with
the most-general claim proved on `mg_arm` only (`most_general`), which Rocq names
`UnifierMostGeneralCertain`. Rows holding entries of uncertain presence reached through
`unify_rows` are not covered (`UnifierMostGeneralUncertain`), and the success conclusion waits for
V4. Until then the rest is assumed in Coq and tested by `differential/rowfuzz`, not proved
anywhere.

## Rank-2 inference is not part of the language

An earlier pass added a rank-2 typing rule (`T_AppPoly`) and `GoatRank2.v`. Both
are deleted: goat has no type-annotation syntax and ADR 0027 declines
annotation-free rank-2 inference, so the sharp-edge programs `both` and `use2` stay
untypeable, which `docs/semantics.md` section 8 states as the language's limit.

### Infrastructure (`Calculus/OttLemmas.v`)

- `teq_refl` / `req_refl`: reflexivity of `≅`, derived by mutual induction (the
  relation states symmetry, transitivity, and label swap but no reflexivity).
- `subst_exp_fresh_eq`: `y ∉ fv_exp e → subst_exp u y e = e`, over the
  generated `subst_exp`/`fv_exp` (now mutual with the `fields` spine).

## The parser claim (ADR 0030)

`peg_deterministic` (T2): a token stream has at most one parse. `parse_denotes_lc`
(T1): every parse of the top rule `goat` whose tree is in the core fragment is
either a tree lowering reports (`Reject`: a record whose spread is not first, or
that has a second, and a `match` whose arms mix tag, literal and list patterns) or denotes a term that is both `lc` (the local closure the
soundness proof uses) and the generated `lc_exp`. `parse_denotes_accepted` is the
second half on its own, for a tree `Accepted` (no `Reject` shape in it).

Boundary:

- **Spread and rest patterns.** `{...(p), x: v, y: w}` denotes
  `spread(spread(p, x, v), y, w)` (`spread_nest`: a multi-field spread is the nest
  of single ones, the first field innermost). `{x, y, ...r} = v body` denotes
  `let s = v in let x = s.x in let y = s.y in let r = restrict(restrict(s, x), y) in body`
  (`unpack`: a rest pattern with k labels is k restricts), where `s` is a
  variable the program does not use, as lowering's fresh symbol is. Complete trees
  keep a spread first in its record and at most one (lowering reports the rest),
  a destructure needs its body, and a function parameter is a name or a list
  pattern (a record pattern there stays outside the fragment). T1 covers
  all of it. T3 covers the spread: the printer writes `{...(base), lab: v}` with
  the base always parenthesised, so a name there cannot read as the rest binding
  of a record pattern. A bare `restrict` has no text of its own (a rest pattern
  also binds the labels it removes), so `scoped` still excludes `e_restrict`;
  `core_roundtrip.rs` checks the lowering of a rest pattern directly instead.
  Label numbering for a destructure follows text order (pattern names first);
  nothing in T3 depends on it, because the printer never writes one.
- **Operator runs, `and`/`or`/`not`, negation (stage 3).** A statement is a flat
  run of operands and operators. `Den_run` reads the tree into items (a value, a
  prefix `not`, an infix operator) and `Den_math` says the expression is
  `resolve` of those items (`Syntax/Precedence/Precedence.v`), the stack fold of `lower_expr_chain`.
  `resolve_one`, `resolve_left`, `resolve_right`, `resolve_not_loose` and
  `resolve_not_tight` state the readings the checker expects: equal levels fold
  to the left, a tighter operator on the right nests, and `not` takes the operand
  after it and takes a following operator inside only when that operator binds
  tighter than `not` (`not a == b` is `not (a == b)`). `and`, `or` and `not` are
  derived forms, so `goat_ln.ott` and `Goat_ott.v` do not change; their typing
  (`infer_logic`: Bool operands, Bool result) is the typing of the `if`. The
  evidence that lowering agrees is the differential reader, which now reads
  `And`, `Or` and `Not` as that `if` (the 21 programs it used to skip as
  connectives are compared, with 0 mismatches). `-x` is `0 - x` (`D_neg_chain`)
  and a bare `-3` is the literal (`D_neg_int`); a negated Float literal keeps
  `e_dec`'s opaque value, so its sign is not modelled (`D_neg_dec`).
  `Complete` no longer limits a run to one operator. `precedence.rs` checks the
  Coq `prec` against lowering and checks the lowering of negation. T1 covers all
  of it. T3 needs nothing new: no term of the calculus has a connective or a
  negation to print, and the printer parenthesises every nested operation, so it
  never writes a run.
- **Tags, `match`, lists (stage 4).** `tag` declarations are read first, as a
  function of the program's leading `tag_decl` nodes, into a table
  (`decl_entries`: tag name to the group's slot codes and the tag's position;
  `Number` is code 2, `Int` 1, `Bool` 3, `Unit` 4, `String` 5, the group's own
  name 0, the `j`-th `_` code 6 + `j`). The prelude's declarations are the
  parameter `ptbl` of `Den_goat`, ahead of the program's, as lowering looks
  tags up (the first entry for a name wins). A name that is in the table is a
  tag, not a variable (`D_name` needs it absent): `Circle(2)` denotes
  `con w tg {0: 2}` (`DC_tag_call`; the payload is always the record of the
  tag's slots, labelled by position, as Examples/TagGroups.v builds it) and a bare tag
  `con w tg ()` (`DC_tag`). An arm `Tag(a, b) then body` denotes the arm
  `let a = p.0 in let b = p.1 in body` over one payload variable `p` that the
  program does not use (`DArm`, `slot_lets`), the arms in source order and the
  `else` as the default, with the group taken from the first arm
  (`D_match_tags`). A `match` whose arms are scalar literals is lowering's chain
  `if v == 0 then a else if v == 1 then b else c`, the scrutinee used directly
  when it is a variable and bound once to a fresh one otherwise
  (`D_match_lit_var`, `D_match_lit_let`, `lit_chain`). A list literal `[a, b]` is
  `Link(a, Link(b, Empty))` through the table's `Link` and `Empty`
  (`D_list`, `list_of`). `Complete` keeps a declaration's payload types to names
  the table can encode, a `match` to arms of one kind (tag or literal) with an
  `else` after literals, and `Known` (hypothesis of T1, `goat_known`) says each
  arm's tag and the list tags are in the table. T1 covers all of it. What stays
  outside the fragment: payload types other than a name or `_` (`[Int]`, `{x: Int}`,
  function types), an `else` with no arm, a literal `match` on `true` and `false`
  that leaves out the `else`, and a binder named like a tag (Den reads the tag).
  Arity, exhaustiveness, a tag outside every group and arms from two groups are
  the checker's errors; `Den` denotes them (the group of the first arm) and T1
  says only that the term is locally closed. T3 reaches tags (below): the printer writes the declarations of a table `D`, a
  tag built from its payload and a match, and the round trip is stated over
  `(D, e)`.
- **List patterns (stage 8).** Lowering compiles a list pattern to a decision
  tree of matches on the prelude's `Empty` and `Link` (`build_list_tree`), and
  `Den` reads the same tree. `ltree` (`Syntax/Denotation/Denotation.v`) takes the arms in order, each
  an `lrow` (the names for its leading items, the name for what follows them, its
  body). The tree is a `match` on the scrutinee with an `Empty` arm, the first arm
  that has taken all its items, and a `Link` arm that binds the payload to a fresh
  variable and the item and the rest to its two slots, then goes on below the
  `Link` with the arms that still apply (an arm that has taken its items goes on
  only if it has a rest name; a first arm that has taken its items and has a rest
  name is the whole tree, `lp_catch_all`). A name is a `let` of the list node the
  tree took apart to reach the arm (`lp_leaf`). A match with fewer than two arms
  takes the `else`: a `match`'s own, or for a destructuring the trap. The trap is
  `diverge` in the calculus, `letrec f = program(x) do f(x) done in f()`, a term
  of every type that never returns: the checker types a trap at a fresh variable
  and `T_Match` asks the arms to be exhaustive or to end in an `else`. The fresh
  names (a payload, an item and a rest for each `Link` level, and the source of an
  unbound scrutinee or a parameter) are distinct and apart from everything the
  tree wraps (`fresh_apart`; `exists_fresh` makes totality produce them). `lmatch`
  reads a variable scrutinee directly and binds any other once, when an arm has no
  items and a rest name (`D_match_list`). `[a, b] = v body` is the one-arm tree
  over a fresh variable bound to `v` (`D_destr_list`); when `v` is a list literal
  whose length fits the pattern it binds each name to its item directly (`lit_bind`,
  `D_destr_lit`: the items first, in order, to fresh names; then each pattern name;
  then the rest name to the list of the spare ones), and `lit_items` decides
  literal-ness on the denoted term (the table's `Link` and `Empty`, however
  written) and `fits_b` the fit. A parameter that is a list pattern is a fresh
  parameter, unpacked in order around the body by a one-arm tree each
  (`D_function_lp`, `lps_wrap`, `Den_lps`); a tree's fresh names are used inside
  that tree only, so they repeat across the trees. `Complete` admits a `match` of
  list arms with an `else` or without, and `Known` asks `Empty` and `Link` to be
  in the table, in one group, for each list pattern. A record pattern as a
  parameter stays outside the fragment. T1 covers all of it.
  `checker/tests/list_pattern_shape.rs` pins the HIR lowering gives each form.
- **Loops (stage 5).** `repeat n times do B done`, `for i from a to b do B done`
  and `for x in xs do B done` denote the term lowering builds (`lower.rs`,
  `lower_loop`), over names no source name can spell. A counted loop is
  `let start = a in let stop = b in (letrec go = program(i) do if i < stop then
  (let _ = B in go(i + 1)) else () done in go(start))`: `<` and start 0 for
  `repeat`, `<=` for `for` (both ends included), the counter `i` the loop's own
  name for `for` and a hidden one for `repeat`, the body `()` when absent. The
  group is the one-member `letrec` of a block's function binding (`group_fields`,
  `bind_group`), so the recursive call is a projection from the group
  (`counted`, `D_repeat`, `D_count`). `for x in xs` is the `letrec go =
  program(r) do match r do Empty then () Link(x, rest) then (let _ = B in
  go(rest)) done done in go(xs)`: the arms are `Empty` then `Link`, and the
  `Link` arm reads the payload's slots as an ordinary tag arm does (`link_arm`,
  `each_term`, `D_each`); the group is the one `Empty` and `Link` resolve to
  (`Known` asks both tags to be in one group, as the prelude's are). The fresh
  names (`go`, the two bounds, the parameter, the payload and the rest) are
  pairwise distinct and apart from the free variables of the bounds, the list
  and the body and from the item or counter (`apart`, as the dot call's receiver
  is apart from its arguments); `exists_apart` makes totality produce them. The
  words `from`, `to` and `in` are `word_tok`: the name token the lexer writes or
  the keyword token of that spelling, which the generated grammar also accepts.
  The body's value goes to a binding nothing mentions, written `e_let B call`
  with no name to close. The loop rules and the four keyword rules are Core in
  `rule_map.rs`. The evidence that `Den` is what lowering builds is
  `checker/tests/loop_shape.rs`, which lowers each form and compares the HIR to
  these shapes, and the differential reader, which writes the HIR loop as a
  `letrec` term (the same term, in locally nameless form) and compares its
  type with the algorithm's. T1 covers all three. T3 is unchanged: the printer
  writes the desugared form, so a loop never comes back from it.
- **Dot calls and `::`.** `r.f(a)` denotes `(r.f)(r, a)` when `r` is a name or a
  path of field accesses (`is_path`: the receiver is repeated, `DP_dot_path`), and
  `let s = r in (s.f)(s, a)` for any other receiver (`DP_dot_bind`), where `s` is
  a variable no argument uses, as lowering's fresh `@receiver` symbol is. `r::f(a)`
  is `(r.f)(a)` (`DP_take`, `DP_call`). A call straight after an access is always
  a dot call, on any receiver and in an expression with an operator. T1 covers all
  of it (`posts_den`). T3 needs nothing new: the printer parenthesises a
  projection callee, so it never writes a dot call, and a printed chain parses
  through the ordinary call rule. `core_roundtrip.rs` checks the lowering of a
  path receiver, a computed receiver and a take directly, and its generator
  writes `p.l(a)` for path receivers in the dot style.
- **Core fragment only.** The rules of `grammar/goat.peg` that `goat_ln.ott` has
  a production for (`core_rule` in `Syntax/Shape.v`, checked against
  `parser/tests/rule_map.rs` by a Rust test), minus the shapes ADR 0030 excludes
  (`Complete` in `Syntax/Shape.v`), which is now empty: `complete_node` is `True`,
  and the last form in it, a `match` with no arm, is `Reject`. Shapes lowering
  reports are `Reject`: the spread shapes; a `match` whose arms are not all tag patterns,
  all literals or all list patterns (`arms_agree`; lowering reports the first arm
  of the wrong kind, `lowering_rejects_a_match_that_mixes_pattern_kinds`, and
  accepts a match of one kind, `lowering_accepts_a_match_of_one_pattern_kind`); a
  match on literals with no `else` that does not name both `true` and `false`
  (`lit_open`, `Rj_lit`; `lowering_rejects_a_match_on_literals_that_needs_an_else`);
  a `match` with no arm, with or without an `else` (`Rj_arms`;
  `lowering_rejects_a_match_with_no_arm`, and `Accepted` asks `has R_arm`); and a tag payload that names no slot code (`case_ok`, `Rj_decl`;
  `lowering_rejects_a_tag_payload_that_names_no_type`). Two forms that were gaps
  are read now. A match of both booleans with no `else` is the chain of tests whose
  last arm stands in for the `else` (`D_match_bool_var`, `D_match_bool_let`;
  `bool_cover` is lowering's `covers_bool`), as
  `a_match_of_both_booleans_is_one_test_with_the_last_arm_as_the_else` checks. A
  record pattern as a parameter is a fresh parameter whose fields the body binds
  (`Den_prms`, `rps_wrap`, `D_function_rp`, and `D_function_lp` for a function
  that has list patterns as well, the record patterns outside the list ones), as
  `a_record_pattern_parameter_is_a_fresh_parameter_unpacked_in_the_body` checks.
  `Accepted` is the complement, and `reject_or_accepted` is the dichotomy.
- **The block (phase 8 stage 6).** `Den_blk ctx fin cs xs gs b` reads a block
  from its start: `ctx` holds the value bindings and late functions so far, `fin`
  is what the block is if it ends here, `xs` and `gs` are the functions hoisted
  into the block's group, and `b` is the rest. `a; b` is `let _ = a in b`
  (`DK_seq`, with no name to close in locally nameless form) and a stray `;` is
  skipped (`DK_skip`), as in lowering. A block that ends in a binding is the
  value of its last binding (`fin` is that name, `DK_value`): the checker gives a
  program `x = 1` the type of `x`, which the differential test showed; a block
  that ends in `a;` is the unit value, and so is an empty program or body
  (`DBo_none`). A function binding joins the hoisted group when none of its free
  variables is a name in `ctx` (`mentions_any`, computed over the denoted term;
  `DK_hoist`), and otherwise stays where it is written, as a plain `let`, or as a
  group of one when it names itself (`fn_place`, `DK_late`). A binding that is an
  operand reads the same way (`D_local_fn`).
  Functions that name each other are placed together (group placement). A
  group is the least prefix of a run of consecutive function declarations
  (`Den_fdecls`) such that a mention crosses every cut inside it (`run_linked`: a
  member before the cut names one after it) and no member names a function after
  it (`fn_run_names` of the continuation, computed on trees). `DK_hoist` and
  `DK_late` take a function that names no later function of its run, so the
  rules are one function placed alone; `DK_group_hoist` and `DK_group_late`
  take two or more members: hoisted when none uses a name in `ctx`, else all
  placed at the run as one `wrap_group`, each member's name added to `ctx` for
  the rest. `function_groups` in `testkit/src/bin/corpus/` (the reader,
  which places a group after the last value its members mention) and the
  checker's `settle` are the reference; `checker/tests/group_placement.rs` pins
  their behaviour. Totality is `run_blk` (`Syntax/Denotation/Runs.v`): a run always has a
  least closed prefix, found by strong induction on its length, and what follows
  a run does not open with a function declaration (`statement_head`). `program()` takes one hidden
  parameter pinned to the unit value (`unit_arg`: the parameter is compared with
  the unit value, so its type is `Unit -> t`, which is what the checker's function
  of no parameters has), and `f()` applies `f` to the unit value; `Tag()` is `Tag`.
  Two residuals in what `Den` says about placement, neither in `lc`.
  *A forward mention across a value binding* (`f` names `g` with a value between
  them) stays a free name: a group is only consecutive functions, where the
  checker's `function_groups` and the reader also glue across values. Decided
  out of scope for the split/merge equivalence (ADR 0030, the close-out
  amendment): it is not a splitting of one group but a reordering, the value
  moving ahead of a group that uses it, which needs a let-floating lemma (the
  value mentions no member) rather than a typing-rule inversion, and the
  parser claim is about the term `Den` reads, where the name is free. The
  reader and `a_forward_mention_across_a_value_still_joins_the_group` keep
  the checker's behaviour pinned.
  *An unlinked member between linked ones* (`a` names `c`, `b` between them
  names neither) stays in the prefix's group where the checker infers it alone
  (`an_unlinked_member_between_two_linked_ones_is_still_typed_apart`); a hoisted
  run denotes the same either way, a late one a letrec of one member more. The
  checker's grouping is by shared type variables (`settle`), not by mentions, so
  matching it exactly is a statement about inference rather than about the parse
  tree. `Syntax/Groups/Split.v` proves the member's half: from a `T_Letrec` premise
  the member is typed in the group's context alone (`group_member_apart`).
  What the equivalence needs, stated as one lemma (split/merge): for a
  group `A ++ [m] ++ B` whose members `A ++ B` name `m` nowhere and whose `m` names
  no member, `letrec (A ++ [m] ++ B) in e` types at `T` exactly when
  `letrec (A ++ B) in letrec m in e'` does, where `e'` reads `m`'s label from the
  inner group. `Syntax/Groups/Restrict.v` proves the premises of the two groups
  (`group_split_premises`): (1) the members `A ++ B` typed with the name at the
  row without `m` (`group_restrict`, where the group's name is read only by
  projection, so this restricts the record type rather than dropping a
  binding), and (2) the member's derivation in the environment of its own
  one-field row (`typing_own_row`, a type substitution on variables the member
  does not use, respecting the sorts the whole group chose). The body is the
  rest, in two steps.
  (3) *The term rename, forward: proved.* `e'` is `e` with each
  `e_proj (e_fvar p) l` (`p` the outer name, `l` the label of `m`) turned into
  `e_proj (e_fvar p') l` (`p'` the inner name): `rn p p' l` on a term whose group
  name is open, `split_body l` on the bound term (`open_split`: opening the
  rewritten term at the inner name and the outer name is the rewrite of the term
  opened at the outer name; `Syntax/Groups/Body.v`). `typing_rename_mut`
  (`Syntax/Groups/Rename.v`) says that `typing D ((p ~ gen G (Record R) k rk) ++ G) e T`,
  with `R = RA ++ [l: Tx] ++ RB` and `p` read only under a projection (`po_exp`),
  gives `typing D ((p' ~ gen G (Record [l: Tx]) k rk) ++ (p ~ gen G (Record (RA ++
  RB)) k rk) ++ G) (rn p p' l e) T`. An instance of the whole scheme, by one
  substitution, restricts to an instance of each part (`inst_gen_sub`), so a use
  of `p.l'` with `l' <> l` is a use of the outer name at the restricted instance
  (`teqD_rows_apart` on the instance's rows) and a use of `p.l` a use of the inner
  name (`teqD_row_hit`, which needs `l` absent from `RA`, the distinct labels of
  `fn_group`). `Syntax/Groups/Letrec.v` assembles it: `letrec_split_fwd` says that
  `letrec (A ++ [l: m] ++ B) in e` types at `T` only if `letrec (A ++ B) in letrec
  [l: m] in split_body l e` does, given `fn_group`, `lc m`, the name read by
  projection in the body, and no member of `A ++ B` projecting `l`. The
  decomposition `(RA, Tx, RB)` of the row is fixed once for the whole run of fresh
  names: `group_split_premises` is stated per name, and two names give the same
  decomposition because the row has the same length before `l` (`row_app_len_inj`),
  which is how it lifts to the cofinite `T_Letrec`. `Syntax/Groups/Denotation.v` proves the
  shapes `Den`'s lowering gives: after `bind_group` the group name occurs only as
  a projection (`pu_bind_mut`, `po_bind_group`), a member that does not mention
  `m`'s name never projects `m`'s label, and a member that mentions no member is
  unchanged by `bind_group` (`bind_group_free`). `den_group_split` is the result
  for `Den`'s own term: `wrap_group (xsA ++ x :: xsB) (vsA ++ v :: vsB) b` types at
  `T` only if the group of the others around the group of `v` alone does, with
  the labels the position in the whole group (the checker numbers the members of
  each of its groups afresh: item (5) below renumbers it). This is the direction "a group `Den` reads
  and types is typed as the checker splits it".
  (4) *The converse: proved.* It is the direction "what the checker types, `Den`'s
  one group types". The two split schemes are instantiated independently while the
  whole group's is instantiated once, so a derivation of `e'` may use `p` and `p'` at
  two types for a variable both rows generalize, which no instance of the whole scheme
  does. The decision is a disjointness premise, not a renaming apart
  (`Completeness/Core/Freshen.v`): the checker generalizes a member once every member it shares
  type variables with has been inferred (`settle`, `seed_function_group` in
  `checker/src/infer.rs`), so a member it splits off shares none with the rest. The
  premise is `rows_apart G (Record R) (Record R2)`: the two rows generalize no type or
  row variable in common (`Syntax/Groups/Sorts.v`). In four parts. (a) `Syntax/Groups/Widen.v`,
  the reverse of `group_restrict`: `group_widen` types members that never project `l`
  with the name at the row that has `l`, by weakening with `q ~ mono Tx`, the induction
  `typing_widen_mut`, and dropping `q`; `teqD_rows_ins` is the converse of
  `teqD_rows_apart`. (b) `Syntax/Groups/Sorts.v`: the whole group's sorts `k3 = k_join` are
  `k` on the outer row's variables and `k2` on the inner row's. Each derivation moves to
  the whole group's environment by `typing_tsubst_gen_mut` (`typing_wide_env`), with the
  variables only the whole row generalizes sent to `Float` and the empty row rather than
  the identity: a variable the other row generalizes keeps, in this derivation, the sort
  the ambient environment gave it, which `k3` need not refine. (c) `Syntax/Groups/Joint.v`,
  `inst_wide`: an instance of a part's scheme is an instance of the whole one that agrees
  with it on the part's row; so a use of `p'.l` at the inner instance is a use of `p.l`,
  and a use of `p.l'` at the outer instance one of the whole scheme (`use_inner`,
  `use_outer`, `Syntax/Groups/Unrename.v`). (d) `typing_unrename_mut`, the induction on the
  derivation of the rewritten term, with `rn p' p l` as the term it yields and `rn_inv`
  (`rn p' p l` undoes `rn p p' l` on a term without `p'`). `letrec_split_bwd`
  (`Syntax/Groups/Merge.v`) assembles them from the premises of the two `T_Letrec`; the inner
  one is used at one name, and `typing_rename_var` carries the body to every fresh name.
  `letrec_split_bwd_typing` inverts the split group's typing, with the premise
  `split_rows_apart` that every decomposition of the derivation has disjoint rows, and
  `den_group_merge` is the result for `Den`'s own term.
  (5) *The relabelling: proved.* The checker numbers the members of each of its groups
  afresh, so the split group's outer row has labels `0..n-2` and its inner one `0`,
  while `den_group_split` and `den_group_merge` keep the whole group's positions as
  labels. Three files close it. `Syntax/Groups/Relabel.v`: `relabel_letrec_typing` says
  `letrec fs in e` types at `T` only if the group with its labels renumbered by `s`
  does, in the fields and in the projections `p.l` of the group name (`rlb`, `lab_fields`),
  when `s` is one-to-one on the group's labels and the name is read only through
  projections. The scheme of the name changes only in the labels of its row, so an
  instance of the old scheme that unfolds to a record with a field `l'` is matched by
  one of the new scheme with a field `s l'` (`hproj_mono` for the members, `hproj_gen`
  for the body, the latter through `inst_gen_sub`), and `typing_relabel_mut` runs that
  through the derivation with the same shape as `typing_rename_mut`; the free variables
  of the scheme do not change, so `let` and `letrec` inside generalize alike.
  `Syntax/Groups/RelabelIff.v`: a map with an inverse is undone by it (`rlb_inv_mut`), so
  `relabel_letrec_iff` is an equivalence, and `letrec_body_map` lets a map act on the
  body of a group inside a derivation, which reaches the inner group. `Syntax/Groups/RelabelDenotation.v`:
  the checker's numbering is two permutations of the natural numbers, so the round trip
  is exact. `out_perm a n` sends the removed label `a` to `n-1`, which no member of the
  outer group has, and moves each later label down by one; `inn_perm a` swaps `a` and
  `0`. `split_group_fresh` is `den_group_split`'s term under them, its outer labels
  `0 .. n-2` in order (`fresh_labels`); `split_fresh_iff` says it types as the positional
  term does, and `den_group_split_fresh` and `den_group_merge_fresh` are the results for
  `Den`'s own term. The one premise still stated at positional labels is
  `split_rows_apart` in `den_group_merge_fresh`: it says that the two rows generalize no
  variable in common, which only their free variables decide, and those do not change
  under a renumbering.
  Nothing in the executable parser, the printer or T1
  waits on it, and no hypothesis or skip is attributed to it: the corpus reader
  already splits groups as the checker does (`function_groups`), the
  `SplitGroup` class is compared (65 programs), and the differential shows no
  mismatch. `block_shape.rs` pins the HIR lowering gives each form, and
  `group_placement.rs` the forward mention across a value
  (`a_forward_mention_across_a_value_still_joins_the_group`).
- **The lexer.** `parse_text_denotes` states T1 over source text (`Syntax/Lexer/Text.v`),
  with `lex` tied to `parser::lexer` by the lexer differential. A text terminal
  matches a punctuation or keyword token by its spelling, and a name token by its
  spelling when the word is `contextual` (`from`, `to`, `in`, `foreign`; names
  elsewhere), so a rule can spell them out. The loop rules do; `gen` has `G_word`
  for the match, and the printer proof shows a printed name is never `foreign`.
- **The executable parser (phase 8 stage 8).** `parse_fuel` (`Syntax/Peg/Exec.v`) runs
  the generated grammar over a token stream; `pf_sound` says its answers are the
  relation's, so T1 and T2 apply to what it returns (`parse_fuel_denotes_lc`).
  `make differential` extracts it and compares its tree, node for node, with
  `parser::interp::parse` on every source the lexer differential reads (every
  `.goat` file, every program the corpus generators write, the lexer fuzz) and on
  token-level breakages of every seventeenth program that parses (a token
  dropped, doubled, or swapped with the next), so rejections are compared too.
  Both interpreters read the same generated grammar, so this pins the Rust
  interpreter's ordered choice, repetition and end-of-input behaviour to the
  relation's. The one difference by design is the Rust nesting cap
  (`MAX_NESTING`, a source that hits it is not written); the model has fuel
  instead.
- **Recovery annotations are not in the generated grammar.** They change nothing
  about valid input, and a Rust test holds the converse: on every valid program of
  the corpus `parse_recovering` returns the tree `parse` does, token for token and
  node for node with trivia included, no diagnostic and no `ERROR` or `MISSING`
  node (`valid_input_recovers_to_the_strict_tree_with_no_diagnostics`). Recovery has
  no semantics to prove.
- **Shadowed names.** A name bound twice in one run resolves to the nearest earlier
  binding, by name, as `ctx` does; lowering gives each binding its own symbol, and
  `block_shape.rs` pins that a use refers to the nearest earlier binding and that a
  function keeps the binding it was written after.
- **Not verified:** the Rust interpreter `parser/src/interp.rs`, the lowering
  `checker/src/lower.rs`, the Rust lexer, and the rules outside the fragment
  (none remain; the whole grammar is in the fragment). Connecting the Rust to
  these theorems is a testing argument (`rule_map.rs`,
  `checker/tests/core_roundtrip.rs`, the lexer and parser differentials).

Side conditions. Repeated parameters are a lowering error that `goat_ln.ott`
allows (ADR 0030). `goat_ln.ott` is unchanged; they are a condition on the term,
to be a hypothesis of the round-trip theorem T3 where it matters. T1 does not need
it: `close_exp` yields a locally closed term whatever names repeat, so T1 is stated
without it rather than with an unused hypothesis. Duplicate record labels are no
longer a side condition outside the calculus: the typing rules ask for distinct
labels (below, "Distinct record labels").
Recursive function bindings and a block's function group are no longer a
disagreement: `DK_hoist` is that reading.

`print_parse_roundtrip` (T3): for a closed core term `e` (`scoped 0 e`) whose
labels are numbered by first occurrence in the printed text (`Interned e`), and
a `var_of` that gives the printer's binder names `v0`, `v1`, ... distinct atoms
(`names_distinct`), the PEG relation parses `print e` to a tree `t` and
`Den_goat var_of t e` holds, so `t` denotes exactly `e`.

`print_parse_roundtrip_host` extends T3 to a program whose free variables are its
declared `foreign` names. The program is the foreign declarations `Ts` (each a
host type, `host_ty`) and then a term `e` with `scoped [] (length Ts) e`: the
indices below `length Ts` are the foreign names, and the printer reads index `i`
as `v_{n-1-i}` as it does for a binding. The printer writes declaration `i` as
`v_i = foreign "m" "n" (P0, P1) -> R;`; the denotation binds `v_i` to the host
constant `var_of (host_name (nm i))`, so the term denoted is
`hwrap var_of 0 Ts e`, a `let` of each host constant around `e`. Three
hypotheses are new: `host_apart var_of` (a host constant is none of the
binder names, the property the `#` of `host_name` gives), `HostBody` (a term
after a foreign declaration is not a recursive group, the same restriction as a
binding's body) and `InternedH` (`Interned` at depth `length Ts`). The proof
reuses `print_den` for `e` and adds one `DK_value` step for each declaration;
`print_parse_roundtrip_of_host` shows the closed theorem is the case `Ts = []`.

`print_parse_roundtrip` itself takes a host-signature oracle (`HostSig`,
`Syntax/Printer/Printer.v`), an implicit instance argument: `host_at P = Some (y, T)` says
the binding at depth `P` whose value is the free variable `y` is the foreign
declaration of the type `T`. `scoped` admits such a binding
(`let_val_scoped`), `block` prints it as `v_P = foreign "m" "n" (...) -> R;`
(`let_tree`), and `names_distinct` gains a clause that `y` is
`var_of (host_name (nm P))` and no binder name. The foreign declaration may then
stand anywhere a binding does, between bindings or inside a function body
(`between_roundtrip`, `inside_roundtrip` in `Syntax/Roundtrip/Host.v`).
`host_types P = true` makes the binding of the unit value at depth `P` the
declaration `v_P = foreign type "m" "n";` of the foreign type `nm P`
(`let_tree`, `let_kind`; `scoped` admits the unit value there), and `host_ft`
lists those types: `host_at_ty` says a signature the oracle gives is a
`named_host_ty host_ft`, so a function may name a foreign type declared at
any depth. `print_den` takes `incl host_ft ftys` and `print_parse_roundtrip`
denotes under the table `host_ft`. `image_inside_roundtrip` declares a type and
a function over it inside a function body. The default
instance `no_host` names no declaration and is the closed fragment, so the
closed theorem is the same theorem at that instance.

A recursive group right after a binding (foreign or not) is read back where it is
written only when it stays late (`DK_late`, `DK_group_late`): the parser moves a
group ahead of the binding unless a member uses the binding. `scoped` admits it
under `LateGroup`: some member uses the binding (`occ None 1`), the members are
one run (every cut is crossed by a member that names a later one, and a lone
member names itself). `occ_mention` turns those occurrences into the mentions
of the instantiated term, `late_group` (`Syntax/Denotation/Late.v`) is the late `Den_blk`,
and `print_den` carries it as `LateBlk`. `sample_late_roundtrip` is
`x = 1; f = program(n) do x + f(n) done; f(2)`. A group that does not use the
binding is still outside T3: it denotes a group ahead of the binding.

- **Printer.** The curried style of the Rust printer. A call's callee and a
  projection's base are parenthesised when they are a binding, a group, a
  number or a `Float`; a binding's value is parenthesised when it is a binding,
  a group or a function (a bare function would be a group member). A
  conditional whose else is the unit value is printed without an `else`. The
  unit value is also printed as an empty function body (`program(x) do done`)
  and as the argument of a call with none (`f()`), the two places the grammar
  has for it. The grouped style is not mirrored.
- **Recursive groups (phase 8 stage 7).** `e_letrec fs b` is printed as the
  function bindings that open a block, one per member in position order, then
  the body: `g0_0 = program(v1) do ... done; g0_1 = ...; body`. A member's name
  is `gm d i`, `d` the depth of the group's binder and `i` the member's
  position, so a projection `e_proj (e_fvar_b k) i` from the group's binder is
  printed as that name, a callee too (`g0_1(v1)`). The parse reads the members back as the block's hoisted
  group (`DK_hoist`: no value binding precedes them, so none of their free
  variables is one), and `bind_inst` turns each member variable back into the
  projection. `scoped` takes the groups in scope and asks that a group be a
  nonempty run of one-parameter functions labelled by position, that its
  binder be used only to project a member in range, and that nothing which
  continues a block (the body of a binding or of a group) be a group, since its
  members would join the earlier group and read back as one. A group is first in
  its block, so it stands anywhere an expression does (a function body, a
  branch, a field or argument, and in parentheses as an operand).
  `names_distinct` now also asks that the member names be distinct atoms and
  apart from the binder names. `Interned` ignores a group's member labels:
  they are not labels in the text.
- **Side conditions.** Repeated parameters are not a hypothesis of T3. The
  printer names each binder by its depth, so no name repeats. They concern the
  Rust front end, which `checker/tests/core_roundtrip.rs` covers by testing.
  The model's `Den` still accepts duplicate labels, which is no gap: a term with
  one has no typing derivation (`T_Record` and `T_Obj` ask for distinct labels).
- **Label table.** `labels` (T1) now lists each distinct label once, in order of
  first occurrence, the numbering lowering gives. Before, it kept repeats, so a
  label after a repeat got a larger index than lowering assigns.
- **Printer alignment.** `Syntax/Printer/Table.v` is generated: the Rust test fails
  when the committed file differs from what the Rust printer writes
  (`UPDATE_PRINTER_TABLE=1 cargo test -p goat_checker --test core_roundtrip`
  rewrites it), and the Coq build fails when the Coq printer disagrees with a
  row.
- **Match rule.** The checker types a `match` as phase 3 models it: the
  scrutinee is pinned to the group of the arms' tags, and the arms name every
  tag of that group or end in an `else`. The host's event and shape families
  are the one exception: a match on them still narrows an open row, outside
  this model.
- **Not covered.** Free variables (T3 is for programs), the grouped style, the
  unit value anywhere the grammar has no text for it (it is printed as an empty
  function body, a call with no arguments and a missing `else` only), a group
  that follows a binding or another group in its block, `float(e)` (the
  elaboration inserts it; there is no source for it), a bare `e_restrict`, list
  literals and list patterns, a match arm whose body opens with a recursive
  group, a payload that is not a record of slots labelled by position, a tag
  whose payload type is not a name or `_`, everything T1 leaves out. The Rust printer table
  (`Syntax/Printer/Table.v`) has rows for groups (the generator skips a term whose
  group would continue a block, `coq_prints`), so the Coq printer's group form
  is checked against the Rust printer; it has no row for `f()` or an empty
  body, which the Rust test's terms do not contain, so those two are checked by
  the proof and by `Examples/Roundtrip.v` alone.

### Compiled-proof cache

`make coq` (and so `make ci`) restores each file's compiled output (`.vo`,
`.vos`, `.vok`, `.glob`) from a shared cache before it compiles, and saves what
it compiled afterwards, so a fresh worktree rebuilds only the files that differ.
`cache.sh` does the work; the cache is `.coq-cache/` at the root of the main
checkout (gitignored, shared by all worktrees), or `$GOAT_COQ_CACHE`.

A file's key is the SHA-256 of the Rocq version, a digest of every library `.vo`
installed under `rocq c -where` (Corelib, Stdlib, Metalib and the rest), the
`_CoqProject` flags, the file's text and the keys of the files it `Require`s
(from `rocq dep`). The library digest is there because a library can be rebuilt
at the same version with different digests; Rocq then rejects every `.vo`
compiled against the old one ("makes inconsistent assumptions over library"),
and a key on the version alone would keep restoring them. Hashing the roughly
85 MB of installed `.vo` files adds under a second to each `cache.sh` call. Editing a
file therefore changes the key of everything downstream and nothing else: with
`Calculus/Subst.v` edited, 60 of 221 files still hit. `save` skips a file whose `.vo`
is older than its source or a dependency. Entries are copied into a scratch
directory and renamed into place, so concurrent builds never see a partial
entry. Rocq itself also refuses to load a `.vo` whose dependencies' digests
differ, which backstops the key.

The key names sources, but two builds of one source need not produce the same
bytes, so an entry saved against one build of a dependency is inconsistent with
another ("inconsistent assumptions", seen with `GoatTypingEq.vo` beside
`GoatConvEq.vo`). Each entry therefore carries a `deps` file with the digest of
every dependency `.vo` it was built against, and `restore` skips an entry unless
the dependencies in the tree match. `make check-cache` (part of `ci`) tests this.

```
make COQ_CACHE=0 coq    # ignore the cache
proofs/cache.sh status  # how many files the cache would restore
proofs/cache.sh prune 30   # drop entries not restored for 30 days
```

CI carries the same directory between runs with `actions/cache`.

### Where the time goes

`make ci FILETIMES=1` prints `TIME <seconds> <file>` after each compiled file,
and `ci` prints a `==> <time> <phase>` line before each phase. CI sets both and
writes the phases and the 25 slowest files to the job summary. Cold, `-j1`,
macOS (10 cores, 16 GB), 2026-12-05, on `main` at `4f20dbcc`:

| Phase | Wall time |
| --- | --- |
| check-gen, check-grammar, check-admits | 4 s |
| compile 221 files | 7 min 23 s |
| check-assumptions | 12 s |
| extract inference, build driver | 28 s |
| run the inference differential (about 50k programs) | 8 min 51 s |
| lexer: extract and run | 11 s |
| parser: extract and run | 16 s |
| Total | 17 min 22 s |

The inference differential is half the run and the compile is 43%.
`Examples/ListPatterns.v` (102 s) and `Examples/Loops.v` (33 s) are 31% of the
compile; the next slowest is `Soundness/Sound.v` at 12 s and 200 files take 5 s or
less. The two examples are also the compile's critical path (160 s of 433 s
total), so `-j4` brings the compile to about 172 s (simulated from these
times and the `rocq dep` graph) and more cores add almost nothing (`-j8`:
163 s). `-j` does not touch the differentials, which run serially.

## CI

`.github/workflows/coq.yml` builds this directory under Rocq on the self-hosted
runner image, in its baked `rocq-9` opam switch (Rocq 9.1.1, Ott 0.34, metalib).
The job fails with the expected versions when the switch is missing. It triggers only on
changes under `proofs/**` (or to the workflow), plus manual dispatch, so
ordinary Rust PRs do not pay for a Coq image. It is intended as an
informational check, not a required one — promote it in branch protection once
the development stabilizes.

## Held equations, step 1: `req_absf` (ADR 0033 amendment, D6)

An absent entry's field type is no information: `l ^ Bool : T ; R ~= l ^ Bool : T' ; R`
(`req_absf`, goat_ln.ott). Every induction over `req` gained its case (`Calculus/Rows`,
`Calculus/Defs`, `Calculus/Subst`, `Calculus/SatTeq`, `Calculus/Presence` via `r0_absf`, `Calculus/RowNormalForm` where
`ent_eq` now ignores the field of an absent entry; `row_cancel` keeps its statement).
Nothing else changed: W is still the pre-held-equations algorithm, so the differential
reports 6 mismatches on the held-equation corpus programs until W holds the equations.

## Held equations, step 2: the soundness library (`Inference/Held/Discharge`, `Inference/Held/Statements`, `Inference/Held/Let`)

`dis_sound`: a run of `dis` over even equations from a well-kept environment is a `Good`
step whose substitution solves them (`Sol`). `V Gs D n e T H` says `e` has type `T` in
`Gs` after every `Good` step `S` from `(D, n)` that solves the equations `H`; `V_push`
moves it along a step the algorithm took (`Sol_apH`: `S` solves `apH t H` exactly when
`S o t` solves `H`). `Inference/Held/Statements` states the typing rules, coercion, binder renaming and
`let` over a single state; `V_let`/`V_letrec` (`Inference/Held/Let`) are the generalizing proofs
of `infer_sound` with the later substitution abstracted, and `V_let_dis` first discharges
the bound term's equations with `dis_sound`. `VF*` is the same for field lists. Nothing
here touches W or `infer_sound`.

## Held equations, step 3: W holds the equations (`Inference/ElaboratingW`, `Inference/HeldSound`)

`infer` (and `infer_fields`, `infer_obj`, `infer_arms`) returns a sixth component, the list of
equations `H` it holds, stated of the types at the state it returns. A spread onto an open
row or entry (`spread_present`) gives the entry a fresh field variable `y` and holds
`p => y = T2`; every other construct concatenates its children's equations after applying
the later substitutions to them (`apH`). A generalizing `let` and a recursive group call
`dis` (fuel `S (length H)`) on the equations of the bound term, generalize `apT d T` over
`apC d G` at the environment `dis` returns, and return the substitution `s2 o d o s1`.
`infer_closed_elab` discharges what is left with `dis_top`. Equations whose presence the
context owns are not carried yet: `dis` unifies them as present at the `let` (that is the
R2 work, H1c).

`infer_sound` is restated in `Inference/HeldSound` (it needs `V`, which `Inference/Held/Statements` states over
`Inference/Sound`'s lemmas): a result's equations satisfy `HOk`, and
`V (apC s G) D' n' e' T H` says the type is derivable under every `Good` step that solves
`H`. Each construct pushes its children's `V`s to the state it returns (`V_push`) and applies
the typing rule over `V` (`V_app`, `V_if`, `V_spread_h`, `V_spreadL`, `V_obj`, `V_match`,
`V_let_dis`, `V_letrec`, ...). `tie_obj_V` is `tie_obj_sound` over `V`; `VA` is `arms_typ`
over `V`. `infer_closed_sound` keeps its statement. `infer_guard` carries `mgH` for the
equations (`dis_gsub`), and completeness (`Completeness/Core/Constructs`) reads the equations of a
spread-free program as `nil`.

## Held equations, step 4: instances re-hold, lets keep what the context owns (H1c)

Two changes to `infer`, both sound over plain contexts (no scheme carries an equation):

- **A use of a scheme re-holds** (`rh_t`, `Inference/Held/Held.v`; `Inference/Held/Instance.v`). The variable case
  instantiates, then gives each open entry whose presence is one of the use's fresh atoms
  (`inst_pres`) a field variable of its own and the equation `p => y = F`. `rh_sound_mut`:
  once those equations are solved the re-held type is the instance up to `teqD` (`req_absf`
  when the presence is absent, the equation otherwise), so the case is `V_leaf` plus
  `V_conv_sol`. A recursive type is left as it is. `rh_nil_mut` and `rh_rf`
  (`Completeness/Core/Constructs`) make it the identity on a mono scheme and on the record-free
  fragment, which is all completeness needs.
  `rh_mg_mut` keeps the types guarded (`infer_guard`).
- **A `let` whose bound term holds an equation on a presence of the context stays
  monomorphic** (`pres_owned`). Its equations stay held and the body sees the bound term at
  one type, exactly as for a computed value (`V_letmono_step`). A `let` whose equations are
  all on presences the context does not mention decides them with `dis`, as before. Spread-free
  programs hold no equations, so completeness only rewrites `pres_owned_nil`.

## Held equations, step 5: a `let` under a parameter's row decides for itself (H1d, done)

The checker generalizes a `let` whose bound term holds an equation on a presence of the
context and carries the equation in the scheme (ADR 0033, rule 5); when the presence
settles present, the scheme's quantified variable is bound to the context's field and
stops being generalizable. The calculus derivation of that depends on the solution, which
`V` (a derivation in `apC S Gs` for every solving step `S`) cannot state. W takes the
two cases the solution can have apart instead, and each `let` picks its own:

- **Absent** (`Inference/Held/OwnPresence.v`, `V_let_own`). The `let` splits the equations of the bound
  term into those on presences the context owns (`owned_h`) and the rest. The rest are
  discharged with `dis` as before. The owned ones are replaced by `absent_req`, an
  equation `p => Bool = Unit` whose rest names the label, so it is solved exactly when
  `p` ends `Bool` and `dis` never decides `p` for it. The scheme is generalized from
  the bound term's type with each owned presence made `Bool` (`own_sub`, a `bool_sub` in
  the type only; the context keeps `p` free), so the body sees the function at its full
  generality. `V_let_own` proves it: a step that satisfies the requirements sets those
  presences `Bool` already, so `S` equals `S o t` for `t` the `bool_sub`; `V` of the
  bound term at `t o d` then types it with its equations vacuous, and
  `let_typing_gen` generalizes at that state.
- **Present** (`let_present`). When the body of the absent run ends with one of the
  `let`'s own presences present (`keep_absent`: `present_h` on the first `length Ho` held
  equations, which are the `absent_req`s after the body's substitution), or fails, the
  `let` is generalized again. This run discharges all of the bound term's equations with
  `dis`, the owned ones included, so the field variable `y` the context owns is unified
  with the value's type and every variable the equation mentions becomes a variable of
  the context; `gen_ren` over the context leaves exactly those monomorphic and generalizes
  the rest. It is the checker's pin, and it needs no new proof: `V_let_dis`, as for a
  `let` with no owned equation. `pick_let` (`Inference/ElaboratingW.v`) shows a property of both runs
  is a property of the `let`'s result, so `infer_sound` and `infer_guard` prove each run
  and take the choice for free.

The choice is local to the `let`: the absent run reads the final state of the `let`'s
presences, which the statements after the `let` (its body) have already settled. The `let`
takes the absent run when every presence it owns ended `Bool`, and otherwise the present run
(`pick_let`, `settled_absent`, `keep_absent`):

| Presences after the body of the absent run | Result |
| --- | --- |
| all `Bool` | the absent run: the whole function is general |
| one present | the present run, and no fallback: the equation pins its variables |
| none present, one still open | the present run if it succeeds, the absent run if it fails |

A presence nothing settles is *open* when the `let`'s body ends. The checker leaves it
quantified in the function's scheme and carries the equation, so the function takes a record
with the field and one without it. The present run gives W the same type: it unifies the
equation's field variable with the value's type, which loses nothing, since the field of an
absent entry is no information (`req_absf`), and the function's scheme re-holds the field at
each use (step 4). When two uses of the bound term disagree, the present run fails; the
checker then makes the presence absent, which is what the absent run holds (`absent_req`), and
`dis` decides the requirement `Bool` once the context that owned the presence is closed
(`decides_bool`, `is_absent_req`, `Inference/Held/Held.v`). `HANDWRITTEN` holds the unsettled programs
for both outcomes, in both orders of the uses; the differential compares them with the
checker's types.

A carried-equation design (`V` over a context realized at the solution, with the equation
a component of the scheme) is not needed for this: each run is proved alone, by the lemmas
that prove the present and the absent run, and `pick_let` takes the choice for free. The
design would give a scheme that carries a held equation as a term of the calculus, which the
checker's scheme does; W reaches the same types without it, and the differential is the
evidence that it does.

A `let` with no owned equation is the absent run alone, with `own_sub` and `absent_req` the
identity on `nil`, so completeness reads it as before and spread-free programs are unchanged.

There is one run of `infer`. The flag `gm` and the second run of `infer_closed_elab` are gone:
the second run, in which a `let` that holds an owned equation stayed monomorphic, covered a
presence that the `let`'s own body leaves open and a statement outside it settles present. The
present run covers it with a function as general as the checker's.

## Held equations, step 6: the discharge is complete (`Completeness/Conversion/Discharge`, stage 7.8a)

`dis_complete`: if `Sg` makes the field and value of each equation `dis` would unify one
type (`HOkC`), both in the unifier's fragment, then from some fuel on `dis` succeeds and
`Sg` factors through its result (`Pkg`). `infer_closed_elab_held` carries that to the
closed entry point. An
equation solved only by an absent presence over differing types (the `clash_d` branch) is
not covered. The L3 induction past record-free types is not yet built; the plan lists
what remains.

## The step past record-free types (`Completeness/Conversion/Live`, stage 7.8c)

`NN` now covers `Quot` as well as `Numeric` (a `Quot` atom is never sent to a record) and
`Drow` no longer asks `D y <> Quot`. A `Quot` atom is then bound to `Float` like a
`Numeric` one (`pkg_bind_prop_nl`), and a `Literal` variable against a `Quot` variable is
`meet_float` (`Pkg_meet`, from `lit_quot_float`). Record division is outside the theorem:
it needs a `Quot` atom bound to a record, whose presence variables would be pushed to
`Quot`, where `Unit` does not satisfy it.

`Completeness/Conversion/Live.v` states the induction's live clauses over the fragment and proves the
unifier's step from `unify_tD_complete_full`; the cases of `infer_complete_core` are not yet
rebuilt on it. `Live P` and `Avoid` become `LiveG E F` over type atoms and row variables,
where predicates `E` and `F` on the atoms an image mentions replace the allowed set of
images `P`: the extension renames (`Cov`) but invents no atom, so a bound on atoms survives
a step where "record-free" does not.

## Held equations: R1'' in the checker, W's per-let runs differ (issue 1000)

The checker decides the held equations of the presences a `let` frees by R1'' (ADR 0033,
2026-12-11 amendment): a strict present run, then all those presences absent when it fails.
Coq W (`Inference/ElaboratingW.v`) is no longer the reference for this behaviour (ADR 0044, 2026-12-11
amendment). Its per-`let` runs differ from R1'': an absent run first, a present run when the
presences do not all end `Bool`, and `keep_absent` when the present run fails. W
decides at each owned `let`, the checker at the `let` where the presence becomes free, and W
has no loop cut before applying the equations. So the two disagree on programs where the
choice shows, such as issue 1000's (W accepts at two incomparable types depending on order,
the checker at one) and the forms of 7.8bp (W refused or accepted differently). The
differential skips the seven corpus programs where the two disagree: `corpus` marks them `~` (`R1_DIFFERS`, with the reason: R1'': checker decides at the let; W's per-let runs differ, ADR 0044 2026-12-11) and `driver.ml` skips a marked line before running W. The loop differential skips those and one more, marked `^`, whose equations loop and which the fallback decides absent as a clash, not a cycle cut, so the checker counts no cut where W finds the loop. The refusal ceiling and the `K!` guard are unchanged. The
statements proved of W (statement A and the held-equation soundness) are about W and are
unchanged.
