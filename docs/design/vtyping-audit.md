# `vtyping` in Verus: the audit table

`cert/src/spec/` transcribes `vtyping`, `vfield_typing` and `varms` of `proofs/Certificate/VTyping.v`
(ADR 0045, decision 2) into a Verus specification. Verus verifies the crate with
`proofs/verus/run.sh cert`; a normal `cargo build` does not compile the module (it sits behind
`cfg(verus_keep_ghost)`).

## How to read the transcription

- **One variant per constructor, under the Coq name.** `Deriv` is `vtyping` (24 constructors),
  `FDeriv` is `vfield_typing` (3), `ADeriv` is `varms` (3). The audit has 30 rows.
- **The judgement is passed down.** `valid(dv, D, G, e, T)` says that `dv` derives
  `vtyping D G e T`. A variant carries only the constructor variables its conclusion does not
  fix; the rest are read off `e` and `T` by pattern. This is what Coq's
  `forall D G e T ... ->` quantification says, with the unification Coq does implicitly made
  explicit. The tables list the premises in the order Coq writes them; `valid` states them as one
  conjunction.
- **Opening a binder.** Coq opens a body at an atom with `open_exp_wrt_exp e (e_fvar_f x)`; `valid`
  uses `open_exp(e, 0, x)`, and the freshness premise `x notin dom G union fv_exp e` is
  `fresh(x, G, fv_exp(e))`.
- **Types.** `STyp`, `SRow`, `SExp`, `SFields`, `SArms` mirror `Typ`, `Row`, `Exp`, `Field` list and
  `Arms` of `cert/src/syntax.rs` constructor for constructor (the Coq lists `fields` and `arms` are
  cons-lists, as in `goat_ln.ott`). Atoms, labels and indices are `nat`, a `Num` is an `int`.
  `Denv` is a pair of total `IMap`s (Coq's `denv`). `SScheme` keeps `sk` and `rk` as the lists
  `csort` and `crkind` that `sortfn_of` and `rkfn_of` read, as `Scheme` does in `env/`.
- **For the executable checker (S4).** Each exec type has a spec twin of the same shape:
  `Typ`/`STyp`, `Row`/`SRow`, `Exp`/`SExp`, `Group`/`SGdecl`, `Scheme`/`SScheme`, `Denv`/`Denv`,
  `Sort`/`Sort`, `Bop`/`Bop`, `cert::Deriv`/`Deriv`. The exec `Deriv` is term-shaped and omits the
  types a rule reads off its premises; the spec `Deriv` is the same tree with the conclusion
  passed down. The view functions from exec to spec belong to the proof that `check` implements
  `valid`.

## Constructors

| Coq constructor | Coq premises | Verus variant (fields) | Verus premises | Notes |
| --- | --- | --- | --- | --- |
| `V_Var` | `uniq G`; `binds x s G`; `vinst D s cs cr` | `V_Var { s, cs, cr }` | `e = Fvar x`; `uniq(G)`; `binds(x, s, G)`; `vinst(D, s, cs, cr)`; `T = ap_typ(cs, cr, s.body)` | `x` is read off `e`. |
| `V_Num` | `uniq G`; `sat D k_Literal T` | `V_Num` | `e = Num _`; `uniq(G)`; `sat(D, Literal, T)` | |
| `V_Dec` | `uniq G` | `V_Dec` | `e = Dec _`; `uniq(G)`; `T = Float` | |
| `V_True` | `uniq G` | `V_True` | `e = True`; `uniq(G)`; `T = Bool` | |
| `V_False` | `uniq G` | `V_False` | `e = False`; `uniq(G)`; `T = Bool` | |
| `V_Abs` | `x notin dom G union fv_exp e`; body at `(x ~ sch_mono T1) ++ G` | `V_Abs { x, p1 }` | `e = Abs b`, `T = Arrow(T1, T2)`; `fresh(x, G, fv b)`; `valid(p1, D, (x ~ mono T1) ++ G, open(b, 0, x), T2)` | `T1`, `T2` read off `T`. |
| `V_App` | `e1 : Arrow T1 T2`; `e2 : T1` | `V_App { t1, p1, p2 }` | `e = App(e1, e2)`; `valid(p1, .., e1, Arrow(t1, T))`; `valid(p2, .., e2, t1)` | `T1` is a field; `T2` is `T`. |
| `V_Let` | `is_gen_value e1`; `Vt [=] diff (ftv T1) (ftv_ctx (pin_ctx Tm G))`; `Vr [=]` the same for row variables; `lit_pinned e1 Vt (sortfn_of ks)`; `e1 : T1` in `gen_env D Vt Vr ks rks`; `x notin dom G union fv_exp e2`; body at `(x ~ gen (pin_ctx Tm G) T1 (sortfn_of ks) (rkfn_of rks)) ++ G` | `V_Let { t1, tm, vt, vr, ks, rks, x, p1, p2 }` | the same, in the same order, with `gen_env`, `pin_ctx` and `gen_sch` | `[=]` is `==` on `Set` (extensional in vstd). `pin_ctx` binds the atom 0: `ftv_ctx` never reads names. |
| `V_LetMono` | `e1 : T1`; `x notin dom G union fv_exp e2`; body at `(x ~ sch_mono T1) ++ G` | `V_LetMono { t1, x, p1, p2 }` | the same | |
| `V_Letrec` | `fn_group fs`; `Vt [=] diff (ftv (Record R)) (ftv_ctx G)`; `Vr [=]` likewise; `p notin dom G union fv_fields fs`; `vfield_typing` of the fields opened at `p`, in `gen_env D Vt Vr ks rks` and `(p ~ sch_mono (Record R)) ++ G`; `q notin dom G union fv_exp e2`; body at `(q ~ gen G (Record R) ..) ++ G` | `V_Letrec { r, vt, vr, ks, rks, p, q, pf, p2 }` | the same | `r` is Coq's `R`. |
| `V_Record` | `vfield_typing D G fs R`; `no_meth fs = true`; `NoDup (fs_labels fs)` | `V_Record { pf }` | `e = Rec fs`, `T = Record R`; the same three | `NoDup` is `Seq::no_duplicates`. |
| `V_Obj` | `vfield_typing D G fs R`; `meths_shared (row_tail_with R Rt) fs R`; `NoDup (fs_labels fs)` | `V_Obj { rt, pf }` | the same | `meths_shared` reads a decision procedure for `unroll_eq`; see "Side conditions". |
| `V_Proj` | `e : Record (row_Ext l T R)` | `V_Proj { r, p1 }` | `e = Proj(e1, l)`; `valid(p1, .., e1, Record(Ext(l, T, r)))` | `R` is the field `r`. |
| `V_Conv` | `e : T`; `checked D V`; `agree D V T T'` | `V_Conv { t0, v, p1 }` | `valid(p1, .., e, t0)`; `checked(D, v)`; `agree(D, v, t0, T)` | `T` is `t0`, `T'` is the conclusion, `V` is the field `v`. |
| `V_Unit` | `uniq G` | `V_Unit` | `e = Unit`; `uniq(G)`; `T = Unit` | |
| `V_Str` | `uniq G` | `V_Str` | `e = Str _`; `uniq(G)`; `T = String` | |
| `V_If` | `e1 : Bool`; `e2 : T`; `e3 : T` | `V_If { p1, p2, p3 }` | the same | |
| `V_ToFloat` | `e : A`; `sat D k_Literal A` | `V_ToFloat { a, p1 }` | `e = ToFloat e1`; `valid(p1, .., e1, a)`; `sat(D, Literal, a)`; `T = Float` | |
| `V_Bin` | `e1 : A`; `e2 : B`; `bin_sig D o A B R` | `V_Bin { a, b, p1, p2 }` | the same, `R` is `T` | `bin_sig` is the disjunction of the four `sig_*` constructors. |
| `V_Spread` | `e1 : Record (row_Maybe l P T R)`; `e2 : T` | `V_Spread { pp, p1, p2 }` | `e = Spread(e1, l, e2)`, `T = Record(Ext(l, T', R))`; `valid(p1, .., e1, Record(Maybe(l, pp, T', R)))`; `valid(p2, .., e2, T')` | `P` is the field `pp`. |
| `V_SpreadL` | `e1 : Record R`; `rlacksD D l R = true`; `e2 : T` | `V_SpreadL { p1, p2 }` | `e = Spread(e1, l, e2)`, `T = Record(Ext(l, T', R))`; the same three | |
| `V_Restrict` | `e : Record R0`; `rm l R0 T R` | `V_Restrict { r0, t, p1 }` | `e = Restrict(e1, l)`, `T = Record R`; `valid(p1, .., e1, Record r0)`; `rm(l, r0, t, R)` | `rm` is `rmf l R0 = Some (T, R)`. |
| `V_Con` | `tg < length (gtags w)`; `e : tag_payload w Ts tg` | `V_Con { ts, p1 }` | `e = Con(w, tg, e1)`; the same; `T = Grp(w, spine ts)` | |
| `V_Match` | `e : typ_Grp w (spine Ts)`; `arms_wf w ars`; `varms D G w Ts T ars` | `V_Match { ts, p1, pa }` | `e = Match(w, e1, ars)`; the same | |
| `VF_nil` | `uniq G` | `VF_nil` | `uniq(G)`; `fs = Nil`; `R = Empty` | |
| `VF_cons` | `e : T`; `vfield_typing D G fs R` | `VF_cons { p1, p2 }` | `fs = Cons(l, e, fs')`, `R = Ext(l, T, R')`; both premises | |
| `VF_meth` | `e : T`; `vfield_typing D G fs R` | `VF_meth { p1, p2 }` | `fs = Meth(l, e, fs')`, `R = Ext(l, T, R')`; both premises | |
| `VA_nil` | none | `VA_nil` | `ars = Nil` | |
| `VA_else` | `e : T` | `VA_else { p1 }` | `ars = Else e`; `valid(p1, D, G, e, T)` | |
| `VA_cons` | `x notin dom G union fv_exp e`; body at `(x ~ sch_mono (tag_payload w Ts tg)) ++ G`; `varms` of the rest | `VA_cons { x, p1, p2 }` | `ars = Cons(tg, e, ars')`; the same | An arm binds its payload as index 0 of its body; the else binds nothing (`open_arms`). |

## Side conditions

| Coq | Verus | Notes |
| --- | --- | --- |
| `sat`, `rsat`, `spine_sat` | `sat`, `rsat`, `spine_sat` | Same cases, same order. |
| `finer` (inductive) | `finer` | The six constructors as one disjunction. |
| `rlacksD`, `rkok` | `rlacks_d`, `rkok` | |
| `nfT`, `nfR` | `nf_typ`, `nf_row` | |
| `teq` (inductive, with `trans` and `sym`) | `teq` | **Decision procedure, not the relation.** Equal canonical forms: rows sorted by label (stable), a present `Maybe` written as the field, congruence under every type constructor. It accepts only pairs `teq` relates (`req_swap`, `req_swap_em`, `req_swap_mm`, `req_pre`, congruence) and not all of them (it ignores `req_absf`). `canon_teq` in `proofs/Certificate/CanonicalForms.v` proves equal canonical forms are `teq`, over a Rocq `canon_typ`/`canon_row` that mirror the Verus spec clause for clause. |
| `teqD D T T'` | `teq_d` | `teq` of the two `nf`s, as in Coq. |
| `unroll_eq`, `unroll_row`, `meths_shared` | `unroll_receiver`, `meths_shared` | `exists n, unroll_receiver n T Rs` is `T` after at most `n` unrollings of a leading `mu`, a function whose parameter is the receiver up to `teq`, as written or unrolled once from a `mu` (`receives`). It implies `exists m Rr, unroll_eq m T (Arrow (Record Rs) Rr)` (`UE_unfold`, `UE_trans`, `UE_arrow`, `UE_teq`) and is not equivalent: `unroll_eq` can unroll inside the argument and the result. |
| `bin_sig` (inductive) | `bin_sig` | `sig_ring`, `sig_whole`, `sig_quot`, `sig_cmp` as one disjunction; `kind o` as `kind_ring`, `kind_whole`, `kind_cmp`. |
| `rm` / `rmf` | `rm` / `rmf` | |
| `row_tail_with` | `row_tail_with` | |
| `tag_payload`, `payload_ty`, `slots_row`, `slot_ty`, `spine` | the same | `nth (c - 6) Ts typ_Unit` is `ts[c - 6]` when in range, else `Unit`. |
| `arms_wf` | `arms_wf` | `arms_idx`, `arms_default <> None` as `arms_has_else`. |
| `is_gen_value`, `let_open`, `lit_pinned` | the same | |
| `fn_group`, `no_meth`, `fs_labels` | the same | `fn_group` is a recursion; `fg_cons` has no method case. |
| `vinst` | `vinst` | `Forall` as `forall i`. |
| `gen_env`, `ext`, `extr`, `sortfn_of`, `rkfn_of` | `gen_env`, `sortfn_of`, `rkfn_of` | `gen_env` builds the two total maps in one step; `rk_lacks` reads a `Seq` where Coq's is `existsb`. |
| `gen`, `pin_ctx`, `ftv_ctx`, `frv_ctx`, `dom`, `uniq`, `binds` | `gen_sch`, `pin_ctx`, `ftv_ctx`, `frv_ctx`, `dom`, `uniq`, `binds` | `ftv_ctx`, `frv_ctx`, `dom` are the same recursions over the list. |
| `ap_typ (tsub_of cs) (rsub_of cr)` | `ap_typ cs cr` | The lookups are inlined at `Var` and at the row variable. |
| `open_typ`, `lct` | the same | |
| `hnf` (inductive) | `hnf` | `exists n, hnf_in(n, t, h)`: at most `n` unrollings of a leading `mu`. |
| `hmatch`, `row_pw`, `agree`, `checked`, `canon_head` | the same | `V` is a sequence; `checked` ranges over its indices. |
| `open_exp_wrt_exp`, `fv_exp` | `open_exp`, `fv_exp` | Only the opening at a free atom is needed. |

## Sanity proofs

`example_unit` and `example_identity_applied` in `spec/vtyping.rs` prove that `valid` accepts a derivation of
`()` and of `(program(x) do x done)(())`, and refuses a derivation that does not fit its term.

## Findings

1. **The executable checker accepted a method receiver that `vtyping` does not.** `meth_receiver`
   compared the receiver up to `teqD`, with the kinding environment, where `unroll_eq` compares it
   up to `teq` (`UE_teq`). A receiver carrying an absent entry `l ^ Bool: T` over a row variable
   that `D` says lacks `l` equalled the shared row for the checker and does not for Rocq (`req_abs`
   asks the syntactic `l # R`, which a row variable never meets). The checker now compares up to
   `teq`; `a_method_receiver_is_compared_by_teq_not_by_the_kinding_environment` in
   `cert/tests/vtyping.rs` fails without the change. No premise of a Rocq file changed.
2. **`teq` and `unroll_eq` are relations in Rocq and decision procedures in Verus.** Two Rocq lemmas close the
   gap: `canon_teq` (`proofs/Certificate/CanonicalForms.v`) and `unroll_receiver_unroll_eq` (`proofs/Certificate/ReceiverUnroll.v`). The
   second is not an equivalence: `unroll_eq` can also unroll inside the argument and the result.

## S4: the executable checker against this specification

`cert/src/check/`, `table/`, `env/`, `syntax.rs` and `cert.rs` keep the checker and its core inside
`verus!`, and `proofs/verus/run.sh cert` verifies them. The theorem is `check`'s postcondition: when
`check(cert)` is `Ok`,
`derivable(d_any, host_ctx(cert.host), cert.exp, dec_typ(cert.nodes, cert.ty))`, that is, some
`spec::Deriv` satisfies `valid` for the term and type in the context of the host names. `infer` states
the same for each subterm: when it returns a type, `valid` has a derivation for `op(e, 0, scope)` in
the context, where `op` (in `bridge/opening.rs`) reads an index through the stack of atoms the enclosing
binders opened at, which is what opening the body at those atoms yields (`lemma_open_op`). A binder's
atom is fresh for the opened body because the term is closed over the host names and the scope
(`lemma_fv_op`, `lemma_fresh_binder`).

### Rules

| Rule | Status | Where |
| --- | --- | --- |
| `V_Var` (with `vinst`), `V_Num`, `V_Dec`, `V_True`, `V_False`, `V_Unit`, `V_Str` | proved | `Checker::infer_node` |
| `V_Abs`, `V_App`, `V_LetMono` | proved | `Checker::infer`'s spine walk (`check/spine.rs`) |
| `V_If` | proved | `Checker::infer_node` |
| `V_Let` (generalization) | proved | `Checker::open_let`, with `Ctx::ftv`/`frv`, `quantified`, `lit_pinned`, `gen_env`, `lemma_let_gen` |
| `V_ToFloat`, `V_Bin` | proved | `Checker::infer_node`, `bin_sig` |
| `V_Conv` | proved | `Checker::convert`, with `Table::converts`, `equal_under`, `teq_d`, `nf`, `canon`, `unroll`, `lemma_conv` |
| `V_Letrec` | proved | `Checker::open_letrec`, with `infer_fields_from`, `fn_group_from`, `lemma_letrec` |
| `V_Record`, `V_Proj`, `V_Spread`, `V_SpreadL`, `V_Restrict` | proved | `Checker::infer_records`, with `infer_fields_from`, `Table::rm`, `rlacks_d` |
| `VF_nil`, `VF_cons`, `VF_meth` (`vfield_typing`) | proved | `Checker::infer_fields_from`, `derivable_fields`, `lemma_fields_nil`, `lemma_fields_cons`, `lemma_fields_meth`; `V_Obj` reuses the walk |
| `V_Con`, `V_Match` | proved | `Checker::infer_tags`, with `Table::tag_payload`, `slot_ty`, `slots_from`, `spine`, `arms_wf_from`, `lemma_con`, `lemma_match` |
| `VA_nil`, `VA_else`, `VA_cons` (`varms`) | proved | `Checker::infer_arms_from`, `derivable_arms`, `lemma_arms_nil`, `lemma_arms_else`, `lemma_arms_cons`, `lemma_op_arms_shape` |
| `V_Obj` | proved | `Checker::infer_objects`, with `meths_from`, `Table::meth_receiver`, `receives`, `row_tail_with`, `unroll`, `lemma_obj`, `lemma_meths_op` |

### The type table

A certificate lists its types and rows once, as numbered nodes that name only earlier ones
(`table::Node`), and its derivation writes a number where it means a type. `spec/table.rs` defines
what a number stands for (`dec_typ`, `dec_row`), in the same `spec::STyp` and `spec::SRow` the rules
have always been stated over, so `valid` and the bridge lemmas are unchanged.

`Table` (`table/mod.rs`) is the verifier's copy, to which the rules append the types they make. Its
invariant is that every node names earlier nodes of the right sort, and that every answer it keeps
is right for the decoded types; appending changes the meaning of no number (`lemma_extends`), so a
kept answer stays right. Canonical forms and unrollings are kept for the whole run; normal forms,
openings and substitutions, sorts and free variables for one call, each once for each
node. Two numbers that are equal decode to equal types, which `same` uses as a proved shortcut.
Numbers that differ are compared part by part, so nothing relies on the table listing a type once.

The exec `Deriv` has no `V_Diverge`/`V_Trap` constructors, and neither does `vtyping`; there is
nothing to prove for them.

### The chain from `check` to `typing_eq`

1. `check(cert)` returning `Ok` implies
   `derivable(d_any, host_ctx(cert.host), cert.exp, dec_typ(cert.nodes, cert.ty))`: some
   `spec::Deriv` satisfies `valid` (Verus, `check`'s postcondition, from `infer` rule by rule).
2. `valid` is `vtyping` of `proofs/Certificate/VTyping.v`, transcribed constructor for constructor (the tables
   above), with two side conditions decided where Rocq states relations:
   - `teq`: equal canonical forms imply `teq` (`canon_teq`, `proofs/Certificate/CanonicalForms.v`).
   - `unroll_eq` on a method receiver: `unroll_receiver n T Rs` implies
     `unroll_eq (n + 1) T (Arrow (Record Rs) Rr)` for some `Rr` (`unroll_receiver_unroll_eq`,
     `proofs/Certificate/ReceiverUnroll.v`), which gives `meths_shared`.
3. `vtyping` implies `typing_eq` (`vtyping_sound`, `proofs/Certificate/VTyping.v`), which is sound
   (`proofs/Soundness/TypingEqSound.v`). The `checked` set in a `V_Conv` holds only equal types
   (`checked_sound`).

Each link is proved. The Verus links rest only on the trusted base below.

### Trusted base

Everything outside this table is proved or checked by Verus. No `assume`, `admit` or `axiom` appears
in `cert/`; the only unverified bodies are these `external_body` items.

| Item | What is assumed |
| --- | --- |
| `trusted::set_new`, `set_insert`, `set_contains`, `set_clone`, `set_items` | `BTreeSet<u32>` does what its documentation says, stated against vstd's `Set` view. (`set_add_minus`, which `V_Let`'s generalization uses, is built from them and proved.) |
| `trusted::AtomMap` (`new`, `get`, `insert`, `remove`) and `trusted::replace` | `BTreeMap<u32, usize>` and `std::mem::replace` do what their documentation says, stated against a `Map<u32, usize>` view (`map`, left uninterpreted) and a plain value swap. `Ctx` keeps its name index in the map, and its type invariant ties the index and the cached free-variable sets to the entries, so lookups and generalization do not scan the context. |
| `check::fail` | Builds a `CertError` and returns `Err`; the postcondition is `r is Err`. |
| `ExCertError` | The error type is opaque to Verus; nothing is proved about its fields. |
| `check::host_scheme_ok` | Has no postcondition, and the theorem does not need one. `check`'s conclusion speaks of `host_ctx`, which reads the names and schemes as given; `host_scheme_ok` only rejects a host entry that is neither a curried arrow over boundary types nor one of the three built-in `forall a h.` schemes of `host_poly` (`proofs/Calculus/Values.v`), so it narrows what `check` accepts and no proof relies on it. |

There is no `teq` or `unroll_eq` link in the base: both bridge lemmas are proved in Rocq
(`canon_teq`, `unroll_receiver_unroll_eq`), and neither adds a premise or an axiom. The Rocq files
are not in `proofs/Assumptions.v`; `Print Assumptions` on each reports "Closed under the global context".

### What the proof changed in the executable code

- `Denv` stores its sorts and row kinds as lists, newest entry first in lookup, where it used two
  `BTreeMap`s. `RKind.lacks` is a `Vec<Label>` where it was a `BTreeSet`. Lookups return what the
  maps returned.
- The typing context scans for a name where it kept a `HashMap` index; contexts are as deep as the
  program's binders.
- `Typ` and `Row` implement `Clone` by hand (an `Arc` clone per child, as the derive did); Verus has
  no specification for the derived `Clone` or `PartialEq` of a recursive type. Only the host schemes
  reach the verifier as trees.
- `rm` in `env/` builds certificates and is not verified; the verifier uses `Table::rm`, whose
  postcondition equals `rmf`. `rlacks_d` ensures equality with the specification, since normal
  forms branch on it.
- Field walks (`infer_fields_from`) recurse over the field index in place of `Iterator::zip`, and
  `Letrec` binds `p` and `q` with `enter`/`leave` in place of the `binder` closure. The shape checks
  (`fn_group_from`, `no_methods_from`, `labels_distinct_from`) are recursions over the field list
  that each ensure the specification's predicate. `infer_node` hands the record rules to
  `infer_records`, so neither function carries every rule's proof. No program is accepted or
  rejected differently.
- `Exp::closed_over` takes the list of host names instead of a closure.
- A program is as deep as it is long, so what follows its spine is a loop over a stack on the heap:
  the bodies of binders, callees and conversions in `infer` (whose invariant is `spine_ok`), the
  same spine in `closed_over`, and arrows and row entries in `Table::free` and in the substitution
  down an arrow's results (`ap_arrows`). Other positions recurse.
- A depth counter that would pass `u32::MAX` rejects instead of wrapping.
- `spine`, `slot_ty` and `tag_payload` are inside `verus!`, each ensuring the specification's
  function. `tag_payload` labels slots by position in a `u32`, so it requires the tag to have at most
  `u32::MAX` slots (`tag_fits`); `V_Con` and each arm reject a tag with more (`tag_fits_chk`), which
  no program reaches. `arms_wf` became `arms_wf_from`, which ensures the specification's `arms_wf` and
  compares tags pairwise. `varms` recurses over the arm index (`infer_arms_from`) where it iterated
  with `zip` and the `binder` closure, which is gone: each arm binds with `enter`/`leave`. An extra
  arm derivation is rejected where the walk ends, as an extra field derivation is. No program is
  accepted or rejected differently.
- `open_typ`, `open_row`, `gd`, `gdr` and `guarded` moved inside `verus!`, each ensuring the
  specification's function. `open_typ` returns `None` where a nested `mu` would take the index past
  `u32::MAX`, and `gd` rejects there; neither is reachable. `meth_receiver` is a loop over the fuel
  with `unroll_receiver` as its postcondition, and `row_tail_with` ensures the specification's.
  `V_Obj` walks the fields and the row together (`meths_from`) and also checks each row label equals
  its field's and the row ends empty, which the field walk already guarantees. No program is accepted
  or rejected differently.
