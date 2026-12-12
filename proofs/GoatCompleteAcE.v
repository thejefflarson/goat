(* Completeness of algorithm W, stage 7.8bq (sixth part of slice S4): the absent-clash arm
   of [unify_rD] (docs/design/phase7-proof-plan.md, 7.8bo's design read and 7.8bp).

   The arm is the branch after a rewrite whose front presence the derivation reads [Bool]:
   the presence call succeeds, the field call fails, [absent_clash] returns [Some p'], and
   the rests are unified after [bool_sub [p']] and [nfR].

   [ac_armF] covers a rewrite that found the label in the second row, the case
   [rw_found_or_fresh] separates from a rewrite onto a fresh tail.  [absent_clash] records the
   lack on both rests' tails before it tests them, so the rest call runs in that environment:
   the arm's package is the two recorded lacks ([lack_pkg]), then the presence call,
   [bool_sub] and the rest call, each a [PkgF] step.  The fresh-tail case, where the
   recorded lack is what lets [absent_clash] succeed, is a separate arm.

   [ac_armF] is the arm given the branch is taken; [ac_dispatch] shows it is taken under
   (H4) and [head_clash] of the two values.

   [clash_of_head_clash]: a failed field call between two types whose images under any
   substitution are in [head_clash] (different scalar heads) is a [clash] in W's sense.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatCompleteMeasure.
Require Import Goat.GoatCompletePeel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteArmAD.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteRwF.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteArm2E.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatLoopsLeaf.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteProgress.
Require Import Stdlib.micromega.Lia.

(* ---- the rewrite that [absent_clash] can follow ---- *)

Lemma rw_found_or_fresh : forall l av D R n P' T' R' s0 D0 n1 s,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> is_abs P' = false ->
  (forall q, sR s q = row_Var q) ->
  (s0 = sid /\ D0 = D /\ n1 = n /\ raw l R <> nil /\ S (rlen R') = rlen R) \/
  rlacksD D0 l (apR s R') = false.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 s Er Ha Hs; cbn [rewrite_row] in Er.
  - injection Er as <- _ _ _ _ _. discriminate Ha.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate Er | ].
    destruct (rk_lacks (drk D r) l) eqn:Ek; injection Er as <- <- <- <- <- <-; [ discriminate Ha | ].
    right. change (apR s (row_Var (ea (n + 2)))) with (sR s (ea (n + 2))). rewrite Hs.
    cbn [rlacksD rupd drk]. destruct (Atom.eq_dec (ea (n + 2)) (ea (n + 2))) as [_|C]; [ exact Ek | contradiction ].
  - destruct (Nat.eqb l l') eqn:El.
    + injection Er as <- <- <- <- <- <-. left. cbn [raw rlen]. rewrite El. repeat split. discriminate.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- <- <- <- <-.
      destruct (IH n P0 T0 R3 s1 D1 n2 s E1 Ha Hs) as [(-> & -> & -> & Hr & Hn) | Hl].
      * left. cbn [raw rlen]. rewrite El. repeat split; [ exact Hr | lia ].
      * right. rewrite apR_Ext. cbn [rlacksD]. rewrite El, Hl. reflexivity.
  - destruct (Nat.eqb l l') eqn:El.
    + injection Er as <- <- <- <- <- <-. left. cbn [raw rlen]. rewrite El. repeat split. discriminate.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- <- <- <- <-.
      destruct (IH n P0 T0 R3 s1 D1 n2 s E1 Ha Hs) as [(-> & -> & -> & Hr & Hn) | Hl].
      * left. cbn [raw rlen]. rewrite El. repeat split; [ exact Hr | lia ].
      * right. rewrite apR_Maybe. cbn [rlacksD]. rewrite El. exact Hl.
Qed.

(* Two presence variables always unify, and the environment does not change. *)
Lemma unify_vv : forall f D p q n sp D1 n2,
  unify_tD f D (typ_Var p) (typ_Var q) n = Some (sp, D1, n2) -> D1 = D.
Proof.
  intros [|f] D p q n sp D1 n2 H; [ discriminate H | ]. cbn [unify_tD] in H.
  destruct (Atom.eq_dec p q); [ injection H as _ <- _; reflexivity | ].
  destruct (finer_b (D q) (D p)); [ injection H as _ <- _; reflexivity | ].
  destruct (finer_b (D p) (D q)); injection H as _ <- _; reflexivity.
Qed.

Lemma unify_vv_some : forall f D p q n, exists sp n2,
  unify_tD (S f) D (typ_Var p) (typ_Var q) n = Some (sp, D, n2).
Proof.
  intros f D p q n. cbn [unify_tD].
  destruct (Atom.eq_dec p q); [ eexists; eexists; reflexivity | ].
  destruct (finer_b (D q) (D p)); [ eexists; eexists; reflexivity | ].
  destruct (finer_b (D p) (D q)); eexists; eexists; reflexivity.
Qed.

Lemma unify_vv_n : forall f D p q n sp D1 n2,
  unify_tD f D (typ_Var p) (typ_Var q) n = Some (sp, D1, n2) -> n2 = n.
Proof.
  intros [|f] D p q n sp D1 n2 H; [ discriminate H | ]. cbn [unify_tD] in H.
  destruct (Atom.eq_dec p q); [ injection H as _ _ <-; reflexivity | ].
  destruct (finer_b (D q) (D p)); [ injection H as _ _ <-; reflexivity | ].
  destruct (finer_b (D p) (D q)); injection H as _ _ <-; reflexivity.
Qed.

(* Two presence variables unify by their sorts alone, so an environment with the same sorts
   gives the same answer. *)
Lemma unify_vv_env : forall f D D' p q n sp D1 n2, (forall a, dsort D' a = dsort D a) ->
  unify_tD f D (typ_Var p) (typ_Var q) n = Some (sp, D1, n2) ->
  unify_tD f D' (typ_Var p) (typ_Var q) n = Some (sp, D', n2).
Proof.
  intros [|f] D D' p q n sp D1 n2 Hs H; [ discriminate H | ]. cbn [unify_tD] in H |- *.
  rewrite !Hs.
  destruct (Atom.eq_dec p q); [ injection H as <- _ <-; reflexivity | ].
  destruct (finer_b (D q) (D p)); [ injection H as <- _ <-; reflexivity | ].
  destruct (finer_b (D p) (D q)); injection H as <- _ <-; reflexivity.
Qed.

(* ---- the clash a failed field call is ---- *)

Definition scalar_of (T : typ) : Prop :=
  T = typ_Int \/ T = typ_Float \/ T = typ_Bool \/ T = typ_Unit \/ T = typ_String.

Ltac sc := repeat (first [ left; reflexivity | right ]); try reflexivity.

Lemma head_clash_scalars : forall A B, head_clash A B ->
  scalar_of A /\ scalar_of B /\ head_code A <> head_code B.
Proof.
  intros A B H. unfold head_clash in H. unfold scalar_of.
  destruct A; cbn [thead] in H; try contradiction; destruct B; cbn [thead] in H; try contradiction;
    destruct H as (H3 & _); cbn [head_code];
    (split; [ sc | split; [ sc | intros C; apply H3; inversion C; reflexivity ] ]).
Qed.

(* A type whose image is a scalar is that scalar or a variable. *)
Lemma img_scalar : forall DT S F V, teqD DT (apT S F) V -> scalar_of V ->
  F = V \/ exists a, F = typ_Var a.
Proof.
  intros DT S F V H Hv. apply teqD_sym in H.
  assert (E : apT S F = V).
  { unfold scalar_of in Hv.
    destruct Hv as [->|[->|[->|[->| ->]]]];
      [ exact (teqD_Int_inv _ _ H) | exact (teqD_Float_inv _ _ H) | exact (teqD_Bool_inv _ _ H)
      | exact (teqD_Unit_inv _ _ H) | exact (teqD_String_inv _ _ H) ]. }
  destruct F; try (right; eexists; reflexivity); left;
    unfold scalar_of in Hv; destruct Hv as [->|[->|[->|[->| ->]]]];
    unfold apT in E; cbn [ap_typ] in E; try discriminate E; reflexivity.
Qed.

(* So the normal form keeps it. *)
Lemma nfT_img_scalar : forall DT D S F V, teqD DT (apT S F) V -> scalar_of V -> nfT D F = F.
Proof.
  intros DT D S F V H Hv. destruct (img_scalar DT S F V H Hv) as [-> | (a & ->)]; [ | reflexivity ].
  destruct Hv as [->|[->|[->|[->| ->]]]]; reflexivity.
Qed.

Lemma occT_scalar : forall a X, scalar_of X -> occT a X = false.
Proof.
  intros a X Hx. unfold scalar_of in Hx.
  destruct Hx as [->|[->|[->|[->| ->]]]]; unfold occT; cbn [ftv_typ lcb];
    rewrite AtomSetFacts.empty_b; reflexivity.
Qed.

(* Binding a variable to a scalar fails only when its sort refuses the scalar. *)
Lemma bind_scalar_none : forall D a X n, scalar_of X -> bind_propD D a X n = None ->
  sat_b D (D a) X = false.
Proof.
  intros D a X n Hx H. unfold bind_propD, bind_prop, bind_prop0 in H.
  unfold scalar_of in Hx.
  destruct Hx as [->|[->|[->|[->| ->]]]]; cbn [ftv_live frv_live] in H; rewrite elements_empty in H;
    cbn [push_sort push_sort_r apT ap_typ] in H;
    unfold occT in H; cbn [ftv_typ lcb] in H; rewrite !AtomSetFacts.empty_b in H; cbn [orb negb] in H;
    (destruct (sat_b D (D a) _) eqn:Es; [ discriminate H | reflexivity ]).
Qed.

Lemma clash_of_head_clash : forall DT f D S F1 F2 V1 V2 n,
  teqD DT (apT S F1) V1 -> teqD DT (apT S F2) V2 -> head_clash V1 V2 ->
  unify_tD (Datatypes.S f) D F1 F2 n = None -> clash D F1 F2 = true.
Proof.
  intros DT f D S F1 F2 V1 V2 n H1 H2 Hc Hu.
  destruct (head_clash_scalars V1 V2 Hc) as (Hv1 & Hv2 & Hne).
  destruct (img_scalar DT S F1 V1 H1 Hv1) as [-> | (a & ->)];
    destruct (img_scalar DT S F2 V2 H2 Hv2) as [-> | (b & ->)].
  - unfold scalar_of in Hv1, Hv2.
    destruct Hv1 as [->|[->|[->|[->| ->]]]]; destruct Hv2 as [->|[->|[->|[->| ->]]]];
      cbn in Hne |- *; try reflexivity; exfalso; exact (Hne eq_refl).
  - assert (Hb : bind_propD D b V1 n = None).
    { unfold scalar_of in Hv1. destruct Hv1 as [->|[->|[->|[->| ->]]]]; exact Hu. }
    pose proof (bind_scalar_none D b V1 n Hv1 Hb) as Es.
    unfold scalar_of in Hv1. destruct Hv1 as [->|[->|[->|[->| ->]]]]; cbn [clash is_scalar_typ];
      rewrite Es; reflexivity.
  - assert (Ha : bind_propD D a V2 n = None).
    { unfold scalar_of in Hv2. destruct Hv2 as [->|[->|[->|[->| ->]]]]; exact Hu. }
    pose proof (bind_scalar_none D a V2 n Hv2 Ha) as Es.
    unfold scalar_of in Hv2. destruct Hv2 as [->|[->|[->|[->| ->]]]]; cbn [clash is_scalar_typ];
      rewrite Es; reflexivity.
  - destruct (unify_vv_some f D a b n) as (sp & n2 & E). rewrite E in Hu. discriminate Hu.
Qed.

Lemma rlen_apR_fix : forall s R, (forall q, sR s q = row_Var q) -> rlen (apR s R) = rlen R.
Proof.
  intros s R Hs. induction R as [ | q | l0 T R IH | l0 P T R IH ]; try reflexivity.
  - change (apR s (row_Var q)) with (sR s q). rewrite Hs. reflexivity.
  - rewrite apR_Ext. cbn [rlen]. rewrite IH. reflexivity.
  - rewrite apR_Maybe. cbn [rlen]. rewrite IH. reflexivity.
Qed.

Lemma rlen_apR_tl : forall s R, (forall t, row_tail R = Some t -> exists q, sR s t = row_Var q) ->
  rlen (apR s R) = rlen R.
Proof.
  intros s R. induction R as [ | q | l0 T R IH | l0 P T R IH ]; intros Hs; try reflexivity.
  - destruct (Hs q eq_refl) as (q' & E). change (apR s (row_Var q)) with (sR s q). rewrite E. reflexivity.
  - rewrite apR_Ext. cbn [rlen]. rewrite IH; [ reflexivity | exact Hs ].
  - rewrite apR_Maybe. cbn [rlen]. rewrite IH; [ reflexivity | exact Hs ].
Qed.

Lemma rewrite_row_rlen_le : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> rlen R' <= rlen R.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 Er; cbn [rewrite_row] in Er.
  - injection Er as _ _ <- _ _ _. cbn [rlen]. lia.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate Er | ].
    destruct (rk_lacks (drk D r) l); injection Er as _ _ <- _ _ _; cbn [rlen]; lia.
  - destruct (Nat.eqb l l').
    + injection Er as _ _ <- _ _ _. cbn [rlen]. lia.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as _ _ <- _ _ _. cbn [rlen]. specialize (IH _ _ _ _ _ _ _ E1). lia.
  - destruct (Nat.eqb l l').
    + injection Er as _ _ <- _ _ _. cbn [rlen]. lia.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as _ _ <- _ _ _. cbn [rlen]. specialize (IH _ _ _ _ _ _ _ E1). lia.
Qed.

Lemma unify_rD_ac : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ps D1' s2 D3 n4,
  row_head R1 = Some (l, P, T, R1') -> is_abs P = false -> (forall r, R1 <> row_Var r) -> (forall s, R2 <> row_Var s) ->
  rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1) ->
  unify_tD f D0 (apT s0 P) P' n1 = Some (sp, D1, n2) ->
  absent_clash D1 n2 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T') (apR sp (apR s0 R1')) (apR sp R2') = Some (ps, D1') ->
  unify_rD f D1' (nfR D1' (apR (bool_sub ps) (apR sp (apR s0 R1'))))
    (nfR D1' (apR (bool_sub ps) (apR sp R2'))) n2 = Some (s2, D3, n4) ->
  unify_rD (S f) D R1 R2 n = Some (scomp s2 (scomp (bool_sub ps) (scomp sp s0)), D3, n4).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ps D1' s2 D3 n4 Hh HaP Hn1 Hn2 E E1 Eac E3.
  pose proof (absent_clash_tD_none_nf _ _ _ _ _ _ _ _ _ Eac f n2) as E2.
  destruct R1 as [ | r | l0 T0 R0 | l0 P0 T0 R0 ]; try (exfalso; exact (Hn1 r eq_refl));
    simpl in Hh; try discriminate; inversion Hh; subst;
    destruct R2 as [ | s | l2 T2 R2'' | l2 P2 T2 R2'' ]; try (exfalso; exact (Hn2 s eq_refl));
    cbn [unify_rD row_head absent_front]; try rewrite HaP; rewrite E; cbn iota beta; rewrite E1; cbn iota beta;
    rewrite E2; cbn iota beta; rewrite Eac; cbn iota beta; rewrite E3; reflexivity.
Qed.

(* The rest of a found entry the derivation reads absent lacks its label. *)
Lemma rw_found_lacks : forall l av D R n P' T' R' s0 D0 n1 Sg,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> raw l R <> nil -> ldR D Sg R ->
  is_abs (apT Sg P') = true -> rlacksD D l R' = true.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 Sg Er Hr LR Ha; cbn [rewrite_row] in Er.
  - exfalso. exact (Hr eq_refl).
  - exfalso. exact (Hr eq_refl).
  - cbn [raw] in Hr. destruct LR as [_ LR]. destruct (Nat.eqb l l') eqn:El.
    + injection Er as <- _ _ _ _ _. discriminate Ha.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- <- <- <- <-. cbn [rlacksD]. rewrite El.
      exact (IH n P0 T0 R3 s1 D1 n2 Sg E1 Hr LR Ha).
  - cbn [raw] in Hr. destruct LR as (Hl & _ & LR). destruct (Nat.eqb l l') eqn:El.
    + injection Er as <- <- <- <- <- <-. apply Nat.eqb_eq in El. subst l'. exact (Hl Ha).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- <- <- <- <-. cbn [rlacksD]. rewrite El.
      exact (IH n P0 T0 R3 s1 D1 n2 Sg E1 Hr LR Ha).
Qed.

(* The presence of a found entry is the presence on the second row's spine. *)
Lemma found_nobool : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> raw l R <> nil -> SpineNoBool R ->
  is_abs P' = false.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 Er Hr Hsn; cbn [rewrite_row] in Er.
  - exfalso. exact (Hr eq_refl).
  - exfalso. exact (Hr eq_refl).
  - cbn [raw] in Hr. cbn [SpineNoBool] in Hsn. destruct (Nat.eqb l l') eqn:El.
    + injection Er as <- _ _ _ _ _. reflexivity.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- _ _ _ _ _. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr Hsn).
  - cbn [raw] in Hr. cbn [SpineNoBool] in Hsn. destruct (Nat.eqb l l') eqn:El.
    + injection Er as <- _ _ _ _ _. exact (proj1 Hsn).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- _ _ _ _ _. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr (proj2 Hsn)).
Qed.

(* A found entry the derivation reads absent has a variable presence when the second row
   has no [Bool] entry on its spine: the field-succeeds arm needs it, since a [Bool] found
   entry would make [absent_clash] refuse a failed field call. *)
Lemma found_var : forall l av D R n P' T' R' s0 D0 n1 Sg,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> raw l R <> nil -> SpineNoBool R ->
  apT Sg P' = typ_Bool -> exists q, P' = typ_Var q /\ sT Sg q = typ_Bool.
Proof.
  intros l av D R n P' T' R' s0 D0 n1 Sg Er Hr Hsn H.
  pose proof (found_nobool l av D R n P' T' R' s0 D0 n1 Er Hr Hsn) as Hb.
  destruct P'; try (unfold apT in H; cbn [ap_typ] in H; discriminate H);
    first [ discriminate Hb | exists a; split; [ reflexivity | exact H ] ].
Qed.

Section Arm.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* The entry the rewrite found for an absent front is absent too, and the rests agree. *)
Lemma found_abs : forall (D : denv) Sg R1 R2 l P T R1' n P' T' R2',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Bool ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 -> sat DT k_Eq (apT Sg T) ->
  raw l R2 <> nil -> rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', sid, D, n) ->
  apT Sg P' = typ_Bool /\ reqD DT (apR Sg R1') (apR Sg R2').
Proof.
  intros D Sg R1 R2 l P T R1' n P' T' R2' Hd Hs Hkr Hh HPb Hreq HR2 AR2 PR2 HsatT Hraw Er.
  assert (HSide : SideOk Sg R1 R2).
  { intros l0 P0 T0 R0 Hh0 _ Hnil. rewrite Hh in Hh0. injection Hh0 as <- _ _ _.
    exact (False_ind _ (Hraw Hnil)). }
  destruct (pkg_rewriteAD DT D Sg R1 R2 l P T R1' n Hd Hs Hkr Hh HPb Hreq HR2 AR2 PR2 HSide HsatT)
    as (P2 & T2 & R2x & s0x & D0x & n1x & S2 & Erx & Hpk & Hc & HP2 & AP2 & _ & _ & _ & HR2x & AR2x & _ & HRR & _).
  rewrite Er in Erx. injection Erx as <- <- <- <- <- <-.
  split.
  - pose proof (pkg_facD_T DT Sg n sid D n S2 P' Hpk HP2 AP2) as A. rewrite apT_id in A.
    assert (HS2 : apT S2 P' = typ_Bool).
    { destruct Hc as [[H1 _]|H1]; [ exact (teq_Bool_inv _ (teq_sym _ _ H1)) | exact (is_abs_is_Bool _ H1) ]. }
    rewrite HS2 in A. exact (teqD_Bool_inv _ _ (teqD_sym _ _ _ A)).
  - pose proof (pkg_facD_R DT Sg n sid D n S2 R2' Hpk HR2x AR2x) as A. rewrite apR_id in A.
    apply reqD_sym. eapply reqD_trans; [ exact A | exact HRR ].
Qed.

(* The absent-clash arm after a rewrite that found the label, given W's presence call and
   [absent_clash]'s answer.  The derivation reads the front's presence [Bool]; the step is
   the recorded lacks, the presence call, the absence decision and the rest call, and the
   rest call is below the measure because the rewrite found the label. *)
Lemma ac_armF : forall v m k, URFLS DT E Sd Sr v m k ->
  forall (D : denv) Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p' D1' ht hr PA GR,
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_rowD l (side_av (row_Maybe l (typ_Var p) T R1')) D R1' R2 n = Some (P', T', R2', s0, D0, n1) ->
  (s0 = sid /\ n1 = n /\ raw l R2 <> nil /\ S (rlen R2') = rlen R2) ->
  Stable (fun f => unify_tD f D0 (apT s0 (typ_Var p)) P' n1 = Some (sp, D1, n2)) ->
  absent_clash D1 n2 l (apT sp (apT s0 (typ_Var p))) (apT sp (apT s0 T)) (apT sp T')
    (apR sp (apR s0 R1')) (apR sp R2') = Some (p' :: nil, D1') ->
  rsz (apR Sg (row_Maybe l (typ_Var p) T R1')) <= m -> rlen (row_Maybe l (typ_Var p) T R1') + rlen R2 <= k ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l (typ_Var p) T R1') -> prf R2 -> atR n (row_Maybe l (typ_Var p) T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l (typ_Var p) T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l (typ_Var p) T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  EvR (row_Maybe l (typ_Var p) T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l (typ_Var p) T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l (typ_Var p) T R1') R2 ->
  exists s D' n' S2 ht' hr' PA',
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros v m k IH D Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p' D1' ht hr PA GR Hn2 HPb Er Hfound EP Eac Hm Hk Hv
    Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r, R1 <> row_Var r) by (intros r C; discriminate C).
  pose proof (absent_clash_var _ _ _ _ _ _ _ _ _ _ Eac) as Ep'.
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ Eac) as (_ & ED1' & Hl1 & Hl2).
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (Hs0 & EvP' & EvT' & EvR2' & _ & Gu).
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ Er) as (D0r & Err & ED0).
  destruct (rw_shapeA DT l (side_av R1) R2 D n P' T' R2' s0 D0r n1 (proj1 Hs) Err) as (_ & _ & _ & Hsh).
  assert (Hs0p : apT s0 (typ_Var p) = typ_Var p).
  { destruct Hsh as [-> | [(r & _ & _ & _ & _ & ->) | (r & _ & _ & _ & _ & ->)]]; reflexivity. }
  rewrite Hs0p in EP, Ep', Eac.
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  pose proof (Good_DOk _ _ _ _ _ (GoodU_Good _ _ _ _ _ Hd Gu)) as Hd0.
  destruct EP as (f0 & EP). pose proof (EP (S f0) (le_S _ _ (le_n _))) as EP1.
  destruct (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP') as (_ & Hteq & _).
  rewrite Ep' in Hteq. pose proof (teqD_Var_inv _ _ _ Hteq) as HP'.
  assert (Eq : exists q, P' = typ_Var q).
  { destruct P'; try (unfold apT in HP'; cbn [ap_typ] in HP'; discriminate HP'). eexists; reflexivity. }
  destruct Eq as (q & ->).
  assert (Hnf : forall q0, typ_Var q = typ_Var q0 -> sT sp q0 <> typ_Float).
  { intros q0 Eq0 Hf. injection Eq0 as <-. change (apT sp (typ_Var q) = typ_Var p') in HP'.
    change (sT sp q = typ_Var p') in HP'. rewrite Hf in HP'. discriminate HP'. }
  pose proof (pres_call_shape _ _ _ _ _ _ _ _ EP1 (or_intror (ex_intro _ p eq_refl))
                (or_intror (ex_intro _ q eq_refl)) Hnf) as Sh.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EP1) as ED1. subst D1.
  destruct Hfound as (-> & -> & Hraw & Hlen).
  assert (ED0r : D0r = D).
  { destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Err) as (_ & _ & Cs).
    destruct Cs as [(_ & -> & _)|[(_ & _ & En & _)|[(r & _ & _ & _ & _ & _ & _ & _ & En)|(r & _ & _ & _ & _ & _ & _ & En)]]];
      [ reflexivity | exfalso; clear -En; lia | exfalso; clear -En; lia | exfalso; clear -En; lia ]. }
  subst D0r.
  pose proof (unify_vv_n _ _ _ _ _ _ _ _ EP1) as En2. rewrite En2 in ED1'.
  rewrite apR_id in ED1'. unfold lack_both in ED1'.
  (* the rewrite found the label *)
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  destruct HR1 as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; rewrite HPb'; reflexivity).
  destruct (found_abs D Sg R1 R2 l (typ_Var p) T R1' n (typ_Var q) T' R2' Hd Hs Hkr Hh HPb' Hreq HR2 AR2 PR2 HsatT Hraw Err)
    as (HqB & HE).
  change (sT Sg q = typ_Bool) in HqB.
  (* the lacks the absence decision records *)
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  assert (Habq : is_abs (apT Sg (typ_Var q)) = true) by (change (is_abs (sT Sg q) = true); rewrite HqB; reflexivity).
  (* the rewrite records that [R2'] lacks [l], since [R1'] does *)
  pose proof (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Err Hraw LR2 Habq) as LkR2.
  assert (ED0' : D0 = lack_tail D n l R2')
    by (rewrite ED0; unfold lack_rest; rewrite apR_id, (Lab Habp); reflexivity).
  clear ED0. subst D0.
  assert (Lk0 : rlacksD DT l (apR Sg R2') = true)
    by exact (rlacksD_ap D DT (sT Sg) (sR Sg) l R2' (proj2 Hkr) LkR2).
  pose proof (lack_pkg DT D Sg n l R2' Hd Hs Hkr Lk0) as LP0.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP0) as (Hdz & Hsz0 & Hkz).
  pose proof (GoodU_Good _ _ _ _ _ Hd0 (proj2 (proj2 (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP')))) as Gsp.
  assert (Lk1 : rlacksD DT l (apR Sg (apR sp R1')) = true)
    by exact (rlacksD_ap _ DT (sT Sg) (sR Sg) l _ (proj2 Hkz)
                (rlacksD_ap _ _ (sT sp) (sR sp) l R1' (Good_rkres _ _ _ _ _ Gsp) (lack_tail_mono D n l R2' l R1' (Lab Habp)))).
  assert (Lk2 : rlacksD DT l (apR Sg (apR sp R2')) = true)
    by exact (rlacksD_ap _ DT (sT Sg) (sR Sg) l _ (proj2 Hkz)
                (rlacksD_ap _ _ (sT sp) (sR sp) l R2' (Good_rkres _ _ _ _ _ Gsp) (lack_tail_mono D n l R2' l R2' LkR2))).
  pose proof (lack_pkg DT _ Sg n l (apR sp R1') Hdz Hsz0 Hkz Lk1) as LP1.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP1) as (Hda & Hsa & Hka).
  pose proof (lack_pkg DT _ Sg n l (apR sp R2') Hda Hsa Hka Lk2) as LP2.
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP0 (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP1 LP2)) as LP.
  set (Dl := lack_tail (lack_tail (lack_tail D n l R2') n l (apR sp R1')) n l (apR sp R2')) in *.
  subst D1'.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP) as (Hdl & Hsl & Hkl).
  assert (Hlk : forall r m0, rk_lacks (drk D r) m0 = true -> rk_lacks (drk Dl r) m0 = true)
    by (intros r m0 Hm0; exact (lack_tail_lacks _ n l _ r m0 (lack_tail_lacks _ n l _ r m0 (lack_tail_lacks D n l _ r m0 Hm0)))).
  assert (Hsort : forall a, dsort Dl a = dsort (lack_tail D n l R2') a)
    by (intros a; unfold Dl; rewrite !lack_tail_dsort; reflexivity).
  assert (LdL : forall R, ldR D Sg R -> ldR Dl Sg R)
    by (intros R HR; exact (ldR_lack_mono _ n l _ Sg R (ldR_lack_mono _ n l _ Sg R (ldR_lack_mono D n l _ Sg R HR)))).
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D Dl Sg Hlk) _ _ H1) as H1l.
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D Dl Sg Hlk) _ _ H2) as H2l.
  destruct (rw_factsD DT l (side_av R1) Sg Sg sid D n n (PkgD_id DT Sg D n Hd (DsrtA_DrowW _ _ Hs) Hkr)
              R2 D (typ_Var q) T' R2' (proj1 Hs) Err HR2 AR2 PR2)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  pose proof (PkgF_id DT Sg D n Hd Hs Hkr) as K0.
  destruct (rw_ldafF DT l (side_av R1) D Sg Sg sid D n n K0 R2 (typ_Var q) T' R2' Err HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  (* the presence call *)
  destruct (pres_triv DT Dl Sg (typ_Var p) HP0 (or_intror HPb')) as (PsP & AfP & LdP).
  assert (HqB' : apT Sg (typ_Var q) = typ_Bool) by exact HqB.
  destruct (pres_triv DT Dl Sg (typ_Var q) F1 (or_intror HqB')) as (PsQ & AfQ & LdQ).
  assert (hA : teqD DT (sT Sg p) (sT Sg q)) by (rewrite HPb, HqB; apply teqD_refl).
  assert (Op : old n p) by (apply (proj1 AP); cbn [ftv_typ]; fsetdec).
  assert (Oq : old n q) by (apply (proj1 F2); cbn [ftv_typ]; fsetdec).
  destruct (vv_callF DT E Sd Sr Hub Dl Sg p q n Hdl Hsl Hkl Op Oq hA) as (sp1 & D1 & n2' & S3 & EA & KA & _).
  assert (Hdet : sp1 = sp /\ D1 = Dl /\ n2' = n2).
  { destruct EA as (f1 & EA). specialize (EA (Nat.max f1 f0) (Nat.le_max_l _ _)).
    specialize (EP (Nat.max f1 f0) (Nat.le_max_r _ _)).
    rewrite (unify_vv_env _ _ Dl _ _ _ _ _ _ Hsort EP) in EA.
    injection EA as -> -> ->. repeat split. }
  destruct Hdet as (-> & -> & ->).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ (PkgF_id DT Sg Dl n Hdl Hsl Hkl) KA) as K01.
  destruct (pkg_next_T DT Dl Sg n sp Dl n2 S3 (typ_Var p) KA HP0 AP PsP AfP LdP) as (_ & _ & _ & _ & _ & c6).
  rewrite HPb', Ep' in c6.
  assert (HS3 : sT S3 p' = typ_Bool) by exact (teqD_Bool_inv _ _ c6).
  (* the absence decision *)
  assert (Hps : forall x, In x (p' :: nil) -> sT S3 x = typ_Bool) by (intros x [<-|[]]; exact HS3).
  pose proof (PkgF_bs DT Dl S3 n2 (p' :: nil) Hd1 Hs1 Hk1 Hps) as BSF.
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 BSF) as K012.
  assert (Hevp : ev p') by (apply (ev_var_T p'); rewrite <- Ep'; exact (EvT_ap sp _ (proj1 (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP')) EvP)).
  assert (Hokb : OkS (bool_sub (p' :: nil)))
    by exact (OkS_comp _ _ OkS_id (OkS_sbT p' typ_Bool Hevp EvT_Bool I)).
  pose proof (proj1 (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP')) as Hsp.
  (* the rests *)
  destruct (pkg_next_R DT Dl Sg n sp Dl n2 S3 R1' KA HR1' AR1' PR1' FR1' (LdL _ LR1')) as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT Dl S3 n2 _ Dl n2 S3 _ BSF e1 e2 e3 e4 e5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT Dl Sg n sp Dl n2 S3 R2' KA F6 F7 F8 AfR2' (LdL _ LdR2')) as (e1' & e2' & e3' & e4' & e5' & e6').
  destruct (pkg_next_R DT Dl S3 n2 _ Dl n2 S3 _ BSF e1' e2' e3' e4' e5') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR (bool_sub (p' :: nil)) (apR sp R1'))) by exact (EvR_ap _ _ Hokb (EvR_ap sp _ Hsp EvR1')).
  assert (EvR2c : EvR (apR (bool_sub (p' :: nil)) (apR sp R2'))) by exact (EvR_ap _ _ Hokb (EvR_ap sp _ Hsp EvR2')).
  assert (Hf1 : reqD DT (apR Sg R1') (apR S3 (apR (bool_sub (p' :: nil)) (apR sp R1')))).
  { eapply reqD_trans; [ exact e6 | exact g6 ]. }
  assert (HC : reqD DT (apR S3 (apR (bool_sub (p' :: nil)) (apR sp R1'))) (apR S3 (apR (bool_sub (p' :: nil)) (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ exact HE | ].
    eapply reqD_trans; [ exact e6' | exact g6' ]. }
  destruct (nf_pair DT Dl S3 n2 _ _ (proj2 Hk1) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2'' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  assert (Hnu : nuR (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R1'))) (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) <= v).
  { destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Err) as (W1 & W2 & Cs). rewrite apR_id in W1, W2.
    assert (Wq : ftv_typ (typ_Var q) [<=] ftv_row R2).
    { destruct Cs as [(_ & _ & _ & W3 & _)|[(_ & _ & En & _)|[(r & _ & _ & _ & _ & _ & _ & _ & En)|(r & _ & _ & _ & _ & _ & _ & En)]]];
        [ exact W3 | exfalso; clear -En; lia | exfalso; clear -En; lia | exfalso; clear -En; lia ]. }
    pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OA. pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
    assert (Psp : Prog n n2 sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
    { apply (unify_atoms_progress (S f0) _ (typ_Var p) (typ_Var q) n sp _ n2 EP1 Hd0 EvP EvP' AP F2); [ | | exact OA | exact OQ ].
      - intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; apply AtomSetFacts.union_iff;
          [ left; unfold R1; cbn [ftv_row ftv_typ] in Hy |- *; clear -Hy; fsetdec | right; apply Wq; exact Hy ].
      - intros y Hy; cbn [frv_typ] in Hy; clear -Hy; fsetdec. }
    destruct (OldS_img _ _ _ _ _ (proj1 Psp)) as (OI1 & OI2).
    assert (Pb : Prog n2 n2 (bool_sub (p' :: nil)) (imgT sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                   (imgR sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
    { apply Prog_bs; [ | exact OI1 | exact OI2 ]. intros x [<-|[]]. apply (proj2 (imgT_iff _ _ _ _)). left. exists p. split.
      - apply AtomSetFacts.union_iff. left. unfold R1. cbn [ftv_row ftv_typ]. clear. fsetdec.
      - change (sT sp p) with (apT sp (typ_Var p)). rewrite Ep'. cbn [ftv_typ]. clear. fsetdec. }
    assert (Pc : Prog n n2 (scomp (bool_sub (p' :: nil)) sp) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
    { apply (Prog_chain _ _ _ _ _ _ _ _ _ Psp Pb); intros y Hy; exact Hy. }
    eapply Nat.le_trans; [ apply nuR_nf | ]. eapply Nat.le_trans; [ | exact Hv ].
    rewrite !apR_comp. apply (nuR_prog _ _ _ _ _ _ _ Pc); [ intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; apply AtomSetFacts.union_iff; [ left; unfold R1; cbn [ftv_row frv_row ftv_typ frv_typ]; clear -Hy; fsetdec | right; apply W1; exact Hy ] | intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; apply AtomSetFacts.union_iff; [ left; unfold R1; cbn [ftv_row frv_row ftv_typ frv_typ]; clear -Hy; fsetdec | right; apply W2; exact Hy ] ]. }
  (* the simulation of the rest call *)
  destruct (front_pres E DT Sd Sr ht hr Dl Sg Hub R1 l (typ_Var p) T R1' GR Hh eq_refl H1l) as (Gnb & Ghp).
  pose proof (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) as GPos.
  set (G := gpres GR l) in *.
  assert (H2' : hsimR E ht hr Dl DT Sd Sr Sg GR (apR sid (apR sid R2))) by (rewrite !apR_id; exact H2l).
  assert (O2' : PosR PA (apR sid (apR sid R2))) by (rewrite !apR_id; exact O2).
  assert (Has : is_abs (apT sid (typ_Var q)) = false) by (rewrite apT_id; reflexivity).
  destruct (hsim_rm E DT Sd Sr ht hr Dl Sg Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Err Has H2') as (_ & Fhp & _ & _).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid Err eq_refl O2') as (FPos & _ & _).
  rewrite apT_id in Fhp, FPos.
  assert (Pt1 : Ptw E DT Sd Sr Dl PA PA ht ht hr hr n Sg (scomp sp sid) Dl S3).
  { refine (Ptw_pres E DT Sd Sr Dl PA PA ht ht hr hr n Sg _ Dl n2 S3 sp (typ_Var p) (typ_Var q) G K01 _ Sh
              (fun _ _ => eq_refl) (fun _ _ => iff_refl _) _ _ _ _).
    - intros y _. reflexivity.
    - intros x _ Hn [Hx|Hx]; injection Hx as <-; [ exact (Hn GPos) | exact (Hn FPos) ].
    - intros y [Hy|Hy]; injection Hy as <-; cbn [hpres presok] in *.
      + exact (conj (proj1 Ghp) GPos).
      + exact (conj (proj1 Fhp) FPos).
    - intros [Hu|Hu]; discriminate Hu.
    - intros q0 _. change (sR (scomp sp sid) q0) with (apR sp (row_Var q0)).
      change (apR sp (row_Var q0)) with (sR sp q0). rewrite (proj1 Sh q0). split; [ | exact I ].
      cbn [hsimR]. intros k0 _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  assert (Hin : forall x, In x (p' :: nil) -> PA x).
  { intros x [<-|[]]. change (sT sp p = typ_Var p') in Ep'.
    destruct (proj1 (proj2 Sh) p) as [Ev | [_ [(z & Hz & Ev) | (_ & [Hu|Hu])]]].
    - rewrite Ev in Ep'. injection Ep' as <-. exact GPos.
    - rewrite Ev in Ep'. injection Ep' as <-. destruct Hz as [Hz|Hz]; injection Hz as <-; assumption.
    - discriminate Hu.
    - discriminate Hu. }
  pose proof (Ptw_bs E DT Sd Sr Dl PA ht hr n2 S3 (p' :: nil) Hin) as Pt2.
  destruct (front_sim E DT Sd Sr ht hr Dl Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1l O1)
    as (_ & _ & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [_ A1R].
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 BSF) as [_ A2R].
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp, apR_id in HRa, ORa.
  destruct (A2R _ _ HRa ORa e2) as [HRb ORb].
  destruct (A1R R2 _ H2l O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  assert (Haq : is_abs (apT sp (typ_Var q)) = false) by (rewrite HP'; reflexivity).
  destruct (hsim_rm E DT Sd Sr ht hr Dl S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Err Haq HB) as (_ & _ & _ & HR2s).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Err eq_refl OB) as (_ & _ & OR2s).
  destruct (A2R _ _ HR2s OR2s e2') as [HRb' ORb'].
  pose proof (proj2 (hsim_nf E ht hr Dl DT Sd Sr S3 Hub) _ _ HRb) as HRc.
  pose proof (proj2 (hsim_nf E ht hr Dl DT Sd Sr S3 Hub) _ _ HRb') as HRc'.
  destruct (IH Dl S3 (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R1'))) (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) n2
              ht hr PA (grest GR l))
    as (s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & EC & KC & Pt3).
  - exact Hnu.
  - assert (Hsz : rsz (apR S3 (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R1')))) = rsz (apR Sg R1')).
    { rewrite Hszn. symmetry. exact (reqD_rsz _ _ _ Hf1). }
    assert (HmR : rsz (apR Sg R1') <= m).
    { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
    pose proof (rlen_nfR_le Dl (apR (bool_sub (p' :: nil)) (apR sp R1'))) as A1.
    pose proof (rlen_nfR_le Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) as A2.
    rewrite rlen_apR_bs, (rlen_apR_fix sp _ (proj1 Sh)) in A1.
    rewrite rlen_apR_bs, (rlen_apR_fix sp _ (proj1 Sh)) in A2.
    subst R1. cbn [rlen] in Hk.
    destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ lia | lia ] | left; lia ].
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact (snb_nf Dl S3 _ g5').
  - exact n1'.
  - exact n2''.
  - exact n3'.
  - exact n4'.
  - exact n5'.
  - exact n6'.
  - exact n7'.
  - exact n8'.
  - exact n9'.
  - exact n10'.
  - exact n11'.
  - exact n12'.
  - exact hC.
  - exact (conj HRc (conj HRc' (conj (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb')))).
  - exists (scomp s2 (scomp (bool_sub (p' :: nil)) (scomp sp sid))), D3, n4, S5, ht3, hr3, PA3.
    refine (conj _ (conj _ _)).
    + eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EP) EC)) ].
      intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb).
      refine (unify_rD_ac f D R1 R2 n l (typ_Var p) T R1' (typ_Var q) T' R2' sid _ n sp _ n2 (p' :: nil) Dl s2 D3 n4
                Hh eq_refl Hn1 Hn2 Er _ _ _).
      * rewrite apT_id. exact Ha.
      * rewrite !apT_id, !apR_id. rewrite !apT_id, !apR_id in Eac. exact Eac.
      * rewrite apR_id. exact Hb.
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP K012) KC).
    + exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (Ptw_id E DT Sd Sr D Dl PA ht hr n Sg) LP
                  (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 BSF) K012)
               (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP K012) Pt3 KC).
Qed.

(* The rewrite onto a fresh tail and the presence call, as one step for the simulation,
   when the front is read absent: the map reads the fresh presence as the front's
   generator presence, the fresh field as its field, and the fresh tail as the rest of
   the old tail's generator row ([rewrite_ucF]'s fresh case, with [Bool] for [Unit]). *)
Lemma rw_presA_sim : forall (D : denv) Sg l p T R1' R2 n R2' s0 D0r Dl sp S3 p' r ht hr PA GR,
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n =
    Some (typ_Var (ea n), typ_Var (ea (S n)), R2', s0, D0r, n + 3) ->
  row_tail R2 = Some r ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  PkgF DT D Sg n (scomp sp s0) Dl (n + 3) S3 -> PShape (typ_Var p) (typ_Var (ea n)) sp ->
  apT sp (typ_Var (ea n)) = typ_Var p' -> sT S3 p' = typ_Bool -> sT Sg p = typ_Bool -> old n p ->
  hsimR E ht hr D DT Sd Sr Sg GR (row_Maybe l (typ_Var p) T R1') -> hsimR E ht hr D DT Sd Sr Sg GR R2 ->
  PosR PA (row_Maybe l (typ_Var p) T R1') ->
  exists ht' hr' PA', Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg (scomp sp s0) Dl S3 /\
    (forall z, sT sp p = typ_Var z -> PA' z).
Proof.
  intros D Sg l p T R1' R2 n R2' s0 D0r Dl sp S3 p' r ht hr PA GR Err Et Es0 K01 Sh HP' HS3 HPb Opn H1 H2 O1.
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  destruct (front_pres E DT Sd Sr ht hr D Sg Hub R1 l (typ_Var p) T R1' GR Hh eq_refl H1) as (Gnb & Ghp).
  pose proof (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) as GPos.
  set (G := gpres GR l) in *.
  assert (Hag : agree E GR (hr r) l).
  { destruct (rw_pre E DT Sd Sr ht hr D Sg _ _ _ _ _ _ _ _ _ _ _ Err eq_refl H2) as [E1|(r' & E1 & _ & _ & Ag)].
    - exfalso. pose proof (f_equal (fun s => sR s r) (eq_trans (eq_sym Es0) E1)) as C.
      cbn [sR sbR sid idr] in C. rewrite dec_same in C. discriminate C.
    - pose proof (f_equal (fun s => sR s r) (eq_trans (eq_sym Es0) E1)) as C.
      cbn [sR sbR] in C. rewrite dec_same in C. destruct (Atom.eq_dec r r') as [<-|_]; [ exact Ag | discriminate C ]. }
  destruct Hag as [Agp Agf].
  assert (N0 : ~ old n (ea n)) by (intros H; exact (H n (le_n _) eq_refl)).
  assert (N1 : ~ old n (ea (S n))) by (intros H; exact (H (S n) (le_S _ _ (le_n _)) eq_refl)).
  assert (N2 : ~ old n (ea (n + 2))) by (intros H; apply (H (n + 2)); [ lia | reflexivity ]).
  assert (N01 : ea (S n) <> ea n) by (intros C; apply ea_inj in C; lia).
  set (ht' := fun y => if Atom.eq_dec y (ea n) then G
                       else if Atom.eq_dec y (ea (S n)) then gfld GR l else ht y).
  set (hr' := fun q => if Atom.eq_dec q (ea (n + 2)) then grest (hr r) l else hr q).
  set (PA' := fun y => (PA y /\ old n y) \/ y = ea n).
  assert (Hht : forall y, old n y -> ht' y = ht y).
  { intros y Hy. unfold ht'. destruct (Atom.eq_dec y (ea n)) as [->|_]; [ contradiction | ].
    destruct (Atom.eq_dec y (ea (S n))) as [->|_]; [ contradiction | reflexivity ]. }
  assert (Hp0 : ht' (ea n) = G) by (unfold ht'; destruct (Atom.eq_dec (ea n) (ea n)); [ reflexivity | contradiction ]).
  assert (Ha0 : ht' (ea (S n)) = gfld GR l).
  { unfold ht'. destruct (Atom.eq_dec (ea (S n)) (ea n)) as [C|_]; [ contradiction | ].
    destruct (Atom.eq_dec (ea (S n)) (ea (S n))); [ reflexivity | contradiction ]. }
  assert (IG : forall y, InP (typ_Var p) (typ_Var (ea n)) y -> gsimT (ax_live E) G (ht' y) /\ PA' y).
  { intros y [Hy|Hy].
    - injection Hy as <-. cbn [hpres presok] in Ghp, GPos.
      rewrite (Hht p Opn). exact (conj (proj1 Ghp) (or_introl (conj GPos Opn))).
    - injection Hy as <-. rewrite Hp0. exact (conj (sT_refl _ _) (or_intror eq_refl)). }
  assert (Pt1 : Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg (scomp sp s0) Dl S3).
  { refine (Ptw_pres E DT Sd Sr D PA PA' ht ht' hr hr' n Sg _ Dl (n + 3) S3 sp (typ_Var p) (typ_Var (ea n)) G K01 _ Sh
              Hht _ _ IG _ _).
    - intros y _. change (sT (scomp sp s0) y) with (apT sp (sT s0 y)). rewrite Es0. reflexivity.
    - intros y Hy. unfold PA'. split; [ intros [[A _]|C]; [ exact A | subst; contradiction ] | ].
      intros A. left. exact (conj A Hy).
    - intros x Hx Hn [Hi|Hi]; injection Hi as <-; [ cbn [presok] in GPos; exact (Hn GPos) | contradiction ].
    - intros [Hu|Hu]; discriminate Hu.
    - intros q Hq. change (sR (scomp sp s0) q) with (apR sp (sR s0 q)). rewrite Es0. cbn [sR sbR].
      destruct (Atom.eq_dec q r) as [->|Hne].
      + rewrite apR_Maybe. change (apR sp (row_Var (ea (n + 2)))) with (sR sp (ea (n + 2))).
        rewrite (proj1 Sh (ea (n + 2))).
        assert (Ea0 : apT sp (typ_Var (ea (S n))) = typ_Var (ea (S n))).
        { change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))).
          destruct (proj1 (proj2 Sh) (ea (S n))) as [Ev | [[Hi|Hi] _]]; [ exact Ev | | ].
          - injection Hi as C. exfalso. apply N1. rewrite <- C. exact Opn.
          - injection Hi as C. exact (False_ind _ (N01 (eq_sym C))). }
        rewrite Ea0. split; [ cbn [hsimR]; split | ].
        * intros Hab. refine (conj _ (conj _ _)).
          -- intros Hb. exact (Gnb (sT_trans _ _ _ _ Agp Hb)).
          -- change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in Hab |- *.
             pose proof (Agf Gnb) as Fg.
             cbn [hpres] in Ghp. destruct Ghp as [Gp (pi & phi & nu & Hin & Hl & Hphi & Hdv)].
             assert (Ez : exists z, sT sp (ea n) = typ_Var z /\ gsimT (ax_live E) G (ht' z)).
             { destruct (proj1 (proj2 Sh) (ea n)) as [Ev | [_ [(z & Hz & Ev) | (Eu & Hu)]]].
               - exists (ea n). rewrite Hp0. exact (conj Ev (sT_refl _ _)).
               - exists z. exact (conj Ev (proj1 (IG z Hz))).
               - destruct Hu as [Hu|Hu]; discriminate Hu. }
             destruct Ez as (z & Ev & Gz). rewrite Ev. cbn [hpres].
             refine (conj (sT_trans _ _ _ _ (sT_sym _ _ _ Agp) Gz) _).
             exists pi, phi, nu. refine (conj Hin (conj Hl (conj _ _))).
             { exact (sT_trans _ _ _ _ (sT_sym _ _ _ Fg) Hphi). }
             change (sT sp (ea n)) with (apT sp (typ_Var (ea n))) in Ev. rewrite HP' in Ev. injection Ev as <-. rewrite HS3. rewrite HPb in Hdv. exact Hdv.
          -- cbn [hsim]. rewrite Ha0. exact (sT_sym _ _ _ (Agf Gnb)).
        * intros k0 _. unfold hr'. destruct (Atom.eq_dec (ea (n + 2)) (ea (n + 2))) as [_|C]; [ | contradiction ].
          exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
        * unfold PosR. cbn [rok]. refine (conj _ (conj _ I)).
          -- change (apT sp (typ_Var (ea n))) with (sT sp (ea n)).
             destruct (proj1 (proj2 Sh) (ea n)) as [Ev | [_ [(z & Hz & Ev) | (Ev & _)]]]; rewrite Ev.
             ++ right. reflexivity.
             ++ exact (proj2 (IG z Hz)).
             ++ exact I.
          -- intros [[_ C]|C]; [ exact (N1 C) | exact (N01 C) ].
      + change (apR sp (row_Var q)) with (sR sp q). rewrite (proj1 Sh q). split; [ | exact I ].
        cbn [hsimR]. intros k0 _. unfold hr'.
        destruct (Atom.eq_dec q (ea (n + 2))) as [->|_]; [ contradiction | ].
        exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  exists ht', hr', PA'. refine (conj Pt1 _).
  intros z Ep. destruct (proj1 (proj2 Sh) p) as [Ev | [_ [(z' & Hz & Ev) | (_ & [Hu|Hu])]]].
  - rewrite Ev in Ep. injection Ep as <-. exact (or_introl (conj GPos Opn)).
  - rewrite Ev in Ep. injection Ep as <-. exact (proj2 (IG z' Hz)).
  - discriminate Hu.
  - discriminate Hu.
Qed.

(* The absent-clash arm after a rewrite onto a fresh tail: the second row has no entry for
   the label, so the rewrite binds its tail [r] to [{l^a: b | c}].  The step is the rewrite
   with its recorded lack ([pkg_rewriteAF]), the presence call, the lacks [absent_clash]
   records, the absence decision and the rest call.  The rest call is below the measure:
   its atoms do not grow ([atoms_AN]), [rsz] stays (the front is absent) and the rows lose
   the front entry. *)
Lemma ac_armN : forall v m k, URFLS DT E Sd Sr v m k ->
  forall (D : denv) Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p' D1' r ht hr PA GR,
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_rowD l (side_av (row_Maybe l (typ_Var p) T R1')) D R1' R2 n = Some (P', T', R2', s0, D0, n1) ->
  row_tail R2 = Some r -> r `notin` side_av (row_Maybe l (typ_Var p) T R1') ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> T' = typ_Var (ea (S n)) -> n1 = n + 3 ->
  Stable (fun f => unify_tD f D0 (apT s0 (typ_Var p)) P' n1 = Some (sp, D1, n2)) ->
  absent_clash D1 n2 l (apT sp (apT s0 (typ_Var p))) (apT sp (apT s0 T)) (apT sp T')
    (apR sp (apR s0 R1')) (apR sp R2') = Some (p' :: nil, D1') ->
  rsz (apR Sg (row_Maybe l (typ_Var p) T R1')) <= m -> rlen (row_Maybe l (typ_Var p) T R1') + rlen R2 <= k ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l (typ_Var p) T R1') -> prf R2 -> atR n (row_Maybe l (typ_Var p) T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l (typ_Var p) T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l (typ_Var p) T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  EvR (row_Maybe l (typ_Var p) T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l (typ_Var p) T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l (typ_Var p) T R1') R2 ->
  exists s D' n' S2 ht' hr' PA',
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros v m k IH D Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p' D1' r ht hr PA GR Hn2 HPb Er Et Hav Es0
    EP'' ET'' En EP Eac Hm Hk Hv Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r0, R1 <> row_Var r0) by (intros r0 C; discriminate C).
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  pose proof HR1 as HR1c. destruct HR1c as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; exact Habp).
  assert (HSide : SideOk Sg R1 R2).
  { intros l0 P0 T0 R0 _ _ _ r0 Ht1 Ht2. rewrite Et in Ht2. injection Ht2 as <-. apply Hav.
    unfold side_av. rewrite Ht1. cbv iota. clear. fsetdec. }
  destruct (pkg_rewriteAF DT D Sg R1 R2 l (typ_Var p) T R1' n Hd Hs Hkr Hh HPb' Hreq HR1 AR1 HR2 AR2 PR2
              HSide HsatT LR1 ER2)
    as (P2 & T2 & R2x & s0x & D0x & n1x & S2 & Erx & Pk0 & Hc & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HRR & HTr).
  rewrite Er in Erx. injection Erx as <- <- <- <- <- <-.
  subst P' T' n1.
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ Er) as (D0r & Err & ED0).
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (Hs0 & EvP' & EvT' & EvR2' & _ & _).
  destruct (rewrite_rowD_cases _ _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & _).
  assert (Hs0p : apT s0 (typ_Var p) = typ_Var p) by (rewrite Es0; reflexivity).
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  destruct (PkgF_basic DT _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  destruct EP as (f0 & EP). pose proof (EP (S f0) (le_S _ _ (le_n _))) as EP1. rewrite Hs0p in EP1.
  pose proof Eac as Eac0. rewrite Hs0p in Eac.
  destruct (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP') as (Hsp & Hteq & Gup).
  pose proof (absent_clash_var _ _ _ _ _ _ _ _ _ _ Eac) as Ep'.
  rewrite Ep' in Hteq. pose proof (teqD_Var_inv _ _ _ Hteq) as HP'.
  assert (Hnf : forall q0, typ_Var (ea n) = typ_Var q0 -> sT sp q0 <> typ_Float).
  { intros q0 Eq0 Hf. injection Eq0 as <-. change (sT sp (ea n) = typ_Var p') in HP'.
    rewrite Hf in HP'. discriminate HP'. }
  pose proof (pres_call_shape _ _ _ _ _ _ _ _ EP1 (or_intror (ex_intro _ p eq_refl))
                (or_intror (ex_intro _ (ea n) eq_refl)) Hnf) as Sh.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EP1) as ED1. subst D1.
  pose proof (unify_vv_n _ _ _ _ _ _ _ _ EP1) as En2. subst n2.
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ Eac) as (_ & ED1' & _ & _).
  unfold lack_both in ED1'.
  (* the presence call *)
  assert (HS2p : teqD DT (sT Sg p) (sT S2 p)).
  { destruct Pk0 as (((_ & _ & _ & _ & Kx & _) & _) & _). destruct (Kx p (proj1 AP p ltac:(cbn [ftv_typ]; clear; fsetdec)))
      as (_ & _ & _ & K). rewrite Es0 in K. exact K. }
  assert (HS2a : sT S2 (ea n) = typ_Bool).
  { destruct Hc as [[Hb _]|Hb]; [ exact (teq_Bool_inv _ (teq_sym _ _ Hb)) | exact (is_abs_is_Bool _ Hb) ]. }
  assert (HS2pB : sT S2 p = typ_Bool).
  { apply (teqD_Bool_inv DT). rewrite <- HPb at 1. exact HS2p. }
  assert (hA : teqD DT (sT S2 p) (sT S2 (ea n))) by (rewrite HS2pB, HS2a; apply teqD_refl).
  assert (Op : old (n + 3) p) by (apply (old_le n (n + 3) p ltac:(lia)); apply (proj1 AP); cbn [ftv_typ]; clear; fsetdec).
  assert (Oa : old (n + 3) (ea n)) by (apply old_ea; lia).
  destruct (vv_callF DT E Sd Sr Hub D0 S2 p (ea n) (n + 3) Hd0 Hss0 Hk0 Op Oa hA) as (sp1 & D1 & n2' & S3 & EA & KA & _).
  assert (Hdet : sp1 = sp /\ D1 = D0 /\ n2' = n + 3).
  { destruct EA as (f1 & EA). specialize (EA (Nat.max f1 f0) (Nat.le_max_l _ _)).
    specialize (EP (Nat.max f1 f0) (Nat.le_max_r _ _)). rewrite Hs0p in EP. rewrite EP in EA.
    injection EA as -> -> ->. repeat split. }
  destruct Hdet as (-> & -> & ->).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  (* the lacks [absent_clash] records *)
  assert (LkF : rlacksD DT l (apR Sg R1') = true)
    by exact (rlacksD_ap D DT (sT Sg) (sR Sg) l R1' (proj2 Hkr) (Lab Habp)).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KA) as K0A.
  pose proof (pkg_facD_R DT Sg n _ _ _ S3 R1' (PkgF_PkgD DT _ _ _ _ _ _ _ K0A) HR1' AR1') as FR1s.
  rewrite <- apR_comp in FR1s.
  pose proof (pkg_facD_R DT S2 (n + 3) sp _ _ S3 R2' (PkgF_PkgD DT _ _ _ _ _ _ _ KA) F6 F7) as FR2s.
  assert (Lk1 : rlacksD DT l (apR S3 (apR sp (apR s0 R1'))) = true).
  { rewrite <- nf_rlacksD, <- (req_rlacksD _ _ FR1s DT l), nf_rlacksD. exact LkF. }
  assert (Lk2 : rlacksD DT l (apR S3 (apR sp R2')) = true).
  { rewrite <- nf_rlacksD, <- (req_rlacksD _ _ FR2s DT l), (req_rlacksD _ _ HRR DT l), nf_rlacksD. exact LkF. }
  pose proof (lack_pkg DT D0 S3 (n + 3) l _ Hd1 Hs1 Hk1 Lk1) as LP1.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP1) as (Hda & Hsa & Hka).
  pose proof (lack_pkg DT _ S3 (n + 3) l _ Hda Hsa Hka Lk2) as LP2.
  set (Dl := lack_tail (lack_tail D0 (n + 3) l (apR sp (apR s0 R1'))) (n + 3) l (apR sp R2')) in *.
  subst D1'.
  assert (KA' : PkgF DT D0 S2 (n + 3) sp Dl (n + 3) S3).
  { refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ KA (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP1 LP2))).
    - intros x. change (sT (scomp (scomp sid sid) sp) x) with (apT (scomp sid sid) (sT sp x)).
      rewrite <- apT_comp, !apT_id. reflexivity.
    - intros q. change (sR (scomp (scomp sid sid) sp) q) with (apR (scomp sid sid) (sR sp q)).
      rewrite <- apR_comp, !apR_id. reflexivity. }
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA') as (Hdl & Hsl & Hkl).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KA') as K01.
  destruct (pres_triv DT D0 S2 (typ_Var p) HP0 (or_intror HS2pB)) as (PsP & AfP & LdP).
  destruct (pkg_next_T DT D0 S2 (n + 3) sp Dl (n + 3) S3 (typ_Var p) KA' HP0 (atT_mono n (n + 3) _ ltac:(lia) AP)
              PsP AfP LdP) as (_ & _ & _ & _ & _ & c6).
  rewrite Ep' in c6. change (apT S2 (typ_Var p)) with (sT S2 p) in c6.
  assert (HS3 : sT S3 p' = typ_Bool).
  { apply (teqD_Bool_inv DT). rewrite <- HS2pB at 1. exact c6. }
  (* the absence decision *)
  assert (Hps : forall x, In x (p' :: nil) -> sT S3 x = typ_Bool) by (intros x [<-|[]]; exact HS3).
  pose proof (PkgF_bs DT Dl S3 (n + 3) (p' :: nil) Hdl Hsl Hkl Hps) as BSF.
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 BSF) as K012.
  assert (Hevp : ev p') by (apply (ev_var_T p'); rewrite <- Ep'; exact (EvT_ap sp _ Hsp EvP)).
  assert (Hokb : OkS (bool_sub (p' :: nil)))
    by exact (OkS_comp _ _ OkS_id (OkS_sbT p' typ_Bool Hevp EvT_Bool I)).
  (* the rests *)
  destruct (rw_ldafFD DT l (side_av R1) D Sg S2 s0 D0 n (n + 3) Pk0 R2 _ _ R2' D0r Err HR2 AR2 FR2 LR2)
    as (_ & _ & AfR2' & LdR2' & _).
  destruct (pkg_next_R DT D Sg n _ Dl (n + 3) S3 R1' K01 HR1' AR1' PR1' FR1' LR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  rewrite <- apR_comp in e1, e2, e3, e4, e5, e6.
  destruct (pkg_next_R DT Dl S3 (n + 3) _ Dl (n + 3) S3 _ BSF e1 e2 e3 e4 e5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT D0 S2 (n + 3) sp Dl (n + 3) S3 R2' KA' F6 F7 F8 AfR2' LdR2') as (e1' & e2' & e3' & e4' & e5' & e6').
  destruct (pkg_next_R DT Dl S3 (n + 3) _ Dl (n + 3) S3 _ BSF e1' e2' e3' e4' e5') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR (bool_sub (p' :: nil)) (apR sp (apR s0 R1'))))
    by exact (EvR_ap _ _ Hokb (EvR_ap sp _ Hsp (EvR_ap s0 _ Hs0 EvR1'))).
  assert (EvR2c : EvR (apR (bool_sub (p' :: nil)) (apR sp R2'))) by exact (EvR_ap _ _ Hokb (EvR_ap sp _ Hsp EvR2')).
  assert (Hf1 : reqD DT (apR Sg R1') (apR S3 (apR (bool_sub (p' :: nil)) (apR sp (apR s0 R1'))))).
  { eapply reqD_trans; [ exact e6 | exact g6 ]. }
  assert (HC : reqD DT (apR S3 (apR (bool_sub (p' :: nil)) (apR sp (apR s0 R1'))))
                       (apR S3 (apR (bool_sub (p' :: nil)) (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ apply reqD_sym; exact HRR | ].
    eapply reqD_trans; [ exact e6' | exact g6' ]. }
  destruct (nf_pair DT Dl S3 (n + 3) _ _ (proj2 Hkl) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2'' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  assert (Hnu : nuR (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp (apR s0 R1'))))
                    (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) <= v).
  { eapply Nat.le_trans; [ | exact Hv ].
    exact (atoms_AN (S f0) D R1 R2 n l (typ_Var p) T R1' (typ_Var (ea n)) (typ_Var (ea (S n))) R2' s0 D0 (n + 3)
             sp D0 (n + 3) p' Dl r Hh Hd ER1 ER2 AR1 AR2 Er ltac:(rewrite Hs0p; exact EP1) Et Es0
             eq_refl eq_refl eq_refl W1 W2 Eac0 Dl). }
  (* the simulation of the rewrite and the presence call *)
  assert (Opn : old n p) by (apply (proj1 AP); cbn [ftv_typ]; clear; fsetdec).
  destruct (rw_presA_sim D Sg l p T R1' R2 n R2' s0 D0r Dl sp S3 p' r ht hr PA GR Err Et Es0 K01 Sh HP' HS3 HPb Opn
              H1 H2 O1) as (ht' & hr' & PA' & Pt1 & HinZ).
  assert (Hin : forall x, In x (p' :: nil) -> PA' x) by (intros x [<-|[]]; exact (HinZ p' Ep')).
  pose proof (Ptw_bs E DT Sd Sr Dl PA' ht' hr' (n + 3) S3 (p' :: nil) Hin) as Pt2.
  destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1 O1)
    as (_ & _ & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [_ A1R].
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 BSF) as [_ A2R].
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
  destruct (A2R _ _ HRa ORa e2) as [HRb ORb].
  destruct (A1R R2 _ H2 O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  assert (Haq : is_abs (apT sp (typ_Var (ea n))) = false) by (rewrite HP'; reflexivity).
  destruct (hsim_rm E DT Sd Sr ht' hr' Dl S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Err Haq HB) as (_ & _ & _ & HR2s).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Err eq_refl OB) as (_ & _ & OR2s).
  destruct (A2R _ _ HR2s OR2s e2') as [HRb' ORb'].
  pose proof (proj2 (hsim_nf E ht' hr' Dl DT Sd Sr S3 Hub) _ _ HRb) as HRc.
  pose proof (proj2 (hsim_nf E ht' hr' Dl DT Sd Sr S3 Hub) _ _ HRb') as HRc'.
  destruct (IH Dl S3 (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp (apR s0 R1'))))
              (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) (n + 3) ht' hr' PA' (grest GR l))
    as (s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & EC & KC & Pt3).
  - exact Hnu.
  - assert (Hsz : rsz (apR S3 (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp (apR s0 R1'))))) = rsz (apR Sg R1')).
    { rewrite Hszn. symmetry. exact (reqD_rsz _ _ _ Hf1). }
    assert (HmR : rsz (apR Sg R1') <= m).
    { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
    pose proof (rlen_nfR_le Dl (apR (bool_sub (p' :: nil)) (apR sp (apR s0 R1')))) as A1.
    pose proof (rlen_nfR_le Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) as A2.
    rewrite rlen_apR_bs, (rlen_apR_fix sp _ (proj1 Sh)) in A1.
    rewrite rlen_apR_bs, (rlen_apR_fix sp _ (proj1 Sh)) in A2.
    rewrite (rlen_apR_tl s0 R1') in A1.
    2:{ intros t Ht. exists t. rewrite Es0. cbn [sR sbR]. destruct (Atom.eq_dec t r) as [->|_]; [ | reflexivity ].
        exfalso. apply Hav. unfold side_av. subst R1. cbn [row_tail]. rewrite Ht. cbv iota. clear. fsetdec. }
    pose proof (rewrite_row_rlen_le _ _ _ _ _ _ _ _ _ _ _ Err) as A3.
    subst R1. cbn [rlen] in Hk.
    destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ lia | lia ] | left; lia ].
  - exact Hdl.
  - exact Hsl.
  - exact Hkl.
  - exact (snb_nf Dl S3 _ g5').
  - exact n1'.
  - exact n2''.
  - exact n3'.
  - exact n4'.
  - exact n5'.
  - exact n6'.
  - exact n7'.
  - exact n8'.
  - exact n9'.
  - exact n10'.
  - exact n11'.
  - exact n12'.
  - exact hC.
  - exact (conj HRc (conj HRc' (conj (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb')))).
  - exists (scomp s2 (scomp (bool_sub (p' :: nil)) (scomp sp s0))), D3, n4, S5, ht3, hr3, PA3.
    refine (conj _ (conj _ _)).
    + eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EP) EC)) ].
      intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb).
      exact (unify_rD_ac f D R1 R2 n l (typ_Var p) T R1' (typ_Var (ea n)) (typ_Var (ea (S n))) R2' s0 _ (n + 3) sp _ (n + 3)
               (p' :: nil) Dl s2 D3 n4 Hh eq_refl Hn1 Hn2 Er Ha Eac0 Hb).
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K012 KC).
    + exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 BSF) K012 Pt3 KC).
Qed.

(* The dispatch of a failed field call after a rewrite that found the label, with the
   front and the found entry both read absent and the found entry's presence a variable.
   [V1] and [V2] are scalars of different heads that the fields read as under some [Sg']
   (the presence call's extension, at the arm), so each field is that scalar or a variable,
   which the normal form keeps; the failed call is then a [clash], and [absent_clash]
   decides the presence absent.  The presence call runs after the lack [rewrite_rowD]
   records on [R2']. *)
Lemma ac_dispatch : forall (D : denv) Sg l p T R1' R2 n q T' R2' f sp D1 n2 S3 f' Sg' V1 V2,
  old n p -> sT Sg p = typ_Bool -> sT Sg q = typ_Bool -> raw l R2 <> nil ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = Some (typ_Var q, T', R2', sid, D, n) ->
  unify_tD f (lack_tail D n l R2') (typ_Var p) (typ_Var q) n = Some (sp, D1, n2) ->
  PkgF DT (lack_tail D n l R2') Sg n sp D1 n2 S3 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  teqD DT (apT Sg' (apT sp T)) V1 -> teqD DT (apT Sg' (apT sp T')) V2 -> head_clash V1 V2 ->
  unify_tD (S f') D1 (nfT D1 (apT sp T)) (nfT D1 (apT sp T')) n2 = None ->
  exists p' D1', absent_clash D1 n2 l (apT sp (apT sid (typ_Var p))) (apT sp (apT sid T)) (apT sp T')
               (apR sp (apR sid R1')) (apR sp R2') = Some (p' :: nil, D1').
Proof.
  intros D Sg l p T R1' R2 n q T' R2' f sp D1 n2 S3 f' Sg' V1 V2 Op HPb HqB Hraw Er EP KA LR1 LR2 H4a H4b Hco HF.
  remember (lack_tail D n l R2') as D0 eqn:ED0.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EP) as ED1. subst D1.
  rewrite !apT_id, !apR_id.
  pose proof KA as (((_ & _ & _ & Hk3 & Hx & _) & _ & Hrk & _) & _).
  destruct (Hx p Op) as (_ & _ & _ & Hp3). rewrite HPb in Hp3.
  assert (Ep : exists p', sT sp p = typ_Var p').
  { destruct f as [|f]; [ discriminate EP | ]. cbn [unify_tD] in EP.
    destruct (Atom.eq_dec p q) as [<-|Hne].
    { injection EP as <- _. exists p. reflexivity. }
    destruct (finer_b (D0 q) (D0 p)).
    { injection EP as <- _. exists q. cbn [sT sbT]. destruct (Atom.eq_dec p p); [ reflexivity | contradiction ]. }
    destruct (finer_b (D0 p) (D0 q)).
    { injection EP as <- _. exists p. cbn [sT sbT]. destruct (Atom.eq_dec p q); [ contradiction | reflexivity ]. }
    injection EP as <- _. exfalso.
    assert (Ef : sT (meet_float p q) p = typ_Float).
    { unfold meet_float. cbn. destruct (Atom.eq_dec p p) as [_|C]; [ reflexivity | contradiction ]. }
    rewrite Ef in Hp3. pose proof (teqD_Bool_inv _ _ Hp3) as C. discriminate C. }
  destruct Ep as (p' & Ep). exists p', (lack_both D0 n2 l (apR sp R1') (apR sp R2')).
  change (apT sp (typ_Var p)) with (sT sp p). rewrite Ep.
  rewrite Ep in Hp3. pose proof (teqD_Bool_inv _ _ Hp3) as HS3. change (sT S3 p' = typ_Bool) in HS3.
  assert (Hcl : clash D0 (apT sp T) (apT sp T') = true).
  { destruct (head_clash_scalars V1 V2 Hco) as (Hv1 & Hv2 & _).
    rewrite (nfT_img_scalar DT D0 Sg' _ V1 H4a Hv1), (nfT_img_scalar DT D0 Sg' _ V2 H4b Hv2) in HF.
    exact (clash_of_head_clash DT f' D0 Sg' _ _ V1 V2 n2 H4a H4b Hco HF). }
  assert (Hsat : sat_b D0 (D0 p') typ_Bool = true).
  { apply sat_b_iff. pose proof (proj1 Hk3 p') as H. rewrite HS3 in H. exact H. }
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (change (is_abs (sT Sg p) = true); rewrite HPb; reflexivity).
  assert (Habq : is_abs (apT Sg (typ_Var q)) = true) by (change (is_abs (sT Sg q) = true); rewrite HqB; reflexivity).
  assert (L1 : rlacksD D0 l (apR sp R1') = true)
    by (subst D0; exact (rlacksD_ap _ _ (sT sp) (sR sp) l R1' Hrk (lack_tail_mono D n l R2' l R1' (proj1 LR1 Habp)))).
  assert (L2 : rlacksD D0 l (apR sp R2') = true)
    by (subst D0; exact (rlacksD_ap _ _ (sT sp) (sR sp) l R2' Hrk
          (lack_tail_mono D n l R2' l R2' (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Er Hraw LR2 Habq)))).
  unfold absent_clash. cbv zeta. rewrite Hcl, Hsat. unfold lack_both.
  rewrite (lack_tail_mono _ n2 l _ l _ (lack_tail_mono D0 n2 l _ l _ L1)),
    (lack_tail_mono _ n2 l _ l _ (lack_tail_mono D0 n2 l _ l _ L2)).
  reflexivity.
Qed.

End Arm.
