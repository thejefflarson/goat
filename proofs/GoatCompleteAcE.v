(* Completeness of algorithm W, stage 7.8bq (sixth part of slice S4): the absent-clash arm
   of [unify_rD] (docs/design/phase7-proof-plan.md, 7.8bo's design read and 7.8bp).

   The arm is the branch after a rewrite whose front presence the derivation reads [Bool]:
   the presence call succeeds, the field call fails, [absent_clash] returns [Some p'], and
   the rests are unified after [bool_sub [p']] and [nfR].

   [rw_found_or_fresh]: when [absent_clash] returns [Some], the rewrite found the label in the second
   row.  A rewrite that binds the tail to a fresh entry leaves a rest ending in a fresh
   tail with the old tail's kind, which does not lack the label, so [absent_clash]'s lack
   test fails; a rewrite that yields the presence [Bool] makes the presence call bind the
   front's variable to [Bool], so the presence [absent_clash] reads is not a variable.  The
   arm therefore has no fresh atoms, and its package is the composite of the presence call,
   [bool_sub] and the rest call, each a [PkgF] step: [ldaf_absent_composite] is not needed.

   [ac_armF] is the arm given the branch is taken; [ac_dispatch] shows it is taken under
   (H4) and [head_clash] of the two values.

   [clash_of_head_clash]: a failed field call between two types whose images under any
   substitution are in [head_clash] (different scalar heads) is a [clash] in W's sense.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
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
Require Import Goat.GoatCompleteBind.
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

Lemma unify_rD_ac : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 p s2 D3 n4,
  row_head R1 = Some (l, P, T, R1') -> is_abs P = false -> (forall r, R1 <> row_Var r) -> (forall s, R2 <> row_Var s) ->
  rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) ->
  unify_tD f D0 (apT s0 P) P' n1 = Some (sp, D1, n2) ->
  absent_clash D1 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T') (apR sp (apR s0 R1')) (apR sp R2') = Some p ->
  unify_rD f D1 (nfR D1 (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1'))))
    (nfR D1 (apR (bool_sub (p :: nil)) (apR sp R2'))) n2 = Some (s2, D3, n4) ->
  unify_rD (S f) D R1 R2 n = Some (scomp s2 (scomp (bool_sub (p :: nil)) (scomp sp s0)), D3, n4).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 p s2 D3 n4 Hh HaP Hn1 Hn2 E E1 Eac E3.
  pose proof (absent_clash_tD_none _ _ _ _ _ _ _ _ Eac f n2) as E2.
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
    as (P2 & T2 & R2x & s0x & D0x & n1x & S2 & Erx & Hpk & Hc & HP2 & AP2 & _ & _ & _ & HR2x & AR2x & _ & HRR).
  rewrite Er in Erx. injection Erx as <- <- <- <- <- <-.
  split.
  - pose proof (pkg_facD_T DT Sg n sid D n S2 P' Hpk HP2 AP2) as A. rewrite apT_id in A.
    assert (HS2 : apT S2 P' = typ_Bool).
    { destruct Hc as [[H1 _]|H1]; [ exact (teq_Bool_inv _ (teq_sym _ _ H1)) | exact (is_abs_is_Bool _ H1) ]. }
    rewrite HS2 in A. exact (teqD_Bool_inv _ _ (teqD_sym _ _ _ A)).
  - pose proof (pkg_facD_R DT Sg n sid D n S2 R2' Hpk HR2x AR2x) as A. rewrite apR_id in A.
    apply reqD_sym. eapply reqD_trans; [ exact A | exact HRR ].
Qed.

(* The absent-clash arm, given W's presence call and [absent_clash]'s answer.  The
   derivation reads the front's presence [Bool]; the step is the presence call, the
   absence decision and the rest call, and the rest call is below the measure because
   the rewrite found the label ([rw_found_or_fresh]). *)
Lemma ac_armF : forall v m k, URFL DT E Sd Sr v m k ->
  forall (D : denv) Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p',
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = Some (P', T', R2', s0, D0, n1) ->
  Stable (fun f => unify_tD f D0 (apT s0 (typ_Var p)) P' n1 = Some (sp, D1, n2)) ->
  absent_clash D1 l (apT sp (apT s0 (typ_Var p))) (apT sp (apT s0 T)) (apT sp T')
    (apR sp (apR s0 R1')) (apR sp R2') = Some p' ->
  rsz (apR Sg (row_Maybe l (typ_Var p) T R1')) <= m -> rlen (row_Maybe l (typ_Var p) T R1') + rlen R2 <= k ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l (typ_Var p) T R1') -> prf R2 -> atR n (row_Maybe l (typ_Var p) T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l (typ_Var p) T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l (typ_Var p) T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  EvR (row_Maybe l (typ_Var p) T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l (typ_Var p) T R1')) (apR Sg R2) ->
  exists s D' n' S2, Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ XR E DT Sd Sr D Sg n s D' S2 (row_Maybe l (typ_Var p) T R1') R2.
Proof.
  intros v m k IH D Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p' Hn2 HPb Er EP Eac Hm Hk Hv
    Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq.
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r, R1 <> row_Var r) by (intros r C; discriminate C).
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ Eac) as (Ep' & _ & Hl1 & Hl2).
  destruct (rewrite_row_sound _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (Hs0 & EvP' & EvT' & EvR2' & _ & Gu).
  destruct (rw_shapeA DT l (side_av R1) R2 D n P' T' R2' s0 D0 n1 (proj1 Hs) Er) as (_ & _ & _ & Hsh).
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
  destruct (rw_found_or_fresh _ _ _ _ _ _ _ _ _ _ _ sp Er eq_refl (proj1 Sh))
    as [(-> & -> & -> & Hraw & Hlen) | Hc];
    [ | rewrite Hl2 in Hc; discriminate Hc ].
  (* the rewrite found the label *)
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  destruct HR1 as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; rewrite HPb'; reflexivity).
  destruct (found_abs D Sg R1 R2 l (typ_Var p) T R1' n (typ_Var q) T' R2' Hd Hs Hkr Hh HPb' Hreq HR2 AR2 PR2 HsatT Hraw Er)
    as (HqB & HE).
  change (sT Sg q = typ_Bool) in HqB.
  destruct (rw_factsD DT l (side_av R1) Sg Sg sid D n n (PkgD_id DT Sg D n Hd (DsrtA_DrowW _ _ Hs) Hkr)
              R2 D (typ_Var q) T' R2' (proj1 Hs) Er HR2 AR2 PR2)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  pose proof (PkgF_id DT Sg D n Hd Hs Hkr) as K0.
  destruct (rw_ldafF DT l (side_av R1) D Sg Sg sid D n n K0 R2 (typ_Var q) T' R2' Er HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  (* the presence call *)
  destruct (pres_triv DT D Sg (typ_Var p) HP0 (or_intror HPb')) as (PsP & AfP & LdP).
  assert (HqB' : apT Sg (typ_Var q) = typ_Bool) by exact HqB.
  destruct (pres_triv DT D Sg (typ_Var q) F1 (or_intror HqB')) as (PsQ & AfQ & LdQ).
  assert (hA : teqD DT (sT Sg p) (sT Sg q)) by (rewrite HPb, HqB; apply teqD_refl).
  assert (Op : old n p) by (apply (proj1 AP); cbn [ftv_typ]; fsetdec).
  assert (Oq : old n q) by (apply (proj1 F2); cbn [ftv_typ]; fsetdec).
  destruct (vv_callF DT E Sd Sr Hub D Sg p q n Hd Hs Hkr Op Oq hA) as (sp1 & D1 & n2' & S3 & EA & KA & _).
  assert (Hdet : sp1 = sp /\ D1 = D /\ n2' = n2).
  { destruct EA as (f1 & EA). specialize (EA (Nat.max f1 f0) (Nat.le_max_l _ _)).
    specialize (EP (Nat.max f1 f0) (Nat.le_max_r _ _)). rewrite EP in EA.
    injection EA as -> -> ->. repeat split. }
  destruct Hdet as (-> & -> & ->).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K0 KA) as K01.
  destruct (pkg_next_T DT D Sg n sp D n2 S3 (typ_Var p) KA HP0 AP PsP AfP LdP) as (_ & _ & _ & _ & _ & c6).
  rewrite HPb', Ep' in c6.
  assert (HS3 : sT S3 p' = typ_Bool) by exact (teqD_Bool_inv _ _ c6).
  (* the absence decision *)
  assert (Hps : forall x, In x (p' :: nil) -> sT S3 x = typ_Bool) by (intros x [<-|[]]; exact HS3).
  pose proof (PkgF_bs DT D S3 n2 (p' :: nil) Hd1 Hs1 Hk1 Hps) as BSF.
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 BSF) as K012.
  assert (Hevp : ev p') by (apply (ev_var_T p'); rewrite <- Ep'; exact (EvT_ap sp _ (proj1 (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP')) EvP)).
  assert (Hokb : OkS (bool_sub (p' :: nil)))
    by exact (OkS_comp _ _ OkS_id (OkS_sbT p' typ_Bool Hevp EvT_Bool I)).
  pose proof (proj1 (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP')) as Hsp.
  (* the rests *)
  destruct (pkg_next_R DT D Sg n sp D n2 S3 R1' KA HR1' AR1' PR1' FR1' LR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT D S3 n2 _ D n2 S3 _ BSF e1 e2 e3 e4 e5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT D Sg n sp D n2 S3 R2' KA F6 F7 F8 AfR2' LdR2') as (e1' & e2' & e3' & e4' & e5' & e6').
  destruct (pkg_next_R DT D S3 n2 _ D n2 S3 _ BSF e1' e2' e3' e4' e5') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR (bool_sub (p' :: nil)) (apR sp R1'))) by exact (EvR_ap _ _ Hokb (EvR_ap sp _ Hsp EvR1')).
  assert (EvR2c : EvR (apR (bool_sub (p' :: nil)) (apR sp R2'))) by exact (EvR_ap _ _ Hokb (EvR_ap sp _ Hsp EvR2')).
  assert (Hf1 : reqD DT (apR Sg R1') (apR S3 (apR (bool_sub (p' :: nil)) (apR sp R1')))).
  { eapply reqD_trans; [ exact e6 | exact g6 ]. }
  assert (HC : reqD DT (apR S3 (apR (bool_sub (p' :: nil)) (apR sp R1'))) (apR S3 (apR (bool_sub (p' :: nil)) (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ exact HE | ].
    eapply reqD_trans; [ exact e6' | exact g6' ]. }
  destruct (nf_pair DT D S3 n2 _ _ (proj2 Hk1) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2'' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  assert (Hnu : nuR (nfR D (apR (bool_sub (p' :: nil)) (apR sp R1'))) (nfR D (apR (bool_sub (p' :: nil)) (apR sp R2'))) <= v).
  { destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & Cs). rewrite apR_id in W1, W2.
    assert (Wq : ftv_typ (typ_Var q) [<=] ftv_row R2).
    { destruct Cs as [(_ & _ & _ & W3 & _)|[(_ & _ & En & _)|[(r & _ & _ & _ & _ & _ & _ & _ & En)|(r & _ & _ & _ & _ & _ & _ & En)]]];
        [ exact W3 | exfalso; clear -En; lia | exfalso; clear -En; lia | exfalso; clear -En; lia ]. }
    pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OA. pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
    assert (Psp : Prog n n2 sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
    { apply (unify_atoms_progress (S f0) D (typ_Var p) (typ_Var q) n sp D n2 EP1 Hd0 EvP EvP' AP F2); [ | | exact OA | exact OQ ].
      - intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; apply AtomSetFacts.union_iff;
          [ left; unfold R1; cbn [ftv_row ftv_typ] in Hy |- *; clear -Hy; fsetdec | right; apply Wq; exact Hy ].
      - intros y Hy; cbn [frv_typ] in Hy; clear -Hy; fsetdec. }
    destruct (OldS_img _ _ _ _ _ (proj1 Psp)) as (O1 & O2).
    assert (Pb : Prog n2 n2 (bool_sub (p' :: nil)) (imgT sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                   (imgR sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
    { apply Prog_bs; [ | exact O1 | exact O2 ]. intros x [<-|[]]. apply (proj2 (imgT_iff _ _ _ _)). left. exists p. split.
      - apply AtomSetFacts.union_iff. left. unfold R1. cbn [ftv_row ftv_typ]. clear. fsetdec.
      - change (sT sp p) with (apT sp (typ_Var p)). rewrite Ep'. cbn [ftv_typ]. clear. fsetdec. }
    assert (Pc : Prog n n2 (scomp (bool_sub (p' :: nil)) sp) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
    { apply (Prog_chain _ _ _ _ _ _ _ _ _ Psp Pb); intros y Hy; exact Hy. }
    eapply Nat.le_trans; [ apply nuR_nf | ]. eapply Nat.le_trans; [ | exact Hv ].
    rewrite !apR_comp. apply (nuR_prog _ _ _ _ _ _ _ Pc); [ intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; apply AtomSetFacts.union_iff; [ left; unfold R1; cbn [ftv_row frv_row ftv_typ frv_typ]; clear -Hy; fsetdec | right; apply W1; exact Hy ] | intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; apply AtomSetFacts.union_iff; [ left; unfold R1; cbn [ftv_row frv_row ftv_typ frv_typ]; clear -Hy; fsetdec | right; apply W2; exact Hy ] ]. }
  destruct (IH D S3 (nfR D (apR (bool_sub (p' :: nil)) (apR sp R1'))) (nfR D (apR (bool_sub (p' :: nil)) (apR sp R2'))) n2)
    as (s2 & D3 & n4 & S5 & EC & KC & XC).
  - exact Hnu.
  - assert (Hsz : rsz (apR S3 (nfR D (apR (bool_sub (p' :: nil)) (apR sp R1')))) = rsz (apR Sg R1')).
    { rewrite Hszn. symmetry. exact (reqD_rsz _ _ _ Hf1). }
    assert (HmR : rsz (apR Sg R1') <= m).
    { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
    pose proof (rlen_nfR_le D (apR (bool_sub (p' :: nil)) (apR sp R1'))) as A1.
    pose proof (rlen_nfR_le D (apR (bool_sub (p' :: nil)) (apR sp R2'))) as A2.
    rewrite rlen_apR_bs, (rlen_apR_fix sp _ (proj1 Sh)) in A1.
    rewrite rlen_apR_bs, (rlen_apR_fix sp _ (proj1 Sh)) in A2.
    subst R1. cbn [rlen] in Hk.
    destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ lia | lia ] | left; lia ].
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact (snb_nf D S3 _ g5').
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
  - exists (scomp s2 (scomp (bool_sub (p' :: nil)) (scomp sp sid))), D3, n4, S5. refine (conj _ (conj _ _)).
    + eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EP) EC)) ].
      intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb).
      refine (unify_rD_ac f D R1 R2 n l (typ_Var p) T R1' (typ_Var q) T' R2' sid D n sp D n2 p' s2 D3 n4
                Hh eq_refl Hn1 Hn2 Er _ _ _).
      * rewrite apT_id. exact Ha.
      * rewrite !apT_id, !apR_id. rewrite !apT_id, !apR_id in Eac. exact Eac.
      * rewrite apR_id. exact Hb.
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K012 KC).
    + intros ht hr PA GR H1 H2 O1 O2.
      destruct (front_pres E DT Sd Sr ht hr D Sg Hub R1 l (typ_Var p) T R1' GR Hh eq_refl H1) as (Gnb & Ghp).
      pose proof (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) as GPos.
      set (G := gpres GR l) in *.
      assert (H2' : hsimR E ht hr D DT Sd Sr Sg GR (apR sid (apR sid R2))) by (rewrite !apR_id; exact H2).
      assert (O2' : PosR PA (apR sid (apR sid R2))) by (rewrite !apR_id; exact O2).
      assert (Has : is_abs (apT sid (typ_Var q)) = false) by (rewrite apT_id; reflexivity).
      destruct (hsim_rm E DT Sd Sr ht hr D Sg Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Er Has H2') as (_ & Fhp & _ & _).
      destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl O2') as (FPos & _ & _).
      rewrite apT_id in Fhp, FPos.
      assert (Pt1 : Ptw E DT Sd Sr D PA PA ht ht hr hr n Sg (scomp sp sid) D S3).
      { refine (Ptw_pres E DT Sd Sr D PA PA ht ht hr hr n Sg _ D n2 S3 sp (typ_Var p) (typ_Var q) G K01 _ Sh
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
      pose proof (Ptw_bs E DT Sd Sr D PA ht hr n2 S3 (p' :: nil) Hin) as Pt2.
      destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1 O1)
        as (_ & _ & HR1s & OR1s).
      destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [_ A1R].
      destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 BSF) as [_ A2R].
      destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp, apR_id in HRa, ORa.
      destruct (A2R _ _ HRa ORa e2) as [HRb ORb].
      destruct (A1R R2 _ H2 O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
      assert (Haq : is_abs (apT sp (typ_Var q)) = false) by (rewrite HP'; reflexivity).
      destruct (hsim_rm E DT Sd Sr ht hr D S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Er Haq HB) as (_ & _ & _ & HR2s).
      destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Er eq_refl OB) as (_ & _ & OR2s).
      destruct (A2R _ _ HR2s OR2s e2') as [HRb' ORb'].
      pose proof (proj2 (hsim_nf E ht hr D DT Sd Sr S3 Hub) _ _ HRb) as HRc.
      pose proof (proj2 (hsim_nf E ht hr D DT Sd Sr S3 Hub) _ _ HRb') as HRc'.
      destruct (XC ht hr PA (grest GR l) HRc HRc' (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb'))
        as (ht3 & hr3 & PA3 & Pt3).
      exists ht3, hr3, PA3.
      exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 BSF) K012 Pt3 KC).
Qed.

(* The dispatch of a failed field call after a rewrite that found the label, with the
   front and the found entry both read absent and the found entry's presence a variable.
   [Sg'], [V1] and [V2] are what the carried invariant (H4) supplies: one re-choice that
   reads each field as the value its held triple holds.  [Hre] is the field-succeeds
   route at that re-choice ([UTF] at [Sg'], owed with (H4)).  When the values agree, the
   field call succeeds, against [HF]; when they clash at a scalar head, [absent_clash]
   decides the presence absent. *)
Lemma ac_dispatch : forall (D : denv) Sg l p T R1' R2 n q T' R2' f sp D1 n2 S3 f' Sg' V1 V2,
  old n p -> sT Sg p = typ_Bool -> sT Sg q = typ_Bool -> raw l R2 <> nil ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = Some (typ_Var q, T', R2', sid, D, n) ->
  unify_tD f D (typ_Var p) (typ_Var q) n = Some (sp, D1, n2) -> PkgF DT D Sg n sp D1 n2 S3 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  teqD DT (apT Sg' (apT sp T)) V1 -> teqD DT (apT Sg' (apT sp T')) V2 ->
  (teqD DT V1 V2 \/ head_clash V1 V2) ->
  (teqD DT (apT Sg' (apT sp T)) (apT Sg' (apT sp T')) -> unify_tD (S f') D1 (apT sp T) (apT sp T') n2 <> None) ->
  unify_tD (S f') D1 (apT sp T) (apT sp T') n2 = None ->
  exists p', absent_clash D1 l (apT sp (apT sid (typ_Var p))) (apT sp (apT sid T)) (apT sp T')
               (apR sp (apR sid R1')) (apR sp R2') = Some p'.
Proof.
  intros D Sg l p T R1' R2 n q T' R2' f sp D1 n2 S3 f' Sg' V1 V2 Op HPb HqB Hraw Er EP KA LR1 LR2 H4a H4b Hco Hre HF.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EP) as ED1. subst D1.
  rewrite !apT_id, !apR_id.
  pose proof KA as (((_ & _ & _ & Hk3 & Hx & _) & _ & Hrk & _) & _).
  destruct (Hx p Op) as (_ & _ & _ & Hp3). rewrite HPb in Hp3.
  assert (Ep : exists p', sT sp p = typ_Var p').
  { destruct f as [|f]; [ discriminate EP | ]. cbn [unify_tD] in EP.
    destruct (Atom.eq_dec p q) as [<-|Hne].
    { injection EP as <- _. exists p. reflexivity. }
    destruct (finer_b (D q) (D p)).
    { injection EP as <- _. exists q. cbn [sT sbT]. destruct (Atom.eq_dec p p); [ reflexivity | contradiction ]. }
    destruct (finer_b (D p) (D q)).
    { injection EP as <- _. exists p. cbn [sT sbT]. destruct (Atom.eq_dec p q); [ contradiction | reflexivity ]. }
    injection EP as <- _. exfalso.
    assert (Ef : sT (meet_float p q) p = typ_Float).
    { unfold meet_float. cbn. destruct (Atom.eq_dec p p) as [_|C]; [ reflexivity | contradiction ]. }
    rewrite Ef in Hp3. pose proof (teqD_Bool_inv _ _ Hp3) as C. discriminate C. }
  destruct Ep as (p' & Ep). exists p'.
  change (apT sp (typ_Var p)) with (sT sp p). rewrite Ep.
  rewrite Ep in Hp3. pose proof (teqD_Bool_inv _ _ Hp3) as HS3. change (sT S3 p' = typ_Bool) in HS3.
  assert (Hcl : clash D (apT sp T) (apT sp T') = true).
  { destruct Hco as [Heq|Hsc].
    - exfalso. apply (Hre (teqD_trans _ _ _ _ H4a (teqD_trans _ _ _ _ Heq (teqD_sym _ _ _ H4b)))). exact HF.
    - exact (clash_of_head_clash DT f' D Sg' _ _ V1 V2 n2 H4a H4b Hsc HF). }
  assert (Hsat : sat_b D (D p') typ_Bool = true).
  { apply sat_b_iff. pose proof (proj1 Hk3 p') as H. rewrite HS3 in H. exact H. }
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (change (is_abs (sT Sg p) = true); rewrite HPb; reflexivity).
  assert (Habq : is_abs (apT Sg (typ_Var q)) = true) by (change (is_abs (sT Sg q) = true); rewrite HqB; reflexivity).
  assert (L1 : rlacksD D l (apR sp R1') = true) by exact (rlacksD_ap D D (sT sp) (sR sp) l R1' Hrk (proj1 LR1 Habp)).
  assert (L2 : rlacksD D l (apR sp R2') = true)
    by exact (rlacksD_ap D D (sT sp) (sR sp) l R2' Hrk (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Er Hraw LR2 Habq)).
  unfold absent_clash. rewrite Hcl, Hsat, L1, L2. reflexivity.
Qed.

End Arm.
