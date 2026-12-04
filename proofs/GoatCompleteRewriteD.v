(* Completeness of algorithm W, stage 7.8r: [rewrite_row] at the conversion the
   unifier carries, [reqD]/[teqD] (docs/design/phase7-proof-plan.md).

   [unify_rD] recurses on [nfR D2] of the substituted rests, and [nfR] drops an
   absent entry whose rest lacks its label by a row variable's kind.  The invariant
   of the induction is therefore [reqD DT (apR Sg R1) (apR Sg R2)] at the final
   environment, not plain [req] (GoatCompleteArmA.v, obstruction 4).  This file
   restates the rewrite of the second row at it.

   - A present front needs no new walk.  [nfR] only drops absent entries, so a row whose
     normal form presents the label present presents it present before normalizing
     ([SurfP_of_nf]), and [rewrite_row_spec] applies; its conclusions are plain [req],
     stronger than [reqD].
   - An absent front is the case [reqD] changes.  A row variable whose kind lacks the
     label is bound to an absent entry in front of itself, which is not [req] to the
     image the variable had but is [reqD] to it ([reqD_absD]).  The walk
     [rewrite_row_specAD] takes the row's normal form as [AbsD]: it presents the label
     absent with the field [T0], or it lacks the label.
   - [reqD_maybe_inv] reads a front entry off two [reqD] rows: the rests are [reqD] and
     the presences and fields agree, or both entries are absent.

   The walk over an absent front compares fields under the substitution and under the
   extension composed with the step, which differ at the rewritten row variable by a
   [reqD].  That is a congruence of [teqD] under substitution ([ap_cong_onD]), and it
   holds only where [teqD] is [teq] of normal forms: the contents of a tag group are
   compared by plain [teq] (the unifier calls [unify_t] on them), so [ngT] excludes
   them.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteEr.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteSide.
Require Import Goat.GoatCompleteRewrite.
Require Import Goat.GoatCompleteRewriteA.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

(* ---- [reqD] rules ---- *)

Lemma reqD_ext : forall D l T1 T2 R1 R2,
  teqD D T1 T2 -> reqD D R1 R2 -> reqD D (row_Ext l T1 R1) (row_Ext l T2 R2).
Proof.
  intros D l T1 T2 R1 R2 HT HR. unfold reqD, teqD in *. rewrite !nfR_ext.
  apply req_head; assumption.
Qed.

(* An absent entry in front of a row that lacks its label is no part of the row. *)
Lemma reqD_absD : forall D l T R, rlacksD D l R = true ->
  reqD D (row_Maybe l typ_Bool T R) R.
Proof.
  intros D l T R H. unfold reqD. rewrite nfR_maybe, nf_rlacksD, H.
  cbn [is_abs andb]. cbv iota. apply req_refl.
Qed.

(* The front entries of two [reqD] rows: the rests are [reqD], and the entries agree or
   are both absent. *)
Lemma reqD_maybe_inv : forall D l P1 T1 R1 P2 T2 R2,
  reqD D (row_Maybe l P1 T1 R1) (row_Maybe l P2 T2 R2) ->
  reqD D R1 R2 /\ ((teqD D P1 P2 /\ teqD D T1 T2) \/ (is_abs P1 = true /\ is_abs P2 = true)).
Proof.
  intros D l P1 T1 R1 P2 T2 R2 H. unfold reqD in H. rewrite !nfR_maybe in H.
  destruct (is_abs P1 && rlacksD D l (nfR D R1)) eqn:E1;
    destruct (is_abs P2 && rlacksD D l (nfR D R2)) eqn:E2; cbv iota in H.
  - apply andb_prop in E1 as [A1 _]. apply andb_prop in E2 as [A2 _].
    exact (conj H (or_intror (conj A1 A2))).
  - exfalso. apply andb_prop in E1 as [_ Hr1].
    pose proof (req_rlacksD _ _ H D l) as Hl. cbn [rlacksD] in Hl.
    rewrite Nat.eqb_refl, Hr1, nfT_is_abs, E2 in Hl. discriminate Hl.
  - exfalso. apply andb_prop in E2 as [_ Hr2].
    pose proof (req_rlacksD _ _ (req_sym _ _ H) D l) as Hl. cbn [rlacksD] in Hl.
    rewrite Nat.eqb_refl, Hr2, nfT_is_abs, E1 in Hl. discriminate Hl.
  - destruct (row_cancel _ _ _ _ _ _ _ H) as [Hr Hc]. refine (conj Hr _).
    destruct Hc as [[Hp Ht] | [Hp Hq]]; [ left; exact (conj Hp Ht) | right ].
    rewrite nfT_is_abs in Hp, Hq. exact (conj Hp Hq).
Qed.

(* ---- a row that presents a label present: normalizing does not change that ---- *)

Lemma SurfP_rev_ext : forall l l' X Q, l' <> l -> SurfP l Q -> SurfP l (row_Ext l' X Q).
Proof.
  intros l l' X Q Hne (P & T & R0 & Hq & Hna).
  exists P, T, (row_Ext l' X R0). split; [ | exact Hna ].
  eapply req_trans; [ apply req_head; [ apply teq_refl | exact Hq ] | ].
  apply req_sym. apply req_swap_em. congruence.
Qed.

Lemma SurfP_rev_maybe : forall l l' P' X Q, l' <> l -> SurfP l Q -> SurfP l (row_Maybe l' P' X Q).
Proof.
  intros l l' P' X Q Hne (P & T & R0 & Hq & Hna).
  exists P, T, (row_Maybe l' P' X R0). split; [ | exact Hna ].
  eapply req_trans; [ apply req_maybe; [ apply teq_refl | apply teq_refl | exact Hq ] | ].
  apply req_sym. apply req_swap_mm. congruence.
Qed.

Lemma SurfP_of_nf : forall D l R, SurfP l (nfR D R) -> SurfP l R.
Proof.
  intros D l. induction R as [ | r | l' T R IH | l' P T R IH ]; intros H.
  - exact H.
  - exact H.
  - rewrite nfR_ext in H. destruct (Nat.eqb l l') eqn:E.
    + apply Nat.eqb_eq in E. subst l'. exists typ_Unit, T, R.
      split; [ apply req_sym; apply req_pre | reflexivity ].
    + apply Nat.eqb_neq in E. apply SurfP_rev_ext; [ congruence | apply IH ].
      exact (SurfP_ext _ _ _ _ (not_eq_sym E) H).
  - rewrite nfR_maybe in H. destruct (Nat.eqb l l') eqn:E.
    + apply Nat.eqb_eq in E. subst l'.
      destruct (is_abs P && rlacksD D l (nfR D R)) eqn:Eb; try rewrite Eb in H; cbv iota in H.
      * exfalso. apply andb_prop in Eb as [_ Hl]. destruct H as (P0 & T0 & R0 & Hq & Hna).
        pose proof (req_rlacksD _ _ Hq D l) as H2. cbn [rlacksD] in H2.
        rewrite Hl, Nat.eqb_refl, Hna in H2. discriminate H2.
      * destruct H as (P0 & T0 & R0 & Hq & Hna).
        destruct (row_cancel _ _ _ _ _ _ _ (req_sym _ _ Hq)) as [_ Hc].
        exists P, T, R. split; [ apply req_refl | ].
        destruct Hc as [[Hp _] | [Hp _]].
        -- pose proof (teq_is_abs _ _ Hp) as He. rewrite nfT_is_abs in He. rewrite <- He. exact Hna.
        -- rewrite Hp in Hna. discriminate Hna.
    + apply Nat.eqb_neq in E. apply SurfP_rev_maybe; [ congruence | apply IH ].
      destruct (is_abs P && rlacksD D l' (nfR D R)); cbv iota in H.
      * exact H.
      * exact (SurfP_maybe _ _ _ _ _ (not_eq_sym E) H).
Qed.

(* ---- the guard never blocks a [reqD] pair with a present front ---- *)

Lemma cnt_raw_nf : forall D l R, cnt (raw l (nfR D R)) = cnt (raw l R).
Proof.
  intros D l. induction R as [ | r | l' T R IH | l' P T R IH ]; try reflexivity.
  - rewrite nfR_ext. cbn [raw]. destruct (Nat.eqb l l'); [ cbn [cnt fst]; rewrite IH; reflexivity | exact IH ].
  - rewrite nfR_maybe. destruct (is_abs P && rlacksD D l' (nfR D R)) eqn:E; cbv iota.
    + apply andb_prop in E as [Ha _]. cbn [raw]. destruct (Nat.eqb l l');
        [ cbn [cnt fst]; rewrite (is_abs_not_unit _ Ha); cbn; exact IH | exact IH ].
    + cbn [raw]. destruct (Nat.eqb l l'); [ cbn [cnt fst]; rewrite nfT_is_unit, IH; reflexivity | exact IH ].
Qed.

Theorem leijen_tailD : forall D s R1 R2 r l P T es,
  row_tail R1 = Some r -> row_tail R2 = Some r ->
  raw l R1 = (P, T) :: es -> raw l R2 = nil ->
  teq (apT s P) typ_Unit -> ~ reqD D (apR s R1) (apR s R2).
Proof.
  intros D s R1 R2 r l P T es H1 H2 Hr1 Hr2 HP Hreq.
  pose proof (req_cnt _ _ Hreq l) as Hc. rewrite !cnt_raw_nf in Hc. unfold apR in Hc.
  rewrite !raw_ap, H1, H2, Hr1, Hr2 in Hc. simpl in Hc.
  rewrite !cnt_app in Hc. simpl in Hc.
  assert (Hu : is_unit (ap_typ (sT s) (sR s) P) = true)
    by (change (is_unit (apT s P) = true); rewrite (teq_is_unit _ _ HP); reflexivity).
  rewrite Hu in Hc. lia.
Qed.

Theorem side_guard_passesD : forall D1 S R1 R2 l P T R1' D n,
  row_head R1 = Some (l, P, T, R1') -> teq (apT S P) typ_Unit ->
  reqD D1 (apR S R1) (apR S R2) -> rewrite_row l (side_av R1) D R2 n <> None.
Proof.
  intros D1 S R1 R2 l P T R1' D n Hh HP Hreq. apply rewrite_row_total.
  intros Hnil r Hr. unfold side_av.
  destruct (row_tail R1) as [q|] eqn:Hq.
  - destruct (Atom.eq_dec q r) as [->|Hne].
    + exfalso.
      assert (Hraw : exists es, raw l R1 = (P, T) :: es).
      { destruct R1 as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; simpl in Hh; try discriminate;
          inversion Hh; subst; simpl; rewrite Nat.eqb_refl; eexists; reflexivity. }
      destruct Hraw as [es Hraw].
      exact (leijen_tailD D1 S R1 R2 r l P T es Hq Hr Hraw Hnil HP Hreq).
    + apply AtomSetFacts.not_mem_iff. intros Hin. apply Hne. fsetdec.
  - apply AtomSetFacts.not_mem_iff. intros Hin. fsetdec.
Qed.

(* ---- a present front ---- *)

Theorem rewrite_row_specD : forall l av R D n D1 Sg,
  DOk D n -> KR D D1 Sg ->
  (forall x, x `in` ftv_row R -> old n x) -> (forall q, q `in` frv_row R -> old n q) ->
  SurfP l (nfR D1 (apR Sg R)) ->
  forall P' T' R' s0 D0 n1, rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  exists S2, KR D0 D1 S2 /\ n <= n1 /\ DOk D0 n1 /\
    (forall x, old n x -> teq (sT Sg x) (apT S2 (sT s0 x))) /\
    (forall q, old n q -> req (sR Sg q) (apR S2 (sR s0 q))) /\
    req (apR Sg R) (row_Maybe l (apT S2 P') (apT S2 T') (apR S2 R')) /\ Cov Sg S2.
Proof.
  intros l av R D n D1 Sg Hd HK Hx Hq Hs.
  exact (rewrite_row_spec l av R D n D1 Sg Hd HK Hx Hq (SurfP_of_nf D1 l _ Hs)).
Qed.

(* The call [unify_rD] makes for a present front, with the invariant [reqD]: presence
   and field agree (the field up to [teqD], the rests up to [reqD]), and the
   factorization of [Sg] through the step stays plain. *)
Theorem rewrite_row_completeD : forall DT Sg R1 R2 l P T R1' D n,
  row_head R1 = Some (l, P, T, R1') -> teq (apT Sg P) typ_Unit ->
  reqD DT (apR Sg R1) (apR Sg R2) ->
  DOk D n -> KR D DT Sg ->
  (forall x, x `in` ftv_row R2 -> old n x) -> (forall q, q `in` frv_row R2 -> old n q) ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\
    KR D0 DT S2 /\ n <= n1 /\ DOk D0 n1 /\
    (forall x, old n x -> teq (sT Sg x) (apT S2 (sT s0 x))) /\
    (forall q, old n q -> req (sR Sg q) (apR S2 (sR s0 q))) /\
    apT S2 P' = typ_Unit /\ teqD DT (apT S2 T') (apT Sg T) /\ reqD DT (apR S2 R2') (apR Sg R1') /\ Cov Sg S2.
Proof.
  intros DT Sg R1 R2 l P T R1' D n Hh HP Hreq Hd HK Hx Hq.
  pose proof (side_guard_passesD DT Sg R1 R2 l P T R1' D n Hh HP Hreq) as Hnn.
  destruct (rewrite_row l (side_av R1) D R2 n) as [[[[[[P' T'] R2'] s0] D0] n1] | ] eqn:E;
    [ | contradiction ].
  assert (Hfront : req (nfR DT (apR Sg R2))
            (row_Maybe l (nfT DT (apT Sg P)) (nfT DT (apT Sg T)) (nfR DT (apR Sg R1')))).
  { apply req_sym in Hreq. eapply req_trans; [ exact Hreq | ].
    destruct R1 as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; simpl in Hh; try discriminate;
      inversion Hh; subst; cbn [apR ap_row].
    - rewrite nfR_ext. cbn [apT ap_typ nfT]. apply req_sym. apply req_pre.
    - change (ap_typ (sT Sg) (sR Sg) P) with (apT Sg P). rewrite nfR_maybe.
      rewrite (teq_is_abs _ _ HP). cbn [is_abs andb]. cbv iota. apply req_refl. }
  assert (Hna : is_abs (nfT DT (apT Sg P)) = false).
  { rewrite nfT_is_abs, (teq_is_abs _ _ HP). reflexivity. }
  destruct (rewrite_row_spec l (side_av R1) R2 D n DT Sg Hd HK Hx Hq
              (SurfP_of_nf DT l _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj Hfront Hna)))))
              P' T' R2' s0 D0 n1 E)
    as (S2 & HK2 & Hn & Hd2 & Hf1 & Hf2 & Hinv & HCov).
  pose proof (req_reqD DT _ _ Hinv) as Hinv'. unfold reqD in Hinv'.
  pose proof (req_trans _ _ _ (req_sym _ _ Hfront) Hinv') as Hcmp.
  rewrite nfR_maybe in Hcmp.
  destruct (is_abs (apT S2 P') && rlacksD DT l (nfR DT (apR S2 R2'))) eqn:Eb; cbv iota in Hcmp.
  - exfalso. apply andb_prop in Eb as [_ Hl].
    pose proof (req_rlacksD _ _ Hcmp DT l) as H2. cbn [rlacksD] in H2.
    rewrite Nat.eqb_refl, Hna, Hl in H2. discriminate H2.
  - destruct (row_cancel _ _ _ _ _ _ _ Hcmp) as [Hr Hc].
    exists P', T', R2', s0, D0, n1, S2.
    refine (conj eq_refl (conj HK2 (conj Hn (conj Hd2 (conj Hf1 (conj Hf2 _)))))).
    destruct Hc as [[Hp Ht] | [Hp _]].
    + refine (conj _ (conj _ (conj _ HCov))).
      * assert (Hu : teqD DT typ_Unit (apT S2 P')).
        { unfold teqD. cbn [nfT].
          exact (teq_trans _ _ _ (teq_sym _ _ (teq_teqD DT _ _ HP)) Hp). }
        exact (teqD_Unit_inv _ _ Hu).
      * exact (teq_sym _ _ Ht).
      * exact (req_sym _ _ Hr).
    + exfalso. rewrite Hp in Hna. discriminate Hna.
Qed.

(* ---- congruence of [teqD] under a substitution ---- *)

Fixpoint ngT (T : typ) : Prop :=
  match T with
  | typ_Arrow A B => ngT A /\ ngT B
  | typ_Record R => ngR R
  | typ_Grp _ _ => False
  | _ => True
  end
with ngR (R : row) : Prop :=
  match R with
  | row_Empty | row_Var _ => True
  | row_Ext _ T R' => ngT T /\ ngR R'
  | row_Maybe _ P T R' => ngT P /\ ngT T /\ ngR R'
  end.

Lemma ap_cong_onD : forall D S S',
  (forall T, pf T -> ngT T ->
     (forall x, x `in` ftv_typ T -> teqD D (sT S x) (sT S' x)) ->
     (forall q, q `in` frv_typ T -> reqD D (sR S q) (sR S' q)) ->
     teqD D (apT S T) (apT S' T)) /\
  (forall R, prf R -> ngR R ->
     (forall x, x `in` ftv_row R -> teqD D (sT S x) (sT S' x)) ->
     (forall q, q `in` frv_row R -> reqD D (sR S q) (sR S' q)) ->
     reqD D (apR S R) (apR S' R)).
Proof.
  intros D S S'. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; contradiction).
  - intros _ _ _ _. apply teqD_refl.
  - intros _ _ _ _. apply teqD_refl.
  - intros _ _ _ _. apply teqD_refl.
  - intros _ _ _ _. apply teqD_refl.
  - intros _ _ _ _. apply teqD_refl.
  - intros A IHA B IHB [HA HB] [GA GB] Hx Hq. apply teqD_Arrow;
      [ apply IHA; [ exact HA | exact GA | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHB; [ exact HB | exact GB | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros R IH HR GR Hx Hq. apply teqD_Record_reqD. exact (IH HR GR Hx Hq).
  - intros a _ _ Hx Hq. apply Hx. fsetdec.
  - intros _ _ _ _. apply reqD_refl.
  - intros r _ _ Hx Hq. apply Hq. fsetdec.
  - intros l T IHT R IHR [HT HR] [GT GR] Hx Hq. apply reqD_ext;
      [ apply IHT; [ exact HT | exact GT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact GR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [GP [GT GR]] Hx Hq. apply reqD_maybe;
      [ apply IHP; [ exact HP | exact GP | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHT; [ exact HT | exact GT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact GR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
Qed.

Lemma ap_factorD : forall D Sg S2 s T, pf T -> ngT T ->
  (forall x, x `in` ftv_typ T -> teqD D (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, q `in` frv_typ T -> reqD D (sR Sg q) (apR S2 (sR s q))) ->
  teqD D (apT Sg T) (apT S2 (apT s T)).
Proof.
  intros D Sg S2 s T HT GT Hx Hq. rewrite apT_comp.
  exact (proj1 (ap_cong_onD D Sg (scomp S2 s)) T HT GT Hx Hq).
Qed.

Lemma ap_factor_rowD : forall D Sg S2 s R, prf R -> ngR R ->
  (forall x, x `in` ftv_row R -> teqD D (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, q `in` frv_row R -> reqD D (sR Sg q) (apR S2 (sR s q))) ->
  reqD D (apR Sg R) (apR S2 (apR s R)).
Proof.
  intros D Sg S2 s R HR GR Hx Hq. rewrite apR_comp.
  exact (proj2 (ap_cong_onD D Sg (scomp S2 s)) R HR GR Hx Hq).
Qed.

(* ---- an absent front ---- *)

(* A row's normal form presents the label absent with the field [T0], or lacks it. *)
Definition AbsD (D : denv) (l : label) (T0 : typ) (Q : row) : Prop :=
  SurfA l T0 Q \/ rlacksD D l Q = true.

Lemma AbsD_of_reqD : forall D l T0 R0 X,
  reqD D X (row_Maybe l typ_Bool T0 R0) -> AbsD D l T0 (nfR D X).
Proof.
  intros D l T0 R0 X H. unfold reqD in H. rewrite nfR_maybe in H.
  destruct (is_abs typ_Bool && rlacksD D l (nfR D R0)) eqn:E; cbv iota in H.
  - right. apply andb_prop in E as [_ Hl]. rewrite (req_rlacksD _ _ H D l). exact Hl.
  - left. exists (nfR D R0). cbn [nfT] in H.
    exact (req_trans _ _ _ H (req_absf _ _ _ _)).
Qed.

Lemma AbsD_ext : forall D l T0 l' X Q, l' <> l -> AbsD D l T0 (row_Ext l' X Q) -> AbsD D l T0 Q.
Proof.
  intros D l T0 l' X Q Hne [H | H].
  - left. exact (SurfA_ext _ _ _ _ _ Hne H).
  - right. rewrite (rlacksD_ext_ne D l l' X Q (not_eq_sym Hne)) in H. exact H.
Qed.

Lemma AbsD_maybe_nf : forall D l T0 l' P X Q, l' <> l ->
  AbsD D l T0 (nfR D (row_Maybe l' P X Q)) -> AbsD D l T0 (nfR D Q).
Proof.
  intros D l T0 l' P X Q Hne H. rewrite nfR_maybe in H.
  destruct (is_abs P && rlacksD D l' (nfR D Q)) eqn:E; try rewrite E in H; cbv iota in H.
  - exact H.
  - destruct H as [H | H].
    + left. exact (SurfA_maybe _ _ _ _ _ _ Hne H).
    + right. rewrite (rlacksD_maybe_ne D l l' _ _ _ (not_eq_sym Hne)) in H. exact H.
Qed.

(* [rewrite_row_var_absent] with the image of the row variable replaced by a row [Z] that is
   [reqD] to it: [Z] is the normal form of the image when that presents the label absent,
   and the image behind the absent entry when the image lacks the label. *)
Lemma rewrite_row_var_absentZ : forall l av D n r D1 Sg T0 Z R0,
  DOk D n -> KR D D1 Sg -> AtomSetImpl.mem r av = false ->
  req Z (row_Maybe l typ_Bool T0 R0) -> reqD D1 (sR Sg r) Z -> rkok D1 (drk D r) Z ->
  (forall E F, Bnd E F Sg -> (forall x, x `in` ftv_row Z -> E x) /\ (forall q, q `in` frv_row Z -> F q)) ->
  (rk_lacks (drk D r) l = false -> sat D1 (rk_sort (drk D r)) T0) ->
  (forall E F, Bnd E F Sg -> (forall x, x `in` ftv_typ T0 -> E x) /\ (forall q, q `in` frv_typ T0 -> F q)) ->
  exists P' T' R' s0 D0 n1 S2,
    rewrite_row l av D (row_Var r) n = Some (P', T', R', s0, D0, n1) /\
    KR D0 D1 S2 /\ n <= n1 /\
    (forall x, (forall m, n <= m -> x <> ea m) -> sT Sg x = apT S2 (sT s0 x)) /\
    (forall q, (forall m, n <= m -> q <> ea m) -> reqD D1 (sR Sg q) (apR S2 (sR s0 q))) /\
    reqD D1 (sR Sg r) (row_Maybe l (apT S2 P') (apT S2 T') (apR S2 R')) /\ Cov Sg S2.
Proof.
  intros l av D n r D1 Sg T0 Z R0 Hd HK Hav Hreq HZ Hrk HZB Hfield HT0.
  set (Sg' := srupd Sg r Z).
  assert (HK' : KR D D1 Sg').
  { split; [ exact (proj1 HK) | ]. intros q. cbn [sR Sg' srupd].
    destruct (Atom.eq_dec q r) as [->|Hne]; [ exact Hrk | exact (proj2 HK q) ]. }
  assert (HreqS : req (sR Sg' r) (row_Maybe l typ_Bool T0 R0))
    by (cbn [sR Sg' srupd]; rewrite dec_same; exact Hreq).
  pose proof (proj2 er_teq R0) as HR.
  assert (Hq : req (row_Maybe l typ_Bool T0 (erR R0)) (row_Maybe l typ_Bool T0 R0))
    by (apply req_maybe; [ apply teq_refl | apply teq_refl | exact HR ]).
  destruct (rewrite_row_var_complete l av D n r D1 Sg' typ_Bool T0 (erR R0) Hd HK' Hav
              (req_trans _ _ _ HreqS (req_sym _ _ Hq)) (fun H _ => Hfield H))
    as (P' & T' & R' & s0 & D0 & n1 & S2 & E & K & Hn & HP' & HT' & HR' & F1 & F2 & Hb).
  exists P', T', R', s0, D0, n1, S2.
  refine (conj E (conj K (conj Hn (conj _ (conj _ (conj _ _)))))).
  - intros x Hx. exact (F1 x Hx).
  - intros q Hq'. pose proof (F2 q Hq') as F.
    destruct (Atom.eq_dec q r) as [->|Hne].
    + eapply reqD_trans; [ exact HZ | apply req_reqD ]. cbn [sR Sg' srupd] in F. rewrite dec_same in F. exact F.
    + apply req_reqD. cbn [sR Sg' srupd] in F. rewrite (dec_diff _ _ _ _ _ Hne) in F. exact F.
  - rewrite HP', HT', HR'. eapply reqD_trans; [ exact HZ | apply req_reqD ].
    exact (req_trans _ _ _ Hreq (req_sym _ _ Hq)).
  - intros E0 F0 HB. pose proof (HZB E0 F0 HB) as [ZE ZF].
    refine (Hb E0 F0 (Bnd_srupd E0 F0 Sg r Z HB ZE ZF) _).
    destruct HB as (B1 & B2 & B3 & B4).
    pose proof (proj2 er_inv _ _ Hreq) as [Hf Hr]. cbn [erR is_abs] in Hf, Hr.
    cbn [ftv_row frv_row ftv_typ frv_typ] in Hf, Hr.
    pose proof (proj2 er_sub Z) as [Hs1 Hs2].
    pose proof (HT0 E0 F0 (conj B1 (conj B2 (conj B3 B4)))) as [HE HF].
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    + intros x Hx. simpl in Hx. fsetdec.
    + exact HE.
    + intros x Hx. apply ZE. apply Hs1. apply (proj2 (Hf x)). fsetdec.
    + intros x Hx. simpl in Hx. fsetdec.
    + exact HF.
    + intros x Hx. apply ZF. apply Hs2. apply (proj2 (Hr x)). fsetdec.
Qed.

(* The walk for an entry of [l] when [Sg] presents the label absent with the field [T0],
   up to [reqD]. *)
Theorem rewrite_row_specAD : forall l av R D n D1 Sg T0,
  DOk D n -> KR D D1 Sg ->
  (forall x, x `in` ftv_row R -> old n x) -> (forall q, q `in` frv_row R -> old n q) ->
  AbsD D1 l T0 (nfR D1 (apR Sg R)) ->
  (forall r, r `in` frv_row R -> rk_lacks (drk D r) l = false -> sat D1 (rk_sort (drk D r)) T0) ->
  (forall E F, Bnd E F Sg -> (forall x, x `in` ftv_typ T0 -> E x) /\ (forall q, q `in` frv_typ T0 -> F q)) ->
  prf R -> ngR R ->
  forall P' T' R' s0 D0 n1, rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  exists S2, KR D0 D1 S2 /\ n <= n1 /\ DOk D0 n1 /\
    (forall x, old n x -> teq (sT Sg x) (apT S2 (sT s0 x))) /\
    (forall q, old n q -> reqD D1 (sR Sg q) (apR S2 (sR s0 q))) /\
    reqD D1 (apR Sg R) (row_Maybe l (apT S2 P') (apT S2 T') (apR S2 R')) /\ Cov Sg S2.
Proof.
  intros l av R. induction R as [ | r | l' T' R IHR | l' P1 T' R IHR ];
    intros D n D1 Sg T0 Hd HK Hx Hq HA HF HT0 HR GR P' T1 R' s0 D0 n1 E.
  - cbn [rewrite_row] in E. inversion E; subst P' T1 R' s0 D0 n1. clear E.
    set (S2 := supd Sg (ea n) T0).
    assert (Hea : D (ea n) = k_Any) by exact (DOk_ea D n n Hd (le_n n)).
    exists S2. fin5.
    + split.
      * intros a. cbn [sT S2 supd]. destruct (Atom.eq_dec a (ea n)) as [->|Hne].
        -- rewrite Hea. apply sat_any.
        -- exact (proj1 HK a).
      * intros q. cbn [sR S2 supd]. exact (proj2 HK q).
    + lia.
    + eapply DOk_mono; [ exact Hd | lia ].
    + intros x Hxo. cbn [sT sid idt apT ap_typ S2 supd].
      destruct (Atom.eq_dec x (ea n)) as [->|Hne]; [ exfalso; exact (Hxo n (le_n n) eq_refl) | apply teq_refl ].
    + intros q _. cbn [sR sid idr apR ap_row S2 supd]. apply reqD_refl.
    + cbn [apR ap_row apT ap_typ sT S2 supd]. rewrite dec_same.
      apply reqD_sym. apply reqD_absD. reflexivity.
    + intros E0 F0 HB. destruct (HT0 E0 F0 HB) as [HE HFr].
      exact (Bnd_supd E0 F0 Sg (ea n) T0 HB HE HFr).
  - destruct (rewrite_row_var_av _ _ _ _ _ _ E) as (av' & Hm & E').
    cbn [apR ap_row] in HA.
    assert (HZex : exists Z R0, req Z (row_Maybe l typ_Bool T0 R0) /\ reqD D1 (sR Sg r) Z /\
                     rkok D1 (drk D r) Z /\
                     (forall E F, Bnd E F Sg -> (forall x, x `in` ftv_row Z -> E x) /\
                                                (forall q, q `in` frv_row Z -> F q))).
    { destruct HA as [(R0 & Hq0) | Hl].
      - exists (nfR D1 (sR Sg r)), R0. refine (conj Hq0 (conj (reqD_nf _ _) (conj _ _))).
        + exact (rkok_reqD D1 _ _ _ (reqD_nf _ _) (proj2 HK r)).
        + intros E0 F0 (B1 & B2 & B3 & B4). destruct (proj2 (nf_fv_mut D1) (sR Sg r)) as [N1 N2].
          split; intros y Hy; [ apply (B3 r y); apply N1; exact Hy | apply (B4 r y); apply N2; exact Hy ].
      - rewrite nf_rlacksD in Hl.
        exists (row_Maybe l typ_Bool T0 (sR Sg r)), (sR Sg r).
        refine (conj (req_refl _) (conj _ (conj _ _))).
        + apply reqD_sym. exact (reqD_absD D1 l T0 _ Hl).
        + destruct (proj2 HK r) as [Hs Hlk]. split; [ exact (conj (or_introl eq_refl) Hs) | ].
          intros l0 Hl0. specialize (Hlk l0 Hl0). cbn [rlacksD].
          destruct (Nat.eqb l0 l) eqn:Ee; [ | exact Hlk ].
          apply Nat.eqb_eq in Ee. subst l0. cbn [is_abs andb]. exact Hl.
        + intros E0 F0 HB. destruct (HT0 E0 F0 HB) as [HE HFr]. destruct HB as (B1 & B2 & B3 & B4). split.
          * intros y Hy. assert (Hy' : y `in` ftv_typ T0 \/ y `in` ftv_row (sR Sg r)) by (simpl in Hy; fsetdec).
            destruct Hy' as [H|H]; [ exact (HE y H) | exact (B3 r y H) ].
          * intros y Hy. assert (Hy' : y `in` frv_typ T0 \/ y `in` frv_row (sR Sg r)) by (simpl in Hy; fsetdec).
            destruct Hy' as [H|H]; [ exact (HFr y H) | exact (B4 r y H) ]. }
    destruct HZex as (Z & R0 & Hreq & HZ & Hrk & HZB).
    destruct (rewrite_row_var_absentZ l av' D n r D1 Sg T0 Z R0 Hd HK Hm Hreq HZ Hrk HZB
                (HF r ltac:(simpl; fsetdec)) HT0)
      as (P1 & T2 & R1 & s1 & D2 & n2 & S2 & E2 & HK2 & Hn & Hs1 & Hs2 & Hinv & Hcov).
    rewrite E2 in E'. inversion E'; subst P1 T2 R1 s1 D2 n2. clear E'.
    exists S2. fin5.
    + exact HK2.
    + exact Hn.
    + cbn [rewrite_row] in E2. rewrite Hm in E2. cbn zeta in E2.
      destruct (rk_lacks (drk D r) l); inversion E2; subst.
      * apply DOk_two. exact Hd.
      * apply DOk_three. exact Hd.
    + intros x Hxo. rewrite (Hs1 x Hxo). apply teq_refl.
    + intros q Hqo. exact (Hs2 q Hqo).
    + cbn [apR ap_row]. exact Hinv.
    + exact Hcov.
  - cbn [rewrite_row] in E. destruct (Nat.eqb l l') eqn:Ell.
    + apply Nat.eqb_eq in Ell. subst l'. inversion E; subst. clear E.
      exists Sg. fin5; try assumption; try apply le_n; try apply Cov_refl.
      * intros x _. cbn [sT sid idt apT ap_typ]. apply teq_refl.
      * intros q _. cbn [sR sid idr apR ap_row]. apply reqD_refl.
      * cbn [apR ap_row apT ap_typ]. apply req_reqD. apply req_sym. apply req_pre.
    + apply Nat.eqb_neq in Ell.
      destruct (rewrite_row l av D R n) as [[[[[[P0 T1'] R3] s] D2] n2] | ] eqn:E1;
        [ | discriminate ].
      inversion E; subst P' T1 R' s0 D0 n1. clear E.
      destruct HR as [HT HR']. destruct GR as [GT GR'].
      cbn [apR ap_row] in HA. rewrite nfR_ext in HA.
      pose proof (AbsD_ext _ _ _ _ _ _ (not_eq_sym Ell) HA) as Hs.
      destruct (IHR D n D1 Sg T0 Hd HK
                  (fun x Hx' => Hx x ltac:(simpl; fsetdec)) (fun q Hq' => Hq q ltac:(simpl; fsetdec))
                  Hs (fun r Hr => HF r ltac:(simpl; fsetdec)) HT0 HR' GR' P0 T1' R3 s D2 n2 E1)
        as (S2 & HK2 & Hn & Hd2 & Hf1 & Hf2 & Hinv & HCov).
      exists S2. fin5; try assumption.
      cbn [apR ap_row]. eapply reqD_trans.
      { apply reqD_ext; [ | exact Hinv ].
        apply (ap_factorD D1 Sg S2 s T' HT GT);
          [ intros x Hx'; apply teq_teqD; apply Hf1; apply Hx; simpl; fsetdec
          | intros q Hq'; apply Hf2; apply Hq; simpl; fsetdec ]. }
      apply req_reqD. apply req_sym. apply req_swap_em. exact Ell.
  - cbn [rewrite_row] in E. destruct (Nat.eqb l l') eqn:Ell.
    + apply Nat.eqb_eq in Ell. subst l'. inversion E; subst. clear E.
      exists Sg. fin5; try assumption; try apply le_n; try apply Cov_refl.
      * intros x _. cbn [sT sid idt apT ap_typ]. apply teq_refl.
      * intros q _. cbn [sR sid idr apR ap_row]. apply reqD_refl.
      * cbn [apR ap_row]. apply reqD_refl.
    + apply Nat.eqb_neq in Ell.
      destruct (rewrite_row l av D R n) as [[[[[[P0 T1'] R3] s] D2] n2] | ] eqn:E1;
        [ | discriminate ].
      inversion E; subst P' T1 R' s0 D0 n1. clear E.
      destruct HR as [HP [HT HR']]. destruct GR as [GP [GT GR']].
      cbn [apR ap_row] in HA.
      pose proof (AbsD_maybe_nf _ _ _ _ _ _ _ (not_eq_sym Ell) HA) as Hs.
      destruct (IHR D n D1 Sg T0 Hd HK
                  (fun x Hx' => Hx x ltac:(simpl; fsetdec)) (fun q Hq' => Hq q ltac:(simpl; fsetdec))
                  Hs (fun r Hr => HF r ltac:(simpl; fsetdec)) HT0 HR' GR' P0 T1' R3 s D2 n2 E1)
        as (S2 & HK2 & Hn & Hd2 & Hf1 & Hf2 & Hinv & HCov).
      exists S2. fin5; try assumption.
      cbn [apR ap_row]. eapply reqD_trans.
      { apply reqD_maybe; [ | | exact Hinv ].
        - apply (ap_factorD D1 Sg S2 s P1 HP GP);
            [ intros x Hx'; apply teq_teqD; apply Hf1; apply Hx; simpl; fsetdec
            | intros q Hq'; apply Hf2; apply Hq; simpl; fsetdec ].
        - apply (ap_factorD D1 Sg S2 s T' HT GT);
            [ intros x Hx'; apply teq_teqD; apply Hf1; apply Hx; simpl; fsetdec
            | intros q Hq'; apply Hf2; apply Hq; simpl; fsetdec ]. }
      apply req_reqD. apply req_sym. apply req_swap_mm. exact Ell.
Qed.

(* What the unifier reads off the walk at an absent front. *)
Corollary rewrite_row_frontAD : forall l av R D n D1 Sg T0 R0,
  DOk D n -> KR D D1 Sg ->
  (forall x, x `in` ftv_row R -> old n x) -> (forall q, q `in` frv_row R -> old n q) ->
  reqD D1 (apR Sg R) (row_Maybe l typ_Bool T0 R0) ->
  (forall r, r `in` frv_row R -> rk_lacks (drk D r) l = false -> sat D1 (rk_sort (drk D r)) T0) ->
  (forall E F, Bnd E F Sg -> (forall x, x `in` ftv_typ T0 -> E x) /\ (forall q, q `in` frv_typ T0 -> F q)) ->
  prf R -> ngR R ->
  forall P' T' R' s0 D0 n1, rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  exists S2, KR D0 D1 S2 /\ n <= n1 /\ DOk D0 n1 /\
    (forall x, old n x -> teq (sT Sg x) (apT S2 (sT s0 x))) /\
    (forall q, old n q -> reqD D1 (sR Sg q) (apR S2 (sR s0 q))) /\
    reqD D1 (apR S2 R') R0 /\
    ((teq (apT S2 P') typ_Bool /\ teqD D1 (apT S2 T') T0) \/ is_abs (apT S2 P') = true) /\ Cov Sg S2.
Proof.
  intros l av R D n D1 Sg T0 R0 Hd HK Hx Hq Hreq HF HT0 HR GR P' T' R' s0 D0 n1 E.
  destruct (rewrite_row_specAD l av R D n D1 Sg T0 Hd HK Hx Hq (AbsD_of_reqD _ _ _ _ _ Hreq) HF HT0 HR GR
              P' T' R' s0 D0 n1 E)
    as (S2 & HK2 & Hn & Hd2 & Hf1 & Hf2 & Hinv & HCov).
  destruct (reqD_maybe_inv _ _ _ _ _ _ _ _ (reqD_trans _ _ _ _ (reqD_sym _ _ _ Hinv) Hreq)) as [Hr Hc].
  exists S2. refine (conj HK2 (conj Hn (conj Hd2 (conj Hf1 (conj Hf2 (conj Hr (conj _ HCov))))))).
  destruct Hc as [[Hp Ht] | [Hp _]]; [ | right; exact Hp ].
  left. refine (conj _ Ht). rewrite (teqD_Bool_inv _ _ (teqD_sym _ _ _ Hp)). apply teq_refl.
Qed.
