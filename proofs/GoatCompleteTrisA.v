(* Completeness of algorithm W, stage 7.8cq: the induction hypothesis with the re-choice set
   (docs/design/phase7-proof-plan.md, 7.8ca item (iii)).

   [TRISA v m k] is [TRIS v m k] at a finite set [AO] of atoms the caller allows to be
   re-chosen: old atoms, none a presence atom of the map, each occurring in the two inputs
   only below entries read absent ([Ao]).  It concludes at a re-choice [Sg'] of [Sg] on [AO]
   ([ReOk]).  At [AO = empty] a re-choice is [Sg] itself, so [TRISA] gives [TRIS]
   ([TRISA_TRIS]); the arms proved at [TRIS] keep their proofs.

   [Ptw_pull] is the twin of [PkgF_pull] for the simulation: [hsim] reads a substitution only
   at presence atoms ([hsim_re]), and [AoStep] keeps the later set off presence positions.
   [pull_step] is what an arm does after a recursive call that re-chose on [AO1]: pull the
   call's re-choice back through the arm's prefix step and compose.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteProgress.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteArm2E.
Require Import Goat.GoatCompletePeel.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatCompleteUnifyE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteRwE.
Require Import Goat.GoatCompleteRwF.
Require Import Stdlib.micromega.Lia.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteRechoose.
Require Import Goat.GoatCompleteMeasure.
Require Import Goat.GoatCompleteClash.

Lemma Ao_disj : forall DT AO Sg,
  (forall T, (forall x, x `in` AO -> x `notin` ftv_typ T /\ x `notin` frv_typ T) -> Ao DT AO Sg T) /\
  (forall R, (forall x, x `in` AO -> x `notin` ftv_row R /\ x `notin` frv_row R) -> AoR DT AO Sg R).
Proof.
  intros DT AO Sg. apply typ_row_mutind; cbn [Ao AoR]; try (intros; assumption); try (intros; exact I).
  - intros A IHA B IHB H. split; [ apply IHA | apply IHB ]; intros x Hx; destruct (H x Hx) as [H1 H2];
      cbn [ftv_typ frv_typ] in H1, H2; split; fsetdec.
  - intros R IH H. exact (IH H).
  - intros w A IH H. exact (IH H).
  - intros l T IHT R IHR H. split; [ apply IHT | apply IHR ]; intros x Hx; destruct (H x Hx) as [H1 H2];
      cbn [ftv_row frv_row] in H1, H2; split; fsetdec.
  - intros l P IHP T IHT R IHR H.
    refine (conj (IHP _) (conj (or_intror (IHT _)) (IHR _))); intros x Hx; destruct (H x Hx) as [H1 H2];
      cbn [ftv_row frv_row] in H1, H2; split; fsetdec.
Qed.

(* A step whose images of the old atoms outside [AO] avoid [AO'] carries [Ao] at [AO] to [Ao]
   at [AO']: an atom of [AO] sits only in fields read absent, and the step keeps those entries
   read absent.  [AO'] may be smaller than [AO] when the step moves atoms of [AO]. *)
Lemma Ao_ap : forall DT AO AO' Sg n s D' n' S2, PkgD DT Sg n s D' n' S2 ->
  (forall y, old n y -> y `notin` AO -> AoL AO' (sT s y)) ->
  (forall q, old n q -> AoR DT AO' S2 (sR s q)) ->
  (forall T, pf T -> atT n T -> Ao DT AO Sg T -> Ao DT AO' S2 (apT s T)) /\
  (forall R, prf R -> atR n R -> AoR DT AO Sg R -> AoR DT AO' S2 (apR s R)).
Proof.
  intros DT AO AO' Sg n s D' n' S2 Pk Hy Hq.
  assert (Lf : forall T, AoL AO' T -> Ao DT AO' S2 T) by (intros T H; exact (proj1 (Ao_disj DT AO' S2) T H)).
  assert (At : forall A B, ftv_typ A [<=] ftv_typ B -> frv_typ A [<=] frv_typ B -> atT n B -> atT n A).
  { intros A B Hf Hr [A1 A2]. split; intros z Hz; [ apply A1; apply Hf | apply A2; apply Hr ]; exact Hz. }
  assert (AtR : forall A B, ftv_row A [<=] ftv_row B -> frv_row A [<=] frv_row B -> atR n B -> atR n A).
  { intros A B Hf Hr [A1 A2]. split; intros z Hz; [ apply A1; apply Hf | apply A2; apply Hr ]; exact Hz. }
  assert (AtTR : forall A B, ftv_typ A [<=] ftv_row B -> frv_typ A [<=] frv_row B -> atR n B -> atT n A).
  { intros A B Hf Hr [A1 A2]. split; intros z Hz; [ apply A1; apply Hf | apply A2; apply Hr ]; exact Hz. }
  apply typ_row_mutind; cbn [Ao AoR pf prf].
  1-5: intros _ _ _; apply Lf; intros z _; split; cbn; fsetdec.
  - intros A IHA B IHB [PA PB] Ha [HA HB].
    change (Ao DT AO' S2 (apT s A) /\ Ao DT AO' S2 (apT s B)).
    split; [ apply IHA | apply IHB ]; try assumption; (eapply At; [ | | exact Ha ]); cbn [ftv_typ frv_typ]; fsetdec.
  - intros R IH HP Ha H. exact (IH HP Ha H).
  - intros x _ Ha H. apply Lf. apply Hy; [ apply (proj1 Ha); cbn [ftv_typ]; fsetdec | ].
    intros C. destruct (H x C) as [C1 _]. cbn [ftv_typ] in C1. fsetdec.
  - intros i C _ _. contradiction.
  - intros B _ C _ _. contradiction.
  - intros w A IH [HP _] Ha H. exact (IH HP Ha H).
  - intros _ _ _. exact I.
  - intros q _ Ha _. apply Hq. apply (proj2 Ha). cbn [frv_row]. fsetdec.
  - intros l T IHT R IHR [PT PR] Ha [HT HR].
    change (Ao DT AO' S2 (apT s T) /\ AoR DT AO' S2 (apR s R)).
    split; [ apply IHT | apply IHR ]; try assumption;
      [ eapply AtTR; [ | | exact Ha ] | eapply AtR; [ | | exact Ha ] ]; cbn [ftv_row frv_row]; fsetdec.
  - intros l P IHP T IHT R IHR (PP & PT & PR) Ha (HP & Hc & HR).
    assert (AP : atT n P) by (eapply AtTR; [ | | exact Ha ]; cbn [ftv_row frv_row]; fsetdec).
    assert (AT : atT n T) by (eapply AtTR; [ | | exact Ha ]; cbn [ftv_row frv_row]; fsetdec).
    assert (AR : atR n R) by (eapply AtR; [ | | exact Ha ]; cbn [ftv_row frv_row]; fsetdec).
    change (Ao DT AO' S2 (apT s P) /\
      ((is_abs (apT S2 (apT s P)) = true /\ rlacksD DT l (apR S2 (apR s R)) = true) \/ Ao DT AO' S2 (apT s T)) /\
      AoR DT AO' S2 (apR s R)).
    refine (conj (IHP PP AP HP) (conj _ (IHR PR AR HR))).
    destruct Hc as [[Hab Hl]|HT]; [ left | right; exact (IHT PT AT HT) ].
    rewrite <- (teqD_is_abs _ _ _ (pkg_facD_T DT Sg n s D' n' S2 P Pk PP AP)).
    rewrite <- (reqD_rlacksD _ _ _ l (pkg_facD_R DT Sg n s D' n' S2 R Pk PR AR)). exact (conj Hab Hl).
Qed.

(* A re-choice on [AO] keeps [Ao] at [AO] where no atom of [AO] is a presence. *)
Lemma Ao_re : forall DT AO S0 S1, ReAgree AO S0 S1 ->
  (forall T, NoPres AO T -> pf T -> psA S0 T -> Ao DT AO S0 T -> Ao DT AO S1 T) /\
  (forall R, NoPresR AO R -> prf R -> psAr S0 R -> AoR DT AO S0 R -> AoR DT AO S1 R).
Proof.
  intros DT AO S0 S1 Hre.
  apply typ_row_mutind; cbn [NoPres NoPresR tok rok pf prf psA psAr Ao AoR]; try (intros; assumption).
  - intros A IHA B IHB [OA OB] [FA FB] [PA PB] [HA HB]. exact (conj (IHA OA FA PA HA) (IHB OB FB PB HB)).
  - intros R IH O F P H. exact (IH O F P H).
  - intros w A IH O [F _] P H. exact (IH O F P H).
  - intros l T IHT R IHR [OT OR] [FT FR] [PT PR] [HT HR]. exact (conj (IHT OT FT PT HT) (IHR OR FR PR HR)).
  - intros l P _ T IHT R IHR (OP & OT & OR) (FP & FT & FR) (PP & PT & PR) (HP & Hc & HR).
    refine (conj _ (conj _ (IHR OR FR PR HR))).
    { destruct (presA_shape S0 P FP PP) as [->|[->|(v & -> & _)]]; exact HP. }
    destruct Hc as [[Hab Hl]|HT]; [ left | right; exact (IHT OT FT PT HT) ].
    split.
    + assert (E : is_abs (apT S1 P) = is_abs (apT S0 P)).
      { destruct P; try reflexivity. change (is_abs (sT S1 a) = is_abs (sT S0 a)). rewrite (proj1 Hre a OP).
        reflexivity. }
      rewrite E. exact Hab.
    + rewrite <- (reqD_rlacksD _ _ _ l (proj2 (ao_teqD DT AO S0 S1 Hre) R HR)). exact Hl.
Qed.

Lemma is_abs_nf : forall D S P, is_abs (apT S (nfT D P)) = is_abs (apT S P).
Proof. intros D S P. destruct P; reflexivity. Qed.

(* The normal form drops only entries, and reads each rest's lacks alike. *)
Lemma Ao_nf : forall DT AO (D : denv) S, rkres D DT (sR S) ->
  (forall T, Ao DT AO S T -> Ao DT AO S (nfT D T)) /\ (forall R, AoR DT AO S R -> AoR DT AO S (nfR D R)).
Proof.
  intros DT AO D S Hr. apply typ_row_mutind; cbn [nfT nfR Ao AoR]; try (intros; assumption).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros w A IH H. exact (IH H).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR (HP & Hc & HR).
    destruct (is_abs P && rlacksD D l (nfR D R)); [ exact (IHR HR) | ].
    cbn [AoR]. refine (conj (IHP HP) (conj _ (IHR HR))).
    destruct Hc as [[Hab Hl]|HT]; [ left | right; exact (IHT HT) ].
    rewrite is_abs_nf, (reqD_rlacksD _ _ _ l (proj2 (nf_ap_teqD DT D S Hr) R)). exact (conj Hab Hl).
Qed.

(* A rewrite that finds its label removes one entry, which keeps [Ao] of the rest. *)
Lemma Ao_rw : forall DT AO S l av D R n P' T' R' D0 n1,
  rewrite_row l av D R n = Some (P', T', R', sid, D0, n1) -> raw l R <> nil -> AoR DT AO S R ->
  AoR DT AO S R' /\ (forall l2, l2 <> l -> rlacksD DT l2 (apR S R) = true -> rlacksD DT l2 (apR S R') = true).
Proof.
  intros DT AO S l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' D0 n1 E Hr HA; cbn [rewrite_row raw] in E, Hr.
  - exfalso. exact (Hr eq_refl).
  - exfalso. exact (Hr eq_refl).
  - destruct HA as [HT HR]. destruct (Nat.eqb l l') eqn:Ell.
    + apply Nat.eqb_eq in Ell. subst l'. inversion E; subst. refine (conj HR _).
      intros l2 _ H. rewrite apR_Ext in H. cbn [rlacksD] in H. apply Bool.andb_true_iff in H as [_ H]. exact H.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      inversion E; subst. destruct (IH _ _ _ _ _ _ E1 Hr HR) as [I1 I2].
      rewrite apT_id. refine (conj (conj HT I1) _). intros l2 Hne H. rewrite apR_Ext in H |- *.
      cbn [rlacksD] in H |- *. apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. exact (I2 l2 Hne H2).
  - destruct HA as (HP & Hc & HR). destruct (Nat.eqb l l') eqn:Ell.
    + apply Nat.eqb_eq in Ell. subst l'. inversion E; subst. refine (conj HR _).
      intros l2 Hne H. rewrite apR_Maybe in H. cbn [rlacksD] in H.
      destruct (Nat.eqb l2 l) eqn:E2; [ apply Nat.eqb_eq in E2; contradiction | exact H ].
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      inversion E; subst. destruct (IH _ _ _ _ _ _ E1 Hr HR) as [I1 I2].
      assert (Hne : l' <> l) by (intros C; subst; rewrite Nat.eqb_refl in Ell; discriminate Ell).
      rewrite !apT_id. refine (conj (conj HP (conj _ I1)) _).
      * destruct Hc as [[Hab Hl]|HT]; [ left; exact (conj Hab (I2 l' Hne Hl)) | right; exact HT ].
      * intros l2 Hne2 H. rewrite apR_Maybe in H |- *. cbn [rlacksD] in H |- *.
        destruct (Nat.eqb l2 l'); [ apply Bool.andb_true_iff in H as [H1 H2]; rewrite H1; exact (I2 l2 Hne2 H2)
                                 | exact (I2 l2 Hne2 H) ].
Qed.

(* [Pos] keeps every atom outside the presence set off presence positions. *)
Lemma Pos_NoPres : forall (PA : atom -> Prop) AO, (forall x, x `in` AO -> ~ PA x) ->
  (forall T, Pos PA T -> NoPres AO T) /\ (forall R, PosR PA R -> NoPresR AO R).
Proof.
  intros PA AO H. apply typ_row_mutind; cbn [Pos PosR NoPres NoPresR tok rok]; try (intros; exact I).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH O. exact (IH O).
  - intros w A IH O. exact (IH O).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P _ T IHT R IHR (HP & HT & HR). refine (conj _ (conj (IHT HT) (IHR HR))).
    destruct P; try exact I. intros C. exact (H a C HP).
Qed.

Lemma ReOk_empty : forall DT D Sg Sg', ReOk DT empty D Sg Sg' ->
  (forall x, sT Sg' x = sT Sg x) /\ (forall q, sR Sg' q = sR Sg q).
Proof. intros DT D Sg Sg' (Ht & Hr & _ & _). split; [ intros x; apply Ht; fsetdec | exact Hr ]. Qed.

(* [PkgF] reads its base substitution only atom by atom. *)
Lemma PkgF_base : forall DT D Sg Sg' n s D' n' S2,
  (forall x, sT Sg' x = sT Sg x) -> (forall q, sR Sg' q = sR Sg q) ->
  PkgF DT D Sg' n s D' n' S2 -> PkgF DT D Sg n s D' n' S2.
Proof.
  intros DT D Sg Sg' n s D' n' S2 Ht Hr ((Pd & Kr & Rk & Lx & Lq) & Ax & Aq & Ds).
  destruct Pd as (Hle & Hd1 & Hw1 & Hk1 & Px & Pq & Cv).
  refine (conj (conj (conj Hle (conj Hd1 (conj Hw1 (conj Hk1 (conj _ (conj _ _)))))) (conj Kr (conj Rk (conj Lx Lq))))
            (conj Ax (conj Aq Ds))).
  - intros x Ox. destruct (Px x Ox) as (A1 & A2 & A3 & F). rewrite Ht in F. exact (conj A1 (conj A2 (conj A3 F))).
  - intros q Oq. destruct (Pq q Oq) as (A1 & A2 & A3 & F). rewrite Hr in F. exact (conj A1 (conj A2 (conj A3 F))).
  - intros P Q (B1 & B2 & B3 & B4). apply Cv. refine (conj _ (conj _ (conj _ _))).
    + intros z a Ha. rewrite Ht in Ha. exact (B1 z a Ha).
    + intros z q Hq. rewrite Ht in Hq. exact (B2 z q Hq).
    + intros r a Ha. rewrite Hr in Ha. exact (B3 r a Ha).
    + intros r q Hq. rewrite Hr in Hq. exact (B4 r q Hq).
Qed.

Lemma scomp_assocT : forall s3 s2 s1 x, sT (scomp (scomp s3 s2) s1) x = sT (scomp s3 (scomp s2 s1)) x.
Proof. intros s3 s2 s1 x. change (apT (scomp s3 s2) (sT s1 x) = apT s3 (apT s2 (sT s1 x))). rewrite apT_comp. reflexivity. Qed.

Lemma scomp_assocR : forall s3 s2 s1 q, sR (scomp (scomp s3 s2) s1) q = sR (scomp s3 (scomp s2 s1)) q.
Proof. intros s3 s2 s1 q. change (apR (scomp s3 s2) (sR s1 q) = apR s3 (apR s2 (sR s1 q))). rewrite apR_comp. reflexivity. Qed.

Section TrisA.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Lemma Ptw_base : forall D PA PA' ht ht' hr hr' n Sg Sg' s D' S2, (forall x, sT Sg' x = sT Sg x) ->
  Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 -> Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros D PA PA' ht ht' hr hr' n Sg Sg' s D' S2 Ht (Px & Pq & Pp). refine (conj Px (conj Pq _)).
  intros p Op Hp. destruct (Pp p Op Hp) as [Hi Ho]. refine (conj _ Ho). unfold PresImg in *. rewrite Ht in Hi.
  exact Hi.
Qed.

(* [Ptw] reads its step only atom by atom. *)
Lemma Ptw_ext : forall D PA PA' ht ht' hr hr' n Sg s s' D' S2,
  (forall x, sT s' x = sT s x) -> (forall q, sR s' q = sR s q) ->
  Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2 -> Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s' D' S2.
Proof.
  intros D PA PA' ht ht' hr hr' n Sg s s' D' S2 Et Er (Px & Pq & Pp). refine (conj _ (conj _ _)).
  - intros x Ox Hn. rewrite Et. exact (Px x Ox Hn).
  - intros q Oq. rewrite Er. exact (Pq q Oq).
  - intros p Op Hp. unfold PresImg. rewrite Et. exact (Pp p Op Hp).
Qed.

(* The simulation reads a substitution only at the presence atoms ([Prov]). *)
Lemma hsim_re : forall AO ht hr D S S', (forall p, p `notin` AO -> sT S' p = sT S p) ->
  (forall T G, NoPres AO T -> hsim E ht hr D DT Sd Sr S G T -> hsim E ht hr D DT Sd Sr S' G T) /\
  (forall R X, NoPresR AO R -> hsimR E ht hr D DT Sd Sr S X R -> hsimR E ht hr D DT Sd Sr S' X R).
Proof.
  intros AO ht hr D S S' Hs. apply typ_row_mutind; cbn [NoPres NoPresR tok rok hsim hsimR]; try (intros; assumption).
  - intros A IHA B IHB G [OA OB] (GA & GB & Hg & HA & HB). exists GA, GB. exact (conj Hg (conj (IHA _ OA HA) (IHB _ OB HB))).
  - intros R IH G O (GR & Hg & HR). exists GR. exact (conj Hg (IH _ O HR)).
  - intros w A IH G O (GA & Hg & HA). exists GA. exact (conj Hg (IH _ O HA)).
  - intros r X _ H. exact H.
  - intros l T IHT R IHR X [OT OR] (Hp & HT & HR). exact (conj Hp (conj (IHT _ OT HT) (IHR _ OR HR))).
  - intros l P _ T IHT R IHR X (OP & OT & OR) (Hi & HR). refine (conj _ (IHR _ OR HR)).
    intros Ha. destruct (Hi Ha) as (Hn & Hp & HT). refine (conj Hn (conj _ (IHT _ OT HT))).
    destruct P; try exact Hp. destruct Hp as [Hp1 (pi & phi & nu & Hh & Hl & Hm & Hd)].
    refine (conj Hp1 _). exists pi, phi, nu. refine (conj Hh (conj Hl (conj Hm _))). rewrite (Hs a OP). exact Hd.
Qed.

(* The twin of [PkgF_pull] for the simulation. *)
Lemma Ptw_pull : forall D PA PA' ht ht' hr hr' n Sg s D1 S2 AO AO1 S2',
  Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D1 S2 -> AoStep DT AO AO1 Sg n s S2 ->
  (forall x, x `in` AO -> ~ PA x) -> (forall x, x `in` AO1 -> ~ PA' x) -> ReOk DT AO1 D1 S2 S2' ->
  Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n (pull_sub AO Sg s S2') s D1 S2'.
Proof.
  intros D PA PA' ht ht' hr hr' n Sg s D1 S2 AO AO1 S2' (Px & Pq & Pp) (_ & _ & _ & Nx & Nq) HA HA1 (Rt & _ & _ & _).
  pose proof (hsim_re AO1 ht' hr' D1 S2 S2' Rt) as [HT HR].
  refine (conj _ (conj _ _)).
  - intros x Ox Hn. destruct (Px x Ox Hn) as [H1 H2]. exact (conj (HT _ _ (Nx x Ox) H1) H2).
  - intros q Oq. destruct (Pq q Oq) as [H1 H2]. exact (conj (HR _ _ (Nq q Oq) H1) H2).
  - intros p Op Hp. destruct (Pp p Op Hp) as [Hi Ho]. refine (conj _ Ho).
    assert (E1 : sT (pull_sub AO Sg s S2') p = sT Sg p).
    { cbn [pull_sub sT]. destruct (AtomSetImpl.mem p AO) eqn:Em; [ | reflexivity ].
      exfalso. exact (HA p (AtomSetImpl.mem_2 Em) Hp). }
    unfold PresImg in *. rewrite E1.
    destruct Hi as [Hi|[Hi|(p' & Ep & Hm & Hd)]]; [ left; exact Hi | right; left; exact Hi | right; right ].
    exists p'. refine (conj Ep (conj Hm _)). rewrite Ep in Ho. cbn [presok] in Ho.
    rewrite (Rt p' (fun C => HA1 p' C Ho)). exact Hd.
Qed.

(* An arm's prefix step, then a recursive call that concludes at a re-choice on [AO1] of the
   step's extension: the arm concludes at a re-choice on [AO] of its own substitution. *)
Lemma pull_step : forall (D : denv) Sg n s1 D1 n1 S2 AO AO1 PA PA1 PA2 ht ht1 ht2 hr hr1 hr2 S2' s2 D2 n2 S3,
  KR D DT Sg -> PkgF DT D Sg n s1 D1 n1 S2 -> Ptw E DT Sd Sr D PA PA1 ht ht1 hr hr1 n Sg s1 D1 S2 ->
  AoStep DT AO AO1 Sg n s1 S2 -> (forall x, x `in` AO -> ~ PA x) -> (forall x, x `in` AO1 -> ~ PA1 x) ->
  ReOk DT AO1 D1 S2 S2' -> PkgF DT D1 S2' n1 s2 D2 n2 S3 ->
  Ptw E DT Sd Sr D1 PA1 PA2 ht1 ht2 hr1 hr2 n1 S2' s2 D2 S3 ->
  exists Sg', ReOk DT AO D Sg Sg' /\ PkgF DT D Sg' n (scomp s2 s1) D2 n2 S3 /\
    Ptw E DT Sd Sr D PA PA2 ht ht2 hr hr2 n Sg' (scomp s2 s1) D2 S3.
Proof.
  intros D Sg n s1 D1 n1 S2 AO AO1 PA PA1 PA2 ht ht1 ht2 hr hr1 hr2 S2' s2 D2 n2 S3
    Hk Pk Pt St HA HA1 Ro Pk2 Pt2.
  destruct (PkgF_pull DT D Sg n s1 D1 n1 S2 AO AO1 S2' Hk Pk St Ro) as (R0 & Pk').
  pose proof (Ptw_pull D PA PA1 ht ht1 hr hr1 n Sg s1 D1 S2 AO AO1 S2' Pt St HA HA1 Ro) as Pt'.
  exists (pull_sub AO Sg s1 S2'). refine (conj R0 (conj (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk' Pk2) _)).
  eapply Ptw_comp; [ exact Hub | exact Pt' | exact Pk' | exact Pt2 | exact Pk2 ].
Qed.

(* The induction hypothesis at a re-choice set [AO]. *)
Definition TRISA (v m k : nat) : Prop :=
  (forall AO (D : denv) Sg T1 T2 n ht hr PA G,
    Below3 (nuT T1 T2) (tsz (apT Sg T1)) 0 v m k ->
    (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) -> Ao DT AO Sg T1 -> Ao DT AO Sg T2 ->
    DOk D n -> DsrtA D Sg -> KR D DT Sg ->
    pf T1 -> pf T2 -> atT n T1 -> atT n T2 -> psA Sg T1 -> psA Sg T2 ->
    af DT Sg T1 -> af DT Sg T2 -> ldT D Sg T1 -> ldT D Sg T2 -> EvT T1 -> EvT T2 ->
    teqD DT (apT Sg T1) (apT Sg T2) -> SimT E DT Sd Sr ht hr PA G D Sg T1 T2 ->
    exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
      Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\
      PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2) /\
  (forall AO (D : denv) Sg R1 R2 n ht hr PA GR,
    Below3 (nuR R1 R2) (rsz (apR Sg R1)) (rlen R1 + rlen R2) v m k ->
    (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) -> AoR DT AO Sg R1 -> AoR DT AO Sg R2 ->
    DOk D n -> DsrtA D Sg -> KR D DT Sg ->
    SpineNoBool R2 -> prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
    afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
    reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
    exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
      Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
      PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2).

Definition URFLSA (v m k : nat) : Prop := forall AO (D : denv) Sg R1 R2 n ht hr PA GR,
  nuR R1 R2 <= v -> (rsz (apR Sg R1) < m \/ (rsz (apR Sg R1) = m /\ rlen R1 + rlen R2 < k)) ->
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) -> AoR DT AO Sg R1 -> AoR DT AO Sg R2 ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2.

Lemma TRISA_URFLSA : forall v m k, TRISA v m k -> URFLSA v m k.
Proof.
  intros v m k [_ H] AO D Sg R1 R2 n ht hr PA GR Hv Hlt. apply (H AO D Sg R1 R2 n ht hr PA GR). unfold Below3.
  destruct (PeanoNat.Nat.eq_dec (nuR R1 R2) v) as [->|Hne]; [ right; split; [ reflexivity | ] | left ].
  - destruct Hlt as [Hlt|[-> Hk]]; [ left; exact Hlt | right; split; [ reflexivity | exact Hk ] ].
  - lia.
Qed.

(* At the empty set a re-choice is the substitution itself. *)
Lemma TRISA_TRIS : forall v m k, TRISA v m k -> TRIS DT E Sd Sr v m k.
Proof.
  intros v m k [HT HR].
  assert (O0 : forall n x, x `in` empty -> old n x) by (intros n x C; exfalso; fsetdec).
  assert (P0 : forall (PA : atom -> Prop) x, x `in` empty -> ~ PA x) by (intros PA x C; exfalso; fsetdec).
  assert (A0 : forall Sg, (forall T, Ao DT empty Sg T) /\ (forall R, AoR DT empty Sg R)).
  { intros Sg. split; [ intros T; apply (proj1 (Ao_disj DT empty Sg)) | intros R; apply (proj2 (Ao_disj DT empty Sg)) ];
      intros x C; exfalso; fsetdec. }
  split.
  - intros D Sg T1 T2 n ht hr PA G Hb Hd Hs Hk H1 H2 A1 A2 P1 P2 F1 F2 L1 L2 E1 E2 Heq HS.
    destruct (HT empty D Sg T1 T2 n ht hr PA G Hb (O0 n) (P0 PA) (proj1 (A0 Sg) T1) (proj1 (A0 Sg) T2)
                Hd Hs Hk H1 H2 A1 A2 P1 P2 F1 F2 L1 L2 E1 E2 Heq HS)
      as (Sg' & s & D' & n' & S2 & ht' & hr' & PA' & Ro & St & Pk & Pt).
    destruct (ReOk_empty _ _ _ _ Ro) as [Et Er].
    exists s, D', n', S2, ht', hr', PA'.
    exact (conj St (conj (PkgF_base DT D Sg Sg' n s D' n' S2 Et Er Pk) (Ptw_base _ _ _ _ _ _ _ _ Sg Sg' _ _ _ Et Pt))).
  - intros D Sg R1 R2 n ht hr PA GR Hb Hd Hs Hk Hsn H1 H2 A1 A2 P1 P2 F1 F2 L1 L2 E1 E2 Heq HS.
    destruct (HR empty D Sg R1 R2 n ht hr PA GR Hb (O0 n) (P0 PA) (proj2 (A0 Sg) R1) (proj2 (A0 Sg) R2)
                Hd Hs Hk Hsn H1 H2 A1 A2 P1 P2 F1 F2 L1 L2 E1 E2 Heq HS)
      as (Sg' & s & D' & n' & S2 & ht' & hr' & PA' & Ro & St & Pk & Pt).
    destruct (ReOk_empty _ _ _ _ Ro) as [Et Er].
    exists s, D', n', S2, ht', hr', PA'.
    exact (conj St (conj (PkgF_base DT D Sg Sg' n s D' n' S2 Et Er Pk) (Ptw_base _ _ _ _ _ _ _ _ Sg Sg' _ _ _ Et Pt))).
Qed.

End TrisA.
