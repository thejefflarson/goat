(* Completeness of algorithm W, stage 7.9g3: what the generalizing [let] reads of the run's
   context and of the images (docs/archive/phase7-proof-plan.md).

   - [nv_ps]: a type with no presence variable has every entry present under every substitution.
   - [pf_img]: the images of the atoms and rows of a type whose image is in the fragment are in
     the fragment.  The comparison scheme a [let] builds from the run reads each image
     [erT (sT S b)] of an atom of the bound term's type, and it needs those images in the
     fragment; this derives that from the type's own image, so the state carries no clause for it.
   - [CIP_frozen]: the derivation's context holds every atom the representatives of the images of
     the run's context mention ([CIT_frozen], Completeness/Conversion/Context.v, over [CIP]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Unifier.Sorts.
Require Import Goat.Completeness.Conversion.Representatives.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.Schemes.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Soundness.ContextSubst.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma nv_ps : forall S, (forall T, nv_no_presence_unifier T -> ps S T) /\ (forall R, nvr R -> psr S R).
Proof.
  intros S. apply typ_row_mutind; cbn [nv_no_presence_unifier nvr ps psr]; try (intros; exact I); try (intros; contradiction).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH HR. exact (IH HR).
  - intros w A IH HA. exact (IH HA).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [-> [HT HR]]. exact (conj eq_refl (conj (IHT HT) (IHR HR))).
Qed.

Lemma pf_img : forall S,
  (forall T, pf T -> ps S T -> pf (erT (apT S T)) ->
     (forall x, x `in` ftv_typ T -> pf (erT (sT S x))) /\ (forall r, r `in` frv_typ T -> prf (erR (sR S r)))) /\
  (forall R, prf R -> psr S R -> prf (erR (apR S R)) ->
     (forall x, x `in` ftv_row R -> pf (erT (sT S x))) /\ (forall r, r `in` frv_row R -> prf (erR (sR S r)))).
Proof.
  intros S. apply typ_row_mutind; cbn [pf prf ps psr]; try (intros; contradiction);
    try (intros _ _ _; split; intros y Hy; simpl in Hy; exfalso; revert Hy; fsetdec; fail).
  - intros A IHA B IHB [PA PB] [SA SB] H. rewrite apT_Arrow in H. cbn [erT pf] in H. destruct H as [H1 H2].
    destruct (IHA PA SA H1) as [A1 A2]. destruct (IHB PB SB H2) as [B1 B2]. cbn [ftv_typ frv_typ]. split.
    + intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A1 y Hy) | exact (B1 y Hy) ].
    + intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A2 y Hy) | exact (B2 y Hy) ].
  - intros R IH PR SR H. change (apT S (typ_Record R)) with (typ_Record (apR S R)) in H.
    cbn [erT pf] in H. exact (IH PR SR H).
  - intros a _ _ H. rewrite apT_Var in H. cbn [ftv_typ frv_typ]. split.
    + intros y Hy. apply AtomSetFacts.singleton_iff in Hy. subst y. exact H.
    + intros y Hy. exfalso. revert Hy. fsetdec.
  - intros w A IH [PA Hn] SA H. change (apT S (typ_Grp w A)) with (typ_Grp w (apT S A)) in H.
    cbn [erT pf] in H. exact (IH PA SA (proj1 H)).
  - intros r _ _ H. change (apR S (row_Var r)) with (sR S r) in H. cbn [ftv_row frv_row]. split.
    + intros y Hy. exfalso. revert Hy. fsetdec.
    + intros y Hy. apply AtomSetFacts.singleton_iff in Hy. subst y. exact H.
  - intros l T IHT R IHR [PT PR] [ST SR] H.
    change (apR S (row_Ext l T R)) with (row_Ext l (apT S T) (apR S R)) in H. cbn [erR prf] in H. destruct H as [H1 H2].
    destruct (IHT PT ST H1) as [A1 A2]. destruct (IHR PR SR H2) as [B1 B2]. cbn [ftv_row frv_row]. split.
    + intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A1 y Hy) | exact (B1 y Hy) ].
    + intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A2 y Hy) | exact (B2 y Hy) ].
  - intros l P IHP T IHT R IHR [PP [PT PR]] [SP [ST SR]] H.
    change (apR S (row_Maybe l P T R)) with (row_Maybe l (apT S P) (apT S T) (apR S R)) in H.
    cbn [erR] in H.
    assert (Hna : is_abs (apT S P) = false) by (rewrite SP; reflexivity).
    rewrite Hna in H. cbn [prf] in H. destruct H as [_ [H2 H3]].
    destruct (IHT PT ST H2) as [A1 A2]. destruct (IHR PR SR H3) as [B1 B2].
    destruct (pres_shape S P PP SP) as [-> | (v & -> & Hv)].
    + cbn [ftv_row frv_row ftv_typ frv_typ]. split.
      * intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exfalso; revert Hy; fsetdec | ].
        apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A1 y Hy) | exact (B1 y Hy) ].
      * intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exfalso; revert Hy; fsetdec | ].
        apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A2 y Hy) | exact (B2 y Hy) ].
    + cbn [ftv_row frv_row ftv_typ frv_typ]. split.
      * intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
        -- apply AtomSetFacts.singleton_iff in Hy. subst y. rewrite Hv. exact I.
        -- apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A1 y Hy) | exact (B1 y Hy) ].
      * intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
        -- exfalso. revert Hy. fsetdec.
        -- apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (A2 y Hy) | exact (B2 y Hy) ].
Qed.

(* The derivation's context holds every atom the representatives of the images of the run's
   context mention.  The run's context has bodies in the fragment with no presence variable, so
   every entry is present under every substitution. *)
Lemma CIP_frozen : forall Pt (D1 : denv) Sg G1 G n, CIP Pt D1 Sg G1 G -> GOkP n G -> GNvP G ->
  (forall a, a `in` ftv_ctx G -> EvT (sT Sg a)) -> (forall r, r `in` frv_ctx G -> EvR (sR Sg r)) ->
  frozenE Sg G G1.
Proof.
  intros Pt D1 Sg G1 G n H. induction H as [|[x s1] [y sc] G1 G [Hk Hrel] _ IH]; intros HO HN HEt HEr.
  - split; intros a Ha; simpl in Ha; exfalso; revert Ha; fsetdec.
  - inversion HO as [|b G' (Hw & Hpf & _ & _) HO' Eb]; subst.
    inversion HN as [|b2 G2 Hnv HN' Eb2]; subst. simpl in *. subst y.
    destruct (IH HO' HN' (fun a Ha => HEt a (proj2 (AtomSetFacts.union_iff _ _ _) (or_intror Ha)))
                    (fun r Ha => HEr r (proj2 (AtomSetFacts.union_iff _ _ _) (or_intror Ha)))) as [IH1 IH2].
    assert (Hps : ps Sg (s_body sc)) by exact (proj1 (nv_ps Sg) _ Hnv).
    assert (Head : (forall a, a `in` ftv_sch sc ->
                      ftv_typ (erT (sT Sg a)) [<=] ftv_ctx ((fst (x, s1) ~ s1) ++ G1) /\
                      frv_typ (erT (sT Sg a)) [<=] frv_ctx ((fst (x, s1) ~ s1) ++ G1)) /\
                   (forall r, r `in` frv_sch sc ->
                      ftv_row (erR (sR Sg r)) [<=] ftv_ctx ((fst (x, s1) ~ s1) ++ G1) /\
                      frv_row (erR (sR Sg r)) [<=] frv_ctx ((fst (x, s1) ~ s1) ++ G1))).
    { cbn [fst]. destruct Hrel as [(T1 & T & E1 & E2 & Ht)|Hsch].
      - subst s1 sc. cbn [snd s_body s_tq sch_mono] in Hpf, Hps.
        destruct (vis_of_ps Sg T T1 Hpf Hps Ht) as [Hv1 Hv2].
        assert (Hsub1 : ftv_typ T1 [<=] ftv_ctx ((x ~ sch_mono T1) ++ G1))
          by (intros y Hy; simpl; apply AtomSetFacts.union_iff; left; apply (proj2 (ftv_sch_mono _ y)); exact Hy).
        assert (Hsub2 : frv_typ T1 [<=] frv_ctx ((x ~ sch_mono T1) ++ G1))
          by (intros y Hy; simpl; apply AtomSetFacts.union_iff; left; unfold frv_sch; cbn [sch_mono s_body s_rq];
              apply AtomSetFacts.diff_iff; split; [ exact Hy | fsetdec ]).
        pose proof (proj1 er_sub T1) as (Er1 & Er2).
        split.
        + intros a Ha. apply (proj1 (ftv_sch_mono T a)) in Ha. destruct (Hv1 a Ha) as [A B]. split;
            [ intros y Hy; apply Hsub1; apply Er1; apply A; exact Hy | intros y Hy; apply Hsub2; apply Er2; apply B; exact Hy ].
        + intros r Hr0. unfold frv_sch in Hr0. cbn [sch_mono s_body s_rq] in Hr0.
          apply AtomSetFacts.diff_iff in Hr0 as [Hr0 _]. destruct (Hv2 r Hr0) as [A B]. split;
            [ intros y Hy; apply Hsub1; apply Er1; apply A; exact Hy | intros y Hy; apply Hsub2; apply Er2; apply B; exact Hy ].
      - destruct Hsch as (A & B & _).
        pose proof (er_ap_sub (sfixS sc Sg)) as (Hap & _).
        assert (Hps' : ps (sfixS sc Sg) (s_body sc)) by exact (proj1 (nv_ps _) _ Hnv).
        pose proof (proj1 (er_ap_sub_frv (sfixS sc Sg)) (s_body sc) Hpf Hps') as (Fa & Fr).
        pose proof (Hap (s_body sc) Hpf Hps') as (Ta & Tr).
        destruct Hw as (Hq & Hqr & _).
        split.
        + intros a Ha. unfold ftv_sch in Ha. apply AtomSetFacts.diff_iff in Ha as [Haf Haq].
          assert (Hs' : sT (sfixS sc Sg) a = sT Sg a) by (apply sfixS_tout; exact Haq).
          pose proof (HEt a ltac:(simpl; apply AtomSetFacts.union_iff; left; unfold ftv_sch; apply AtomSetFacts.diff_iff; split; assumption)) as [Ev1 Ev2].
          pose proof (proj1 er_sub (sT Sg a)) as (Er1 & Er2).
          split.
          * intros c Hc. simpl. apply AtomSetFacts.union_iff. left. apply ftv_schE_sub.
            apply A. unfold ftv_schE. cbn [apS s_body s_tq]. apply AtomSetFacts.diff_iff. split.
            -- apply (Ta a Haf). rewrite Hs'. exact Hc.
            -- intro Hcq. exact (ev_od c (Ev1 c (Er1 c Hc)) (Hq c Hcq)).
          * intros c Hc. simpl. apply AtomSetFacts.union_iff. left. apply frv_schE_sub.
            apply B. unfold frv_schE. cbn [apS s_body s_rq]. apply AtomSetFacts.diff_iff. split.
            -- apply (Fa a Haf). rewrite Hs'. exact Hc.
            -- intro Hcq. exact (ev_od c (Ev2 c (Er2 c Hc)) (Hqr c Hcq)).
        + intros r Hr0. unfold frv_sch in Hr0. apply AtomSetFacts.diff_iff in Hr0 as [Hrf Hrq].
          assert (Hs' : sR (sfixS sc Sg) r = sR Sg r) by (apply sfixS_rout; exact Hrq).
          pose proof (HEr r ltac:(simpl; apply AtomSetFacts.union_iff; left; unfold frv_sch; apply AtomSetFacts.diff_iff; split; assumption)) as [Ev1 Ev2].
          pose proof (proj2 er_sub (sR Sg r)) as (Er1 & Er2).
          split.
          * intros c Hc. simpl. apply AtomSetFacts.union_iff. left. apply ftv_schE_sub.
            apply A. unfold ftv_schE. cbn [apS s_body s_tq]. apply AtomSetFacts.diff_iff. split.
            -- apply (Tr r Hrf). rewrite Hs'. exact Hc.
            -- intro Hcq. exact (ev_od c (Ev1 c (Er1 c Hc)) (Hq c Hcq)).
          * intros c Hc. simpl. apply AtomSetFacts.union_iff. left. apply frv_schE_sub.
            apply B. unfold frv_schE. cbn [apS s_body s_rq]. apply AtomSetFacts.diff_iff. split.
            -- apply (Fr r Hrf). rewrite Hs'. exact Hc.
            -- intro Hcq. exact (ev_od c (Ev2 c (Er2 c Hc)) (Hqr c Hcq)). }
    destruct Head as [Hd1 Hd2].
    split.
    + intros a Ha. simpl in Ha. apply AtomSetFacts.union_iff in Ha as [Ha|Ha].
      * destruct (Hd1 a Ha) as [A B]. split;
          [ intros c Hc; exact (A c Hc) | intros c Hc; exact (B c Hc) ].
      * destruct (IH1 a Ha) as [A B]. split;
          [ intros c Hc; simpl; apply AtomSetFacts.union_iff; right; exact (A c Hc)
          | intros c Hc; simpl; apply AtomSetFacts.union_iff; right; exact (B c Hc) ].
    + intros r Hr0. simpl in Hr0. apply AtomSetFacts.union_iff in Hr0 as [Hr0|Hr0].
      * destruct (Hd2 r Hr0) as [A B]. split;
          [ intros c Hc; exact (A c Hc) | intros c Hc; exact (B c Hc) ].
      * destruct (IH2 r Hr0) as [A B]. split;
          [ intros c Hc; simpl; apply AtomSetFacts.union_iff; right; exact (A c Hc)
          | intros c Hc; simpl; apply AtomSetFacts.union_iff; right; exact (B c Hc) ].
Qed.
