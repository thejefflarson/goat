(* Completeness of algorithm W, stage 7.8cs: the re-choice set a step passes on
   (docs/design/phase7-proof-plan.md, 7.8cr "Next").

   An arm that runs a step [s] (at base [B], extension [S2]) and then a recursive call hands
   the call the set [AOk AO B s A Q]: the atoms of [AO] that [B] reads as scalars, that [s]
   leaves alone, and that sit in no image of an atom of the step's inputs ([A], [Q]) other
   than one [AO] re-chooses itself.  [AOk_step] shows this is what [pull_step] and [Ao_ap]
   ask: [AoStep], the new set old and off the presence set after the step, and images of
   atoms outside [AO] that avoid it.  An atom the step joins to a live one is left out,
   since it is live from then on.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Stdlib.micromega.Lia.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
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
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteArmAD.
Require Import Goat.GoatCompleteArm2E.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompletePeel.
Require Import Goat.GoatCompleteProgress.
Require Import Goat.GoatCompleteRecE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsCut.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsBind.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatLoopsLeaf.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatCompleteMeasure.
Require Import Goat.GoatCompleteAcE.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteFsB.
Require Import Goat.GoatCompleteClash.
Require Import Goat.GoatCompleteVarLeaf.
Require Import Goat.GoatCompleteRechoose.
Require Import Goat.GoatCompleteTrisA.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteFcStep.
Require Import Goat.GoatCompleteFcLeaf.
Require Import Goat.GoatCompleteFcArm.
Require Import Goat.GoatCompleteClashArm.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatCompleteUnifyE.
Require Import Goat.GoatCompleteRwE.
Require Import Goat.GoatCompleteRwF.
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompleteCtx.

Definition avoidT (z : atom) (T : typ) : bool :=
  negb (AtomSetImpl.mem z (ftv_typ T)) && negb (AtomSetImpl.mem z (frv_typ T)).

Definition avoidR (z : atom) (R : row) : bool :=
  negb (AtomSetImpl.mem z (ftv_row R)) && negb (AtomSetImpl.mem z (frv_row R)).

Definition keepb (AO : atoms) (B s : sub) (A Q : atoms) (z : atom) : bool :=
  is_scalar_typ (sT B z) && fixb s z &&
  AtomSetImpl.for_all (fun x => (AtomSetImpl.mem x AO && is_scalar_typ (sT B x)) || avoidT z (sT s x)) A &&
  AtomSetImpl.for_all (fun q => avoidR z (sR s q)) Q.

Definition AOk (AO : atoms) (B s : sub) (A Q : atoms) : atoms := AtomSetImpl.filter (keepb AO B s A Q) AO.

Lemma avoidT_true : forall z T, avoidT z T = true -> z `notin` ftv_typ T /\ z `notin` frv_typ T.
Proof.
  intros z T H. unfold avoidT in H. apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.negb_true_iff in H1, H2. split; intros C; apply AtomSetImpl.mem_1 in C; congruence.
Qed.

Lemma avoidR_true : forall z R, avoidR z R = true -> z `notin` ftv_row R /\ z `notin` frv_row R.
Proof.
  intros z R H. unfold avoidR in H. apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.negb_true_iff in H1, H2. split; intros C; apply AtomSetImpl.mem_1 in C; congruence.
Qed.

Lemma for_all_in : forall (f : atom -> bool) A x, AtomSetImpl.for_all f A = true -> x `in` A -> f x = true.
Proof.
  intros f A x H Hx. exact (AtomSetImpl.for_all_2 (s := A) (f := f) (fun a b E => f_equal f E) H Hx).
Qed.

Lemma AOk_in : forall AO B s A Q z, z `in` AOk AO B s A Q ->
  z `in` AO /\ scalar_of (sT B z) /\ sT s z = typ_Var z /\
  (forall x, x `in` A -> (x `in` AO /\ scalar_of (sT B x)) \/ (z `notin` ftv_typ (sT s x) /\ z `notin` frv_typ (sT s x))) /\
  (forall q, q `in` Q -> z `notin` ftv_row (sR s q) /\ z `notin` frv_row (sR s q)).
Proof.
  intros AO B s A Q z Hz. apply filter_in in Hz as [Hz Hk]. unfold keepb in Hk.
  apply Bool.andb_true_iff in Hk as [Hk HQ]. apply Bool.andb_true_iff in Hk as [Hk HA].
  apply Bool.andb_true_iff in Hk as [Hs Hf].
  refine (conj Hz (conj (is_scalar _ Hs) (conj (fixb_true _ _ Hf) (conj _ _)))).
  - intros x Hx. pose proof (for_all_in _ _ x HA Hx) as Hb. apply Bool.orb_true_iff in Hb as [Hb|Hb].
    + left. apply Bool.andb_true_iff in Hb as [H1 H2]. exact (conj (AtomSetImpl.mem_2 H1) (is_scalar _ H2)).
    + right. exact (avoidT_true _ _ Hb).
  - intros q Hq. exact (avoidR_true _ _ (for_all_in _ _ q HQ Hq)).
Qed.

Lemma AOk_sub : forall AO B s A Q, AOk AO B s A Q [<=] AO.
Proof. intros AO B s A Q z Hz. exact (proj1 (AOk_in _ _ _ _ _ z Hz)). Qed.

(* An atom of [AO] that the step keeps is in the set. *)
Lemma AOk_keep : forall AO B s A Q z, z `in` AO -> scalar_of (sT B z) -> sT s z = typ_Var z ->
  (forall x, x `in` A -> (x `in` AO /\ scalar_of (sT B x)) \/ (z `notin` ftv_typ (sT s x) /\ z `notin` frv_typ (sT s x))) ->
  (forall q, q `in` Q -> z `notin` ftv_row (sR s q) /\ z `notin` frv_row (sR s q)) ->
  z `in` AOk AO B s A Q.
Proof.
  intros AO B s A Q z Hz Hs Hf HA HQ. apply filter_in. refine (conj Hz _). unfold keepb.
  rewrite (scalar_is _ Hs), (fixb_var _ _ Hf). cbn [andb].
  apply Bool.andb_true_iff. split; apply AtomSetImpl.for_all_1; try (intros a b ->; reflexivity).
  - intros x Hx. apply Bool.orb_true_iff. destruct (HA x Hx) as [[H1 H2]|[H1 H2]].
    + left. rewrite (AtomSetImpl.mem_1 H1), (scalar_is _ H2). reflexivity.
    + right. unfold avoidT. apply Bool.andb_true_iff. split; apply Bool.negb_true_iff;
        apply AtomSetFacts.not_mem_iff; assumption.
  - intros q Hq. destruct (HQ q Hq) as [H1 H2]. unfold avoidR. apply Bool.andb_true_iff.
    split; apply Bool.negb_true_iff; apply AtomSetFacts.not_mem_iff; assumption.
Qed.

Lemma NoPres_disj : forall AO,
  (forall T, (forall z, z `in` AO -> z `notin` ftv_typ T) -> NoPres AO T) /\
  (forall R, (forall z, z `in` AO -> z `notin` ftv_row R) -> NoPresR AO R).
Proof.
  intros AO. apply typ_row_mutind; cbn [NoPres NoPresR tok rok ftv_typ ftv_row]; try (intros; exact I).
  - intros A IHA B IHB H. split; [ apply IHA | apply IHB ]; intros z Hz; specialize (H z Hz); fsetdec.
  - intros R IH H. exact (IH H).
  - intros w A IH H. exact (IH H).
  - intros l T IHT R IHR H. split; [ apply IHT | apply IHR ]; intros z Hz; specialize (H z Hz); fsetdec.
  - intros l P _ T IHT R IHR H. refine (conj _ (conj _ _)).
    + destruct P; try exact I. intros C. specialize (H a C). cbn [ftv_typ] in H. fsetdec.
    + apply IHT. intros z Hz. specialize (H z Hz). fsetdec.
    + apply IHR. intros z Hz. specialize (H z Hz). fsetdec.
Qed.

Section Thread.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

(* What a step owes the set it passes on. *)
Lemma AOk_step : forall AO (D : denv) B n s D1 n1 S2 A Q PA PA1 ht ht1 hr hr1,
  PkgF DT D B n s D1 n1 S2 -> Ptw E DT Sd Sr D PA PA1 ht ht1 hr hr1 n B s D1 S2 -> Base n n1 s A Q ->
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoStep DT AO (AOk AO B s A Q) B n s S2 /\
  (forall x, x `in` AOk AO B s A Q -> old n1 x) /\ (forall x, x `in` AOk AO B s A Q -> ~ PA1 x) /\
  (forall y, old n y -> y `notin` AO -> AoL (AOk AO B s A Q) (sT s y)) /\
  (forall q, old n q -> AoR DT (AOk AO B s A Q) S2 (sR s q)).
Proof.
  intros AO D B n s D1 n1 S2 A Q PA PA1 ht ht1 hr hr1 Pk Pt Bs HAo HAp.
  set (AO1 := AOk AO B s A Q).
  destruct Bs as (Hle & Fx & Fq & _ & _).
  pose proof (PkgF_PkgD DT _ _ _ _ _ _ _ Pk) as (_ & _ & _ & _ & Px & _).
  (* the image of an atom that [AO] does not re-choose avoids the new set *)
  assert (Av : forall x, old n x -> ~ (x `in` AO /\ scalar_of (sT B x)) -> x `notin` AO1 ->
            AoL AO1 (sT s x)).
  { intros x Ox Hno Hx z Hz. destruct (AOk_in _ _ _ _ _ z Hz) as (_ & _ & _ & HA & _).
    destruct (AtomSetProperties.In_dec x A) as [Hin|Hout].
    - destruct (HA x Hin) as [C|C]; [ exfalso; exact (Hno C) | exact C ].
    - rewrite (Fx x Ox Hout). cbn [ftv_typ frv_typ]. split; [ | fsetdec ].
      intros C. assert (z = x) as -> by fsetdec. exact (Hx Hz). }
  assert (AvR : forall q, old n q -> AoR DT AO1 S2 (sR s q)).
  { intros q Oq. destruct (AtomSetProperties.In_dec q Q) as [Hin|Hout]; [ | rewrite (Fq q Oq Hout); exact I ].
    apply (proj2 (Ao_disj DT AO1 S2)). intros z Hz.
    exact (proj2 (proj2 (proj2 (proj2 (AOk_in _ _ _ _ _ z Hz)))) q Hin). }
  refine (conj _ (conj _ (conj _ (conj _ AvR)))).
  - refine (conj HAo (conj _ (conj AvR (conj _ _)))).
    + intros x Ox. destruct (AtomSetProperties.In_dec x AO) as [Hin|Hout].
      * destruct (scalar_dec (sT B x)) as [Sc|Sc]; [ left; exact (conj Hin Sc) | right ].
        destruct (AtomSetProperties.In_dec x AO1) as [H1|H1];
          [ exfalso; exact (Sc (proj1 (proj2 (AOk_in _ _ _ _ _ x H1)))) | ].
        apply (proj1 (Ao_disj DT AO1 S2)). apply (Av x Ox); [ intros [_ C]; exact (Sc C) | exact H1 ].
      * right. apply (proj1 (Ao_disj DT AO1 S2)). apply (Av x Ox); [ intros [C _]; exact (Hout C) | ].
        intros C. exact (Hout (AOk_sub _ _ _ _ _ x C)).
    + intros x Ox. destruct (AtomSetProperties.In_dec x AO) as [Hin|Hout].
      * destruct (scalar_dec (sT B x)) as [Sc|Sc].
        -- destruct (Px x Ox) as (_ & _ & _ & F).
           apply scalsh_NoPres. exact (scalsh_img DT S2 _ _ (teqD_sym _ _ _ F) Sc).
        -- apply (proj1 (NoPres_disj AO1)). intros z Hz.
           destruct (AtomSetProperties.In_dec x AO1) as [H1|H1];
             [ exfalso; exact (Sc (proj1 (proj2 (AOk_in _ _ _ _ _ x H1)))) | ].
           exact (proj1 (Av x Ox (fun C => Sc (proj2 C)) H1 z Hz)).
      * apply (proj1 (NoPres_disj AO1)). intros z Hz.
        refine (proj1 (Av x Ox (fun C => Hout (proj1 C)) _ z Hz)).
        intros C. exact (Hout (AOk_sub _ _ _ _ _ x C)).
    + intros q Oq. apply (proj2 (NoPres_disj AO1)). intros z Hz.
      destruct (AtomSetProperties.In_dec q Q) as [Hin|Hout].
      * exact (proj1 (proj2 (proj2 (proj2 (proj2 (AOk_in _ _ _ _ _ z Hz)))) q Hin)).
      * rewrite (Fq q Oq Hout). cbn [ftv_row]. fsetdec.
  - intros x Hx. exact (old_le n n1 x Hle (HAo x (AOk_sub _ _ _ _ _ x Hx))).
  - intros x Hx. destruct (AOk_in _ _ _ _ _ x Hx) as (H1 & _ & Ef & _).
    destruct (proj1 Pt x (HAo x H1) (HAp x H1)) as [_ Ps]. rewrite Ef in Ps. exact Ps.
  - intros y Oy Hy. refine (Av y Oy (fun C => Hy (proj1 C)) _).
    intros C. exact (Hy (AOk_sub _ _ _ _ _ y C)).
Qed.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* A step that moves nothing passes on the atoms of [AO] its base reads as scalars. *)
Lemma AOk_sid : forall AO (D : denv) B n D1 (PA : atom -> Prop) (ht : atom -> gty) (hr : atom -> grow),
  PkgF DT D B n sid D1 n B -> (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoStep DT AO (AOk AO B sid empty empty) B n sid B /\
  (forall x, x `in` AOk AO B sid empty empty -> old n x) /\ (forall x, x `in` AOk AO B sid empty empty -> ~ PA x).
Proof.
  intros AO D B n D1 PA ht hr Pk HAo HAp.
  assert (O0 : OldS n empty) by (intros x C; exfalso; fsetdec).
  destruct (AOk_step AO D B n sid D1 n B empty empty PA PA ht ht hr hr Pk
              (Ptw_id E DT Sd Sr D D1 PA ht hr n B)
              (proj1 (Prog_sid n empty empty O0 O0)) HAo HAp) as (St & Ho & Hp & _).
  exact (conj St (conj Ho Hp)).
Qed.

(* [peel_armF] at a re-choice set: the rest call re-chooses on [AOk AO Sg sid]. *)
Lemma peel_armA : forall v m k, URFLSA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg l P T R1' R2 n ht hr PA GR Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l P T R1') -> AoR DT AO Sg R2 ->
  is_abs P = true -> (forall s, R2 <> row_Var s) ->
  rsz (apR Sg (row_Maybe l P T R1')) <= m -> rlen (row_Maybe l P T R1') + rlen R2 <= k ->
  nuR (row_Maybe l P T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l P T R1') -> prf R2 -> atR n (row_Maybe l P T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l P T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l P T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l P T R1') -> ldR D Sg R2 -> EvR (row_Maybe l P T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l P T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l P T R1') R2 -> FcR D Cf (row_Maybe l P T R1') -> FcR D Cf R2 ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D (row_Maybe l P T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IH AO D Sg l P T R1' R2 n ht hr PA GR Cf HAo HAp AoR1 AoR2 Ha Hn2 Hm Hk Hv Hd Hs Hkr Hsn HR1 HR2
    AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2) Fc1 Fc2.
  assert (Hnu : nuR R1' R2 <= v) by (eapply Nat.le_trans; [ | exact Hv ]; apply nuR_sub; intros y Hy; cbn [ftv_row frv_row ftv_typ frv_typ] in Hy |- *; clear -Hy; fsetdec).
  destruct (absent_front_of_ld D Sg n l P T R1' Ha LR1) as (D1 & Eaf).
  destruct (absent_front_inv D n _ D1 R1' Eaf) as (l0 & P0 & T0 & R0 & Eq & _ & ED1 & _ & Hl1).
  injection Eq as <- <- <- <-.
  subst D1.
  set (D1 := lack_tail D n l R1') in *.
  destruct LR1 as [Hlab [LT LR1']]. destruct HR1 as [HP0 [HT HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  destruct PR1 as [PP [PT PR1']]. destruct FR1 as [FP [FT FR1']].
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EP & ET & ER1').
  pose proof (is_abs_is_Bool P Ha) as HPb. subst P.
  assert (HabS : is_abs (apT Sg typ_Bool) = true) by reflexivity.
  assert (Hlk : rlacksD DT l (apR Sg R1') = true)
    by exact (rlacksD_ap D DT (sT Sg) (sR Sg) l R1' (proj2 Hkr) (Hlab HabS)).
  assert (HE : reqD DT (apR Sg R1') (apR Sg R2)).
  { eapply reqD_trans; [ | exact Hreq ]. apply reqD_sym. rewrite apR_Maybe. exact (reqD_absD DT l _ _ Hlk). }
  pose proof (lack_pkg DT D Sg n l R1' Hd Hs Hkr Hlk) as LP.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP) as (Hd1 & Hs1 & Hk1).
  destruct H1 as [_ HR]. destruct O1 as (_ & _ & OR).
  assert (Hl : forall r m, rk_lacks (drk D r) m = true -> rk_lacks (drk D1 r) m = true)
    by (intros r0 m0 Hm0; exact (lack_tail_lacks D n l R1' r0 m0 Hm0)).
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ HR) as HRl.
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ H2) as H2'.
  assert (HRg : hsimR E ht hr D1 DT Sd Sr Sg GR R1').
  { refine (hsimR_agree E ht hr D1 DT Sd Sr Sg Hub _ _ _ HRl _). intros m0 Hm0. apply agree_rest_l.
    intros ->. rewrite Hl1 in Hm0. discriminate Hm0. }
  set (AOs := AOk AO Sg sid empty empty).
  destruct (AOk_sid AO D Sg n D1 PA ht hr LP HAo HAp) as (St & HAo1 & HAp1).
  pose proof (proj2 (Ao_mono DT AO AOs Sg (AOk_sub _ _ _ _ _))) as Am.
  assert (Fm : forall R, FcR D Cf R -> FcR D1 Cf R).
  { destruct LP as ((_ & _ & Rk & _) & _). exact (proj2 (FcT_mono D D1 Cf Rk)). }
  destruct (IH AOs D1 Sg R1' R2 n ht hr PA GR Cf) as (Sg1 & s & D' & n' & S2 & ht' & hr' & PA' & Ro & EU & KU & Pt & Fc).
  - exact Hnu.
  - destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne].
    + right. split; [ exact Heq | cbn [rlen] in Hk; lia ].
    + left. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. cbv [is_abs] in Hm. simpl in Hm. lia.
  - exact HAo1.
  - exact HAp1.
  - exact (Am _ (proj2 (proj2 AoR1))).
  - exact (Am _ AoR2).
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact Hsn.
  - exact HR1'.
  - exact HR2.
  - exact AR1'.
  - exact AR2.
  - exact PR1'.
  - exact PR2.
  - exact FR1'.
  - exact FR2.
  - exact (ldR_lack_mono D n l R1' Sg _ LR1').
  - exact (ldR_lack_mono D n l R1' Sg _ LR2).
  - exact ER1'.
  - exact ER2.
  - exact HE.
  - exact (conj HRg (conj H2' (conj OR O2))).
  - exact (Fm _ (proj2 (proj2 Fc1))).
  - exact (Fm _ Fc2).
  - destruct (pull_step DT E Sd Sr Hub D Sg n sid D1 n Sg AO AOs PA PA PA' ht ht ht' hr hr hr' Sg1 s D' n' S2
                Hkr LP (Ptw_id E DT Sd Sr D D1 PA ht hr n Sg) St HAp HAp1 Ro KU Pt) as (Sg2 & Ro2 & Pk2 & Pt2).
    exists Sg2, s, D', n', S2, ht', hr', PA'. refine (conj Ro2 (conj _ (conj _ (conj _ Fc)))).
    + eapply Stable_mono; [ | exact (Stable_below _ EU) ].
      intros [|f] Hf; [ contradiction | ]. cbn [Below] in Hf.
      destruct R2 as [ | r2 | l2 T2 R2' | l2 P2 T2 R2']; try exact (False_ind _ (Hn2 r2 eq_refl)).
      all: cbn [unify_rD]; rewrite Eaf; exact Hf.
    + refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ Pk2); intros; reflexivity.
    + refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2); intros; reflexivity.
Qed.

(* [forced_armF] at a re-choice set. *)
Lemma forced_armA : forall v m k, URFLSA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg l p T R1' R2 n ht hr PA GR Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
  (forall s, R2 <> row_Var s) ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = None ->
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
  FcR D Cf (row_Maybe l (typ_Var p) T R1') -> FcR D Cf R2 ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IH AO D Sg l p T R1' R2 n ht hr PA GR Cf HAo HAp AoR1 AoR2 Hn2 Hrw Hm Hk Hv Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2
    LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2) Fc1 Fc2.
  assert (HrwD : rewrite_rowD l (side_av (row_Maybe l (typ_Var p) T R1')) D R1' R2 n = None)
    by (unfold rewrite_rowD; rewrite Hrw; reflexivity).
  assert (Hnu : forall D', nuR (nfR D' (apR (bool_sub (p :: nil)) R1')) (nfR D' (apR (bool_sub (p :: nil)) R2)) <= v).
  { intros D'. eapply Nat.le_trans; [ apply nuR_nf | ]. eapply Nat.le_trans; [ | exact Hv ].
    apply (nuR_prog n n (bool_sub (p :: nil))).
    - apply Prog_bs; [ intros q [<-|[]]; cbn [ftv_row ftv_typ]; clear; fsetdec
                     | exact (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) | exact (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) ].
    - intros y Hy; cbn [ftv_row frv_row ftv_typ frv_typ] in Hy |- *; clear -Hy; fsetdec.
    - intros y Hy; cbn [ftv_row frv_row ftv_typ frv_typ] in Hy |- *; clear -Hy; fsetdec. }
  assert (HPb : sT Sg p = typ_Bool).
  { destruct PR1 as [PP _]. cbn [psA] in PP. change (apT Sg (typ_Var p)) with (sT Sg p) in PP.
    destruct PP as [Eu|Eb]; [ | exact Eb ].
    exfalso. refine (side_guard_passesD DT Sg (row_Maybe l (typ_Var p) T R1') R2 l (typ_Var p) T R1' D n
                       eq_refl _ Hreq Hrw).
    change (apT Sg (typ_Var p)) with (sT Sg p). rewrite Eu. apply teq_refl. }
  destruct (absent_forced_some D DT Sg n l p T R1' Hkr HPb LR1) as (D1 & EF).
  destruct (absent_forced_inv D n _ l R1' p D1 EF) as (_ & _ & ED1 & Hl1). subst D1.
  set (D1 := lack_tail D n l R1') in *.
  destruct LR1 as [Hlab [LT LR1']]. destruct HR1 as [HP0 [HT HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  destruct PR1 as [PP [PT PR1']]. destruct FR1 as [FP [FT FR1']].
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EP & ET & ER1').
  assert (HabS : is_abs (apT Sg (typ_Var p)) = true)
    by (change (is_abs (sT Sg p) = true); rewrite HPb; reflexivity).
  assert (Hlk : rlacksD DT l (apR Sg R1') = true)
    by exact (rlacksD_ap D DT (sT Sg) (sR Sg) l R1' (proj2 Hkr) (Hlab HabS)).
  assert (HE : reqD DT (apR Sg R1') (apR Sg R2)).
  { eapply reqD_trans; [ | exact Hreq ]. apply reqD_sym. rewrite apR_Maybe.
    change (apT Sg (typ_Var p)) with (sT Sg p). rewrite HPb. exact (reqD_absD DT l _ _ Hlk). }
  pose proof (lack_pkg DT D Sg n l R1' Hd Hs Hkr Hlk) as LP.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP) as (Hd1 & Hs1 & Hk1).
  assert (Hps : forall q, In q (p :: nil) -> sT Sg q = typ_Bool).
  { intros q [<-|[]]. exact HPb. }
  pose proof (PkgF_bs DT D1 Sg n (p :: nil) Hd1 Hs1 Hk1 Hps) as BSF.
  assert (Hevp : ev p) by exact (ev_var_T p EP).
  assert (Hokb : OkS (bool_sub (p :: nil)))
    by exact (OkS_comp _ _ OkS_id (OkS_sbT p typ_Bool Hevp EvT_Bool I)).
  destruct (pkg_next_R DT D1 Sg n _ D1 n Sg R1' BSF HR1' AR1' PR1' FR1' (ldR_lack_mono D n l R1' Sg _ LR1'))
    as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT D1 Sg n _ D1 n Sg R2 BSF HR2 AR2 PR2 FR2 (ldR_lack_mono D n l R1' Sg _ LR2))
    as (f1 & f2 & f3 & f4 & f5 & f6).
  assert (HC : reqD DT (apR Sg (apR (bool_sub (p :: nil)) R1')) (apR Sg (apR (bool_sub (p :: nil)) R2))).
  { eapply reqD_trans; [ apply reqD_sym; exact e6 | ]. eapply reqD_trans; [ exact HE | exact f6 ]. }
  destruct (nf_pair DT D1 Sg n _ _ (proj2 Hk1) e1 f1 e2 f2 e3 f3 e4 f4 e5 f5
              (EvR_ap _ _ Hokb ER1') (EvR_ap _ _ Hokb ER2) HC)
    as (n1' & n2' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  destruct H1 as [_ HR]. destruct O1 as (Op & _ & OR).
  assert (Hl : forall r m, rk_lacks (drk D r) m = true -> rk_lacks (drk D1 r) m = true)
    by (intros r0 m0 Hm0; exact (lack_tail_lacks D n l R1' r0 m0 Hm0)).
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ HR) as HRl.
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ H2) as H2'.
  assert (HRg : hsimR E ht hr D1 DT Sd Sr Sg GR R1').
  { refine (hsimR_agree E ht hr D1 DT Sd Sr Sg Hub _ _ _ HRl _). intros m0 Hm0. apply agree_rest_l.
    intros ->. rewrite Hl1 in Hm0. discriminate Hm0. }
  assert (Hpa : forall q, In q (p :: nil) -> PA q) by (intros q [<-|[]]; exact Op).
  pose proof (Ptw_bs E DT Sd Sr D1 PA ht hr n Sg (p :: nil) Hpa) as Pb.
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pb BSF) as [_ AbR].
  destruct (AbR R1' GR HRg OR AR1') as [Hb1 Ob1]. destruct (AbR R2 GR H2' O2 AR2) as [Hb2 Ob2].
  pose proof (proj2 (hsim_nf E ht hr D1 DT Sd Sr Sg Hub) _ _ Hb1) as Hnf1.
  pose proof (proj2 (hsim_nf E ht hr D1 DT Sd Sr Sg Hub) _ _ Hb2) as Hnf2.
  (* the step: the lack, then [p := Bool]; [p] is a presence atom, so it misses [AO] *)
  pose proof (PkgF_ext DT _ _ _ _ (bool_sub (p :: nil)) _ _ _ (fun _ => eq_refl) (fun _ => eq_refl) (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP BSF))
    as Kst.
  pose proof (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ (bool_sub (p :: nil)) _ _ (fun _ => eq_refl) (fun _ => eq_refl)
                (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   (Ptw_id E DT Sd Sr D D1 PA ht hr n Sg) LP Pb BSF)) as Pst.
  set (A0 := ftv_row (row_Maybe l (typ_Var p) T R1') `union` ftv_row R2).
  set (Q0 := frv_row (row_Maybe l (typ_Var p) T R1') `union` frv_row R2).
  assert (Bs : Base n n (bool_sub (p :: nil)) A0 Q0).
  { refine (proj1 (Prog_bs n (p :: nil) A0 Q0 _ (OldS_union n _ _ (proj1 AR1) (proj1 AR2))
                     (OldS_union n _ _ (proj2 AR1) (proj2 AR2)))).
    intros q [<-|[]]. subst A0. cbn [ftv_row ftv_typ]. clear. fsetdec. }
  set (AO1 := AOk AO Sg (bool_sub (p :: nil)) A0 Q0).
  destruct (AOk_step AO D Sg n (bool_sub (p :: nil)) D1 n Sg A0 Q0 PA PA ht ht hr hr Kst Pst Bs HAo HAp)
    as (St & HAo1 & HAp1 & Hy & Hq).
  destruct (Ao_ap DT AO AO1 Sg n (bool_sub (p :: nil)) D1 n Sg (PkgF_PkgD DT _ _ _ _ _ _ _ Kst) Hy Hq) as [_ ApR].
  pose proof (proj2 (Ao_nf DT AO1 D1 Sg (proj2 Hk1)) _ (ApR R1' HR1' AR1' (proj2 (proj2 AoR1)))) as AoN1.
  pose proof (proj2 (Ao_nf DT AO1 D1 Sg (proj2 Hk1)) _ (ApR R2 HR2 AR2 AoR2)) as AoN2.
  set (C1 := fun b => apT (bool_sub (p :: nil)) (Cf b)).
  assert (Fb : forall R, PosR PA R -> FcR D Cf R -> FcR D1 C1 (nfR D1 (apR (bool_sub (p :: nil)) R))).
  { destruct LP as ((_ & _ & Rk & _) & _). exact (proj2 (fc_bool D D1 Cf PA (p :: nil) Rk)). }
  destruct (IH AO1 D1 Sg (nfR D1 (apR (bool_sub (p :: nil)) R1')) (nfR D1 (apR (bool_sub (p :: nil)) R2)) n ht hr PA GR C1)
    as (Sg1 & s2 & D3 & n4 & S5 & ht' & hr' & PA' & Ro & EU & KU & Pt & (C3 & W2)).
  - exact (Hnu D1).
  - destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne].
    + right. split.
      * rewrite Hszn. rewrite <- (reqD_rsz _ _ _ e6). exact Heq.
      * pose proof (rlen_nfR_le D1 (apR (bool_sub (p :: nil)) R1')) as A1.
        pose proof (rlen_nfR_le D1 (apR (bool_sub (p :: nil)) R2)) as A2.
        rewrite rlen_apR_bs in A1, A2. cbn [rlen] in Hk. lia.
    + left. rewrite Hszn. rewrite <- (reqD_rsz _ _ _ e6).
      rewrite apR_Maybe in Hm. cbn [rsz] in Hm. change (apT Sg (typ_Var p)) with (sT Sg p) in Hm.
      rewrite HPb in Hm. cbn [is_abs] in Hm. lia.
  - exact HAo1.
  - exact HAp1.
  - exact AoN1.
  - exact AoN2.
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact (snb_nf D1 Sg _ f5).
  - exact n1'.
  - exact n2'.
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
  - exact (conj Hnf1 (conj Hnf2 (conj (Pos_nf _ _ _ Ob1) (Pos_nf _ _ _ Ob2)))).
  - exact (Fb _ OR (proj2 (proj2 Fc1))).
  - exact (Fb _ O2 Fc2).
  - destruct (pull_step DT E Sd Sr Hub D Sg n (bool_sub (p :: nil)) D1 n Sg AO AO1 PA PA PA' ht ht ht' hr hr hr' Sg1 s2 D3 n4 S5
                Hkr Kst Pst St HAp HAp1 Ro KU Pt) as (Sg2 & Ro2 & Pk2 & Pt2).
    pose proof (FcStepW_seq E DT Sd Sr D Sg n _ D1 n Sg Sg1 s2 D3 n4 S5 PA PA ht ht hr hr Cf C1 C3 Kst Pst KU
                  (FcLeaf_W PA Cf _ D1 n (FcLeaf_bool PA Cf (p :: nil) D1)) W2) as Fs.
    exists Sg2, (scomp s2 (bool_sub (p :: nil))), D3, n4, S5, ht', hr', PA'.
    refine (conj Ro2 (conj _ (conj Pk2 (conj Pt2 (ex_intro _ C3 Fs))))).
    eapply Stable_mono; [ | exact (Stable_below _ EU) ].
    intros [|f] Hf; [ contradiction | ]. cbn [Below] in Hf.
    change (unify_rD f D1 (nfR D1 (apR (bool_sub (p :: nil)) R1')) (nfR D1 (apR (bool_sub (p :: nil)) R2)) n
              = Some (s2, D3, n4)) in Hf.
    destruct R2 as [ | r2 | l2 T2 R2' | l2 P2 T2 R2']; try exact (False_ind _ (Hn2 r2 eq_refl));
    cbn [unify_rD absent_front is_abs row_head]; rewrite HrwD, EF;
      exact (f_equal (fun o : option (sub * denv * nat) => match o with
                        | Some (s2', D3', n4') => Some (scomp s2' (bool_sub (p :: nil)), D3', n4')
                        | None => None end) Hf).
Qed.

(* [ac_armF] at a re-choice set. *)
Lemma ac_armA : forall v m k, URFLSA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p' D1' ht hr PA GR Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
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
  FcR D Cf (row_Maybe l (typ_Var p) T R1') -> FcR D Cf R2 ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IH AO D Sg l p T R1' R2 n P' T' R2' s0 D0 n1 sp D1 n2 p' D1' ht hr PA GR Cf HAo HAp AoR1 AoR2 Hn2 HPb Er Hfound EP Eac Hm Hk Hv
    Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2) Fc1 Fc2.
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
  destruct (found_abs DT D Sg R1 R2 l (typ_Var p) T R1' n (typ_Var q) T' R2' Hd Hs Hkr Hh HPb' Hreq HR2 AR2 PR2 HsatT Hraw Err)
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
  destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Err) as (W1 & W2 & Cs). rewrite apR_id in W1, W2.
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
  assert (Hnu : nuR (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R1'))) (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) <= v).
  { eapply Nat.le_trans; [ apply nuR_nf | ]. eapply Nat.le_trans; [ | exact Hv ].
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
  (* the step before the rest call: the lacks, the presence call and [p' := Bool] *)
  set (s1 := scomp (bool_sub (p' :: nil)) sp).
  assert (Kst : PkgF DT D Sg n s1 Dl n2 S3).
  { refine (PkgF_ext DT _ _ _ _ s1 _ _ _ _ _ (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP K012)); intros; reflexivity. }
  assert (Pst : Ptw E DT Sd Sr D PA PA ht ht hr hr n Sg s1 Dl S3).
  { refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ s1 _ _ _ _
              (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 (Ptw_id E DT Sd Sr D Dl PA ht hr n Sg) LP
                 (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 BSF) K012));
      intros; reflexivity. }
  set (A0 := ftv_row R1 `union` ftv_row R2). set (Q0 := frv_row R1 `union` frv_row R2).
  set (AO1 := AOk AO Sg s1 A0 Q0).
  destruct (AOk_step AO D Sg n s1 Dl n2 S3 A0 Q0 PA PA ht ht hr hr Kst Pst (proj1 Pc) HAo HAp)
    as (St & HAo1 & HAp1 & Hy & Hq).
  destruct (Ao_ap DT AO AO1 Sg n s1 Dl n2 S3 (PkgF_PkgD DT _ _ _ _ _ _ _ Kst) Hy Hq) as [_ ApR].
  assert (AoR2' : AoR DT AO Sg R2') by exact (proj1 (Ao_rw DT AO Sg l _ D R2 n _ _ _ _ _ Err Hraw AoR2)).
  pose proof (ApR R1' HR1' AR1' (proj2 (proj2 AoR1))) as Ar1. pose proof (ApR R2' F6 F7 AoR2') as Ar2.
  unfold s1 in Ar1, Ar2. rewrite <- apR_comp in Ar1, Ar2.
  pose proof (proj2 (Ao_nf DT AO1 Dl S3 (proj2 Hk1)) _ Ar1) as AoN1.
  pose proof (proj2 (Ao_nf DT AO1 Dl S3 (proj2 Hk1)) _ Ar2) as AoN2.
  (* the step before the rest call sends [p] and [q] to [Bool] and fixes every other atom *)
  assert (Fl : FcLeaf PA Cf s1 Dl).
  { apply FcLeaf_flat; [ | intros q0; change (apR (bool_sub (p' :: nil)) (sR sp q0) = row_Var q0);
                           rewrite (proj1 Sh q0); exact (bool_sub_R _ q0) ].
    intros y. change (apT (bool_sub (p' :: nil)) (sT sp y) = typ_Var y \/
                      apT (bool_sub (p' :: nil)) (sT sp y) = typ_Unit \/ apT (bool_sub (p' :: nil)) (sT sp y) = typ_Bool).
    assert (Hfy : sT sp y = typ_Var y \/ sT sp y = typ_Var p').
    { destruct (Atom.eq_dec y p) as [->|Hyp]; [ right; exact Ep' | ].
      destruct (Atom.eq_dec y q) as [->|Hyq]; [ right; exact HP' | left ].
      destruct (proj1 (proj2 Sh) y) as [Evy|[[Hi|Hi] _]]; [ exact Evy | injection Hi as ->; contradiction
                                                         | injection Hi as ->; contradiction ]. }
    assert (Hb : forall z, apT (bool_sub (p' :: nil)) (typ_Var z) = sT (bool_sub (p' :: nil)) z) by reflexivity.
    destruct Hfy as [Evy|Evy]; rewrite Evy, Hb.
    - destruct (bool_sub_T_cases (p' :: nil) y) as [Eb1|Eb1]; rewrite Eb1; [ left | right; right ]; reflexivity.
    - rewrite (bool_sub_in (p' :: nil) p' (or_introl eq_refl)). right; right; reflexivity. }
  assert (Rkl : rkres D Dl (sR s1)).
  { destruct LP as ((_ & _ & Rk & _) & _). intros r. change (rkok Dl (drk D r) (apR (bool_sub (p' :: nil)) (sR sp r))).
    rewrite (proj1 Sh r). change (rkok Dl (drk D r) (sR (bool_sub (p' :: nil)) r)). rewrite bool_sub_R. exact (Rk r). }
  pose proof (proj2 (FcLeaf_ap PA Cf s1 D Dl Fl Rkl)) as Fa.
  assert (Ec : forall R, apR s1 R = apR (bool_sub (p' :: nil)) (apR sp R)) by (intros R; unfold s1; rewrite apR_comp; reflexivity).
  destruct (IH AO1 Dl S3 (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R1'))) (nfR Dl (apR (bool_sub (p' :: nil)) (apR sp R2'))) n2
              ht hr PA (grest GR l) (fun b => apT s1 (Cf b)))
    as (Sg1 & s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & Ro & EC & KC & Pt3 & (C3 & Wr)).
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
  - exact HAo1.
  - exact HAp1.
  - exact AoN1.
  - exact AoN2.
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
  - rewrite <- Ec. exact (Fa _ OR1s (proj2 (proj2 Fc1))).
  - rewrite <- Ec. destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid Err eq_refl O2') as (_ & _ & OR2i).
    rewrite apR_id in OR2i. exact (Fa _ OR2i (fc_rw_rest D Cf l _ D R2 n _ _ R2' D n Err Hraw Fc2)).
  - destruct (pull_step DT E Sd Sr Hub D Sg n s1 Dl n2 S3 AO AO1 PA PA PA3 ht ht ht3 hr hr hr3 Sg1 s2 D3 n4 S5
                Hkr Kst Pst St HAp HAp1 Ro KC Pt3) as (Sg2 & Ro2 & Pk2 & Pt2').
    pose proof (FcStepW_seq E DT Sd Sr D Sg n s1 Dl n2 S3 Sg1 s2 D3 n4 S5 PA PA ht ht hr hr Cf _ C3 Kst Pst KC
                  (FcLeaf_W PA Cf s1 Dl n Fl) Wr) as Fs.
    exists Sg2, (scomp s2 (scomp (bool_sub (p' :: nil)) (scomp sp sid))), D3, n4, S5, ht3, hr3, PA3.
    refine (conj Ro2 (conj _ (conj _ (conj _ (ex_intro _ C3 (FcStepW_ext _ _ _ _ _ _ _ _ _ Fs)))))).
    4,5: intros; unfold s1; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
    + eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EP) EC)) ].
      intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb).
      refine (unify_rD_ac f D R1 R2 n l (typ_Var p) T R1' (typ_Var q) T' R2' sid _ n sp _ n2 (p' :: nil) Dl s2 D3 n4
                Hh eq_refl Hn1 Hn2 Er _ _ _).
      * rewrite apT_id. exact Ha.
      * rewrite !apT_id, !apR_id. rewrite !apT_id, !apR_id in Eac. exact Eac.
      * rewrite apR_id. exact Hb.
    + refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ Pk2); intros; reflexivity.
    + refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2'); intros; reflexivity.
Qed.

End Thread.
