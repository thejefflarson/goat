(* Completeness of algorithm W, stage 7.8ck: the field-succeeds arm when the second row has
   no entry for the label and the rewrite does not extend it with a fresh presence
   (docs/design/phase7-proof-plan.md).

   The second row ends in [Empty], or in a tail that lacks the label.  The rewrite gives the
   entry the presence [Bool] and a fresh field variable, and the front's presence [p], read
   absent, meets [Bool]: the presence call binds [p] to [Bool] and nothing else
   ([pcall_vb]).  The field call meets the fresh field variable ([VarLeafS]), whose image
   is the front's field ([pkg_rewriteAF]).  The rest call has strictly fewer atoms than its
   caller ([atoms_B]): the fresh field variable and [p] both leave, and the rewrite adds
   at most one atom net. *)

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
Require Import Goat.GoatCompleteUnify.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatCompleteMeasure.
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
Require Import Goat.GoatCompleteAcE.
Require Import Goat.GoatCompleteFsE.
Require Import Stdlib.micromega.Lia.

Lemma pcall_vb : forall f D0 p n1 sp D1 n2, unify_tD f D0 (typ_Var p) typ_Bool n1 = Some (sp, D1, n2) ->
  D1 = D0 /\ n2 = n1 /\ sT sp p = typ_Bool /\ (forall y, y <> p -> sT sp y = typ_Var y) /\
  (forall q, sR sp q = row_Var q).
Proof.
  intros [|f] D0 p n1 sp D1 n2 H; [ discriminate H | ]. cbn [unify_tD] in H.
  destruct (sat_b D0 (D0 p) typ_Bool) eqn:Hs.
  - unfold bind_propD in H. rewrite (bind_prop_scalar D0 p typ_Bool n1 (or_intror (or_intror (or_introl eq_refl))) Hs) in H.
    injection H as <- <- <-. refine (conj eq_refl (conj eq_refl (conj _ (conj _ _)))).
    + cbn. rewrite dec_same. reflexivity.
    + intros y Hy. cbn. destruct (Atom.eq_dec y p) as [C|_]; [ contradiction | reflexivity ].
    + intros q. reflexivity.
  - rewrite (bind_propD_scalar_none D0 p typ_Bool n1 eq_refl Hs) in H. discriminate H.
Qed.

(* The second row with no fresh presence: the rest call has fewer atoms than the rows. *)
Lemma atoms_B : forall f R1 R2 n l p T R1' R2' s0 D0 n1 sp D1 n2 s1 D2 n3,
  row_head R1 = Some (l, typ_Var p, T, R1') -> atR n R1 -> atR n R2 ->
  ((s0 = sid /\ n1 = S n) \/
   (exists r, row_tail R2 = Some r /\
      s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) /\ n1 = n + 2)) ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  unify_tD f D0 (typ_Var p) typ_Bool n1 = Some (sp, D1, n2) ->
  unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp (typ_Var (ea n)))) n2 = Some (s1, D2, n3) ->
  forall Dx, nuR (nfR Dx (apR s1 (apR sp (apR s0 R1')))) (nfR Dx (apR s1 (apR sp R2'))) < nuR R1 R2.
Proof.
  intros f R1 R2 n l p T R1' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 Hh AR1 AR2 Cs HR1 HR2 E1 E2 Dx.
  destruct (row_head_facts _ _ _ _ _ Hh) as (G1 & G2 & G3 & G4 & G5 & G6 & _ & _).
  pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OT.
  pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
  assert (HA1 : ftv_row R1 [<=] ftv_row R1 `union` ftv_row R2) by (clear; fsetdec).
  assert (HA2 : ftv_row R2 [<=] ftv_row R1 `union` ftv_row R2) by (clear; fsetdec).
  assert (HQ1 : frv_row R1 [<=] frv_row R1 `union` frv_row R2) by (clear; fsetdec).
  assert (HQ2 : frv_row R2 [<=] frv_row R1 `union` frv_row R2) by (clear; fsetdec).
  change (nuR R1 R2) with (nu (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  set (A := ftv_row R1 `union` ftv_row R2) in *. set (Q := frv_row R1 `union` frv_row R2) in *.
  clearbody A Q.
  assert (Hp : p `in` A) by (apply HA1; apply G1; cbn; clear; fsetdec).
  assert (Op : old n p) by exact (OT p Hp).
  destruct (pcall_vb _ _ _ _ _ _ _ E1) as (-> & -> & Spp & Spy & Spq).
  assert (K : exists A0 Q0, nu A0 Q0 <= nu A Q + 1 /\ ea n `in` A0 /\ p `in` A0 /\ OldS n1 A0 /\ OldS n1 Q0 /\
      ftv_row (apR s0 R1') [<=] A0 /\ frv_row (apR s0 R1') [<=] Q0 /\
      ftv_row R2' [<=] A0 /\ frv_row R2' [<=] Q0 /\ ftv_typ (apT s0 T) [<=] A0 /\ frv_typ (apT s0 T) [<=] Q0 /\
      (forall y, T = typ_Var y -> apT s0 T = typ_Var y)).
  { destruct Cs as [(-> & ->)|(r & Et & -> & ->)].
    - rewrite apR_id in HR1, HR2 |- *. rewrite apT_id.
      exists (A `union` {{ea n}}), Q.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      + pose proof (AtomSetProperties.union_cardinal_le A {{ea n}}) as C1.
        rewrite AtomSetProperties.singleton_cardinal in C1. unfold nu. lia.
      + clear. fsetdec.
      + clear -Hp. fsetdec.
      + intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy].
        * exact (old_le n (S n) y ltac:(lia) (OT y Hy)).
        * apply AtomSetFacts.singleton_iff in Hy. subst y. apply old_ea. lia.
      + intros y Hy. exact (old_le n (S n) y ltac:(lia) (OQ y Hy)).
      + refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (fun y _ => _))))))).
        * clear -G5 HA1. fsetdec.
        * clear -G6 HQ1. fsetdec.
        * clear -HR1 HA2. fsetdec.
        * clear -HR2 HQ2. fsetdec.
        * clear -G3 HA1. fsetdec.
        * clear -G4 HQ1. fsetdec.
        * subst T. reflexivity.
    - set (X0 := row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) in *.
      assert (Hr : r `in` Q) by (apply HQ2; exact (row_tail_frv R2 r Et)).
      assert (Fr1 : forall y, y `in` ftv_row X0 -> ~ old n y /\ old (n + 2) y).
      { intros y Hy. unfold X0 in Hy. cbn in Hy.
        assert (y = ea n) by fsetdec. subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
      assert (Fr2 : forall y, y `in` frv_row X0 -> ~ old n y /\ old (n + 2) y).
      { intros y Hy. unfold X0 in Hy. cbn in Hy.
        assert (y = ea (S n)) by fsetdec. subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
      destruct (Base_sbR n (n + 2) r X0 A Q ltac:(lia) OT OQ Hr Fr1 Fr2) as (B0 & S01 & S02 & S03 & S04).
      pose proof (nu_sbR r X0 A Q Hr S01 S02) as N0.
      assert (K1 : card (ftv_row X0) <= 1) by (unfold X0; cbn; apply card_le1').
      assert (K2 : card (frv_row X0) <= 1) by (unfold X0; cbn; apply card_le1).
      destruct (OldS_img _ _ _ _ _ B0) as (O1 & O2).
      destruct (img_mono (sbR r X0) _ _ _ _ G5 G6) as (M1 & M2).
      destruct (img_mono (sbR r X0) _ _ _ _ G3 G4) as (M3 & M4).
      destruct (img_mono (sbR r X0) (ftv_row R1) (frv_row R1) A Q HA1 HQ1) as (M5 & M6).
      destruct (img_mono (sbR r X0) (ftv_row R2) (frv_row R2) A Q HA2 HQ2) as (M7 & M8).
      destruct (img_apR (sbR r X0) R1') as (I1 & I2). destruct (img_apR (sbR r X0) R2) as (I3 & I4).
      destruct (img_apT (sbR r X0) T) as (I5 & I6).
      exists (imgT (sbR r X0) A Q), (imgR (sbR r X0) A Q).
      refine (conj _ (conj _ (conj _ (conj O1 (conj O2 (conj _ (conj _ (conj _ (conj _
        (conj _ (conj _ _))))))))))).
      + unfold nu in N0 |- *. clear -N0 K1 K2. lia.
      + apply S03. unfold X0. cbn. fsetdec.
      + apply imgT_iff. left. exists p. split; [ exact Hp | cbn; fsetdec ].
      + intros y Hy. apply I1 in Hy. apply M5. apply M1. exact Hy.
      + intros y Hy. apply I2 in Hy. apply M6. apply M2. exact Hy.
      + intros y Hy. apply HR1 in Hy. apply I3 in Hy. apply M7. exact Hy.
      + intros y Hy. apply HR2 in Hy. apply I4 in Hy. apply M8. exact Hy.
      + intros y Hy. apply I5 in Hy. apply M5. apply M3. exact Hy.
      + intros y Hy. apply I6 in Hy. apply M6. apply M4. exact Hy.
      + intros y ->. reflexivity. }
  destruct K as (A0 & Q0 & k1 & k2 & k3 & k4 & k5 & F1 & F2 & F3 & F4 & F5 & F6 & F7).
  set (A1 := imgT sp A0 Q0). set (Q1 := imgR sp A0 Q0).
  assert (m1 : A1 [<=] AtomSetImpl.remove p A0).
  { intros y Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & _ & H)].
    - destruct (Atom.eq_dec x p) as [->|Hne]; [ rewrite Spp in H; cbn in H; fsetdec | ].
      rewrite (Spy x Hne) in H. cbn in H. assert (y = x) by fsetdec. subst y. fsetdec.
    - rewrite Spq in H. cbn in H. fsetdec. }
  assert (m2 : Q1 [<=] Q0).
  { intros y Hy. apply imgR_iff in Hy. destruct Hy as [(x & _ & H)|(q & Hq & H)].
    - destruct (Atom.eq_dec x p) as [->|Hne]; [ rewrite Spp in H; cbn in H; fsetdec | ].
      rewrite (Spy x Hne) in H. cbn in H. fsetdec.
    - rewrite Spq in H. cbn in H. assert (y = q) by fsetdec. subst y. exact Hq. }
  assert (Hne : ea n <> p) by (intros C; rewrite <- C in Op; exact (old_fresh n n (le_n n) Op)).
  assert (m3 : ea n `in` A1).
  { apply imgT_iff. left. exists (ea n). split; [ exact k2 | rewrite (Spy _ Hne); cbn; fsetdec ]. }
  assert (OA1 : OldS n1 A1) by (intros y Hy; apply k4; apply m1 in Hy; fsetdec).
  assert (OQ1 : OldS n1 Q1) by (intros y Hy; apply k5; apply m2; exact Hy).
  destruct (img_mono sp _ _ _ _ F5 F6) as (MT1 & MT2). destruct (img_apT sp (apT s0 T)) as (IT1 & IT2).
  assert (X1 : ftv_typ (apT sp (apT s0 T)) [<=] A1) by (intros y Hy; apply MT1; apply IT1; exact Hy).
  assert (X2 : frv_typ (apT sp (apT s0 T)) [<=] Q1) by (intros y Hy; apply MT2; apply IT2; exact Hy).
  change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in E2. rewrite (Spy _ Hne) in E2.
  assert (HX : apT sp (apT s0 T) <> typ_Var (ea n)).
  { destruct T as [ | | | | | A2 B2 | R0 | y | i | B2 | w A2 ];
      try (apply apT_nonvar; intros z; apply apT_nonvar; intros z' C; discriminate C).
    rewrite (F7 y eq_refl). change (apT sp (typ_Var y)) with (sT sp y).
    assert (Oy : old n y) by (apply OT; apply HA1; apply G3; cbn; clear; fsetdec).
    destruct (Atom.eq_dec y p) as [->|Hy]; [ rewrite Spp; discriminate | rewrite (Spy y Hy) ].
    intros C. injection C as ->. exact (old_fresh n n (le_n n) Oy). }
  assert (AX : atT n1 (apT sp (apT s0 T))) by (split; intros y Hy; [ apply OA1; apply X1 | apply OQ1; apply X2 ]; exact Hy).
  destruct (vcall_nf _ _ _ _ _ _ _ _ E2 HX (k4 _ k2) AX) as (_ & _ & _ & _ & _ & VC).
  destruct (VC A1 Q1 OA1 OQ1 m3 X1 X2) as (B1 & C1 & _).
  destruct (img_mono sp _ _ _ _ F1 F2) as (MR1 & MR2). destruct (img_mono sp _ _ _ _ F3 F4) as (MR3 & MR4).
  destruct (img_apR sp (apR s0 R1')) as (J1 & J2). destruct (img_apR sp R2') as (J3 & J4).
  assert (Y1 : ftv_row (apR sp (apR s0 R1')) `union` ftv_row (apR sp R2') [<=] A1).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply MR1; apply J1 | apply MR3; apply J3 ]; exact Hy. }
  assert (Y2 : frv_row (apR sp (apR s0 R1')) `union` frv_row (apR sp R2') [<=] Q1).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply MR2; apply J2 | apply MR4; apply J4 ]; exact Hy. }
  destruct (Base_apR _ _ _ _ _ (apR sp (apR s0 R1')) B1 ltac:(clear -Y1; fsetdec) ltac:(clear -Y2; fsetdec))
    as (_ & W1 & W2).
  destruct (Base_apR _ _ _ _ _ (apR sp R2') B1 ltac:(clear -Y1; fsetdec) ltac:(clear -Y2; fsetdec))
    as (_ & W3 & W4).
  pose proof (proj2 (nf_ftv_sub Dx)) as N1. pose proof (proj2 (nf_frv_sub Dx)) as N2.
  assert (Z1 : ftv_row (nfR Dx (apR s1 (apR sp (apR s0 R1')))) `union` ftv_row (nfR Dx (apR s1 (apR sp R2')))
                 [<=] imgT s1 A1 Q1).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply W1 | apply W3 ]; apply N1; exact Hy. }
  assert (Z2 : frv_row (nfR Dx (apR s1 (apR sp (apR s0 R1')))) `union` frv_row (nfR Dx (apR s1 (apR sp R2')))
                 [<=] imgR s1 A1 Q1).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply W2 | apply W4 ]; apply N2; exact Hy. }
  pose proof (AtomSetProperties.subset_cardinal Z1) as c1. pose proof (AtomSetProperties.subset_cardinal Z2) as c2.
  pose proof (AtomSetProperties.subset_cardinal m1) as c3. pose proof (AtomSetProperties.subset_cardinal m2) as c4.
  pose proof (AtomSetProperties.remove_cardinal_1 m3) as c5. pose proof (AtomSetProperties.remove_cardinal_1 k3) as c6.
  unfold nuR, nu in *. clear -k1 C1 c1 c2 c3 c4 c5 c6. lia.
Qed.

Lemma rok_rm_rest : forall (A B C : atom -> Prop) l av R Dw n P' T' R' s0 Dw' n1 sp,
  rewrite_row l av Dw R n = Some (P', T', R', s0, Dw', n1) ->
  rok A B C (apR sp (apR s0 R)) -> rok A B C (apR sp R').
Proof.
  intros A B C l av R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros Dw n P' T' R' s0 Dw' n1 sp E H; cbn [rewrite_row] in E.
  - injection E as _ _ <- _ _ _. exact I.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk Dw r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk Dw r) l); injection E as _ _ <- <- _ _;
      rewrite apR_sbR_self, apR_Maybe in H; exact (proj2 (proj2 H)).
  - destruct (Nat.eqb l l').
    + injection E as _ _ <- <- _ _. rewrite apR_id, apR_Ext in H. exact (proj2 H).
    + destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as _ _ <- <- _ _. rewrite !apR_Ext in H. destruct H as [HT HR].
      rewrite apR_Ext. exact (conj HT (IH _ _ _ _ _ _ _ _ sp E1 HR)).
  - destruct (Nat.eqb l l').
    + injection E as _ _ <- <- _ _. rewrite apR_id, apR_Maybe in H. exact (proj2 (proj2 H)).
    + destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as _ _ <- <- _ _. rewrite !apR_Maybe in H. destruct H as (HP & HT & HR).
      rewrite apR_Maybe. exact (conj HP (conj HT (IH _ _ _ _ _ _ _ _ sp E1 HR))).
Qed.

Section Arm.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Local Notation sim := (gsimT (ax_live E)).

(* A step that renames no old atom: each is fixed or, if a presence atom, decided absent. *)
Lemma Ptw_triv : forall D PA PA' ht ht' hr hr' n Sg s D' n' S2,
  PkgF DT D Sg n s D' n' S2 ->
  (forall y, old n y -> ht' y = ht y) -> (forall y, old n y -> (PA' y <-> PA y)) ->
  (forall y, old n y -> sT s y = typ_Var y \/ (sT s y = typ_Bool /\ PA y)) ->
  (forall q, old n q -> hsimR E ht' hr' D' DT Sd Sr S2 (hr q) (sR s q) /\ PosR PA' (sR s q)) ->
  Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros D PA PA' ht ht' hr hr' n Sg s D' n' S2 Pk Hht HPA Hs Hq.
  destruct Pk as (((_ & _ & _ & _ & Kx & _) & _) & _).
  refine (conj _ (conj Hq _)).
  - intros x Hx Hn. destruct (Hs x Hx) as [Ev | (_ & C)]; [ | contradiction ].
    rewrite Ev. unfold Pos. cbn [hsim tok]. split; [ rewrite (Hht x Hx); apply sT_refl | ].
    intros HA. exact (Hn (proj1 (HPA x Hx) HA)).
  - intros p Hp Hpa. unfold PresImg. destruct (Hs p Hp) as [Ev | (Ev & _)]; rewrite Ev.
    + split; [ | cbn [presok]; exact (proj2 (HPA p Hp) Hpa) ].
      right. right. exists p. refine (conj eq_refl (conj _ _)).
      * rewrite (Hht p Hp). apply sT_refl.
      * destruct (Kx p Hp) as (_ & _ & _ & K). rewrite Ev in K. exact (teqD_sym _ _ _ K).
    + split; [ left; reflexivity | exact I ].
Qed.

(* After any substitution [sp], the rest of the rewrite, whatever its presence. *)
Lemma hsim_rm_rest : forall ht hr D Sg l av R Dw n P' T' R' s0 Dw' n1 sp X,
  rewrite_row l av Dw R n = Some (P', T', R', s0, Dw', n1) ->
  hsimR E ht hr D DT Sd Sr Sg X (apR sp (apR s0 R)) -> hsimR E ht hr D DT Sd Sr Sg (grest X l) (apR sp R').
Proof.
  intros ht hr D Sg l av R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros Dw n P' T' R' s0 Dw' n1 sp X Er H; cbn [rewrite_row] in Er.
  - injection Er as _ _ <- _ _ _. exact I.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk Dw r) l)); [ discriminate Er | ].
    destruct (rk_lacks (drk Dw r) l); injection Er as _ _ <- <- _ _;
      rewrite apR_sbR_self, apR_Maybe in H; cbn [hsimR] in H; exact (proj2 H).
  - destruct (Nat.eqb l l') eqn:El.
    + apply Nat.eqb_eq in El. subst l'. injection Er as _ _ <- <- _ _.
      rewrite apR_id, apR_Ext in H. cbn [hsimR] in H. exact (proj2 (proj2 H)).
    + apply Nat.eqb_neq in El.
      destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as _ _ <- <- _ _. rewrite !apR_Ext in H. cbn [hsimR] in H. destruct H as (Hp & HT & HR).
      pose proof (IH _ _ _ _ _ _ _ _ sp _ E1 HR) as A4.
      assert (Ne : l' <> l) by (intros C; exact (El (eq_sym C))).
      rewrite apR_Ext. cbn [hsimR].
      refine (conj (sT_trans _ _ _ _ (sT_pres_rest_o _ X l' l Ne) Hp)
                (conj _ (hsR_swap E DT Sd Sr ht hr D Sg Hub X l' l _ Ne A4))).
      exact (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ HT (sT_sym _ _ _ (sT_fld_rest_o _ X l' l Ne))).
  - destruct (Nat.eqb l l') eqn:El.
    + apply Nat.eqb_eq in El. subst l'. injection Er as _ _ <- <- _ _.
      rewrite apR_id, apR_Maybe in H. cbn [hsimR] in H. exact (proj2 H).
    + apply Nat.eqb_neq in El.
      destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as _ _ <- <- _ _. rewrite !apR_Maybe in H. cbn [hsimR] in H. destruct H as (Hi & HR).
      pose proof (IH _ _ _ _ _ _ _ _ sp _ E1 HR) as A4.
      assert (Ne : l' <> l) by (intros C; exact (El (eq_sym C))).
      pose proof (sT_pres_rest_o (ax_live E) X l' l Ne) as Ep'. pose proof (sT_fld_rest_o (ax_live E) X l' l Ne) as Ef'.
      rewrite apR_Maybe. cbn [hsimR]. refine (conj _ (hsR_swap E DT Sd Sr ht hr D Sg Hub X l' l _ Ne A4)).
      intros Ha'. destruct (Hi Ha') as (B1 & B2 & B3).
      refine (conj _ (conj (hpres_sim E ht DT Sd Sr Sg _ _ _ _ _ B2 (sT_sym _ _ _ Ep') (sT_sym _ _ _ Ef'))
                       (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ B3 (sT_sym _ _ _ Ef')))).
      intros Hb. exact (B1 (sT_trans _ _ _ _ (sT_sym _ _ _ Ep') Hb)).
Qed.

(* The field-succeeds arm when the second row ends in [Empty] or in a tail that lacks [l]:
   the rewrite reads the entry absent with a fresh field, the presence call decides the
   front absent ([pcall_vb]), the field call meets the fresh field ([VarLeafS]), and the
   rest call has fewer atoms than the rows ([atoms_B]). *)
Lemma fs_armB : forall v m k, TRIS DT E Sd Sr v m k -> VarLeafS DT E Sd Sr ->
  forall (D : denv) Sg l p T R1' R2 n R2' s0 D0 n1 ht hr PA GR,
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_rowD l (side_av (row_Maybe l (typ_Var p) T R1')) D R1' R2 n =
    Some (typ_Bool, typ_Var (ea n), R2', s0, D0, n1) ->
  ((s0 = sid /\ n1 = S n) \/
   (exists r, row_tail R2 = Some r /\
      s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) /\ n1 = n + 2)) ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg ->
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
  intros v m k IH VL D Sg l p T R1' R2 n R2' s0 D0 n1 ht hr PA GR Hn2 HPb Er Cs Hv Hd Hs Hkr
    HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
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
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ Er) as (D0r & Err & _).
  assert (Hnn : rewrite_row l (side_av R1) D R2 n <> None) by (rewrite Err; discriminate).
  destruct (pkg_rewriteAF_of DT D Sg R1 R2 l (typ_Var p) T R1' n Hd Hs Hkr Hh HPb' Hreq HR1 AR1 HR2 AR2 PR2
              Hnn HsatT LR1 ER2)
    as (P2 & T2 & R2x & s0x & D0x & n1x & S2 & Erx & Pk0 & _ & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HRR & HTr).
  rewrite Er in Erx. injection Erx as <- <- <- <- <- <-.
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (Hs0 & _ & _ & EvR2' & _ & _).
  destruct (rewrite_rowD_cases _ _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & _).
  assert (Hs0x : forall x, sT s0 x = typ_Var x) by (intros x; destruct Cs as [(-> & _)|(r & _ & -> & _)]; reflexivity).
  assert (Hs0p : apT s0 (typ_Var p) = typ_Var p) by exact (Hs0x p).
  assert (Hle : n < n1) by (destruct Cs as [(_ & ->)|(r & _ & _ & ->)]; lia).
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  destruct (PkgF_basic DT _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  assert (Hraw : raw l R2 = nil).
  { destruct (raw l R2) as [|e es] eqn:Ew; [ reflexivity | ]. exfalso.
    pose proof (rewrite_row_raw_found _ _ _ _ _ _ _ _ _ _ _ Err ltac:(rewrite Ew; discriminate)) as C.
    clear -C Hle. lia. }
  (* the presence call decides the front absent *)
  assert (Opn : old n p) by (apply (proj1 AP); cbn [ftv_typ]; clear; fsetdec).
  assert (HS2p : teqD DT (sT Sg p) (sT S2 p)).
  { destruct Pk0 as (((_ & _ & _ & _ & Kx & _) & _) & _). destruct (Kx p Opn) as (_ & _ & _ & K).
    rewrite (Hs0x p) in K. exact K. }
  assert (HS2pB : sT S2 p = typ_Bool) by (apply (teqD_Bool_inv DT); rewrite <- HPb at 1; exact HS2p).
  assert (AP1 : atT n1 (typ_Var p)) by exact (atT_mono n n1 _ ltac:(lia) AP).
  assert (AB : atT n1 typ_Bool) by (split; intros x Hx; cbn in Hx; fsetdec).
  assert (hA : teqD DT (apT S2 (typ_Var p)) (apT S2 typ_Bool)).
  { change (apT S2 (typ_Var p)) with (sT S2 p). rewrite HS2pB. apply teqD_refl. }
  destruct (pres_callF DT E Sd Sr Hub D0 S2 (typ_Var p) typ_Bool n1 (or_intror (or_intror (ex_intro _ p eq_refl)))
              (or_intror (or_introl eq_refl)) Hd0 Hss0 Hk0 AP1 AB EvP EvT_Bool hA) as (sp & D1 & n2 & S3 & EA & KA & _).
  destruct EA as (f0 & EA).
  destruct (pcall_vb _ _ _ _ _ _ _ (EA f0 (le_n _))) as (-> & -> & Spp & Spy & Spq).
  destruct (stable_okS_T D0 _ _ n1 sp D0 n1 (ex_intro _ f0 EA) Hd0 EvP EvT_Bool) as (Hsp & _).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KA) as K01.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  (* the simulation of the rewrite and the presence call *)
  pose proof (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) as GPos. cbn [presok] in GPos.
  assert (N0 : ~ old n (ea n)) by (intros H; exact (H n (le_n _) eq_refl)).
  set (ht' := fun y => if Atom.eq_dec y (ea n) then gfld GR l else ht y).
  set (PA' := fun y => PA y /\ old n y).
  assert (Hht : forall y, old n y -> ht' y = ht y).
  { intros y Hy. unfold ht'. destruct (Atom.eq_dec y (ea n)) as [->|_]; [ contradiction | reflexivity ]. }
  assert (HPA : forall y, old n y -> (PA' y <-> PA y)) by (intros y Hy; unfold PA'; tauto).
  assert (Pt0 : exists hr', Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s0 D0 S2).
  { assert (Hsx : forall y, old n y -> sT s0 y = typ_Var y \/ (sT s0 y = typ_Bool /\ PA y))
      by (intros y _; left; apply Hs0x).
    destruct Cs as [(-> & _)|(r & _ & -> & _)].
    - exists hr. apply (Ptw_triv D PA PA' ht ht' hr hr n Sg sid D0 n1 S2 Pk0 Hht HPA Hsx).
      intros q _. cbn [sR sid idr]. split; [ | exact I ]. cbn [hsimR].
      intros m0 _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
    - set (hr' := fun q => if Atom.eq_dec q (ea (S n)) then grest (hr r) l else hr q).
      exists hr'. apply (Ptw_triv D PA PA' ht ht' hr hr' n Sg _ D0 n1 S2 Pk0 Hht HPA Hsx).
      intros q Hq. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
      + split.
        * cbn [hsimR is_abs]. split; [ intros C; discriminate C | ].
          intros m0 _. unfold hr'. rewrite dec_same. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
        * unfold PosR. cbn [rok tok]. refine (conj I (conj _ I)). unfold PA'. intros (_ & C). exact (N0 C).
      + split; [ | exact I ]. cbn [hsimR]. intros m0 _. unfold hr'.
        destruct (Atom.eq_dec q (ea (S n))) as [->|_]; [ exfalso; exact (Hq (S n) (le_S _ _ (le_n _)) eq_refl) | ].
        exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  destruct Pt0 as (hr' & Pt0).
  assert (Ptp : Ptw E DT Sd Sr D0 PA' PA' ht' ht' hr' hr' n1 S2 sp D0 S3).
  { apply (Ptw_triv D0 PA' PA' ht' ht' hr' hr' n1 S2 sp D0 n1 S3 KA (fun _ _ => eq_refl) (fun _ _ => iff_refl _)).
    - intros y _. destruct (Atom.eq_dec y p) as [->|Hne]; [ right; split; [ exact Spp | ] | left; exact (Spy y Hne) ].
      unfold PA'. exact (conj GPos Opn).
    - intros q _. rewrite Spq. split; [ | exact I ]. cbn [hsimR].
      intros m0 _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  pose proof (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt0 Pk0 Ptp KA) as Pt1.
  (* the field call *)
  assert (Hpn : ea n <> p) by (intros C; apply N0; rewrite C; exact Opn).
  assert (Fa : apT sp (typ_Var (ea n)) = typ_Var (ea n)) by exact (Spy _ Hpn).
  destruct (rw_ldafFD DT l (side_av R1) D Sg S2 s0 D0 n n1 Pk0 R2 _ _ R2' D0r Err HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  destruct (pkg_next_T DT D Sg n _ D0 n1 S3 T K01 HTf AT PT FT LT) as (b1 & b2 & b3 & b4 & b5 & b6).
  rewrite <- apT_comp in b1, b2, b3, b4, b5, b6.
  destruct (pkg_next_T DT D0 S2 n1 sp D0 n1 S3 _ KA F3 F4 F5 AfT' LdT') as (c1 & c2 & c3 & c4 & c5 & c6').
  rewrite Fa in c1, c2, c3, c4, c5, c6'.
  assert (hB : teqD DT (apT S3 (apT sp (apT s0 T))) (apT S3 (typ_Var (ea n)))).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. rewrite <- (HTr Hraw). exact c6'. }
  assert (EvX : EvT (apT sp (apT s0 T))) by exact (EvT_ap sp _ Hsp (EvT_ap s0 T Hs0 EvTT)).
  destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1 O1)
    as (HT & OT & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HT OT AT) as [HTa OTa]. rewrite <- apT_comp in HTa, OTa.
  assert (HTb : hsim E ht' hr' D0 DT Sd Sr S3 (gfld GR l) (typ_Var (ea n))).
  { cbn [hsim]. unfold ht'. rewrite dec_same. apply sT_refl. }
  assert (OTb : Pos PA' (typ_Var (ea n))) by (unfold Pos; cbn [tok]; unfold PA'; intros (_ & C); exact (N0 C)).
  destruct (vl_fnf DT E Sd Sr Hub D0 S3 (apT sp (apT s0 T)) (ea n) n1 ht' hr' PA' (gfld GR l) VL Hd1 Hs1 Hk1
              b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 EvX (EvT_ea n) hB (conj HTa (conj HTb (conj OTa OTb))))
    as (s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & EB & KB & Pt2).
  destruct (stable_okS_T D0 _ _ n1 s1 D2 n3 EB Hd1 (EvT_nfT _ _ EvX) (EvT_nfT _ _ (EvT_ea n))) as (Hs1' & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KB) as (Hd2 & Hss2 & Hk2).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 KB) as K012.
  (* the rests *)
  destruct (pkg_next_R DT D Sg n _ D0 n1 S3 R1' K01 HR1' AR1' PR1' FR1' LR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  rewrite <- apR_comp in e1, e2, e3, e4, e5, e6.
  destruct (pkg_next_R DT D0 S3 n1 s1 D2 n3 S4 _ KB e1 e2 e3 e4 e5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT D0 S2 n1 sp D0 n1 S3 R2' KA F6 F7 F8 AfR2' LdR2') as (e1' & e2' & e3' & e4' & e5' & e6').
  destruct (pkg_next_R DT D0 S3 n1 s1 D2 n3 S4 _ KB e1' e2' e3' e4' e5') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR s1 (apR sp (apR s0 R1'))))
    by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp (EvR_ap s0 _ Hs0 EvR1'))).
  assert (EvR2c : EvR (apR s1 (apR sp R2'))) by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp EvR2')).
  assert (Hf1 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp (apR s0 R1'))))).
  { eapply reqD_trans; [ exact e6 | exact g6 ]. }
  assert (HC : reqD DT (apR S4 (apR s1 (apR sp (apR s0 R1')))) (apR S4 (apR s1 (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ apply reqD_sym; exact HRR | ].
    eapply reqD_trans; [ exact e6' | exact g6' ]. }
  destruct (nf_pair DT D2 S4 n3 _ _ (proj2 Hk2) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2'' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & _).
  assert (Hnu : nuR (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) < nuR R1 R2).
  { destruct (Stable_and _ _ (ex_intro _ f0 EA) EB) as (f1 & EAB). destruct (EAB f1 (le_n _)) as (EA1 & EB1).
    exact (atoms_B f1 R1 R2 n l p T R1' R2' s0 D0 n1 sp D0 n1 s1 D2 n3 Hh AR1 AR2 Cs W1 W2 EA1
             ltac:(rewrite Fa; exact EB1) D2). }
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 KB) as [_ A2R].
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
  destruct (A2R _ _ HRa ORa e2) as [HRb ORb].
  destruct (A1R R2 _ H2 O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  pose proof (hsim_rm_rest ht' hr' D0 S3 _ _ _ _ _ _ _ _ _ _ _ sp GR Err HB) as HR2s.
  pose proof (rok_rm_rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Err OB) as OR2s.
  destruct (A2R _ _ HR2s OR2s e2') as [HRb' ORb'].
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb) as HRc.
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb') as HRc'.
  destruct (proj2 IH D2 S4 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 ht2 hr2 PA2
              (grest GR l))
    as (s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & EC & KC & Pt3).
  - unfold Below3. left. clear -Hnu Hv. lia.
  - exact Hd2.
  - exact Hss2.
  - exact Hk2.
  - exact (snb_nf D2 S4 _ g5').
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
  - exists (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5, ht3, hr3, PA3.
    refine (conj _ (conj _ _)).
    + eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EA) (Stable_and _ _ EB EC))) ].
      intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb & Hcc).
      exact (unify_rD_rw f D R1 R2 n l (typ_Var p) T R1' typ_Bool (typ_Var (ea n)) R2' s0 _ n1 sp _ n1
               s1 D2 n3 s2 D3 n4 Hh eq_refl Hn1 Hn2 Er ltac:(rewrite Hs0p; exact Ha) ltac:(rewrite Fa; exact Hb) Hcc).
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K012 KC).
    + exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 KB) K012 Pt3 KC).
Qed.

End Arm.
