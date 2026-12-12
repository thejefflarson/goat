(* Completeness of algorithm W, stage 7.8ct: the present arm at a re-choice set
   (docs/design/phase7-proof-plan.md, 7.8cs "Next").

   The present arm runs a prefix (the rewrite and the presence call), a field call and a
   rest call.  The prefix passes on [AOk] of its composite step; the field call goes
   through [TRISA]'s type half there ([trisA_fnf]), or is the variable leaf when the
   rewrite extended a tail; [rest_afterA] makes the rest call at the set the field call
   passes on and joins the re-choices; [pull_step] pulls the result back through the
   prefix.  [Ao_rw_gen] reads [Ao] of the rewrite's outputs off [Ao] of the row it
   rewrote, read through the rewrite's own step: a found entry, or a fresh tail.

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
Require Import Goat.GoatCompleteClashArm.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteFcStep.
Require Import Goat.GoatCompleteFcLeaf.
Require Import Goat.GoatCompleteFcArm.
Require Import Goat.GoatSubst.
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
Require Import Goat.GoatCompleteThread.

(* A rewrite's rest and found entry, read through any later step [s], keep [Ao] of the row
   it rewrote, read through the rewrite's own step and then [s]. *)
Lemma Ao_rw_gen : forall DT AO S l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> forall s,
  AoR DT AO S (apR s (apR s0 R)) ->
  (AoR DT AO S (apR s R') /\
   (forall l2, l2 <> l -> rlacksD DT l2 (apR S (apR s (apR s0 R))) = true -> rlacksD DT l2 (apR S (apR s R')) = true)) /\
  (is_abs (apT S (apT s P')) = false -> Ao DT AO S (apT s T')).
Proof.
  intros DT AO S l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 E s HA; cbn [rewrite_row] in E.
  - injection E as <- <- <- <- _ _. refine (conj (conj I (fun _ _ H => H)) _). intros C. discriminate C.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk D r) l); injection E as <- <- <- <- _ _;
      rewrite apR_sbR_self, apR_Maybe in HA; destruct HA as (HP & Hc & HR);
      (refine (conj (conj HR _) _);
       [ intros l2 Hne H; rewrite apR_sbR_self, apR_Maybe in H; rewrite apR_Maybe in H; cbn [rlacksD] in H;
         destruct (Nat.eqb l2 l) eqn:El; [ apply Nat.eqb_eq in El; contradiction | exact H ]
       | intros Hab; destruct Hc as [[Ha _]|HT]; [ rewrite Ha in Hab; discriminate Hab | exact HT ] ]).
  - destruct (Nat.eqb l l') eqn:Ell.
    + apply Nat.eqb_eq in Ell. subst l'. injection E as <- <- <- <- _ _.
      rewrite apR_id, apR_Ext in HA. destruct HA as [HT HR]. refine (conj (conj HR _) (fun _ => HT)).
      intros l2 _ H. rewrite apR_id, ?apR_Ext in H. cbn [rlacksD] in H. apply Bool.andb_true_iff in H as [_ H]. exact H.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- _ _. rewrite apR_Ext, apR_Ext in HA. destruct HA as [HT HR].
      destruct (IH _ _ _ _ _ _ _ E1 s HR) as [[I1 I2] I3].
      refine (conj (conj _ _) I3).
      * rewrite apR_Ext. exact (conj HT I1).
      * intros l2 Hne H. rewrite ?apR_Ext in H; rewrite ?apR_Ext.
        cbn [rlacksD] in H |- *. apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. exact (I2 l2 Hne H2).
  - destruct (Nat.eqb l l') eqn:Ell.
    + apply Nat.eqb_eq in Ell. subst l'. injection E as <- <- <- <- _ _.
      rewrite apR_id, apR_Maybe in HA. destruct HA as (HP & Hc & HR). refine (conj (conj HR _) _).
      * intros l2 Hne H. rewrite apR_id, ?apR_Maybe in H. cbn [rlacksD] in H.
        destruct (Nat.eqb l2 l) eqn:E2; [ apply Nat.eqb_eq in E2; contradiction | exact H ].
      * intros Hab. destruct Hc as [[Ha _]|HT]; [ rewrite Ha in Hab; discriminate Hab | exact HT ].
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- _ _. rewrite apR_Maybe, apR_Maybe in HA. destruct HA as (HP & Hc & HR).
      destruct (IH _ _ _ _ _ _ _ E1 s HR) as [[I1 I2] I3].
      assert (Hne : l' <> l) by (intros C; subst; rewrite Nat.eqb_refl in Ell; discriminate Ell).
      refine (conj (conj _ _) I3).
      * rewrite apR_Maybe. refine (conj HP (conj _ I1)).
        destruct Hc as [[Hab Hl]|HT]; [ left; exact (conj Hab (I2 l' Hne Hl)) | right; exact HT ].
      * intros l2 Hne2 H. rewrite ?apR_Maybe in H; rewrite ?apR_Maybe. cbn [rlacksD] in H |- *.
        destruct (Nat.eqb l2 l'); [ apply Bool.andb_true_iff in H as [H1 H2]; rewrite H1; exact (I2 l2 Hne2 H2)
                                 | exact (I2 l2 Hne2 H) ].
Qed.

(* A present front entry is read as [Ao] with its rest. *)
Lemma Ao_head : forall DT AO Sg R l P T R', row_head R = Some (l, P, T, R') -> AoR DT AO Sg R ->
  apT Sg P = typ_Unit -> Ao DT AO Sg T /\ AoR DT AO Sg R'.
Proof.
  intros DT AO Sg R l P T R' Hh HA HU. destruct R as [ | r | l0 T0 R0 | l0 P0 T0 R0 ]; cbn [row_head] in Hh;
    try discriminate Hh; injection Hh as <- <- <- <-; [ exact HA | ].
  destruct HA as (_ & [[Ha _]|HT] & HR); [ rewrite HU in Ha; discriminate Ha | exact (conj HT HR) ].
Qed.

Section ThreadF.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* [tris_fnf] at a re-choice set. *)
Lemma trisA_fnf : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg T1 T2 n ht hr PA G Cf,
  Below3 (nuT (nfT D T1) (nfT D T2)) (tsz (apT Sg T1)) 0 v m k ->
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) -> Ao DT AO Sg T1 -> Ao DT AO Sg T2 ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg ->
  pf T1 -> pf T2 -> atT n T1 -> atT n T2 -> psA Sg T1 -> psA Sg T2 ->
  af DT Sg T1 -> af DT Sg T2 -> ldT D Sg T1 -> ldT D Sg T2 -> EvT T1 -> EvT T2 ->
  teqD DT (apT Sg T1) (apT Sg T2) -> SimT E DT Sd Sr ht hr PA G D Sg T1 T2 ->
  FcT D Cf (nfT D T1) -> FcT D Cf (nfT D T2) ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_tD f D (nfT D T1) (nfT D T2) n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IH AO D Sg T1 T2 n ht hr PA G Cf Hb HAo HAp Ao1 Ao2 Hd Hs Hk H1 H2 A1 A2 P1 P2 F1 F2 L1 L2 E1 E2 Heq HS.
  destruct (nf_pairT DT D Sg n T1 T2 (proj2 Hk) H1 H2 A1 A2 P1 P2 F1 F2 L1 L2 E1 E2 Heq)
    as (n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & hC & Hsz).
  apply (proj1 IH AO D Sg (nfT D T1) (nfT D T2) n ht hr PA G Cf); try assumption.
  - rewrite Hsz. exact Hb.
  - exact (proj1 (Ao_nf DT AO D Sg (proj2 Hk)) _ Ao1).
  - exact (proj1 (Ao_nf DT AO D Sg (proj2 Hk)) _ Ao2).
  - exact (SimT_nf DT E Sd Sr Hub ht hr PA G D Sg T1 T2 HS).
Qed.

Lemma Below3_le_lt : forall a b c v m k, a <= v -> b < m -> Below3 a b c v m k.
Proof.
  intros a b c v m k Ha Hb. unfold Below3. destruct (Nat.eq_dec a v) as [->|Ne]; [ right; split; [ reflexivity | left; exact Hb ] | left; lia ].
Qed.

(* After a field call that re-chose its base [S] on [AO] to [Sg'], the rest call goes through
   [TRISA] at the set the field call passes on, and its re-choice is pulled back to one of
   [S] on [AO]. *)
Lemma rest_afterA : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D1 : denv) S n1 PA1 ht1 hr1 GR Y1 Y2 Sg' s1 D2 n2 S4 ht2 hr2 PA2 A2 Q2 C1 C2,
  (forall x, x `in` AO -> old n1 x) -> (forall x, x `in` AO -> ~ PA1 x) ->
  ReOk DT AO D1 S Sg' -> PkgF DT D1 Sg' n1 s1 D2 n2 S4 ->
  Ptw E DT Sd Sr D1 PA1 PA2 ht1 ht2 hr1 hr2 n1 Sg' s1 D2 S4 -> Base n1 n2 s1 A2 Q2 -> OkS s1 ->
  prf Y1 -> prf Y2 -> atR n1 Y1 -> atR n1 Y2 -> psAr S Y1 -> psAr S Y2 ->
  afr DT S Y1 -> afr DT S Y2 -> ldR D1 S Y1 -> ldR D1 S Y2 -> EvR Y1 -> EvR Y2 ->
  AoR DT AO S Y1 -> AoR DT AO S Y2 ->
  hsimR E ht1 hr1 D1 DT Sd Sr S GR Y1 -> hsimR E ht1 hr1 D1 DT Sd Sr S GR Y2 -> PosR PA1 Y1 -> PosR PA1 Y2 ->
  reqD DT (apR S Y1) (apR S Y2) ->
  Below3 (nuR (nfR D2 (apR s1 Y1)) (nfR D2 (apR s1 Y2))) (rsz (apR S Y1))
    (rlen (nfR D2 (apR s1 Y1)) + rlen (nfR D2 (apR s1 Y2))) v m k ->
  FcStepW PA1 n1 C1 s1 D2 C2 -> FcR D2 C2 (apR s1 Y1) -> FcR D2 C2 (apR s1 Y2) ->
  exists Sg'' s2 D3 n3 S5 ht3 hr3 PA3, ReOk DT AO D1 S Sg'' /\
    Stable (fun f => unify_rD f D2 (nfR D2 (apR s1 Y1)) (nfR D2 (apR s1 Y2)) n2 = Some (s2, D3, n3)) /\
    PkgF DT D1 Sg'' n1 (scomp s2 s1) D3 n3 S5 /\ Ptw E DT Sd Sr D1 PA1 PA3 ht1 ht3 hr1 hr3 n1 Sg'' (scomp s2 s1) D3 S5 /\
    exists C3, FcStepW PA1 n1 C1 (scomp s2 s1) D3 C3 /\ rkres D2 D3 (sR s2).
Proof.
  intros v m k IHA AO D1 S n1 PA1 ht1 hr1 GR Y1 Y2 Sg' s1 D2 n2 S4 ht2 hr2 PA2 A2 Q2 C1 C2 HAo HAp Ro KB Pt2 Bs Hs1
    PY1 PY2 AY1 AY2 SY1 SY2 FY1 FY2 LY1 LY2 EY1 EY2 AoY1 AoY2 HY1 HY2 OY1 OY2 Hreq Hb Wf Fc1 Fc2.
  pose proof (ReOk_ReAgree _ _ _ _ _ Ro) as Ra.
  pose proof Ro as (Rt & Rr & Rc & Rk).
  pose proof (ReOk_sc _ _ _ _ _ Ro) as Rs.
  pose proof (proj2 (Pos_NoPres PA1 AO HAp) _ OY1) as No1.
  pose proof (proj2 (Pos_NoPres PA1 AO HAp) _ OY2) as No2.
  pose proof (proj2 (psA_re AO S Sg' Rt) _ No1 SY1) as SY1r.
  pose proof (proj2 (psA_re AO S Sg' Rt) _ No2 SY2) as SY2r.
  pose proof (proj2 (ld_re AO S Sg' Rt D1) _ No1 LY1) as LY1r.
  pose proof (proj2 (ld_re AO S Sg' Rt D1) _ No2 LY2) as LY2r.
  pose proof (proj2 (af_re AO S Sg' Rt Rr Rs DT) _ No1 PY1 FY1) as FY1r.
  pose proof (proj2 (af_re AO S Sg' Rt Rr Rs DT) _ No2 PY2 FY2) as FY2r.
  pose proof (proj2 (ao_teqD DT AO S Sg' Ra) _ AoY1) as Br1.
  pose proof (proj2 (ao_teqD DT AO S Sg' Ra) _ AoY2) as Br2.
  pose proof (proj2 (Ao_re DT AO S Sg' Ra) _ No1 PY1 SY1 AoY1) as Ar1.
  pose proof (proj2 (Ao_re DT AO S Sg' Ra) _ No2 PY2 SY2 AoY2) as Ar2.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KB) as (Hd2 & Hss2 & Hk2).
  destruct (pkg_next_R DT D1 Sg' n1 s1 D2 n2 S4 _ KB PY1 AY1 SY1r FY1r LY1r) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT D1 Sg' n1 s1 D2 n2 S4 _ KB PY2 AY2 SY2r FY2r LY2r) as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (Hf1 : reqD DT (apR S Y1) (apR S4 (apR s1 Y1))) by (eapply reqD_trans; [ exact Br1 | exact g6 ]).
  assert (HC : reqD DT (apR S4 (apR s1 Y1)) (apR S4 (apR s1 Y2))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ exact Hreq | ].
    eapply reqD_trans; [ exact Br2 | exact g6' ]. }
  destruct (nf_pair DT D2 S4 n2 _ _ (proj2 Hk2) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5'
              (EvR_ap s1 _ Hs1 EY1) (EvR_ap s1 _ Hs1 EY2) HC)
    as (n1' & n2' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  destruct (AOk_step DT E Sd Sr AO D1 Sg' n1 s1 D2 n2 S4 A2 Q2 PA1 PA2 ht1 ht2 hr1 hr2 KB Pt2 Bs HAo HAp)
    as (St & HAo2 & HAp2 & Hy & Hq).
  destruct (Ao_ap DT AO _ Sg' n1 s1 D2 n2 S4 (PkgF_PkgD DT _ _ _ _ _ _ _ KB) Hy Hq) as [_ ApR].
  pose proof (proj2 (Ao_nf DT _ D2 S4 (proj2 Hk2)) _ (ApR _ PY1 AY1 Ar1)) as AoN1.
  pose proof (proj2 (Ao_nf DT _ D2 S4 (proj2 Hk2)) _ (ApR _ PY2 AY2 Ar2)) as AoN2.
  pose proof (proj2 (hsim_re DT E Sd Sr AO ht1 hr1 D1 S Sg' Rt) _ _ No1 HY1) as HY1r.
  pose proof (proj2 (hsim_re DT E Sd Sr AO ht1 hr1 D1 S Sg' Rt) _ _ No2 HY2) as HY2r.
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 KB) as [_ A2R].
  destruct (A2R _ _ HY1r OY1 AY1) as [HRb ORb].
  destruct (A2R _ _ HY2r OY2 AY2) as [HRb' ORb'].
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb) as HRc.
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb') as HRc'.
  assert (Hsz : rsz (apR S4 (nfR D2 (apR s1 Y1))) = rsz (apR S Y1)).
  { rewrite Hszn. symmetry. exact (reqD_rsz _ _ _ Hf1). }
  destruct (proj2 IHA _ D2 S4 (nfR D2 (apR s1 Y1)) (nfR D2 (apR s1 Y2)) n2 ht2 hr2 PA2 GR C2
              ltac:(rewrite Hsz; exact Hb) HAo2 HAp2 AoN1 AoN2 Hd2 Hss2 Hk2 (snb_nf D2 S4 _ g5')
              n1' n2' n3' n4' n5' n6' n7' n8' n9' n10' n11' n12' hC
              (conj HRc (conj HRc' (conj (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb'))))
              (proj2 (FcT_nf D2 C2) _ Fc1) (proj2 (FcT_nf D2 C2) _ Fc2))
    as (Sg4 & s2 & D3 & n3 & S5 & ht3 & hr3 & PA3 & Ro2 & EC & KC & Pt3 & (C3 & Wr)).
  destruct (pull_step DT E Sd Sr Hub D1 Sg' n1 s1 D2 n2 S4 AO _ PA1 PA2 PA3 ht1 ht2 ht3 hr1 hr2 hr3 Sg4 s2 D3 n3 S5
              Rk KB Pt2 St HAp HAp2 Ro2 KC Pt3) as (Sg5 & Ro5 & Pk5 & Pt5).
  exists Sg5, s2, D3, n3, S5, ht3, hr3, PA3.
  refine (conj (ReOk_trans _ _ _ _ _ _ Ro Ro5) (conj EC (conj Pk5 (conj Pt5 (ex_intro _ C3 _))))).
  refine (conj (FcStepW_seq E DT Sd Sr D1 Sg' n1 s1 D2 n2 S4 Sg4 s2 D3 n3 S5 PA1 PA2 ht1 ht2 hr1 hr2 C1 C2 C3 KB Pt2 KC Wf Wr) _).
  destruct KC as ((_ & _ & Rkc & _) & _). exact Rkc.
Qed.

(* [rw_armF] at a re-choice set.  The prefix is the rewrite and the presence call; the field
   call goes through [TRISA] at the set the prefix passes on (or is the variable leaf when
   the rewrite extended a tail), and [rest_afterA] makes the rest call and joins the two
   re-choices. *)
Lemma rw_armA : forall v m k, TRISA DT E Sd Sr v m k -> VarLeafS DT E Sd Sr ->
  forall AO (D : denv) Sg R1 R2 n l P T R1' ht hr PA GR Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) -> AoR DT AO Sg R1 -> AoR DT AO Sg R2 ->
  row_head R1 = Some (l, P, T, R1') -> (forall r, R1 <> row_Var r) -> (forall s, R2 <> row_Var s) ->
  apT Sg P = typ_Unit -> rsz (apR Sg R1) <= m -> nuR R1 R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 -> FcR D Cf R1 -> FcR D Cf R2 ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IHA VL AO D Sg R1 R2 n l P T R1' ht hr PA GR Cf HAo HAp AoR1 AoR2 Hh Hn1 Hn2 HP Hm Hv Hd Hs Hk _
    HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (G1 & G2 & Q1 & Q2) Fc1 Fc2.
  destruct (row_frontF DT D Sg n R1 l P T R1' Hh HR1 AR1 PR1 FR1 LR1 ER1 HP)
    as (HPf & HTf & Hr1' & Ap & At & Ar1' & PsT & PsR1' & AfT & AfR1' & LdT & LdR1' & EvTT & EvR1' & EvPP & Hsz).
  pose proof (tsz_pos (apT Sg T)) as Hpos.
  destruct (rewrite_ucF DT E Sd Sr Hub D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2)
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & sp & D1 & n2 & S3 & E0 & Pk0 & HPU & F1 & F2 & F3 & F4 & F5
        & F6 & F7 & F8 & HTT & HRR & EA & KAF & Sh0 & XA & (D0r & E0r & Pk0r & ED0r)).
  destruct (rewrite_rowD_sound l (side_av R1) D R1' R2 n P' T' R2' s0 D0 n1 E0 ER2) as (Hs0 & EP' & ET' & ER2' & _ & _).
  destruct (rw_ldafF DT l (side_av R1) D Sg S2 s0 D0r n n1 Pk0r R2 P' T' R2' E0r HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  apply (proj1 (ld_lack_rest D0r n1 l (apR s0 R1') R2' S2)) in LdT'.
  apply (proj2 (ld_lack_rest D0r n1 l (apR s0 R1') R2' S2)) in LdR2'.
  rewrite <- ED0r in LdT', LdR2'.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  destruct (stable_okS_T D0 (apT s0 P) P' n1 sp D1 n2 EA Hd0 (EvT_ap s0 P Hs0 EvPP) EP') as (Hsp & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KAF) as (Hd1 & Hss1 & Hk1).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KAF) as K01.
  destruct (XA ht hr PA GR G1 G2 Q1 Q2) as (ht1 & hr1 & PA1 & Pt1 & HT' & OT' & HR2' & OR2').
  destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l P T R1' Hh (unit_not_abs Sg P HP) G1 Q1)
    as (HT & OT & HR1' & OR1').
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HT OT At) as [HTa OTa]. rewrite <- apT_comp in HTa, OTa.
  destruct (A1R R1' _ HR1' OR1' Ar1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
  destruct (rewrite_rowD_cases _ _ _ _ _ _ _ _ _ _ _ _ E0) as (W1 & W2 & Cs).
  (* the prefix: the rewrite, then the presence call *)
  destruct (row_head_facts _ _ _ _ _ Hh) as (H1 & H2 & H3 & H4 & H5 & H6 & _ & _).
  set (A := ftv_row R1 `union` ftv_row R2). set (Q := frv_row R1 `union` frv_row R2).
  pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OA.
  pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
  assert (B0P : Base n n1 s0 A Q /\ ftv_typ P' [<=] imgT s0 A Q /\ frv_typ P' [<=] imgR s0 A Q).
  { destruct Cs as [(Es0 & _ & En1 & I1 & I2 & _ & _)|[(_ & _ & _ & EQ' & _)|[(r & _ & _ & _ & EQ' & _)|(r & Et & _ & Es0 & EQ' & _ & _ & En1)]]].
    - subst s0 n1. destruct (img_sid A Q) as [E1 E2]. refine (conj (proj1 (Prog_sid n A Q OA OQ)) (conj _ _));
        unfold A, Q in *; clear -I1 I2 E1 E2; fsetdec.
    - rewrite EQ' in HPU. discriminate HPU.
    - rewrite EQ' in HPU. discriminate HPU.
    - subst n1 P'.
      assert (Hr : r `in` Q) by (unfold Q; pose proof (row_tail_frv R2 r Et); fsetdec).
      assert (Fr1 : forall y, y `in` ftv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                     ~ old n y /\ old (n + 3) y).
      { clear. intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
          try (apply AtomSetFacts.singleton_iff in Hy; subst y); try fsetdec;
          (split; [ apply old_fresh | apply old_ea ]; lia). }
      assert (Fr2 : forall y, y `in` frv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                     ~ old n y /\ old (n + 3) y).
      { clear. intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
          try fsetdec. apply AtomSetFacts.singleton_iff in Hy; subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
      destruct (Base_sbR n (n + 3) r _ A Q ltac:(lia) OA OQ Hr Fr1 Fr2) as (B0 & _ & _ & S03 & _).
      rewrite <- Es0 in B0, S03. refine (conj B0 (conj _ _)); cbn [ftv_typ frv_typ].
      + intros y Hy. apply S03. clear -Hy. cbn. fsetdec.
      + intros y Hy. clear -Hy. fsetdec. }
  destruct B0P as (B0 & SP1 & SP2).
  destruct (Base_apT _ _ _ _ _ P B0 ltac:(unfold A; clear -H1; fsetdec) ltac:(unfold Q; clear -H2; fsetdec)) as (AtP0 & SXp1 & SXp2).
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  destruct EA as (fa & EAf). pose proof (EAf fa (le_n _)) as EA0.
  assert (Pp : Prog n1 n2 sp (imgT s0 A Q) (imgR s0 A Q)).
  { apply (unify_atoms_progress fa D0 (apT s0 P) P' n1 sp D1 n2 EA0 Hd0 (EvT_ap s0 P Hs0 EvPP) EP' AtP0 F2);
      [ clear -SXp1 SP1; fsetdec | clear -SXp2 SP2; fsetdec | exact O1T | exact O1Q ]. }
  pose proof (Base_comp_eq _ _ _ _ _ _ _ B0 (proj1 Pp)) as Bpre.
  set (AOf := AOk AO Sg (scomp sp s0) A Q).
  destruct (AOk_step DT E Sd Sr AO D Sg n (scomp sp s0) D1 n2 S3 A Q PA PA1 ht ht1 hr hr1 K01 Pt1 Bpre HAo HAp)
    as (St & HAo1 & HAp1 & Hy & Hq).
  destruct (Ao_ap DT AO AOf Sg n (scomp sp s0) D1 n2 S3 (PkgF_PkgD DT _ _ _ _ _ _ _ K01) Hy Hq) as [ApT ApR].
  destruct (Ao_head DT AO Sg R1 l P T R1' Hh AoR1 HP) as (AoT & AoR1').
  pose proof (ApT T HTf At AoT) as AoTa. rewrite <- apT_comp in AoTa.
  pose proof (ApR R1' Hr1' Ar1' AoR1') as AoRa. rewrite <- apR_comp in AoRa.
  pose proof (ApR R2 HR2 AR2 AoR2) as AoR2a. rewrite <- apR_comp in AoR2a.
  destruct (Ao_rw_gen DT AOf S3 l _ D R2 n P' T' R2' s0 D0r n1 E0r sp AoR2a) as [[AoR2'a _] AoT'f].
  assert (Habs : is_abs (apT S3 (apT sp P')) = false).
  { rewrite <- (teqD_is_abs _ _ _ (pkg_facD_T DT S2 n1 sp D1 n2 S3 P' (PkgF_PkgD DT _ _ _ _ _ _ _ KAF) F1 F2)).
    rewrite HPU. reflexivity. }
  pose proof (AoT'f Habs) as AoT'a.
  (* the fields *)
  destruct (pkg_next_T DT D Sg n s0 D0 n1 S2 T Pk0 HTf At PsT AfT LdT) as (b1 & b2 & b3 & b4 & b5 & b6).
  assert (hBB : teqD DT (apT S2 (apT s0 T)) (apT S2 T')).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. apply teqD_sym. exact HTT. }
  destruct (arrow_second_call DT D0 S2 n1 sp D1 n2 S3 (apT s0 T) T' KAF b1 F3 b2 F4 b3 F5 b4 AfT' b5 LdT' hBB)
    as (c1 & c1' & c2 & c2' & c3 & c3' & c4 & c4' & c5 & c5' & hB).
  destruct (pkg_next_T DT D0 S2 n1 sp D1 n2 S3 (apT s0 T) KAF b1 b2 b3 b4 b5) as (_ & _ & _ & _ & _ & b7).
  assert (mB : tsz (apT S3 (apT sp (apT s0 T))) < m).
  { rewrite <- (teqD_tsz _ _ _ b7). rewrite <- (teqD_tsz _ _ _ b6). lia. }
  assert (EvB : EvT (apT sp (apT s0 T))) by exact (EvT_ap sp _ Hsp (EvT_ap s0 T Hs0 EvTT)).
  assert (EvB' : EvT (apT sp T')) by exact (EvT_ap sp _ Hsp ET').
  assert (HsP : forall p, P = typ_Var p -> old n p).
  { intros p ->. apply (proj1 Ap). cbn [ftv_typ]. clear. fsetdec. }
  assert (Below : forall X Y, nuT X Y <= v -> tsz (apT S3 X) < m -> Below3 (nuT X Y) (tsz (apT S3 X)) 0 v m k).
  { intros X Y I1 I2. unfold Below3. destruct (Nat.eq_dec (nuT X Y) v) as [Ev|Ne]; [ right; split; [ exact Ev | left; exact I2 ] | left; lia ]. }
  (* FieldClass: what the prefix gives the field call, and what it owes the rest *)
  destruct (fc_head D Cf R1 l P T R1' Hh Fc1) as (FcP & FcTT & FcR1').
  assert (HPp : P = typ_Unit \/ exists p, P = typ_Var p)
    by (destruct P; try discriminate HP; first [ left; reflexivity | right; eexists; reflexivity ]).
  assert (HPq : P' = typ_Unit \/ exists q, P' = typ_Var q)
    by (destruct P'; try discriminate HPU; first [ left; reflexivity | right; eexists; reflexivity ]).
  assert (Hs0T : forall y, sT s0 y = typ_Var y).
  { intros y. destruct (rewrite_row_shape _ _ _ _ _ _ _ _ _ _ _ E0r) as [->|(r0 & P0 & a0 & r0' & -> & _)]; reflexivity. }
  assert (Ps0 : apT s0 P = P) by (destruct HPp as [->|(p0 & ->)]; [ reflexivity | exact (Hs0T p0) ]).
  destruct (proj1 (unify_tD_sound fa) _ _ _ _ _ _ _ EA0 Hd0 (EvT_ap s0 P Hs0 EvPP) EP') as (_ & HtP & _).
  pose proof Sh0 as Sh0'. rewrite Ps0 in HtP, Sh0'.
  assert (RkU : rkres D D1 (sR (scomp sp s0))) by (destruct K01 as ((_ & _ & Rk & _) & _); exact Rk).
  destruct (ptw_facts E DT Sd Sr D Sg n (scomp sp s0) D1 n2 S3 PA PA1 ht ht1 hr hr1 K01 Pt1) as (Fp & Fx & Fq).
  assert (Rk0 : rkres D D0 (sR s0)) by (destruct Pk0 as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Gflat : (forall y, sT sp y = typ_Var y \/ sT sp y = typ_Unit) -> (forall q, sR sp q = row_Var q) ->
            (forall q, sR s0 q = row_Var q \/ exists l0 e a r', sR s0 q = row_Maybe l0 (typ_Var e) (typ_Var a) (row_Var r') /\ sT sp e = typ_Unit) ->
            (FcLeaf PA Cf (scomp sp s0) D1 -> FcT D1 (fun b => apT (scomp sp s0) (Cf b)) (nfT D1 (apT sp T'))) ->
            exists Cj, FcT D1 Cj (nfT D1 (apT sp (apT s0 T))) /\ FcT D1 Cj (nfT D1 (apT sp T')) /\
              forall s2 (D2 : denv) C2, rkres D1 D2 (sR s2) ->
                teqD D2 (apT s2 (nfT D1 (apT sp (apT s0 T)))) (apT s2 (nfT D1 (apT sp T'))) ->
                FcStepW PA1 n2 Cj s2 D2 C2 -> FcStepW PA n Cf (scomp s2 (scomp sp s0)) D2 C2).
  { intros Fy Fr Fs FT'.
    pose proof (fc_flat_leaf PA Cf sp s0 D1 Fy Fr Hs0T Fs) as Fl.
    exists (fun b => apT (scomp sp s0) (Cf b)). refine (conj _ (conj (FT' Fl) _)).
    - pose proof (proj1 (FcLeaf_ap PA Cf _ D D1 Fl RkU) T OT FcTT) as H. rewrite <- apT_comp in H. exact H.
    - intros s2 D2 C2 Rk _ W.
      exact (FcStepO_comp (old n) (old n) (old n2) (old n2) PA PA1 Cf _ C2 (scomp sp s0) s2 D1 D2 Fp Fx Fq Rk
               (FcLeaf_W PA Cf _ D1 n Fl) W). }
  assert (Op : forall p, P = typ_Var p -> old n p) by (intros p ->; apply (proj1 Ap); cbn [ftv_typ]; clear; fsetdec).
  assert (PAp : forall p, P = typ_Var p -> PA p) by (intros p Ep; pose proof (front_pos _ _ _ R1 l P T R1' Hh Q1) as H; rewrite Ep in H; exact H).
  assert (J : exists Cj, FcT D1 Cj (nfT D1 (apT sp (apT s0 T))) /\ FcT D1 Cj (nfT D1 (apT sp T')) /\
              forall s2 (D2 : denv) C2, rkres D1 D2 (sR s2) ->
                teqD D2 (apT s2 (nfT D1 (apT sp (apT s0 T)))) (apT s2 (nfT D1 (apT sp T'))) ->
                FcStepW PA1 n2 Cj s2 D2 C2 -> FcStepW PA n Cf (scomp s2 (scomp sp s0)) D2 C2).
  { pose proof Cs as Cs2.
    destruct Cs2 as [(Es0 & _ & En1 & _)|[(_ & _ & _ & EQ' & _)|[(r & _ & _ & _ & EQ' & _)|(r & Et & _ & Es0 & EQ' & EU' & _ & En1)]]].
    - subst s0 n1.
      assert (Hraw : raw l R2 <> nil)
        by (intros Hr; pose proof (rewrite_row_raw_nil _ _ _ _ _ _ _ _ _ _ _ E0r Hr) as C0; clear -C0; lia).
      assert (O2r : PosR PA (apR sid (apR sid R2))) by (rewrite !apR_id; exact Q2).
      assert (Hab : is_abs P' = false) by (destruct HPq as [->|(q0 & ->)]; reflexivity).
      destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid E0r Hab O2r) as (PAq & FTpos & _).
      rewrite apT_id in PAq, FTpos.
      assert (Rkd : rkres D D0 idr) by exact Rk0.
      pose proof (fc_found_T D Cf l _ D R2 n P' T' R2' sid D0r n E0r Hraw Fc2) as FT'.
      destruct (pshape_cases D1 P P' sp Sh0' HPp HPq HtP) as [(p & q & z & -> & -> & Jn)|(Fy & Fu & Fr)].
      + pose proof (unify_vv _ _ _ _ _ _ _ _ EA0) as ED1. pose proof (unify_vv_n _ _ _ _ _ _ _ _ EA0) as En2.
        subst D1 n2.
        destruct (fc_found D Cf l _ D R2 n q T' R2' sid D0r n E0r Hraw Fc2) as (CT' & _).
        assert (Oq : old n q) by (apply (proj1 F2); cbn [ftv_typ]; clear; fsetdec).
        rewrite apT_id. rewrite apT_id in b3, b5.
        destruct (fc_join_arm D0 Cf S2 PA PA1 n sp p q z T T' Jn (PAp p eq_refl) PAq (Op p eq_refl) Oq
                    (fun a Oa Pa => proj1 (Fp a Oa Pa)) (fun x Ox Px => proj1 (Fx x Ox Px))
                    HTf b3 b5 OT (proj1 (FcT_mono D D0 Cf Rkd) T FcTT) (teqD_mono D D0 _ _ Rkd (FcP p eq_refl))
                    F3 F5 LdT' FTpos (proj1 (FcT_mono D D0 Cf Rkd) T' FT') (teqD_mono D D0 _ _ Rkd CT'))
          as (K & J1 & J2 & Jc).
        exists (joinC sp Cf z K). refine (conj J1 (conj J2 _)).
        intros s2 D2 C2 Rk Hmt W. exact (FcStepW_ext _ _ _ _ _ _ _ (fun _ => eq_refl) (fun _ => eq_refl) (Jc s2 D2 C2 Rk Hmt W)).
      + apply Gflat; [ exact Fy | exact Fr | intros q0; left; reflexivity | ].
        intros Fl. pose proof (proj1 (FcLeaf_ap PA Cf _ D D1 Fl RkU) T' FTpos FT') as H.
        rewrite <- apT_comp, apT_id in H. exact H.
    - exfalso. rewrite EQ' in HPU. discriminate HPU.
    - exfalso. rewrite EQ' in HPU. discriminate HPU.
    - subst s0 n1.
      assert (Or : old n r) by (apply (proj2 AR2); exact (row_tail_frv R2 r Et)).
      destruct (pshape_cases D1 P P' sp Sh0' HPp HPq HtP) as [(p & q & z & -> & EQq & Jn)|(Fy & Fu & Fr)].
      + rewrite EQq in EQ', EA0. injection EQ' as Eq0. subst q.
        pose proof (unify_vv _ _ _ _ _ _ _ _ EA0) as ED1. pose proof (unify_vv_n _ _ _ _ _ _ _ _ EA0) as En2.
        subst D1 n2.
        assert (Er : sR (scomp sp (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))))) r =
                     row_Maybe l (sT sp (ea n)) (sT sp (ea (S n))) (sR sp (ea (n + 2)))).
        { change (apR sp (apR (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2))))) (row_Var r)) =
                  row_Maybe l (sT sp (ea n)) (sT sp (ea (S n))) (sR sp (ea (n + 2)))).
          rewrite apR_sbR_self. rewrite apR_Maybe. reflexivity. }
        pose proof (proj1 (Fq r Or)) as Pr. rewrite Er in Pr. destruct Pr as (Pe & Pa & _).
        assert (N1 : ~ old n (ea n)) by exact (old_fresh n n (le_n _)).
        assert (N2 : ~ old n (ea (S n))) by (apply old_fresh; lia).
        assert (N3 : ea n <> ea (S n)) by (intros C0; apply ea_inj in C0; lia).
        assert (O1 : old (n + 3) (ea n)) by (apply old_ea; lia).
        assert (O2 : old (n + 3) (ea (S n))) by (apply old_ea; lia).
        assert (O3 : old (n + 3) (ea (n + 2))) by (apply old_ea; lia).
        assert (Oup : forall y, old n y -> old (n + 3) y) by (intros y; apply old_le; lia).
        rewrite EU' in F5, LdT' |- *.
        destruct (fc_join_fresh D D0 Cf S2 PA PA1 n (n + 3) l r (ea n) (ea (S n)) (ea (n + 2)) sp p z T
                    N1 N2 N3 O1 O2 O3 Oup Jn (PAp p eq_refl) (Op p eq_refl) Rk0
                    (fun b Ob Pb => proj1 (Fp b Ob Pb)) (fun x Ox Px => proj1 (Fx x Ox Px)) Pe Pa
                    At OT FcTT (FcP p eq_refl) b1 b3 b5 F5 LdT')
          as (C1 & K & J1 & J2 & Jc).
        exists (joinC sp C1 z K). exact (conj J1 (conj J2 Jc)).
      + apply Gflat; [ exact Fy | exact Fr | | ].
        * intros q0. change (sR (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2))))) q0)
            with (if Atom.eq_dec q0 r then row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))
                  else row_Var q0).
          destruct (Atom.eq_dec q0 r); [ right | left; reflexivity ].
          exists l, (ea n), (ea (S n)), (ea (n + 2)). split; [ reflexivity | apply Fu; right; exact EQ' ].
        * intros _. apply FcT_nf_triv. rewrite EU'. change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))).
          destruct (Fy (ea (S n))) as [E1|E1]; rewrite E1; [ left; eexists; reflexivity | right; reflexivity ]. }
  destruct J as (Cj & Jin1 & Jin2 & Jc).
  assert (FB : exists Sg3 s1 D2 n3 S4 ht2 hr2 PA2, ReOk DT AOf D1 S3 Sg3 /\
                 Stable (fun f => unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 = Some (s1, D2, n3)) /\
                 PkgF DT D1 Sg3 n2 s1 D2 n3 S4 /\ Ptw E DT Sd Sr D1 PA1 PA2 ht1 ht2 hr1 hr2 n2 Sg3 s1 D2 S4 /\
                 FcStep PA1 n2 Cj s1 D2).
  { destruct Cs as [(Es0 & ED0 & En1 & I1 & I2 & I3 & I4)|[(_ & _ & _ & EQ' & _)|[(r & _ & _ & _ & EQ' & _)|(r & Et & _ & Es0 & EQ' & EU' & _ & En1)]]].
    - subst s0 n1. pose proof EA0 as EA1. rewrite apT_id in EA1.
      rewrite apR_id in W1, W2.
      destruct (atoms_F fa D0 R1 R2 n l P T R1' P' T' R2' sp D1 n2 Hh Hd0 ER1 ER2 AR1 AR2 I1 I2 I3 I4 W1 W2 EA1) as (Nf & _).
      assert (Nf' : nuT (apT sp (apT sid T)) (apT sp T') <= v) by (rewrite apT_id; exact (Nat.le_trans _ _ _ Nf Hv)).
      exact (trisA_fnf v m k IHA AOf D1 S3 (apT sp (apT sid T)) (apT sp T') n2 ht1 hr1 PA1 (gfld GR l) Cj
               (Below3_nf D1 _ _ _ _ _ _ (Below _ _ Nf' mB)) HAo1 HAp1 AoTa AoT'a
               Hd1 Hss1 Hk1 c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' EvB EvB' hB (conj HTa (conj HT' (conj OTa OT'))) Jin1 Jin2).
    - rewrite EQ' in HPU. discriminate HPU.
    - rewrite EQ' in HPU. discriminate HPU.
    - assert (Fa : apT sp T' = typ_Var (ea (S n))).
      { rewrite EU'. change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))).
        destruct (proj1 (proj2 Sh0) (ea (S n))) as [Ev | [[Hi|Hi] _]]; [ exact Ev | | ].
        - exfalso. rewrite Es0 in Hi. apply (proj2 (apT_sbR_shape _ _ P)) in Hi.
          exact (old_fresh n (S n) ltac:(lia) (HsP _ Hi)).
        - exfalso. rewrite EQ' in Hi. injection Hi as Hi. apply ea_inj in Hi. lia. }
      rewrite Fa in c1', c2', c3', c4', c5', EvB', hB, HT', OT' |- *.
      destruct (vl_fnf DT E Sd Sr Hub D1 S3 (apT sp (apT s0 T)) (ea (S n)) n2 ht1 hr1 PA1 (gfld GR l) VL Hd1 Hss1 Hk1
                  c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' EvB EvB' hB (conj HTa (conj HT' (conj OTa OT'))))
        as (s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & EB & KB & Pt2).
      assert (Ob : old n2 (ea (S n))) by (apply (proj1 c2'); cbn [ftv_typ]; clear; fsetdec).
      pose proof EB as (fe & EBe).
      pose proof (fc_vleaf fe D1 (apT sp (apT s0 T)) (ea (S n)) n2 s1 D2 n3 Cj PA1 (EBe fe (le_n _)) Hd1 EvB EvB' Ob
                    c1 OTa OT' Jin1) as Fl.
      exists S3, s1, D2, n3, S4, ht2, hr2, PA2.
      exact (conj (ReOk_refl DT AOf D1 S3 Hk1) (conj EB (conj KB (conj Pt2 (ex_intro _ _ (FcLeaf_W PA1 Cj s1 D2 n2 Fl)))))). }
  destruct FB as (Sg3 & s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & Ro3 & EB & KBF & Pt2 & (C2 & Wf)).
  destruct (stable_okS_T D1 _ _ n2 s1 D2 n3 EB Hd1 (EvT_nfT _ _ EvB) (EvT_nfT _ _ EvB')) as (Hs1 & _).
  destruct EB as (fb & EBf). pose proof (EBf fb (le_n _)) as EB0.
  assert (Rk1 : rkres D1 D2 (sR s1)) by (destruct KBF as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Kr1 : kres D1 D2 (sT s1)) by (destruct KBF as ((_ & Kr & _ & _) & _); exact Kr).
  assert (Meet1 : teqD D2 (apT s1 (nfT D1 (apT sp (apT s0 T)))) (apT s1 (nfT D1 (apT sp T'))))
    by exact (proj1 (proj2 (proj1 (unify_tD_sound fb) _ _ _ _ _ _ _ EB0 Hd1 (EvT_nfT _ _ EvB) (EvT_nfT _ _ EvB')))).
  pose proof (Jc s1 D2 C2 Rk1 Meet1 Wf) as Wc1.
  pose proof (proj2 (FcT_ap D D2 Cf C2 _ PA n (rkres_comp D D1 D2 _ s1 RkU Kr1 Rk1) Wc1)) as FaR.
  assert (FcA1 : FcR D2 C2 (apR s1 (apR sp (apR s0 R1')))).
  { pose proof (FaR R1' OR1' Ar1' FcR1') as H. rewrite <- !apR_comp in H. exact H. }
  assert (FcA2 : FcR D2 C2 (apR s1 (apR sp R2'))).
  { pose proof (FaR R2 Q2 AR2 Fc2) as H.
    assert (E3 : apR (scomp s1 (scomp sp s0)) R2 = apR (scomp s1 sp) (apR s0 R2)).
    { rewrite apR_comp. apply apR_sext; intros x; [ exact (eq_sym (scomp_assocT s1 sp s0 x)) | exact (eq_sym (scomp_assocR s1 sp s0 x)) ]. }
    rewrite E3 in H. pose proof (fc_rw_gen D2 C2 l _ D R2 n _ _ R2' s0 D0r n1 E0r (scomp s1 sp) H) as H'.
    rewrite <- apR_comp in H'. exact H'. }
  assert (Bl1 : Base n2 n3 s1 (ftv_typ (apT sp (apT s0 T)) `union` ftv_typ (apT sp T'))
                              (frv_typ (apT sp (apT s0 T)) `union` frv_typ (apT sp T'))).
  { refine (proj1 (unify_atoms_progress_nf _ D1 _ _ n2 s1 D2 n3 EB0 Hd1 EvB EvB' c2 c2' _ _ _ _ _ _));
      [ intros z Hz; exact Hz | intros z Hz; exact Hz
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj1 c2 x Hx) | exact (proj1 c2' x Hx) ]
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj2 c2 x Hx) | exact (proj2 c2' x Hx) ] ]. }
  (* the rests *)
  destruct (pkg_next_R DT D Sg n s0 D0 n1 S2 R1' Pk0 Hr1' Ar1' PsR1' AfR1' LdR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT D0 S2 n1 sp D1 n2 S3 _ KAF e1 e2 e3 e4 e5) as (f1 & f2 & f3 & f4 & f5 & f6).
  destruct (pkg_next_R DT D0 S2 n1 sp D1 n2 S3 R2' KAF F6 F7 F8 AfR2' LdR2') as (f1' & f2' & f3' & f4' & f5' & f6').
  assert (HE3 : reqD DT (apR S3 (apR sp (apR s0 R1'))) (apR S3 (apR sp R2'))).
  { eapply reqD_trans; [ apply reqD_sym; exact f6 | ]. eapply reqD_trans; [ apply reqD_sym; exact e6 | ].
    eapply reqD_trans; [ apply reqD_sym; exact HRR | exact f6' ]. }
  assert (HnuC : nuR (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) <= v).
  { eapply Nat.le_trans; [ | exact Hv ].
    pose proof EA0 as EA1. pose proof (EBf (Nat.max fa fb) (Nat.le_max_r _ _)) as EB1.
    pose proof (EAf (Nat.max fa fb) (Nat.le_max_l _ _)) as EA2.
    destruct Cs as [(Es0 & ED0 & En1 & I1 & I2 & I3 & I4)|[(_ & _ & _ & EQ' & _)|[(r & _ & _ & _ & EQ' & _)|(r & Et & _ & Es0 & EQ' & EU' & _ & En1)]]].
    - subst s0 n1. rewrite apT_id in EA2, EB1. rewrite !apR_id in W1, W2 |- *.
      exact (proj2 (atoms_F _ D0 R1 R2 n l P T R1' P' T' R2' sp D1 n2 Hh Hd0 ER1 ER2 AR1 AR2 I1 I2 I3 I4 W1 W2 EA2) s1 D2 n3 EB1 D2).
    - rewrite EQ' in HPU. discriminate HPU.
    - rewrite EQ' in HPU. discriminate HPU.
    - exact (atoms_N _ D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 r Hh Hd ER1 ER2 AR1 AR2 E0 EA2 Et Es0 EQ' EU' En1 W1 W2 EB1 D2). }
  assert (mC : rsz (apR S3 (apR sp (apR s0 R1'))) < m).
  { rewrite <- (reqD_rsz _ _ _ f6), <- (reqD_rsz _ _ _ e6). lia. }
  destruct (rest_afterA v m k IHA AOf D1 S3 n2 PA1 ht1 hr1 (grest GR l) (apR sp (apR s0 R1')) (apR sp R2')
              Sg3 s1 D2 n3 S4 ht2 hr2 PA2 _ _ Cj C2 HAo1 HAp1 Ro3 KBF Pt2 Bl1 Hs1
              f1 f1' f2 f2' f3 f3' f4 f4' f5 f5'
              (EvR_ap sp _ Hsp (EvR_ap s0 R1' Hs0 EvR1')) (EvR_ap sp _ Hsp ER2') AoRa AoR2'a
              HRa HR2' ORa OR2' HE3 (Below3_le_lt _ _ _ v m k HnuC mC) Wf FcA1 FcA2)
    as (Sg4 & s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & Ro4 & EC & KC & Pt3 & (C3 & W3 & Rk2)).
  assert (Rk12 : rkres D1 D3 (sR (scomp s2 s1))) by (destruct KC as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Meet2 : teqD D3 (apT (scomp s2 s1) (nfT D1 (apT sp (apT s0 T)))) (apT (scomp s2 s1) (nfT D1 (apT sp T')))).
  { rewrite <- !apT_comp. exact (teqD_ap D2 D3 (sT s2) (sR s2) _ _ Rk2 Meet1). }
  pose proof (Jc _ D3 C3 Rk12 Meet2 W3) as Wall.
  destruct (pull_step DT E Sd Sr Hub D Sg n (scomp sp s0) D1 n2 S3 AO AOf PA PA1 PA3 ht ht1 ht3 hr hr1 hr3 Sg4 _ D3 n4 S5
              Hk K01 Pt1 St HAp HAp1 Ro4 KC Pt3) as (Sg5 & Ro5 & Pk5 & Pt5).
  exists Sg5, (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5, ht3, hr3, PA3.
  refine (conj Ro5 (conj _ (conj _ (conj _ (ex_intro _ C3 (FcStepW_ext _ _ _ _ _ _ _ _ _ Wall)))))).
  4,5: intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ fa EAf) (Stable_and _ _ (ex_intro _ fb EBf) EC))) ].
    intros [|f] Hf; [ contradiction | ].
    destruct Hf as (Ha & Hb & Hcc).
    exact (unify_rD_rw f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4
             Hh (unit_not_abs Sg P HP) Hn1 Hn2 E0 Ha Hb Hcc).
  - refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ Pk5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
Qed.

End ThreadF.
