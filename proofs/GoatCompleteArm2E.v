(* Completeness of algorithm W, stage 7.8at (thirteenth slice of the induction): the arm of
   [unify_rD] for a present front (docs/design/phase7-proof-plan.md).

   [rw_armF] is the arm that rewrites the second row to present the label of the first
   row's front entry, then unifies the presences, the fields and the rests with the
   substitution threaded: [pkg_rewriteUF], [rw_ldafF], [row_frontF], [pkg_next_T]/[pkg_next_R],
   [stable_okS_*] and [nf_pair] give each call its hypotheses, the induction hypotheses
   give each call its step, and [PkgC_comp] composes the four.  [RewriteUC] is
   [pkg_rewriteUF] at [PkgC], the lift this file takes as a hypothesis: it is the producer
   lemma still owed (plan 7.8as).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteSide.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteUnifyE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteRwF.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteCut.
Require Import Goat.GoatCompletePkgC.
Require Import Goat.GoatCompleteArmE.
Require Import Stdlib.micromega.Lia.

Lemma teqD_tsz : forall D X Y, teqD D X Y -> tsz X = tsz Y.
Proof.
  intros D X Y H. rewrite <- (proj1 (nf_sz D) X), <- (proj1 (nf_sz D) Y). exact (teq_tsz _ _ H).
Qed.

Lemma reqD_rsz : forall D R R', reqD D R R' -> rsz R = rsz R'.
Proof.
  intros D R R' H. rewrite <- (proj2 (nf_sz D) R), <- (proj2 (nf_sz D) R'). exact (req_rsz _ _ H).
Qed.

Section Arm.

Variable DT : denv.
Variable RC : reach.

Lemma PkgF_basic : forall D Sg n s D' n' S2, PkgF DT D Sg n s D' n' S2 ->
  DOk D' n' /\ DsrtA D' S2 /\ KR D' DT S2.
Proof.
  intros D Sg n s D' n' S2 [((_ & Hd & _ & Hk & _) & _) [_ [_ Hs]]]. exact (conj Hd (conj Hs Hk)).
Qed.

Lemma pkg_next_R : forall D Sg n s D' n' S2 R,
  PkgF DT D Sg n s D' n' S2 -> prf R -> atR n R -> psAr Sg R -> afr DT Sg R -> ldR D Sg R ->
  prf (apR s R) /\ atR n' (apR s R) /\ psAr S2 (apR s R) /\ afr DT S2 (apR s R) /\
  ldR D' S2 (apR s R) /\ reqD DT (apR Sg R) (apR S2 (apR s R)).
Proof.
  intros D Sg n s D' n' S2 R Pk HR AR PR FR LR.
  destruct (pkg_apD_R DT Sg n s D' n' S2 R (PkgF_PkgD DT _ _ _ _ _ _ _ Pk) HR AR PR) as (A & B & C).
  exact (conj A (conj B (conj C (conj (pkg_afF_R DT D Sg n s D' n' S2 R Pk HR AR FR)
    (conj (pkg_ldE_R DT D Sg n s D' n' S2 R (proj1 Pk) HR AR LR)
          (pkg_facD_R DT Sg n s D' n' S2 R (PkgF_PkgD DT _ _ _ _ _ _ _ Pk) HR AR)))))).
Qed.

Definition RewriteUC : Prop := forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Unit ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 -> EvR R2 ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgC DT RC D Sg n s0 D0 n1 S2 /\
    apT S2 P' = typ_Unit /\ pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\
    teqD DT (apT S2 T') (apT Sg T) /\ reqD DT (apR S2 R2') (apR Sg R1').

Lemma rw_armF : forall m, UTF DT RC m -> URF DT RC m -> RewriteUC ->
  forall (D : denv) Sg R1 R2 n l P T R1',
  row_head R1 = Some (l, P, T, R1') -> (forall r, R1 <> row_Var r) -> (forall s, R2 <> row_Var s) ->
  apT Sg P = typ_Unit -> rsz (apR Sg R1) < S m ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> CycleCutAt DT RC n Sg ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) ->
  exists s D' n' S2, Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\ PkgC DT RC D Sg n s D' n' S2.
Proof.
  intros m IHt IHr HRW D Sg R1 R2 n l P T R1' Hh Hn1 Hn2 HP Hlt Hd Hs Hk Hc
    HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq.
  destruct (row_frontF DT D Sg n R1 l P T R1' Hh HR1 AR1 PR1 FR1 LR1 ER1 HP)
    as (HPf & HTf & Hr1' & Ap & At & Ar1' & PsT & PsR1' & AfT & AfR1' & LdT & LdR1' & EvTT & EvR1' & EvPP & Hsz).
  destruct (pres_triv DT D Sg P HPf (or_introl HP)) as (PsP & AfP & LdP).
  destruct (HRW D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR2 AR2 PR2 ER2)
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & E & Pk0C & HPU & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HTT & HRR).
  pose proof (PkgC_PkgF DT RC _ _ _ _ _ _ _ Pk0C) as Pk0.
  pose proof (proj2 Pk0C) as Hcut0.
  destruct (rewrite_row_sound l (side_av R1) D R2 n P' T' R2' s0 D0 n1 E ER2) as (Hs0 & EP' & ET' & ER2' & _ & _).
  destruct (rw_ldafF DT l (side_av R1) D Sg S2 s0 D0 n n1 Pk0 R2 P' T' R2' E HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  destruct (PkgF_basic _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  pose proof (tsz_pos (apT Sg T)) as Hpos.
  assert (Hm2 : 2 <= m) by lia.
  (* the presences *)
  destruct (pkg_next_T DT D Sg n s0 D0 n1 S2 P Pk0 HPf Ap PsP AfP LdP) as (a1 & a2 & a3 & a4 & a5 & a6).
  destruct (pres_triv DT D0 S2 P' F1 (or_introl HPU)) as (PsP' & AfP' & LdP').
  assert (hA : teqD DT (apT S2 (apT s0 P)) (apT S2 P')).
  { rewrite HPU. eapply teqD_trans; [ apply teqD_sym; exact a6 | ]. rewrite HP. apply teqD_refl. }
  assert (mA : tsz (apT S2 (apT s0 P)) < m).
  { rewrite <- (teqD_tsz _ _ _ a6). rewrite HP. simpl. lia. }
  destruct (IHt D0 S2 (apT s0 P) P' n1 mA Hd0 Hss0 Hk0 (Hcut0 Hc) a1 F1 a2 F2 a3 PsP' a4 AfP' a5 LdP'
              (EvT_ap s0 P Hs0 EvPP) EP' hA)
    as (sp & D1 & n2 & S3 & EA & KA).
  pose proof (PkgC_PkgF DT RC _ _ _ _ _ _ _ KA) as KAF.
  destruct (stable_okS_T D0 (apT s0 P) P' n1 sp D1 n2 EA Hd0 (EvT_ap s0 P Hs0 EvPP) EP') as (Hsp & _).
  destruct (PkgF_basic _ _ _ _ _ _ _ KAF) as (Hd1 & Hss1 & Hk1).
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
  destruct (IHt D1 S3 (apT sp (apT s0 T)) (apT sp T') n2 mB Hd1 Hss1 Hk1 (proj2 KA (Hcut0 Hc))
              c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' EvB EvB' hB)
    as (s1 & D2 & n3 & S4 & EB & KB).
  pose proof (PkgC_PkgF DT RC _ _ _ _ _ _ _ KB) as KBF.
  destruct (stable_okS_T D1 _ _ n2 s1 D2 n3 EB Hd1 EvB EvB') as (Hs1 & _).
  destruct (PkgF_basic _ _ _ _ _ _ _ KBF) as (Hd2 & Hss2 & Hk2).
  (* the rests *)
  destruct (pkg_next_R D Sg n s0 D0 n1 S2 R1' Pk0 Hr1' Ar1' PsR1' AfR1' LdR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R D0 S2 n1 sp D1 n2 S3 _ KAF e1 e2 e3 e4 e5) as (f1 & f2 & f3 & f4 & f5 & f6).
  destruct (pkg_next_R D1 S3 n2 s1 D2 n3 S4 _ KBF f1 f2 f3 f4 f5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R D0 S2 n1 sp D1 n2 S3 R2' KAF F6 F7 F8 AfR2' LdR2') as (f1' & f2' & f3' & f4' & f5' & f6').
  destruct (pkg_next_R D1 S3 n2 s1 D2 n3 S4 _ KBF f1' f2' f3' f4' f5') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR s1 (apR sp (apR s0 R1')))).
  { exact (EvR_ap s1 _ Hs1 (EvR_ap sp _ Hsp (EvR_ap s0 R1' Hs0 EvR1'))). }
  assert (EvR2c : EvR (apR s1 (apR sp R2'))).
  { exact (EvR_ap s1 _ Hs1 (EvR_ap sp _ Hsp ER2')). }
  assert (Hf1 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp (apR s0 R1'))))).
  { eapply reqD_trans; [ exact e6 | ]. eapply reqD_trans; [ exact f6 | ]. exact g6. }
  assert (Hf2 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact HRR | ]. eapply reqD_trans; [ exact f6' | ]. exact g6'. }
  assert (HC : reqD DT (apR S4 (apR s1 (apR sp (apR s0 R1')))) (apR S4 (apR s1 (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | exact Hf2 ]. }
  destruct (nf_pair DT D2 S4 n3 _ _ (proj2 Hk2) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  assert (mC : rsz (apR S4 (nfR D2 (apR s1 (apR sp (apR s0 R1'))))) < m).
  { rewrite Hszn. rewrite <- (reqD_rsz _ _ _ Hf1). lia. }
  destruct (IHr D2 S4 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 mC
              Hd2 Hss2 Hk2 (proj2 KB (proj2 KA (Hcut0 Hc)))
              n1' n2' n3' n4' n5' n6' n7' n8' n9' n10' n11' n12' hC)
    as (s2 & D3 & n4 & S5 & EC & KC).
  exists (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5. split.
  - eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ EA (Stable_and _ _ EB EC))) ].
    intros [|f] Hf; [ contradiction | ].
    destruct Hf as (Ha & Hb & Hcc).
    exact (unify_rD_rw f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4
             Hh (unit_not_abs Sg P HP) Hn1 Hn2 E Ha Hb Hcc).
  - exact (PkgC_comp DT RC _ _ _ _ _ _ _ _ _ _ _
             (PkgC_comp DT RC _ _ _ _ _ _ _ _ _ _ _ (PkgC_comp DT RC _ _ _ _ _ _ _ _ _ _ _ Pk0C KA) KB) KC).
Qed.

End Arm.
