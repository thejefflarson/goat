(* Completeness of algorithm W, stage 7.8aq (eleventh slice of the induction): the
   transfers between the calls of an arm (docs/design/phase7-proof-plan.md).

   The package [PkgF] has no [OkS] of the step, and the next call needs [EvT]/[EvR] of the
   images.  The induction has the run in hand ([Stable] of the successful call), so
   soundness gives [OkS] and [GoodU] ([stable_okS_T]/[stable_okS_R]).  [nf_pair] is the
   call [unify_rD] makes on the normal forms at [D] of two rows: the hypotheses of the
   next call for the normal forms, from those of the rows and the old [reqD]; it is
   [rec_inv] without the record wrapper, with [EvR] and the sizes.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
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
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteBindN.

Lemma stable_okS_T : forall D T1 T2 n s D' n',
  Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) ->
  DOk D n -> EvT T1 -> EvT T2 -> OkS s /\ GoodU D n s D' n'.
Proof.
  intros D T1 T2 n s D' n' [f0 Hf] Hd H1 H2.
  destruct ((proj1 (unify_tD_sound f0)) D T1 T2 n s D' n' (Hf f0 (le_n f0)) Hd H1 H2) as (Hs & _ & Hg).
  exact (conj Hs Hg).
Qed.

Lemma stable_okS_R : forall D R1 R2 n s D' n',
  Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) ->
  DOk D n -> EvR R1 -> EvR R2 -> OkS s /\ GoodU D n s D' n'.
Proof.
  intros D R1 R2 n s D' n' [f0 Hf] Hd H1 H2.
  destruct ((proj2 (unify_tD_sound f0)) D R1 R2 n s D' n' (Hf f0 (le_n f0)) Hd H1 H2) as (Hs & _ & Hg).
  exact (conj Hs Hg).
Qed.

Section Pair.

Variable DT : denv.

(* The call on the normal forms of two rows. *)
Lemma nf_pair : forall (D : denv) Sg n R R',
  rkres D DT (sR Sg) ->
  prf R -> prf R' -> atR n R -> atR n R' -> psAr Sg R -> psAr Sg R' ->
  afr DT Sg R -> afr DT Sg R' -> ldR D Sg R -> ldR D Sg R' -> EvR R -> EvR R' ->
  reqD DT (apR Sg R) (apR Sg R') ->
  prf (nfR D R) /\ prf (nfR D R') /\ atR n (nfR D R) /\ atR n (nfR D R') /\
  psAr Sg (nfR D R) /\ psAr Sg (nfR D R') /\ afr DT Sg (nfR D R) /\ afr DT Sg (nfR D R') /\
  ldR D Sg (nfR D R) /\ ldR D Sg (nfR D R') /\ EvR (nfR D R) /\ EvR (nfR D R') /\
  reqD DT (apR Sg (nfR D R)) (apR Sg (nfR D R')) /\ rsz (apR Sg (nfR D R)) = rsz (apR Sg R).
Proof.
  intros D Sg n R R' Hr HR HR' AR AR' PR PR' FR FR' LR LR' ER ER' H.
  assert (Hld : forall X, prf X -> psAr Sg X -> ldR D Sg X -> ldR D Sg (nfR D X)).
  { intros X HX PX LX.
    pose proof (proj2 (ld_nf D Sg nil (fun p Hp => match Hp with end)) X HX PX LX) as L.
    change (bool_sub nil) with sid in L. rewrite apR_id in L. exact L. }
  assert (Hat : forall X, atR n X -> atR n (nfR D X)).
  { intros X [A1 A2]. split; [ intros x Hx; exact (A1 x (proj2 (nf_ftv_sub D) X x Hx))
                              | intros q Hq; exact (A2 q (proj2 (nf_frv_sub D) X q Hq)) ]. }
  assert (Hsz : rsz (apR Sg (nfR D R)) = rsz (apR Sg R)).
  { rewrite <- (proj2 (nf_sz DT) (apR Sg (nfR D R))), <- (proj2 (nf_sz DT) (apR Sg R)).
    exact (req_rsz _ _ (proj2 (nf_ap_teqD DT D Sg Hr) R)). }
  refine (conj (proj2 (pf_nf D) R HR) (conj (proj2 (pf_nf D) R' HR') (conj (Hat R AR) (conj (Hat R' AR')
    (conj (proj2 (psA_nf D Sg) R HR PR) (conj (proj2 (psA_nf D Sg) R' HR' PR')
    (conj (proj2 (af_nf DT D Sg Hr) R HR PR FR) (conj (proj2 (af_nf DT D Sg Hr) R' HR' PR' FR')
    (conj (Hld R HR PR LR) (conj (Hld R' HR' PR' LR') (conj (EvR_nfR D R ER) (conj (EvR_nfR D R' ER')
    (conj _ Hsz))))))))))))).
  eapply reqD_trans; [ exact (proj2 (nf_ap_teqD DT D Sg Hr) R) | ].
  eapply reqD_trans; [ exact H | ].
  exact (reqD_sym _ _ _ (proj2 (nf_ap_teqD DT D Sg Hr) R')).
Qed.

(* The field call of [unify_rD] on the normal forms of two types. *)
Lemma nf_pairT : forall (D : denv) Sg n T T',
  rkres D DT (sR Sg) ->
  pf T -> pf T' -> atT n T -> atT n T' -> psA Sg T -> psA Sg T' ->
  af DT Sg T -> af DT Sg T' -> ldT D Sg T -> ldT D Sg T' -> EvT T -> EvT T' ->
  teqD DT (apT Sg T) (apT Sg T') ->
  pf (nfT D T) /\ pf (nfT D T') /\ atT n (nfT D T) /\ atT n (nfT D T') /\
  psA Sg (nfT D T) /\ psA Sg (nfT D T') /\ af DT Sg (nfT D T) /\ af DT Sg (nfT D T') /\
  ldT D Sg (nfT D T) /\ ldT D Sg (nfT D T') /\ EvT (nfT D T) /\ EvT (nfT D T') /\
  teqD DT (apT Sg (nfT D T)) (apT Sg (nfT D T')) /\ tsz (apT Sg (nfT D T)) = tsz (apT Sg T).
Proof.
  intros D Sg n T T' Hr HT HT' AT AT' PT PT' FT FT' LT LT' ET ET' H.
  assert (Hld : forall X, pf X -> psA Sg X -> ldT D Sg X -> ldT D Sg (nfT D X)).
  { intros X HX PX LX.
    pose proof (proj1 (ld_nf D Sg nil (fun p Hp => match Hp with end)) X HX PX LX) as L.
    change (bool_sub nil) with sid in L. rewrite apT_id in L. exact L. }
  assert (Hat : forall X, atT n X -> atT n (nfT D X)).
  { intros X [A1 A2]. split; [ intros x Hx; exact (A1 x (proj1 (nf_ftv_sub D) X x Hx))
                              | intros q Hq; exact (A2 q (proj1 (nf_frv_sub D) X q Hq)) ]. }
  assert (Hsz : tsz (apT Sg (nfT D T)) = tsz (apT Sg T)).
  { rewrite <- (proj1 (nf_sz DT) (apT Sg (nfT D T))), <- (proj1 (nf_sz DT) (apT Sg T)).
    exact (teq_tsz _ _ (proj1 (nf_ap_teqD DT D Sg Hr) T)). }
  refine (conj (proj1 (pf_nf D) T HT) (conj (proj1 (pf_nf D) T' HT') (conj (Hat T AT) (conj (Hat T' AT')
    (conj (proj1 (psA_nf D Sg) T HT PT) (conj (proj1 (psA_nf D Sg) T' HT' PT')
    (conj (proj1 (af_nf DT D Sg Hr) T HT PT FT) (conj (proj1 (af_nf DT D Sg Hr) T' HT' PT' FT')
    (conj (Hld T HT PT LT) (conj (Hld T' HT' PT' LT') (conj (EvT_nfT D T ET) (conj (EvT_nfT D T' ET')
    (conj _ Hsz))))))))))))).
  eapply teqD_trans; [ exact (proj1 (nf_ap_teqD DT D Sg Hr) T) | ].
  eapply teqD_trans; [ exact H | ].
  exact (teqD_sym _ _ _ (proj1 (nf_ap_teqD DT D Sg Hr) T')).
Qed.

End Pair.
