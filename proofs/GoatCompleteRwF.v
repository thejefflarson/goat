(* Completeness of algorithm W, stage 7.8ao (ninth slice of the induction): what the
   rewrite's outputs satisfy at [PkgF] (docs/design/phase7-proof-plan.md).

   [rw_factsD] (GoatCompleteArmAD.v) puts the pieces [rewrite_row] returns (the field and
   the rest of the second row) in the fragment over the new atoms.  The calls after the
   rewrite (the fields, then the rests) also need the field condition and the D-lacks
   invariant for them.  [rw_ldafF] reads those off the walk and the rewrite's [PkgF]: a
   piece of the second row the walk keeps is the image of an old piece under the step, and
   a piece it invents is a fresh variable.  It also says the rest the walk returns lacks
   every label other than the one pulled out that the image of the whole row lacked.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteSorts.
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

Section Walk.

Variable DT : denv.

Lemma rw_ldafFD : forall l av (D : denv) Sg S2 s0 D0 n n1, PkgF DT D Sg n s0 D0 n1 S2 ->
  forall R P' T' R' D0r, rewrite_row l av D R n = Some (P', T', R', s0, D0r, n1) ->
    prf R -> atR n R -> afr DT Sg R -> ldR D Sg R ->
    af DT S2 T' /\ ldT D0 S2 T' /\ afr DT S2 R' /\ ldR D0 S2 R' /\
    (forall l2, l2 <> l -> rlacksD D0 l2 (apR s0 R) = true -> rlacksD D0 l2 R' = true).
Proof.
  intros l av D Sg S2 s0 D0 n n1 Pk.
  induction R as [ | r | l' T R IH | l' P T R IH ]; intros P' T' R' D0r E HR AR FR LR;
    cbn [rewrite_row] in E.
  - inversion E; subst. exact (conj I (conj I (conj I (conj I (fun l2 _ _ => eq_refl))))).
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate | ]. cbn zeta in E.
    destruct (rk_lacks (drk D r) l) eqn:Hl; inversion E; subst;
      refine (conj I (conj I (conj I (conj I _)))); intros l2 Hne Hl2;
      unfold apR in Hl2; cbn [ap_row sR sbR] in Hl2;
      rewrite dec_same in Hl2; cbn [rlacksD] in Hl2;
      (destruct (Nat.eqb l2 l) eqn:Eq; [ apply Nat.eqb_eq in Eq; exfalso; exact (Hne Eq) | exact Hl2 ]).
  - destruct (Nat.eqb l l') eqn:Ell.
    + injection E as H1 H2 H3 H4 H5 H6; subst P' T' R' s0 D0r n1.
      destruct HR as [HT HR']. destruct (atR_ext_inv DT _ _ _ _ AR) as [AT AR'].
      destruct FR as [FT FR']. destruct LR as [LT LR'].
      pose proof (pkg_afF_T DT _ Sg _ sid _ _ S2 T Pk HT AT FT) as A. rewrite apT_id in A.
      pose proof (pkg_afF_R DT _ Sg _ sid _ _ S2 R Pk HR' AR' FR') as B. rewrite apR_id in B.
      pose proof (pkg_ldE_T DT _ Sg _ sid _ _ S2 T (proj1 Pk) HT AT LT) as L. rewrite apT_id in L.
      pose proof (pkg_ldE_R DT _ Sg _ sid _ _ S2 R (proj1 Pk) HR' AR' LR') as M. rewrite apR_id in M.
      refine (conj A (conj L (conj B (conj M _)))). intros l2 _ H. rewrite apR_id in H.
      cbn [rlacksD] in H. apply Bool.andb_true_iff in H as [_ H]. exact H.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
      injection E as H1 H2 H3 H4 H5 H6; subst P' T' R' s0 D0r n1.
      destruct HR as [HT HR']. destruct (atR_ext_inv DT _ _ _ _ AR) as [AT AR'].
      destruct FR as [FT FR']. destruct LR as [LT LR'].
      destruct (IH _ _ _ _ eq_refl HR' AR' FR' LR') as (I1 & I2 & I3 & I4 & I5).
      refine (conj I1 (conj I2 (conj (conj (pkg_afF_T DT _ Sg _ s _ _ S2 T Pk HT AT FT) I3)
                                   (conj (conj (pkg_ldE_T DT _ Sg _ s _ _ S2 T (proj1 Pk) HT AT LT) I4) _)))).
      intros l2 Hne Hl2. change (apR s (row_Ext l' T R)) with (row_Ext l' (apT s T) (apR s R)) in Hl2.
      cbn [rlacksD] in Hl2 |- *. apply Bool.andb_true_iff in Hl2 as [H7 H8]. rewrite H7.
      exact (I5 l2 Hne H8).
  - destruct (Nat.eqb l l') eqn:Ell.
    + injection E as H1 H2 H3 H4 H5 H6; subst P' T' R' s0 D0r n1.
      destruct HR as [HP [HT HR']]. destruct (atR_maybe_inv DT _ _ _ _ _ AR) as [AP [AT AR']].
      destruct FR as [FP [FT FR']]. destruct LR as [LP [LT LR']].
      pose proof (pkg_afF_T DT _ Sg _ sid _ _ S2 T Pk HT AT FT) as A. rewrite apT_id in A.
      pose proof (pkg_afF_R DT _ Sg _ sid _ _ S2 R Pk HR' AR' FR') as B. rewrite apR_id in B.
      pose proof (pkg_ldE_T DT _ Sg _ sid _ _ S2 T (proj1 Pk) HT AT LT) as L. rewrite apT_id in L.
      pose proof (pkg_ldE_R DT _ Sg _ sid _ _ S2 R (proj1 Pk) HR' AR' LR') as M. rewrite apR_id in M.
      refine (conj A (conj L (conj B (conj M _)))). intros l2 _ H. rewrite apR_id in H.
      cbn [rlacksD] in H. destruct (Nat.eqb l2 l'); [ apply Bool.andb_true_iff in H as [_ H]; exact H | exact H ].
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
      injection E as H1 H2 H3 H4 H5 H6; subst P' T' R' s0 D0r n1.
      destruct HR as [HP [HT HR']]. destruct (atR_maybe_inv DT _ _ _ _ _ AR) as [AP [AT AR']].
      destruct FR as [FP [FT FR']]. destruct LR as [LP [LT LR']].
      destruct (IH _ _ _ _ eq_refl HR' AR' FR' LR') as (I1 & I2 & I3 & I4 & I5).
      destruct (pkg_afF_R DT _ Sg _ s _ _ S2 (row_Maybe l' P T R) Pk (conj HP (conj HT HR')) AR (conj FP (conj FT FR')))
        as (A1P & A1T & _).
      destruct (pkg_ldE_R DT _ Sg _ s _ _ S2 (row_Maybe l' P T R) (proj1 Pk) (conj HP (conj HT HR')) AR
                  (conj LP (conj LT LR'))) as (L1P & L1T & _).
      assert (Hne' : l' <> l) by (intros Heq; subst l'; rewrite Nat.eqb_refl in Ell; discriminate Ell).
      refine (conj I1 (conj I2 (conj (conj A1P (conj A1T I3))
                                   (conj (conj (fun Ha => I5 l' Hne' (L1P Ha)) (conj L1T I4)) _)))).
      intros l2 Hne Hl2. change (apR s (row_Maybe l' P T R)) with (row_Maybe l' (apT s P) (apT s T) (apR s R)) in Hl2.
      cbn [rlacksD] in Hl2 |- *. destruct (Nat.eqb l2 l');
        [ apply Bool.andb_true_iff in Hl2 as [H7 H8]; rewrite H7; cbn [andb]; exact (I5 l2 Hne H8)
        | exact (I5 l2 Hne Hl2) ].
Qed.

(* [rw_ldafFD] reads the images at the package's environment, which may record more lacks
   than the raw rewrite's (the lack [rewrite_rowD] adds). *)
Lemma rw_ldafF : forall l av (D : denv) Sg S2 s0 D0 n n1, PkgF DT D Sg n s0 D0 n1 S2 ->
  forall R P' T' R', rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
    prf R -> atR n R -> afr DT Sg R -> ldR D Sg R ->
    af DT S2 T' /\ ldT D0 S2 T' /\ afr DT S2 R' /\ ldR D0 S2 R' /\
    (forall l2, l2 <> l -> rlacksD D0 l2 (apR s0 R) = true -> rlacksD D0 l2 R' = true).
Proof.
  intros l av D Sg S2 s0 D0 n n1 Pk R P' T' R' E.
  exact (rw_ldafFD l av D Sg S2 s0 D0 n n1 Pk R P' T' R' D0 E).
Qed.

End Walk.
