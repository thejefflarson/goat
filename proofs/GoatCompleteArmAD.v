(* Completeness of algorithm W, stage 7.8s: the rewrite of the second row for an absent
   front, at the invariant [reqD] (docs/design/phase7-proof-plan.md).

   [pkg_rewriteA] (GoatCompleteBindA.v) with [reqD DT] for [req] in the premise and
   [teqD]/[reqD] in the conclusion, through [rewrite_row_frontAD].  The package it returns
   is [PkgD]: a row variable whose kind lacks the label is bound to an absent entry in
   front of itself, which the old substitution factors through only up to [reqD].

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
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteSide.
Require Import Goat.GoatCompleteRewriteA.
Require Import Goat.GoatSound.
Require Import Goat.GoatCompleteUnify.
Require Import Goat.GoatCompleteRewrite.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompletePkgD.

Section Sorted.

Variable DT : denv.

(* The pieces [rewrite_row] returns are in the fragment, over the new supply, with every
   entry present under the extension [S2]. *)
Lemma rw_factsD : forall l av Sg S2 s0 D0 n n1, PkgD DT Sg n s0 D0 n1 S2 ->
  forall R D P' T' R', DrowA D -> rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
    prf R -> atR n R -> psAr Sg R ->
    pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\ prf R' /\ atR n1 R' /\ psAr S2 R'.
Proof.
  intros l av Sg S2 s0 D0 n n1 Hk.
  induction R as [ | r | l' T R IH | l' P T R IH ]; intros D P' T' R' HD E HR AR PR;
    cbn [rewrite_row] in E.
  - inversion E; subst. refine (conj I (conj _ (conj I (conj _ (conj I (conj I (conj _ I))))))).
    + apply atT_scalar; intros; simpl; fsetdec.
    + exact (atT_var DT _ _ (Nat.lt_succ_diag_r n)).
    + split; simpl; intros; fsetdec.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate | ]. cbn zeta in E.
    destruct (rk_lacks (drk D r) l) eqn:Hl; inversion E; subst.
    + refine (conj I (conj _ (conj I (conj _ (conj I (conj I (conj _ I))))))).
      * apply atT_scalar; intros; simpl; fsetdec.
      * exact (atT_var DT (n + 2) n ltac:(lia)).
      * exact (atR_var DT (n + 2) (S n) ltac:(lia)).
    + refine (conj I (conj _ (conj I (conj _ (conj I (conj I (conj _ I))))))).
      * exact (atT_var DT (n + 3) n ltac:(lia)).
      * exact (atT_var DT (n + 3) (S n) ltac:(lia)).
      * exact (atR_var DT (n + 3) (n + 2) ltac:(lia)).
  - destruct (Nat.eqb l l') eqn:Ell.
    + inversion E; subst. destruct HR as [HT HR']. destruct (atR_ext_inv DT _ _ _ _ AR) as [AT AR'].
      destruct PR as [PT PR'].
      destruct (pkg_apD_T DT _ _ _ _ _ _ _ Hk HT AT PT) as (A1 & A2 & A3). rewrite apT_id in A1, A2, A3.
      destruct (pkg_apD_R DT _ _ _ _ _ _ _ Hk HR' AR' PR') as (B1 & B2 & B3). rewrite apR_id in B1, B2, B3.
      refine (conj I (conj _ (conj A1 (conj A2 (conj A3 (conj B1 (conj B2 B3))))))).
      apply atT_scalar; intros; simpl; fsetdec.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
      inversion E; subst. destruct HR as [HT HR']. destruct (atR_ext_inv DT _ _ _ _ AR) as [AT AR'].
      destruct PR as [PT PR'].
      destruct (IH D _ _ _ HD E1 HR' AR' PR') as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      destruct (pkg_apD_T DT _ _ _ _ _ _ _ Hk HT AT PT) as (A1 & A2 & A3).
      refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj (conj A1 I6) (conj (atR_ext_mk _ _ _ _ A2 I7) (conj A3 I8)))))))).
  - destruct (Nat.eqb l l') eqn:Ell.
    + inversion E; subst. destruct HR as [HP [HT HR']]. destruct (atR_maybe_inv DT _ _ _ _ _ AR) as [AP [AT AR']].
      destruct PR as [PP [PT PR']].
      destruct (pkg_apD_T DT _ _ _ _ _ _ _ Hk HT AT PT) as (A1 & A2 & A3). rewrite apT_id in A1, A2, A3.
      destruct (pkg_apD_R DT _ _ _ _ _ _ _ Hk HR' AR' PR') as (B1 & B2 & B3). rewrite apR_id in B1, B2, B3.
      refine (conj HP (conj (atT_mono _ _ _ (proj1 Hk) AP) (conj A1 (conj A2 (conj A3 (conj B1 (conj B2 B3))))))).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
      inversion E; subst. destruct HR as [HP [HT HR']]. destruct (atR_maybe_inv DT _ _ _ _ _ AR) as [AP [AT AR']].
      destruct PR as [PP [PT PR']].
      destruct (IH D _ _ _ HD E1 HR' AR' PR') as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      destruct (pkg_apD_R DT _ _ _ _ _ _ (row_Maybe l' P T R) Hk (conj HP (conj HT HR')) AR (conj PP (conj PT PR')))
        as (A1 & A2 & A3).
      destruct A1 as (A1P & A1T & _). destruct A3 as (A3P & A3T & _).
      destruct (atR_maybe_inv DT _ _ _ _ _ A2) as (A2P & A2T & _).
      refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj (conj A1P (conj A1T I6)) (conj (atR_maybe_mk _ _ _ _ _ A2P A2T I7) (conj A3P (conj A3T I8))))))))).
Qed.


(* The step that rewrites the second row to present the label of an absent front, with
   the rows equal up to [reqD]: [S2] reads the rewritten entry as the front's, or both
   are absent; the rests are [reqD]. *)
Lemma pkg_rewriteAD_of : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Bool ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 ->
  rewrite_row l (side_av R1) D R2 n <> None ->
  sat DT k_Eq (apT Sg T) ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgD DT Sg n s0 D0 n1 S2 /\
    ((teq (apT S2 P') typ_Bool /\ teqD DT (apT S2 T') (apT Sg T)) \/ is_abs (apT S2 P') = true) /\
    pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\ reqD DT (apR S2 R2') (apR Sg R1') /\
    DsrtA D0 S2 /\ (raw l R2 = nil -> apT S2 T' = apT Sg T).
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Ht Hk Hh HP Hreq HR AR PR Hnn HsatT.
  destruct (rewrite_row l (side_av R1) D R2 n) as [[[[[[P' T'] R2'] s0] D0] n1] | ] eqn:E;
    [ | contradiction ].
  assert (Hfront : reqD DT (apR Sg R2) (row_Maybe l typ_Bool (apT Sg T) (apR Sg R1'))).
  { apply reqD_sym in Hreq. eapply reqD_trans; [ exact Hreq | ].
    destruct R1 as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; simpl in Hh; try discriminate;
      inversion Hh; subst.
    - unfold apT in HP. cbn [ap_typ] in HP. discriminate HP.
    - cbn [apR ap_row]. change (ap_typ (sT Sg) (sR Sg) P) with (apT Sg P). rewrite HP. apply reqD_refl. }
  assert (HF : forall r, r `in` frv_row R2 -> rk_lacks (drk D r) l = false ->
                 sat DT (rk_sort (drk D r)) (apT Sg T)).
  { intros r _ _. destruct (proj1 Ht r) as [E1|E1]; rewrite E1; [ apply sat_any | exact HsatT ]. }
  assert (HT0 : forall E F, Bnd E F Sg ->
                  (forall x, x `in` ftv_typ (apT Sg T) -> E x) /\ (forall q, q `in` frv_typ (apT Sg T) -> F q))
    by (intros E0 F0 HB; exact (Bnd_apT E0 F0 Sg T HB)).
  destruct (rewrite_row_frontAD l (side_av R1) R2 D n DT Sg (apT Sg T) (apR Sg R1') Hd Hk (proj1 AR) (proj2 AR)
              Hfront HF HT0 HR P' T' R2' s0 D0 n1 E)
    as (S2 & HK2 & Hn & Hd2 & Hf1 & Hf2 & Hr & Hc & HCov & HTr).
  destruct (rw_shapeA DT l (side_av R1) R2 D n P' T' R2' s0 D0 n1 (proj1 Ht) E) as (_ & Hrow0 & Hnum & Hsh).
  assert (Hsx : forall x, sT s0 x = typ_Var x).
  { intros x. destruct Hsh as [-> | [(r & _ & _ & _ & _ & ->) | (r & _ & _ & _ & _ & ->)]]; reflexivity. }
  assert (Ht0 : DsrtA D0 S2).
  { refine (conj Hrow0 _). intros y Hy. pose proof (nq_oldA D n y Hd (Hnum y Hy)) as Hold.
    pose proof (Hf1 y Hold) as F. rewrite (Hsx y) in F.
    exact (teq_not_recordA _ _ F (proj2 Ht y (Hnum y Hy))). }
  assert (Hpk : PkgD DT Sg n s0 D0 n1 S2).
  { refine (conj Hn (conj Hd2 (conj (DsrtA_DrowW _ _ Ht0) (conj HK2 (conj _ (conj _ HCov)))))).
    - intros x Hx. rewrite (Hsx x). refine (conj I (conj _ (conj I _))).
      + split; simpl; intros y Hy; [ | fsetdec ]. apply AtomSetFacts.singleton_iff in Hy. subst.
        exact (old_le n n1 _ Hn Hx).
      + rewrite <- (Hsx x). apply teq_teqD. exact (Hf1 x Hx).
    - intros q Hq. destruct Hsh as [Hs | [(r & Hr' & HP' & HT' & Hn1 & Hs) | (r & Hr' & HP' & HT' & Hn1 & Hs)]].
      + subst s0. cbn [sR sid idr]. refine (conj I (conj _ (conj I _))).
        * split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. subst.
          exact (old_le n n1 _ Hn Hq).
        * exact (Hf2 q Hq).
      + subst s0. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
        * refine (conj _ (conj _ (conj _ _))).
          -- exact (conj I (conj I I)).
          -- rewrite Hn1. apply atR_maybe_mk; [ apply atT_scalar; intros; simpl; fsetdec
                                            | exact (atT_var DT (n + 2) n ltac:(lia))
                                            | exact (atR_var DT (n + 2) (S n) ltac:(lia)) ].
          -- refine (conj (or_intror _) (conj I I)). reflexivity.
          -- pose proof (Hf2 r Hq) as Hf. cbn [sR sbR] in Hf. rewrite dec_same in Hf. exact Hf.
        * refine (conj I (conj _ (conj I _))).
          -- split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. destruct Hy.
             exact (old_le n n1 _ Hn Hq).
          -- pose proof (Hf2 q Hq) as Hf. cbn [sR sbR] in Hf. rewrite (dec_diff _ _ _ _ _ Hne) in Hf. exact Hf.
      + subst s0 P'. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
        * assert (HPb : apT S2 (typ_Var (ea n)) = typ_Bool).
          { destruct Hc as [[H1 _]|H1]; [ exact (teq_Bool_inv _ (teq_sym _ _ H1)) | exact (is_abs_Bool _ H1) ]. }
          refine (conj _ (conj _ (conj _ _))).
          -- exact (conj I (conj I I)).
          -- rewrite Hn1. apply atR_maybe_mk; [ exact (atT_var DT (n + 3) n ltac:(lia))
                                            | exact (atT_var DT (n + 3) (S n) ltac:(lia))
                                            | exact (atR_var DT (n + 3) (n + 2) ltac:(lia)) ].
          -- exact (conj (or_intror HPb) (conj I I)).
          -- pose proof (Hf2 r Hq) as Hf. cbn [sR sbR] in Hf. rewrite dec_same in Hf. exact Hf.
        * refine (conj I (conj _ (conj I _))).
          -- split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. destruct Hy.
             exact (old_le n n1 _ Hn Hq).
          -- pose proof (Hf2 q Hq) as Hf. cbn [sR sbR] in Hf. rewrite (dec_diff _ _ _ _ _ Hne) in Hf. exact Hf. }
  destruct (rw_factsD l (side_av R1) Sg S2 s0 D0 n n1 Hpk R2 D P' T' R2' (proj1 Ht) E HR AR PR)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  exists P', T', R2', s0, D0, n1, S2.
  exact (conj eq_refl (conj Hpk (conj Hc (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj Hr (conj Ht0 HTr))))))))))))).
Qed.

Lemma pkg_rewriteAD : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Bool ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 -> SideOk Sg R1 R2 ->
  sat DT k_Eq (apT Sg T) ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgD DT Sg n s0 D0 n1 S2 /\
    ((teq (apT S2 P') typ_Bool /\ teqD DT (apT S2 T') (apT Sg T)) \/ is_abs (apT S2 P') = true) /\
    pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\ reqD DT (apR S2 R2') (apR Sg R1') /\
    DsrtA D0 S2 /\ (raw l R2 = nil -> apT S2 T' = apT Sg T).
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Ht Hk Hh HP Hreq HR AR PR HS HsatT.
  apply (pkg_rewriteAD_of D Sg R1 R2 l P T R1' n Hd Ht Hk Hh HP Hreq HR AR PR); [ | exact HsatT ].
  apply rewrite_row_total. intros Hnil r Hr. unfold side_av.
  destruct (row_tail R1) as [q|] eqn:Hq.
  - destruct (Atom.eq_dec q r) as [->|Hne].
    + exfalso. exact (HS l P T R1' Hh HP Hnil r Hq Hr).
    + apply AtomSetFacts.not_mem_iff. intros Hin. apply Hne. fsetdec.
  - apply AtomSetFacts.not_mem_iff. intros Hin. fsetdec.
Qed.

End Sorted.
