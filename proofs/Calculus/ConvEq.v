(* The conversion of [typing_eq] (ADR 0045, decision 5; docs/design/
   equi-recursive-conversion.md): [geq_conv_eq D], the equality in which a recursive type
   equals its unrolling AND the row-environment normal form [teqD D] is built in.

   [Calculus/Equi.v] builds [ceq] over [teq].  A typing derivation converts by [teqD D]
   as well, and the two compose in any order, so the safety proof needs ONE
   relation that holds of both and has head inversions.  [geq_conv_eq D] is that relation:
   the greatest fixed point of the game of [Calculus/Equi.v], with [teqD D] as the base
   of a round.  One round unrolls both sides to a head that is not a [mu] ([hnf])
   and relates the heads by [teqD D], or, for an arrow, by the same constructor
   with [geq_conv_eq D] on the components.  A record, a tag group, a base type and a
   variable are compared by [teqD D] alone: the entry types of two records are
   equal up to [teqD], not up to unrolling.  So [geq_conv_eq D] does not contain [ceq]
   (docs/design/equi-recursive-conversion.md says why).

   [geq_conv_eq D] contains [teqD D], is an equivalence, equates [mu B] with its unrolling,
   has head inversions, and is closed under type and row substitution.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Equi.

(* ================================================================== *)
(* Definitions                                                          *)
(* ================================================================== *)

Inductive cteqG (D : denv) (R : typ -> typ -> Prop) : typ -> typ -> Prop :=
 | cg_base : forall T T', teqD D T T' -> cteqG D R T T'
 | cg_arrow : forall A B A' B', R A A' -> R B B' ->
     cteqG D R (typ_Arrow A B) (typ_Arrow A' B')
 | cg_trans : forall T1 T3 T2, cteqG D R T1 T2 -> cteqG D R T2 T3 -> cteqG D R T1 T3
 | cg_sym : forall T2 T1, cteqG D R T1 T2 -> cteqG D R T2 T1.

Definition stepG (D : denv) (S : typ -> typ -> Prop) (a b : typ) : Prop :=
  (forall H, hnf a H -> exists H', hnf b H' /\ cteqG D S H H') /\
  (forall H', hnf b H' -> exists H, hnf a H /\ cteqG D S H H').

Definition geq_conv_eq (D : denv) (a b : typ) : Prop :=
  exists S, (forall x y, S x y -> stepG D S x y) /\ S a b.

(* ================================================================== *)
(* Monotonicity, flipping, the fixed-point unfolding                    *)
(* ================================================================== *)

Lemma cteqG_mono : forall D (S S' : typ -> typ -> Prop),
  (forall x y, S x y -> S' x y) -> forall T T', cteqG D S T T' -> cteqG D S' T T'.
Proof.
  intros D S S' H T T' C. induction C;
    eauto using cg_base, cg_arrow, cg_trans, cg_sym.
Qed.

Lemma stepG_mono : forall D (S S' : typ -> typ -> Prop),
  (forall x y, S x y -> S' x y) -> forall a b, stepG D S a b -> stepG D S' a b.
Proof.
  intros D S S' H a b [H1 H2]. split; intros X HX.
  - destruct (H1 _ HX) as (Y & ? & ?). exists Y. eauto using cteqG_mono.
  - destruct (H2 _ HX) as (Y & ? & ?). exists Y. eauto using cteqG_mono.
Qed.

Lemma cteqG_flip : forall D (S : typ -> typ -> Prop) T T', cteqG D S T T' ->
  cteqG D (fun x y => S y x) T' T.
Proof.
  intros D S T T' C. induction C;
    eauto using cg_base, teqD_sym, cg_arrow, cg_trans, cg_sym.
Qed.

Lemma geq_step : forall D a b, geq_conv_eq D a b -> stepG D (geq_conv_eq D) a b.
Proof.
  intros D a b (S & Hs & Hab). eapply stepG_mono; [ | apply Hs; exact Hab ].
  intros x y Hxy. exists S. split; assumption.
Qed.

Lemma geq_coind : forall D (S : typ -> typ -> Prop),
  (forall x y, S x y -> stepG D S x y) -> forall a b, S a b -> geq_conv_eq D a b.
Proof. intros D S Hs a b H. exists S. split; assumption. Qed.

Lemma geq_of_step : forall D a b, stepG D (geq_conv_eq D) a b -> geq_conv_eq D a b.
Proof.
  intros D a b H. apply (geq_coind D (stepG D (geq_conv_eq D))); [ | exact H ].
  intros x y Hxy. eapply stepG_mono; [ | exact Hxy ]. apply geq_step.
Qed.

(* ================================================================== *)
(* Equivalence                                                          *)
(* ================================================================== *)

Lemma geq_refl : forall D T, geq_conv_eq D T T.
Proof.
  intros D T. apply (geq_coind D eq); [ | reflexivity ].
  intros x y E. subst y. split; intros H Hh; exists H; split; [ exact Hh | apply cg_base, teqD_refl | exact Hh | apply cg_base, teqD_refl ].
Qed.

Lemma geq_sym : forall D a b, geq_conv_eq D a b -> geq_conv_eq D b a.
Proof.
  intros D a b H. apply (geq_coind D (fun x y => geq_conv_eq D y x)); [ | exact H ].
  intros x y Hxy. destruct (geq_step _ _ _ Hxy) as [H1 H2]. split; intros X Hh.
  - destruct (H2 _ Hh) as (Y & ? & ?). exists Y. split; [ assumption | ].
    apply cteqG_flip. assumption.
  - destruct (H1 _ Hh) as (Y & ? & ?). exists Y. split; [ assumption | ].
    apply cteqG_flip. assumption.
Qed.

Lemma geq_trans : forall D a b c, geq_conv_eq D a b -> geq_conv_eq D b c -> geq_conv_eq D a c.
Proof.
  intros D a b c Hab Hbc.
  apply (geq_coind D (fun x y => exists z, geq_conv_eq D x z /\ geq_conv_eq D z y)); [ | exists b; split; assumption ].
  intros x y (z & Hxz & Hzy).
  destruct (geq_step _ _ _ Hxz) as [A1 A2], (geq_step _ _ _ Hzy) as [B1 B2].
  assert (Hin : forall p q, geq_conv_eq D p q -> exists z, geq_conv_eq D p z /\ geq_conv_eq D z q)
    by (intros p q Hpq; exists q; split; [ assumption | apply geq_refl ]).
  split; intros X Hh.
  - destruct (A1 _ Hh) as (Z & DZ & CZ). destruct (B1 _ DZ) as (Y & DY & CY).
    exists Y. split; [ exact DY | ]. eapply cteqG_mono; [ exact Hin | ].
    eapply cg_trans; eassumption.
  - destruct (B2 _ Hh) as (Z & DZ & CZ). destruct (A2 _ DZ) as (Y & DY & CY).
    exists Y. split; [ exact DY | ]. eapply cteqG_mono; [ exact Hin | ].
    eapply cg_trans; eassumption.
Qed.

Lemma geq_unfold : forall D B, geq_conv_eq D (typ_Mu B) (open_typ 0 (typ_Mu B) B).
Proof.
  intros D B. apply geq_of_step. split; intros H Hh.
  - inversion Hh; subst; [ contradiction | ]. exists H. split; [ assumption | apply cg_base, teqD_refl ].
  - exists H. split; [ apply hnf_mu; assumption | apply cg_base, teqD_refl ].
Qed.

Lemma geq_fold : forall D B, geq_conv_eq D (open_typ 0 (typ_Mu B) B) (typ_Mu B).
Proof. intros. apply geq_sym, geq_unfold. Qed.

Lemma geq_hnf : forall D T H, hnf T H -> geq_conv_eq D T H.
Proof.
  intros D T H Hh. induction Hh.
  - apply geq_refl.
  - eapply geq_trans; [ apply geq_unfold | assumption ].
Qed.

(* ================================================================== *)
(* [teqD] is inside [geq_conv_eq]                                               *)
(* ================================================================== *)

Lemma hnf_teqD : forall a H, hnf a H -> forall D b, teqD D a b ->
  exists H', hnf b H' /\ teqD D H H'.
Proof.
  intros a H Hh. induction Hh; intros D b Hab.
  - exists b. split; [ | exact Hab ].
    destruct b; try (apply hnf_here; exact I).
    exfalso. destruct T; try contradiction;
      apply teqD_thead in Hab; simpl in Hab; discriminate.
  - destruct (teqD_Mu_inv _ _ _ Hab) as (B' & -> & Hb).
    destruct (IHHh D (open_typ 0 (typ_Mu B') B')) as (H' & D' & Ht).
    + apply teq_teqD. apply teq_unroll. apply teq_mu. exact Hb.
    + exists H'. split; [ apply hnf_mu; exact D' | exact Ht ].
Qed.

Lemma geq_teqD : forall D a b, teqD D a b -> geq_conv_eq D a b.
Proof.
  intros D a b H. apply (geq_coind D (teqD D)); [ | exact H ].
  intros x y Hxy. split; intros X Hh.
  - destruct (hnf_teqD _ _ Hh _ _ Hxy) as (Y & ? & ?). exists Y. split; [ assumption | apply cg_base; assumption ].
  - destruct (hnf_teqD _ _ Hh _ _ (teqD_sym _ _ _ Hxy)) as (Y & ? & ?). exists Y.
    split; [ assumption | apply cg_base, teqD_sym; assumption ].
Qed.

Lemma geq_teq : forall D a b, teq a b -> geq_conv_eq D a b.
Proof. intros. apply geq_teqD, teq_teqD. assumption. Qed.

(* ================================================================== *)
(* Heads agree                                                          *)
(* ================================================================== *)

Definition ag (X : typ) : Prop :=
  match X with typ_Arrow _ _ => True | _ => False end.

(* [hrelG D R X Y]: the two heads are built by the same constructor with [R]
   on the components when that constructor is an arrow or a group; any other
   head is related by [teqD D]. *)
Definition hrelG (D : denv) (R : typ -> typ -> Prop) (X Y : typ) : Prop :=
  match X, Y with
  | typ_Arrow A B, typ_Arrow A' B' => R A A' /\ R B B'
  | typ_Arrow _ _, _ => False
  | _, _ => teqD D X Y
  end.

Lemma hrelG_nag : forall D R X Y, ~ ag X -> hrelG D R X Y -> teqD D X Y.
Proof. intros D R X Y Hn H. destruct X; simpl in H |- *; try exact H; exfalso; apply Hn; exact I. Qed.

Lemma teqD_nag : forall D X Y, teqD D X Y -> ag X <-> ag Y.
Proof.
  intros D X Y H. apply teqD_thead in H. destruct X, Y; simpl in H; try discriminate; split; auto.
Qed.

Lemma hrelG_nmu : forall D R X Y, hrelG D R X Y -> nmu X -> nmu Y.
Proof.
  intros D R X Y H Hn. destruct X; simpl in H.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - destruct Y; try contradiction; exact I.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
  - simpl in Hn. contradiction.
  - apply teqD_thead in H. destruct Y; simpl in H |- *; auto; discriminate.
Qed.

Lemma hrelG_cteqG : forall D R X Y, hrelG D R X Y -> cteqG D R X Y.
Proof.
  intros D R X Y H. destruct X; simpl in H;
    try (apply cg_base; exact H).
  - destruct Y; try contradiction. destruct H. apply cg_arrow; assumption.
Qed.

Lemma hrelG_sym : forall D R, (forall x y, R x y -> R y x) ->
  forall X Y, hrelG D R X Y -> hrelG D R Y X.
Proof.
  intros D R Hs X Y H. destruct X, Y; simpl in H |- *; try contradiction;
    first [ exact (teqD_sym _ _ _ H)
          | (exfalso; apply teqD_thead in H; simpl in H; discriminate)
          | (destruct H as [a b]; split; [ first [ congruence | eauto ] | eauto ]) ].
Qed.

Lemma hrelG_trans : forall D R, (forall x y z, R x y -> R y z -> R x z) ->
  forall X M Y, hrelG D R X M -> hrelG D R M Y -> hrelG D R X Y.
Proof.
  intros D R Ht X M Y H1 H2. destruct X, M, Y; simpl in H1, H2 |- *; try contradiction;
    first [ exact H1
          | exact (teqD_trans _ _ _ _ H1 H2)
          | (exfalso; apply teqD_thead in H1; simpl in H1; discriminate)
          | (destruct H1 as [a b], H2 as [c d]; split; [ first [ congruence | eauto ] | eauto ]) ].
Qed.

Lemma cteqG_hrelG : forall D R,
  (forall x y, R x y -> R y x) -> (forall x y z, R x y -> R y z -> R x z) ->
  (forall x y, teqD D x y -> R x y) ->
  forall X Y, cteqG D R X Y -> hrelG D R X Y.
Proof.
  intros D R Hs Ht Hq X Y C. induction C.
  - destruct T; simpl; try exact H.
    + destruct (teqD_Arrow_inv _ _ _ _ H) as (A' & B' & -> & H1 & H2). simpl. auto.
  - simpl. auto.
  - eapply hrelG_trans; eassumption.
  - apply hrelG_sym; assumption.
Qed.

Lemma geq_hnf_hrel : forall D a b H, geq_conv_eq D a b -> hnf a H ->
  exists H', hnf b H' /\ hrelG D (geq_conv_eq D) H H'.
Proof.
  intros D a b H Hab Hh. destruct (geq_step _ _ _ Hab) as [H1 _].
  destruct (H1 _ Hh) as (H' & Hh' & C). exists H'. split; [ exact Hh' | ].
  eapply cteqG_hrelG; [ exact (geq_sym D) | exact (geq_trans D) | exact (geq_teqD D) | exact C ].
Qed.

(* ---- inversions ---- *)

Lemma geq_arrow_inv : forall D a b A B, geq_conv_eq D a b -> hnf a (typ_Arrow A B) ->
  exists A' B', hnf b (typ_Arrow A' B') /\ geq_conv_eq D A A' /\ geq_conv_eq D B B'.
Proof.
  intros D a b A B Hab Hh. destruct (geq_hnf_hrel _ _ _ _ Hab Hh) as (H' & Hh' & J).
  destruct H'; simpl in J; try contradiction. destruct J. eauto 6.
Qed.

Lemma geq_grp_inv : forall D a b w A, geq_conv_eq D a b -> hnf a (typ_Grp w A) ->
  exists A', hnf b (typ_Grp w A') /\ teqD D A A'.
Proof.
  intros D a b w A Hab Hh. destruct (geq_hnf_hrel _ _ _ _ Hab Hh) as (H' & Hh' & J).
  simpl in J. destruct (teqD_Grp_inv _ _ _ _ J) as (A' & -> & ?). eauto.
Qed.

Lemma geq_Arrow_inv : forall D A B A' B',
  geq_conv_eq D (typ_Arrow A B) (typ_Arrow A' B') -> geq_conv_eq D A A' /\ geq_conv_eq D B B'.
Proof.
  intros D A B A' B' H.
  destruct (geq_arrow_inv _ _ _ _ _ H (hnf_here (typ_Arrow A B) I)) as (A2 & B2 & Hh & ? & ?).
  inversion Hh; subst; auto.
Qed.

Lemma geq_Grp_inv : forall D w A A', geq_conv_eq D (typ_Grp w A) (typ_Grp w A') -> teqD D A A'.
Proof.
  intros D w A A' H.
  destruct (geq_grp_inv _ _ _ _ _ H (hnf_here (typ_Grp w A) I)) as (A2 & Hh & ?).
  inversion Hh; subst; auto.
Qed.

(* A type equal to an arrow unrolls to an arrow with equal components. *)
Lemma geq_to_Arrow : forall D T A B, geq_conv_eq D T (typ_Arrow A B) ->
  exists A' B', hnf T (typ_Arrow A' B') /\ geq_conv_eq D A' A /\ geq_conv_eq D B' B.
Proof.
  intros D T A B H. apply geq_sym in H.
  destruct (geq_arrow_inv _ _ _ _ _ H (hnf_here (typ_Arrow A B) I)) as (A' & B' & Hh & H1 & H2).
  exists A', B'. repeat split; [ exact Hh | apply geq_sym; exact H1 | apply geq_sym; exact H2 ].
Qed.

Lemma geq_to_Grp : forall D T w A, geq_conv_eq D T (typ_Grp w A) ->
  exists A', hnf T (typ_Grp w A') /\ teqD D A' A.
Proof.
  intros D T w A H. apply geq_sym in H.
  destruct (geq_grp_inv _ _ _ _ _ H (hnf_here (typ_Grp w A) I)) as (A' & Hh & H1).
  exists A'. split; [ exact Hh | apply teqD_sym; exact H1 ].
Qed.

(* A record is [geq_conv_eq] only to something that unrolls to a record equal to it up
   to [teqD]: records are rigid. *)
Lemma geq_to_Record : forall D T R, geq_conv_eq D T (typ_Record R) ->
  exists R0, hnf T (typ_Record R0) /\ req (nfR D R0) (nfR D R).
Proof.
  intros D T R H. apply geq_sym in H.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here (typ_Record R) I)) as (H' & Hh' & J).
  simpl in J. destruct (teqD_Record_inv _ _ _ J) as (R0 & -> & Hq).
  exists R0. split; [ exact Hh' | apply req_sym; exact Hq ].
Qed.

(* The head of a type equal to a base type or a variable is that type. *)
Lemma geq_to_base : forall D T X, geq_conv_eq D T X -> (forall A B, X <> typ_Arrow A B) ->
  (forall w A, X <> typ_Grp w A) -> (forall B, X <> typ_Mu B) ->
  exists H, hnf T H /\ teqD D H X.
Proof.
  intros D T X H Ha Hg Hm. apply geq_sym in H.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here X ltac:(destruct X; try exact I; exfalso; eapply Hm; reflexivity))) as (H' & Hh' & J).
  exists H'. split; [ exact Hh' | ].
  apply teqD_sym. eapply hrelG_nag; [ | exact J ].
  destruct X; simpl; try (intros []); exfalso; eapply Ha; reflexivity.
Qed.

(* Equal types unroll to heads built by the same constructor. *)
Lemma geq_head_tag : forall D a b H H', geq_conv_eq D a b -> hnf a H -> hnf b H' ->
  thead_tag H = thead_tag H'.
Proof.
  intros D a b H H' Hab Hh Hh'. destruct (geq_hnf_hrel _ _ _ _ Hab Hh) as (H2 & D2 & J).
  rewrite (hnf_det _ _ Hh' _ D2). destruct H, H2; simpl in J |- *; try contradiction; try reflexivity;
    apply teqD_thead in J; exact J.
Qed.

(* ================================================================== *)
(* Closure under substitution                                           *)
(* ================================================================== *)

Lemma teqD_Var_inv' : forall D a T, teqD D (typ_Var a) T -> T = typ_Var a.
Proof.
  intros D a T H. unfold teqD in H. cbn [nfT] in H. apply teq_Var_inv in H.
  pose proof (proj1 H a eq_refl) as E. destruct T; cbn [nfT] in E; try discriminate; inversion E; reflexivity.
Qed.

Definition SapG (D D' : denv) (st : tsub) (sr : rsub) (P P' : typ) : Prop :=
  geq_conv_eq D' P P' \/ exists C C', geq_conv_eq D C C' /\ P = ap_typ st sr C /\ P' = ap_typ st sr C'.

Lemma SapG_ap : forall D D' st sr C C', geq_conv_eq D C C' ->
  SapG D D' st sr (ap_typ st sr C) (ap_typ st sr C').
Proof. intros. right. exists C, C'. repeat split; assumption. Qed.

Lemma SapG_flip : forall D D' st sr x y, SapG D D' st sr y x -> SapG D D' st sr x y.
Proof.
  intros D D' st sr x y [H | (C & C' & Hc & -> & ->)].
  - left. apply geq_sym. assumption.
  - right. exists C', C. repeat split; [ apply geq_sym; assumption ].
Qed.

Lemma hrelG_ap : forall D D' st sr, rkres D D' sr -> forall X Y, hrelG D (geq_conv_eq D) X Y ->
  nmu X -> (forall a, X <> typ_Var a) ->
  nmu (ap_typ st sr X) /\ nmu (ap_typ st sr Y) /\
  hrelG D' (SapG D D' st sr) (ap_typ st sr X) (ap_typ st sr Y).
Proof.
  intros D D' st sr Hk X Y H Hn Hv. destruct X; simpl in H.
  - assert (E : Y = typ_Int) by exact (teqD_Int_inv _ _ H). subst Y.
    simpl. refine (conj I (conj I _)); apply teqD_refl.
  - assert (E : Y = typ_Float) by exact (teqD_Float_inv _ _ H). subst Y. simpl. refine (conj I (conj I _)); apply teqD_refl.
  - assert (E : Y = typ_Bool) by exact (teqD_Bool_inv _ _ H). subst Y. simpl. refine (conj I (conj I _)); apply teqD_refl.
  - assert (E : Y = typ_Unit) by exact (teqD_Unit_inv _ _ H). subst Y. simpl. refine (conj I (conj I _)); apply teqD_refl.
  - assert (E : Y = typ_String) by exact (teqD_String_inv _ _ H). subst Y. simpl. refine (conj I (conj I _)); apply teqD_refl.
  - destruct Y; try contradiction. destruct H. simpl.
    exact (conj I (conj I (conj (SapG_ap _ _ _ _ _ _ H) (SapG_ap _ _ _ _ _ _ H0)))).
  - destruct (teqD_Record_inv _ _ _ H) as (R' & -> & _).
    simpl. exact (conj I (conj I (teqD_ap _ _ st sr _ _ Hk H))).
  - exfalso. eapply Hv. reflexivity.
  - destruct Y; try (apply teqD_thead in H; simpl in H; discriminate).
    simpl. exact (conj I (conj I (teqD_ap _ _ st sr _ _ Hk H))).
  - simpl in Hn. contradiction.
  - destruct (teqD_Grp_inv _ _ _ _ H) as (A' & -> & _).
    simpl. exact (conj I (conj I (teqD_ap _ _ st sr _ _ Hk H))).
Qed.

Lemma ap_hnf_fwd_conv_eq : forall D D' st sr, rkres D D' sr -> lc_sub st sr ->
  forall P X, hnf P X -> forall C C', P = ap_typ st sr C -> geq_conv_eq D C C' ->
    exists X', hnf (ap_typ st sr C') X' /\ cteqG D' (SapG D D' st sr) X X'.
Proof.
  intros D D' st sr Hk Hl P X Hh. induction Hh as [P Hn | B X Hh IH]; intros C C' E Hc.
  - assert (HnC : nmu C) by (destruct C; try exact I; subst P; simpl in Hn; contradiction).
    destruct (geq_hnf_hrel _ _ _ _ Hc (hnf_here C HnC)) as (Hc' & D1 & J).
    assert (Hdec : (exists a, C = typ_Var a) \/ forall a, C <> typ_Var a).
    { destruct C; try (right; discriminate). left. eauto. }
    destruct Hdec as [(a & ->) | Hne].
    + simpl in J. assert (Hc'E : Hc' = typ_Var a) by exact (teqD_Var_inv' _ _ _ J).
      subst Hc'.
      exists P. split.
      * eapply hnf_ap; [ exact Hl | exact D1 | simpl in E |- *; rewrite <- E; apply hnf_here; exact Hn ].
      * apply cg_base, teqD_refl.
    + destruct (hrelG_ap D D' st sr Hk _ _ J HnC Hne) as (N1 & N2 & J2).
      exists (ap_typ st sr Hc'). split.
      * eapply hnf_ap; [ exact Hl | exact D1 | apply hnf_here; exact N2 ].
      * subst P. apply hrelG_cteqG. exact J2.
  - destruct C; try (simpl in E; discriminate E).
    + simpl in E.
      destruct (geq_hnf_hrel _ _ _ _ Hc (hnf_here (typ_Var a) I)) as (Hc' & D1 & J).
      simpl in J. assert (Hc'E : Hc' = typ_Var a) by exact (teqD_Var_inv' _ _ _ J).
      subst Hc'.
      exists X. split.
      * eapply hnf_ap; [ exact Hl | exact D1 | simpl; rewrite <- E; apply hnf_mu; exact Hh ].
      * apply cg_base, teqD_refl.
    + simpl in E. injection E as E. subst B.
      destruct (IH (open_typ 0 (typ_Mu C) C) C') as (X' & DX & CX).
      * rewrite (ap_open st sr C 0 (typ_Mu C) Hl). reflexivity.
      * eapply geq_trans; [ apply geq_fold | exact Hc ].
      * exists X'. split; assumption.
Qed.

Lemma ap_stepG : forall D D' st sr, rkres D D' sr -> lc_sub st sr ->
  forall P P', SapG D D' st sr P P' -> stepG D' (SapG D D' st sr) P P'.
Proof.
  intros D D' st sr Hk Hl P P' [H | (C & C' & Hc & -> & ->)].
  - eapply stepG_mono; [ | apply geq_step; exact H ]. intros x y Hxy. left. exact Hxy.
  - split; intros X Hh.
    + eapply ap_hnf_fwd_conv_eq; [ exact Hk | exact Hl | exact Hh | reflexivity | exact Hc ].
    + destruct (ap_hnf_fwd_conv_eq D D' st sr Hk Hl _ _ Hh C' C eq_refl (geq_sym _ _ _ Hc)) as (X' & DX & CX).
      exists X'. split; [ exact DX | ].
      eapply cteqG_mono; [ | apply cteqG_flip; exact CX ]. intros x y Hxy. apply SapG_flip. exact Hxy.
Qed.

Lemma geq_ap : forall D D' st sr, rkres D D' sr -> lc_sub st sr -> forall T T', geq_conv_eq D T T' ->
  geq_conv_eq D' (ap_typ st sr T) (ap_typ st sr T').
Proof.
  intros D D' st sr Hk Hl T T' H. apply (geq_coind D' (SapG D D' st sr)); [ apply ap_stepG; assumption | ].
  apply SapG_ap. exact H.
Qed.

(* ================================================================== *)
(* The pieces [typing_eq] reads off a conversion                        *)
(* ================================================================== *)

(* Heads that are neither an arrow, a group, nor a record. *)
Lemma geq_nmu_base : forall D T X, geq_conv_eq D T X -> nmu T ->
  (forall A B, X <> typ_Arrow A B) -> (forall w A, X <> typ_Grp w A) ->
  (forall B, X <> typ_Mu B) -> teqD D T X.
Proof.
  intros D T X H Hn Ha Hg Hm.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here T Hn)) as (H' & Hh & J).
  assert (Hn' : nmu X) by (destruct X; try exact I; exfalso; eapply Hm; reflexivity).
  pose proof (hnf_nmu_eq _ _ Hn' Hh) as E. subst H'.
  eapply hrelG_nag; [ | exact J ].
  destruct T; simpl; try (intros []).
  simpl in J. destruct X; try contradiction; exfalso; eapply Ha; reflexivity.
Qed.

(* ================================================================== *)
(* Congruence and the spine                                             *)
(* ================================================================== *)

Lemma geq_of_hrelG : forall D X Y, nmu X -> nmu Y -> hrelG D (geq_conv_eq D) X Y -> geq_conv_eq D X Y.
Proof.
  intros D X Y Hx Hy H. apply geq_of_step. split; intros Z Hz.
  - rewrite (hnf_nmu_eq _ _ Hx Hz). exists Y. split; [ apply hnf_here; exact Hy | apply hrelG_cteqG; exact H ].
  - rewrite (hnf_nmu_eq _ _ Hy Hz). exists X. split; [ apply hnf_here; exact Hx | apply hrelG_cteqG; exact H ].
Qed.

Lemma geq_arrow : forall D A A' B B', geq_conv_eq D A A' -> geq_conv_eq D B B' ->
  geq_conv_eq D (typ_Arrow A B) (typ_Arrow A' B').
Proof. intros. refine (geq_of_hrelG D (typ_Arrow A B) (typ_Arrow A' B') I I _); simpl; auto. Qed.

Lemma geq_grp : forall D w A A', teqD D A A' -> geq_conv_eq D (typ_Grp w A) (typ_Grp w A').
Proof. intros. apply geq_teqD, teqD_Grp. assumption. Qed.

Lemma geq_Grp_w : forall D w A w' A', geq_conv_eq D (typ_Grp w A) (typ_Grp w' A') -> w = w' /\ teqD D A A'.
Proof.
  intros D w A w' A' H.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here (typ_Grp w A) I)) as (H' & Hh & J).
  inversion Hh; subst. simpl in J. destruct (teqD_Grp_inv _ _ _ _ J) as (A2 & E & ?).
  inversion E; subst. auto.
Qed.

(* Two types of different head constructor are not equal. *)
Lemma geq_clash : forall D T X, geq_conv_eq D T X -> nmu T -> nmu X -> thead_tag T = thead_tag X.
Proof.
  intros. eapply geq_head_tag; [ eassumption | apply hnf_here; assumption | apply hnf_here; assumption ].
Qed.

Lemma geq_spine_inv : forall D Ts Ts', geq_conv_eq D (spine Ts) (spine Ts') -> Forall2 (geq_conv_eq D) Ts Ts'.
Proof.
  intros D Ts. induction Ts as [|T Ts IH]; intros [|T' Ts'] H; simpl in H.
  - constructor.
  - pose proof (geq_clash _ _ _ H I I) as E. simpl in E. discriminate E.
  - pose proof (geq_clash _ _ _ H I I) as E. simpl in E. discriminate E.
  - apply geq_Arrow_inv in H. destruct H as [H1 H2]. constructor; [ exact H1 | apply IH; exact H2 ].
Qed.

Lemma geq_spine : forall D Ts Ts', Forall2 (geq_conv_eq D) Ts Ts' -> geq_conv_eq D (spine Ts) (spine Ts').
Proof.
  intros D Ts Ts' H. induction H; simpl; [ apply geq_refl | apply geq_arrow; assumption ].
Qed.

(* A value-bearing type has a head. *)
Lemma hnf_geq_head : forall D a b H, geq_conv_eq D a b -> hnf a H ->
  exists H', hnf b H' /\ geq_conv_eq D H H'.
Proof.
  intros D a b H Hab Hh. destruct (geq_hnf_hrel _ _ _ _ Hab Hh) as (H' & Hh' & J).
  exists H'. split; [ exact Hh' | ].
  apply geq_of_hrelG; [ eapply hnf_nmu; exact Hh | eapply hnf_nmu; exact Hh' | exact J ].
Qed.

Lemma geq_Record_inv_q : forall D R R', geq_conv_eq D (typ_Record R) (typ_Record R') ->
  req (nfR D R) (nfR D R').
Proof.
  intros D R R' H. apply geq_sym in H.
  destruct (geq_to_Record _ _ _ H) as (R0 & Hh & Hq).
  inversion Hh; subst. apply req_sym. exact Hq.
Qed.

(* [geq_conv_eq] respects pointwise equal environments. *)
Lemma cteqG_pw : forall D D2 (S : typ -> typ -> Prop), denv_eq D D2 ->
  forall T T', cteqG D S T T' -> cteqG D2 S T T'.
Proof.
  intros D D2 S Hd T T' C. induction C;
    eauto using cg_arrow, cg_trans, cg_sym.
  apply cg_base. eapply teqD_pw; eassumption.
Qed.

Lemma geq_pw : forall D D2 T T', denv_eq D D2 -> geq_conv_eq D T T' -> geq_conv_eq D2 T T'.
Proof.
  intros D D2 T T' Hd H. apply (geq_coind D2 (geq_conv_eq D)); [ | exact H ].
  intros x y Hxy. destruct (geq_step _ _ _ Hxy) as [H1 H2]. split; intros X Hh.
  - destruct (H1 _ Hh) as (Y & ? & ?). exists Y. split; [ assumption | eapply cteqG_pw; eassumption ].
  - destruct (H2 _ Hh) as (Y & ? & ?). exists Y. split; [ assumption | eapply cteqG_pw; eassumption ].
Qed.
