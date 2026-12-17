(* Equi-recursive type equality [ceq] (ADR 0045, decision 5; docs/design/
   equi-recursive-conversion.md).  [teq] has no unrolling equation, so a
   recursive type equals only a recursive type.  [ceq] is the equality in which
   [mu B] equals its unrolling, so two types are [ceq] when they unfold to the
   same tree.

   [ceq] is a greatest fixed point, built without the coinduction machinery:
   [ceq a b] holds when some relation [S] containing the pair is a
   bisimulation.  One round of the game ([step_equi S]) unrolls both sides to a head
   that is not a [mu] ([hnf]) and asks the two heads to agree: [teq] decides
   the base types and the row rearrangements, and the components of an arrow,
   a group or a record field are related by [S].  Rows are compared up to
   [req] with [S] on their entries ([crq]).  A [mu] with no head (its body is
   its own variable) matches only another [mu] with no head.

   Assumption-free (no axioms, no admits). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Subst.
From Stdlib Require Import Lia.

(* ================================================================== *)
(* Definitions                                                          *)
(* ================================================================== *)

Definition nmu (T : typ) : Prop := match T with typ_Mu _ => False | _ => True end.

(* [hnf T H]: [T] unrolls, through its leading [mu]s, to the head [H]. *)
Inductive hnf : typ -> typ -> Prop :=
 | hnf_here : forall T, nmu T -> hnf T T
 | hnf_mu : forall B H, hnf (open_typ 0 (typ_Mu B) B) H -> hnf (typ_Mu B) H.

(* Rows up to [req], with the relation [R] on every entry's types. *)
Inductive crq (R : typ -> typ -> Prop) : row -> row -> Prop :=
 | crq_base : forall R1 R2, req R1 R2 -> crq R R1 R2
 | crq_ext : forall l T T' R1 R2,
     R T T' -> crq R R1 R2 -> crq R (row_Ext l T R1) (row_Ext l T' R2)
 | crq_maybe : forall l P P' T T' R1 R2,
     R P P' -> R T T' -> crq R R1 R2 ->
     crq R (row_Maybe l P T R1) (row_Maybe l P' T' R2)
 | crq_trans : forall R1 R3 R2, crq R R1 R2 -> crq R R2 R3 -> crq R R1 R3
 | crq_sym : forall R2 R1, crq R R1 R2 -> crq R R2 R1.

(* One layer of equality between heads: [teq], or the same head constructor
   with [R] on the components, closed under symmetry and transitivity. *)
Inductive cteq (R : typ -> typ -> Prop) : typ -> typ -> Prop :=
 | cteq_base : forall T T', teq T T' -> cteq R T T'
 | cteq_arrow : forall A B A' B', R A A' -> R B B' ->
     cteq R (typ_Arrow A B) (typ_Arrow A' B')
 | cteq_grp : forall w A A', R A A' -> cteq R (typ_Grp w A) (typ_Grp w A')
 | cteq_rec : forall R1 R2, crq R R1 R2 -> cteq R (typ_Record R1) (typ_Record R2)
 | cteq_trans : forall T1 T3 T2, cteq R T1 T2 -> cteq R T2 T3 -> cteq R T1 T3
 | cteq_sym : forall T2 T1, cteq R T1 T2 -> cteq R T2 T1.

(* One round of the game: every head of either side is matched by a head of
   the other. *)
Definition step_equi (S : typ -> typ -> Prop) (a b : typ) : Prop :=
  (forall H, hnf a H -> exists H', hnf b H' /\ cteq S H H') /\
  (forall H', hnf b H' -> exists H, hnf a H /\ cteq S H H').

Definition ceq (a b : typ) : Prop :=
  exists S, (forall x y, S x y -> step_equi S x y) /\ S a b.

Definition crow (R R' : row) : Prop := crq ceq R R'.

Definition ceqD (D : denv) (T T' : typ) : Prop := ceq (nfT D T) (nfT D T').

(* ================================================================== *)
(* Monotonicity, flipping, and the fixed-point unfolding                *)
(* ================================================================== *)

Lemma crq_mono : forall (S S' : typ -> typ -> Prop),
  (forall x y, S x y -> S' x y) -> forall R R', crq S R R' -> crq S' R R'.
Proof.
  intros S S' H R R' D. induction D; eauto using crq_base, crq_ext, crq_maybe, crq_trans, crq_sym.
Qed.

Lemma cteq_mono : forall (S S' : typ -> typ -> Prop),
  (forall x y, S x y -> S' x y) -> forall T T', cteq S T T' -> cteq S' T T'.
Proof.
  intros S S' H T T' D. induction D;
    eauto using cteq_base, cteq_arrow, cteq_grp, cteq_trans, cteq_sym, crq_mono, cteq_rec.
Qed.

Lemma step_mono : forall (S S' : typ -> typ -> Prop),
  (forall x y, S x y -> S' x y) -> forall a b, step_equi S a b -> step_equi S' a b.
Proof.
  intros S S' H a b [H1 H2]. split; intros X HX.
  - destruct (H1 _ HX) as (Y & ? & ?). exists Y. eauto using cteq_mono.
  - destruct (H2 _ HX) as (Y & ? & ?). exists Y. eauto using cteq_mono.
Qed.

Lemma crq_flip : forall (S : typ -> typ -> Prop) R R', crq S R R' ->
  crq (fun x y => S y x) R' R.
Proof.
  intros S R R' D. induction D;
    eauto using crq_base, req_sym, crq_ext, crq_maybe, crq_trans, crq_sym.
Qed.

Lemma cteq_flip : forall (S : typ -> typ -> Prop) T T', cteq S T T' ->
  cteq (fun x y => S y x) T' T.
Proof.
  intros S T T' D. induction D;
    eauto using cteq_base, teq_sym, cteq_arrow, cteq_grp, cteq_trans, cteq_sym.
  - apply cteq_rec. apply crq_flip. assumption.
Qed.

Lemma ceq_step : forall a b, ceq a b -> step_equi ceq a b.
Proof.
  intros a b (S & Hs & Hab). eapply step_mono; [ | apply Hs; exact Hab ].
  intros x y Hxy. exists S. split; assumption.
Qed.

Lemma ceq_coind : forall S : typ -> typ -> Prop,
  (forall x y, S x y -> step_equi S x y) -> forall a b, S a b -> ceq a b.
Proof. intros S Hs a b H. exists S. split; assumption. Qed.

Lemma ceq_of_step : forall a b, step_equi ceq a b -> ceq a b.
Proof.
  intros a b H. apply (ceq_coind (step_equi ceq)); [ | exact H ].
  intros x y Hxy. eapply step_mono; [ | exact Hxy ]. exact ceq_step.
Qed.

(* ================================================================== *)
(* Heads                                                                *)
(* ================================================================== *)

Lemma hnf_nmu : forall T H, hnf T H -> nmu H.
Proof. intros T H D. induction D; assumption. Qed.

Lemma hnf_det : forall T H, hnf T H -> forall H', hnf T H' -> H = H'.
Proof.
  intros T H D. induction D; intros H' D'.
  - inversion D'; subst; [ reflexivity | contradiction ].
  - inversion D'; subst; [ contradiction | auto ].
Qed.

Lemma hnf_ceq_fold : forall B, ceq (typ_Mu B) (open_typ 0 (typ_Mu B) B).
Proof.
  intros B. apply ceq_of_step. split; intros H D.
  - inversion D; subst; [ contradiction | ]. exists H. split; [ assumption | apply cteq_base, teq_refl ].
  - exists H. split; [ apply hnf_mu; assumption | apply cteq_base, teq_refl ].
Qed.

(* ================================================================== *)
(* Equivalence                                                          *)
(* ================================================================== *)

Lemma ceq_refl : forall T, ceq T T.
Proof.
  intros T. apply (ceq_coind eq); [ | reflexivity ].
  intros x y E. subst y. split; intros H D; exists H; split; [ exact D | apply cteq_base, teq_refl | exact D | apply cteq_base, teq_refl ].
Qed.

Lemma ceq_sym : forall a b, ceq a b -> ceq b a.
Proof.
  intros a b H. apply (ceq_coind (fun x y => ceq y x)); [ | exact H ].
  intros x y Hxy. destruct (ceq_step _ _ Hxy) as [H1 H2]. split; intros X D.
  - destruct (H2 _ D) as (Y & ? & ?). exists Y. split; [ assumption | ].
    apply cteq_flip. assumption.
  - destruct (H1 _ D) as (Y & ? & ?). exists Y. split; [ assumption | ].
    apply cteq_flip. assumption.
Qed.

Lemma ceq_trans : forall a b c, ceq a b -> ceq b c -> ceq a c.
Proof.
  intros a b c Hab Hbc.
  apply (ceq_coind (fun x y => exists z, ceq x z /\ ceq z y)); [ | exists b; split; assumption ].
  intros x y (z & Hxz & Hzy).
  destruct (ceq_step _ _ Hxz) as [A1 A2], (ceq_step _ _ Hzy) as [B1 B2].
  assert (Hin : forall p q, ceq p q -> exists z, ceq p z /\ ceq z q)
    by (intros p q Hpq; exists q; split; [ assumption | apply ceq_refl ]).
  split; intros X D.
  - destruct (A1 _ D) as (Z & DZ & CZ). destruct (B1 _ DZ) as (Y & DY & CY).
    exists Y. split; [ exact DY | ]. eapply cteq_mono; [ exact Hin | ].
    eapply cteq_trans; eassumption.
  - destruct (B2 _ D) as (Z & DZ & CZ). destruct (A2 _ DZ) as (Y & DY & CY).
    exists Y. split; [ exact DY | ]. eapply cteq_mono; [ exact Hin | ].
    eapply cteq_trans; eassumption.
Qed.

Lemma ceq_hnf : forall T H, hnf T H -> ceq T H.
Proof.
  intros T H D. induction D.
  - apply ceq_refl.
  - eapply ceq_trans; [ apply hnf_ceq_fold | assumption ].
Qed.

Lemma ceq_unfold : forall B, ceq (typ_Mu B) (open_typ 0 (typ_Mu B) B).
Proof. exact hnf_ceq_fold. Qed.

Lemma ceq_fold : forall B, ceq (open_typ 0 (typ_Mu B) B) (typ_Mu B).
Proof. intros B. apply ceq_sym, ceq_unfold. Qed.

Lemma ceqD_refl : forall D T, ceqD D T T.
Proof. intros. apply ceq_refl. Qed.

Lemma ceqD_sym : forall D T T', ceqD D T T' -> ceqD D T' T.
Proof. intros. apply ceq_sym. assumption. Qed.

Lemma ceqD_trans : forall D T1 T2 T3, ceqD D T1 T2 -> ceqD D T2 T3 -> ceqD D T1 T3.
Proof. intros. eapply ceq_trans; eassumption. Qed.

(* ================================================================== *)
(* [teq] is inside [ceq]                                                *)
(* ================================================================== *)

Lemma teq_nmu : forall a b, teq a b -> nmu a -> nmu b.
Proof.
  intros a b H Ha. apply teq_thead in H.
  destruct a, b; simpl in *; try discriminate; auto.
Qed.

Lemma teq_Var_inv : forall T1 T2, teq T1 T2 ->
  (forall a, T1 = typ_Var a -> T2 = typ_Var a) /\
  (forall a, T2 = typ_Var a -> T1 = typ_Var a).
Proof.
  induction 1; try (split; intros; discriminate).
  - split; intros; assumption.
  - destruct IHteq1 as [A1 A2], IHteq2 as [B1 B2]. split; eauto.
  - destruct IHteq as [A1 A2]. split; eauto.
Qed.

Lemma teq_Bvar_inv : forall T1 T2, teq T1 T2 ->
  (forall i, T1 = typ_Bvar i -> T2 = typ_Bvar i) /\
  (forall i, T2 = typ_Bvar i -> T1 = typ_Bvar i).
Proof.
  induction 1; try (split; intros; discriminate).
  - split; intros; assumption.
  - destruct IHteq1 as [A1 A2], IHteq2 as [B1 B2]. split; eauto.
  - destruct IHteq as [A1 A2]. split; eauto.
Qed.

Lemma hnf_teq : forall a H, hnf a H -> forall b, teq a b ->
  exists H', hnf b H' /\ teq H H'.
Proof.
  intros a H D. induction D; intros b Hab.
  - exists b. split; [ | assumption ].
    destruct b; try (apply hnf_here; exact I).
    exfalso. destruct T; try contradiction.
    all: apply teq_sym in Hab; destruct (teq_Mu_inv _ _ Hab) as (? & E & _); discriminate E.
  - destruct (teq_Mu_inv _ _ Hab) as (B' & -> & Hb).
    destruct (IHD (open_typ 0 (typ_Mu B') B')) as (H' & D' & Ht).
    + apply teq_unroll. apply teq_mu. exact Hb.
    + exists H'. split; [ apply hnf_mu; exact D' | exact Ht ].
Qed.

Lemma ceq_teq : forall a b, teq a b -> ceq a b.
Proof.
  intros a b H. apply (ceq_coind teq); [ | exact H ].
  intros x y Hxy. split; intros X D.
  - destruct (hnf_teq _ _ D _ Hxy) as (Y & ? & ?). exists Y. split; [ assumption | apply cteq_base; assumption ].
  - destruct (hnf_teq _ _ D _ (teq_sym _ _ Hxy)) as (Y & ? & ?). exists Y.
    split; [ assumption | apply cteq_base, teq_sym; assumption ].
Qed.

Lemma ceqD_teqD : forall D T T', teqD D T T' -> ceqD D T T'.
Proof. intros D T T' H. apply ceq_teq. exact H. Qed.

(* ================================================================== *)
(* Heads agree                                                          *)
(* ================================================================== *)

(* [hrel R X Y]: the two heads are built by the same constructor, with [R]
   on the components. *)
Definition hrel (R : typ -> typ -> Prop) (X Y : typ) : Prop :=
  match X, Y with
  | typ_Int, typ_Int | typ_Float, typ_Float | typ_Bool, typ_Bool
  | typ_Unit, typ_Unit | typ_String, typ_String => True
  | typ_Arrow A B, typ_Arrow A' B' => R A A' /\ R B B'
  | typ_Record R1, typ_Record R2 => crq R R1 R2
  | typ_Var a, typ_Var b => a = b
  | typ_Bvar i, typ_Bvar j => i = j
  | typ_Grp w A, typ_Grp w' A' => w = w' /\ R A A'
  | _, _ => False
  end.

Lemma hrel_nmu : forall R X Y, hrel R X Y -> nmu X /\ nmu Y.
Proof. intros R X Y H. destruct X, Y; simpl in H; try contradiction; split; exact I. Qed.

Lemma hrel_cteq : forall R X Y, hrel R X Y -> cteq R X Y.
Proof.
  intros R X Y H. destruct X, Y; simpl in H; try contradiction;
    try (apply cteq_base; auto; fail).
  - destruct H. apply cteq_arrow; assumption.
  - apply cteq_rec; assumption.
  - subst. apply cteq_base, teq_var.
  - subst. apply cteq_base, teq_bvar.
  - destruct H. subst. apply cteq_grp; assumption.
Qed.

Lemma teq_hrel : forall R, (forall x y, teq x y -> R x y) ->
  forall X Y, teq X Y -> nmu X -> hrel R X Y.
Proof.
  intros R HR X Y H Hn. destruct X; simpl in Hn; try contradiction.
  - rewrite (teq_Int_inv _ H). exact I.
  - rewrite (teq_Float_inv _ H). exact I.
  - rewrite (teq_Bool_inv _ H). exact I.
  - rewrite (teq_Unit_inv _ H). exact I.
  - rewrite (teq_String_inv _ H). exact I.
  - destruct (teq_Arrow_inv _ _ _ H) as (? & ? & -> & ? & ?). simpl. auto.
  - destruct (teq_Record_inv _ _ H) as (? & -> & ?). simpl. apply crq_base. assumption.
  - rewrite ((proj1 (teq_Var_inv _ _ H)) _ eq_refl). reflexivity.
  - rewrite ((proj1 (teq_Bvar_inv _ _ H)) _ eq_refl). reflexivity.
  - destruct (teq_Grp_inv _ _ _ H) as (? & -> & ?). simpl. auto.
Qed.

Lemma hrel_sym : forall R, (forall x y, R x y -> R y x) ->
  forall X Y, hrel R X Y -> hrel R Y X.
Proof.
  intros R HR X Y H. destruct X, Y; simpl in H |- *; try contradiction; auto.
  - destruct H. auto.
  - apply crq_sym. assumption.
  - destruct H. subst. auto.
Qed.

Lemma hrel_trans : forall R, (forall x y z, R x y -> R y z -> R x z) ->
  forall X M Y, hrel R X M -> hrel R M Y -> hrel R X Y.
Proof.
  intros R HR X M Y H1 H2. destruct X, M, Y; simpl in H1, H2 |- *; try contradiction; auto.
  - destruct H1, H2. eauto.
  - eapply crq_trans; eassumption.
  - congruence.
  - congruence.
  - destruct H1, H2. split; [ congruence | eauto ].
Qed.

Lemma cteq_hrel : forall R,
  (forall x y, R x y -> R y x) -> (forall x y z, R x y -> R y z -> R x z) ->
  (forall x y, teq x y -> R x y) ->
  forall X Y, cteq R X Y -> (nmu X <-> nmu Y) /\ (nmu X -> hrel R X Y).
Proof.
  intros R Hs Ht Hq X Y D. induction D.
  - split.
    + split; intros; eapply teq_nmu; [ eassumption | assumption | apply teq_sym; eassumption | assumption ].
    + intros. apply teq_hrel; assumption.
  - split; [ split; intros; exact I | intros _; simpl; auto ].
  - split; [ split; intros; exact I | intros _; simpl; auto ].
  - split; [ split; intros; exact I | intros _; simpl; auto ].
  - destruct IHD1 as [I1 J1], IHD2 as [I2 J2]. split; [ tauto | ].
    intros Hn. eapply hrel_trans; [ exact Ht | apply J1; exact Hn | apply J2; apply I1; exact Hn ].
  - destruct IHD as [I1 J1]. split; [ tauto | ].
    intros Hn. apply hrel_sym; [ exact Hs | apply J1; apply I1; exact Hn ].
Qed.

Lemma ceq_hnf_hrel : forall a b H, ceq a b -> hnf a H ->
  exists H', hnf b H' /\ hrel ceq H H'.
Proof.
  intros a b H Hab D. destruct (ceq_step _ _ Hab) as [H1 _].
  destruct (H1 _ D) as (H' & D' & C). exists H'. split; [ exact D' | ].
  destruct (cteq_hrel ceq ceq_sym ceq_trans ceq_teq _ _ C) as [_ J].
  apply J. eapply hnf_nmu; exact D.
Qed.

(* ---- inversions ---- *)

Lemma ceq_arrow_inv : forall a b A B, ceq a b -> hnf a (typ_Arrow A B) ->
  exists A' B', hnf b (typ_Arrow A' B') /\ ceq A A' /\ ceq B B'.
Proof.
  intros a b A B Hab D. destruct (ceq_hnf_hrel _ _ _ Hab D) as (H' & D' & J).
  destruct H'; simpl in J; try contradiction. destruct J. eauto 6.
Qed.

Lemma ceq_grp_inv : forall a b w A, ceq a b -> hnf a (typ_Grp w A) ->
  exists A', hnf b (typ_Grp w A') /\ ceq A A'.
Proof.
  intros a b w A Hab D. destruct (ceq_hnf_hrel _ _ _ Hab D) as (H' & D' & J).
  destruct H'; simpl in J; try contradiction. destruct J. subst. eauto.
Qed.

Lemma ceq_record_inv : forall a b R, ceq a b -> hnf a (typ_Record R) ->
  exists R', hnf b (typ_Record R') /\ crow R R'.
Proof.
  intros a b R Hab D. destruct (ceq_hnf_hrel _ _ _ Hab D) as (H' & D' & J).
  destruct H'; simpl in J; try contradiction. eauto.
Qed.

Lemma ceq_Arrow_inv : forall A B A' B',
  ceq (typ_Arrow A B) (typ_Arrow A' B') -> ceq A A' /\ ceq B B'.
Proof.
  intros A B A' B' H.
  destruct (ceq_arrow_inv _ _ _ _ H (hnf_here (typ_Arrow A B) I)) as (A2 & B2 & D & ? & ?).
  inversion D; subst; auto.
Qed.

Lemma ceq_Grp_inv : forall w A A', ceq (typ_Grp w A) (typ_Grp w A') -> ceq A A'.
Proof.
  intros w A A' H.
  destruct (ceq_grp_inv _ _ _ _ H (hnf_here (typ_Grp w A) I)) as (A2 & D & ?).
  inversion D; subst; auto.
Qed.

Lemma ceq_Record_inv : forall R R', ceq (typ_Record R) (typ_Record R') -> crow R R'.
Proof.
  intros R R' H.
  destruct (ceq_record_inv _ _ _ H (hnf_here (typ_Record R) I)) as (R2 & D & ?).
  inversion D; subst; auto.
Qed.

(* Equal types unroll to heads built by the same constructor. *)
Lemma ceq_head_tag : forall a b H H', ceq a b -> hnf a H -> hnf b H' ->
  thead_tag H = thead_tag H'.
Proof.
  intros a b H H' Hab D D'. destruct (ceq_hnf_hrel _ _ _ Hab D) as (H2 & D2 & J).
  rewrite (hnf_det _ _ D' _ D2). destruct H, H2; simpl in J |- *; try contradiction; reflexivity.
Qed.

Lemma ceq_arrow_record_head : forall a b A B R,
  ceq a b -> hnf a (typ_Arrow A B) -> hnf b (typ_Record R) -> False.
Proof. intros. eapply ceq_head_tag in H; [ | eassumption | eassumption ]. discriminate H. Qed.

Lemma ceq_arrow_grp_head : forall a b A B w C,
  ceq a b -> hnf a (typ_Arrow A B) -> hnf b (typ_Grp w C) -> False.
Proof. intros. eapply ceq_head_tag in H; [ | eassumption | eassumption ]. discriminate H. Qed.

Lemma ceq_record_grp_head : forall a b R w C,
  ceq a b -> hnf a (typ_Record R) -> hnf b (typ_Grp w C) -> False.
Proof. intros. eapply ceq_head_tag in H; [ | eassumption | eassumption ]. discriminate H. Qed.

Lemma ceq_arrow_base_head : forall a b A B H',
  ceq a b -> hnf a (typ_Arrow A B) -> hnf b H' ->
  (H' = typ_Int \/ H' = typ_Float \/ H' = typ_Bool \/ H' = typ_Unit \/ H' = typ_String
   \/ (exists x, H' = typ_Var x) \/ (exists i, H' = typ_Bvar i)) -> False.
Proof.
  intros a b A B H' Hab D D' Hb. eapply ceq_head_tag in Hab; [ | exact D | exact D' ].
  destruct Hb as [-> | [-> | [-> | [-> | [-> | [[x ->] | [i ->]]]]]]]; discriminate Hab.
Qed.

Lemma ceq_arrow_record : forall A B R, ~ ceq (typ_Arrow A B) (typ_Record R).
Proof. intros A B R H. eapply ceq_arrow_record_head; [ exact H | apply hnf_here; exact I | apply hnf_here; exact I ]. Qed.

Lemma ceq_arrow_grp : forall A B w C, ~ ceq (typ_Arrow A B) (typ_Grp w C).
Proof. intros A B w C H. eapply ceq_arrow_grp_head; [ exact H | apply hnf_here; exact I | apply hnf_here; exact I ]. Qed.

Lemma ceq_record_grp : forall R w C, ~ ceq (typ_Record R) (typ_Grp w C).
Proof. intros R w C H. eapply ceq_record_grp_head; [ exact H | apply hnf_here; exact I | apply hnf_here; exact I ]. Qed.

(* ================================================================== *)
(* Congruence                                                           *)
(* ================================================================== *)

Lemma crow_refl : forall R, crow R R.
Proof. intros R. apply crq_base, req_refl. Qed.

Lemma crow_sym : forall R R', crow R R' -> crow R' R.
Proof. intros. apply crq_sym. assumption. Qed.

Lemma crow_trans : forall R1 R2 R3, crow R1 R2 -> crow R2 R3 -> crow R1 R3.
Proof. intros. eapply crq_trans; eassumption. Qed.

Lemma crow_req : forall R R', req R R' -> crow R R'.
Proof. intros. apply crq_base. assumption. Qed.

Lemma crow_ext : forall l T T' R R', ceq T T' -> crow R R' ->
  crow (row_Ext l T R) (row_Ext l T' R').
Proof. intros. apply crq_ext; assumption. Qed.

Lemma crow_maybe : forall l P P' T T' R R', ceq P P' -> ceq T T' -> crow R R' ->
  crow (row_Maybe l P T R) (row_Maybe l P' T' R').
Proof. intros. apply crq_maybe; assumption. Qed.

Lemma hnf_nmu_eq : forall T H, nmu T -> hnf T H -> H = T.
Proof. intros T H Hn D. inversion D; subst; [ reflexivity | contradiction ]. Qed.

(* A head built from [R]-related parts is [ceq] to its twin. *)
Lemma ceq_of_cteq : forall T T', nmu T -> nmu T' -> cteq ceq T T' -> ceq T T'.
Proof.
  intros T T' Hn Hn' C. apply ceq_of_step. split; intros X D.
  - rewrite (hnf_nmu_eq _ _ Hn D). exists T'. split; [ apply hnf_here; exact Hn' | exact C ].
  - rewrite (hnf_nmu_eq _ _ Hn' D). exists T. split; [ apply hnf_here; exact Hn | exact C ].
Qed.

Lemma ceq_arrow : forall A A' B B', ceq A A' -> ceq B B' ->
  ceq (typ_Arrow A B) (typ_Arrow A' B').
Proof. intros. apply ceq_of_cteq; [ exact I | exact I | apply cteq_arrow; assumption ]. Qed.

Lemma ceq_grp : forall w A A', ceq A A' -> ceq (typ_Grp w A) (typ_Grp w A').
Proof. intros. apply ceq_of_cteq; [ exact I | exact I | apply cteq_grp; assumption ]. Qed.

Lemma ceq_record : forall R R', crow R R' -> ceq (typ_Record R) (typ_Record R').
Proof. intros. apply ceq_of_cteq; [ exact I | exact I | apply cteq_rec; assumption ]. Qed.

(* ================================================================== *)
(* Closure under substitution                                           *)
(* ================================================================== *)

Lemma hnf_ap : forall st sr, lc_sub st sr -> forall C Hc, hnf C Hc ->
  forall X, hnf (ap_typ st sr Hc) X -> hnf (ap_typ st sr C) X.
Proof.
  intros st sr Hl C Hc D. induction D; intros X HX.
  - exact HX.
  - simpl. apply hnf_mu.
    pose proof (ap_open st sr B 0 (typ_Mu B) Hl) as E. simpl in E. rewrite <- E.
    apply IHD. exact HX.
Qed.

Definition Sap (st : tsub) (sr : rsub) (P P' : typ) : Prop :=
  ceq P P' \/ exists C C', ceq C C' /\ P = ap_typ st sr C /\ P' = ap_typ st sr C'.

Lemma Sap_ap : forall st sr C C', ceq C C' -> Sap st sr (ap_typ st sr C) (ap_typ st sr C').
Proof. intros. right. exists C, C'. repeat split; assumption. Qed.

Lemma Sap_flip : forall st sr x y, Sap st sr y x -> Sap st sr x y.
Proof.
  intros st sr x y [H | (C & C' & Hc & -> & ->)].
  - left. apply ceq_sym. assumption.
  - right. exists C', C. repeat split; [ apply ceq_sym; assumption ].
Qed.

Lemma crq_ap : forall st sr R R', crow R R' -> crq (Sap st sr) (ap_row st sr R) (ap_row st sr R').
Proof.
  intros st sr R R' D. induction D; simpl.
  - apply crq_base. apply (proj2 teq_ap_mut). assumption.
  - apply crq_ext; [ apply Sap_ap; assumption | assumption ].
  - apply crq_maybe; [ apply Sap_ap; assumption | apply Sap_ap; assumption | assumption ].
  - eapply crq_trans; eassumption.
  - apply crq_sym. assumption.
Qed.

Lemma hrel_ap : forall st sr X Y, hrel ceq X Y -> (forall a, X <> typ_Var a) ->
  nmu (ap_typ st sr X) /\ nmu (ap_typ st sr Y) /\ hrel (Sap st sr) (ap_typ st sr X) (ap_typ st sr Y).
Proof.
  intros st sr X Y H Hv. destruct X, Y; simpl in H; try contradiction;
    try (simpl; repeat split; exact I).
  - destruct H. exact (conj I (conj I (conj (Sap_ap _ _ _ _ H) (Sap_ap _ _ _ _ H0)))).
  - exact (conj I (conj I (crq_ap _ _ _ _ H))).
  - exfalso. eapply Hv. reflexivity.
  - subst. exact (conj I (conj I eq_refl)).
  - destruct H. subst. exact (conj I (conj I (conj eq_refl (Sap_ap _ _ _ _ H0)))).
Qed.

Lemma ap_hnf_fwd : forall st sr, lc_sub st sr ->
  forall P X, hnf P X -> forall C C', P = ap_typ st sr C -> ceq C C' ->
    exists X', hnf (ap_typ st sr C') X' /\ cteq (Sap st sr) X X'.
Proof.
  intros st sr Hl P X D. induction D as [P Hn | B X D IH]; intros C C' E Hc.
  - assert (HnC : nmu C) by (destruct C; try exact I; subst P; simpl in Hn; contradiction).
    destruct (ceq_hnf_hrel _ _ _ Hc (hnf_here C HnC)) as (Hc' & D' & J).
    assert (Hdec : (exists a, C = typ_Var a) \/ forall a, C <> typ_Var a).
    { destruct C; try (right; discriminate). left. eauto. 
      all: fail. }
    destruct Hdec as [(a & ->) | Hne].
    + destruct Hc' as [ | | | | | | | b | | | ]; simpl in J; try contradiction.
      rewrite <- J in D'.
      exists P. split.
      * eapply hnf_ap; [ exact Hl | exact D' | simpl in E |- *; rewrite <- E; apply hnf_here; exact Hn ].
      * apply cteq_base, teq_refl.
    + destruct (hrel_ap st sr _ _ J Hne) as (N1 & N2 & J2).
      exists (ap_typ st sr Hc'). split.
      * eapply hnf_ap; [ exact Hl | exact D' | apply hnf_here; exact N2 ].
      * subst P. apply hrel_cteq. exact J2.
  - destruct C; try (simpl in E; discriminate E).
    + simpl in E.
      destruct (ceq_hnf_hrel _ _ _ Hc (hnf_here (typ_Var a) I)) as (Hc' & D' & J).
      destruct Hc' as [ | | | | | | | b | | | ]; simpl in J; try contradiction.
      rewrite <- J in D'.
      exists X. split.
      * eapply hnf_ap; [ exact Hl | exact D' | simpl; rewrite <- E; apply hnf_mu; exact D ].
      * apply cteq_base, teq_refl.
    + simpl in E. injection E as E. subst B.
      destruct (IH (open_typ 0 (typ_Mu C) C) C') as (X' & DX & CX).
      * rewrite (ap_open st sr C 0 (typ_Mu C) Hl). reflexivity.
      * eapply ceq_trans; [ apply ceq_fold | exact Hc ].
      * exists X'. split; assumption.
Qed.

Lemma ap_step : forall st sr, lc_sub st sr -> forall P P', Sap st sr P P' -> step_equi (Sap st sr) P P'.
Proof.
  intros st sr Hl P P' [H | (C & C' & Hc & -> & ->)].
  - eapply step_mono; [ | apply ceq_step; exact H ]. intros x y Hxy. left. exact Hxy.
  - split; intros X D.
    + eapply ap_hnf_fwd; [ exact Hl | exact D | reflexivity | exact Hc ].
    + destruct (ap_hnf_fwd st sr Hl _ _ D C' C eq_refl (ceq_sym _ _ Hc)) as (X' & DX & CX).
      exists X'. split; [ exact DX | ].
      eapply cteq_mono; [ | apply cteq_flip; exact CX ]. intros x y Hxy. apply Sap_flip. exact Hxy.
Qed.

Lemma ceq_ap : forall st sr, lc_sub st sr -> forall T T', ceq T T' ->
  ceq (ap_typ st sr T) (ap_typ st sr T').
Proof.
  intros st sr Hl T T' H. apply (ceq_coind (Sap st sr)); [ apply ap_step; exact Hl | ].
  apply Sap_ap. exact H.
Qed.

Lemma crow_ap : forall st sr, lc_sub st sr -> forall R R', crow R R' ->
  crow (ap_row st sr R) (ap_row st sr R').
Proof.
  intros st sr Hl R R' D. induction D; simpl.
  - apply crq_base. apply (proj2 teq_ap_mut). assumption.
  - apply crq_ext; [ apply ceq_ap; assumption | assumption ].
  - apply crq_maybe; [ apply ceq_ap; assumption | apply ceq_ap; assumption | assumption ].
  - eapply crq_trans; eassumption.
  - apply crq_sym. assumption.
Qed.

(* ================================================================== *)
(* Unrolling and the normal form                                        *)
(* ================================================================== *)

(* A [mu] whose body is neither a [mu] nor an index has a head: the body's. *)
Lemma hnf_mu_body : forall B, nmu B -> (forall n, B <> typ_Bvar n) ->
  hnf (typ_Mu B) (open_typ 0 (typ_Mu B) B).
Proof.
  intros B Hn Hb. apply hnf_mu, hnf_here.
  destruct B; simpl; try exact I; try contradiction. exfalso. eapply Hb. reflexivity.
Qed.

Lemma ceq_unroll_iff : forall B B',
  ceq (typ_Mu B) (typ_Mu B') <->
  ceq (open_typ 0 (typ_Mu B) B) (open_typ 0 (typ_Mu B') B').
Proof.
  intros B B'. split; intros H.
  - eapply ceq_trans; [ apply ceq_fold | ].
    eapply ceq_trans; [ exact H | apply ceq_unfold ].
  - eapply ceq_trans; [ apply ceq_unfold | ].
    eapply ceq_trans; [ exact H | apply ceq_fold ].
Qed.

Lemma ceqD_Arrow_inv : forall D A B A' B',
  ceqD D (typ_Arrow A B) (typ_Arrow A' B') -> ceqD D A A' /\ ceqD D B B'.
Proof. intros D A B A' B' H. exact (ceq_Arrow_inv _ _ _ _ H). Qed.

Lemma ceqD_Grp_inv : forall D w A A',
  ceqD D (typ_Grp w A) (typ_Grp w A') -> ceqD D A A'.
Proof. intros D w A A' H. exact (ceq_Grp_inv _ _ _ H). Qed.

Lemma ceqD_Record_inv : forall D R R',
  ceqD D (typ_Record R) (typ_Record R') -> crow (nfR D R) (nfR D R').
Proof. intros D R R' H. exact (ceq_Record_inv _ _ H). Qed.

(* ================================================================== *)
(* Examples                                                             *)
(* ================================================================== *)

(* The fold-free counterexample's body: [mu] of a type with no index is equal
   to its body. *)
Example ceq_mu_vacuous : ceq (typ_Mu (typ_Arrow typ_Int typ_Int)) (typ_Arrow typ_Int typ_Int).
Proof. exact (ceq_unfold (typ_Arrow typ_Int typ_Int)). Qed.

(* Two recursive types with different bodies that unfold to the same tree:
   [mu a. Int -> a] and [mu b. Int -> Int -> b].  [unroll_eq] with a bounded
   budget cannot relate them. *)
Section Streams.
  Let T1 := typ_Mu (typ_Arrow typ_Int (typ_Bvar 0)).
  Let T2 := typ_Mu (typ_Arrow typ_Int (typ_Arrow typ_Int (typ_Bvar 0))).

  Let S (x y : typ) : Prop :=
    (x = T1 /\ y = T2) \/ (x = T1 /\ y = typ_Arrow typ_Int T2) \/ ceq x y.

  Lemma hnf_T1 : forall X, hnf T1 X -> X = typ_Arrow typ_Int T1.
  Proof.
    intros X D. inversion D as [T0 Hn | B0 X0 D2]; subst; [ contradiction | ].
    inversion D2 as [T0 Hn | ]; subst. reflexivity.
  Qed.

  Lemma hnf_T2 : forall X, hnf T2 X -> X = typ_Arrow typ_Int (typ_Arrow typ_Int T2).
  Proof.
    intros X D. inversion D as [T0 Hn | B0 X0 D2]; subst; [ contradiction | ].
    inversion D2 as [T0 Hn | ]; subst. reflexivity.
  Qed.

  Lemma hnf_T1_here : hnf T1 (typ_Arrow typ_Int T1).
  Proof. apply hnf_mu, hnf_here. exact I. Qed.

  Lemma hnf_T2_here : hnf T2 (typ_Arrow typ_Int (typ_Arrow typ_Int T2)).
  Proof. apply hnf_mu, hnf_here. exact I. Qed.

  Lemma ceq_streams : ceq T1 T2.
  Proof.
    apply (ceq_coind S); [ | left; split; reflexivity ].
    assert (Hr : forall T, S T T) by (intros; right; right; apply ceq_refl).
    intros x y [[-> ->] | [[-> ->] | Hc]].
    - split; intros X D.
      + rewrite (hnf_T1 _ D). exists (typ_Arrow typ_Int (typ_Arrow typ_Int T2)).
        split; [ exact hnf_T2_here | ].
        apply cteq_arrow; [ apply Hr | right; left; split; reflexivity ].
      + rewrite (hnf_T2 _ D). exists (typ_Arrow typ_Int T1).
        split; [ exact hnf_T1_here | ].
        apply cteq_arrow; [ apply Hr | right; left; split; reflexivity ].
    - split; intros X D.
      + rewrite (hnf_T1 _ D). exists (typ_Arrow typ_Int T2).
        split; [ apply hnf_here; exact I | ].
        apply cteq_arrow; [ apply Hr | left; split; reflexivity ].
      + rewrite (hnf_nmu_eq (typ_Arrow typ_Int T2) _ I D). exists (typ_Arrow typ_Int T1).
        split; [ exact hnf_T1_here | ].
        apply cteq_arrow; [ apply Hr | left; split; reflexivity ].
    - eapply step_mono; [ | apply ceq_step; exact Hc ].
      intros p q Hpq. right. right. exact Hpq.
  Qed.
End Streams.

Example ceq_arrow_not_int : forall A B, ~ ceq (typ_Arrow A B) typ_Int.
Proof.
  intros A B H. eapply ceq_arrow_base_head;
    [ exact H | apply hnf_here; exact I | apply hnf_here; exact I | left; reflexivity ].
Qed.
