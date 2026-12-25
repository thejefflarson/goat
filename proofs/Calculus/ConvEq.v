(* The conversion of [typing_eq] (ADR 0045, decision 5; docs/design/
   equi-recursive-conversion.md): [geq_conv_eq D], the equality in which a
   recursive type equals its unrolling everywhere.  Two types are equal when
   writing both out forever gives the same tree, rows being read at the kinds
   [D].

   It is a greatest fixed point, built without the coinduction machinery:
   [geq_conv_eq D a b] holds when some relation [S] containing the pair is a
   bisimulation.  One round ([stepG D S]) unrolls both sides to a head that is
   not a [mu] ([hnf]) and asks for the same constructor with [S] on the
   components ([hrel]).  Rows are compared label by label ([rrel]), which
   allows the rearrangements of [req] and drops the absent entries the normal
   form [nfR D] drops.  A [mu] with no head ([mu a. a]) equals only another
   one.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.RowNormalForm.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

(* ================================================================== *)
(* Definitions                                                          *)
(* ================================================================== *)

Definition nmu (T : typ) : Prop := match T with typ_Mu _ => False | _ => True end.

(* [hnf T H]: [T] unrolls, through its leading [mu]s, to the head [H]. *)
Inductive hnf : typ -> typ -> Prop :=
 | hnf_here : forall T, nmu T -> hnf T T
 | hnf_mu : forall B H, hnf (open_typ 0 (typ_Mu B) B) H -> hnf (typ_Mu B) H.

(* An entry of a row is a presence and a field type. *)
Definition absent (e : typ * typ) : Prop := hnf (fst e) typ_Bool.

(* The entries of one label, in order.  In a [closed] list, one whose row tail
   has no such label, the absent entries at the end are no fields. *)
Inductive erel (R : typ -> typ -> Prop) (closed : bool)
  : list (typ * typ) -> list (typ * typ) -> Prop :=
 | er_end : forall es es',
     Forall absent es -> Forall absent es' -> (closed = false -> es = [] /\ es' = []) ->
     erel R closed es es'
 | er_cons : forall P T P' T' es es',
     R P P' -> hnf P typ_Bool /\ hnf P' typ_Bool \/ R T T' ->
     erel R closed es es' -> erel R closed ((P, T) :: es) ((P', T') :: es').

Inductive rrel (D : denv) (R : typ -> typ -> Prop) (R1 R2 : row) : Prop :=
 | rr_intro :
     rtail R1 = rtail R2 ->
     (forall l, erel R (rlacksD D l (rtail R1)) (raw l R1) (raw l R2)) ->
     rrel D R R1 R2.

(* The two heads are built by the same constructor, with [R] on the components. *)
Inductive hrel (D : denv) (R : typ -> typ -> Prop) : typ -> typ -> Prop :=
 | same_int : hrel D R typ_Int typ_Int
 | same_float : hrel D R typ_Float typ_Float
 | same_bool : hrel D R typ_Bool typ_Bool
 | same_unit : hrel D R typ_Unit typ_Unit
 | same_string : hrel D R typ_String typ_String
 | same_var : forall a, hrel D R (typ_Var a) (typ_Var a)
 | same_bvar : forall i, hrel D R (typ_Bvar i) (typ_Bvar i)
 | same_arrow : forall A B A' B', R A A' -> R B B' ->
     hrel D R (typ_Arrow A B) (typ_Arrow A' B')
 | same_grp : forall w A A', R A A' -> hrel D R (typ_Grp w A) (typ_Grp w A')
 | same_record : forall Rw Rw', rrel D R Rw Rw' ->
     hrel D R (typ_Record Rw) (typ_Record Rw').

Definition stepG (D : denv) (S : typ -> typ -> Prop) (a b : typ) : Prop :=
  (forall H, hnf a H -> exists H', hnf b H' /\ hrel D S H H') /\
  (forall H', hnf b H' -> exists H, hnf a H /\ hrel D S H H').

Definition geq_conv_eq (D : denv) (a b : typ) : Prop :=
  exists S, (forall x y, S x y -> stepG D S x y) /\ S a b.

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

Lemma hnf_nmu_eq : forall T H, nmu T -> hnf T H -> H = T.
Proof. intros T H Hn D. inversion D; subst; [ reflexivity | contradiction ]. Qed.

Lemma hrel_nmu : forall D R X Y, hrel D R X Y -> nmu X /\ nmu Y.
Proof. intros D R X Y H. destruct H; split; exact I. Qed.

Lemma hrel_tag : forall D R X Y, hrel D R X Y -> thead_tag X = thead_tag Y.
Proof. intros D R X Y H. destruct H; reflexivity. Qed.

(* ================================================================== *)
(* The layers as relation transformers                                  *)
(* ================================================================== *)

(* [R] relates an absent presence only to an absent presence. *)
Definition keeps_absent (R : typ -> typ -> Prop) : Prop :=
  forall P P', R P P' -> (hnf P typ_Bool <-> hnf P' typ_Bool).

Lemma erel_mono : forall (R R' : typ -> typ -> Prop) c es es',
  (forall x y, R x y -> R' x y) -> erel R c es es' -> erel R' c es es'.
Proof.
  intros R R' c es es' H He. induction He.
  - apply er_end; assumption.
  - apply er_cons; [ auto | intuition | assumption ].
Qed.

Lemma rrel_mono : forall D (R R' : typ -> typ -> Prop) R1 R2,
  (forall x y, R x y -> R' x y) -> rrel D R R1 R2 -> rrel D R' R1 R2.
Proof.
  intros D R R' R1 R2 H [Ht He]. apply rr_intro; [ exact Ht | ].
  intros l. eapply erel_mono; [ exact H | apply He ].
Qed.

Lemma hrel_mono : forall D (R R' : typ -> typ -> Prop) X Y,
  (forall x y, R x y -> R' x y) -> hrel D R X Y -> hrel D R' X Y.
Proof.
  intros D R R' X Y H Hh. destruct Hh; constructor; eauto using rrel_mono.
Qed.

Lemma stepG_mono : forall D (S S' : typ -> typ -> Prop),
  (forall x y, S x y -> S' x y) -> forall a b, stepG D S a b -> stepG D S' a b.
Proof.
  intros D S S' H a b [H1 H2]. split; intros X HX.
  - destruct (H1 _ HX) as (Y & ? & ?). exists Y. eauto using hrel_mono.
  - destruct (H2 _ HX) as (Y & ? & ?). exists Y. eauto using hrel_mono.
Qed.

Lemma erel_absent : forall R c es es', keeps_absent R -> erel R c es es' ->
  (Forall absent es <-> Forall absent es').
Proof.
  intros R c es es' Hk He. induction He as [ es es' Ha Ha' _ | P T P' T' es es' HP _ _ IH ].
  - tauto.
  - pose proof (Hk _ _ HP) as E. unfold absent in *.
    split; intros H; inversion H; subst; constructor; simpl in *; tauto.
Qed.

Lemma erel_refl : forall (R : typ -> typ -> Prop) c es,
  (forall x, R x x) -> erel R c es es.
Proof.
  intros R c es H. induction es as [ | [P T] es IH ].
  - apply er_end; [ constructor | constructor | auto ].
  - apply er_cons; auto.
Qed.

Lemma erel_flip : forall (R : typ -> typ -> Prop) c es es',
  erel R c es es' -> erel (fun x y => R y x) c es' es.
Proof.
  intros R c es es' He. induction He.
  - apply er_end; [ assumption | assumption | intuition ].
  - apply er_cons; [ assumption | intuition | assumption ].
Qed.

Lemma erel_trans : forall (R1 R2 R3 : typ -> typ -> Prop) c es es' es'',
  keeps_absent R1 -> keeps_absent R2 -> (forall x y z, R1 x y -> R2 y z -> R3 x z) ->
  erel R1 c es es' -> erel R2 c es' es'' -> erel R3 c es es''.
Proof.
  intros R1 R2 R3 c es es' es'' K1 K2 Hc H1. revert es''.
  induction H1 as [ es es' Ha Ha' Ho | P T P' T' es es' HP HT H1 IH ]; intros es'' H2.
  - apply er_end; [ exact Ha | exact (proj1 (erel_absent _ _ _ _ K2 H2) Ha') | ].
    intros Hf. destruct (Ho Hf) as [E E']. split; [ exact E | ]. subst es'.
    inversion H2 as [ u v _ _ Hn | ]; subst. exact (proj2 (Hn eq_refl)).
  - inversion H2 as [ a b Hb Hb' Hn | P0 T0 P'' T'' a es0 HP' HT' Hr ]; subst.
    + assert (Ha : Forall absent ((P, T) :: es)).
      { assert (Hm : erel R1 c ((P, T) :: es) ((P', T') :: es')) by (apply er_cons; assumption).
        exact (proj2 (erel_absent _ _ _ _ K1 Hm) Hb). }
      apply er_end; [ exact Ha | exact Hb' | ].
      intros Hf. destruct (Hn Hf) as [E _]. discriminate E.
    + apply er_cons; [ eapply Hc; eassumption | | apply IH; exact Hr ].
      pose proof (K1 _ _ HP). pose proof (K2 _ _ HP').
      destruct HT as [[? ?] | HT]; destruct HT' as [[? ?] | HT']; try (left; tauto).
      right. eapply Hc; eassumption.
Qed.

Lemma rrel_refl : forall D (R : typ -> typ -> Prop) Rw,
  (forall x, R x x) -> rrel D R Rw Rw.
Proof. intros. apply rr_intro; [ reflexivity | intros; apply erel_refl; assumption ]. Qed.

Lemma rrel_flip : forall D (R : typ -> typ -> Prop) R1 R2,
  rrel D R R1 R2 -> rrel D (fun x y => R y x) R2 R1.
Proof.
  intros D R R1 R2 [Ht He]. apply rr_intro; [ symmetry; exact Ht | ].
  intros l. rewrite <- Ht. apply erel_flip. apply He.
Qed.

Lemma rrel_trans : forall D (R1 R2 R3 : typ -> typ -> Prop) A B C,
  keeps_absent R1 -> keeps_absent R2 -> (forall x y z, R1 x y -> R2 y z -> R3 x z) ->
  rrel D R1 A B -> rrel D R2 B C -> rrel D R3 A C.
Proof.
  intros D R1 R2 R3 A B C K1 K2 Hc [T1 E1] [T2 E2]. apply rr_intro; [ congruence | ].
  intros l. eapply erel_trans; [ exact K1 | exact K2 | exact Hc | apply E1 | rewrite T1; apply E2 ].
Qed.

Lemma hrel_refl : forall D (R : typ -> typ -> Prop) X,
  (forall x, R x x) -> nmu X -> hrel D R X X.
Proof.
  intros D R X H Hn. destruct X; simpl in Hn; try contradiction;
    constructor; auto using rrel_refl.
Qed.

Lemma hrel_flip : forall D (R : typ -> typ -> Prop) X Y,
  hrel D R X Y -> hrel D (fun x y => R y x) Y X.
Proof.
  intros D R X Y H. destruct H; constructor; auto using rrel_flip.
Qed.

Lemma hrel_trans : forall D (R1 R2 R3 : typ -> typ -> Prop) X M Y,
  keeps_absent R1 -> keeps_absent R2 -> (forall x y z, R1 x y -> R2 y z -> R3 x z) ->
  hrel D R1 X M -> hrel D R2 M Y -> hrel D R3 X Y.
Proof.
  intros D R1 R2 R3 X M Y K1 K2 Hc H1 H2.
  destruct H1; inversion H2; subst; constructor; eauto using rrel_trans.
Qed.

(* Pairs whose heads match, whatever their components, are absent together. *)
Lemma step_keeps_absent : forall D (S R : typ -> typ -> Prop),
  (forall x y, S x y -> stepG D R x y) -> keeps_absent S.
Proof.
  intros D S R Hs P P' H. destruct (Hs _ _ H) as [H1 H2]. split; intros Hh.
  - destruct (H1 _ Hh) as (Y & HY & J). inversion J; subst. exact HY.
  - destruct (H2 _ Hh) as (X & HX & J). inversion J; subst. exact HX.
Qed.

(* ================================================================== *)
(* The fixed point                                                      *)
(* ================================================================== *)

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

Lemma geq_keeps_absent : forall D, keeps_absent (geq_conv_eq D).
Proof. intros D. eapply step_keeps_absent. apply geq_step. Qed.

(* ================================================================== *)
(* Equivalence, and unrolling                                           *)
(* ================================================================== *)

Lemma geq_refl : forall D T, geq_conv_eq D T T.
Proof.
  intros D T. apply (geq_coind D eq); [ | reflexivity ].
  intros x y E. subst y. split; intros H Hh; exists H; (split; [ exact Hh | ]);
    (apply hrel_refl; [ reflexivity | eapply hnf_nmu; exact Hh ]).
Qed.

Lemma geq_sym : forall D a b, geq_conv_eq D a b -> geq_conv_eq D b a.
Proof.
  intros D a b H. apply (geq_coind D (fun x y => geq_conv_eq D y x)); [ | exact H ].
  intros x y Hxy. destruct (geq_step _ _ _ Hxy) as [H1 H2]. split; intros X Hh.
  - destruct (H2 _ Hh) as (Y & ? & J). exists Y. split; [ assumption | ].
    exact (hrel_flip _ _ _ _ J).
  - destruct (H1 _ Hh) as (Y & ? & J). exists Y. split; [ assumption | ].
    exact (hrel_flip _ _ _ _ J).
Qed.

Lemma geq_trans : forall D a b c, geq_conv_eq D a b -> geq_conv_eq D b c -> geq_conv_eq D a c.
Proof.
  intros D a b c Hab Hbc.
  apply (geq_coind D (fun x y => exists z, geq_conv_eq D x z /\ geq_conv_eq D z y));
    [ | exists b; split; assumption ].
  intros x y (z & Hxz & Hzy).
  destruct (geq_step _ _ _ Hxz) as [A1 A2], (geq_step _ _ _ Hzy) as [B1 B2].
  assert (Hj : forall X Z Y, hrel D (geq_conv_eq D) X Z -> hrel D (geq_conv_eq D) Z Y ->
            hrel D (fun p q => exists z, geq_conv_eq D p z /\ geq_conv_eq D z q) X Y).
  { intros X Z Y. apply hrel_trans; try apply geq_keeps_absent. intros; eauto. }
  split; intros X Hh.
  - destruct (A1 _ Hh) as (Z & DZ & CZ). destruct (B1 _ DZ) as (Y & DY & CY).
    exists Y. eauto.
  - destruct (B2 _ Hh) as (Z & DZ & CZ). destruct (A2 _ DZ) as (Y & DY & CY).
    exists Y. eauto.
Qed.

Lemma geq_unfold : forall D B, geq_conv_eq D (typ_Mu B) (open_typ 0 (typ_Mu B) B).
Proof.
  intros D B. apply geq_of_step. split; intros H Hh.
  - inversion Hh; subst; [ contradiction | ]. exists H. split; [ assumption | ].
    apply hrel_refl; [ apply geq_refl | eapply hnf_nmu; eassumption ].
  - exists H. split; [ apply hnf_mu; assumption | ].
    apply hrel_refl; [ apply geq_refl | eapply hnf_nmu; eassumption ].
Qed.

Lemma geq_fold : forall D B, geq_conv_eq D (open_typ 0 (typ_Mu B) B) (typ_Mu B).
Proof. intros. apply geq_sym, geq_unfold. Qed.

Lemma geq_hnf : forall D T H, hnf T H -> geq_conv_eq D T H.
Proof.
  intros D T H Hh. induction Hh.
  - apply geq_refl.
  - eapply geq_trans; [ apply geq_unfold | assumption ].
Qed.

(* A relation whose pairs expand into itself, joined by [geq_conv_eq] and
   transitivity, is inside [geq_conv_eq]. *)
Inductive gclo (D : denv) (S : typ -> typ -> Prop) : typ -> typ -> Prop :=
 | gc_geq : forall x y, geq_conv_eq D x y -> gclo D S x y
 | gc_base : forall x y, S x y -> gclo D S x y
 | gc_trans : forall x y z, gclo D S x y -> gclo D S y z -> gclo D S x z.

Lemma gclo_keeps_absent : forall D (S : typ -> typ -> Prop),
  keeps_absent S -> keeps_absent (gclo D S).
Proof.
  intros D S K x y C. induction C as [ x y G | x y B | x y z _ IH1 _ IH2 ].
  - apply (geq_keeps_absent D). exact G.
  - apply K. exact B.
  - tauto.
Qed.

Lemma geq_upto : forall D (S : typ -> typ -> Prop),
  (forall x y, S x y -> stepG D (gclo D S) x y) ->
  forall a b, S a b -> geq_conv_eq D a b.
Proof.
  intros D S Hs a b H.
  assert (K : keeps_absent (gclo D S)) by (apply gclo_keeps_absent; eapply step_keeps_absent; exact Hs).
  apply (geq_coind D (gclo D S)); [ | apply gc_base; exact H ].
  clear a b H. intros x y C. induction C as [ x y G | x y B | x y z _ [A1 A2] _ [B1 B2] ].
  - eapply stepG_mono; [ intros; apply gc_geq; eassumption | apply geq_step; exact G ].
  - apply Hs. exact B.
  - assert (Hj : forall X M Y, hrel D (gclo D S) X M -> hrel D (gclo D S) M Y ->
              hrel D (gclo D S) X Y).
    { intros X M Y. apply hrel_trans; try exact K. intros; eapply gc_trans; eassumption. }
    split; intros X Hh.
    + destruct (A1 _ Hh) as (M & HM & J). destruct (B1 _ HM) as (Y & HY & J'). eauto.
    + destruct (B2 _ Hh) as (M & HM & J). destruct (A2 _ HM) as (W & HW & J'). eauto.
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

Lemma teqD_keeps_absent : forall D, keeps_absent (teqD D).
Proof.
  intros D.
  assert (K : forall P Q, teqD D P Q -> hnf P typ_Bool -> hnf Q typ_Bool).
  { intros P Q H Hh. destruct (hnf_teqD _ _ Hh _ _ H) as (Y & HY & HT).
    rewrite (teqD_Bool_inv _ _ HT) in HY. exact HY. }
  intros P Q H. split; apply K; [ exact H | apply teqD_sym; exact H ].
Qed.

Lemma erel_dropped : forall (S : typ -> typ -> Prop) es,
  (forall x, S x x) -> keeps_absent S -> erel S true es (dropT es).
Proof.
  intros S es Hr Hk. induction es as [ | [P T] es IH ].
  - apply erel_refl. exact Hr.
  - cbn [dropT]. unfold cons_d at 1. destruct (dropT es) as [ | e l ].
    + cbn [fst]. destruct (is_abs P) eqn:E.
      * destruct P; try discriminate E.
        apply er_end; [ | constructor | intros Hf; discriminate Hf ].
        constructor; [ apply hnf_here; exact I | ].
        exact (proj2 (erel_absent _ _ _ _ Hk IH) (Forall_nil _)).
      * apply er_cons; auto.
    + apply er_cons; auto.
Qed.

Lemma erel_ent_eq : forall (S : typ -> typ -> Prop) c es es',
  (forall x y, teq x y -> S x y) -> Forall2 ent_eq es es' -> erel S c es es'.
Proof.
  intros S c es es' Hs H. induction H as [ | [P T] [P' T'] es es' [HP HT] _ IH ].
  - apply er_end; [ constructor | constructor | auto ].
  - apply er_cons; [ apply Hs; exact HP | | exact IH ]. simpl in HT, HP.
    destruct HT as [Ha | HT]; [ left | right; apply Hs; exact HT ].
    destruct P; try discriminate Ha.
    rewrite (teq_Bool_inv _ HP). split; apply hnf_here; exact I.
Qed.

Lemma rrel_req : forall D R1 R2, req R1 R2 -> rrel D (teqD D) R1 R2.
Proof.
  intros D R1 R2 H. destruct (req_nf _ _ H) as [Ht He].
  assert (Hr : forall x, teqD D x x) by (intros; apply teqD_refl).
  assert (Hd : forall l R, erel (teqD D) (rlacksD D l (rtail R)) (raw l R) (ents l R)).
  { intros l R. unfold ents, ents_t.
    destruct (rtail R) eqn:E; try (apply erel_refl; exact Hr).
    apply erel_dropped; [ exact Hr | apply teqD_keeps_absent ]. }
  assert (Hc : forall x y z, teqD D x y -> teqD D y z -> teqD D x z)
    by (intros; eapply teqD_trans; eassumption).
  apply rr_intro; [ exact Ht | ]. intros l.
  eapply erel_trans with (R2 := teqD D); try apply teqD_keeps_absent; [ exact Hc | apply Hd | ].
  eapply erel_trans with (R2 := teqD D); try apply teqD_keeps_absent; [ exact Hc | | ].
  - apply erel_ent_eq; [ intros; apply teq_teqD; assumption | apply He ].
  - rewrite Ht. eapply erel_mono; [ | apply erel_flip; apply Hd ].
    intros x y Hxy. apply teqD_sym. exact Hxy.
Qed.

Lemma rlacksD_raw : forall D l R, rlacksD D l R = true ->
  Forall absent (raw l R) /\ rlacksD D l (rtail R) = true.
Proof.
  intros D l R. induction R as [ | r | l0 T R IH | l0 P T R IH ]; simpl; intros H.
  - split; [ constructor | reflexivity ].
  - split; [ constructor | exact H ].
  - apply Bool.andb_true_iff in H as [Hn H]. destruct (Nat.eqb l l0); [ discriminate Hn | auto ].
  - destruct (Nat.eqb l l0); [ | auto ].
    apply Bool.andb_true_iff in H as [Ha H]. destruct (IH H) as [IH1 IH2].
    destruct P; try discriminate Ha.
    split; [ constructor; [ apply hnf_here; exact I | exact IH1 ] | exact IH2 ].
Qed.

Lemma rtail_nfR : forall D R, rtail (nfR D R) = rtail R.
Proof.
  intros D R. induction R as [ | r | l T R IH | l P T R IH ]; try reflexivity.
  - exact IH.
  - rewrite nfR_maybe. destruct (is_abs P && rlacksD D l (nfR D R)); exact IH.
Qed.

Lemma teqD_nfT : forall D T, teqD D T (nfT D T).
Proof.
  intros D T. unfold teqD. rewrite (proj1 (nf_idem_mut D) T). apply teq_refl.
Qed.

(* The normal form drops only entries [rrel] drops. *)
Lemma rrel_nfR : forall D R, rrel D (teqD D) R (nfR D R).
Proof.
  intros D R. induction R as [ | r | l0 T R IH | l0 P T R IH ].
  - apply rrel_refl. intros; apply teqD_refl.
  - apply rrel_refl. intros; apply teqD_refl.
  - destruct IH as [Ht He]. apply rr_intro; [ symmetry; apply rtail_nfR | ].
    intros l. rewrite nfR_ext. cbn [raw rtail]. destruct (Nat.eqb l l0); [ | apply He ].
    apply er_cons; [ apply teqD_refl | right; apply teqD_nfT | apply He ].
  - destruct IH as [Ht He]. apply rr_intro; [ symmetry; apply rtail_nfR | ].
    intros l. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l0 (nfR D R)) eqn:E.
    + apply Bool.andb_true_iff in E as [Ha Hl]. cbn [raw rtail].
      destruct (Nat.eqb l l0) eqn:El; [ | apply He ].
      apply Nat.eqb_eq in El. subst l0. destruct P; try discriminate Ha.
      destruct (rlacksD_raw _ _ _ Hl) as [Hab Hc]. rewrite rtail_nfR in Hc.
      assert (Ha1 : Forall absent (raw l R))
        by exact (proj2 (erel_absent _ _ _ _ (teqD_keeps_absent D) (He l)) Hab).
      apply er_end; [ constructor; [ apply hnf_here; exact I | exact Ha1 ] | exact Hab | ].
      intros Hf. congruence.
    + cbn [raw rtail]. destruct (Nat.eqb l l0); [ | apply He ].
      apply er_cons; [ apply teqD_nfT | right; apply teqD_nfT | apply He ].
Qed.

Lemma rrel_reqD : forall D R R', req (nfR D R) (nfR D R') -> rrel D (teqD D) R R'.
Proof.
  intros D R R' H.
  assert (Hc : forall x y z, teqD D x y -> teqD D y z -> teqD D x z)
    by (intros; eapply teqD_trans; eassumption).
  eapply rrel_trans with (R2 := teqD D); try apply teqD_keeps_absent; [ exact Hc | apply rrel_nfR | ].
  eapply rrel_trans with (R2 := teqD D); try apply teqD_keeps_absent;
    [ exact Hc | apply rrel_req; exact H | ].
  eapply rrel_mono; [ | apply rrel_flip; apply rrel_nfR ].
  intros x y Hxy. apply teqD_sym. exact Hxy.
Qed.

(* [teq] keeps a variable and an index. *)
Lemma teq_leaf : forall T1 T2, teq T1 T2 ->
  (forall a, T1 = typ_Var a <-> T2 = typ_Var a) /\
  (forall i, T1 = typ_Bvar i <-> T2 = typ_Bvar i).
Proof.
  induction 1; try (split; intros; split; intros E; discriminate E).
  - split; intros; reflexivity.
  - split; intros; reflexivity.
  - destruct IHteq1 as [A1 A2], IHteq2 as [B1 B2].
    split; intros x; [ rewrite (A1 x) | rewrite (A2 x) ]; auto.
  - destruct IHteq as [A1 A2]. split; intros x; symmetry; auto.
Qed.

Lemma teqD_Var_inv' : forall D a T, teqD D (typ_Var a) T -> T = typ_Var a.
Proof.
  intros D a T H. unfold teqD in H. cbn [nfT] in H.
  pose proof (proj1 (proj1 (teq_leaf _ _ H) a) eq_refl) as E.
  destruct T; cbn [nfT] in E; try discriminate E. exact E.
Qed.

Lemma teqD_Bvar_inv : forall D i T, teqD D (typ_Bvar i) T -> T = typ_Bvar i.
Proof.
  intros D i T H. unfold teqD in H. cbn [nfT] in H.
  pose proof (proj1 (proj2 (teq_leaf _ _ H) i) eq_refl) as E.
  destruct T; cbn [nfT] in E; try discriminate E. exact E.
Qed.

Lemma teqD_hrel : forall D X Y, teqD D X Y -> nmu X -> hrel D (teqD D) X Y.
Proof.
  intros D X Y H Hn. destruct X; simpl in Hn; try contradiction.
  - rewrite (teqD_Int_inv _ _ H). constructor.
  - rewrite (teqD_Float_inv _ _ H). constructor.
  - rewrite (teqD_Bool_inv _ _ H). constructor.
  - rewrite (teqD_Unit_inv _ _ H). constructor.
  - rewrite (teqD_String_inv _ _ H). constructor.
  - destruct (teqD_Arrow_inv _ _ _ _ H) as (A' & B' & -> & ? & ?). constructor; assumption.
  - destruct (teqD_Record_inv _ _ _ H) as (R' & -> & Hq). constructor. apply rrel_reqD. exact Hq.
  - rewrite (teqD_Var_inv' _ _ _ H). constructor.
  - rewrite (teqD_Bvar_inv _ _ _ H). constructor.
  - destruct (teqD_Grp_inv _ _ _ _ H) as (A' & -> & ?). constructor; assumption.
Qed.

Lemma geq_teqD : forall D a b, teqD D a b -> geq_conv_eq D a b.
Proof.
  intros D a b H. apply (geq_coind D (teqD D)); [ | exact H ].
  intros x y Hxy. split; intros X Hh.
  - destruct (hnf_teqD _ _ Hh _ _ Hxy) as (Y & HY & J). exists Y. split; [ exact HY | ].
    apply teqD_hrel; [ exact J | eapply hnf_nmu; exact Hh ].
  - destruct (hnf_teqD _ _ Hh _ _ (teqD_sym _ _ _ Hxy)) as (Y & HY & J). exists Y.
    split; [ exact HY | ].
    apply teqD_hrel; [ apply teqD_sym; exact J | eapply hnf_nmu; exact HY ].
Qed.

(* ================================================================== *)
(* Head inversions                                                      *)
(* ================================================================== *)

Lemma geq_hnf_hrel : forall D a b H, geq_conv_eq D a b -> hnf a H ->
  exists H', hnf b H' /\ hrel D (geq_conv_eq D) H H'.
Proof. intros D a b H Hab Hh. exact (proj1 (geq_step _ _ _ Hab) _ Hh). Qed.

(* Equal types unroll to heads built by the same constructor, so a record is
   never equal to an arrow. *)
Lemma geq_head_tag : forall D a b H H', geq_conv_eq D a b -> hnf a H -> hnf b H' ->
  thead_tag H = thead_tag H'.
Proof.
  intros D a b H H' Hab Hh Hh'. destruct (geq_hnf_hrel _ _ _ _ Hab Hh) as (H2 & D2 & J).
  rewrite (hnf_det _ _ Hh' _ D2). eapply hrel_tag; exact J.
Qed.

Lemma geq_clash : forall D T X, geq_conv_eq D T X -> nmu T -> nmu X -> thead_tag T = thead_tag X.
Proof.
  intros. eapply geq_head_tag; [ eassumption | apply hnf_here; assumption | apply hnf_here; assumption ].
Qed.

Lemma geq_Arrow_inv : forall D A B A' B',
  geq_conv_eq D (typ_Arrow A B) (typ_Arrow A' B') -> geq_conv_eq D A A' /\ geq_conv_eq D B B'.
Proof.
  intros D A B A' B' H.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here (typ_Arrow A B) I)) as (H' & Hh & J).
  inversion Hh; subst. inversion J; subst. auto.
Qed.

Lemma geq_Grp_inv : forall D w A w' A',
  geq_conv_eq D (typ_Grp w A) (typ_Grp w' A') -> w = w' /\ geq_conv_eq D A A'.
Proof.
  intros D w A w' A' H.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here (typ_Grp w A) I)) as (H' & Hh & J).
  inversion Hh; subst. inversion J; subst. auto.
Qed.

(* Equal records agree on the tail and on each label's presences and types. *)
Lemma geq_Record_inv : forall D R R',
  geq_conv_eq D (typ_Record R) (typ_Record R') -> rrel D (geq_conv_eq D) R R'.
Proof.
  intros D R R' H.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here (typ_Record R) I)) as (H' & Hh & J).
  inversion Hh; subst. inversion J; subst. assumption.
Qed.

(* A type that unrolls to no arrow, group or record equals only itself. *)
Lemma geq_atom : forall D T X, geq_conv_eq D T X -> nmu T -> nmu X ->
  (forall A B, X <> typ_Arrow A B) -> (forall w A, X <> typ_Grp w A) ->
  (forall R, X <> typ_Record R) -> T = X.
Proof.
  intros D T X H Ht Hx Ha Hg Hr.
  destruct (geq_hnf_hrel _ _ _ _ H (hnf_here T Ht)) as (H' & Hh & J).
  rewrite (hnf_nmu_eq _ _ Hx Hh) in J.
  destruct J; try reflexivity; exfalso;
    [ eapply Ha | eapply Hg | eapply Hr ]; reflexivity.
Qed.

(* ================================================================== *)
(* Congruence                                                           *)
(* ================================================================== *)

Lemma geq_of_hrel : forall D X Y, hrel D (geq_conv_eq D) X Y -> geq_conv_eq D X Y.
Proof.
  intros D X Y H. destruct (hrel_nmu _ _ _ _ H) as [Hx Hy].
  apply geq_of_step. split; intros Z Hz.
  - rewrite (hnf_nmu_eq _ _ Hx Hz). exists Y. split; [ apply hnf_here; exact Hy | exact H ].
  - rewrite (hnf_nmu_eq _ _ Hy Hz). exists X. split; [ apply hnf_here; exact Hx | exact H ].
Qed.

(* Equal types have equal heads. *)
Lemma hnf_geq_head : forall D a b H, geq_conv_eq D a b -> hnf a H ->
  exists H', hnf b H' /\ geq_conv_eq D H H'.
Proof.
  intros D a b H Hab Hh. destruct (geq_hnf_hrel _ _ _ _ Hab Hh) as (H' & Hh' & J).
  exists H'. split; [ exact Hh' | apply geq_of_hrel; exact J ].
Qed.

Lemma geq_arrow : forall D A A' B B', geq_conv_eq D A A' -> geq_conv_eq D B B' ->
  geq_conv_eq D (typ_Arrow A B) (typ_Arrow A' B').
Proof. intros. apply geq_of_hrel. constructor; assumption. Qed.

Lemma geq_grp : forall D w A A', geq_conv_eq D A A' -> geq_conv_eq D (typ_Grp w A) (typ_Grp w A').
Proof. intros. apply geq_of_hrel. constructor; assumption. Qed.

Lemma geq_record : forall D R R', rrel D (geq_conv_eq D) R R' ->
  geq_conv_eq D (typ_Record R) (typ_Record R').
Proof. intros. apply geq_of_hrel. constructor; assumption. Qed.

Lemma rrel_ext : forall D (R : typ -> typ -> Prop) l T T' R1 R2,
  (forall x, R x x) -> R T T' -> rrel D R R1 R2 -> rrel D R (row_Ext l T R1) (row_Ext l T' R2).
Proof.
  intros D R l T T' R1 R2 Hr HT [Ht He]. apply rr_intro; [ exact Ht | ].
  intros m. cbn [raw rtail]. destruct (Nat.eqb m l); [ | apply He ].
  apply er_cons; [ apply Hr | right; exact HT | apply He ].
Qed.

Lemma geq_spine : forall D Ts Ts', Forall2 (geq_conv_eq D) Ts Ts' -> geq_conv_eq D (spine Ts) (spine Ts').
Proof.
  intros D Ts Ts' H. induction H; simpl; [ apply geq_refl | apply geq_arrow; assumption ].
Qed.

Lemma geq_spine_inv : forall D Ts Ts', geq_conv_eq D (spine Ts) (spine Ts') -> Forall2 (geq_conv_eq D) Ts Ts'.
Proof.
  intros D Ts. induction Ts as [|T Ts IH]; intros [|T' Ts'] H; simpl in H.
  - constructor.
  - pose proof (geq_clash _ _ _ H I I) as E. simpl in E. discriminate E.
  - pose proof (geq_clash _ _ _ H I I) as E. simpl in E. discriminate E.
  - apply geq_Arrow_inv in H. destruct H as [H1 H2]. constructor; [ exact H1 | apply IH; exact H2 ].
Qed.

Lemma geq_nth : forall D Ts Ts', Forall2 (geq_conv_eq D) Ts Ts' ->
  forall j, geq_conv_eq D (nth j Ts typ_Unit) (nth j Ts' typ_Unit).
Proof.
  intros D Ts Ts' H. induction H; intros [|j]; simpl; auto using geq_refl.
Qed.

Lemma geq_tag_payload : forall D w Ts Ts' tg, Forall2 (geq_conv_eq D) Ts Ts' ->
  geq_conv_eq D (tag_payload w Ts tg) (tag_payload w Ts' tg).
Proof.
  intros D w Ts Ts' tg H. unfold tag_payload.
  destruct (nth_error (gtags w) tg) as [cs|]; [ | apply geq_refl ].
  unfold payload_ty. destruct cs as [ | c cs ]; [ apply geq_refl | ].
  apply geq_record. generalize (c :: cs) 0. clear c cs.
  induction l as [ | c cs IH ]; intros i; cbn [slots_row].
  - apply rrel_refl. apply geq_refl.
  - apply rrel_ext; [ apply geq_refl | | apply IH ].
    unfold slot_ty. destruct c as [|[|[|[|[|[|c]]]]]]; try apply geq_refl.
    + apply geq_grp, geq_spine. exact H.
    + apply geq_nth. exact H.
Qed.

(* ================================================================== *)
(* Substitution                                                         *)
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

Definition ap_ent (st : tsub) (sr : rsub) (e : typ * typ) : typ * typ :=
  (ap_typ st sr (fst e), ap_typ st sr (snd e)).

Lemma raw_ap : forall st sr l R,
  raw l (ap_row st sr R) = map (ap_ent st sr) (raw l R) ++ raw l (ap_row st sr (rtail R)).
Proof.
  intros st sr l R. induction R as [ | r | l0 T R IH | l0 P T R IH ]; try reflexivity;
    cbn [ap_row raw rtail]; destruct (Nat.eqb l l0); cbn [map app]; rewrite IH; reflexivity.
Qed.

Lemma rtail_ap : forall st sr R, rtail (ap_row st sr R) = rtail (ap_row st sr (rtail R)).
Proof. intros st sr R. induction R; try reflexivity; assumption. Qed.

Lemma erel_map : forall (R R' : typ -> typ -> Prop) st sr, lc_sub st sr ->
  (forall P Q, R P Q -> R' (ap_typ st sr P) (ap_typ st sr Q)) ->
  forall c es es', erel R c es es' -> erel R' c (map (ap_ent st sr) es) (map (ap_ent st sr) es').
Proof.
  intros R R' st sr Hl Hr c es es' He.
  assert (Hb : forall P, hnf P typ_Bool -> hnf (ap_typ st sr P) typ_Bool).
  { intros P H. apply (hnf_ap _ _ Hl _ _ H). apply hnf_here. exact I. }
  assert (Ha : forall l, Forall absent l -> Forall absent (map (ap_ent st sr) l)).
  { intros l H. induction H; constructor; [ apply Hb; assumption | assumption ]. }
  induction He as [ es es' H1 H2 Ho | P T P' T' es es' HP HT _ IH ].
  - apply er_end; auto. intros Hf. destruct (Ho Hf) as [-> ->]. auto.
  - apply er_cons; [ apply Hr; exact HP | | exact IH ].
    destruct HT as [[? ?] | HT]; [ left; split; apply Hb; assumption | right; apply Hr; exact HT ].
Qed.

(* The entries an instance of the tail brings follow both lists. *)
Lemma erel_app : forall (R : typ -> typ -> Prop) c c' es es' x,
  (c = true -> Forall absent x /\ c' = true) -> erel R c' x x ->
  erel R c es es' -> erel R c' (es ++ x) (es' ++ x).
Proof.
  intros R c c' es es' x Hc Hx He. induction He as [ es es' H1 H2 Ho | P T P' T' es es' HP HT _ IH ].
  - destruct c.
    + destruct (Hc eq_refl) as [Ha ->].
      apply er_end; [ apply Forall_app; auto | apply Forall_app; auto | intros Hf; discriminate Hf ].
    + destruct (Ho eq_refl) as [-> ->]. exact Hx.
  - cbn [app]. apply er_cons; assumption.
Qed.

Lemma rrel_ap : forall D D' (R R' : typ -> typ -> Prop) st sr,
  rkres D D' sr -> lc_sub st sr -> (forall x, R' x x) ->
  (forall P Q, R P Q -> R' (ap_typ st sr P) (ap_typ st sr Q)) ->
  forall R1 R2, rrel D R R1 R2 -> rrel D' R' (ap_row st sr R1) (ap_row st sr R2).
Proof.
  intros D D' R R' st sr Hk Hl Hrefl Hr R1 R2 [Ht He]. apply rr_intro.
  - rewrite (rtail_ap st sr R1), (rtail_ap st sr R2), Ht. reflexivity.
  - intros l. rewrite (raw_ap st sr l R1), (raw_ap st sr l R2), (rtail_ap st sr R1), <- Ht.
    eapply erel_app; [ | apply erel_refl; exact Hrefl | eapply erel_map; [ exact Hl | exact Hr | apply He ] ].
    intros Hc. apply rlacksD_raw. exact (rlacksD_ap D D' st sr l (rtail R1) Hk Hc).
Qed.

Definition SapG (D D' : denv) (st : tsub) (sr : rsub) (P P' : typ) : Prop :=
  geq_conv_eq D' P P' \/ exists C C', geq_conv_eq D C C' /\ P = ap_typ st sr C /\ P' = ap_typ st sr C'.

Lemma SapG_ap : forall D D' st sr C C', geq_conv_eq D C C' ->
  SapG D D' st sr (ap_typ st sr C) (ap_typ st sr C').
Proof. intros. right. exists C, C'. repeat split; assumption. Qed.

Lemma SapG_refl : forall D D' st sr x, SapG D D' st sr x x.
Proof. intros. left. apply geq_refl. Qed.

Lemma hrel_ap : forall D D' st sr, rkres D D' sr -> lc_sub st sr ->
  forall X Y, hrel D (geq_conv_eq D) X Y -> (forall a, X <> typ_Var a) ->
  hrel D' (SapG D D' st sr) (ap_typ st sr X) (ap_typ st sr Y).
Proof.
  intros D D' st sr Hk Hl X Y H Hv. destruct H; cbn [ap_typ];
    try (constructor; auto using SapG_ap; fail).
  - exfalso. eapply Hv. reflexivity.
  - constructor. eapply rrel_ap; [ exact Hk | exact Hl | apply SapG_refl | apply SapG_ap | exact H ].
Qed.

(* The head of an instance is the instance of the head, except at a variable,
   whose image both sides share. *)
Lemma ap_hnf_fwd : forall D D' st sr, rkres D D' sr -> lc_sub st sr ->
  forall P X, hnf P X -> forall C C', P = ap_typ st sr C -> geq_conv_eq D C C' ->
    exists X', hnf (ap_typ st sr C') X' /\ hrel D' (SapG D D' st sr) X X'.
Proof.
  intros D D' st sr Hk Hl P X Hh. induction Hh as [P Hn | B X Hh IH]; intros C C' E Hc.
  - assert (HnC : nmu C) by (destruct C; try exact I; subst P; simpl in Hn; contradiction).
    destruct (geq_hnf_hrel _ _ _ _ Hc (hnf_here C HnC)) as (Hc' & D1 & J).
    assert (Hdec : (exists a, C = typ_Var a) \/ forall a, C <> typ_Var a).
    { destruct C; try (right; discriminate). left. eauto. }
    destruct Hdec as [(a & ->) | Hne].
    + inversion J; subst Hc'. exists P. split.
      * eapply hnf_ap; [ exact Hl | exact D1 | simpl in E |- *; rewrite <- E; apply hnf_here; exact Hn ].
      * apply hrel_refl; [ apply SapG_refl | exact Hn ].
    + pose proof (hrel_ap D D' st sr Hk Hl _ _ J Hne) as J2.
      exists (ap_typ st sr Hc'). split.
      * eapply hnf_ap; [ exact Hl | exact D1 | apply hnf_here; exact (proj2 (hrel_nmu _ _ _ _ J2)) ].
      * subst P. exact J2.
  - destruct C; try (simpl in E; discriminate E).
    + simpl in E.
      destruct (geq_hnf_hrel _ _ _ _ Hc (hnf_here (typ_Var a) I)) as (Hc' & D1 & J).
      inversion J; subst Hc'. exists X. split.
      * eapply hnf_ap; [ exact Hl | exact D1 | simpl; rewrite <- E; apply hnf_mu; exact Hh ].
      * apply hrel_refl; [ apply SapG_refl | eapply hnf_nmu; exact Hh ].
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
    + eapply ap_hnf_fwd; [ exact Hk | exact Hl | exact Hh | reflexivity | exact Hc ].
    + destruct (ap_hnf_fwd D D' st sr Hk Hl _ _ Hh C' C eq_refl (geq_sym _ _ _ Hc)) as (X' & DX & J).
      exists X'. split; [ exact DX | ].
      eapply hrel_mono; [ | apply hrel_flip; exact J ].
      intros x y [G | (A & A' & G & -> & ->)]; [ left; apply geq_sym; exact G | ].
      apply SapG_ap. apply geq_sym. exact G.
Qed.

Lemma geq_ap : forall D D' st sr, rkres D D' sr -> lc_sub st sr -> forall T T', geq_conv_eq D T T' ->
  geq_conv_eq D' (ap_typ st sr T) (ap_typ st sr T').
Proof.
  intros D D' st sr Hk Hl T T' H. apply (geq_coind D' (SapG D D' st sr)); [ apply ap_stepG; assumption | ].
  apply SapG_ap. exact H.
Qed.

(* ================================================================== *)
(* [mu] congruence                                                      *)
(* ================================================================== *)

(* The body of a [mu] is compared with a fresh variable [a] for its index.
   Unrolling then puts each side's own [mu] for [a]. *)
Definition tsub1 (a : typvar) (U : typ) : tsub :=
  fun b => if AtomSetImpl.mem b {{a}} then U else typ_Var b.

Definition Smu (D : denv) (st st' : tsub) (P P' : typ) : Prop :=
  geq_conv_eq D P P' \/
  exists C C', geq_conv_eq D C C' /\ P = ap_typ st idr C /\ P' = ap_typ st' idr C'.

(* Two images of one variable, each a [mu] of the other's body. *)
Section MuCongruence.
  Variables (D : denv) (a : typvar) (B B' : typ).
  Hypothesis HaB : a `notin` ftv_typ B.
  Hypothesis HaB' : a `notin` ftv_typ B'.
  Hypothesis Hlc : lct 0 (typ_Mu B).
  Hypothesis Hlc' : lct 0 (typ_Mu B').
  Hypothesis Hbody : geq_conv_eq D (open_typ 0 (typ_Var a) B) (open_typ 0 (typ_Var a) B').

  Lemma lc_tsub1 : forall U, lct 0 U -> lc_sub (tsub1 a U) idr.
  Proof.
    intros U HU. split; intros x; [ | exact I ].
    unfold tsub1. destruct (AtomSetImpl.mem x {{a}}); [ exact HU | exact I ].
  Qed.

  Lemma tsub1_unroll : forall C, a `notin` ftv_typ C -> lct 0 (typ_Mu C) ->
    ap_typ (tsub1 a (typ_Mu C)) idr (open_typ 0 (typ_Var a) C) = open_typ 0 (typ_Mu C) C.
  Proof.
    intros C Ha Hc. rewrite (ap_open _ _ _ _ _ (lc_tsub1 _ Hc)). cbn [ap_typ].
    assert (Ea : tsub1 a (typ_Mu C) a = typ_Mu C).
    { unfold tsub1. replace (AtomSetImpl.mem a {{a}}) with true; [ reflexivity | ].
      symmetry. apply AtomSetImpl.mem_1. fsetdec. }
    assert (Ec : ap_typ (tsub1 a (typ_Mu C)) idr C = C).
    { rewrite (ap_typ_ext C _ idr idt idr); [ apply ap_typ_pointwise_id; reflexivity | | reflexivity ].
      intros x Hx. unfold tsub1. destruct (AtomSetImpl.mem x {{a}}) eqn:E; [ | reflexivity ].
      apply AtomSetImpl.mem_2 in E. exfalso. apply Ha.
      replace a with x by fsetdec. exact Hx. }
    rewrite Ea, Ec. reflexivity.
  Qed.

  Let st := tsub1 a (typ_Mu B).
  Let st' := tsub1 a (typ_Mu B').
  Let S := Smu D st st'.

  Let Hl : lc_sub st idr := lc_tsub1 _ Hlc.
  Let Hl' : lc_sub st' idr := lc_tsub1 _ Hlc'.

  Lemma Smu_ap : forall C C', geq_conv_eq D C C' -> S (ap_typ st idr C) (ap_typ st' idr C').
  Proof. intros. right. exists C, C'. repeat split; assumption. Qed.

  Lemma Smu_refl : forall x, S x x.
  Proof. intros x. left. apply geq_refl. Qed.

  (* The two substitutions agree away from [a], and at [a] they give [mu]s,
     which are no heads. *)
  Lemma hrel_mu : forall X Y, hrel D (geq_conv_eq D) X Y -> nmu (ap_typ st idr X) ->
    nmu (ap_typ st' idr Y) /\ hrel D S (ap_typ st idr X) (ap_typ st' idr Y).
  Proof.
    intros X Y H Hn.
    assert (J : hrel D S (ap_typ st idr X) (ap_typ st' idr Y)).
    { destruct H; cbn [ap_typ] in Hn |- *;
        try (constructor; auto using Smu_ap; fail).
      - unfold st, st', tsub1 in Hn |- *. destruct (AtomSetImpl.mem a0 {{a}});
          [ contradiction | constructor ].
      - constructor. destruct H as [Ht He].
        assert (Hrow : forall R, rtail (ap_row st' idr R) = rtail (ap_row st idr R)
                                 /\ rtail (ap_row st idr R) = rtail R).
        { intros R. induction R; try (split; reflexivity); assumption. }
        apply rr_intro.
        + destruct (Hrow Rw) as [_ E1], (Hrow Rw') as [E2 E3]. congruence.
        + intros l. rewrite (raw_ap st idr l Rw), (raw_ap st' idr l Rw'), (proj2 (Hrow Rw)), <- Ht.
          assert (Htail : raw l (ap_row st idr (rtail Rw)) = raw l (rtail Rw)
                       /\ raw l (ap_row st' idr (rtail Rw)) = raw l (rtail Rw)
                       /\ raw l (rtail Rw) = []).
          { clear. induction Rw; try (repeat split; reflexivity); assumption. }
          destruct Htail as (-> & -> & ->). rewrite !app_nil_r.
          assert (Hb : forall s, lc_sub s idr -> forall P, hnf P typ_Bool -> hnf (ap_typ s idr P) typ_Bool).
          { intros s Hs P HP. apply (hnf_ap _ _ Hs _ _ HP). apply hnf_here. exact I. }
          specialize (He l). clear Hn Ht.
          induction He as [ es es' H1 H2 Ho | P T P' T' es es' HP HT _ IH ].
          * apply er_end.
            -- clear Ho H2. induction H1; constructor; [ apply Hb; assumption | assumption ].
            -- clear Ho H1. induction H2; constructor; [ apply Hb; assumption | assumption ].
            -- intros Hf. destruct (Ho Hf) as [-> ->]. auto.
          * apply er_cons; [ apply Smu_ap; exact HP | | exact IH ].
            destruct HT as [[? ?] | HT]; [ left; split; apply Hb; assumption | right; apply Smu_ap; exact HT ]. }
    split; [ exact (proj2 (hrel_nmu _ _ _ _ J)) | exact J ].
  Qed.

  Lemma mu_hnf_fwd : forall P X, hnf P X -> forall C C', P = ap_typ st idr C -> geq_conv_eq D C C' ->
    exists X', hnf (ap_typ st' idr C') X' /\ hrel D S X X'.
  Proof.
    intros P X Hh. induction Hh as [P Hn | M X Hh IH]; intros C C' E Hc.
    - assert (HnC : nmu C) by (destruct C; try exact I; subst P; simpl in Hn; contradiction).
      destruct (geq_hnf_hrel _ _ _ _ Hc (hnf_here C HnC)) as (Hc' & D1 & J).
      subst P. destruct (hrel_mu _ _ J Hn) as [N J2].
      exists (ap_typ st' idr Hc'). split; [ | exact J2 ].
      eapply hnf_ap; [ exact Hl' | exact D1 | apply hnf_here; exact N ].
    - destruct C; try (simpl in E; discriminate E).
      + cbn [ap_typ] in E. unfold st, tsub1 in E.
        destruct (AtomSetImpl.mem a0 {{a}}) eqn:Em; [ | discriminate E ].
        injection E as E. subst M.
        destruct (geq_hnf_hrel _ _ _ _ Hc (hnf_here (typ_Var a0) I)) as (Hc' & D1 & J).
        inversion J; subst Hc'.
        destruct (IH (open_typ 0 (typ_Var a) B) (open_typ 0 (typ_Var a) B')) as (X' & DX & CX).
        * symmetry. apply tsub1_unroll; assumption.
        * exact Hbody.
        * exists X'. split; [ | exact CX ].
          unfold st' in DX |- *. rewrite (tsub1_unroll B' HaB' Hlc') in DX.
          eapply hnf_ap; [ exact Hl' | exact D1 | ].
          cbn [ap_typ]. unfold tsub1. rewrite Em. apply hnf_mu. exact DX.
      + cbn [ap_typ] in E. injection E as E. subst M.
        destruct (IH (open_typ 0 (typ_Mu C) C) C') as (X' & DX & CX).
        * rewrite (ap_open st idr C 0 (typ_Mu C) Hl). reflexivity.
        * eapply geq_trans; [ apply geq_fold | exact Hc ].
        * exists X'. split; assumption.
  Qed.
End MuCongruence.

Lemma geq_mu : forall D a B B',
  a `notin` ftv_typ B -> a `notin` ftv_typ B' -> lct 0 (typ_Mu B) -> lct 0 (typ_Mu B') ->
  geq_conv_eq D (open_typ 0 (typ_Var a) B) (open_typ 0 (typ_Var a) B') ->
  geq_conv_eq D (typ_Mu B) (typ_Mu B').
Proof.
  intros D a B B' Ha Ha' Hc Hc' Hb.
  assert (Hb' : geq_conv_eq D (open_typ 0 (typ_Var a) B') (open_typ 0 (typ_Var a) B))
    by (apply geq_sym; exact Hb).
  set (st := tsub1 a (typ_Mu B)). set (st' := tsub1 a (typ_Mu B')).
  apply (geq_coind D (Smu D st st')).
  - intros x y [G | (C & C' & G & -> & ->)].
    + eapply stepG_mono; [ | apply geq_step; exact G ]. intros p q Hpq. left. exact Hpq.
    + split; intros X Hh.
      * eapply (mu_hnf_fwd D a B B'); eauto.
      * destruct (mu_hnf_fwd D a B' B Ha' Ha Hc' Hc Hb' _ _ Hh C' C eq_refl (geq_sym _ _ _ G))
          as (X' & DX & J).
        exists X'. split; [ exact DX | ].
        eapply hrel_mono; [ | apply hrel_flip; exact J ].
        intros p q [G' | (A & A' & G' & -> & ->)]; [ left; apply geq_sym; exact G' | ].
        right. exists A', A. repeat split. apply geq_sym. exact G'.
  - right. exists (typ_Var a), (typ_Var a). split; [ apply geq_refl | ].
    cbn [ap_typ]. unfold st, st', tsub1.
    replace (AtomSetImpl.mem a {{a}}) with true; [ split; reflexivity | ].
    symmetry. apply AtomSetImpl.mem_1. fsetdec.
Qed.

(* ================================================================== *)
(* Pointwise equal environments                                         *)
(* ================================================================== *)

Lemma hrel_pw : forall D D2 (S : typ -> typ -> Prop), denv_eq D D2 ->
  forall X Y, hrel D S X Y -> hrel D2 S X Y.
Proof.
  intros D D2 S Hd X Y H. destruct H; constructor; try assumption.
  destruct H as [Ht He]. apply rr_intro; [ exact Ht | ].
  intros l. rewrite <- (rlacksD_pw D D2 l _ Hd). apply He.
Qed.

Lemma geq_pw : forall D D2 T T', denv_eq D D2 -> geq_conv_eq D T T' -> geq_conv_eq D2 T T'.
Proof.
  intros D D2 T T' Hd H. apply (geq_coind D2 (geq_conv_eq D)); [ | exact H ].
  intros x y Hxy. destruct (geq_step _ _ _ Hxy) as [H1 H2]. split; intros X Hh.
  - destruct (H1 _ Hh) as (Y & ? & ?). exists Y. split; [ assumption | eapply hrel_pw; eassumption ].
  - destruct (H2 _ Hh) as (Y & ? & ?). exists Y. split; [ assumption | eapply hrel_pw; eassumption ].
Qed.
