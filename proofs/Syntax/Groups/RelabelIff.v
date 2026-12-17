(* A permutation of a group's labels is undone by its inverse (phase 8, group
   placement).  `relabel_letrec_typing` (`Syntax/Groups/Relabel.v`) carries a
   derivation along a renumbering that is one-to-one on the group's labels;
   when the renumbering `s` has an inverse `t`, relabelling by `t` gives the
   original term back, so the two terms type alike in both directions
   (`relabel_letrec_iff`).  `letrec_body_map` lets a map act on the body of a
   group inside a derivation, which is how a group nested in the body is
   renumbered. *)

From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Body.
Require Import Goat.Syntax.Groups.Relabel.

(* ---- the round trip ---- *)

Lemma is_bv_rlb : forall s k a, is_bv k (rlb s k a) = is_bv k a.
Proof. intros. destruct a; reflexivity. Qed.

Lemma rlb_inv_mut : forall s t, (forall l, t (s l) = l) ->
  (forall e k, rlb t k (rlb s k e) = e) /\
  (forall fs k, rlb_fields t k (rlb_fields s k fs) = fs) /\
  (forall ars k, rlb_arms t k (rlb_arms s k ars) = ars).
Proof.
  intros s t Hst. apply exp_fields_mutind;
    try (intros; simpl; f_equal; auto; fail).
  intros a IH l' k. cbn [rlb]. rewrite is_bv_rlb, IH.
  destruct (is_bv k a); [ rewrite Hst | ]; reflexivity.
Qed.

Lemma lab_fields_inv : forall s t, (forall l, t (s l) = l) ->
  forall fs, lab_fields t (lab_fields s fs) = fs.
Proof. intros s t Hst. induction fs; simpl; [ reflexivity | | ]; rewrite Hst, IHfs; reflexivity. Qed.

Lemma lab_rlb_comm : forall s s' k fs,
  lab_fields s (rlb_fields s' k fs) = rlb_fields s' k (lab_fields s fs).
Proof. intros s s' k. induction fs; simpl; [ reflexivity | | ]; rewrite IHfs; reflexivity. Qed.

Lemma po_lab_fields : forall p s fs, po_fields p fs -> po_fields p (lab_fields s fs).
Proof. intros p s. induction fs; simpl; [ auto | | ]; intros [H1 H2]; split; auto. Qed.

Lemma inj_of_inv : forall s t, (forall l, t (s l) = l) -> forall ls, inj_on s ls.
Proof. intros s t H ls a b _ _ E. rewrite <- (H a), <- (H b), E. reflexivity. Qed.

Theorem relabel_letrec_iff : forall D G fs e2 T (s t : label -> label) (Ls : vars),
  (forall l, t (s l) = l) -> (forall l, s (t l) = l) ->
  (forall p, p `notin` Ls ->
     po_fields p (open_fields_wrt_exp fs (e_fvar_f p)) /\ po_exp p (open_exp_wrt_exp e2 (e_fvar_f p))) ->
  (typing D G (e_letrec fs e2) T <->
   typing D G (e_letrec (lab_fields s (rlb_fields s 0 fs)) (rlb s 0 e2)) T).
Proof.
  intros D G fs e2 T s t Ls Hts Hst Hpo. split.
  - apply (relabel_letrec_typing D G fs e2 T s Ls Hpo (inj_of_inv s t Hts _)).
  - intros H.
    pose proof (relabel_letrec_typing D G _ _ T t (Ls `union` fv_fields fs `union` fv_exp e2)
                  ltac:(intros p Hp;
                        assert (HpL : p `notin` Ls) by (clear -Hp; fsetdec);
                        assert (Hpf : p `notin` fv_fields fs) by (clear -Hp; fsetdec);
                        assert (Hpe : p `notin` fv_exp e2) by (clear -Hp; fsetdec);
                        destruct (Hpo p HpL) as [P1 P2]; split;
                        [ unfold open_fields_wrt_exp; rewrite open_lab_fields;
                          pose proof (open_rlb_fields s p fs Hpf) as E1; unfold open_fields_wrt_exp in E1;
                          rewrite E1; apply po_lab_fields;
                          exact (proj1 (proj2 (po_rl_mut s p p)) _ P1)
                        | rewrite (open_rlb s p e2 Hpe); exact (proj1 (po_rl_mut s p p) _ P2) ])
                  (inj_of_inv t s Hst _) H) as H'.
    rewrite (proj1 (rlb_inv_mut s t Hts) e2 0) in H'.
    rewrite <- (lab_rlb_comm s t 0 (rlb_fields s 0 fs)),
      (proj1 (proj2 (rlb_inv_mut s t Hts)) fs 0), (lab_fields_inv s t Hts) in H'.
    exact H'.
Qed.

(* A map on the body of a group, acting on each opened body, acts on the
   group. *)
Lemma letrec_body_map : forall D G fs e2 e3 T (Lc : vars),
  (forall p, p `notin` Lc -> forall G1 T1,
     typing D G1 (open_exp_wrt_exp e2 (e_fvar_f p)) T1 ->
     typing D G1 (open_exp_wrt_exp e3 (e_fvar_f p)) T1) ->
  typing D G (e_letrec fs e2) T -> typing D G (e_letrec fs e3) T.
Proof.
  intros D G fs e2 e3 T Lc Hmap H.
  destruct (letrec_inv _ _ _ _ _ H) as (L & R & T2 & k & rk & Hfg & Hf & Hb & Hte).
  eapply T_ConvD; [ | exact Hte ].
  apply T_Letrec with (L := L `union` Lc) (R := R) (k := k) (rk := rk).
  - exact Hfg.
  - intros p Hp. apply Hf. clear -Hp. fsetdec.
  - intros p Hp. apply Hmap; [ clear -Hp; fsetdec | apply Hb; clear -Hp; fsetdec ].
Qed.

(* ---- shapes of a bound term ---- *)

Lemma is_bv_lc : forall a n k, lc_at n a -> n <= k -> is_bv k a = false.
Proof. intros a n k H Hle. destruct a; try reflexivity. simpl in H |- *. apply Nat.eqb_neq. lia. Qed.

(* A closed term mentions no group, whatever the depth. *)
Lemma rlb_lc_mut : forall s,
  (forall e n, lc_at n e -> forall k, n <= k -> rlb s k e = e) /\
  (forall fs n, lcf_at n fs -> forall k, n <= k -> rlb_fields s k fs = fs) /\
  (forall ars n, lca_at n ars -> forall k, n <= k -> rlb_arms s k ars = ars).
Proof.
  intros s. apply exp_fields_mutind.
  - intros; simpl; reflexivity.
  - intros; simpl; reflexivity.
  - intros; simpl; reflexivity.
  - intros; simpl; reflexivity.
  - intros; simpl; reflexivity.
  - intros; simpl; reflexivity.
  - intros e0 IH n H k Hle; simpl in *; f_equal; apply (IH (S n) H (S k)); lia.
  - intros a IHa b IHb n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHa n H1 k Hle) | apply (IHb n H2 k Hle) ].
  - intros a IHa b IHb n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHa n H1 k Hle) | apply (IHb (S n) H2 (S k)); lia ].
  - intros fs IHfs e2 IHe2 n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHfs (S n) H1 (S k)); lia | apply (IHe2 (S n) H2 (S k)); lia ].
  - intros fs IH n H k Hle; simpl in *; f_equal; apply (IH n H k Hle).
  - intros e0 IH l n H k Hle; simpl in *. rewrite (is_bv_lc e0 n k H Hle). f_equal. apply (IH n H k Hle).
  - intros; simpl; reflexivity.
  - intros; simpl; reflexivity.
  - intros a IHa b IHb c IHc n [H1 [H2 H3]] k Hle; simpl; f_equal;
      [ apply (IHa n H1 k Hle) | apply (IHb n H2 k Hle) | apply (IHc n H3 k Hle) ].
  - intros a IHa o b IHb n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHa n H1 k Hle) | apply (IHb n H2 k Hle) ].
  - intros e0 IH n H k Hle; simpl; f_equal; apply (IH n H k Hle).
  - intros w tg e0 IH n H k Hle; simpl in *; f_equal; apply (IH n H k Hle).
  - intros w e0 IHe ars IHa n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHe n H1 k Hle) | apply (IHa n H2 k Hle) ].
  - intros a IHa l b IHb n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHa n H1 k Hle) | apply (IHb n H2 k Hle) ].
  - intros e0 IH l n H k Hle; simpl in *; f_equal; apply (IH n H k Hle).
  - intros e0 IH n H k Hle; simpl; f_equal; apply (IH n H k Hle).
  - intros e0 IH n H k Hle; simpl; f_equal; apply (IH n H k Hle).
  - intros; simpl; reflexivity.
  - intros l e0 IHe fs0 IHfs n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHe n H1 k Hle) | apply (IHfs n H2 k Hle) ].
  - intros l e0 IHe fs0 IHfs n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHe n H1 k Hle) | apply (IHfs n H2 k Hle) ].
  - intros; simpl; reflexivity.
  - intros e0 IH n H k Hle; simpl in *; f_equal; apply (IH n H k Hle).
  - intros tg e0 IHe ars IHa n [H1 H2] k Hle; simpl; f_equal;
      [ apply (IHe (S n) H1 (S k)); lia | apply (IHa n H2 k Hle) ].
Qed.

Lemma rlb_lc : forall s e k, lc e -> rlb s k e = e.
Proof. intros s e k H. exact (proj1 (rlb_lc_mut s) e 0 H k (Nat.le_0_l k)). Qed.

(* Rewriting at an outer index commutes with opening at an inner one's
   binder. *)
Lemma is_bv_open_gt : forall k j q a, k < j ->
  is_bv k (open_exp_wrt_exp_rec j (e_fvar_f q) a) = is_bv k a.
Proof.
  intros k j q a Hkj. destruct a; try reflexivity. simpl.
  destruct (lt_eq_lt_dec n j) as [[?|?]|?]; simpl; try reflexivity.
  - rewrite (proj2 (Nat.eqb_neq n k)) by lia. reflexivity.
  - rewrite (proj2 (Nat.eqb_neq n k)) by lia. rewrite (proj2 (Nat.eqb_neq (n - 1) k)) by lia. reflexivity.
Qed.

Lemma rlb_open_gt_mut : forall s q,
  (forall e k j, k < j ->
     rlb s k (open_exp_wrt_exp_rec j (e_fvar_f q) e) = open_exp_wrt_exp_rec j (e_fvar_f q) (rlb s k e)) /\
  (forall fs k j, k < j ->
     rlb_fields s k (open_fields_wrt_exp_rec j (e_fvar_f q) fs) =
     open_fields_wrt_exp_rec j (e_fvar_f q) (rlb_fields s k fs)) /\
  (forall ars k j, k < j ->
     rlb_arms s k (open_arms_wrt_exp_rec j (e_fvar_f q) ars) =
     open_arms_wrt_exp_rec j (e_fvar_f q) (rlb_arms s k ars)).
Proof.
  intros s q. apply exp_fields_mutind;
    try (intros; simpl; f_equal; eauto with arith; fail).
  - intros i k j _. cbn [rlb open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i j) as [[?|?]|?]; reflexivity.
  - intros a IH l' k j Hkj. cbn [rlb open_exp_wrt_exp_rec].
    rewrite (is_bv_open_gt k j q a Hkj). f_equal. apply IH. exact Hkj.
Qed.

Lemma rlb_open_gt : forall s q e k j, k < j ->
  rlb s k (open_exp_wrt_exp_rec j (e_fvar_f q) e) = open_exp_wrt_exp_rec j (e_fvar_f q) (rlb s k e).
Proof. intros s q e k j H. exact (proj1 (rlb_open_gt_mut s q) e k j H). Qed.

(* ---- a name that is not free is read only through projections ---- *)

Lemma po_notin_mut : forall p,
  (forall e, p `notin` fv_exp e -> po_exp p e) /\
  (forall fs, p `notin` fv_fields fs -> po_fields p fs) /\
  (forall ars, p `notin` fv_arms ars -> po_arms p ars).
Proof.
  intros p. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ `notin` _ `union` _ |- _ => apply notin_union_two in H; destruct H end;
         repeat split; eauto; fail).
Qed.

Lemma po_notin : forall p e, p `notin` fv_exp e -> po_exp p e.
Proof. intros. exact (proj1 (po_notin_mut p) e H). Qed.

(* The reverse of `po_open_exp`: what reads the name only through
   projections once a binder is opened with another name did so before. *)
Lemma open_is_fvar : forall k x p e, x <> p ->
  open_exp_wrt_exp_rec k (e_fvar_f x) e = e_fvar_f p -> e = e_fvar_f p.
Proof.
  intros k x p e Hx H. destruct e; simpl in H; try discriminate; try exact H.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in H; try discriminate.
  injection H as H. contradiction.
Qed.

Lemma po_unopen_mut : forall p x, x <> p ->
  (forall e k, po_exp p (open_exp_wrt_exp_rec k (e_fvar_f x) e) -> po_exp p e) /\
  (forall fs k, po_fields p (open_fields_wrt_exp_rec k (e_fvar_f x) fs) -> po_fields p fs) /\
  (forall ars k, po_arms p (open_arms_wrt_exp_rec k (e_fvar_f x) ars) -> po_arms p ars).
Proof.
  intros p x Hx. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
         repeat split; eauto; fail).
  intros e0 IH l k H. simpl in H |- *.
  destruct H as [H | H]; [ left; eapply open_is_fvar; eassumption | right; eapply IH; exact H ].
Qed.
