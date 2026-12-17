(* The group `Den` places, split the way the checker splits it (phase 8,
   group placement).  `Den` reads a run of functions as one recursive group,
   `wrap_group names vs b`: each member is `bind_group names v` under label
   its position in `names`, and the body reads a member as the projection of
   the group name.  The checker types a member that no mention ties to the
   others on its own.  `letrec_split_fwd` (`Syntax/Groups/Letrec.v`) is the
   typing half of that equivalence; what it asks of the terms is the shape
   `bind_group` gives them, shown here: the group name occurs only as a
   projection (`po_bind_group`), and a member never projects the label of a
   member it does not mention (`pu_bind_group`).  `den_group_split` states the
   result for `Den`'s own term. *)

From Stdlib Require Import List Lia String.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.
Require Import Goat.Syntax.Groups.Body.
Require Import Goat.Syntax.Groups.Letrec.
Require Import Goat.Syntax.Denotation.Denotation.
Open Scope list_scope.

(* ---- a name's index is inside the list ---- *)

Lemma index_in_lt : forall names y i, index_in y names = Some i -> i < length names.
Proof.
  induction names as [|n rest IH]; intros y i H; simpl in H; [ discriminate | ].
  match type of H with context [if ?c then _ else _] => destruct c end.
  - injection H as <-. simpl. lia.
  - destruct (index_in y rest) as [j|] eqn:E; simpl in H; [ | discriminate ].
    injection H as <-. simpl. apply -> Nat.succ_lt_mono. eapply IH. exact E.
Qed.

(* ---- binding a term that names no member leaves it alone ---- *)

Local Ltac free_sub :=
  intros ?y ?Hy;
  match goal with
  | Hx : forall y, y `in` _ -> index_in y _ = None |- _ => apply Hx; clear -Hy; simpl; fsetdec
  end.

Local Hint Extern 1 (forall y, y `in` _ -> index_in y _ = None) => free_sub : core.

Lemma bind_group_free_mut : forall names,
  (forall e k, (forall y, y `in` fv_exp e -> index_in y names = None) -> bind_group_rec k names e = e) /\
  (forall fs k, (forall y, y `in` fv_fields fs -> index_in y names = None) -> bind_group_fields k names fs = fs) /\
  (forall ars k, (forall y, y `in` fv_arms ars -> index_in y names = None) -> bind_group_arms k names ars = ars).
Proof.
  intros names. apply exp_fields_mutind;
    try (intros; simpl; f_equal; eauto; fail).
  intros y k H. simpl. rewrite (H y); [ reflexivity | simpl; fsetdec ].
Qed.

Lemma bind_group_free : forall names e,
  (forall y, y `in` fv_exp e -> index_in y names = None) -> bind_group names e = e.
Proof. intros names e H. exact (proj1 (bind_group_free_mut names) e 0 H). Qed.

(* ---- the group name occurs only as a projection ---- *)

Local Ltac nsub Hp Hl :=
  first [ assumption
        | (clear -Hp; simpl in Hp |- *; fsetdec)
        | (intros y Hy; apply Hl; clear -Hy; simpl; fsetdec) ].

Lemma pu_bind_mut : forall names l p,
  (forall e k, lc_at k e -> p `notin` fv_exp e ->
     (forall y, y `in` fv_exp e -> index_in y names <> Some l) ->
     pu_exp p l (open_exp_wrt_exp_rec k (e_fvar_f p) (bind_group_rec k names e))) /\
  (forall fs k, lcf_at k fs -> p `notin` fv_fields fs ->
     (forall y, y `in` fv_fields fs -> index_in y names <> Some l) ->
     pu_fields p l (open_fields_wrt_exp_rec k (e_fvar_f p) (bind_group_fields k names fs))) /\
  (forall ars k, lca_at k ars -> p `notin` fv_arms ars ->
     (forall y, y `in` fv_arms ars -> index_in y names <> Some l) ->
     pu_arms p l (open_arms_wrt_exp_rec k (e_fvar_f p) (bind_group_arms k names ars))).
Proof.
  intros names l p. apply exp_fields_mutind.
  - intros i k Hlc _ _. simpl in Hlc |- *.
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; simpl; try lia; exact I.
  - intros y k _ Hp Hl. cbn [bind_group_rec].
    destruct (index_in y names) as [i|] eqn:Ei.
    + cbn [open_exp_wrt_exp_rec pu_exp].
      destruct (lt_eq_lt_dec k k) as [[?|?]|?]; try lia. left. split; [ reflexivity | ].
      intro Hil. subst i. apply (Hl y); [ simpl; fsetdec | exact Ei ].
    + simpl. simpl in Hp. intro Hyp. apply Hp. subst. fsetdec.
  - intros n k _ _ _. exact I.
  - intros d k _ _ _. exact I.
  - intros k _ _ _. exact I.
  - intros k _ _ _. exact I.
  - intros b IH k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros a IHa b IHb k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHa; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHb; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros a IHa b IHb k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHa; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHb; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros fs IHfs b IHb k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHfs; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHb; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros fs IH k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros a IH l' k Hlc Hp Hl. simpl in Hlc |- *. right. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros k _ _ _. exact I.
  - intros q k _ _ _. exact I.
  - intros a IHa b IHb c IHc k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as (Ha & Hb & Hc).
    split; [ apply IHa; [ exact Ha | nsub Hp Hl | nsub Hp Hl ]
           | split; [ apply IHb; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] | apply IHc; [ exact Hc | nsub Hp Hl | nsub Hp Hl ] ] ].
  - intros a IHa o b IHb k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHa; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHb; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros a IH k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros w tg a IH k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros w a IHa ars IHars k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHa; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHars; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros a IHa l' b IHb k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHa; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHb; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros a IH l' k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros a IH k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros a IH k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros k _ _ _. exact I.
  - intros l' e IHe fs IHfs k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHe; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHfs; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros l' e IHe fs IHfs k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHe; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHfs; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
  - intros k _ _ _. exact I.
  - intros e IH k Hlc Hp Hl. simpl in Hlc |- *. apply IH; [ exact Hlc | nsub Hp Hl | nsub Hp Hl ].
  - intros tg e IHe ars IHars k Hlc Hp Hl. simpl in Hlc |- *. destruct Hlc as [Ha Hb].
    split; [ apply IHe; [ exact Ha | nsub Hp Hl | nsub Hp Hl ] | apply IHars; [ exact Hb | nsub Hp Hl | nsub Hp Hl ] ].
Qed.

Lemma pu_to_po_mut : forall p l,
  (forall e, pu_exp p l e -> po_exp p e) /\
  (forall fs, pu_fields p l fs -> po_fields p fs) /\
  (forall ars, pu_arms p l ars -> po_arms p ars).
Proof.
  intros p l. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
         repeat split; eauto; fail).
  intros e0 IH l' H. simpl in H |- *.
  destruct H as [[-> _] | H]; [ left; reflexivity | right; apply IH; exact H ].
Qed.

(* The body of a group reads the group's name only as a projection. *)
Lemma po_bind_group : forall names p b,
  lc b -> p `notin` fv_exp b -> po_exp p (open_exp_wrt_exp (bind_group names b) (e_fvar_f p)).
Proof.
  intros names p b Hb Hp.
  apply (proj1 (pu_to_po_mut p (length names))).
  exact (proj1 (pu_bind_mut names (length names) p) b 0 Hb Hp
           (fun y _ Hy => ltac:(apply index_in_lt in Hy; lia))).
Qed.

(* ---- the members of a group, split at one ---- *)

Lemma group_fields_from_split : forall names vsA v vsB i,
  group_fields_from names i (vsA ++ v :: vsB) =
  fs_app (group_fields_from names i vsA)
    (fs_cons (i + length vsA) (bind_group names v)
       (group_fields_from names (S (i + length vsA)) vsB)).
Proof.
  induction vsA as [|a vsA IH]; intros v vsB i; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. replace (i + S (length vsA)) with (S i + length vsA) by lia. reflexivity.
Qed.

Lemma pu_fields_app : forall p l A B,
  pu_fields p l (fs_app A B) <-> pu_fields p l A /\ pu_fields p l B.
Proof.
  induction A as [|l' e A IH|l' e A IH]; intros B; simpl; [ tauto | | ]; rewrite IH; tauto.
Qed.

(* A member that does not mention a member's name never projects its label. *)
Lemma pu_group_fields_from : forall names l p vs i,
  Forall lc vs -> (forall v, In v vs -> p `notin` fv_exp v) ->
  (forall v, In v vs -> forall y, y `in` fv_exp v -> index_in y names <> Some l) ->
  pu_fields p l (open_fields_wrt_exp_rec 0 (e_fvar_f p) (group_fields_from names i vs)).
Proof.
  induction vs as [|v vs IH]; intros i Hlc Hp Hl; simpl; [ exact I | ].
  inversion Hlc as [|? ? Hv Hvs]; subst.
  split.
  - exact (proj1 (pu_bind_mut names l p) v 0 Hv (Hp v (or_introl eq_refl)) (Hl v (or_introl eq_refl))).
  - apply IH; [ exact Hvs | intros v' Hv'; apply Hp; right; exact Hv' | intros v' Hv'; apply Hl; right; exact Hv' ].
Qed.

Fixpoint fv_list (vs : list exp) : atoms :=
  match vs with
  | [] => {}
  | v :: rest => fv_exp v `union` fv_list rest
  end.

Lemma fv_list_in : forall vs v, In v vs -> fv_exp v [<=] fv_list vs.
Proof.
  induction vs as [|a vs IH]; intros v H; simpl in H; [ contradiction | ].
  destruct H as [<- | H]; simpl; [ fsetdec | ]. specialize (IH v H). fsetdec.
Qed.

(* ---- Den's group, split at a member ---- *)

(* `wrap_group` over `vsA ++ [v] ++ vsB` types at `T` only if the group of the
   others, around a group of `v` alone, does: the label of `v` is its position
   and the body reads it from the inner name.  `v` mentions no member of the
   group, and no other member mentions `v`'s name. *)
Theorem den_group_split : forall D Sp G xsA x xsB vsA v vsB b T,
  supp_ok D Sp -> uniq G ->
  Forall lc vsA -> Forall lc vsB -> lc v -> lc b ->
  (forall y, y `in` fv_exp v -> index_in y (xsA ++ x :: xsB) = None) ->
  (forall v', In v' (vsA ++ vsB) -> forall y,
     index_in y (xsA ++ x :: xsB) = Some (length vsA) -> y `notin` fv_exp v') ->
  typing D G (wrap_group (xsA ++ x :: xsB) (vsA ++ v :: vsB) b) T ->
  typing D G
    (e_letrec (fs_app (group_fields_from (xsA ++ x :: xsB) 0 vsA)
                      (group_fields_from (xsA ++ x :: xsB) (S (length vsA)) vsB))
       (e_letrec (fs_cons (length vsA) v fs_nil)
          (split_body (length vsA) (bind_group (xsA ++ x :: xsB) b)))) T.
Proof.
  intros D Sp G xsA x xsB vsA v vsB b T HS Hu HlA HlB Hv Hb Hfree Hnot H.
  remember (xsA ++ x :: xsB) as names eqn:Hnames.
  assert (Hw : wrap_group names (vsA ++ v :: vsB) b =
               e_letrec (group_fields names (vsA ++ v :: vsB)) (bind_group names b))
    by (subst names; destruct xsA; reflexivity).
  rewrite Hw in H.
  destruct (letrec_inv _ _ _ _ _ H) as (L & R & T2 & k & rk & Hfg & Hf & Hbody & Hte).
  unfold group_fields in Hfg, Hf.
  rewrite group_fields_from_split in Hfg, Hf. simpl in Hfg, Hf.
  assert (Hm : bind_group names v = v)
    by (apply bind_group_free; intros y Hy; apply Hfree; exact Hy).
  rewrite Hm in Hfg, Hf.
  eapply T_ConvD; [ | exact Hte ].
  refine (letrec_split_fwd D Sp G _ (length vsA) v _ (bind_group names b) R T2 k rk
            (L `union` fv_list (vsA ++ vsB) `union` fv_exp b) HS Hu Hfg Hv _ _ _).
  - intros p Hp. apply Hf. clear -Hp. fsetdec.
  - intros p Hp. apply Hbody. clear -Hp. fsetdec.
  - intros p Hp.
    assert (HpL : p `notin` fv_list (vsA ++ vsB)) by (clear -Hp; fsetdec).
    assert (Hpb : p `notin` fv_exp b) by (clear -Hp; fsetdec).
    split.
    + unfold open_fields_wrt_exp. rewrite open_fields_app. apply pu_fields_app. split.
      * apply pu_group_fields_from; [ exact HlA | | ].
        -- intros v' Hv' Hin. apply HpL. apply (fv_list_in (vsA ++ vsB) v'); [ apply in_or_app; left; exact Hv' | exact Hin ].
        -- intros v' Hv' y Hy Hi. exact (Hnot v' (in_or_app _ _ _ (or_introl Hv')) y Hi Hy).
      * apply pu_group_fields_from; [ exact HlB | | ].
        -- intros v' Hv' Hin. apply HpL. apply (fv_list_in (vsA ++ vsB) v'); [ apply in_or_app; right; exact Hv' | exact Hin ].
        -- intros v' Hv' y Hy Hi. exact (Hnot v' (in_or_app _ _ _ (or_intror Hv')) y Hi Hy).
    + apply po_bind_group; assumption.
Qed.
