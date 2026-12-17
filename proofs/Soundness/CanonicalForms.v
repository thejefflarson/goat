(* The typing induction principle, regularity, inversion through conversion and canonical forms. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.   (* exp_fields_mutind *)
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Presence.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.Conversion.
Require Import Stdlib.Lists.List.
From Stdlib Require Import Lia.
Require Import Goat.Soundness.LocallyNameless.

(* ================================================================== *)
(* Mutual induction principle for the typing relation.                  *)
(* ================================================================== *)

Scheme typing_mut := Induction for typing Sort Prop
with   field_typing_mut := Induction for field_typing Sort Prop.
Combined Scheme typing_field_mutind from typing_mut, field_typing_mut.

(* ================================================================== *)
(* The arms of a match.                                                  *)
(* ================================================================== *)

(* An arm that [arms_find] returns is one of the arms the match names. *)
Lemma arms_find_in : forall ars tg b,
  arms_find tg ars = Some b -> In tg (arms_idx ars).
Proof.
  induction ars as [|e|tg0 e ars IH]; simpl; intros tg b H; try discriminate.
  destruct (Nat.eqb_spec tg tg0) as [E|E].
  - left. symmetry. exact E.
  - right. eapply IH; eassumption.
Qed.

(* ... and a tag the match names has an arm. *)
Lemma in_arms_find : forall ars tg,
  In tg (arms_idx ars) -> exists b, arms_find tg ars = Some b.
Proof.
  induction ars as [|e|tg0 e ars IH]; simpl; intros tg H; try contradiction.
  destruct (Nat.eqb_spec tg tg0) as [E|E].
  - eexists. reflexivity.
  - destruct H as [H|H]; [ congruence | apply IH; exact H ].
Qed.

(* A match whose arms are all locally closed (each under its binder) is
   locally closed.  The arms are distinct, so [arms_find] reaches every one. *)
Lemma lca_of_find : forall ars,
  NoDup (arms_idx ars) ->
  (forall tg b, arms_find tg ars = Some b -> lc_at 1 b) ->
  (forall e0, arms_default ars = Some e0 -> lc_at 0 e0) ->
  lca_at 0 ars.
Proof.
  induction ars as [|e|tg e ars IH]; simpl; intros Hnd Hf Hd.
  - exact I.
  - apply Hd. reflexivity.
  - inversion Hnd; subst. split.
    + apply (Hf tg e). rewrite Nat.eqb_refl. reflexivity.
    + apply IH; auto.
      intros tg' b Hb. apply (Hf tg' b).
      destruct (Nat.eqb_spec tg' tg) as [E|E].
      * exfalso. subst. apply H1. eapply arms_find_in; eassumption.
      * exact Hb.
Qed.

(* ================================================================== *)
(* L4 (part): every typeable term is locally closed (regularity).       *)
(* ================================================================== *)

Lemma typing_regular_mut :
  (forall D G e T, typing D G e T -> lc e) /\
  (forall D G fs R, field_typing D G fs R -> lcf fs).
Proof.
  apply typing_field_mutind; unfold lc, lcf.
  - (* T_Var *) intros; simpl; auto.
  - (* T_Num *) intros; simpl; auto.
  - (* T_Dec *) intros; simpl; auto.
  - (* T_True *) intros; simpl; auto.
  - (* T_False *) intros; simpl; auto.
  - (* T_Abs *) intros L D G e T1 T2 Hpre IH; simpl.
    pick fresh x for L.
    apply (lc_at_open_inv e 0 x). unfold open_exp_wrt_exp in IH. apply IH; auto.
  - (* T_App *) intros D G e1 e2 T1 T2 Hty1 IH1 Hty2 IH2; simpl; split; assumption.
  - (* T_Let *) intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp Hty1 IH1 Hpre IH2; simpl; split.
    + assumption.
    + pick fresh x for L.
      apply (lc_at_open_inv e2 0 x). unfold open_exp_wrt_exp in IH2. apply IH2; auto.
  - (* T_LetMono *) intros L D G e1 e2 T1 T2 Hty1 IH1 Hpre IH2; simpl; split.
    + assumption.
    + pick fresh x for L.
      apply (lc_at_open_inv e2 0 x). unfold open_exp_wrt_exp in IH2. apply IH2; auto.
  - (* T_Letrec *) intros L D G fs e2 R T k rk Hfg Hfs IHfs Hpre IH2; simpl; split.
    + pick fresh p for L.
      apply (lcf_at_open_inv fs 0 p). unfold open_fields_wrt_exp in IHfs. apply IHfs; auto.
    + pick fresh p for L.
      apply (lc_at_open_inv e2 0 p). unfold open_exp_wrt_exp in IH2. apply IH2; auto.
  - (* T_Record *) intros D G fs R Hft IH Hnm Hd; simpl; assumption.
  - (* T_Obj *) intros D G fs R Rt Hft IH Hms Hd; simpl; assumption.
  - (* T_Proj *) intros D G e l T R Hty IH; simpl; assumption.
  - (* T_Conv *) intros D G e T T' Hty IH Hteq; simpl; assumption.
  - (* T_Unit *) intros; simpl; auto.
  - (* T_Str *) intros; simpl; auto.
  - (* T_If *) intros D G e1 e2 e3 T Ht1 IH1 Ht2 IH2 Ht3 IH3; simpl; auto.
  - (* T_ToFloat *) intros D G e A Ht IH Hs; simpl; assumption.
  - (* T_Bin *) intros D G e1 o e2 A B R Ht1 IH1 Ht2 IH2 Hs; simpl; auto.
  - (* T_Spread *) intros D G e1 l e2 P T R Ht1 IH1 Ht2 IH2; simpl; split; assumption.
  - (* T_SpreadL *) intros D G e1 l e2 T R Ht1 IH1 Hl Ht2 IH2; simpl; split; assumption.
  - (* T_Restrict *) intros D G e l R0 T R Ht IH Hrm; simpl; assumption.
  - (* T_Fold *) intros D G e B Hlc Hg Ht IH; simpl; assumption.
  - (* T_Unfold *) intros D G e B Hlc Hg Ht IH; simpl; assumption.
  - (* T_Con *) intros D G w tg e Ts Hlt Ht IH; simpl; assumption.
  - (* T_Match: the scrutinee is closed by its own derivation; each arm
       is closed under its binder because opening it at a fresh variable is
       (the usual cofinite step), and the else is closed outright. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef; simpl; split.
    + exact IHe.
    + apply lca_of_find.
      * exact (proj1 Hwf).
      * intros tg b Hf. pick fresh x for L.
        apply (lc_at_open_inv b 0 x). unfold open_exp_wrt_exp in IHarm.
        apply (IHarm tg b Hf x); auto.
      * exact IHdef.
  - (* FT_nil *) intros; simpl; auto.
  - (* FT_cons *) intros D G l e T fs R Hty IH1 Hft IH2; simpl; split; assumption.
  - (* FT_meth *) intros D G l e T fs R Hty IH1 Hft IH2; simpl; split; assumption.
Qed.

Lemma typing_regular : forall D G e T, typing D G e T -> lc e.
Proof. apply typing_regular_mut. Qed.

Lemma field_typing_regular : forall D G fs R, field_typing D G fs R -> lcf fs.
Proof. apply typing_regular_mut. Qed.

(* ================================================================== *)
(* Record field lookup matches the row's per-label projection: the first *)
(* [l]-field of a well-typed record spine exists exactly when the row     *)
(* carries [l], and its value has the first [l]-field type.  This is the    *)
(* term-level bridge to L3/L7 for the record cases.                        *)
(* ================================================================== *)

Lemma field_lookup_some : forall D G fs R l T rest,
  field_typing D G fs R ->
  pi l R = T :: rest ->
  exists e, lookup_first l fs = Some e /\ typing D G e T.
Proof.
  intros D G fs R l T rest Hft. revert T rest.
  induction Hft as [D0 G0 Hu | D0 G0 lbl e0 T1 fs1 R1 Hty0 Hft1 IH | D0 G0 lbl e0 T1 fs1 R1 Hty0 Hft1 IH];
    intros T0 rest Hpi.
  - (* FT_nil: R = row_Empty, pi = nil *) simpl in Hpi. discriminate.
  - (* FT_cons lbl e0 T1 fs1 R1 *) simpl in *.
    destruct (Nat.eqb l lbl) eqn:E.
    + (* l = lbl: head matches *)
      inversion Hpi; subst. exists e0. split; [ reflexivity | assumption ].
    + (* l <> lbl: recurse *)
      destruct (IH _ _ Hpi) as [e1 [Hlook Hty]].
      exists e1. split; [ assumption | assumption ].
  - (* FT_meth *) simpl in *.
    destruct (Nat.eqb l lbl) eqn:E.
    + inversion Hpi; subst. exists e0. split; [ reflexivity | assumption ].
    + destruct (IH _ _ Hpi) as [e1 [Hlook Hty]].
      exists e1. split; [ assumption | assumption ].
Qed.

(* ================================================================== *)
(* Inversion through conversion, and canonical forms (L7).              *)
(* ================================================================== *)

(* A value typed at an arrow type is an abstraction.  Holds at any context:
   a variable (T_Var's subject) is never a value, so that case is closed by
   inversion on [value], not by the context being empty. *)
Lemma canon_arrow : forall D G v T1 T2,
  value v -> typing D G v (typ_Arrow T1 T2) -> exists e, v = e_abs e.
Proof.
  intros D G v T1 T2 Hval Hty.
  remember (typ_Arrow T1 T2) as T eqn:HT.
  revert T1 T2 HT Hval.
  induction Hty; intros T1' T2' HT Hval;
    try discriminate;
    try solve [ subst; simpl in *; discriminate ];
    try solve [ inversion Hval ].
  - (* T_Abs *) eexists; reflexivity.
  - (* T_Conv *) subst.
    match goal with
    | H : teqD _ ?A (typ_Arrow _ _) |- _ =>
        apply teqD_sym in H; apply teqD_Arrow_inv in H;
        destruct H as [A' [B' [HeqT0 [? ?]]]]
    end.
    eapply IHHty; eauto.
Qed.

(* A value typed at a record type is a record value, and its natural row is
   equivalent to the record type's row (L7, record case). *)
Lemma canon_record : forall D G v R,
  value v -> typing D G v (typ_Record R) ->
  exists fs R0, v = e_rec fs /\ rec_value fs /\ field_typing D G fs R0 /\ req R0 (nfR D R).
Proof.
  intros D G v R Hval Hty.
  remember (typ_Record R) as T eqn:HT.
  revert R HT Hval.
  induction Hty; intros Rq HT Hval;
    try discriminate;
    try solve [ subst; simpl in *; first [ discriminate | contradiction ] ];
    try solve [ inversion Hval ].
  - (* T_Record *)
    inversion HT; subst.
    inversion Hval; subst.
    exists fs, (nfR D Rq). repeat split; auto using req_refl_ott_lemmas.
    apply field_typing_nf. assumption.
  - (* T_Obj *)
    inversion HT; subst.
    inversion Hval; subst.
    exists fs, (nfR D Rq). repeat split; auto using req_refl_ott_lemmas.
    apply field_typing_nf. assumption.
  - (* T_Conv *) subst.
    match goal with
    | H : teqD _ ?A (typ_Record _) |- _ =>
        apply teqD_sym in H; apply teqD_Record_inv in H;
        destruct H as [R' [HeqT0 Hreq]]
    end.
    destruct (IHHty R' HeqT0 Hval)
      as [fs [R1 [Hv [Hrv [Hft Hreq1]]]]].
    exists fs, R1. repeat split; auto.
    apply req_trans with (R2 := nfR D R'); [ exact Hreq1 | apply req_sym; exact Hreq ].
Qed.

(* A value typed at a recursive type is a fold.  Holds at any context, as
   [canon_arrow] does. *)
Lemma canon_mu : forall D G v B T,
  value v -> typing D G v T -> teqD D T (typ_Mu B) ->
  exists v', v = e_fold v' /\ value v' /\ typing D G v' (open_typ 0 (typ_Mu B) B).
Proof.
  intros D G v B T Hval Hty. revert Hval B.
  induction Hty; intros Hval B0 Heq;
    try solve [ inversion Hval ];
    try solve [ apply teqD_thead in Heq; simpl in Heq; discriminate ].
  - (* T_Num *) destruct T; simpl in *; try discriminate; try contradiction;
      apply teqD_thead in Heq; simpl in Heq; discriminate.
  - (* T_Conv *) apply IHHty; auto. eapply teqD_trans; eassumption.
  - (* T_Fold *) inversion Hval; subst.
    exists e. repeat split; auto.
    eapply T_Conv; [ eassumption | ].
    apply teq_unroll. exact (teqD_Mu_teq _ _ _ Heq).
Qed.

(* A value typed at a group type is a construction of one of the group's tags
   around a value.  The arguments need only be equal to a spine, and the
   payload is typed at that spine's parameters. *)
Lemma canon_grp : forall D G v w A,
  value v -> typing D G v (typ_Grp w A) ->
  exists tg v' Ts, v = e_con w tg v' /\ value v' /\ tg < length (gtags w) /\
    teqD D A (spine Ts) /\ typing D G v' (tag_payload w Ts tg).
Proof.
  intros D G v w A Hval Hty.
  remember (typ_Grp w A) as T eqn:HT.
  revert w A HT Hval.
  induction Hty; intros w0 A0 HT Hval;
    try discriminate HT; try solve [ inversion Hval ].
  - (* T_Num: a numeral never has a group type *)
    subst. simpl in *. contradiction.
  - (* T_Conv *) subst.
    match goal with
    | H : teqD _ ?B (typ_Grp _ _) |- _ =>
        apply teqD_sym in H; apply teqD_Grp_inv in H;
        destruct H as [A' [E Hq]]
    end.
    destruct (IHHty w0 A' E Hval) as [tg [v' [Ts [? [? [? [? ?]]]]]]].
    exists tg, v', Ts. repeat split; auto.
    eapply teqD_trans; eassumption.
  - (* T_Con *) inversion HT; subst. inversion Hval; subst.
    exists tg, e, Ts. repeat split; auto using teqD_refl.
Qed.

Lemma canon_grp_spine : forall D G v w Ts,
  value v -> typing D G v (typ_Grp w (spine Ts)) ->
  exists tg v', v = e_con w tg v' /\ value v' /\ tg < length (gtags w) /\
    typing D G v' (tag_payload w Ts tg).
Proof.
  intros D G v w Ts Hval Hty.
  destruct (canon_grp _ _ _ _ _ Hval Hty) as [tg [v' [Ts0 [Hv [Hv' [Hlt [Hq Ht]]]]]]].
  exists tg, v'. repeat split; auto.
  eapply T_ConvD; [ exact Ht | ].
  apply teqD_tag_payload. apply teqD_spine_inv. apply teqD_sym. exact Hq.
Qed.

(* A value at (a type equal to) a base type is a literal of that type. *)
Lemma canon_base : forall D G v T,
  value v -> typing D G v T ->
  (teqD D T typ_Int -> exists n, v = e_num n) /\
  (teqD D T typ_Float -> (exists n, v = e_num n) \/ (exists d, v = e_dec d)) /\
  (teqD D T typ_String -> exists q, v = e_str q) /\
  (teqD D T typ_Bool -> v = e_true \/ v = e_false).
Proof.
  intros D G v T Hval Hty. revert Hval.
  induction Hty; intros Hval; try solve [ inversion Hval ];
    (* a literal, a function or a record: the head type decides every clause *)
    try solve [ repeat apply conj; intros Hq; apply teqD_thead in Hq; simpl in Hq;
      first [ discriminate | (eexists; reflexivity) | (left; eexists; reflexivity)
            | (right; eexists; reflexivity) | (left; reflexivity) | (right; reflexivity) ] ].
  - (* T_Num: the type is Int, Float or a Literal variable *)
    destruct T; simpl in *; try discriminate; try contradiction;
      try (match goal with Hs : _ = _ \/ _ = _ |- _ => destruct Hs as [Hs | Hs]; discriminate Hs end);
      repeat apply conj; intros Hq; apply teqD_thead in Hq; simpl in Hq;
      first [ discriminate | (eexists; reflexivity) | (left; eexists; reflexivity) ].
  - (* T_Conv *) destruct (IHHty Hval) as [A [B [C E]]].
    repeat apply conj; intros Hq;
      [ apply A | apply B | apply C | apply E ];
      (eapply teqD_trans; [ eassumption | exact Hq ]).
Qed.

(* A value at a type variable is a numeral: only [T_Num] types a value there. *)
Lemma canon_var : forall D G v T a,
  value v -> typing D G v T -> teqD D T (typ_Var a) -> exists n, v = e_num n.
Proof.
  intros D G v T a Hval Hty. revert Hval.
  induction Hty; intros Hval Hq; try solve [ inversion Hval ];
    try solve [ apply teqD_thead in Hq; simpl in Hq; discriminate ].
  - (* T_Num *) eexists; reflexivity.
  - (* T_Conv *) apply IHHty; auto. eapply teqD_trans; eassumption.
Qed.

(* A value of type [Unit] is [unit]. *)
Lemma canon_unit : forall D G v T,
  value v -> typing D G v T -> teqD D T typ_Unit -> v = e_unit.
Proof.
  intros D G v T Hval Hty. revert Hval.
  induction Hty; intros Hval Hq; try solve [ inversion Hval ];
    try solve [ apply teqD_thead in Hq; simpl in Hq; discriminate ].
  - (* T_Num *) destruct T; simpl in *; try contradiction;
      try (destruct H0 as [H0 | H0]; discriminate H0); apply teqD_thead in Hq; simpl in Hq; discriminate.
  - apply IHHty; [ exact Hval | eapply teqD_trans; [ eassumption | exact Hq ] ].
  - reflexivity.
Qed.

(* A value of a Literal type is a numeral or a decimal. *)
Lemma canon_numeric : forall D G v A,
  value v -> typing D G v A -> sat D k_Literal A ->
  (exists n, v = e_num n) \/ (exists d, v = e_dec d).
Proof.
  intros D G v A Hv Hty Hs. destruct A; simpl in Hs; try discriminate; try contradiction;
    try (destruct Hs as [Hs | Hs]; discriminate Hs).
  - destruct (canon_base _ _ _ _ Hv Hty) as [C _]. left. exact (C (teqD_refl _ _)).
  - destruct (canon_base _ _ _ _ Hv Hty) as [_ [C _]]. exact (C (teqD_refl _ _)).
  - left. exact (canon_var _ _ _ _ _ Hv Hty (teqD_refl _ _)).
Qed.

(* Two numerals add, subtract or multiply as [Int]s, or the result is out of
   range and traps. *)
Lemma ring_nums : forall o a b,
  kind o = k_ring ->
  (exists v, bin_step o (e_num a) (e_num b) v) \/
  (exists k, bin_trap o (e_num a) (e_num b) k).
Proof.
  intros o a b Hk. destruct (in_int (ring_Z o a b)) eqn:Hr.
  - left. eexists. apply bs_ring_int; assumption.
  - right. exists trap_overflow. apply bt_ring_overflow; assumption.
Qed.

(* Two numerals divide or take a remainder as [Int]s, unless the divisor is
   zero or the quotient is out of range, which trap. *)
Lemma whole_nums : forall o a b,
  kind o = k_whole ->
  (exists v, bin_step o (e_num a) (e_num b) v) \/
  (exists k, bin_trap o (e_num a) (e_num b) k).
Proof.
  intros o a b Hk. destruct (z_is_zero b) eqn:Hz.
  - right. exists trap_div_zero. apply bt_div_zero; assumption.
  - destruct (in_int (whole_Z o a b)) eqn:Hr.
    + left. eexists. apply bs_whole; assumption.
    + right. exists trap_overflow. apply bt_whole_overflow; assumption.
Qed.

(* ---- Two values of one Eq type compare ---- *)

Lemma rec_value_lookup : forall l fs v,
  rec_value fs -> lookup_first l fs = Some v -> value v.
Proof.
  intros l fs v H. induction H as [ | l0 v0 fs0 Hv Hr IH | l0 v0 fs0 Hv Hr IH ]; simpl; intros Hl.
  - discriminate Hl.
  - destruct (Nat.eqb l l0); [ inversion Hl; subst; exact Hv | exact (IH Hl) ].
  - destruct (Nat.eqb l l0); [ inversion Hl; subst; exact Hv | exact (IH Hl) ].
Qed.

Lemma ins_label_in : forall x l ls, In x (ins_label l ls) <-> l = x \/ In x ls.
Proof.
  intros x l ls. induction ls as [ | l' ls IH ]; simpl.
  - tauto.
  - destruct (Nat.ltb l l') eqn:Hlt.
    + simpl. tauto.
    + destruct (Nat.eqb l l') eqn:Heq.
      * apply Nat.eqb_eq in Heq. subst. simpl. tauto.
      * simpl. rewrite IH. tauto.
Qed.

Lemma sort_labels_in : forall x ls, In x (sort_labels ls) <-> In x ls.
Proof.
  intros x ls. induction ls as [ | l ls IH ]; simpl.
  - tauto.
  - rewrite ins_label_in, IH. tauto.
Qed.

Lemma rec_labels_lookup : forall l fs,
  In l (rec_labels fs) -> exists v, lookup_first l fs = Some v.
Proof.
  intros l fs. unfold rec_labels. rewrite sort_labels_in.
  induction fs as [ | l0 e fs IH | l0 e fs IH ]; simpl; [ tauto | | ];
    (intros [H | H]; [ subst; rewrite Nat.eqb_refl; eauto
                     | destruct (Nat.eqb l l0); [ eauto | exact (IH H) ] ]).
Qed.

Lemma field_typing_of_lookup : forall D G fs R,
  field_typing D G fs R -> forall l v, lookup_first l fs = Some v ->
  exists T R', rm l R T R' /\ typing D G v T.
Proof.
  intros D G fs R H. induction H as [ | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH ];
    intros l v Hl; simpl in Hl.
  - discriminate Hl.
  - destruct (Nat.eqb l l1) eqn:E.
    + apply Nat.eqb_eq in E. subst. inversion Hl; subst. eexists; eexists; split; [ apply rm_ext_here | exact Hty ].
    + apply Nat.eqb_neq in E. destruct (IH _ _ Hl) as [T [R' [Hrm Hv]]].
      eexists; eexists; split; [ apply rm_ext_skip; eassumption | exact Hv ].
  - destruct (Nat.eqb l l1) eqn:E.
    + apply Nat.eqb_eq in E. subst. inversion Hl; subst. eexists; eexists; split; [ apply rm_ext_here | exact Hty ].
    + apply Nat.eqb_neq in E. destruct (IH _ _ Hl) as [T [R' [Hrm Hv]]].
      eexists; eexists; split; [ apply rm_ext_skip; eassumption | exact Hv ].
Qed.

Lemma rm_sat : forall D k R l T R',
  rm l R T R' -> rsat D k R -> sat D k T /\ rsat D k R'.
Proof.
  intros D k R l. induction R using row_ind4; intros T0 R0 Hrm Hs.
  - exfalso. eapply rm_empty_inv; eassumption.
  - exfalso. eapply rm_var_inv; eassumption.
  - simpl in Hs. destruct Hs as [Hb Hs].
    destruct (rm_ext_inv _ _ _ _ _ _ Hrm) as [[E1 [E2 E3]] | [Hne [R1 [E ->]]]].
    + subst. split; assumption.
    + destruct (IHR _ _ E Hs) as [Hb1 Hs1]. split; [ exact Hb1 | simpl; split; assumption ].
  - simpl in Hs. destruct Hs as [Hb Hs].
    destruct (rm_maybe_inv _ _ _ _ _ _ _ Hrm) as [[E1 [E2 [E3 E4]]] | [Hne [R1 [E ->]]]].
    + subst. split; [ | exact Hs ]. destruct Hb as [Hb | Hb]; [ discriminate Hb | exact Hb ].
    + destruct (IHR _ _ E Hs) as [Hb1 Hs1]. split; [ exact Hb1 | simpl; split; assumption ].
Qed.

(* Two records of one row, and a label of the first: the second has the label
   too, and both read it at one type of the row.  This is what lets two
   records written in different field orders, or with a shadowed duplicate,
   compare label by label. *)
Lemma rec_align : forall D G R fs1 fs2 R1 R2,
  rec_value fs1 -> rec_value fs2 ->
  field_typing D G fs1 R1 -> field_typing D G fs2 R2 -> req R1 R -> req R2 R ->
  forall l, In l (rec_labels fs1) ->
  exists T R' w1 w2, rm l R T R' /\
    lookup_first l fs1 = Some w1 /\ lookup_first l fs2 = Some w2 /\
    value w1 /\ value w2 /\ typing D G w1 T /\ typing D G w2 T.
Proof.
  intros D G R fs1 fs2 R1 R2 Hr1 Hr2 Hf1 Hf2 Hq1 Hq2 l Hl.
  destruct (rec_labels_lookup _ _ Hl) as [w1 E1].
  destruct (field_typing_of_lookup _ _ _ _ Hf1 _ _ E1) as [T1 [R1' [Hrm1 Hw1]]].
  destruct (rm_req _ _ Hq1 _ _ _ Hrm1) as [T' [R'' [Hrm [Ht _]]]].
  destruct (rm_req _ _ (req_sym _ _ Hq2) _ _ _ Hrm) as [T2 [R2' [Hrm2 [Ht2 _]]]].
  destruct (field_typing_lookup_rm _ _ _ _ _ _ _ Hf2 Hrm2) as [w2 [E2 Hw2]].
  exists T', R'', w1, w2. repeat split; try assumption.
  - exact (rec_value_lookup _ _ _ Hr1 E1).
  - exact (rec_value_lookup _ _ _ Hr2 E2).
  - eapply T_Conv; [ exact Hw1 | exact Ht ].
  - eapply T_Conv; [ exact Hw2 | apply teq_sym; exact Ht2 ].
Qed.

Lemma cmp_rel_rec_inv : forall fs1 fs2 c,
  cmp_rel (e_rec fs1) (e_rec fs2) c -> cr_fields (rec_labels fs1) fs1 fs2 c.
Proof.
  intros fs1 fs2 c H. inversion H; subst;
    first [ assumption | (match goal with Hf : fl_pair _ _ |- _ => inversion Hf end)
          | (simpl in *; discriminate) ].
Qed.

Lemma cmp_rel_con_inv : forall w tg1 tg2 a b c,
  cmp_rel (e_con w tg1 a) (e_con w tg2 b) c ->
  (tg1 = tg2 /\ cmp_rel a b c) \/ (tg1 < tg2 /\ c = Lt) \/ (tg2 < tg1 /\ c = Gt).
Proof.
  intros w tg1 tg2 a b c H.
  remember (e_con w tg1 a) as x eqn:Ex. remember (e_con w tg2 b) as y eqn:Ey.
  destruct H; try discriminate.
  - subst. match goal with Hf : fl_pair _ _ |- _ => inversion Hf end.
  - subst. match goal with Hb : val_bool (e_con _ _ _) = _ |- _ => discriminate Hb end.
  - injection Ex as E1 E2 E3. injection Ey as F1 F2 F3. subst. left. split; [ reflexivity | assumption ].
  - injection Ex as E1 E2 E3. injection Ey as F1 F2 F3. subst. right; left. split; [ assumption | reflexivity ].
  - injection Ex as E1 E2 E3. injection Ey as F1 F2 F3. subst. right; right. split; [ assumption | reflexivity ].
Qed.

Lemma cr_fields_total : forall labs fs1 fs2,
  (forall l, In l labs -> exists v1 v2 c,
     lookup_first l fs1 = Some v1 /\ lookup_first l fs2 = Some v2 /\ cmp_rel v1 v2 c) ->
  exists c, cr_fields labs fs1 fs2 c.
Proof.
  intros labs fs1 fs2. induction labs as [ | l labs IH ]; intros H.
  - exists Eq. apply cf_nil.
  - destruct (H l (or_introl eq_refl)) as [v1 [v2 [c1 [E1 [E2 Hc]]]]].
    destruct (IH (fun l' Hin => H l' (or_intror Hin))) as [c Hf].
    destruct c1.
    + exists c. eapply cf_eq; eassumption.
    + exists Lt. eapply cf_ne; [ exact E1 | exact E2 | exact Hc | discriminate ].
    + exists Gt. eapply cf_ne; [ exact E1 | exact E2 | exact Hc | discriminate ].
Qed.

(* ------------------------------------------------------------------ *)
(* Comparison is total on values of an Eq type.  Tag groups and recursive *)
(* types do not shrink the type across their recursive slot, so the       *)
(* induction is on the size of the first value.                           *)
(* ------------------------------------------------------------------ *)

Fixpoint vsize (e : exp) : nat :=
  match e with
  | e_fold v => S (vsize v)
  | e_con _ _ v => S (vsize v)
  | e_rec fs => S (fsize fs)
  | _ => 1
  end
with fsize (fs : fields) : nat :=
  match fs with
  | fs_nil => 0
  | fs_cons _ e fs' => vsize e + fsize fs'
  | fs_meth _ e fs' => vsize e + fsize fs'
  end.

Lemma lookup_first_vsize : forall l fs w,
  lookup_first l fs = Some w -> vsize w <= fsize fs.
Proof.
  intros l fs. induction fs as [ | l' e fs IH | l' e fs IH ]; simpl; intros w H.
  - discriminate.
  - destruct (Nat.eqb l l'); [ inversion H; subst; lia | specialize (IH _ H); lia ].
  - destruct (Nat.eqb l l'); [ inversion H; subst; lia | specialize (IH _ H); lia ].
Qed.

(* An [Eq] type stays [Eq] when a bound index is replaced by an [Eq] type. *)
Lemma sat_open_mut : forall D U,
  sat D k_Eq U ->
  (forall T, (forall n, sat D k_Eq T -> sat D k_Eq (open_typ n U T)) /\
             (forall n w j, spine_sat D w j T -> spine_sat D w j (open_typ n U T))) /\
  (forall R n, rsat D k_Eq R -> rsat D k_Eq (open_row n U R)).
Proof.
  intros D U HU. apply typ_row_mutind; simpl; intros.
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - destruct H as [H1 _], H0 as [_ H0]. split; [ intros; assumption | ].
    intros n w j [Hu Hs]. split; [ intros Hc; exact (H1 n (Hu Hc)) | exact (H0 n w (S j) Hs) ].
  - split; [ intros n; exact (H n) | intros; contradiction ].
  - split; intros; first [ assumption | contradiction ].
  - split; [ | intros; contradiction ]. intros n Hs.
    destruct (lt_eq_lt_dec i n) as [[Hlt | Heq] | Hgt]; simpl; assumption.
  - split; [ intros n Hs; exact (proj1 H (S n) Hs) | intros; contradiction ].
  - split; [ intros n Hs; exact (proj2 H n w 0 Hs) | intros; contradiction ].
  - exact I.
  - assumption.
  - destruct H1 as [H1 H2]. split; [ exact (proj1 H n H1) | exact (H0 n H2) ].
  - destruct H2 as [[Hp | Hs] Hq]; split;
      [ left; rewrite Hp; reflexivity | exact (H1 n Hq)
      | right; exact (proj1 H0 n Hs) | exact (H1 n Hq) ].
Qed.

Lemma sat_eq_unroll : forall D B,
  sat D k_Eq (typ_Mu B) -> sat D k_Eq (open_typ 0 (typ_Mu B) B).
Proof.
  intros D B H. exact (proj1 (proj1 (sat_open_mut D (typ_Mu B) H) B) 0 H).
Qed.

Lemma spine_sat_nth : forall D w As j,
  spine_sat D w j (spine As) -> forall i,
  (exists cs, In cs (gtags w) /\ In (6 + (j + i)) cs) -> sat D k_Eq (nth i As typ_Unit).
Proof.
  intros D w As. induction As as [ | T As IH ]; intros j Hs i Hu.
  - destruct i; simpl; right; reflexivity.
  - simpl in Hs. destruct Hs as [Hh Ht]. destruct i as [ | i ]; simpl.
    + apply Hh. rewrite Nat.add_0_r in Hu. exact Hu.
    + apply (IH (S j) Ht i). replace (6 + (S j + i)) with (6 + (j + S i)) by lia. exact Hu.
Qed.

Lemma sat_slot : forall D w As c,
  sat D k_Eq (typ_Grp w (spine As)) -> (exists cs, In cs (gtags w) /\ In c cs) ->
  sat D k_Eq (slot_ty w As c).
Proof.
  intros D w As c Hg Hu. unfold slot_ty.
  destruct c as [ | [ | [ | [ | [ | [ | c ] ] ] ] ] ];
    first [ exact Hg | exact I | (right; reflexivity) | idtac ].
  simpl. rewrite Nat.sub_0_r. exact (spine_sat_nth D w As 0 Hg c Hu).
Qed.

Lemma rsat_slots : forall D w As cs i,
  sat D k_Eq (typ_Grp w (spine As)) -> (forall c, In c cs -> exists cs', In cs' (gtags w) /\ In c cs') ->
  rsat D k_Eq (slots_row w As i cs).
Proof.
  intros D w As cs. induction cs as [ | c cs IH ]; intros i Hg Hu; simpl.
  - exact I.
  - split.
    + apply sat_slot; [ exact Hg | apply Hu; left; reflexivity ].
    + apply IH; [ exact Hg | intros c' Hc'; apply Hu; right; exact Hc' ].
Qed.

Lemma sat_tag_payload : forall D w As tg,
  sat D k_Eq (typ_Grp w (spine As)) -> tg < length (gtags w) ->
  sat D k_Eq (tag_payload w As tg).
Proof.
  intros D w As tg Hg Hlt. unfold tag_payload.
  destruct (nth_error (gtags w) tg) as [cs | ] eqn:E; [ | right; reflexivity ].
  unfold payload_ty. destruct cs as [ | c cs ]; [ right; reflexivity | ].
  change (rsat D k_Eq (slots_row w As 0 (c :: cs))). apply rsat_slots; [ exact Hg | ].
  intros c' Hc'. exists (c :: cs). split; [ eapply nth_error_In; exact E | exact Hc' ].
Qed.

Lemma teq_spine_exists : forall Ts A,
  teq A (spine Ts) -> exists As, A = spine As /\ Forall2 teq As Ts.
Proof.
  induction Ts as [ | T Ts IH ]; intros A H; simpl in H.
  - apply teq_sym in H. apply teq_Unit_inv in H. subst. exists nil. split; constructor.
  - apply teq_sym in H. apply teq_Arrow_inv in H. destruct H as [A1 [A2 [E [H1 H2]]]]. subst.
    destruct (IH A2 (teq_sym _ _ H2)) as [As [E Hf]]. subst.
    exists (A1 :: As). split; [ reflexivity | constructor; [ apply teq_sym; exact H1 | exact Hf ] ].
Qed.

Lemma forall2_nf_teqD : forall D Ts As,
  Forall2 teq As (map (nfT D) Ts) -> Forall2 (teqD D) Ts As.
Proof.
  intros D Ts. induction Ts as [|T Ts IH]; intros As Hf; simpl in Hf;
    inversion Hf as [|a b As' Ts' Hh Ht E1 E2]; subst; constructor.
  - unfold teqD. apply teq_sym. pose proof (proj1 teq_nf_mut _ _ Hh D) as Hn.
    rewrite nfT_idem in Hn. exact Hn.
  - apply IH. exact Ht.
Qed.

Lemma teqD_spine_exists : forall D Ts A,
  teqD D A (spine Ts) -> exists As, nfT D A = spine As /\ Forall2 (teqD D) Ts As.
Proof.
  intros D Ts A H. unfold teqD in H. rewrite nfT_spine in H.
  destruct (teq_spine_exists _ _ H) as [As [E Hf]]. exists As.
  exact (conj E (forall2_nf_teqD _ _ _ Hf)).
Qed.

(* No value has a bound index for its type. *)
Lemma canon_bvar : forall D G v T,
  value v -> typing D G v T -> thead_tag T = 8 -> False.
Proof.
  intros D G v T Hval Hty. revert Hval. induction Hty; intros Hval Hh;
    try solve [ inversion Hval ];
    try solve [ simpl in Hh; discriminate ].
  - destruct T; simpl in Hh; try discriminate.
    match goal with Hs : sat _ k_Literal _ |- _ =>
      simpl in Hs; destruct Hs as [Hs | Hs]; discriminate Hs end.
  - apply IHHty; [ exact Hval | ].
    match goal with Hq : teqD _ _ _ |- _ => rewrite (teqD_thead _ _ _ Hq) end. exact Hh.
Qed.

Lemma cmp_total_size : forall n D G T v1 v2,
  vsize v1 < n -> sat D k_Eq T -> value v1 -> value v2 ->
  typing D G v1 T -> typing D G v2 T -> exists c, cmp_rel v1 v2 c.
Proof.
  induction n as [ | n IH ]; intros D G T v1 v2 Hn; [ lia | ].
  intros Hs Hv1 Hv2 H1 H2.
  destruct T as [ | | | | | T1 T2 | R | a | i | B | w A ].
  - (* Int *)
    destruct (canon_base _ _ _ _ Hv1 H1) as [C1 _]. destruct (C1 (teq_refl_ott_lemmas _)) as [a ->].
    destruct (canon_base _ _ _ _ Hv2 H2) as [C2 _]. destruct (C2 (teq_refl_ott_lemmas _)) as [b ->].
    eexists. apply cr_int.
  - (* Float *)
    destruct (canon_base _ _ _ _ Hv1 H1) as [_ [C1 _]].
    destruct (canon_base _ _ _ _ Hv2 H2) as [_ [C2 _]].
    destruct (C1 (teq_refl_ott_lemmas _)) as [[a ->] | [x ->]]; destruct (C2 (teq_refl_ott_lemmas _)) as [[b ->] | [y ->]];
      first [ (eexists; apply cr_int) | (exists Eq; apply cr_float; constructor) ].
  - (* Bool *)
    destruct (canon_base _ _ _ _ Hv1 H1) as [_ [_ [_ C1]]].
    destruct (canon_base _ _ _ _ Hv2 H2) as [_ [_ [_ C2]]].
    destruct (C1 (teq_refl_ott_lemmas _)) as [-> | ->]; destruct (C2 (teq_refl_ott_lemmas _)) as [-> | ->];
      (eexists; eapply cr_bool; reflexivity).
  - (* Unit *)
    rewrite (canon_unit _ _ _ _ Hv1 H1 (teq_refl_ott_lemmas _)), (canon_unit _ _ _ _ Hv2 H2 (teq_refl_ott_lemmas _)).
    eexists. apply cr_unit.
  - (* String *)
    destruct (canon_base _ _ _ _ Hv1 H1) as [_ [_ [C1 _]]]. destruct (C1 (teq_refl_ott_lemmas _)) as [p ->].
    destruct (canon_base _ _ _ _ Hv2 H2) as [_ [_ [C2 _]]]. destruct (C2 (teq_refl_ott_lemmas _)) as [q ->].
    eexists. apply cr_str.
  - (* Arrow *)
    discriminate Hs.
  - (* Record: the labels of the first record, each read in both *)
    destruct (canon_record _ _ _ _ Hv1 H1) as [fs1 [Rf1 [-> [Hr1 [Hf1 Hq1]]]]].
    destruct (canon_record _ _ _ _ Hv2 H2) as [fs2 [Rf2 [-> [Hr2 [Hf2 Hq2]]]]].
    assert (Hs' : rsat D k_Eq (nfR D R)) by (apply rsat_nf; exact Hs).
    assert (Hall : forall l, In l (rec_labels fs1) -> exists w1 w2 c,
              lookup_first l fs1 = Some w1 /\ lookup_first l fs2 = Some w2 /\ cmp_rel w1 w2 c).
    { intros l Hl.
      destruct (rec_align _ _ _ _ _ _ _ Hr1 Hr2 Hf1 Hf2 Hq1 Hq2 l Hl)
        as [T' [R'' [w1 [w2 [Hrm [E1 [E2 [Hw1 [Hw2 [Ht1 Ht2]]]]]]]]]].
      destruct (rm_sat D k_Eq _ _ _ _ Hrm Hs') as [Hst _].
      pose proof (lookup_first_vsize _ _ _ E1) as Hsz. simpl in Hn.
      destruct (IH D G T' w1 w2 ltac:(lia) Hst Hw1 Hw2 Ht1 Ht2) as [c Hc].
      exists w1, w2, c. auto. }
    destruct (cr_fields_total _ _ _ Hall) as [c Hf].
    exists c. apply cr_rec. exact Hf.
  - (* Var: a value at a variable's type is a numeral *)
    destruct (canon_var _ _ _ _ _ Hv1 H1 (teq_refl_ott_lemmas _)) as [n1 ->].
    destruct (canon_var _ _ _ _ _ Hv2 H2 (teq_refl_ott_lemmas _)) as [n2 ->].
    eexists. apply cr_int.
  - (* Bvar *)
    exfalso. exact (canon_bvar _ _ _ _ Hv1 H1 eq_refl).
  - (* Mu: compare what the folds hold *)
    destruct (canon_mu _ _ _ _ _ Hv1 H1 (teq_refl_ott_lemmas _)) as [u1 [-> [Hu1 Hy1]]].
    destruct (canon_mu _ _ _ _ _ Hv2 H2 (teq_refl_ott_lemmas _)) as [u2 [-> [Hu2 Hy2]]].
    simpl in Hn.
    destruct (IH D G _ u1 u2 ltac:(lia) (sat_eq_unroll _ _ Hs) Hu1 Hu2 Hy1 Hy2) as [c Hc].
    exists c. apply cr_fold. exact Hc.
  - (* Grp: tags by position, then payload *)
    destruct (canon_grp _ _ _ _ _ Hv1 H1) as [tg1 [u1 [Ts1 [-> [Hu1 [Hl1 [Hq1 Hy1]]]]]]].
    destruct (canon_grp _ _ _ _ _ Hv2 H2) as [tg2 [u2 [Ts2 [-> [Hu2 [Hl2 [Hq2 Hy2]]]]]]].
    destruct (teqD_spine_exists _ _ _ Hq1) as [As [Ea Hf1]].
    destruct (teqD_spine_exists _ _ _ Hq2) as [As2 [Eb Hf2]].
    assert (Es : spine As2 = spine As) by (rewrite <- Ea, <- Eb; reflexivity).
    apply spine_inj in Es. subst As2.
    assert (Hg : sat D k_Eq (typ_Grp w (spine As))).
    { pose proof (proj2 (sat_nf D k_Eq (typ_Grp w A)) Hs) as H0. cbn [nfT] in H0.
      rewrite Ea in H0. exact H0. }
    destruct (Nat.lt_trichotomy tg1 tg2) as [Hlt | [Heq | Hgt]].
    + eexists. apply cr_con_lt. exact Hlt.
    + subst tg2. simpl in Hn.
      assert (Hy1' : typing D G u1 (tag_payload w As tg1))
        by (eapply T_ConvD; [ exact Hy1 | apply teqD_tag_payload; exact Hf1 ]).
      assert (Hy2' : typing D G u2 (tag_payload w As tg1))
        by (eapply T_ConvD; [ exact Hy2 | apply teqD_tag_payload; exact Hf2 ]).
      destruct (IH D G _ u1 u2 ltac:(lia) (sat_tag_payload _ _ _ _ Hg Hl1) Hu1 Hu2 Hy1' Hy2')
        as [c Hc].
      exists c. apply cr_con_eq. exact Hc.
    + eexists. apply cr_con_gt. exact Hgt.
Qed.

(* Two values of one type that satisfies Eq compare to some result.  The type
   may hold variables: a value at a variable's type is a numeral. *)
Lemma cmp_total : forall D G A v1 v2,
  sat D k_Eq A -> value v1 -> value v2 ->
  typing D G v1 A -> typing D G v2 A -> exists c, cmp_rel v1 v2 c.
Proof.
  intros D G A v1 v2 Hs Hv1 Hv2 H1 H2.
  exact (cmp_total_size (S (vsize v1)) D G A v1 v2 (Nat.lt_succ_diag_r _) Hs Hv1 Hv2 H1 H2).
Qed.

(* An operator applied to two values of the types its signature wants either
   computes a value or raises a defined error. *)
Lemma bin_progress_scalar : forall D G o v1 v2 A B R,
  bin_sig D o A B R -> value v1 -> value v2 ->
  typing D G v1 A -> typing D G v2 B -> (forall R0, A <> typ_Record R0) ->
  (exists v, bin_step o v1 v2 v) \/ (exists k, bin_trap o v1 v2 k).
Proof.
  intros D G o v1 v2 A B R Hs Hv1 Hv2 H1 H2 HnR.
  assert (Hint : forall v, value v -> typing D G v typ_Int -> exists a, v = e_num a)
    by (intros v Hv Hty; destruct (canon_base _ _ _ _ Hv Hty) as [C _]; exact (C (teq_refl_ott_lemmas _))).
  assert (Hflt : forall v, value v -> typing D G v typ_Float ->
                 (exists n, v = e_num n) \/ (exists d, v = e_dec d))
    by (intros v Hv Hty; destruct (canon_base _ _ _ _ Hv Hty) as [_ [C _]]; exact (C (teq_refl_ott_lemmas _))).
  destruct Hs as [ D0 o A Hk Hsat | D0 A Hsat | D0 o A Hk Hsat | D0 o B Hk HB ].
  - (* [+ - *] on two numbers of one Numeric type *)
    destruct A; simpl in Hsat; try discriminate; try (exfalso; eapply HnR; reflexivity);
      try (destruct Hsat as [Hsat | Hsat]; discriminate Hsat); try contradiction.
    + (* Int: in range it steps, out of range it traps *)
      destruct (Hint _ Hv1 H1) as [a ->]. destruct (Hint _ Hv2 H2) as [b ->].
      apply ring_nums; assumption.
    + (* Float: two numerals step as Ints; with a decimal, any Float *)
      destruct (Hflt _ Hv1 H1) as [[a ->] | [x ->]]; destruct (Hflt _ Hv2 H2) as [[b ->] | [y ->]].
      * apply ring_nums; assumption.
      * left. exists (e_dec 0). apply bs_float; [ left; assumption | constructor ].
      * left. exists (e_dec 0). apply bs_float; [ left; assumption | constructor ].
      * left. exists (e_dec 0). apply bs_float; [ left; assumption | constructor ].
    + (* a Numeric variable: a value there is a numeral *)
      destruct (canon_var _ _ _ _ _ Hv1 H1 (teq_refl_ott_lemmas _)) as [n1 ->].
      destruct (canon_var _ _ _ _ _ Hv2 H2 (teq_refl_ott_lemmas _)) as [n2 ->].
      apply ring_nums; assumption.
  - (* [/] on two Floats: any Float, a zero divisor included *)
    destruct A; simpl in Hsat; try contradiction; try (exfalso; eapply HnR; reflexivity);
      try (destruct Hsat as [Hsat | Hsat]; discriminate Hsat); try discriminate Hsat.
    + destruct (Hflt _ Hv1 H1) as [[a ->] | [x ->]]; destruct (Hflt _ Hv2 H2) as [[b ->] | [y ->]];
        left; exists (e_dec 0).
      * apply bs_quot_num; reflexivity.
      * apply bs_float; [ right; reflexivity | constructor ].
      * apply bs_float; [ right; reflexivity | constructor ].
      * apply bs_float; [ right; reflexivity | constructor ].
    + destruct (canon_var _ _ _ _ _ Hv1 H1 (teq_refl_ott_lemmas _)) as [n1 ->].
      destruct (canon_var _ _ _ _ _ Hv2 H2 (teq_refl_ott_lemmas _)) as [n2 ->].
      left. exists (e_dec 0). apply bs_quot_num; reflexivity.
  - (* [//] and [%] on two numbers of one Numeric type *)
    destruct A; simpl in Hsat; try discriminate; try (exfalso; eapply HnR; reflexivity);
      try (destruct Hsat as [Hsat | Hsat]; discriminate Hsat); try contradiction.
    + (* Int: a zero divisor traps, and so does a quotient out of range *)
      destruct (Hint _ Hv1 H1) as [a ->]. destruct (Hint _ Hv2 H2) as [b ->].
      apply whole_nums; assumption.
    + (* Float: two numerals step as Ints; with a decimal, any Float *)
      destruct (Hflt _ Hv1 H1) as [[a ->] | [x ->]]; destruct (Hflt _ Hv2 H2) as [[b ->] | [y ->]].
      * apply whole_nums; assumption.
      * left. exists (e_dec 0). apply bs_whole_float; [ assumption | constructor ].
      * left. exists (e_dec 0). apply bs_whole_float; [ assumption | constructor ].
      * left. exists (e_dec 0). apply bs_whole_float; [ assumption | constructor ].
    + (* a Numeric variable: a value there is a numeral *)
      destruct (canon_var _ _ _ _ _ Hv1 H1 (teq_refl_ott_lemmas _)) as [n1 ->].
      destruct (canon_var _ _ _ _ _ Hv2 H2 (teq_refl_ott_lemmas _)) as [n2 ->].
      apply whole_nums; assumption.
  - (* a comparison of two values of one Eq type *)
    destruct (cmp_total _ _ _ _ _ HB Hv1 Hv2 H1 H2) as [c Hc].
    left. eexists. apply bs_cmp; [ exact Hk | exact Hc ].
Qed.

(* An operator applied to two values of the types its signature wants either
   computes a value, raises a defined error, or, on two records, steps to the
   record of the operator applied field by field ([st_binrec]): the two
   records' rows are equivalent to one numeric row, so every field of the first
   finds a field of the second. *)
Lemma bin_progress : forall {G0 : ctx} D G o v1 v2 A B R,
  bin_sig D o A B R -> value v1 -> value v2 ->
  typing D G v1 A -> typing D G v2 B ->
  (exists v, bin_step o v1 v2 v) \/ (exists k, bin_trap o v1 v2 k)
  \/ (exists e, @hstep G0 (e_bin v1 o v2) e).
Proof.
  intros G0 D G o v1 v2 A B R Hs Hv1 Hv2 H1 H2.
  destruct A as [ | | | | | | R0 | | | | ];
    try (destruct (bin_progress_scalar _ _ _ _ _ _ _ _ Hs Hv1 Hv2 H1 H2
           (fun R0 H => ltac:(discriminate H))) as [Hb | Hb]; [ left | right; left ]; exact Hb).
  destruct (kind_cmp_dec o) as [Hc | Hnc].
  - (* two records compare, field by field *)
    inversion Hs; subst; try (simpl in Hc; discriminate Hc); try congruence.
    match goal with HB : sat D k_Eq _ |- _ =>
      destruct (cmp_total _ _ _ _ _ HB Hv1 Hv2 H1 H2) as [c Hcmp] end.
    left. eexists. apply bs_cmp; [ exact Hc | exact Hcmp ].
  - destruct (bin_sig_record _ _ _ _ _ Hnc Hs) as [-> [_ Hrow]].
  destruct (canon_record _ _ _ _ Hv1 H1) as [fs1 [Rf1 [-> [Hr1 [Hf1 Hq1]]]]].
  destruct (canon_record _ _ _ _ Hv2 H2) as [fs2 [Rf2 [-> [Hr2 [Hf2 Hq2]]]]].
  destruct (zip_typing _ _ o _ _ (field_typing_fs_plain _ _ _ _ Hf1) (no_meth_plain fs1) _ _ _
              (field_typing_fs_plain _ _ _ _ Hf2) Hq1 Hq2 (row_sig_nf _ _ _ Hrow)) as [fs [Ro [Hz _]]].
  right. right. exists (e_rec fs). apply st_binrec; assumption.
Qed.
