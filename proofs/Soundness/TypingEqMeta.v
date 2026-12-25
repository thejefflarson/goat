(* Progress for [typing_eq] (the counterpart of the first half of Soundness/Meta.v):
   regularity, canonical forms through [geq_conv_eq] conversions, and the progress
   theorem, with the inversion lemmas the preservation proof uses.

   The proofs are those of Soundness/Meta.v, with the conversion [teqD] replaced by
   [geq_conv_eq] (Calculus/ConvEq.v).  A head is read off a conversion through [hnf],
   so a canonical form for a type that unrolls to a record, an arrow or a group
   does not depend on the recursive type it came from.  A record's row is read
   through [record_retype] (Calculus/TypingEqRecord.v).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Presence.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Calculus.TypingEqRecord.
Require Import Stdlib.Lists.List.
From Stdlib Require Import Lia.

(* ================================================================== *)
(* L4 (part): every typeable term is locally closed (regularity).       *)
(* ================================================================== *)

Lemma typing_regular_mut_q :
  (forall D G e T, typing_eq D G e T -> lc e) /\
  (forall D G fs R, field_typing_eq D G fs R -> lcf fs).
Proof.
  apply typing_eq_field_mutind; unfold lc, lcf.
  - (* TQ_Var *) intros; simpl; auto.
  - (* TQ_Num *) intros; simpl; auto.
  - (* TQ_Dec *) intros; simpl; auto.
  - (* TQ_True *) intros; simpl; auto.
  - (* TQ_False *) intros; simpl; auto.
  - (* TQ_Abs *) intros L D G e T1 T2 Hpre IH; simpl.
    pick fresh x for L.
    apply (lc_at_open_inv e 0 x). unfold open_exp_wrt_exp in IH. apply IH; auto.
  - (* TQ_App *) intros D G e1 e2 T1 T2 Hty1 IH1 Hty2 IH2; simpl; split; assumption.
  - (* TQ_Let *) intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp Hty1 IH1 Hpre IH2; simpl; split.
    + assumption.
    + pick fresh x for L.
      apply (lc_at_open_inv e2 0 x). unfold open_exp_wrt_exp in IH2. apply IH2; auto.
  - (* TQ_LetMono *) intros L D G e1 e2 T1 T2 Hty1 IH1 Hpre IH2; simpl; split.
    + assumption.
    + pick fresh x for L.
      apply (lc_at_open_inv e2 0 x). unfold open_exp_wrt_exp in IH2. apply IH2; auto.
  - (* TQ_Letrec *) intros L D G fs e2 R T k rk Hfg Hfs IHfs Hpre IH2; simpl; split.
    + pick fresh p for L.
      apply (lcf_at_open_inv fs 0 p). unfold open_fields_wrt_exp in IHfs. apply IHfs; auto.
    + pick fresh p for L.
      apply (lc_at_open_inv e2 0 p). unfold open_exp_wrt_exp in IH2. apply IH2; auto.
  - (* TQ_Record *) intros D G fs R Hft IH Hnm Hd; simpl; assumption.
  - (* TQ_Obj *) intros D G fs R Rt Hft IH Hms Hd; simpl; assumption.
  - (* TQ_Proj *) intros D G e l T R Hty IH; simpl; assumption.
  - (* TQ_Conv_teq *) intros D G e T T' Hty IH Hteq; simpl; assumption.
  - (* TQ_Unit *) intros; simpl; auto.
  - (* TQ_Str *) intros; simpl; auto.
  - (* TQ_If *) intros D G e1 e2 e3 T Ht1 IH1 Ht2 IH2 Ht3 IH3; simpl; auto.
  - (* TQ_ToFloat *) intros D G e A Ht IH Hs; simpl; assumption.
  - (* TQ_Bin *) intros D G e1 o e2 A B R Ht1 IH1 Ht2 IH2 Hs; simpl; auto.
  - (* TQ_Spread *) intros D G e1 l e2 P T R Ht1 IH1 Ht2 IH2; simpl; split; assumption.
  - (* TQ_SpreadL *) intros D G e1 l e2 T R Ht1 IH1 Hl Ht2 IH2; simpl; split; assumption.
  - (* TQ_Restrict *) intros D G e l R0 T R Ht IH Hrm; simpl; assumption.
  - (* TQ_Con *) intros D G w tg e Ts Hlt Ht IH; simpl; assumption.
  - (* TQ_Match: the scrutinee is closed by its own derivation; each arm
       is closed under its binder because opening it at a fresh variable is
       (the usual cofinite step_equi), and the else is closed outright. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef; simpl; split.
    + exact IHe.
    + apply lca_of_find.
      * exact (proj1 Hwf).
      * intros tg b Hf. pick fresh x for L.
        apply (lc_at_open_inv b 0 x). unfold open_exp_wrt_exp in IHarm.
        apply (IHarm tg b Hf x); auto.
      * exact IHdef.
  - (* FQ_nil_typing_eq *) intros; simpl; auto.
  - (* FQ_cons_typing_eq *) intros D G l e T fs R Hty IH1 Hft IH2; simpl; split; assumption.
  - (* FQ_meth *) intros D G l e T fs R Hty IH1 Hft IH2; simpl; split; assumption.
Qed.

Lemma typing_regular_q : forall D G e T, typing_eq D G e T -> lc e.
Proof. apply typing_regular_mut_q. Qed.

Lemma field_typing_eq_regular : forall D G fs R, field_typing_eq D G fs R -> lcf fs.
Proof. apply typing_regular_mut_q. Qed.

(* ================================================================== *)
(* Record field lookup matches the row's per-label projection: the first *)
(* [l]-field of a well-typed record spine exists exactly when the row     *)
(* carries [l], and its value has the first [l]-field type.  This is the    *)
(* term-level bridge to L3/L7 for the record cases.                        *)
(* ================================================================== *)

Lemma field_lookup_some_q : forall D G fs R l T rest,
  field_typing_eq D G fs R ->
  pi l R = T :: rest ->
  exists e, lookup_first l fs = Some e /\ typing_eq D G e T.
Proof.
  intros D G fs R l T rest Hft. revert T rest.
  induction Hft as [D0 G0 Hu | D0 G0 lbl e0 T1 fs1 R1 Hty0 Hft1 IH | D0 G0 lbl e0 T1 fs1 R1 Hty0 Hft1 IH];
    intros T0 rest Hpi.
  - (* FQ_nil_typing_eq: R = row_Empty, pi = nil *) simpl in Hpi. discriminate.
  - (* FQ_cons_typing_eq lbl e0 T1 fs1 R1 *) simpl in *.
    destruct (Nat.eqb l lbl) eqn:E.
    + (* l = lbl: head matches *)
      inversion Hpi; subst. exists e0. split; [ reflexivity | assumption ].
    + (* l <> lbl: recurse *)
      destruct (IH _ _ Hpi) as [e1 [Hlook Hty]].
      exists e1. split; [ assumption | assumption ].
  - (* FQ_meth *) simpl in *.
    destruct (Nat.eqb l lbl) eqn:E.
    + inversion Hpi; subst. exists e0. split; [ reflexivity | assumption ].
    + destruct (IH _ _ Hpi) as [e1 [Hlook Hty]].
      exists e1. split; [ assumption | assumption ].
Qed.

(* ================================================================== *)
(* Inversion through conversion, and canonical forms (L7).              *)
(* ================================================================== *)

(* A value typed at an arrow type is an abstraction.  Holds at any context:
   a variable (TQ_Var's subject) is never a value, so that case is closed by
   inversion on [value], not by the context being empty. *)

Lemma field_typing_eq_nf_q : forall D G fs R,
  field_typing_eq D G fs R -> field_typing_eq D G fs (nfR D R).
Proof.
  intros D G fs R H. induction H.
  - apply FQ_nil_typing_eq; assumption.
  - rewrite nfR_ext. apply FQ_cons_typing_eq; [ | assumption ].
    eapply TQ_ConvD; [ eassumption | apply teqD_nf ].
  - rewrite nfR_ext. apply FQ_meth; [ | assumption ].
    eapply TQ_ConvD; [ eassumption | apply teqD_nf ].
Qed.


Lemma field_typing_eq_nf : forall D G fs R, field_typing_eq D G fs R -> field_typing_eq D G fs (nfR D R).
Proof. exact field_typing_eq_nf_q. Qed.

Lemma field_typing_eq_fs_plain : forall D G fs R,
  field_typing_eq D G fs R -> field_typing_eq D G (fs_plain fs) R.
Proof. intros D G fs R H. induction H; simpl; auto. Qed.
Lemma field_typing_eq_plain_spine : forall D G fs R,
  field_typing_eq D G fs R -> plain_spine R = true.
Proof. intros D G fs R H. induction H; simpl; auto. Qed.
Lemma TQ_rec_ok : forall D G fs R,
  field_typing_eq D G fs R -> rec_ok fs R -> NoDup (fs_labels fs) -> typing_eq D G (e_rec fs) (typ_Record R).
Proof.
  intros D G fs R Hf [H | [Rt H]] Hd; [ apply TQ_Record | eapply TQ_Obj ]; eauto.
Qed.
(* ================================================================== *)
(* Canonical forms (L7), through [geq_conv_eq] conversions.                      *)
(* ================================================================== *)

Ltac clash_typing_eq_meta Hg :=
  exfalso; pose proof (geq_clash _ _ _ Hg I I) as ?E; simpl in *; discriminate.

Lemma canon_hnf_q : forall D G v T,
  value v -> typing_eq D G v T -> exists H, hnf T H /\ typing_eq D G v H.
Proof.
  intros D G v T Hval Hty. revert Hval.
  induction Hty; intros Hval;
    try solve [ inversion Hval ];
    try solve [ eexists; split; [ apply hnf_here; exact I | econstructor; eauto ] ].
  - assert (Hn : nmu T) by (destruct T; simpl in *; try exact I; try contradiction;
                            try (destruct H0 as [H0 | H0]; discriminate H0)).
    exists T. split; [ apply hnf_here; exact Hn | apply TQ_Num; assumption ].
  - destruct (IHHty Hval) as (H0 & Hh0 & Ht0).
    destruct (hnf_geq_head _ _ _ _ H Hh0) as (H' & Hh' & Hg).
    exists H'. split; [ exact Hh' | eapply TQ_Conv; eassumption ].
Qed.

Lemma canon_arrow_q : forall D G v T A B,
  value v -> typing_eq D G v T -> geq_conv_eq D T (typ_Arrow A B) -> exists e, v = e_abs e.
Proof.
  intros D G v T A B Hval Hty. revert A B Hval.
  induction Hty; intros A0 B0 Hval Hg;
    try solve [ inversion Hval ];
    try solve [ clash_typing_eq_meta Hg ].
  - exfalso. destruct T; simpl in *; try contradiction;
      try (destruct H0 as [H1 | H1]; discriminate H1); clash_typing_eq_meta Hg.
  - eexists; reflexivity.
  - eapply IHHty; [ exact Hval | eapply geq_trans; eassumption ].
Qed.

Lemma canon_record_q : forall D G v T R,
  value v -> typing_eq D G v T -> geq_conv_eq D T (typ_Record R) ->
  exists fs R0 R', v = e_rec fs /\ rec_value fs /\ field_typing_eq D G fs R0
    /\ settled R R' /\ req R0 (nfR D R').
Proof.
  intros D G v T R Hval Hty. revert R Hval.
  induction Hty; intros Rq Hval Hg;
    try solve [ inversion Hval ];
    try solve [ clash_typing_eq_meta Hg ].
  - exfalso. destruct T; simpl in *; try contradiction;
      try (destruct H0 as [H1 | H1]; discriminate H1); clash_typing_eq_meta Hg.
  - inversion Hval; subst.
    destruct (record_retype _ _ _ _ _ H Hg) as (R' & Rm & Hs & Hf & Hq).
    exists fs, (nfR D Rm), R'. repeat split; auto using field_typing_eq_nf_q.
    apply req_reqD. exact Hq.
  - inversion Hval; subst.
    destruct (record_retype _ _ _ _ _ H Hg) as (R' & Rm & Hs & Hf & Hq).
    exists fs, (nfR D Rm), R'. repeat split; auto using field_typing_eq_nf_q.
    apply req_reqD. exact Hq.
  - eapply IHHty; [ exact Hval | eapply geq_trans; eassumption ].
Qed.

Lemma canon_grp_q : forall D G v T w A,
  value v -> typing_eq D G v T -> geq_conv_eq D T (typ_Grp w A) ->
  exists tg v' Ts, v = e_con w tg v' /\ value v' /\ tg < length (gtags w) /\
    geq_conv_eq D A (spine Ts) /\ typing_eq D G v' (tag_payload w Ts tg).
Proof.
  intros D G v T w A Hval Hty. revert w A Hval.
  induction Hty; intros w0 A0 Hval Hg;
    try solve [ inversion Hval ];
    try solve [ clash_typing_eq_meta Hg ].
  - exfalso. destruct T; simpl in *; try contradiction;
      try (destruct H0 as [H1 | H1]; discriminate H1); clash_typing_eq_meta Hg.
  - eapply IHHty; [ exact Hval | eapply geq_trans; eassumption ].
  - inversion Hval; subst. destruct (geq_Grp_inv _ _ _ _ _ Hg) as [<- Hs].
    exists tg, e, Ts. repeat split; auto. apply geq_sym. assumption.
Qed.

Lemma canon_base_q : forall D G v T,
  value v -> typing_eq D G v T ->
  (geq_conv_eq D T typ_Int -> exists n, v = e_num n) /\
  (geq_conv_eq D T typ_Float -> (exists n, v = e_num n) \/ (exists d, v = e_dec d)) /\
  (geq_conv_eq D T typ_String -> exists q, v = e_str q) /\
  (geq_conv_eq D T typ_Bool -> v = e_true \/ v = e_false) /\
  (geq_conv_eq D T typ_Unit -> v = e_unit).
Proof.
  intros D G v T Hval Hty. revert Hval.
  induction Hty; intros Hval; try solve [ inversion Hval ];
    try solve [ repeat apply conj; intros Hg;
      first [ clash_typing_eq_meta Hg | (eexists; reflexivity) | (left; eexists; reflexivity)
            | (right; eexists; reflexivity) | (left; reflexivity) | (right; reflexivity)
            | reflexivity ] ].
  - destruct T; simpl in *; try contradiction;
      try (destruct H0 as [H1 | H1]; discriminate H1);
      repeat apply conj; intros Hg;
      first [ clash_typing_eq_meta Hg | (eexists; reflexivity) | (left; eexists; reflexivity) ].
  - destruct (IHHty Hval) as [A [B [C [E F]]]].
    repeat apply conj; intros Hq; [ apply A | apply B | apply C | apply E | apply F ];
      (eapply geq_trans; [ eassumption | exact Hq ]).
Qed.

Lemma canon_var_q : forall D G v T a,
  value v -> typing_eq D G v T -> geq_conv_eq D T (typ_Var a) -> exists n, v = e_num n.
Proof.
  intros D G v T a Hval Hty. revert Hval.
  induction Hty; intros Hval Hg; try solve [ inversion Hval ];
    try solve [ clash_typing_eq_meta Hg ].
  - eexists; reflexivity.
  - eapply IHHty; [ exact Hval | eapply geq_trans; eassumption ].
Qed.

Lemma canon_numeric_q : forall D G v A,
  value v -> typing_eq D G v A -> sat D k_Literal A ->
  (exists n, v = e_num n) \/ (exists d, v = e_dec d).
Proof.
  intros D G v A Hv Hty Hs. destruct A; simpl in Hs; try discriminate; try contradiction;
    try (destruct Hs as [Hs | Hs]; discriminate Hs).
  - destruct (canon_base_q _ _ _ _ Hv Hty) as [C _]. left. exact (C (geq_refl _ _)).
  - destruct (canon_base_q _ _ _ _ Hv Hty) as [_ [C _]]. exact (C (geq_refl _ _)).
  - left. exact (canon_var_q _ _ _ _ _ Hv Hty (geq_refl _ _)).
Qed.

Lemma canon_bvar_q : forall D G v T Hd,
  value v -> typing_eq D G v T -> hnf T Hd -> thead_tag Hd = 8 -> False.
Proof.
  intros D G v T Hd Hval Hty. revert Hd Hval.
  induction Hty; intros Hd Hval Hh Ht; try solve [ inversion Hval ].
  all: try (inversion Hh; subst; simpl in Ht; discriminate).
  all: first
    [ (inversion Hh; subst; [ | simpl in H0; contradiction ]; destruct Hd; simpl in *; try discriminate;
       destruct H0 as [Hs | Hs]; discriminate Hs)
    | (apply geq_sym in H;
       destruct (geq_hnf_hrel _ _ _ _ H Hh) as (H1 & Hh1 & J);
       eapply IHHty; [ exact Hval | exact Hh1 | ];
       rewrite <- Ht; symmetry; eapply hrel_tag; exact J) ].
Qed.

(* ---- ported from Calculus/RecordArithmetic.v ---- *)
Lemma field_typing_eq_lookup_rm : forall D G fs R l T R',
  field_typing_eq D G fs R -> rm l R T R' ->
  exists v, lookup_first l fs = Some v /\ typing_eq D G v T.
Proof.
  intros D G fs R l T R' H. revert T R'.
  induction H as [D0 G0 Hu | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH]; intros T0 R0 Hrm.
  - exfalso. eapply rm_empty_inv; eassumption.
  - destruct (rm_ext_inv _ _ _ _ _ _ Hrm) as [[E1 [E2 E3]] | [Hne [R2 [E ->]]]].
    + subst. exists e1. simpl. rewrite Nat.eqb_refl. split; [ reflexivity | exact Hty ].
    + destruct (IH _ _ E) as [v [Hl Hv]]. exists v. simpl.
      rewrite (proj2 (Nat.eqb_neq _ _) Hne). split; assumption.
  - destruct (rm_ext_inv _ _ _ _ _ _ Hrm) as [[E1 [E2 E3]] | [Hne [R2 [E ->]]]].
    + subst. exists e1. simpl. rewrite Nat.eqb_refl. split; [ reflexivity | exact Hty ].
    + destruct (IH _ _ E) as [v [Hl Hv]]. exists v. simpl.
      rewrite (proj2 (Nat.eqb_neq _ _) Hne). split; assumption.
Qed.

Lemma field_typing_eq_drop : forall D G fs R l T R',
  field_typing_eq D G fs R -> rm l R T R' -> field_typing_eq D G (fs_drop l fs) R'.
Proof.
  intros D G fs R l T R' H. revert T R'.
  induction H as [D0 G0 Hu | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH];
    intros T0 R0 Hrm.
  - exfalso. eapply rm_empty_inv; eassumption.
  - destruct (rm_ext_inv _ _ _ _ _ _ Hrm) as [[E1 [E2 E3]] | [Hne [R2 [E ->]]]].
    + subst. simpl. rewrite Nat.eqb_refl. exact Hft.
    + simpl. rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      apply FQ_cons_typing_eq; [ exact Hty | eapply IH; exact E ].
  - destruct (rm_ext_inv _ _ _ _ _ _ Hrm) as [[E1 [E2 E3]] | [Hne [R2 [E ->]]]].
    + subst. simpl. rewrite Nat.eqb_refl. exact Hft.
    + simpl. rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      apply FQ_meth; [ exact Hty | eapply IH; exact E ].
Qed.

(* Two records typed by rows equivalent to a numeric row [R] pair up field by
   field, and the pairing is a record of the same type. *)
Lemma zip_typing_q : forall D G o fs1 Rf1,
  field_typing_eq D G fs1 Rf1 -> no_meth fs1 = true ->
  forall fs2 Rf2 R,
    field_typing_eq D G fs2 Rf2 -> req Rf1 R -> req Rf2 R -> row_sig D o R ->
    exists fs Rout, rec_zip o fs1 fs2 fs /\ field_typing_eq D G fs Rout /\ req Rout R.
Proof.
  intros D G o fs1 Rf1 H.
  induction H as [D0 G0 Hu | D0 G0 l e T fs1' R1 Hty Hft IH | D0 G0 l e T fs1' R1 Hty Hft IH];
    intros Hnm fs2 Rf2 R H2 Hq1 Hq2 Hs.
  - exists fs_nil, row_Empty.
    split; [ apply rz_nil | split; [ apply FQ_nil_typing_eq; exact Hu | exact Hq1 ] ].
  - simpl in Hnm.
    destruct (rm_req _ _ Hq1 l T R1 (rm_ext_here l T R1)) as [T' [R'' [Hrm [HT Hq1']]]].
    destruct (rm_row_sig _ _ _ _ _ _ Hs Hrm) as [Hb Hs'].
    destruct (rm_req _ _ (req_sym _ _ Hq2) l T' R'' Hrm) as [T2 [R2 [Hrm2 [HT2 Hq2']]]].
    destruct (field_typing_eq_lookup_rm _ _ _ _ _ _ _ H2 Hrm2) as [v2 [Hl Hv2]].
    pose proof (field_typing_eq_drop _ _ _ _ _ _ _ H2 Hrm2) as Hd.
    destruct (IH Hnm _ _ _ Hd Hq1' (req_sym _ _ Hq2') Hs') as [fs [Ro [Hz [Hf Hq]]]].
    exists (fs_cons l (e_bin e o v2) fs), (row_Ext l T' Ro).
    split; [ eapply rz_cons; eassumption | split ].
    + apply FQ_cons_typing_eq; [ | exact Hf ].
      eapply TQ_Bin with (A := T') (B := T').
      * eapply TQ_Conv_teq; [ exact Hty | exact HT ].
      * eapply TQ_Conv_teq; [ exact Hv2 | apply teq_sym; exact HT2 ].
      * exact Hb.
    + eapply req_trans; [ apply req_head; [ apply teq_refl_ott_lemmas | exact Hq ] | ].
      apply req_sym. eapply rm_ext_req; eassumption.
  - discriminate Hnm.
Qed.

(* ---- ported from Soundness/Meta.v ---- *)
Lemma field_typing_eq_of_lookup : forall D G fs R,
  field_typing_eq D G fs R -> forall l v, lookup_first l fs = Some v ->
  exists T R', rm l R T R' /\ typing_eq D G v T.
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
(* Two records of one row, and a label of the first: the second has the label
   too, and both read it at one type of the row.  This is what lets two
   records written in different field orders, or with a shadowed duplicate,
   compare label by label. *)
Lemma rec_align_q : forall D G R fs1 fs2 R1 R2,
  rec_value fs1 -> rec_value fs2 ->
  field_typing_eq D G fs1 R1 -> field_typing_eq D G fs2 R2 -> req R1 R -> req R2 R ->
  forall l, In l (rec_labels fs1) ->
  exists T R' w1 w2, rm l R T R' /\
    lookup_first l fs1 = Some w1 /\ lookup_first l fs2 = Some w2 /\
    value w1 /\ value w2 /\ typing_eq D G w1 T /\ typing_eq D G w2 T.
Proof.
  intros D G R fs1 fs2 R1 R2 Hr1 Hr2 Hf1 Hf2 Hq1 Hq2 l Hl.
  destruct (rec_labels_lookup _ _ Hl) as [w1 E1].
  destruct (field_typing_eq_of_lookup _ _ _ _ Hf1 _ _ E1) as [T1 [R1' [Hrm1 Hw1]]].
  destruct (rm_req _ _ Hq1 _ _ _ Hrm1) as [T' [R'' [Hrm [Ht _]]]].
  destruct (rm_req _ _ (req_sym _ _ Hq2) _ _ _ Hrm) as [T2 [R2' [Hrm2 [Ht2 _]]]].
  destruct (field_typing_eq_lookup_rm _ _ _ _ _ _ _ Hf2 Hrm2) as [w2 [E2 Hw2]].
  exists T', R'', w1, w2. repeat split; try assumption.
  - exact (rec_value_lookup _ _ _ Hr1 E1).
  - exact (rec_value_lookup _ _ _ Hr2 E2).
  - eapply TQ_Conv_teq; [ exact Hw1 | exact Ht ].
  - eapply TQ_Conv_teq; [ exact Hw2 | apply teq_sym; exact Ht2 ].
Qed.
Lemma sat_eq_hnf_q : forall D T H, hnf T H -> sat D k_Eq T -> sat D k_Eq H.
Proof.
  intros D T H Hh. induction Hh; intros Hs; [ exact Hs | apply IHHh; apply sat_eq_unroll; exact Hs ].
Qed.

(* Only a spine satisfies a group's [Eq] demand. *)
Lemma spine_sat_spine : forall D w A j, spine_sat D w j A -> exists Ts, A = spine Ts.
Proof.
  intros D w A. induction A; intros j H; simpl in H; try contradiction.
  - exists nil. reflexivity.
  - destruct H as [_ H]. destruct (IHA2 _ H) as [Ts ->]. exists (cons A1 Ts). reflexivity.
Qed.

Lemma cmp_total_size_q : forall n D G T v1 v2,
  vsize v1 < n -> sat D k_Eq T -> value v1 -> value v2 ->
  typing_eq D G v1 T -> typing_eq D G v2 T -> exists c, cmp_rel v1 v2 c.
Proof.
  induction n as [ | n IH ]; intros D G T v1 v2 Hn; [ lia | ].
  intros Hs Hv1 Hv2 H1 H2.
  destruct (canon_hnf_q _ _ _ _ Hv1 H1) as (T0 & Hh & H1').
  destruct (canon_hnf_q _ _ _ _ Hv2 H2) as (T1 & Hh2 & H2').
  rewrite <- (hnf_det _ _ Hh _ Hh2) in H2'.
  assert (Hn0 : nmu T0) by (eapply hnf_nmu; exact Hh).
  assert (Hs0 : sat D k_Eq T0) by (eapply sat_eq_hnf_q; eassumption).
  clear H1 H2 Hs Hh Hh2 T1. clear T.
  rename T0 into T, H1' into H1, H2' into H2, Hs0 into Hs, Hn0 into Hn_nmu.
  destruct T as [ | | | | | T1 T2 | R | a | i | B | w A ].
  - (* Int *)
    destruct (canon_base_q _ _ _ _ Hv1 H1) as [C1 _]. destruct (C1 (geq_refl _ _)) as [a ->].
    destruct (canon_base_q _ _ _ _ Hv2 H2) as [C2 _]. destruct (C2 (geq_refl _ _)) as [b ->].
    eexists. apply cr_int.
  - (* Float *)
    destruct (canon_base_q _ _ _ _ Hv1 H1) as [_ [C1 _]].
    destruct (canon_base_q _ _ _ _ Hv2 H2) as [_ [C2 _]].
    destruct (C1 (geq_refl _ _)) as [[a ->] | [x ->]]; destruct (C2 (geq_refl _ _)) as [[b ->] | [y ->]];
      first [ (eexists; apply cr_int) | (exists Eq; apply cr_float; constructor) ].
  - (* Bool *)
    destruct (canon_base_q _ _ _ _ Hv1 H1) as [_ [_ [_ [C1 _]]]].
    destruct (canon_base_q _ _ _ _ Hv2 H2) as [_ [_ [_ [C2 _]]]].
    destruct (C1 (geq_refl _ _)) as [-> | ->]; destruct (C2 (geq_refl _ _)) as [-> | ->];
      (eexists; eapply cr_bool; reflexivity).
  - (* Unit *)
    destruct (canon_base_q _ _ _ _ Hv1 H1) as [_ [_ [_ [_ C1]]]]. destruct (canon_base_q _ _ _ _ Hv2 H2) as [_ [_ [_ [_ C2]]]].
    rewrite (C1 (geq_refl _ _)), (C2 (geq_refl _ _)).
    eexists. apply cr_unit.
  - (* String *)
    destruct (canon_base_q _ _ _ _ Hv1 H1) as [_ [_ [C1 _]]]. destruct (C1 (geq_refl _ _)) as [p ->].
    destruct (canon_base_q _ _ _ _ Hv2 H2) as [_ [_ [C2 _]]]. destruct (C2 (geq_refl _ _)) as [q ->].
    eexists. apply cr_str.
  - (* Arrow *)
    discriminate Hs.
  - (* Record: the labels of the first record, each read in both *)
    destruct (canon_record_q _ _ _ _ _ Hv1 H1 (geq_refl _ _))
      as [fs1 [Rf1 [R' [-> [Hr1 [Hf1 [Hst1 Hq1]]]]]]].
    destruct (canon_record_q _ _ _ _ _ Hv2 H2 (geq_refl _ _))
      as [fs2 [Rf2 [R2' [-> [Hr2 [Hf2 [Hst2 Hq2]]]]]]].
    rewrite (settled_det _ _ Hst2 _ Hst1) in Hq2.
    assert (Hs' : rsat D k_Eq (nfR D R'))
      by (apply rsat_nf; eapply rsat_settled; [ exact Hst1 | exact Hs ]).
    assert (Hall : forall l, In l (rec_labels fs1) -> exists w1 w2 c,
              lookup_first l fs1 = Some w1 /\ lookup_first l fs2 = Some w2 /\ cmp_rel w1 w2 c).
    { intros l Hl.
      destruct (rec_align_q _ _ _ _ _ _ _ Hr1 Hr2 Hf1 Hf2 Hq1 Hq2 l Hl)
        as [T' [R'' [w1 [w2 [Hrm [E1 [E2 [Hw1 [Hw2 [Ht1 Ht2]]]]]]]]]].
      destruct (rm_sat D k_Eq _ _ _ _ Hrm Hs') as [Hst _].
      pose proof (lookup_first_vsize _ _ _ E1) as Hsz. simpl in Hn.
      destruct (IH D G T' w1 w2 ltac:(lia) Hst Hw1 Hw2 Ht1 Ht2) as [c Hc].
      exists w1, w2, c. auto. }
    destruct (cr_fields_total _ _ _ Hall) as [c Hf].
    exists c. apply cr_rec. exact Hf.
  - (* Var: a value at a variable's type is a numeral *)
    destruct (canon_var_q _ _ _ _ _ Hv1 H1 (geq_refl _ _)) as [n1 ->].
    destruct (canon_var_q _ _ _ _ _ Hv2 H2 (geq_refl _ _)) as [n2 ->].
    eexists. apply cr_int.
  - (* Bvar *)
    exfalso. exact (canon_bvar_q _ _ _ _ _ Hv1 H1 (hnf_here (typ_Bvar i) I) eq_refl).
  - (* Mu *) exfalso. exact Hn_nmu.
  - (* Grp: tags by position, then payload *)
    destruct (canon_grp_q _ _ _ _ _ _ Hv1 H1 (geq_refl _ _)) as [tg1 [u1 [Ts1 [-> [Hu1 [Hl1 [Hq1 Hy1]]]]]]].
    destruct (canon_grp_q _ _ _ _ _ _ Hv2 H2 (geq_refl _ _)) as [tg2 [u2 [Ts2 [-> [Hu2 [Hl2 [Hq2 Hy2]]]]]]].
    assert (Hsp : spine_sat D w 0 A) by exact Hs.
    destruct (spine_sat_spine _ _ _ _ Hsp) as [As Ea]. rewrite Ea in Hq1, Hq2.
    apply geq_spine_inv in Hq1. apply geq_spine_inv in Hq2.
    assert (Hg : sat D k_Eq (typ_Grp w (spine As))) by (rewrite <- Ea; exact Hs).
    destruct (Nat.lt_trichotomy tg1 tg2) as [Hlt | [Heq | Hgt]].
    + eexists. apply cr_con_lt. exact Hlt.
    + subst tg2. simpl in Hn.
      assert (Hy1' : typing_eq D G u1 (tag_payload w As tg1))
        by (eapply TQ_Conv; [ exact Hy1 | apply geq_sym, geq_tag_payload; exact Hq1 ]).
      assert (Hy2' : typing_eq D G u2 (tag_payload w As tg1))
        by (eapply TQ_Conv; [ exact Hy2 | apply geq_sym, geq_tag_payload; exact Hq2 ]).
      destruct (IH D G _ u1 u2 ltac:(lia) (sat_tag_payload _ _ _ _ Hg Hl1) Hu1 Hu2 Hy1' Hy2')
        as [c Hc].
      exists c. apply cr_con_eq. exact Hc.
    + eexists. apply cr_con_gt. exact Hgt.
Qed.

(* Two values of one type that satisfies Eq compare to some result.  The type
   may hold variables: a value at a variable's type is a numeral. *)
Lemma cmp_total_q : forall D G A v1 v2,
  sat D k_Eq A -> value v1 -> value v2 ->
  typing_eq D G v1 A -> typing_eq D G v2 A -> exists c, cmp_rel v1 v2 c.
Proof.
  intros D G A v1 v2 Hs Hv1 Hv2 H1 H2.
  exact (cmp_total_size_q (S (vsize v1)) D G A v1 v2 (Nat.lt_succ_diag_r _) Hs Hv1 Hv2 H1 H2).
Qed.


(* An operator applied to two values of the types its signature wants either
   computes a value or raises a defined error. *)
Lemma bin_progress_scalar_q : forall D G o v1 v2 A B R,
  bin_sig D o A B R -> value v1 -> value v2 ->
  typing_eq D G v1 A -> typing_eq D G v2 B -> (forall R0, A <> typ_Record R0) ->
  (exists v, bin_step o v1 v2 v) \/ (exists k, bin_trap o v1 v2 k).
Proof.
  intros D G o v1 v2 A B R Hs Hv1 Hv2 H1 H2 HnR.
  assert (Hint : forall v, value v -> typing_eq D G v typ_Int -> exists a, v = e_num a)
    by (intros v Hv Hty; destruct (canon_base_q _ _ _ _ Hv Hty) as [C _]; exact (C (geq_refl _ _))).
  assert (Hflt : forall v, value v -> typing_eq D G v typ_Float ->
                 (exists n, v = e_num n) \/ (exists d, v = e_dec d))
    by (intros v Hv Hty; destruct (canon_base_q _ _ _ _ Hv Hty) as [_ [C _]]; exact (C (geq_refl _ _))).
  destruct Hs as [ D0 o A Hk Hsat | D0 A Hsat | D0 o A Hk Hsat | D0 o B Hk HB ].
  - (* [+ - *] on two numbers of one Numeric type *)
    destruct A; simpl in Hsat; try discriminate; try (exfalso; eapply HnR; reflexivity);
      try (destruct Hsat as [Hsat | Hsat]; discriminate Hsat); try contradiction.
    + (* Int: in range it steps, out of range it traps *)
      destruct (Hint _ Hv1 H1) as [a ->]. destruct (Hint _ Hv2 H2) as [b ->].
      apply ring_nums; assumption.
    + (* Float: two numerals step_equi as Ints; with a decimal, any Float *)
      destruct (Hflt _ Hv1 H1) as [[a ->] | [x ->]]; destruct (Hflt _ Hv2 H2) as [[b ->] | [y ->]].
      * apply ring_nums; assumption.
      * left. exists (e_dec 0). apply bs_float; [ left; assumption | constructor ].
      * left. exists (e_dec 0). apply bs_float; [ left; assumption | constructor ].
      * left. exists (e_dec 0). apply bs_float; [ left; assumption | constructor ].
    + (* a Numeric variable: a value there is a numeral *)
      destruct (canon_var_q _ _ _ _ _ Hv1 H1 (geq_refl _ _)) as [n1 ->].
      destruct (canon_var_q _ _ _ _ _ Hv2 H2 (geq_refl _ _)) as [n2 ->].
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
    + destruct (canon_var_q _ _ _ _ _ Hv1 H1 (geq_refl _ _)) as [n1 ->].
      destruct (canon_var_q _ _ _ _ _ Hv2 H2 (geq_refl _ _)) as [n2 ->].
      left. exists (e_dec 0). apply bs_quot_num; reflexivity.
  - (* [//] and [%] on two numbers of one Numeric type *)
    destruct A; simpl in Hsat; try discriminate; try (exfalso; eapply HnR; reflexivity);
      try (destruct Hsat as [Hsat | Hsat]; discriminate Hsat); try contradiction.
    + (* Int: a zero divisor traps, and so does a quotient out of range *)
      destruct (Hint _ Hv1 H1) as [a ->]. destruct (Hint _ Hv2 H2) as [b ->].
      apply whole_nums; assumption.
    + (* Float: two numerals step_equi as Ints; with a decimal, any Float *)
      destruct (Hflt _ Hv1 H1) as [[a ->] | [x ->]]; destruct (Hflt _ Hv2 H2) as [[b ->] | [y ->]].
      * apply whole_nums; assumption.
      * left. exists (e_dec 0). apply bs_whole_float; [ assumption | constructor ].
      * left. exists (e_dec 0). apply bs_whole_float; [ assumption | constructor ].
      * left. exists (e_dec 0). apply bs_whole_float; [ assumption | constructor ].
    + (* a Numeric variable: a value there is a numeral *)
      destruct (canon_var_q _ _ _ _ _ Hv1 H1 (geq_refl _ _)) as [n1 ->].
      destruct (canon_var_q _ _ _ _ _ Hv2 H2 (geq_refl _ _)) as [n2 ->].
      apply whole_nums; assumption.
  - (* a comparison of two values of one Eq type *)
    destruct (cmp_total_q _ _ _ _ _ HB Hv1 Hv2 H1 H2) as [c Hc].
    left. eexists. apply bs_cmp; [ exact Hk | exact Hc ].
Qed.

(* An operator applied to two values of the types its signature wants either
   computes a value, raises a defined error, or, on two records, steps to the
   record of the operator applied field by field ([st_binrec]): the two
   records' rows are equivalent to one numeric row, so every field of the first
   finds a field of the second. *)
Lemma bin_progress_q : forall {G0 : ctx} D G o v1 v2 A B R,
  bin_sig D o A B R -> value v1 -> value v2 ->
  typing_eq D G v1 A -> typing_eq D G v2 B ->
  (exists v, bin_step o v1 v2 v) \/ (exists k, bin_trap o v1 v2 k)
  \/ (exists e, @hstep G0 (e_bin v1 o v2) e).
Proof.
  intros G0 D G o v1 v2 A B R Hs Hv1 Hv2 H1 H2.
  destruct A as [ | | | | | | R0 | | | | ];
    try (destruct (bin_progress_scalar_q _ _ _ _ _ _ _ _ Hs Hv1 Hv2 H1 H2
           (fun R0 H => ltac:(discriminate H))) as [Hb | Hb]; [ left | right; left ]; exact Hb).
  destruct (kind_cmp_dec o) as [Hc | Hnc].
  - (* two records compare, field by field *)
    inversion Hs; subst; try (simpl in Hc; discriminate Hc); try congruence.
    match goal with HB : sat D k_Eq _ |- _ =>
      destruct (cmp_total_q _ _ _ _ _ HB Hv1 Hv2 H1 H2) as [c Hcmp] end.
    left. eexists. apply bs_cmp; [ exact Hc | exact Hcmp ].
  - destruct (bin_sig_record _ _ _ _ _ Hnc Hs) as [-> [_ Hrow]].
  destruct (canon_record_q _ _ _ _ _ Hv1 H1 (geq_refl _ _))
    as [fs1 [Rf1 [R' [-> [Hr1 [Hf1 [Hst1 Hq1]]]]]]].
  destruct (canon_record_q _ _ _ _ _ Hv2 H2 (geq_refl _ _))
    as [fs2 [Rf2 [R2' [-> [Hr2 [Hf2 [Hst2 Hq2]]]]]]].
  rewrite (settled_det _ _ Hst2 _ Hst1) in Hq2.
  pose proof (row_sig_settled _ _ _ _ Hst1 Hrow) as Hrow'.
  destruct (zip_typing_q _ _ o _ _ (field_typing_eq_fs_plain _ _ _ _ Hf1) (no_meth_plain fs1) _ _ _
              (field_typing_eq_fs_plain _ _ _ _ Hf2) Hq1 Hq2 (row_sig_nf _ _ _ Hrow')) as [fs [Ro [Hz _]]].
  right. right. exists (e_rec fs). apply st_binrec; assumption.
Qed.

(* ================================================================== *)
(* Progress (docs/semantics.md section 7).                              *)
(*                                                                        *)
(* NEW TO THIS PROOF?  The overview of the whole soundness argument is at *)
(* the top of Soundness/Sound.v.  Short version: soundness says a program that  *)
(* passes the type checker never gets stuck.  It splits into PROGRESS     *)
(* (this section: a well-typed program is finished, can step_equi, or stops    *)
(* with a defined runtime error) and PRESERVATION (Soundness/Sound.v: a step_equi    *)
(* keeps the program well typed).                                         *)
(*                                                                        *)
(* WHAT PROGRESS SAYS: if [e] has some type in the EMPTY context (a       *)
(* closed program: no variables left over from outside), then [e] is      *)
(* either a [value] (a finished result: number, bool, function, record    *)
(* of values), or there is some [e'] it can [step_equi] to, or it [traps]: it  *)
(* raises a defined error, which today is integer division by zero.       *)
(* Never stuck.                                                           *)
(*                                                                        *)
(* HOW THE PROOF GOES: we prove it for every typing_eq derivation, one       *)
(* typing_eq rule at a time, assuming the claim for the sub-terms (the       *)
(* induction hypotheses [IH], [IH1], ...).  In each case ask:        *)
(* is the term already finished?  If not, which step_equi can it take?         *)
(*  - Literals and functions are values already.                          *)
(*  - A variable cannot occur: the context is empty, nothing to look up.  *)
(*  - A call [e1 e2]: first make [e1] finish, then [e2], then the call    *)
(*    can run.  The key fact is "canonical forms": a finished value of    *)
(*    function type really is a function ([canon_arrow_q]); a finished      *)
(*    value of record type really is a record ([canon_record_q]).  Without  *)
(*    that, a call could be applied to, say, a number, and be stuck.      *)
(*  - [let], records, and field access work the same way.                 *)
(*  - An operator on two values computes ([bin_step]) or raises an error  *)
(*    ([bin_trap]); [bin_progress_q] shows one of the two always applies.   *)
(*  - If a sub-term traps, so does the whole term.                        *)
(* The statement carries [G = nil] so the induction can be run over       *)
(* derivations whose context is a variable; at the end we supply nil.     *)
Lemma canon_grp_spine_q : forall D G v w Ts,
  value v -> typing_eq D G v (typ_Grp w (spine Ts)) ->
  exists tg v', v = e_con w tg v' /\ value v' /\ tg < length (gtags w) /\
    typing_eq D G v' (tag_payload w Ts tg).
Proof.
  intros D G v w Ts Hval Hty.
  destruct (canon_grp_q _ _ _ _ _ _ Hval Hty (geq_refl _ _)) as [tg [v' [Ts0 [Hv [Hv' [Hlt [Hq Ht]]]]]]].
  exists tg, v'. repeat split; auto.
  eapply TQ_Conv; [ exact Ht | ].
  apply geq_tag_payload. apply geq_spine_inv. apply geq_sym. exact Hq.
Qed.

Lemma progress_mut_q :
  (forall D G e T, typing_eq D G e T -> host_ctx G ->
     value e \/ (exists e', @hstep G e e') \/ (exists k, @htraps G e k)) /\
  (forall D G fs R, field_typing_eq D G fs R -> host_ctx G ->
     rec_value fs \/ (exists fs', @hstep_fields G fs fs') \/ (exists k, @htraps_fields G fs k)).
Proof.
  (* Induction over typing_eq derivations: one case per typing_eq rule. *)
  apply typing_eq_field_mutind.
  - (* Case: a variable.  The context lists host names only, so [x] is one:
       the host may trap when the name is used ([host_name_traps]), and that is
       all progress_q needs of it. *)
    intros D G x s T Hu Hb Hi HG.
    right; right. exact (host_name_traps G x s HG Hb).
  - (* TQ_Num: numbers are values (the left side of the "value or can step"
       claim). *)
    intros; left; auto.
  - (* TQ_Dec *) intros; left; auto.
  - (* TQ_True *) intros; left; auto.
  - (* TQ_False *) intros; left; auto.
  - (* Case: a function.  Functions are values: we do not run the body until
       the function is called. *)
    intros L D G e T1 T2 Hbody IH HG; subst. left; auto.
  - (* Case: a call [e1 e2].  A call is never a value.  Look at the function
       part [e1] first:
         - either it is finished, then we look at [e2];
         - or it can step_equi, and then the whole call steps (st_app1);
         - or it traps, and then so does the call (tr_app1). *)
    intros D G e1 e2 T1 T2 Hty1 IH1 Hty2 IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + (* [e1] is a finished value with a function type, so by canonical forms
         it is literally [fun x => e0]. *)
      destruct (canon_arrow_q _ _ _ _ _ _ Hv1 Hty1 (geq_refl _ _)) as [e0 Hev]; subst.
      destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * (* Argument is finished too: perform the call, plugging [e2] into the
           body (st_beta). *)
        left. exists (open_exp_wrt_exp e0 e2). apply st_beta; auto.
      * (* Argument can still step_equi: step_equi it (st_app2). *)
        left. exists (e_app (e_abs e0) e2'). apply st_app2; auto.
      * right. exists k. apply tr_app2; auto.
    + left. exists (e_app e1' e2). apply st_app1; auto.
    + right. exists k. apply tr_app1; auto.
  - (* Case: [let x = e1 in e2].  If [e1] is finished, plug it into [e2]
       (st_letv); otherwise step_equi [e1] (st_let1) or propagate its trap. *)
    intros L D G e1 e2 T1 T2 kf rkf Tm Hgv Hlp Hty1 IH1 Hbody IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk]]].
    + left. exists (open_exp_wrt_exp e2 e1). apply st_letv; auto.
    + left. exists (e_let e1' e2). apply st_let1; auto.
    + right. exists k. apply tr_let1; auto.
  - (* TQ_LetMono: the same, the binding is just not generalized. *)
    intros L D G e1 e2 T1 T2 Hty1 IH1 Hbody IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk]]].
    + left. exists (open_exp_wrt_exp e2 e1). apply st_letv; auto.
    + left. exists (e_let e1' e2). apply st_let1; auto.
    + right. exists k. apply tr_let1; auto.
  - (* Case: a recursive group.  Never a value; it unrolls at once
       (st_letrec), because its members are functions. *)
    intros L D G fs e2 R T kf rkf Hfg Hfs IHfs Hbody IH2 HG; subst.
    right; left. eexists. apply st_letrec; exact Hfg.
  - (* Case: a record.  Finished if every field is; otherwise a field steps
       or traps.  The field list has its own companion claim (second half of
       the statement), which [IH] provides. *)
    intros D G fs R Hft IH Hnm Hd HG; subst.
    destruct (IH HG) as [Hrv | [[fs' Hs] | [k Hk]]].
    + left; auto.
    + right; left. exists (e_rec fs'). apply st_rec; auto.
    + right; right. exists k. apply tr_rec; auto.
  - (* Case: a record literal with methods runs as a plain one. *)
    intros D G fs R Rt Hft IH Hms Hd HG; subst.
    destruct (IH HG) as [Hrv | [[fs' Hs] | [k Hk]]].
    + left; auto.
    + right; left. exists (e_rec fs'). apply st_rec; auto.
    + right; right. exists k. apply tr_rec; auto.
  - (* Case: field access [e.l].  If [e] is not finished, step_equi it.  If it is,
       canonical forms says it is a record, and its type says field [l]
       exists, so we can look the field up and take it (st_projrec). *)
    intros D G e l T R Hty IH HG; subst.
    right. destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_record_q _ _ _ _ _ Hv Hty (geq_refl _ _))
        as [fs [R0 [R' [Hev [Hrv [Hft [Hst Hreq]]]]]]]; subst.
      inversion Hst; subst. rewrite nfR_ext in Hreq. apply req_surface in Hreq. destruct Hreq as [T0 [rest [Hpi Hteq]]].
      destruct (field_lookup_some_q _ _ _ _ _ _ _ Hft Hpi) as [e0 [Hlook Hty0]].
      left. exists e0. apply st_projrec; auto.
    + left. exists (e_proj e' l). apply st_proj; auto.
    + right. exists k. apply tr_proj; auto.
  - (* Case: a conversion (TQ_Conv_teq): the same term viewed at an equal type.
       Whether it is finished or can step_equi does not depend on the type, so
       the induction hypothesis already answers it. *)
    intros D G e T T' Hty IH Hteq HG; subst.
    exact (IH HG).
  - (* TQ_Unit *) intros; left; auto.
  - (* TQ_Str *) intros; left; auto.
  - (* Case: [if e1 then e2 else e3].  Never a value.  If [e1] is finished,
       canonical forms says it is [true] or [false], and the matching branch
       is taken; otherwise [e1] steps or traps. *)
    intros D G e1 e2 e3 T Ht1 IH1 Ht2 IH2 Ht3 IH3 HG; subst.
    right. destruct (IH1 HG) as [Hv | [[e1' Hs] | [k Hk]]].
    + destruct (canon_base_q _ _ _ _ Hv Ht1) as [_ [_ [_ [C _]]]].
      destruct (C (geq_refl _ _)) as [-> | ->].
      * left. exists e2. apply st_ite_true.
      * left. exists e3. apply st_ite_false.
    + left. exists (e_ite e1' e2 e3). apply st_ite1; auto.
    + right. exists k. apply tr_ite1; auto.
  - (* Case: a coercion [float(e)].  If [e] is finished, canonical forms says
       it is a whole number, and the coercion steps to a Float (st_tofloat);
       otherwise [e] steps or traps. *)
    intros D G e A Ht IH Hsat HG; subst.
    right. destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_numeric_q _ _ _ _ Hv Ht Hsat) as [[a ->] | [d ->]].
      * left. exists (e_dec 0). apply st_tofloat.
      * left. exists (e_dec d). apply st_tofloat_dec.
    + left. exists (e_tofloat e'). apply st_tofloat1; auto.
    + right. exists k. apply tr_tofloat; auto.
  - (* Case: an operator [e1 o e2].  Evaluate [e1], then [e2]; then the
       operator computes a value or raises its error ([bin_progress_q]). *)
    intros D G e1 o e2 A B R Ht1 IH1 Ht2 IH2 Hs HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * destruct (@bin_progress_q G _ _ _ _ _ _ _ _ Hs Hv1 Hv2 Ht1 Ht2)
          as [[v Hb] | [[k Hb] | [e' Hb]]].
        -- left. exists v. apply st_bin; auto.
        -- right. exists k. apply tr_bin; auto.
        -- left. exists e'. exact Hb.
      * left. exists (e_bin e1 o e2'). apply st_bin2; auto.
      * right. exists k. apply tr_bin2; auto.
    + left. exists (e_bin e1' o e2). apply st_bin1; auto.
    + right. exists k. apply tr_bin1; auto.
  - (* Case: [{...e1, l: e2}].  Never a value.  Once [e1] is finished,
       canonical forms says it is a record, and the update steps whatever the
       type says (fs_set is total); otherwise a subterm steps or traps. *)
    intros D G e1 l e2 P T R Ht1 IH1 Ht2 IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + destruct (canon_record_q _ _ _ _ _ Hv1 Ht1 (geq_refl _ _)) as [fs [R0 [R' [-> [Hrv _]]]]].
      destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * left. exists (e_rec (fs_plain (fs_set l e2 fs))). apply st_spread; auto.
      * left. exists (e_spread (e_rec fs) l e2'). apply st_spread2; auto.
      * right. exists k. apply tr_spread2; auto.
    + left. exists (e_spread e1' l e2). apply st_spread1; auto.
    + right. exists k. apply tr_spread1; auto.
  - (* Case: [{...e1, l: e2}] where the base's row lacks [l] by its kind; the
       same steps. *)
    intros D G e1 l e2 T R Ht1 IH1 Hl Ht2 IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + destruct (canon_record_q _ _ _ _ _ Hv1 Ht1 (geq_refl _ _)) as [fs [R0 [R' [-> [Hrv _]]]]].
      destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * left. exists (e_rec (fs_plain (fs_set l e2 fs))). apply st_spread; auto.
      * left. exists (e_spread (e_rec fs) l e2'). apply st_spread2; auto.
      * right. exists k. apply tr_spread2; auto.
    + left. exists (e_spread e1' l e2). apply st_spread1; auto.
    + right. exists k. apply tr_spread1; auto.
  - (* Case: [restrict e l].  A finished [e] is a record, and the first [l]
       comes out (fs_drop is total). *)
    intros D G e l R0 T R Ht IH Hrm HG; subst.
    right. destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_record_q _ _ _ _ _ Hv Ht (geq_refl _ _)) as [fs [Rf [R' [-> [Hrv _]]]]].
      left. exists (e_rec (fs_plain (fs_drop l fs))). apply st_restrict; auto.
    + left. exists (e_restrict e' l). apply st_restrict1; auto.
    + right. exists k. apply tr_restrict; auto.
  - (* Case: [Tag(e)].  A construction around a finished payload is finished;
       otherwise the payload steps or traps. *)
    intros D G w tg e Ts Hlt Ht IH HG; subst.
    destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + left. apply v_con; auto.
    + right; left. exists (e_con w tg e'). apply st_con1; auto.
    + right; right. exists k. apply tr_con; auto.
  - (* Case: [match e ...].  Never a value.  If the scrutinee is finished,
       canonical forms says it is a construction of one of the group's tags.
       That tag has an arm, and the arm runs on the payload (st_match_arm);
       or it has none, and then the match must have an else, because a match
       without one names every tag (arms_wf), and the else runs
       (st_match_else).  Otherwise the scrutinee steps or traps. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef HG; subst.
    right. destruct (IHe HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_grp_spine_q _ _ _ _ _ Hv Ht) as [tg [v' [-> [Hv' [Hlt _]]]]].
      left. destruct (arms_find tg ars) as [body|] eqn:Hf.
      * exists (open_exp_wrt_exp body v'). apply st_match_arm; auto.
      * destruct (arms_default ars) as [e0|] eqn:Hd.
        -- exists e0. apply st_match_else; auto.
        -- exfalso. destruct Hwf as [_ [_ [Hne | Hall]]].
           ++ apply Hne. exact Hd.
           ++ destruct (in_arms_find ars tg (Hall tg Hlt)) as [b Hb].
              rewrite Hf in Hb. discriminate.
    + left. exists (e_match w e' ars). apply st_match1; auto.
    + right. exists k. apply tr_match; auto.
  - (* FQ_nil_typing_eq *) intros; left; auto.
  - (* FQ_cons_typing_eq *) intros D G l e T fs R Hty IH1 Hft IH2 HG; subst.
    destruct (IH1 HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (IH2 HG) as [Hrv | [[fs' Hs'] | [k Hk']]].
      * left; auto.
      * right; left. exists (fs_cons l e fs'). apply stf_cons; auto.
      * right; right. exists k. apply trf_cons; auto.
    + right; left. exists (fs_cons l e' fs). apply stf_here; auto.
    + right; right. exists k. apply trf_here; auto.
  - (* FQ_meth *) intros D G l e T fs R Hty IH1 Hft IH2 HG; subst.
    destruct (IH1 HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (IH2 HG) as [Hrv | [[fs' Hs'] | [k Hk']]].
      * left; auto.
      * right; left. exists (fs_meth l e fs'). apply stf_meth_cons; auto.
      * right; right. exists k. apply trf_meth_cons; auto.
    + right; left. exists (fs_meth l e' fs). apply stf_meth_here; auto.
    + right; right. exists k. apply trf_meth_here; auto.
Qed.

(* Progress, in its final form: a closed, well-typed program is a value, can
   take a step_equi, or stops with a defined runtime error. *)
Theorem progress_q : forall D e T,
  typing_eq D nil e T ->
  value e \/ (exists e', @hstep nil e e') \/ (exists k, @htraps nil e k).
Proof. intros D e T H. exact (proj1 progress_mut_q D nil e T H host_ctx_nil). Qed.

(* Progress for a program that calls the host: its context [G] holds the
   foreign names and nothing else.  A foreign name may trap, so a call never
   leaves the program stuck, whatever the host does. *)
Theorem progress_host_q : forall D G e T,
  host_ctx G -> typing_eq D G e T ->
  value e \/ (exists e', @hstep G e e') \/ (exists k, @htraps G e k).
Proof. intros D G e T HG H. exact (proj1 progress_mut_q D G e T H HG). Qed.

(* ================================================================== *)
(* Typing inversion up to conversion (the T-Conv "induction tax",       *)
(* docs/semantics.md section 9).  Each lemma peels any trailing          *)
(* conversions off a derivation whose subject has a known head.          *)
(* ================================================================== *)
(* Inversion for a call, up to conversion. *)
Lemma app_inv_q : forall D G e1 e2 T,
  typing_eq D G (e_app e1 e2) T ->
  exists A B, typing_eq D G e1 (typ_Arrow A B) /\ typing_eq D G e2 A /\ geq_conv_eq D B T.
Proof.
  intros D G e1 e2 T H. remember (e_app e1 e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_App *) inversion He; subst. exists T1, T2.
    repeat split; auto using geq_refl.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [A [B [Hty1 [Hty2 Hb]]]].
    exists A, B. repeat split; try assumption. eauto using geq_trans.
Qed.

Lemma abs_inv_q : forall D G e T,
  typing_eq D G (e_abs e) T ->
  exists (L : vars) T1 T2,
    (forall x, x `notin` L ->
       typing_eq D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T2) /\
    geq_conv_eq D (typ_Arrow T1 T2) T.
Proof.
  intros D G e T H. remember (e_abs e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Abs *) inversion He; subst. exists L, T1, T2.
    split; auto using geq_refl.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [L [T1 [T2 [Hbody Hteq]]]].
    exists L, T1, T2. split; try assumption. eauto using geq_trans.
Qed.

(* A [let] is typed either with its binding generalized (it is a syntactic
   value) or monomorphic. *)
Lemma let_inv_q : forall D G e1 e2 T,
  typing_eq D G (e_let e1 e2) T ->
  exists (L : vars) T1 T2,
    ((is_gen_value e1 = true /\ exists (k : sort_fn) (rk : rkind_fn) (Tm : typ),
      lit_pinned e1 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k /\
      typing_eq (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
                   (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk) G e1 T1 /\
      forall x, x `notin` L ->
        typing_eq D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) \/
     (typing_eq D G e1 T1 /\
      forall x, x `notin` L ->
        typing_eq D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2)) /\
    geq_conv_eq D T2 T.
Proof.
  intros D G e1 e2 T H. remember (e_let e1 e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Let *) inversion He; subst. exists L, T1, T2.
    split; [ left; split; [ assumption | exists k, rk, Tm; auto ] | apply geq_refl ].
  - (* TQ_LetMono *) inversion He; subst. exists L, T1, T2.
    split; [ right; auto | apply geq_refl ].
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [L [T1 [T2 [Hbody Hteq]]]].
    exists L, T1, T2. split; [ assumption | eauto using geq_trans ].
Qed.

Lemma letrec_inv_q : forall D G fs e2 T,
  typing_eq D G (e_letrec fs e2) T ->
  exists (L : vars) R T2 (k : sort_fn) (rk : rkind_fn),
    fn_group fs /\
    (forall p, p `notin` L ->
       field_typing_eq (extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k)
                          (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk)
         ((p ~ sch_mono (typ_Record R)) ++ G)
         (open_fields_wrt_exp fs (e_fvar_f p)) R) /\
    (forall p, p `notin` L ->
       typing_eq D ((p ~ gen G (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f p)) T2) /\
    geq_conv_eq D T2 T.
Proof.
  intros D G fs e2 T H. remember (e_letrec fs e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Letrec *) inversion He; subst. exists L, R, T, k, rk.
    repeat split; auto using geq_refl.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [L [R [T2 [kk [rkk [Hfg [Hfs [Hbody Hteq]]]]]]]].
    exists L, R, T2, kk, rkk. repeat split; try assumption. eauto using geq_trans.
Qed.

Lemma proj_inv_q : forall D G e l T,
  typing_eq D G (e_proj e l) T ->
  exists T0 R, typing_eq D G e (typ_Record (row_Ext l T0 R)) /\ geq_conv_eq D T0 T.
Proof.
  intros D G e l T H. remember (e_proj e l) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Proj *) inversion He; subst. exists T, R.
    split; auto using geq_refl.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [T0 [R [Hty Hteq]]].
    exists T0, R. split; try assumption. eauto using geq_trans.
Qed.

Lemma rec_inv_q : forall D G fs T,
  typing_eq D G (e_rec fs) T ->
  exists R, field_typing_eq D G fs R /\ geq_conv_eq D (typ_Record R) T.
Proof.
  intros D G fs T H. remember (e_rec fs) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Record *) inversion He; subst. exists R.
    split; auto using geq_refl.
  - (* TQ_Obj *) inversion He; subst. exists R.
    split; auto using geq_refl.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [R [Hft Hteq]].
    exists R. split; try assumption. eauto using geq_trans.
Qed.

Lemma rec_inv_ok_q : forall D G fs T,
  typing_eq D G (e_rec fs) T ->
  exists R, field_typing_eq D G fs R /\ rec_ok fs R /\ NoDup (fs_labels fs) /\ geq_conv_eq D (typ_Record R) T.
Proof.
  intros D G fs T H. remember (e_rec fs) as e0 eqn:He.
  induction H; try discriminate He.
  - inversion He; subst. exists R. repeat split; auto using geq_refl. left. assumption.
  - inversion He; subst. exists R. repeat split; auto using geq_refl. right. exists Rt. assumption.
  - destruct (IHtyping_eq He) as [R [Hft [Hok [Hd Hteq]]]].
    exists R. repeat split; try assumption. eauto using geq_trans.
Qed.

Lemma ite_inv_q : forall D G e1 e2 e3 T,
  typing_eq D G (e_ite e1 e2 e3) T ->
  exists T', typing_eq D G e1 typ_Bool /\ typing_eq D G e2 T' /\ typing_eq D G e3 T' /\ geq_conv_eq D T' T.
Proof.
  intros D G e1 e2 e3 T H. remember (e_ite e1 e2 e3) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [T0 [A [B [C E]]]].
    exists T0. repeat split; try assumption. eauto using geq_trans.
  - (* TQ_If *) inversion He; subst. eexists. repeat split; try eassumption; apply geq_refl.
Qed.
Lemma con_inv_q : forall D G w tg e T,
  typing_eq D G (e_con w tg e) T ->
  exists Ts, tg < length (gtags w) /\ typing_eq D G e (tag_payload w Ts tg) /\
    geq_conv_eq D (typ_Grp w (spine Ts)) T.
Proof.
  intros D G w tg e T H. remember (e_con w tg e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [Ts [C [E F]]].
    exists Ts. repeat split; try assumption. eauto using geq_trans.
  - (* TQ_Con *) inversion He; subst. exists Ts. repeat split; auto using geq_refl.
Qed.

Lemma match_inv_q : forall D G w e ars T,
  typing_eq D G (e_match w e ars) T ->
  exists (L : vars) Ts T0,
    typing_eq D G e (typ_Grp w (spine Ts)) /\ arms_wf w ars /\
    (forall tg body, arms_find tg ars = Some body ->
       forall x, x `notin` L ->
         typing_eq D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G)
           (open_exp_wrt_exp body (e_fvar_f x)) T0) /\
    (forall e0, arms_default ars = Some e0 -> typing_eq D G e0 T0) /\
    geq_conv_eq D T0 T.
Proof.
  intros D G w e ars T H. remember (e_match w e ars) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [L [Ts [T0 [A [B [C [E F]]]]]]].
    exists L, Ts, T0.
    refine (conj A (conj B (conj C (conj E _)))). eauto using geq_trans.
  - (* TQ_Match *) inversion He; subst. exists L, Ts, T.
    refine (conj _ (conj _ (conj _ (conj _ _)))); auto using geq_refl.
Qed.

Lemma tofloat_inv_q : forall D G e T,
  typing_eq D G (e_tofloat e) T ->
  exists A, typing_eq D G e A /\ sat D k_Literal A /\ geq_conv_eq D typ_Float T.
Proof.
  intros D G e T H. remember (e_tofloat e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [A [B [C E]]].
    exists A. repeat split; [ exact B | exact C | eauto using geq_trans ].
  - (* TQ_ToFloat *) inversion He; subst. exists A. repeat split; auto using geq_refl.
Qed.


(* A numeral's type is Literal up to [geq_conv_eq]: only the type the rule gave is. *)
Lemma num_inv_q : forall D G n T, typing_eq D G (e_num n) T ->
  exists T0, sat D k_Literal T0 /\ geq_conv_eq D T0 T.
Proof.
  intros D G n T H. remember (e_num n) as e0 eqn:He.
  induction H; try discriminate He.
  - inversion He; subst. exists T. split; [ assumption | apply geq_refl ].
  - destruct (IHtyping_eq He) as [T0 [Hs Hg]]. exists T0. split; [ exact Hs | eapply geq_trans; eassumption ].
Qed.

Lemma dec_inv_q : forall D G d T, typing_eq D G (e_dec d) T -> geq_conv_eq D typ_Float T.
Proof.
  intros D G d T H. remember (e_dec d) as e0 eqn:He.
  induction H; try discriminate He.
  - apply geq_refl.
  - eapply geq_trans; [ apply IHtyping_eq; exact He | assumption ].
Qed.

Lemma bin_inv_q : forall D G e1 o e2 T,
  typing_eq D G (e_bin e1 o e2) T ->
  exists A B R, typing_eq D G e1 A /\ typing_eq D G e2 B /\ bin_sig D o A B R /\ geq_conv_eq D R T.
Proof.
  intros D G e1 o e2 T H. remember (e_bin e1 o e2) as e0 eqn:He.
  induction H; try discriminate He.
  - destruct (IHtyping_eq He) as [A [B [R [H1 [H2 [H3 H4]]]]]].
    exists A, B, R. repeat split; try assumption. eauto using geq_trans.
  - inversion He; subst. exists A, B, R. repeat split; auto using geq_refl.
Qed.
