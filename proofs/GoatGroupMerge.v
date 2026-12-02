(* Merging a group that was split (phase 8, group placement).  The converse of
   `letrec_split_fwd`: what the checker types as `letrec (A ++ B) in letrec
   [l: m] in e'`, `Den`'s one group `letrec (A ++ [l: m] ++ B) in e` types too,
   when the generalized variables of the two rows are disjoint.  The checker
   guarantees that: a member is generalized only after every member it shares
   type variables with has been inferred, so a member it splits off shares none
   with the rest.  Disjointness is what lets one scheme for the whole row
   carry both derivations: the sorts `k3`, `rk3` are the outer part's on its
   variables and the inner part's on its own (`k_join`), each derivation moves
   to the whole group's environment (`GoatGroupSorts.v`), the outer members
   widen to the row that has `l` (`GoatGroupWiden.v`), and the body, typed under
   the two schemes, is typed under the whole one (`typing_unrename_mut`,
   `GoatGroupUnrename.v`). *)

From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatProofs.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatMeta.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatHM.
Require Import Goat.GoatCompleteInst.
Require Import Goat.GoatGroupSplit.
Require Import Goat.GoatGroupRestrict.
Require Import Goat.GoatGroupBody.
Require Import Goat.GoatGroupRename.
Require Import Goat.GoatGroupLetrec.
Require Import Goat.GoatGroupWiden.
Require Import Goat.GoatGroupSorts.
Require Import Goat.GoatGroupUnrename.

(* ---- the free variables of a joined row ---- *)

Lemma ftv_row_app_eq : forall RA RB, chain RA ->
  ftv_row (row_app RA RB) [=] ftv_row RA `union` ftv_row RB.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros RB H; simpl in H; try contradiction.
  - simpl. fsetdec.
  - simpl. specialize (IH RB H). fsetdec.
Qed.

Lemma frv_row_app_eq : forall RA RB, chain RA ->
  frv_row (row_app RA RB) [=] frv_row RA `union` frv_row RB.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros RB H; simpl in H; try contradiction.
  - simpl. fsetdec.
  - simpl. specialize (IH RB H). fsetdec.
Qed.

(* ---- the shape of one member ---- *)

Lemma field_typing_one : forall D G l m R,
  field_typing D G (fs_cons l m fs_nil) R ->
  exists Tx, R = row_Ext l Tx row_Empty /\ typing D G m Tx.
Proof.
  intros D G l m R H. inversion H; subst.
  match goal with H1 : field_typing _ _ fs_nil _ |- _ => inversion H1; subst end.
  eexists. split; [ reflexivity | assumption ].
Qed.

Lemma fn_group_after : forall A l m B, fn_group (fs_app A (fs_cons l m B)) -> ~ In l (fs_labels B).
Proof.
  induction A as [|l' e A IH|l' e A IH]; intros l m B H; simpl in H.
  - inversion H as [| l0 e0 fs0 Hg Hn]; subst. exact Hn.
  - inversion H as [| l0 e0 fs0 Hg Hn]; subst. eapply IH; exact Hg.
  - inversion H.
Qed.

Lemma ftv_ctx_bind_gen : forall p0 T k rk G,
  ftv_ctx ((p0 ~ gen G T k rk) ++ G) [=] ftv_ctx G.
Proof.
  intros p0 T k rk G. rewrite ftv_ctx_app. simpl. pose proof (ftv_gen_sub G T k rk). fsetdec.
Qed.

Lemma frv_ctx_bind_gen : forall p0 T k rk G,
  frv_ctx ((p0 ~ gen G T k rk) ++ G) [=] frv_ctx G.
Proof.
  intros p0 T k rk G. rewrite frv_ctx_app. simpl. pose proof (frv_gen_sub G T k rk). fsetdec.
Qed.

(* ---- the members of the whole group ---- *)

Lemma merge_fields : forall D S G p A B m l RA Tx RB k rk k2 rk2 k3 rk3,
  supp_ok D S -> uniq G -> chain RA -> chain RB -> lc m -> p `notin` dom G ->
  (forall a, a `in` qt G (typ_Record (row_app RA RB)) -> k3 a = k a) ->
  (forall r, r `in` qr G (typ_Record (row_app RA RB)) -> rk3 r = rk r) ->
  (forall a, a `in` qt G (typ_Record (row_Ext l Tx row_Empty)) -> k3 a = k2 a) ->
  (forall r, r `in` qr G (typ_Record (row_Ext l Tx row_Empty)) -> rk3 r = rk2 r) ->
  field_typing (grp_env D G (typ_Record (row_app RA RB)) k rk)
    ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G) (open_fields_wrt_exp A (e_fvar_f p)) RA ->
  field_typing (grp_env D G (typ_Record (row_app RA RB)) k rk)
    ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G) (open_fields_wrt_exp B (e_fvar_f p)) RB ->
  pu_fields p l (open_fields_wrt_exp A (e_fvar_f p)) ->
  pu_fields p l (open_fields_wrt_exp B (e_fvar_f p)) ->
  typing (grp_env D G (typ_Record (row_Ext l Tx row_Empty)) k2 rk2) G m Tx ->
  field_typing (grp_env D G (typ_Record (row_app RA (row_Ext l Tx RB))) k3 rk3)
    ((p ~ sch_mono (typ_Record (row_app RA (row_Ext l Tx RB)))) ++ G)
    (fs_app (open_fields_wrt_exp A (e_fvar_f p)) (fs_cons l m (open_fields_wrt_exp B (e_fvar_f p))))
    (row_app RA (row_Ext l Tx RB)).
Proof.
  intros D S G p A B m l RA Tx RB k rk k2 rk2 k3 rk3 HS Hu HA HB Hlc Hp Hk1 Hr1 Hk2 Hr2 HOA HOB HuA HuB Hm.
  assert (Hft1 : ftv_typ (typ_Record (row_app RA RB)) [<=] ftv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (ftv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (Hfr1 : frv_typ (typ_Record (row_app RA RB)) [<=] frv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (frv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (Hft2 : ftv_typ (typ_Record (row_Ext l Tx row_Empty)) [<=] ftv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (ftv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (Hfr2 : frv_typ (typ_Record (row_Ext l Tx row_Empty)) [<=] frv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (frv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (HuT : uniq ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G))
    by exact (proj2 typing_uniq_mut _ _ _ _ HOA).
  assert (HuT3 : uniq ((p ~ sch_mono (typ_Record (row_app RA (row_Ext l Tx RB)))) ++ G))
    by (simpl in HuT |- *; solve_uniq).
  assert (HS3 : exists S3, supp_ok (grp_env D G (typ_Record (row_app RA (row_Ext l Tx RB))) k3 rk3) S3)
    by (eexists; apply supp_ok_ext2; exact HS).
  destruct HS3 as [S3 HS3].
  pose proof (ftv_row_app_eq RA RB HA) as Fa. pose proof (frv_row_app_eq RA RB HA) as Fb.
  assert (HWA : field_typing (grp_env D G (typ_Record (row_app RA (row_Ext l Tx RB))) k3 rk3)
                  ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G) (open_fields_wrt_exp A (e_fvar_f p)) RA).
  { eapply field_typing_wide_env; [ exact HS | exact HuT | exact Hft1 | exact Hfr1 | exact Hk1 | exact Hr1 | | | | | exact HOA ].
    - simpl. unfold ftv_sch. simpl. fsetdec.
    - simpl. unfold frv_sch. simpl. fsetdec.
    - simpl. fsetdec.
    - simpl. fsetdec. }
  assert (HWB : field_typing (grp_env D G (typ_Record (row_app RA (row_Ext l Tx RB))) k3 rk3)
                  ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G) (open_fields_wrt_exp B (e_fvar_f p)) RB).
  { eapply field_typing_wide_env; [ exact HS | exact HuT | exact Hft1 | exact Hfr1 | exact Hk1 | exact Hr1 | | | | | exact HOB ].
    - simpl. unfold ftv_sch. simpl. fsetdec.
    - simpl. unfold frv_sch. simpl. fsetdec.
    - simpl. fsetdec.
    - simpl. fsetdec. }
  pose proof (group_widen _ _ G p _ RA l Tx RB RA HS3 HA HB HWA HuA) as HA3.
  pose proof (group_widen _ _ G p _ RA l Tx RB RB HS3 HA HB HWB HuB) as HB3.
  assert (Hm3 : typing (grp_env D G (typ_Record (row_app RA (row_Ext l Tx RB))) k3 rk3) G m Tx).
  { eapply typing_wide_env; [ exact HS | exact Hu | exact Hft2 | exact Hfr2 | exact Hk2 | exact Hr2 | | | | | exact Hm ].
    - simpl. fsetdec.
    - simpl. fsetdec.
    - simpl. fsetdec.
    - simpl. fsetdec. }
  pose proof (group_member_joined _ _ p _ G m Tx HS3 HuT3 Hm3) as Hmj.
  apply field_typing_app; [ exact HA3 | ].
  apply FT_cons; [ exact Hmj | exact HB3 ].
Qed.
