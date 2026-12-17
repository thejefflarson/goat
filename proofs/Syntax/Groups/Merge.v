(* Merging a group that was split (phase 8, group placement).  The converse of
   `letrec_split_fwd`: what the checker types as `letrec (A ++ B) in letrec
   [l: m] in e'`, `Den`'s one group `letrec (A ++ [l: m] ++ B) in e` types too,
   when the generalized variables of the two rows are disjoint.  The checker
   guarantees that: a member is generalized only after every member it shares
   type variables with has been inferred, so a member it splits off shares none
   with the rest.  Disjointness is what lets one scheme for the whole row
   carry both derivations: the sorts `k3`, `rk3` are the outer part's on its
   variables and the inner part's on its own (`k_join`), each derivation moves
   to the whole group's environment (`Syntax/Groups/Sorts.v`), the outer members
   widen to the row that has `l` (`Syntax/Groups/Widen.v`), and the body, typed under
   the two schemes, is typed under the whole one (`typing_unrename_mut`,
   `Syntax/Groups/Unrename.v`). *)

From Stdlib Require Import List Lia String.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.SubstHM.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.
Require Import Goat.Syntax.Groups.Body.
Require Import Goat.Syntax.Groups.Rename.
Require Import Goat.Syntax.Groups.Letrec.
Require Import Goat.Syntax.Groups.Widen.
Require Import Goat.Syntax.Groups.Sorts.
Require Import Goat.Syntax.Groups.Unrename.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Groups.Denotation.
Require Import Goat.Inference.Renaming.

(* ---- the free variables of a joined row ---- *)

Lemma ftv_row_app_eq : forall RA RB, chain_restrict RA ->
  ftv_row (row_app RA RB) [=] ftv_row RA `union` ftv_row RB.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros RB H; simpl in H; try contradiction.
  - simpl. fsetdec.
  - simpl. specialize (IH RB H). fsetdec.
Qed.

Lemma frv_row_app_eq : forall RA RB, chain_restrict RA ->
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
  supp_ok D S -> uniq G -> chain_restrict RA -> chain_restrict RB -> lc m -> p `notin` dom G ->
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

(* ---- the body of the whole group ---- *)

Lemma merge_body : forall D G e2 p0 p' l RA Tx RB k rk k2 rk2 k3 rk3 T,
  chain_restrict RA -> chain_restrict RB -> row_get l RA = None -> row_get l RB = None -> p' <> p0 ->
  (forall a, a `in` qt G (typ_Record (row_app RA RB)) -> k3 a = k a) ->
  (forall r, r `in` qr G (typ_Record (row_app RA RB)) -> rk3 r = rk r) ->
  (forall a, a `in` qt G (typ_Record (row_Ext l Tx row_Empty)) -> k3 a = k2 a) ->
  (forall r, r `in` qr G (typ_Record (row_Ext l Tx row_Empty)) -> rk3 r = rk2 r) ->
  p0 `notin` fv_exp e2 -> p' `notin` fv_exp e2 ->
  po_exp p0 (open_exp_wrt_exp e2 (e_fvar_f p0)) ->
  typing D ((p' ~ gen G (typ_Record (row_Ext l Tx row_Empty)) k2 rk2) ++
            (p0 ~ gen G (typ_Record (row_app RA RB)) k rk) ++ G)
    (open_exp_wrt_exp_rec 0 (e_fvar_f p') (open_exp_wrt_exp_rec 1 (e_fvar_f p0) (split_body l e2))) T ->
  typing D ((p0 ~ gen G (typ_Record (row_app RA (row_Ext l Tx RB))) k3 rk3) ++ G)
    (open_exp_wrt_exp e2 (e_fvar_f p0)) T.
Proof.
  intros D G e2 p0 p' l RA Tx RB k rk k2 rk2 k3 rk3 T HA HB HnA HnB Hne Hk1 Hr1 Hk2 Hr2 Hp0 Hp' Hpo Hty.
  rewrite (open_split p0 p' l e2 Hp0) in Hty.
  assert (Hfv : p' `notin` fv_exp (open_exp_wrt_exp e2 (e_fvar_f p0))) by (apply fv_open_exp; assumption).
  destruct (po_open_body p0 p' l _ Hpo Hfv Hne) as [Po Po'].
  pose proof (proj1 (typing_unrename_mut p0 p' l G RA Tx RB k rk k2 rk2 k3 rk3 HA HB HnA HnB Hne Hk1 Hr1 Hk2 Hr2)
                _ _ _ _ Hty nil eq_refl Po Po') as Hback.
  rewrite (rn_inv p0 p' l _ Hfv) in Hback. exact Hback.
Qed.

(* ---- the whole statement, back ---- *)

(* The premises are those of the two `T_Letrec` of the split group, the inner
   at one name `p0` of the outer; the rows `R`, `R2` generalize no variable in
   common. *)
Theorem letrec_split_bwd : forall D S G A l m B e2 R k rk R2 k2 rk2 T (L L2 : vars) p0,
  supp_ok D S -> uniq G ->
  fn_group (fs_app A (fs_cons l m B)) -> lc m ->
  rows_apart G (typ_Record R) (typ_Record R2) ->
  (forall p, p `notin` L ->
     field_typing (grp_env D G (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G)
       (open_fields_wrt_exp (fs_app A B) (e_fvar_f p)) R) ->
  (forall p, p `notin` L ->
     pu_fields p l (open_fields_wrt_exp (fs_app A B) (e_fvar_f p)) /\
     po_exp p (open_exp_wrt_exp e2 (e_fvar_f p))) ->
  p0 `notin` L `union` dom G `union` fv_exp m `union` fv_exp e2 ->
  (forall q, q `notin` L2 ->
     field_typing (grp_env D ((p0 ~ gen G (typ_Record R) k rk) ++ G) (typ_Record R2) k2 rk2)
       ((q ~ sch_mono (typ_Record R2)) ++ (p0 ~ gen G (typ_Record R) k rk) ++ G)
       (open_fields_wrt_exp (fs_cons l m fs_nil) (e_fvar_f q)) R2) ->
  (forall q, q `notin` L2 ->
     typing D ((q ~ gen ((p0 ~ gen G (typ_Record R) k rk) ++ G) (typ_Record R2) k2 rk2) ++
               (p0 ~ gen G (typ_Record R) k rk) ++ G)
       (open_exp_wrt_exp (open_exp_wrt_exp_rec 1 (e_fvar_f p0) (split_body l e2)) (e_fvar_f q)) T) ->
  typing D G (e_letrec (fs_app A (fs_cons l m B)) e2) T.
Proof.
  intros D S G A l m B e2 R k rk R2 k2 rk2 T L L2 p0 HS Hu Hfg Hlc Hap Hf Hs Hp0 Hin Hbd.
  destruct (fn_group_split A l m B Hfg) as (HfgAB & _ & HlA).
  pose proof (fn_group_after A l m B Hfg) as HlB.
  assert (HopenAB : forall p, open_fields_wrt_exp (fs_app A B) (e_fvar_f p) =
      fs_app (open_fields_wrt_exp A (e_fvar_f p)) (open_fields_wrt_exp B (e_fvar_f p)))
    by (intros p; unfold open_fields_wrt_exp; apply open_fields_app).
  assert (Hopen : forall p, open_fields_wrt_exp (fs_app A (fs_cons l m B)) (e_fvar_f p) =
      fs_app (open_fields_wrt_exp A (e_fvar_f p)) (fs_cons l m (open_fields_wrt_exp B (e_fvar_f p))))
    by (intros p; unfold open_fields_wrt_exp; rewrite open_fields_app; simpl;
        rewrite (open_lc_rec m 0 _ Hlc); reflexivity).
  (* the decomposition of the outer row at one name *)
  destruct (atom_fresh (L `union` dom G `union` fv_exp m `union` fv_exp e2 `union` {{p0}})) as [pa Hpa].
  destruct (field_typing_app_inv _ _ _ _ _
              (eq_rect _ (fun fs => field_typing _ _ fs _) (Hf pa ltac:(fsetdec)) _ (HopenAB pa)))
    as (RA & RB & HR & HOAa & HOBa).
  subst R.
  pose proof (field_typing_chain _ _ _ _ HOAa) as CA.
  pose proof (field_typing_chain _ _ _ _ HOBa) as CB.
  assert (HnA : row_get l RA = None).
  { eapply row_get_labels; [ exact HOAa | ]. unfold open_fields_wrt_exp. rewrite labels_open_fields. exact HlA. }
  assert (HnB : row_get l RB = None).
  { eapply row_get_labels; [ exact HOBa | ]. unfold open_fields_wrt_exp. rewrite labels_open_fields. exact HlB. }
  assert (Hlen : row_len RA = fs_len A)
    by (rewrite (field_typing_row_len _ _ _ _ HOAa); unfold open_fields_wrt_exp; apply fs_len_open).
  assert (Hsame : forall p, p `notin` L ->
    field_typing (grp_env D G (typ_Record (row_app RA RB)) k rk) ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G)
      (open_fields_wrt_exp A (e_fvar_f p)) RA /\
    field_typing (grp_env D G (typ_Record (row_app RA RB)) k rk) ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G)
      (open_fields_wrt_exp B (e_fvar_f p)) RB).
  { intros p Hp.
    destruct (field_typing_app_inv _ _ _ _ _
                (eq_rect _ (fun fs => field_typing _ _ fs _) (Hf p Hp) _ (HopenAB p)))
      as (RA' & RB' & HR' & HA' & HB').
    pose proof (field_typing_chain _ _ _ _ HA') as CA'.
    assert (Hlen' : row_len RA' = row_len RA)
      by (rewrite (field_typing_row_len _ _ _ _ HA'), Hlen; unfold open_fields_wrt_exp; apply fs_len_open).
    destruct (row_app_len_inj _ _ _ _ CA' CA Hlen' (eq_sym HR')) as [-> ->]. exact (conj HA' HB'). }
  (* the member *)
  destruct (atom_fresh (L2 `union` dom ((p0 ~ gen G (typ_Record (row_app RA RB)) k rk) ++ G) `union` fv_exp m))
    as [q Hq].
  pose proof (Hin q ltac:(fsetdec)) as Hmq.
  rewrite (open_fields_one l m q Hlc) in Hmq.
  destruct (field_typing_one _ _ _ _ _ Hmq) as (Tx & HR2 & Hm0). subst R2.
  assert (Hm1 := typing_drop_mono _ _ _ _ _ _ Hm0 ltac:(fsetdec)).
  assert (Hm2 := typing_drop_binding _ nil p0 _ G _ _ Hm1 ltac:(fsetdec)
                   (ftv_gen_sub _ _ _ _) (frv_gen_sub _ _ _ _)).
  assert (Hm : typing (grp_env D G (typ_Record (row_Ext l Tx row_Empty)) k2 rk2) G m Tx).
  { eapply typing_pw; [ exact Hm2 | ]. unfold grp_env.
    pose proof (ftv_ctx_bind_gen p0 (typ_Record (row_app RA RB)) k rk G) as Ft.
    pose proof (frv_ctx_bind_gen p0 (typ_Record (row_app RA RB)) k rk G) as Fr.
    apply denv_eq_ext_drop; [ rewrite Ft | rewrite Fr ]; reflexivity. }
  (* the sorts of the whole group *)
  set (k3 := k_join (qt G (typ_Record (row_Ext l Tx row_Empty))) k2 k).
  set (rk3 := rk_join_sorts (qr G (typ_Record (row_Ext l Tx row_Empty))) rk2 rk).
  destruct Hap as [Hapt Hapr].
  assert (Hk1 : forall a, a `in` qt G (typ_Record (row_app RA RB)) -> k3 a = k a)
    by (intros a Ha; apply k_join_out; apply Hapt; exact Ha).
  assert (Hr1 : forall r, r `in` qr G (typ_Record (row_app RA RB)) -> rk3 r = rk r)
    by (intros r Hr; apply rk_join_out; apply Hapr; exact Hr).
  assert (Hk2 : forall a, a `in` qt G (typ_Record (row_Ext l Tx row_Empty)) -> k3 a = k2 a)
    by (intros a Ha; apply k_join_in; exact Ha).
  assert (Hr2 : forall r, r `in` qr G (typ_Record (row_Ext l Tx row_Empty)) -> rk3 r = rk2 r)
    by (intros r Hr; apply rk_join_in; exact Hr).
  apply T_Letrec with (L := L `union` dom G `union` fv_exp m `union` fv_exp e2 `union` {{p0}})
    (R := row_app RA (row_Ext l Tx RB)) (k := k3) (rk := rk3).
  - exact Hfg.
  - intros p Hp. rewrite Hopen.
    destruct (Hs p ltac:(fsetdec)) as [Hpu _]. rewrite HopenAB in Hpu. apply pu_fields_app in Hpu as [HuA HuB].
    destruct (Hsame p ltac:(fsetdec)) as [HOA HOB].
    exact (merge_fields D S G p _ _ m l RA Tx RB k rk k2 rk2 k3 rk3 HS Hu CA CB Hlc ltac:(fsetdec)
             Hk1 Hr1 Hk2 Hr2 HOA HOB HuA HuB Hm).
  - intros p Hp.
    destruct (atom_fresh (L2 `union` dom ((p0 ~ gen G (typ_Record (row_app RA RB)) k rk) ++ G)
                `union` fv_exp e2 `union` fv_exp m `union` {{p0}})) as [p' Hp'].
    pose proof (Hbd p' ltac:(fsetdec)) as Hb.
    assert (Hb' : typing D ((p' ~ gen G (typ_Record (row_Ext l Tx row_Empty)) k2 rk2) ++
                            (p0 ~ gen G (typ_Record (row_app RA RB)) k rk) ++ G)
                    (open_exp_wrt_exp_rec 0 (e_fvar_f p') (open_exp_wrt_exp_rec 1 (e_fvar_f p0) (split_body l e2))) T).
    { eapply typing_sch_equiv_ctx; [ exact Hb | ].
      apply ctx_equiv_cons; [ | apply ctx_equiv_refl ].
      apply gen_sets_equiv; [ apply ftv_ctx_bind_gen | apply frv_ctx_bind_gen ]. }
    pose proof (merge_body D G e2 p0 p' l RA Tx RB k rk k2 rk2 k3 rk3 T CA CB HnA HnB
                  ltac:(fsetdec) Hk1 Hr1 Hk2 Hr2 ltac:(fsetdec) ltac:(fsetdec)
                  (proj2 (Hs p0 ltac:(fsetdec))) Hb') as Hp0ty.
    apply (typing_rename_var D G p0 p _ e2 T Hp0ty); [ fsetdec | fsetdec | fsetdec ].
Qed.

(* ---- from the typing of the split group ---- *)

Lemma fn_group_ins : forall A l me B,
  fn_group (fs_app A B) -> fn_group (fs_cons l (e_abs me) fs_nil) ->
  ~ In l (fs_labels A) -> ~ In l (fs_labels B) ->
  fn_group (fs_app A (fs_cons l (e_abs me) B)).
Proof.
  induction A as [|l' e A IH|l' e A IH]; intros l me B HAB Hm HlA HlB; simpl in HAB, HlA |- *.
  - inversion Hm; subst. constructor; assumption.
  - inversion HAB as [| l0 e0 fs0 Hg Hn]; subst.
    constructor.
    + apply IH; [ exact Hg | exact Hm | intro C; apply HlA; right; exact C | exact HlB ].
    + intro C. apply Hn. rewrite fs_labels_app in C |- *. apply in_app_iff in C as [C | C];
        apply in_app_iff; [ left; exact C | ].
      destruct C as [C | C]; [ exfalso; apply HlA; left; symmetry; exact C | right; exact C ].
  - inversion HAB.
Qed.

(* The group `A ++ B` and the member `[l: m]` that a split group is made of
   type `A ++ [l: m] ++ B` as one group, when every derivation of the split
   group has rows that generalize no variable in common.  The labels of `A`
   and `B` avoid `l`. *)
Definition split_rows_apart (D : denv) (G : ctx) (A B : fields) (l : label) (m : exp) : Prop :=
  forall (L : vars) R k rk p0 (L2 : vars) R2 k2 rk2,
    (forall p, p `notin` L ->
       field_typing (grp_env D G (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G)
         (open_fields_wrt_exp (fs_app A B) (e_fvar_f p)) R) ->
    (forall q, q `notin` L2 ->
       field_typing (grp_env D ((p0 ~ gen G (typ_Record R) k rk) ++ G) (typ_Record R2) k2 rk2)
         ((q ~ sch_mono (typ_Record R2)) ++ (p0 ~ gen G (typ_Record R) k rk) ++ G)
         (open_fields_wrt_exp (fs_cons l m fs_nil) (e_fvar_f q)) R2) ->
    rows_apart G (typ_Record R) (typ_Record R2).

Theorem letrec_split_bwd_typing : forall D S G A l m B e2 T Ls,
  supp_ok D S -> uniq G -> lc m ->
  ~ In l (fs_labels A) -> ~ In l (fs_labels B) ->
  split_rows_apart D G A B l m ->
  (forall p, p `notin` Ls ->
     pu_fields p l (open_fields_wrt_exp (fs_app A B) (e_fvar_f p)) /\
     po_exp p (open_exp_wrt_exp e2 (e_fvar_f p))) ->
  typing D G (e_letrec (fs_app A B) (e_letrec (fs_cons l m fs_nil) (split_body l e2))) T ->
  typing D G (e_letrec (fs_app A (fs_cons l m B)) e2) T.
Proof.
  intros D S G A l m B e2 T Ls HS Hu Hlc HlA HlB Hap Hsh H.
  destruct (letrec_inv _ _ _ _ _ H) as (L & R & T2 & k & rk & HfgAB & Hf & Hbody & Hte).
  destruct (atom_fresh (L `union` Ls `union` dom G `union` fv_exp m `union` fv_exp e2)) as [p0 Hp0].
  pose proof (Hbody p0 ltac:(fsetdec)) as Hb0.
  rewrite (open_letrec_one l m _ p0 Hlc) in Hb0.
  destruct (letrec_inv _ _ _ _ _ Hb0) as (L2 & R2 & T2' & k2 & rk2 & Hfg2 & Hin & Hbd & Hte2).
  assert (Hme : exists me, m = e_abs me) by (inversion Hfg2; eexists; reflexivity).
  destruct Hme as [me ->].
  eapply T_ConvD; [ | eapply teqD_trans; [ exact Hte2 | exact Hte ] ].
  exact (letrec_split_bwd D S G A l (e_abs me) B e2 R k rk R2 k2 rk2 T2' (L `union` Ls) L2 p0 HS Hu
           (fn_group_ins A l me B HfgAB Hfg2 HlA HlB) Hlc
           (Hap L R k rk p0 L2 R2 k2 rk2 Hf Hin)
           (fun p Hp => Hf p ltac:(clear -Hp; fsetdec))
           (fun p Hp => Hsh p ltac:(clear -Hp; fsetdec)) ltac:(clear -Hp0; fsetdec) Hin Hbd).
Qed.

(* ---- Den's group, merged ---- *)

Lemma in_group_labels : forall names vs i j,
  In j (fs_labels (group_fields_from names i vs)) -> i <= j /\ j < i + length vs.
Proof.
  induction vs as [|v vs IH]; intros i j H; simpl in H; [ contradiction | ].
  destruct H as [<- | H]; [ simpl; lia | ].
  specialize (IH (S i) j H). simpl. lia.
Qed.

(* The converse of `den_group_split`: the group of the others around the group
   of `v` alone, typed with rows that generalize no variable in common, is
   typed as `wrap_group`, the one group `Den` places. *)
Theorem den_group_merge : forall D Sp G xsA x xsB vsA v vsB b T,
  supp_ok D Sp -> uniq G ->
  Forall lc vsA -> Forall lc vsB -> lc v -> lc b ->
  (forall y, y `in` fv_exp v -> index_in y (xsA ++ x :: xsB) = None) ->
  (forall v', In v' (vsA ++ vsB) -> forall y,
     index_in y (xsA ++ x :: xsB) = Some (length vsA) -> y `notin` fv_exp v') ->
  split_rows_apart D G (group_fields_from (xsA ++ x :: xsB) 0 vsA)
    (group_fields_from (xsA ++ x :: xsB) (S (length vsA)) vsB) (length vsA) v ->
  typing D G
    (e_letrec (fs_app (group_fields_from (xsA ++ x :: xsB) 0 vsA)
                      (group_fields_from (xsA ++ x :: xsB) (S (length vsA)) vsB))
       (e_letrec (fs_cons (length vsA) v fs_nil)
          (split_body (length vsA) (bind_group (xsA ++ x :: xsB) b)))) T ->
  typing D G (wrap_group (xsA ++ x :: xsB) (vsA ++ v :: vsB) b) T.
Proof.
  intros D Sp G xsA x xsB vsA v vsB b T HS Hu HlA HlB Hv Hb Hfree Hnot Hap H.
  remember (xsA ++ x :: xsB) as names eqn:Hnames.
  assert (Hw : wrap_group names (vsA ++ v :: vsB) b =
               e_letrec (group_fields names (vsA ++ v :: vsB)) (bind_group names b))
    by (subst names; destruct xsA; reflexivity).
  rewrite Hw. unfold group_fields. rewrite group_fields_from_split. simpl.
  assert (Hm : bind_group names v = v)
    by (apply bind_group_free; intros y Hy; apply Hfree; exact Hy).
  rewrite Hm.
  refine (letrec_split_bwd_typing D Sp G _ (length vsA) v _ (bind_group names b) T
            (fv_list (vsA ++ vsB) `union` fv_exp b) HS Hu Hv _ _ Hap _ H).
  - intro C. apply in_group_labels in C. lia.
  - intro C. apply in_group_labels in C. lia.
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
