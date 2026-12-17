(* Splitting a member off a recursive group, the whole statement (phase 8,
   group placement).  For a group `A ++ [l: m] ++ B` whose members `A ++ B`
   read the group's name by projection and never project `l`, and whose `m`
   is closed, `letrec (A ++ [l: m] ++ B) in e` types at `T` only if
   `letrec (A ++ B) in letrec [l: m] in e'` does, where `e'` reads `m` from
   the inner group (`split_body`).  The premises of the two groups come from
   `group_split_premises` and the body from `typing_rename`; what ties them
   is one decomposition `(RA, Tx, RB)` of the group's row for the whole run of
   fresh names, which the number of fields before `l` fixes. *)

From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.
Require Import Goat.Syntax.Groups.Body.
Require Import Goat.Syntax.Groups.Rename.

(* ---- the shape of the members ---- *)

Fixpoint fs_len (fs : fields) : nat :=
  match fs with
  | fs_nil => 0
  | fs_cons _ _ fs' | fs_meth _ _ fs' => S (fs_len fs')
  end.

Fixpoint row_len (R : row) : nat :=
  match R with
  | row_Ext _ _ R' => S (row_len R')
  | _ => 0
  end.

Lemma fs_len_open : forall k u fs, fs_len (open_fields_wrt_exp_rec k u fs) = fs_len fs.
Proof. induction fs; simpl; auto. Qed.

Lemma open_fields_app : forall k u A B,
  open_fields_wrt_exp_rec k u (fs_app A B) =
  fs_app (open_fields_wrt_exp_rec k u A) (open_fields_wrt_exp_rec k u B).
Proof. induction A; intros B; simpl; [ reflexivity | | ]; rewrite IHA; reflexivity. Qed.

Lemma fs_labels_app : forall A B, fs_labels (fs_app A B) = fs_labels A ++ fs_labels B.
Proof. induction A; intros B; simpl; [ reflexivity | | ]; rewrite IHA; reflexivity. Qed.

Lemma field_typing_row_len : forall fs D G R, field_typing D G fs R -> row_len R = fs_len fs.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros D G R H; inversion H; subst; simpl;
    [ reflexivity | f_equal; eapply IH; eassumption | f_equal; eapply IH; eassumption ].
Qed.

Lemma row_get_labels : forall fs D G R l, field_typing D G fs R ->
  ~ In l (fs_labels fs) -> row_get l R = None.
Proof.
  induction fs as [|l' e fs IH|l' e fs IH]; intros D G R l H Hn; inversion H; subst; simpl in *; auto.
  - destruct (Nat.eqb l l') eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply Hn. left. symmetry. exact E.
    + eapply IH; [ eassumption | intro C; apply Hn; right; exact C ].
  - destruct (Nat.eqb l l') eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply Hn. left. symmetry. exact E.
    + eapply IH; [ eassumption | intro C; apply Hn; right; exact C ].
Qed.

Lemma row_app_len_inj : forall RA RA' X X', chain_restrict RA -> chain_restrict RA' ->
  row_len RA = row_len RA' -> row_app RA X = row_app RA' X' -> RA = RA' /\ X = X'.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros RA' X X' H H' Hl He; simpl in H; try contradiction.
  - destruct RA' as [| rv |a' Ta' RA'| ma mP mT mR]; simpl in H', Hl; try contradiction; try discriminate.
    simpl in He. split; [ reflexivity | exact He ].
  - destruct RA' as [| rv |a' Ta' RA'| ma mP mT mR]; simpl in H', Hl; try contradiction; try discriminate.
    simpl in He. injection He as <- <- He. injection Hl as Hl.
    destruct (IH RA' X X' H H' Hl He) as [<- <-]. split; reflexivity.
Qed.

Lemma fn_group_split : forall A l m B, fn_group (fs_app A (fs_cons l m B)) ->
  fn_group (fs_app A B) /\ (exists me, m = e_abs me) /\ ~ In l (fs_labels A).
Proof.
  induction A as [|l' e A IH|l' e A IH]; intros l m B H; simpl in H.
  - inversion H as [| l0 e0 fs0 Hg Hn]; subst. split; [ assumption | split; [ eexists; reflexivity | simpl; tauto ] ].
  - inversion H as [| l0 e0 fs0 Hg Hn]; subst. destruct (IH l m B Hg) as (Ha & Hb & Hc).
    split; [ | split; [ exact Hb | ] ].
    + simpl. constructor; [ exact Ha | ].
      intro C. apply Hn. rewrite fs_labels_app in C |- *. apply in_app_iff in C as [C | C];
        apply in_app_iff; [ left; exact C | right; right; exact C ].
    + simpl. intros [C | C]; [ | apply Hc; exact C ].
      subst l'. apply Hn. rewrite fs_labels_app. apply in_app_iff. right. left. reflexivity.
  - inversion H.
Qed.

Lemma open_lc_rec : forall m k u, lc m -> open_exp_wrt_exp_rec k u m = m.
Proof. intros m k u H. exact (proj1 lc_at_open_id_mut m 0 H k u (Nat.le_0_l k)). Qed.

Lemma open_letrec_one : forall l m b p, lc m ->
  open_exp_wrt_exp (e_letrec (fs_cons l m fs_nil) b) (e_fvar_f p) =
  e_letrec (fs_cons l m fs_nil) (open_exp_wrt_exp_rec 1 (e_fvar_f p) b).
Proof.
  intros l m b p H. unfold open_exp_wrt_exp. cbn [open_exp_wrt_exp_rec open_fields_wrt_exp_rec].
  rewrite (open_lc_rec m 1 _ H). reflexivity.
Qed.

Lemma open_fields_one : forall l m p, lc m ->
  open_fields_wrt_exp (fs_cons l m fs_nil) (e_fvar_f p) = fs_cons l m fs_nil.
Proof.
  intros l m p H. unfold open_fields_wrt_exp. cbn [open_fields_wrt_exp_rec].
  rewrite (open_lc_rec m 0 _ H). reflexivity.
Qed.

(* ---- the whole statement, forward ---- *)

Theorem letrec_split_fwd : forall D S G A l m B e2 R T k rk (L : vars),
  supp_ok D S -> uniq G ->
  fn_group (fs_app A (fs_cons l m B)) -> lc m ->
  (forall p, p `notin` L ->
     field_typing (grp_env D G (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G)
       (open_fields_wrt_exp (fs_app A (fs_cons l m B)) (e_fvar_f p)) R) ->
  (forall p, p `notin` L ->
     typing D ((p ~ gen G (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f p)) T) ->
  (forall p, p `notin` L ->
     pu_fields p l (open_fields_wrt_exp (fs_app A B) (e_fvar_f p)) /\
     po_exp p (open_exp_wrt_exp e2 (e_fvar_f p))) ->
  typing D G (e_letrec (fs_app A B) (e_letrec (fs_cons l m fs_nil) (split_body l e2))) T.
Proof.
  intros D S G A l m B e2 R T k rk L HS Hu Hfg Hlc Hf Hb Hs.
  destruct (fn_group_split A l m B Hfg) as (HfgAB & (me & Hme) & HlA).
  assert (Hopen : forall p, open_fields_wrt_exp (fs_app A (fs_cons l m B)) (e_fvar_f p) =
      fs_app (open_fields_wrt_exp A (e_fvar_f p)) (fs_cons l m (open_fields_wrt_exp B (e_fvar_f p)))).
  { intros p. unfold open_fields_wrt_exp. rewrite open_fields_app. simpl.
    rewrite (open_lc_rec m 0 _ Hlc). reflexivity. }
  assert (HopenAB : forall p, open_fields_wrt_exp (fs_app A B) (e_fvar_f p) =
      fs_app (open_fields_wrt_exp A (e_fvar_f p)) (open_fields_wrt_exp B (e_fvar_f p))).
  { intros p. unfold open_fields_wrt_exp. apply open_fields_app. }
  (* the premises of the two groups, at any name fresh for everything *)
  assert (Hprem : forall p, p `notin` L `union` dom G `union` fv_exp m `union` fv_exp e2 ->
    exists RA Tx RB, R = row_app RA (row_Ext l Tx RB) /\ chain_restrict RA /\ chain_restrict RB /\
      field_typing (grp_env D G (typ_Record (row_app RA RB)) k rk)
        ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G)
        (open_fields_wrt_exp (fs_app A B) (e_fvar_f p)) (row_app RA RB) /\
      typing (grp_env D G (typ_Record (row_Ext l Tx row_Empty)) k rk) G m Tx /\
      row_len RA = fs_len A /\ row_get l RA = None).
  { intros p Hp.
    assert (HpL : p `notin` L) by (clear -Hp; fsetdec).
    assert (Hpm : p `notin` fv_exp m) by (clear -Hp; fsetdec).
    pose proof (Hf p HpL) as H. rewrite Hopen in H.
    destruct (Hs p HpL) as [Hpu _]. rewrite HopenAB in Hpu.
    destruct (group_split_premises D S G p _ l m _ R k rk HS Hu H Hpm Hpu)
      as (RA & Tx & RB & HR & CA & CB & Hg & Hm & HAf).
    exists RA, Tx, RB.
    refine (conj HR (conj CA (conj CB (conj _ (conj Hm (conj _ _)))))).
    - rewrite HopenAB. exact Hg.
    - rewrite (field_typing_row_len _ _ _ _ HAf). unfold open_fields_wrt_exp. apply fs_len_open.
    - eapply row_get_labels; [ exact HAf | ]. unfold open_fields_wrt_exp. rewrite labels_open_fields. exact HlA. }
  destruct (atom_fresh (L `union` dom G `union` fv_exp m `union` fv_exp e2)) as [p0 Hp0].
  destruct (Hprem p0 Hp0) as (RA & Tx & RB & HR & CA & CB & _ & _ & HlenA & Hnone).
  (* every fresh name gives the same decomposition of the row *)
  assert (Hsame : forall p, p `notin` L `union` dom G `union` fv_exp m `union` fv_exp e2 ->
    field_typing (grp_env D G (typ_Record (row_app RA RB)) k rk)
      ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G)
      (open_fields_wrt_exp (fs_app A B) (e_fvar_f p)) (row_app RA RB) /\
    typing (grp_env D G (typ_Record (row_Ext l Tx row_Empty)) k rk) G m Tx).
  { intros p Hp.
    destruct (Hprem p Hp) as (RA' & Tx' & RB' & HR' & CA' & CB' & Hg' & Hm' & HlenA' & _).
    rewrite HR in HR'.
    destruct (row_app_len_inj _ _ _ _ CA CA' (eq_trans HlenA (eq_sym HlenA')) HR') as [-> Heq].
    injection Heq as <- <-. exact (conj Hg' Hm'). }
  destruct (Hsame p0 Hp0) as [_ Hm0].
  subst R. subst m.
  apply T_Letrec with (L := L `union` dom G `union` fv_exp (e_abs me) `union` fv_exp e2)
    (R := row_app RA RB) (k := k) (rk := rk).
  - exact HfgAB.
  - intros p Hp. exact (proj1 (Hsame p Hp)).
  - intros p Hp.
    assert (HpL : p `notin` L `union` dom G `union` fv_exp (e_abs me) `union` fv_exp e2) by exact Hp.
    destruct (Hs p ltac:(clear -Hp; fsetdec)) as [_ Hpo].
    pose proof (Hb p ltac:(clear -Hp; fsetdec)) as Hbody.
    assert (Hpe2 : p `notin` fv_exp e2) by (clear -Hp; fsetdec).
    assert (HpG : p `notin` dom G) by (clear -Hp; fsetdec).
    rewrite (open_letrec_one l (e_abs me) _ p Hlc).
    assert (Hset_t : ftv_ctx ((p ~ gen G (typ_Record (row_app RA RB)) k rk) ++ G) [=] ftv_ctx G).
    { rewrite ftv_ctx_app. simpl.
      pose proof (ftv_gen_sub G (typ_Record (row_app RA RB)) k rk). fsetdec. }
    assert (Hset_r : frv_ctx ((p ~ gen G (typ_Record (row_app RA RB)) k rk) ++ G) [=] frv_ctx G).
    { rewrite frv_ctx_app. simpl.
      pose proof (frv_gen_sub G (typ_Record (row_app RA RB)) k rk). fsetdec. }
    apply T_Letrec with
      (L := L `union` dom G `union` fv_exp (e_abs me) `union` fv_exp e2 `union` {{p}})
      (R := row_Ext l Tx row_Empty) (k := k) (rk := rk).
    + constructor; [ constructor | intro C; inversion C ].
    + intros p' Hp'.
      assert (Hp'G : p' `notin` dom G) by (clear -Hp'; fsetdec).
      assert (Hp'p : p' <> p) by (clear -Hp'; fsetdec).
      rewrite (open_fields_one l (e_abs me) p' Hlc).
      apply FT_cons; [ | apply FT_nil; solve_uniq ].
      eapply typing_pw.
      * eapply (typing_weaken _ _ nil ((p' ~ sch_mono (typ_Record (row_Ext l Tx row_Empty))) ++
                 (p ~ gen G (typ_Record (row_app RA RB)) k rk)) G).
        -- apply supp_ok_ext2. exact HS.
        -- exact Hm0.
        -- solve_uniq.
      * apply denv_eq_ext_drop; rewrite ?Hset_t, ?Hset_r; reflexivity.
    + intros p' Hp'.
      assert (Hp'G : p' `notin` dom G) by (clear -Hp'; fsetdec).
      assert (Hp'p : p' <> p) by (clear -Hp'; fsetdec).
      unfold open_exp_wrt_exp at 1. rewrite open_split by exact Hpe2.
      assert (Hq : p' `notin` dom ((p ~ gen G (typ_Record (row_app RA (row_Ext l Tx RB))) k rk) ++ G))
        by (simpl; clear -Hp'G Hp'p; fsetdec).
      pose proof (proj1 (typing_rename_mut p p' l G RA Tx RB k rk CA CB Hnone) _ _ _ _ Hbody nil eq_refl Hq Hpo)
        as Hren.
      eapply typing_sch_equiv_ctx; [ exact Hren | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; rewrite ?Hset_t, ?Hset_r; reflexivity.
Qed.
