(* A group's typing does not see the labels of its members (phase 8, group
   placement).  In `letrec fs in e` the members of `fs` are read by position:
   the body, and each member, reaches member `l` as the projection `p.l` of the
   group name.  Renumbering the labels, `s`, in the fields and in those
   projections gives a term typed at the same type: `relabel_letrec_typing`.

   The group name's scheme changes only in the labels of its row, so an
   instance of the old scheme that unfolds to a record with a field `l'` is
   matched by an instance of the new one with a field `s l'`
   (`hproj_mono`, `hproj_gen`); `typing_relabel_mut` runs that through the
   derivation, with the group name read only through projections (`po_exp`).
   `s` must be one-to-one on the group's labels (`inj_on`), which is what
   keeps the labels distinct. *)

From Stdlib Require Import List Lia.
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
Require Import Goat.Syntax.Groups.Widen.

(* ---- the rewrite on a term whose group name is open ---- *)

Fixpoint rl (s : label -> label) (p : var) (e : exp) {struct e} : exp :=
  match e with
  | e_fvar_b i => e_fvar_b i
  | e_fvar_f y => e_fvar_f y
  | e_num n => e_num n
  | e_dec d => e_dec d
  | e_true => e_true
  | e_false => e_false
  | e_abs b => e_abs (rl s p b)
  | e_app a b => e_app (rl s p a) (rl s p b)
  | e_let a b => e_let (rl s p a) (rl s p b)
  | e_letrec fs b => e_letrec (rl_fields s p fs) (rl s p b)
  | e_rec fs => e_rec (rl_fields s p fs)
  | e_proj a l' => e_proj (rl s p a) (if is_name p a then s l' else l')
  | e_unit => e_unit
  | e_str q => e_str q
  | e_ite a b c => e_ite (rl s p a) (rl s p b) (rl s p c)
  | e_bin a o b => e_bin (rl s p a) o (rl s p b)
  | e_tofloat a => e_tofloat (rl s p a)
  | e_con w tg a => e_con w tg (rl s p a)
  | e_match w a ars => e_match w (rl s p a) (rl_arms s p ars)
  | e_spread a l' b => e_spread (rl s p a) l' (rl s p b)
  | e_restrict a l' => e_restrict (rl s p a) l'
  | e_fold a => e_fold (rl s p a)
  | e_unfold a => e_unfold (rl s p a)
  end
with rl_fields (s : label -> label) (p : var) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l' e fs' => fs_cons l' (rl s p e) (rl_fields s p fs')
  | fs_meth l' e fs' => fs_meth l' (rl s p e) (rl_fields s p fs')
  end
with rl_arms (s : label -> label) (p : var) (ars : arms) {struct ars} : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (rl s p e)
  | arms_cons tg e ars' => arms_cons tg (rl s p e) (rl_arms s p ars')
  end.

Lemma rl_open_mut : forall s p x, x <> p ->
  (forall e k, rl s p (open_exp_wrt_exp_rec k (e_fvar_f x) e) =
               open_exp_wrt_exp_rec k (e_fvar_f x) (rl s p e)) /\
  (forall fs k, rl_fields s p (open_fields_wrt_exp_rec k (e_fvar_f x) fs) =
                open_fields_wrt_exp_rec k (e_fvar_f x) (rl_fields s p fs)) /\
  (forall ars k, rl_arms s p (open_arms_wrt_exp_rec k (e_fvar_f x) ars) =
                 open_arms_wrt_exp_rec k (e_fvar_f x) (rl_arms s p ars)).
Proof.
  intros s p x Hx. apply exp_fields_mutind;
    try (intros; simpl; f_equal; auto; fail).
  - intros i k. cbn [rl open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; reflexivity.
  - intros e0 IH l' k. cbn [open_exp_wrt_exp_rec rl].
    rewrite (is_name_open p x e0 k Hx). f_equal. apply IH.
Qed.

Lemma rl_open_exp : forall s p x e, x <> p ->
  rl s p (open_exp_wrt_exp e (e_fvar_f x)) = open_exp_wrt_exp (rl s p e) (e_fvar_f x).
Proof. intros s p x e Hx. exact (proj1 (rl_open_mut s p x Hx) e 0). Qed.

Lemma rl_open_fields : forall s p x fs, x <> p ->
  rl_fields s p (open_fields_wrt_exp fs (e_fvar_f x)) =
  open_fields_wrt_exp (rl_fields s p fs) (e_fvar_f x).
Proof. intros s p x fs Hx. exact (proj1 (proj2 (rl_open_mut s p x Hx)) fs 0). Qed.

Lemma rl_is_gen_mut : forall s p,
  (forall e, is_gen_value (rl s p e) = is_gen_value e) /\
  (forall fs, is_gen_fields (rl_fields s p fs) = is_gen_fields fs) /\
  (forall ars : arms, True).
Proof.
  intros s p. apply exp_fields_mutind; try (intros; exact I);
    try (intros; simpl; repeat match goal with H : _ = _ |- _ => rewrite H end; reflexivity).
Qed.

Lemma rl_is_gen : forall s p e, is_gen_value (rl s p e) = is_gen_value e.
Proof. intros. exact (proj1 (rl_is_gen_mut s p) e). Qed.

Lemma rl_let_open : forall s p e, let_open (rl s p e) = let_open e.
Proof. intros s p e. destruct e; reflexivity. Qed.

Lemma rl_fields_labels : forall s p fs, fs_labels (rl_fields s p fs) = fs_labels fs.
Proof. induction fs; simpl; [ reflexivity | | ]; f_equal; assumption. Qed.

Lemma rl_fn_group : forall s p fs, fn_group fs -> fn_group (rl_fields s p fs).
Proof.
  intros s p fs H. induction H; simpl; constructor; try assumption.
  rewrite rl_fields_labels. assumption.
Qed.

Lemma rl_fields_no_meth : forall s p fs, no_meth (rl_fields s p fs) = no_meth fs.
Proof. induction fs; simpl; auto. Qed.

Lemma rl_meths_shared : forall s p Rs fs R,
  meths_shared Rs fs R -> meths_shared Rs (rl_fields s p fs) R.
Proof. intros s p Rs fs R H. induction H; simpl; econstructor; eassumption. Qed.

Lemma rl_arms_idx : forall s p ars, arms_idx (rl_arms s p ars) = arms_idx ars.
Proof. induction ars; simpl; auto. f_equal. assumption. Qed.

Lemma rl_arms_default : forall s p ars,
  arms_default (rl_arms s p ars) = option_map (rl s p) (arms_default ars).
Proof. induction ars; simpl; auto. Qed.

Lemma rl_arms_find : forall s p tg ars,
  arms_find tg (rl_arms s p ars) = option_map (rl s p) (arms_find tg ars).
Proof. intros. induction ars; simpl; auto. destruct (Nat.eqb tg tg0); simpl; auto. Qed.

Lemma rl_arms_wf : forall s p w ars, arms_wf w ars -> arms_wf w (rl_arms s p ars).
Proof.
  intros s p w ars (H1 & H2 & H3). unfold arms_wf. rewrite rl_arms_idx, rl_arms_default.
  split; [ exact H1 | split; [ exact H2 | ] ].
  destruct H3 as [H3 | H3]; [ left | right; exact H3 ].
  destruct (arms_default ars); simpl; [ discriminate | contradiction ].
Qed.

(* The rewrite moves no name, so a name read only through projections still is. *)
Lemma po_rl_mut : forall s p q,
  (forall e, po_exp q e -> po_exp q (rl s p e)) /\
  (forall fs, po_fields q fs -> po_fields q (rl_fields s p fs)) /\
  (forall ars, po_arms q ars -> po_arms q (rl_arms s p ars)).
Proof.
  intros s p q. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
         repeat split; eauto; fail).
  intros e0 IH l' H. simpl in H |- *.
  destruct H as [-> | H]; [ left; reflexivity | right; apply IH; exact H ].
Qed.

(* ---- the rewrite on the bound term ---- *)

Definition is_bv (k : nat) (a : exp) : bool :=
  match a with e_fvar_b i => Nat.eqb i k | _ => false end.

(* Under `k` binders the group is the index `k`. *)
Fixpoint rlb (s : label -> label) (k : nat) (e : exp) {struct e} : exp :=
  match e with
  | e_fvar_b i => e_fvar_b i
  | e_fvar_f y => e_fvar_f y
  | e_num n => e_num n
  | e_dec d => e_dec d
  | e_true => e_true
  | e_false => e_false
  | e_abs b => e_abs (rlb s (S k) b)
  | e_app a b => e_app (rlb s k a) (rlb s k b)
  | e_let a b => e_let (rlb s k a) (rlb s (S k) b)
  | e_letrec fs b => e_letrec (rlb_fields s (S k) fs) (rlb s (S k) b)
  | e_rec fs => e_rec (rlb_fields s k fs)
  | e_proj a l' => e_proj (rlb s k a) (if is_bv k a then s l' else l')
  | e_unit => e_unit
  | e_str q => e_str q
  | e_ite a b c => e_ite (rlb s k a) (rlb s k b) (rlb s k c)
  | e_bin a o b => e_bin (rlb s k a) o (rlb s k b)
  | e_tofloat a => e_tofloat (rlb s k a)
  | e_con w tg a => e_con w tg (rlb s k a)
  | e_match w a ars => e_match w (rlb s k a) (rlb_arms s k ars)
  | e_spread a l' b => e_spread (rlb s k a) l' (rlb s k b)
  | e_restrict a l' => e_restrict (rlb s k a) l'
  | e_fold a => e_fold (rlb s k a)
  | e_unfold a => e_unfold (rlb s k a)
  end
with rlb_fields (s : label -> label) (k : nat) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l' e fs' => fs_cons l' (rlb s k e) (rlb_fields s k fs')
  | fs_meth l' e fs' => fs_meth l' (rlb s k e) (rlb_fields s k fs')
  end
with rlb_arms (s : label -> label) (k : nat) (ars : arms) {struct ars} : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (rlb s k e)
  | arms_cons tg e ars' => arms_cons tg (rlb s (S k) e) (rlb_arms s k ars')
  end.

Lemma is_name_open_bv : forall p a k, p `notin` fv_exp a ->
  is_name p (open_exp_wrt_exp_rec k (e_fvar_f p) a) = is_bv k a.
Proof. intros p a k H. exact (is_name_open_p p a k H). Qed.

(* Opening the rewritten term is the rewrite of the opened term. *)
Lemma open_rlb_mut : forall s p,
  (forall e k, p `notin` fv_exp e ->
     open_exp_wrt_exp_rec k (e_fvar_f p) (rlb s k e) = rl s p (open_exp_wrt_exp_rec k (e_fvar_f p) e)) /\
  (forall fs k, p `notin` fv_fields fs ->
     open_fields_wrt_exp_rec k (e_fvar_f p) (rlb_fields s k fs) =
     rl_fields s p (open_fields_wrt_exp_rec k (e_fvar_f p) fs)) /\
  (forall ars k, p `notin` fv_arms ars ->
     open_arms_wrt_exp_rec k (e_fvar_f p) (rlb_arms s k ars) =
     rl_arms s p (open_arms_wrt_exp_rec k (e_fvar_f p) ars)).
Proof.
  intros s p. apply exp_fields_mutind.
  - intros i k _. cbn [rlb open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; reflexivity.
  - intros y k _. reflexivity.
  - intros n k _. reflexivity.
  - intros d k _. reflexivity.
  - intros k _. reflexivity.
  - intros k _. reflexivity.
  - intros b IH k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros a IHa b IHb k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHa | apply IHb ]; assumption.
  - intros a IHa b IHb k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHa | apply IHb ]; assumption.
  - intros fs IHfs b IHb k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHfs | apply IHb ]; assumption.
  - intros fs IH k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros a IH l' k Hp. simpl in Hp.
    cbn [rlb open_exp_wrt_exp_rec rl]. rewrite (is_name_open_bv p a k Hp).
    f_equal. apply IH. exact Hp.
  - intros k _. reflexivity.
  - intros q k _. reflexivity.
  - intros a IHa b IHb c IHc k Hp. simpl in Hp |- *.
    destruct (notin_union_two _ _ _ Hp) as [H1 H23]. destruct (notin_union_two _ _ _ H23) as [H2 H3].
    f_equal; [ apply IHa | apply IHb | apply IHc ]; assumption.
  - intros a IHa o b IHb k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHa | apply IHb ]; assumption.
  - intros a IH k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros w tg a IH k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros w a IHa ars IHars k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHa | apply IHars ]; assumption.
  - intros a IHa l' b IHb k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHa | apply IHb ]; assumption.
  - intros a IH l' k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros a IH k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros a IH k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros k _. reflexivity.
  - intros l' e IHe fs IHfs k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHe | apply IHfs ]; assumption.
  - intros l' e IHe fs IHfs k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHe | apply IHfs ]; assumption.
  - intros k _. reflexivity.
  - intros e IH k Hp. simpl in Hp |- *. f_equal. apply IH. exact Hp.
  - intros tg e IHe ars IHars k Hp. simpl in Hp |- *. destruct (notin_union_two _ _ _ Hp) as [H1 H2].
    f_equal; [ apply IHe | apply IHars ]; assumption.
Qed.

Lemma open_rlb : forall s p e, p `notin` fv_exp e ->
  open_exp_wrt_exp (rlb s 0 e) (e_fvar_f p) = rl s p (open_exp_wrt_exp e (e_fvar_f p)).
Proof. intros s p e H. exact (proj1 (open_rlb_mut s p) e 0 H). Qed.

Lemma open_rlb_fields : forall s p fs, p `notin` fv_fields fs ->
  open_fields_wrt_exp (rlb_fields s 0 fs) (e_fvar_f p) = rl_fields s p (open_fields_wrt_exp fs (e_fvar_f p)).
Proof. intros s p fs H. exact (proj1 (proj2 (open_rlb_mut s p)) fs 0 H). Qed.

(* ---- relabelling the fields and the row ---- *)

Fixpoint lab_fields (s : label -> label) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l e fs' => fs_cons (s l) e (lab_fields s fs')
  | fs_meth l e fs' => fs_meth (s l) e (lab_fields s fs')
  end.

Fixpoint lab_row (s : label -> label) (R : row) {struct R} : row :=
  match R with
  | row_Empty => row_Empty
  | row_Var a => row_Var a
  | row_Ext l T R' => row_Ext (s l) T (lab_row s R')
  | row_Maybe l P T R' => row_Maybe (s l) P T (lab_row s R')
  end.

Fixpoint row_labels_relabel (R : row) : list label :=
  match R with
  | row_Ext l _ R' => l :: row_labels_relabel R'
  | row_Maybe l _ _ R' => l :: row_labels_relabel R'
  | _ => []
  end.

Definition inj_on (s : label -> label) (ls : list label) : Prop :=
  forall a b, In a ls -> In b ls -> s a = s b -> a = b.

Lemma inj_on_cons : forall s a ls, inj_on s (a :: ls) -> inj_on s ls.
Proof. intros s a ls H x y Hx Hy. apply H; right; assumption. Qed.

Lemma fs_labels_lab : forall s fs, fs_labels (lab_fields s fs) = List.map s (fs_labels fs).
Proof. induction fs; simpl; [ reflexivity | | ]; f_equal; assumption. Qed.

Lemma rlb_fields_labels : forall s k fs, fs_labels (rlb_fields s k fs) = fs_labels fs.
Proof. induction fs; simpl; [ reflexivity | | ]; f_equal; assumption. Qed.

Lemma open_lab_fields : forall s k u fs,
  open_fields_wrt_exp_rec k u (lab_fields s fs) = lab_fields s (open_fields_wrt_exp_rec k u fs).
Proof. induction fs; simpl; [ reflexivity | | ]; f_equal; assumption. Qed.

Lemma ftv_row_lab : forall s R, ftv_row (lab_row s R) = ftv_row R.
Proof. induction R; simpl; try rewrite IHR; reflexivity. Qed.

Lemma frv_row_lab : forall s R, frv_row (lab_row s R) = frv_row R.
Proof. induction R; simpl; try rewrite IHR; reflexivity. Qed.

Lemma field_typing_labels : forall fs D G R, field_typing D G fs R -> row_labels_relabel R = fs_labels fs.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros D G R H; inversion H; subst; simpl; [ reflexivity | | ];
    f_equal; eapply IH; eassumption.
Qed.

Lemma field_typing_lab : forall s fs D G R, field_typing D G fs R ->
  field_typing D G (lab_fields s fs) (lab_row s R).
Proof.
  intros s. induction fs as [|l e fs IH|l e fs IH]; intros D G R H; inversion H; subst; simpl.
  - exact H.
  - eapply FT_cons; [ eassumption | apply IH; eassumption ].
  - eapply FT_meth; [ eassumption | apply IH; eassumption ].
Qed.

Lemma fn_group_lab : forall s k fs, fn_group fs -> inj_on s (fs_labels fs) ->
  fn_group (lab_fields s (rlb_fields s k fs)).
Proof.
  intros s k fs H. induction H; intros Hi; simpl.
  - constructor.
  - constructor.
    + apply IHfn_group. eapply inj_on_cons. exact Hi.
    + rewrite fs_labels_lab, rlb_fields_labels. intro C. apply in_map_iff in C as (x & Hx & Hin).
      apply H0. assert (Hxl : x = l) by (apply Hi; [ right; exact Hin | left; reflexivity | exact Hx ]).
      subst x. exact Hin.
Qed.

(* ---- an instance of the group's scheme, relabelled ---- *)

Lemma row_get_in : forall R l T0, chain_restrict R -> row_get l R = Some T0 -> In l (row_labels_relabel R).
Proof.
  induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros l T0 H Hg; simpl in H, Hg; try contradiction;
    try discriminate.
  simpl. destruct (Nat.eqb l a) eqn:E.
  - apply Nat.eqb_eq in E. left. symmetry. exact E.
  - right. eapply IH; eassumption.
Qed.

Lemma row_get_lab : forall s R l T0, chain_restrict R -> inj_on s (row_labels_relabel R) -> row_get l R = Some T0 ->
  row_get (s l) (lab_row s R) = Some T0.
Proof.
  intros s. induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros l T0 H Hi Hg; simpl in H, Hg; try contradiction;
    try discriminate.
  simpl. destruct (Nat.eqb l a) eqn:E.
  - apply Nat.eqb_eq in E. subst a. rewrite Nat.eqb_refl. exact Hg.
  - assert (Hne : s l <> s a).
    { intro C. apply Nat.eqb_neq in E. apply E. apply Hi; [ right; eapply row_get_in; eassumption | left; reflexivity | exact C ]. }
    rewrite (proj2 (Nat.eqb_neq _ _) Hne). apply IH; [ exact H | eapply inj_on_cons; exact Hi | exact Hg ].
Qed.

Lemma lab_teq : forall D s Rc l' T R0, chain_restrict Rc -> inj_on s (row_labels_relabel Rc) ->
  teqD D (typ_Record Rc) (typ_Record (row_Ext l' T R0)) ->
  exists R', teqD D (typ_Record (lab_row s Rc)) (typ_Record (row_Ext (s l') T R')).
Proof.
  intros D s Rc l' T R0 Hc Hi Ht.
  destruct (teqD_rec_inv D Rc l' T R0 Hc Ht) as (T0 & Hg & Hte).
  apply (teqD_rec_get D (lab_row s Rc) (s l') T0 T);
    [ | apply (row_get_lab s Rc l' T0 Hc Hi Hg) | exact Hte ].
  clear -Hc. induction Rc as [| rv |a Ta R IH| ma mP mT mR mIH]; simpl in Hc |- *; auto.
Qed.

Lemma ap_row_lab : forall st sr s R, chain_restrict R ->
  ap_row st sr (lab_row s R) = lab_row s (ap_row st sr R).
Proof.
  intros st sr s. induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros H; simpl in H; try contradiction.
  - reflexivity.
  - simpl. f_equal. apply IH. exact H.
Qed.

Lemma row_labels_ap : forall st sr R, chain_restrict R -> row_labels_relabel (ap_row st sr R) = row_labels_relabel R.
Proof.
  intros st sr. induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros H; simpl in H; try contradiction.
  - reflexivity.
  - simpl. f_equal. apply IH. exact H.
Qed.

Lemma hproj_mono : forall s R, chain_restrict R -> inj_on s (row_labels_relabel R) ->
  forall D T1 l' T R0, inst D T1 (sch_mono (typ_Record R)) ->
  teqD D T1 (typ_Record (row_Ext l' T R0)) ->
  exists T1' R', inst D T1' (sch_mono (typ_Record (lab_row s R))) /\
                 teqD D T1' (typ_Record (row_Ext (s l') T R')).
Proof.
  intros s R HC Hi D T1 l' T R0 Hinst Ht.
  apply inst_mono_eq in Hinst. subst T1.
  destruct (lab_teq D s R l' T R0 HC Hi Ht) as (R' & Hr).
  exists (typ_Record (lab_row s R)), R'. split; [ apply inst_mono_self | exact Hr ].
Qed.

Lemma hproj_gen : forall s G R k rk, chain_restrict R -> inj_on s (row_labels_relabel R) ->
  forall D T1 l' T R0, inst D T1 (gen G (typ_Record R) k rk) ->
  teqD D T1 (typ_Record (row_Ext l' T R0)) ->
  exists T1' R', inst D T1' (gen G (typ_Record (lab_row s R)) k rk) /\
                 teqD D T1' (typ_Record (row_Ext (s l') T R')).
Proof.
  intros s G R k rk HC Hi D T1 l' T R0 Hinst Ht.
  destruct (inst_gen_sub D G (typ_Record R) (typ_Record (lab_row s R)) k rk T1
              ltac:(simpl; rewrite ftv_row_lab; fsetdec) ltac:(simpl; rewrite frv_row_lab; fsetdec) Hinst)
    as (st & sr & HT1 & Hio).
  simpl in HT1, Hio. rewrite (ap_row_lab st sr s R HC) in Hio. subst T1.
  destruct (lab_teq D s (ap_row st sr R) l' T R0 (chain_ap_row st sr R HC)
              ltac:(rewrite (row_labels_ap st sr R HC); exact Hi) Ht) as (R' & Hr).
  exists (typ_Record (lab_row s (ap_row st sr R))), R'. split; [ exact Hio | exact Hr ].
Qed.

(* ---- the typing induction ---- *)

Lemma uniq_swap : forall E p (s1 s2 : scheme) G,
  uniq (E ++ (p ~ s1) ++ G) -> uniq (E ++ (p ~ s2) ++ G).
Proof. intros E p s1 s2 G Hu. solve_uniq. Qed.

Lemma binds_swap : forall E p (s1 s2 : scheme) G x s,
  binds x s (E ++ (p ~ s1) ++ G) -> x <> p -> binds x s (E ++ (p ~ s2) ++ G).
Proof.
  intros E p s1 s2 G x s Hb Hne.
  apply binds_app_iff in Hb as [Hb | Hb]; [ apply binds_app_2; exact Hb | apply binds_app_3 ].
  apply binds_app_iff in Hb as [Hb | Hb].
  - apply binds_cons_1 in Hb as [[? ?] | Hb]; [ congruence | inversion Hb ].
  - apply binds_app_3. exact Hb.
Qed.

Lemma notin2 : forall (L : vars) p x, x `notin` L `union` {{p}} -> x `notin` L /\ x <> p.
Proof. intros L p x H. split; fsetdec. Qed.

Lemma ftv_swap : forall E p (so sn : scheme) G, ftv_sch sn [=] ftv_sch so ->
  ftv_ctx (E ++ (p ~ sn) ++ G) [=] ftv_ctx (E ++ (p ~ so) ++ G).
Proof. intros E p so sn G H. rewrite !ftv_ctx_app. simpl. fsetdec. Qed.

Lemma frv_swap : forall E p (so sn : scheme) G, frv_sch sn [=] frv_sch so ->
  frv_ctx (E ++ (p ~ sn) ++ G) [=] frv_ctx (E ++ (p ~ so) ++ G).
Proof. intros E p so sn G H. rewrite !frv_ctx_app. simpl. fsetdec. Qed.

Lemma typing_relabel_mut : forall (s : label -> label) (p : var) (so sn : scheme) (G : ctx),
  ftv_sch sn [=] ftv_sch so -> frv_sch sn [=] frv_sch so ->
  (forall D T1 l' T R0, inst D T1 so -> teqD D T1 (typ_Record (row_Ext l' T R0)) ->
     exists T1' R', inst D T1' sn /\ teqD D T1' (typ_Record (row_Ext (s l') T R'))) ->
  (forall D G0 e T, typing D G0 e T -> forall E, G0 = E ++ (p ~ so) ++ G ->
     po_exp p e -> typing D (E ++ (p ~ sn) ++ G) (rl s p e) T) /\
  (forall D G0 fs R, field_typing D G0 fs R -> forall E, G0 = E ++ (p ~ so) ++ G ->
     po_fields p fs -> field_typing D (E ++ (p ~ sn) ++ G) (rl_fields s p fs) R).
Proof.
  intros s p so sn G Hft Hfr Hproj.
  apply typing_field_mutind.
  - (* T_Var *) intros D G0 x s0 T Hu Hb Hi E -> Hpo. simpl in Hpo.
    apply T_Var with (s := s0); [ eapply uniq_swap; exact Hu | | exact Hi ].
    eapply binds_swap; eassumption.
  - intros D G0 n T Hu Hsat E -> _. apply T_Num; [ eapply uniq_swap; exact Hu | exact Hsat ].
  - intros D G0 d Hu E -> _. apply T_Dec. eapply uniq_swap; exact Hu.
  - intros D G0 Hu E -> _. apply T_True. eapply uniq_swap; exact Hu.
  - intros D G0 Hu E -> _. apply T_False. eapply uniq_swap; exact Hu.
  - (* T_Abs *) intros L D G0 e T1 T2 Hty IH E -> Hpo. simpl in Hpo.
    simpl. apply T_Abs with (L := L `union` {{p}}). intros x Hx.
    destruct (notin2 _ _ _ Hx) as (Hxl & Hxp).
    rewrite <- rl_open_exp by exact Hxp.
    apply (IH x Hxl ((x ~ sch_mono T1) ++ E) eq_refl); apply po_open_exp; assumption.
  - intros D G0 e1 e2 T1 T2 H1 IH1 H2 IH2 E -> Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_App; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - (* T_Let *) intros L D G0 e1 e2 T1 T2 k0 rk0 Tm Hgv Hlp H1 IH1 H2 IH2 E -> Hpo.
    simpl in Hpo. destruct Hpo as [P1 P2].
    pose proof (ftv_swap E p so sn G Hft) as Ft. pose proof (frv_swap E p so sn G Hfr) as Fr.
    assert (HV : AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (E ++ (p ~ so) ++ G)))
                 [=] AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (E ++ (p ~ sn) ++ G))))
      by (rewrite !ftv_pin_ctx, Ft; reflexivity).
    assert (HW : AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (E ++ (p ~ so) ++ G)))
                 [=] AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (E ++ (p ~ sn) ++ G))))
      by (rewrite !frv_pin_ctx, Fr; reflexivity).
    simpl. apply T_Let with (L := L `union` {{p}}) (T1 := T1) (Tm := Tm) (k := k0) (rk := rk0);
      [ rewrite rl_is_gen; exact Hgv | | | ].
    + unfold lit_pinned in *. rewrite rl_let_open. intros Hc a Ha. apply (Hlp Hc a). apply HV. exact Ha.
    + eapply typing_pw; [ eapply IH1; try reflexivity; assumption | ].
      apply denv_eq_ext_drop; assumption.
    + intros x Hx. destruct (notin2 _ _ _ Hx) as (Hxl & Hxp).
      rewrite <- rl_open_exp by exact Hxp.
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 x Hxl ((x ~ gen (pin_ctx Tm (E ++ (p ~ so) ++ G)) T1 k0 rk0) ++ E) eq_refl);
          apply po_open_exp; assumption
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite !ftv_pin_ctx, Ft | rewrite !frv_pin_ctx, Fr ]; reflexivity.
  - intros L D G0 e1 e2 T1 T2 H1 IH1 H2 IH2 E -> Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. apply T_LetMono with (L := L `union` {{p}}) (T1 := T1).
    + eapply IH1; try reflexivity; assumption.
    + intros x Hx. destruct (notin2 _ _ _ Hx) as (Hxl & Hxp).
      rewrite <- rl_open_exp by exact Hxp.
      apply (IH2 x Hxl ((x ~ sch_mono T1) ++ E) eq_refl); apply po_open_exp; assumption.
  - (* T_Letrec *) intros L D G0 fs e2 R T k0 rk0 Hfg H1 IH1 H2 IH2 E -> Hpo.
    simpl in Hpo. destruct Hpo as [P1 P2].
    pose proof (ftv_swap E p so sn G Hft) as Ft. pose proof (frv_swap E p so sn G Hfr) as Fr.
    simpl. apply T_Letrec with (L := L `union` {{p}}) (R := R) (k := k0) (rk := rk0);
      [ apply rl_fn_group; exact Hfg | | ].
    + intros q Hq'. destruct (notin2 _ _ _ Hq') as (Hxl & Hxp).
      rewrite <- rl_open_fields by exact Hxp.
      eapply field_typing_pw.
      * apply (IH1 q Hxl ((q ~ sch_mono (typ_Record R)) ++ E) eq_refl); apply po_open_fields; assumption.
      * apply denv_eq_ext_drop; rewrite ?Ft, ?Fr; reflexivity.
    + intros q Hq'. destruct (notin2 _ _ _ Hq') as (Hxl & Hxp).
      rewrite <- rl_open_exp by exact Hxp.
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 q Hxl ((q ~ gen (E ++ (p ~ so) ++ G) (typ_Record R) k0 rk0) ++ E) eq_refl);
          apply po_open_exp; assumption
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite Ft | rewrite Fr ]; reflexivity.
  - intros D G0 fs R Hf IH Hn Hnd E -> Hpo. simpl in Hpo. simpl.
    apply T_Record; [ eapply IH; try reflexivity; assumption | | ].
    + rewrite rl_fields_no_meth. exact Hn.
    + rewrite rl_fields_labels. exact Hnd.
  - intros D G0 fs R Rt Hf IH Hm Hnd E -> Hpo. simpl in Hpo. simpl.
    eapply T_Obj; [ eapply IH; try reflexivity; assumption | | ].
    + apply rl_meths_shared. exact Hm.
    + rewrite rl_fields_labels. exact Hnd.
  - (* T_Proj *) intros D G0 e l' T R H IH E -> Hpo. simpl in Hpo.
    destruct Hpo as [-> | Hpo].
    + pose proof (proj1 typing_uniq_mut _ _ _ _ H) as Hu.
      destruct (proj1 typing_fvar_inv_gen _ _ _ _ H p eq_refl) as (s0 & T1 & Hb & Hi & Hte).
      assert (Hb0 : binds p so (E ++ (p ~ so) ++ G)) by (apply binds_app_3, binds_app_2, binds_cons_2; reflexivity).
      pose proof (binds_unique _ _ _ _ _ Hb Hb0 Hu) as ->.
      destruct (Hproj _ _ _ _ _ Hi Hte) as (T1' & R' & Hi' & Hte').
      cbn [rl]. rewrite is_name_self. cbn [andb negb].
      eapply T_Proj. eapply T_ConvD; [ | exact Hte' ].
      apply T_Var with (s := sn); [ eapply uniq_swap; exact Hu | | exact Hi' ].
      apply binds_app_3, binds_app_2, binds_cons_2; reflexivity.
    + cbn [rl]. rewrite (po_not_name _ _ Hpo). simpl.
      eapply T_Proj. eapply IH; try reflexivity; assumption.
  - intros D G0 e T T' H IH Ht E -> Hpo.
    eapply T_ConvD; [ eapply IH; try reflexivity; assumption | exact Ht ].
  - intros D G0 Hu E -> _. apply T_Unit. eapply uniq_swap; exact Hu.
  - intros D G0 q Hu E -> _. apply T_Str. eapply uniq_swap; exact Hu.
  - intros D G0 e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 E -> Hpo. simpl in Hpo. destruct Hpo as (P1 & P2 & P3).
    simpl. eapply T_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; try reflexivity; assumption.
  - intros D G0 e A H IH Hsat E -> Hpo. simpl in Hpo. simpl.
    eapply T_ToFloat; [ eapply IH; try reflexivity; assumption | exact Hsat ].
  - intros D G0 e1 o e2 A B R H1 IH1 H2 IH2 Hb E -> Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_Bin; [ eapply IH1 | eapply IH2 | exact Hb ]; try reflexivity; assumption.
  - intros D G0 e1 l' e2 P T R H1 IH1 H2 IH2 E -> Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_Spread; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - intros D G0 e1 l' e2 T R H1 IH1 Hl H2 IH2 E -> Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 ]; try reflexivity; assumption.
  - intros D G0 e l' R0 T R H IH Hrm E -> Hpo. simpl in Hpo. simpl.
    eapply T_Restrict; [ eapply IH; try reflexivity; assumption | exact Hrm ].
  - intros D G0 e B Hlc Hgd H IH E -> Hpo. simpl in Hpo. simpl.
    eapply T_Fold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G0 e B Hlc Hgd H IH E -> Hpo. simpl in Hpo. simpl.
    eapply T_Unfold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G0 w tg e Ts Hlt H IH E -> Hpo. simpl in Hpo. simpl.
    eapply T_Con; [ exact Hlt | eapply IH; try reflexivity; assumption ].
  - (* T_Match *) intros L D G0 w Ts e ars T H IH Hwf Ha IHa Hd IHd E -> Hpo.
    simpl in Hpo. destruct Hpo as [P1 P2]. simpl.
    apply T_Match with (L := L `union` {{p}}) (w := w) (Ts := Ts);
      [ | apply rl_arms_wf; exact Hwf | | ].
    + eapply IH; try reflexivity; assumption.
    + intros tg b Hf x Hx. destruct (notin2 _ _ _ Hx) as (Hxl & Hxp).
      rewrite rl_arms_find in Hf.
      destruct (arms_find tg ars) as [b0|] eqn:Hf0; simpl in Hf; [ | discriminate ].
      injection Hf as <-.
      rewrite <- rl_open_exp by exact Hxp.
      apply (IHa tg b0 Hf0 x Hxl ((x ~ sch_mono (tag_payload w Ts tg)) ++ E) eq_refl).
      apply po_open_exp; [ eapply po_arms_find; eassumption | exact Hxp ].
    + intros e0 Hd0. rewrite rl_arms_default in Hd0.
      destruct (arms_default ars) as [b0|] eqn:Hd1; simpl in Hd0; [ | discriminate ].
      injection Hd0 as <-.
      apply (IHd b0 eq_refl E eq_refl). eapply po_arms_default; eassumption.
  - intros D G0 Hu E -> _. apply FT_nil. eapply uniq_swap; exact Hu.
  - intros D G0 l' e T fs R H IH Hf IHf E -> Hpo. simpl in Hpo. destruct Hpo as [P1 P2]. simpl.
    eapply FT_cons; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
  - intros D G0 l' e T fs R H IH Hf IHf E -> Hpo. simpl in Hpo. destruct Hpo as [P1 P2]. simpl.
    eapply FT_meth; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
Qed.

(* ---- a group, relabelled ---- *)

Lemma ftv_typ_rec_lab : forall s R, ftv_typ (typ_Record (lab_row s R)) = ftv_typ (typ_Record R).
Proof. intros. simpl. apply ftv_row_lab. Qed.

Lemma frv_typ_rec_lab : forall s R, frv_typ (typ_Record (lab_row s R)) = frv_typ (typ_Record R).
Proof. intros. simpl. apply frv_row_lab. Qed.

Lemma ftv_sch_mono_lab : forall s R,
  ftv_sch (sch_mono (typ_Record (lab_row s R))) [=] ftv_sch (sch_mono (typ_Record R)).
Proof. intros s R. unfold ftv_sch. simpl. rewrite ftv_row_lab. fsetdec. Qed.

Lemma frv_sch_mono_lab : forall s R,
  frv_sch (sch_mono (typ_Record (lab_row s R))) [=] frv_sch (sch_mono (typ_Record R)).
Proof. intros s R. unfold frv_sch. simpl. rewrite frv_row_lab. fsetdec. Qed.

Lemma ftv_sch_gen_lab : forall s G R k rk,
  ftv_sch (gen G (typ_Record (lab_row s R)) k rk) [=] ftv_sch (gen G (typ_Record R) k rk).
Proof. intros s G R k rk. unfold ftv_sch, gen. simpl. rewrite ftv_row_lab. fsetdec. Qed.

Lemma frv_sch_gen_lab : forall s G R k rk,
  frv_sch (gen G (typ_Record (lab_row s R)) k rk) [=] frv_sch (gen G (typ_Record R) k rk).
Proof. intros s G R k rk. unfold frv_sch, gen. simpl. rewrite frv_row_lab. fsetdec. Qed.

(* A group whose name is read only through projections types the same with
   its labels renumbered, in the fields and in the projections, by a map that
   is one-to-one on them. *)
Theorem relabel_letrec_typing : forall D G fs e2 T (s : label -> label) (Ls : vars),
  (forall p, p `notin` Ls ->
     po_fields p (open_fields_wrt_exp fs (e_fvar_f p)) /\ po_exp p (open_exp_wrt_exp e2 (e_fvar_f p))) ->
  inj_on s (fs_labels fs) ->
  typing D G (e_letrec fs e2) T ->
  typing D G (e_letrec (lab_fields s (rlb_fields s 0 fs)) (rlb s 0 e2)) T.
Proof.
  intros D G fs e2 T s Ls Hpo Hinj H.
  destruct (letrec_inv _ _ _ _ _ H) as (L & R & T2 & k & rk & Hfg & Hf & Hbody & Hte).
  destruct (atom_fresh (L `union` Ls)) as [p0 Hp0].
  pose proof (Hf p0 ltac:(fsetdec)) as Hf0.
  pose proof (field_typing_chain _ _ _ _ Hf0) as HC.
  assert (HI : inj_on s (row_labels_relabel R)).
  { rewrite (field_typing_labels _ _ _ _ Hf0). unfold open_fields_wrt_exp. rewrite labels_open_fields. exact Hinj. }
  eapply T_ConvD; [ | exact Hte ].
  apply T_Letrec with (L := L `union` Ls `union` fv_fields fs `union` fv_exp e2)
    (R := lab_row s R) (k := k) (rk := rk).
  - apply fn_group_lab; assumption.
  - intros p Hp.
    assert (HpL : p `notin` L) by (clear -Hp; fsetdec).
    assert (HpLs : p `notin` Ls) by (clear -Hp; fsetdec).
    assert (Hpf : p `notin` fv_fields fs) by (clear -Hp; fsetdec).
    pose proof (proj2 (typing_relabel_mut s p (sch_mono (typ_Record R)) (sch_mono (typ_Record (lab_row s R))) G
                         (ftv_sch_mono_lab s R) (frv_sch_mono_lab s R) (hproj_mono s R HC HI))
                  _ _ _ _ (Hf p HpL) nil eq_refl (proj1 (Hpo p HpLs))) as Hr.
    pose proof (field_typing_lab s _ _ _ _ Hr) as Hl.
    rewrite (ftv_typ_rec_lab s R), (frv_typ_rec_lab s R).
    pose proof (open_rlb_fields s p fs Hpf) as E1.
    unfold open_fields_wrt_exp in *. rewrite open_lab_fields, E1.
    exact Hl.
  - intros p Hp.
    assert (HpL : p `notin` L) by (clear -Hp; fsetdec).
    assert (HpLs : p `notin` Ls) by (clear -Hp; fsetdec).
    assert (Hpe : p `notin` fv_exp e2) by (clear -Hp; fsetdec).
    pose proof (proj1 (typing_relabel_mut s p (gen G (typ_Record R) k rk) (gen G (typ_Record (lab_row s R)) k rk) G
                         (ftv_sch_gen_lab s G R k rk) (frv_sch_gen_lab s G R k rk) (hproj_gen s G R k rk HC HI))
                  _ _ _ _ (Hbody p HpL) nil eq_refl (proj2 (Hpo p HpLs))) as Hr.
    rewrite (open_rlb s p e2 Hpe). exact Hr.
Qed.
