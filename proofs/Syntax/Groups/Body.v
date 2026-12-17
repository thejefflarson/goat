(* The body of a split group reads the removed member from the inner group
   (phase 8, group placement).  In `letrec (A ++ [m] ++ B) in e` the body `e`
   reaches `m` as `p.l`, the projection of the group name `p`; in `letrec (A ++
   B) in letrec m in e'` the same call is `p'.l`, the projection of the inner
   name.  `rn_body p p' l` is that rewrite on a term with the group name opened, and
   `split_body l` is it on the bound term: under `k` binders the group is the
   index `k`, the inner name takes that index and the outer name moves out one
   (`open_split`).  `po_exp p` says the name occurs only under a projection, the
   shape lowering gives a group's body (`Syntax/Groups/Denotation.v`). *)

From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.

Lemma notin_union_two : forall (A B : atoms) x,
  x `notin` A `union` B -> x `notin` A /\ x `notin` B.
Proof. intros A B x H. split; fsetdec. Qed.

(* ---- the rewrite on a term whose group name is open ---- *)

Definition is_name (p : var) (e : exp) : bool :=
  match e with
  | e_fvar_f x => if x == p then true else false
  | _ => false
  end.

Lemma is_name_eq : forall p e, is_name p e = true -> e = e_fvar_f p.
Proof.
  intros p e H. destruct e; simpl in H; try discriminate.
  destruct (x == p) as [->|]; [ reflexivity | discriminate ].
Qed.

Lemma is_name_self : forall p, is_name p (e_fvar_f p) = true.
Proof.
  intros p. unfold is_name.
  match goal with |- context [if ?c then _ else _] => destruct c end; [ reflexivity | congruence ].
Qed.

Fixpoint rn_body (p p' : var) (l : label) (e : exp) {struct e} : exp :=
  match e with
  | e_fvar_b i => e_fvar_b i
  | e_fvar_f y => e_fvar_f y
  | e_num n => e_num n
  | e_dec d => e_dec d
  | e_true => e_true
  | e_false => e_false
  | e_abs b => e_abs (rn_body p p' l b)
  | e_app a b => e_app (rn_body p p' l a) (rn_body p p' l b)
  | e_let a b => e_let (rn_body p p' l a) (rn_body p p' l b)
  | e_letrec fs b => e_letrec (rn_fields p p' l fs) (rn_body p p' l b)
  | e_rec fs => e_rec (rn_fields p p' l fs)
  | e_proj a l' =>
      if is_name p a && Nat.eqb l' l then e_proj (e_fvar_f p') l' else e_proj (rn_body p p' l a) l'
  | e_unit => e_unit
  | e_str q => e_str q
  | e_ite a b c => e_ite (rn_body p p' l a) (rn_body p p' l b) (rn_body p p' l c)
  | e_bin a o b => e_bin (rn_body p p' l a) o (rn_body p p' l b)
  | e_tofloat a => e_tofloat (rn_body p p' l a)
  | e_con w tg a => e_con w tg (rn_body p p' l a)
  | e_match w a ars => e_match w (rn_body p p' l a) (rn_arms p p' l ars)
  | e_spread a l' b => e_spread (rn_body p p' l a) l' (rn_body p p' l b)
  | e_restrict a l' => e_restrict (rn_body p p' l a) l'
  | e_fold a => e_fold (rn_body p p' l a)
  | e_unfold a => e_unfold (rn_body p p' l a)
  end
with rn_fields (p p' : var) (l : label) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l' e fs' => fs_cons l' (rn_body p p' l e) (rn_fields p p' l fs')
  | fs_meth l' e fs' => fs_meth l' (rn_body p p' l e) (rn_fields p p' l fs')
  end
with rn_arms (p p' : var) (l : label) (ars : arms) {struct ars} : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (rn_body p p' l e)
  | arms_cons tg e ars' => arms_cons tg (rn_body p p' l e) (rn_arms p p' l ars')
  end.

Lemma is_name_open : forall p x e k, x <> p ->
  is_name p (open_exp_wrt_exp_rec k (e_fvar_f x) e) = is_name p e.
Proof.
  intros p x e k Hx. destruct e; simpl; try reflexivity.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
  match goal with |- context [if ?c then _ else _] => destruct c end; [ congruence | reflexivity ].
Qed.

Lemma rn_open_mut : forall p p' l x, x <> p ->
  (forall e k, rn_body p p' l (open_exp_wrt_exp_rec k (e_fvar_f x) e) =
               open_exp_wrt_exp_rec k (e_fvar_f x) (rn_body p p' l e)) /\
  (forall fs k, rn_fields p p' l (open_fields_wrt_exp_rec k (e_fvar_f x) fs) =
                open_fields_wrt_exp_rec k (e_fvar_f x) (rn_fields p p' l fs)) /\
  (forall ars k, rn_arms p p' l (open_arms_wrt_exp_rec k (e_fvar_f x) ars) =
                 open_arms_wrt_exp_rec k (e_fvar_f x) (rn_arms p p' l ars)).
Proof.
  intros p p' l x Hx. apply exp_fields_mutind;
    try (intros; simpl; f_equal; auto; fail).
  - intros i k. cbn [rn_body open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; reflexivity.
  - intros e0 IH l' k. cbn [open_exp_wrt_exp_rec rn_body].
    rewrite (is_name_open p x e0 k Hx).
    destruct (is_name p e0 && Nat.eqb l' l); simpl; [ reflexivity | f_equal; apply IH ].
Qed.

Lemma rn_open_exp : forall p p' l x e, x <> p ->
  rn_body p p' l (open_exp_wrt_exp e (e_fvar_f x)) = open_exp_wrt_exp (rn_body p p' l e) (e_fvar_f x).
Proof. intros p p' l x e Hx. exact (proj1 (rn_open_mut p p' l x Hx) e 0). Qed.

Lemma rn_open_fields : forall p p' l x fs, x <> p ->
  rn_fields p p' l (open_fields_wrt_exp fs (e_fvar_f x)) =
  open_fields_wrt_exp (rn_fields p p' l fs) (e_fvar_f x).
Proof. intros p p' l x fs Hx. exact (proj1 (proj2 (rn_open_mut p p' l x Hx)) fs 0). Qed.


(* The rewrite keeps the shape of a term, so what the typing rules read of the
   shape survives it. *)
Lemma rn_is_gen_mut : forall p p' l,
  (forall e, is_gen_value (rn_body p p' l e) = is_gen_value e) /\
  (forall fs, is_gen_fields (rn_fields p p' l fs) = is_gen_fields fs) /\
  (forall ars : arms, True).
Proof.
  intros p p' l. apply exp_fields_mutind; try (intros; exact I);
    try (intros; simpl; repeat match goal with H : _ = _ |- _ => rewrite H end; reflexivity).
  intros e0 IH l'. simpl. destruct (is_name p e0 && Nat.eqb l' l); reflexivity.
Qed.

Lemma rn_is_gen : forall p p' l e, is_gen_value (rn_body p p' l e) = is_gen_value e.
Proof. intros. exact (proj1 (rn_is_gen_mut p p' l) e). Qed.

Lemma rn_let_open : forall p p' l e, let_open (rn_body p p' l e) = let_open e.
Proof.
  intros p p' l e. destruct e; simpl; try reflexivity.
  destruct (is_name p e && Nat.eqb l0 l); reflexivity.
Qed.

Lemma rn_fields_labels : forall p p' l fs, fs_labels (rn_fields p p' l fs) = fs_labels fs.
Proof. induction fs; simpl; [ reflexivity | | ]; f_equal; assumption. Qed.

Lemma rn_fields_no_meth : forall p p' l fs, no_meth (rn_fields p p' l fs) = no_meth fs.
Proof. induction fs; simpl; auto. Qed.

Lemma rn_fn_group : forall p p' l fs, fn_group fs -> fn_group (rn_fields p p' l fs).
Proof.
  intros p p' l fs H. induction H; simpl; constructor; try assumption.
  rewrite rn_fields_labels. assumption.
Qed.

Lemma rn_meths_shared : forall p p' l Rs fs R,
  meths_shared Rs fs R -> meths_shared Rs (rn_fields p p' l fs) R.
Proof. intros p p' l Rs fs R H. induction H; simpl; econstructor; eassumption. Qed.

Lemma rn_arms_idx : forall p p' l ars, arms_idx (rn_arms p p' l ars) = arms_idx ars.
Proof. induction ars; simpl; auto. f_equal. assumption. Qed.

Lemma rn_arms_default : forall p p' l ars,
  arms_default (rn_arms p p' l ars) = option_map (rn_body p p' l) (arms_default ars).
Proof. induction ars; simpl; auto. Qed.

Lemma rn_arms_find : forall p p' l tg ars,
  arms_find tg (rn_arms p p' l ars) = option_map (rn_body p p' l) (arms_find tg ars).
Proof. intros. induction ars; simpl; auto. destruct (Nat.eqb tg tg0); simpl; auto. Qed.

Lemma rn_arms_wf : forall p p' l w ars, arms_wf w ars -> arms_wf w (rn_arms p p' l ars).
Proof.
  intros p p' l w ars (H1 & H2 & H3). unfold arms_wf. rewrite rn_arms_idx, rn_arms_default.
  split; [ exact H1 | split; [ exact H2 | ] ].
  destruct H3 as [H3 | H3]; [ left | right; exact H3 ].
  destruct (arms_default ars); simpl; [ discriminate | contradiction ].
Qed.

(* ---- a name read only through projections ---- *)

Fixpoint po_exp (p : var) (e : exp) {struct e} : Prop :=
  match e with
  | e_fvar_f x => x <> p
  | e_abs e1 => po_exp p e1
  | e_app e1 e2 => po_exp p e1 /\ po_exp p e2
  | e_let e1 e2 => po_exp p e1 /\ po_exp p e2
  | e_letrec fs e2 => po_fields p fs /\ po_exp p e2
  | e_rec fs => po_fields p fs
  | e_proj e1 _ => e1 = e_fvar_f p \/ po_exp p e1
  | e_ite e1 e2 e3 => po_exp p e1 /\ po_exp p e2 /\ po_exp p e3
  | e_bin e1 _ e2 => po_exp p e1 /\ po_exp p e2
  | e_tofloat e1 => po_exp p e1
  | e_con _ _ e1 => po_exp p e1
  | e_match _ e1 ars => po_exp p e1 /\ po_arms p ars
  | e_spread e1 _ e2 => po_exp p e1 /\ po_exp p e2
  | e_restrict e1 _ => po_exp p e1
  | e_fold e1 => po_exp p e1
  | e_unfold e1 => po_exp p e1
  | _ => True
  end
with po_fields (p : var) (fs : fields) {struct fs} : Prop :=
  match fs with
  | fs_nil => True
  | fs_cons _ e fs' => po_exp p e /\ po_fields p fs'
  | fs_meth _ e fs' => po_exp p e /\ po_fields p fs'
  end
with po_arms (p : var) (ars : arms) {struct ars} : Prop :=
  match ars with
  | arms_nil => True
  | arms_else e => po_exp p e
  | arms_cons _ e ars' => po_exp p e /\ po_arms p ars'
  end.

Lemma po_open_mut : forall p x, x <> p ->
  (forall e k, po_exp p e -> po_exp p (open_exp_wrt_exp_rec k (e_fvar_f x) e)) /\
  (forall fs k, po_fields p fs -> po_fields p (open_fields_wrt_exp_rec k (e_fvar_f x) fs)) /\
  (forall ars k, po_arms p ars -> po_arms p (open_arms_wrt_exp_rec k (e_fvar_f x) ars)).
Proof.
  intros p x Hx. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
         repeat split; eauto; fail).
  - intros i k _. cbn [open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; simpl; auto.
  - intros e0 IH l k H. simpl in H |- *.
    destruct H as [-> | H]; [ left; reflexivity | right; apply IH; exact H ].
Qed.

Lemma po_open_exp : forall p x e, po_exp p e -> x <> p -> po_exp p (open_exp_wrt_exp e (e_fvar_f x)).
Proof. intros p x e H Hx. exact (proj1 (po_open_mut p x Hx) e 0 H). Qed.

Lemma po_open_fields : forall p x fs,
  po_fields p fs -> x <> p -> po_fields p (open_fields_wrt_exp fs (e_fvar_f x)).
Proof. intros p x fs H Hx. exact (proj1 (proj2 (po_open_mut p x Hx)) fs 0 H). Qed.

Lemma po_arms_find : forall p ars tg body,
  po_arms p ars -> arms_find tg ars = Some body -> po_exp p body.
Proof.
  induction ars as [|e|tg0 e ars IH]; intros tg body H Hf; simpl in Hf.
  - discriminate.
  - discriminate.
  - destruct H as [H1 H2]. destruct (Nat.eqb tg tg0).
    + injection Hf as <-. exact H1.
    + eapply IH; eassumption.
Qed.

Lemma po_arms_default : forall p ars e0,
  po_arms p ars -> arms_default ars = Some e0 -> po_exp p e0.
Proof.
  induction ars as [|e|tg0 e ars IH]; intros e0 H Hd; simpl in Hd.
  - discriminate.
  - injection Hd as <-. exact H.
  - destruct H as [H1 H2]. eapply IH; eassumption.
Qed.

(* ---- the rewrite on the bound term ---- *)

(* Under `k` binders the group is the index `k`.  The inner name takes it for
   the projection of the label `l`, and every index from `k` up moves out one
   for the outer name. *)
Fixpoint split_rec (l : label) (k : nat) (e : exp) {struct e} : exp :=
  match e with
  | e_fvar_b i => if Nat.ltb i k then e_fvar_b i else e_fvar_b (S i)
  | e_fvar_f y => e_fvar_f y
  | e_num n => e_num n
  | e_dec d => e_dec d
  | e_true => e_true
  | e_false => e_false
  | e_abs b => e_abs (split_rec l (S k) b)
  | e_app a b => e_app (split_rec l k a) (split_rec l k b)
  | e_let a b => e_let (split_rec l k a) (split_rec l (S k) b)
  | e_letrec fs b => e_letrec (split_fields l (S k) fs) (split_rec l (S k) b)
  | e_rec fs => e_rec (split_fields l k fs)
  | e_proj a l' =>
      match a with
      | e_fvar_b i =>
          if Nat.eqb i k && Nat.eqb l' l then e_proj (e_fvar_b k) l' else e_proj (split_rec l k a) l'
      | _ => e_proj (split_rec l k a) l'
      end
  | e_unit => e_unit
  | e_str q => e_str q
  | e_ite a b c => e_ite (split_rec l k a) (split_rec l k b) (split_rec l k c)
  | e_bin a o b => e_bin (split_rec l k a) o (split_rec l k b)
  | e_tofloat a => e_tofloat (split_rec l k a)
  | e_con w tg a => e_con w tg (split_rec l k a)
  | e_match w a ars => e_match w (split_rec l k a) (split_arms l k ars)
  | e_spread a l' b => e_spread (split_rec l k a) l' (split_rec l k b)
  | e_restrict a l' => e_restrict (split_rec l k a) l'
  | e_fold a => e_fold (split_rec l k a)
  | e_unfold a => e_unfold (split_rec l k a)
  end
with split_fields (l : label) (k : nat) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l' e fs' => fs_cons l' (split_rec l k e) (split_fields l k fs')
  | fs_meth l' e fs' => fs_meth l' (split_rec l k e) (split_fields l k fs')
  end
with split_arms (l : label) (k : nat) (ars : arms) {struct ars} : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (split_rec l k e)
  | arms_cons tg e ars' => arms_cons tg (split_rec l (S k) e) (split_arms l k ars')
  end.

Definition split_body (l : label) (e : exp) : exp := split_rec l 0 e.

Lemma bvar_or : forall a : exp, (exists i, a = e_fvar_b i) \/ (forall i, a <> e_fvar_b i).
Proof.
  intros a. destruct a; try (right; intros i H; discriminate).
  left. eexists. reflexivity.
Qed.

Lemma split_proj_other : forall l k a l', (forall i, a <> e_fvar_b i) ->
  split_rec l k (e_proj a l') = e_proj (split_rec l k a) l'.
Proof. intros l k a l' H. destruct a; try reflexivity. exfalso. apply (H n). reflexivity. Qed.

Lemma is_name_open_p : forall p a k, p `notin` fv_exp a ->
  is_name p (open_exp_wrt_exp_rec k (e_fvar_f p) a) = match a with e_fvar_b i => Nat.eqb i k | _ => false end.
Proof.
  intros p a k Hp. destruct a; try (cbn [open_exp_wrt_exp_rec]; reflexivity).
  - cbn [open_exp_wrt_exp_rec]. destruct (lt_eq_lt_dec n k) as [[H|H]|H].
    + symmetry. apply Nat.eqb_neq. lia.
    + subst. rewrite is_name_self. symmetry. apply Nat.eqb_refl.
    + symmetry. apply Nat.eqb_neq. lia.
  - cbn [open_exp_wrt_exp_rec]. simpl in Hp.
    unfold is_name.
    match goal with |- context [if ?c then _ else _] => destruct c end; [ | reflexivity ].
    exfalso. apply Hp. subst. fsetdec.
Qed.

(* Opening the inner name at `k` and the outer at `S k` in the rewritten term
   is the rewrite of the term opened with the outer name. *)
Lemma open_split_mut : forall p p' l,
  (forall e k, p `notin` fv_exp e ->
     open_exp_wrt_exp_rec k (e_fvar_f p') (open_exp_wrt_exp_rec (S k) (e_fvar_f p) (split_rec l k e)) =
     rn_body p p' l (open_exp_wrt_exp_rec k (e_fvar_f p) e)) /\
  (forall fs k, p `notin` fv_fields fs ->
     open_fields_wrt_exp_rec k (e_fvar_f p') (open_fields_wrt_exp_rec (S k) (e_fvar_f p) (split_fields l k fs)) =
     rn_fields p p' l (open_fields_wrt_exp_rec k (e_fvar_f p) fs)) /\
  (forall ars k, p `notin` fv_arms ars ->
     open_arms_wrt_exp_rec k (e_fvar_f p') (open_arms_wrt_exp_rec (S k) (e_fvar_f p) (split_arms l k ars)) =
     rn_arms p p' l (open_arms_wrt_exp_rec k (e_fvar_f p) ars)).
Proof.
  intros p p' l. apply exp_fields_mutind.
  - (* a bound index *)
    intros i k _. cbn [split_rec].
    destruct (Nat.ltb i k) eqn:E; [ apply Nat.ltb_lt in E | apply Nat.ltb_ge in E ]; simpl;
      repeat (match goal with
              | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
              end; try lia; simpl);
      try reflexivity; f_equal; lia.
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
  - (* a projection *)
    intros a IH l' k Hp. simpl in Hp.
    pose proof (is_name_open_p p a k Hp) as Hn.
    destruct (bvar_or a) as [[i ->] | Hnb].
    + cbn [split_rec open_exp_wrt_exp_rec rn_body] in Hn |- *.
      cbn [open_exp_wrt_exp_rec rn_body].
      rewrite Hn. destruct ((i =? k) && (l' =? l)) eqn:Hc.
      * apply andb_prop in Hc as [Hik Hll]. apply Nat.eqb_eq in Hik. subst i.
        simpl. destruct (lt_eq_lt_dec k (S k)) as [[?|?]|?]; try lia. simpl.
        destruct (lt_eq_lt_dec k k) as [[?|?]|?]; try lia. reflexivity.
      * simpl. f_equal. apply IH. exact Hp.
    + rewrite split_proj_other by exact Hnb.
      assert (Hf : (match a with e_fvar_b i => Nat.eqb i k | _ => false end) = false)
        by (destruct a; try reflexivity; exfalso; eapply Hnb; reflexivity).
      rewrite Hf in Hn.
      cbn [open_exp_wrt_exp_rec rn_body]. rewrite Hn. simpl. f_equal. apply IH. exact Hp.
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

Lemma open_split : forall p p' l e,
  p `notin` fv_exp e ->
  open_exp_wrt_exp_rec 0 (e_fvar_f p') (open_exp_wrt_exp_rec 1 (e_fvar_f p) (split_body l e)) =
  rn_body p p' l (open_exp_wrt_exp e (e_fvar_f p)).
Proof. intros p p' l e H. exact (proj1 (open_split_mut p p' l) e 0 H). Qed.
