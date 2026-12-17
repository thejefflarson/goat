(* Locally-nameless infrastructure and the value restriction under substitution. *)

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

(* ================================================================== *)
(* Locally-nameless infrastructure (LNgen-style, hand-proved).          *)
(* ================================================================== *)

Fixpoint lc_at (n : nat) (e : exp) {struct e} : Prop :=
  match e with
  | e_fvar_b i => i < n
  | e_fvar_f _ => True
  | e_num _ => True
  | e_dec _ => True
  | e_true => True
  | e_false => True
  | e_abs e => lc_at (S n) e
  | e_app a b => lc_at n a /\ lc_at n b
  | e_let a b => lc_at n a /\ lc_at (S n) b
  | e_letrec fs e2 => lcf_at (S n) fs /\ lc_at (S n) e2
  | e_rec fs => lcf_at n fs
  | e_proj e _ => lc_at n e
  | e_unit => True
  | e_str _ => True
  | e_ite a b c => lc_at n a /\ lc_at n b /\ lc_at n c
  | e_bin a _ b => lc_at n a /\ lc_at n b
  | e_tofloat a => lc_at n a
  | e_con _ _ a => lc_at n a
  | e_match _ a ars => lc_at n a /\ lca_at n ars
  | e_spread a _ b => lc_at n a /\ lc_at n b
  | e_restrict a _ => lc_at n a
  | e_fold a => lc_at n a
  | e_unfold a => lc_at n a
  end
with lcf_at (n : nat) (fs : fields) {struct fs} : Prop :=
  match fs with
  | fs_nil => True
  | fs_cons _ e fs' => lc_at n e /\ lcf_at n fs'
  | fs_meth _ e fs' => lc_at n e /\ lcf_at n fs'
  end
with lca_at (n : nat) (ars : arms) {struct ars} : Prop :=
  match ars with
  | arms_nil => True
  | arms_else e => lc_at n e
  | arms_cons _ e ars' => lc_at (S n) e /\ lca_at n ars'
  end.

Definition lc (e : exp) : Prop := lc_at 0 e.
Definition lcf (fs : fields) : Prop := lcf_at 0 fs.
Definition lca (ars : arms) : Prop := lca_at 0 ars.

(* monotonicity in the index *)
Lemma lc_at_mono_mut :
  (forall e m n, m <= n -> lc_at m e -> lc_at n e) /\
  (forall fs m n, m <= n -> lcf_at m fs -> lcf_at n fs) /\
  (forall ars m n, m <= n -> lca_at m ars -> lca_at n ars).
Proof.
  apply exp_fields_mutind.
  - (* fvar_b *) intros i m n Hle H; simpl in *; lia.
  - (* fvar_f *) intros; simpl; auto.
  - (* num *) intros; simpl; auto.
  - (* dec *) intros; simpl; auto.
  - (* true *) intros; simpl; auto.
  - (* false *) intros; simpl; auto.
  - (* abs *) intros e0 IH m n Hle H; simpl in *; apply (IH (S m) (S n)); [ lia | auto ].
  - (* app *) intros a IHa b IHb m n Hle [H1 H2]; simpl; split;
      [ apply (IHa m n) | apply (IHb m n) ]; auto.
  - (* let *) intros a IHa b IHb m n Hle [H1 H2]; simpl; split;
      [ apply (IHa m n Hle H1) | apply (IHb (S m) (S n)); [ lia | auto ] ].
  - (* letrec *) intros fs IHfs e2 IHe2 m n Hle [H1 H2]; simpl; split;
      [ apply (IHfs (S m) (S n)); [ lia | auto ] | apply (IHe2 (S m) (S n)); [ lia | auto ] ].
  - (* rec *) intros fs IH m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* proj *) intros e0 IH l m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* unit *) intros; simpl; auto.
  - (* str *) intros; simpl; auto.
  - (* ite *) intros a IHa b IHb c IHc m n Hle [H1 [H2 H3]]; simpl; repeat split;
      [ apply (IHa m n Hle H1) | apply (IHb m n Hle H2) | apply (IHc m n Hle H3) ].
  - (* bin *) intros a IHa o b IHb m n Hle [H1 H2]; simpl; split;
      [ apply (IHa m n Hle H1) | apply (IHb m n Hle H2) ].
  - (* tofloat *) intros e0 IH m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* con *) intros w0 tg e0 IH m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* match *) intros w0 e0 IHe ars IHa m n Hle [H1 H2]; simpl; split;
      [ apply (IHe m n Hle H1) | apply (IHa m n Hle H2) ].
  - (* spread *) intros a IHa l b IHb m n Hle [H1 H2]; simpl; split;
      [ apply (IHa m n Hle H1) | apply (IHb m n Hle H2) ].
  - (* restrict *) intros e0 IH l m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* fold *) intros e0 IH m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* unfold *) intros e0 IH m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* fs_nil *) intros; simpl; auto.
  - (* fs_cons *) intros l e0 IHe fs0 IHfs m n Hle [H1 H2]; simpl; split;
      [ apply (IHe m n Hle H1) | apply (IHfs m n Hle H2) ].
  - (* fs_meth *) intros l e0 IHe fs0 IHfs m n Hle [H1 H2]; simpl; split;
      [ apply (IHe m n Hle H1) | apply (IHfs m n Hle H2) ].
  - (* arms_nil *) intros; simpl; auto.
  - (* arms_else *) intros e0 IH m n Hle H; simpl in *; apply (IH m n Hle H).
  - (* arms_cons *) intros tg e0 IHe ars IHa m n Hle [H1 H2]; simpl; split;
      [ apply (IHe (S m) (S n)); [ lia | auto ] | apply (IHa m n Hle H2) ].

Qed.

Lemma lc_at_mono : forall e m n, m <= n -> lc_at m e -> lc_at n e.
Proof. apply lc_at_mono_mut. Qed.

(* opening below the binder level pushes [lc_at] up a level *)
Lemma lc_at_open_inv_mut :
  (forall e n x, lc_at n (open_exp_wrt_exp_rec n (e_fvar_f x) e) -> lc_at (S n) e) /\
  (forall fs n x, lcf_at n (open_fields_wrt_exp_rec n (e_fvar_f x) fs) -> lcf_at (S n) fs) /\
  (forall ars n x, lca_at n (open_arms_wrt_exp_rec n (e_fvar_f x) ars) -> lca_at (S n) ars).
Proof.
  apply exp_fields_mutind.
  - (* fvar_b *) intros i n x H. cbn in H.
    destruct (lt_eq_lt_dec i n) as [[Hlt|Heq]|Hgt]; cbn in *; lia.
  - (* fvar_f *) intros; simpl; auto.
  - (* num *) intros; simpl; auto.
  - (* dec *) intros; simpl; auto.
  - (* true *) intros; simpl; auto.
  - (* false *) intros; simpl; auto.
  - (* abs *) intros e0 IH n x H; simpl in *; apply (IH (S n) x H).
  - (* app *) intros a IHa b IHb n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHa n x H1) | apply (IHb n x H2) ].
  - (* let *) intros a IHa b IHb n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHa n x H1) | apply (IHb (S n) x H2) ].
  - (* letrec *) intros fs IHfs e2 IHe2 n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHfs (S n) x H1) | apply (IHe2 (S n) x H2) ].
  - (* rec *) intros fs IH n x H; simpl in *; apply (IH n x H).
  - (* proj *) intros e0 IH l n x H; simpl in *; apply (IH n x H).
  - (* unit *) intros; simpl; auto.
  - (* str *) intros; simpl; auto.
  - (* ite *) intros a IHa b IHb c IHc n x H; simpl in *; destruct H as [H1 [H2 H3]];
      repeat split; [ apply (IHa n x H1) | apply (IHb n x H2) | apply (IHc n x H3) ].
  - (* bin *) intros a IHa o b IHb n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHa n x H1) | apply (IHb n x H2) ].
  - (* tofloat *) intros e0 IH n x H; simpl in *; apply (IH n x H).
  - (* con *) intros w0 tg e0 IH n x H; simpl in *; apply (IH n x H).
  - (* match *) intros w0 e0 IHe ars IHa n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHe n x H1) | apply (IHa n x H2) ].
  - (* spread *) intros a IHa l b IHb n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHa n x H1) | apply (IHb n x H2) ].
  - (* restrict *) intros e0 IH l n x H; simpl in *; apply (IH n x H).
  - (* fold *) intros e0 IH n x H; simpl in *; apply (IH n x H).
  - (* unfold *) intros e0 IH n x H; simpl in *; apply (IH n x H).
  - (* fs_nil *) intros; simpl; auto.
  - (* fs_cons *) intros l e0 IHe fs0 IHfs n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHe n x H1) | apply (IHfs n x H2) ].
  - (* fs_meth *) intros l e0 IHe fs0 IHfs n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHe n x H1) | apply (IHfs n x H2) ].
  - (* arms_nil *) intros; simpl; auto.
  - (* arms_else *) intros e0 IH n x H; simpl in *; apply (IH n x H).
  - (* arms_cons *) intros tg e0 IHe ars IHa n x H; simpl in *; destruct H as [H1 H2];
      split; [ apply (IHe (S n) x H1) | apply (IHa n x H2) ].

Qed.

Lemma lc_at_open_inv : forall e n x,
  lc_at n (open_exp_wrt_exp_rec n (e_fvar_f x) e) -> lc_at (S n) e.
Proof. apply lc_at_open_inv_mut. Qed.

Lemma lcf_at_open_inv : forall fs n x,
  lcf_at n (open_fields_wrt_exp_rec n (e_fvar_f x) fs) -> lcf_at (S n) fs.
Proof. apply lc_at_open_inv_mut. Qed.

(* a locally-closed term is unaffected by opening at any index >= its level *)
Lemma lc_at_open_id_mut :
  (forall e n, lc_at n e -> forall k w, n <= k -> open_exp_wrt_exp_rec k w e = e) /\
  (forall fs n, lcf_at n fs -> forall k w, n <= k -> open_fields_wrt_exp_rec k w fs = fs) /\
  (forall ars n, lca_at n ars -> forall k w, n <= k -> open_arms_wrt_exp_rec k w ars = ars).
Proof.
  apply exp_fields_mutind.
  - (* fvar_b *) intros i n H k w Hle; cbn in H; cbn.
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; cbn;
      first [ reflexivity | exfalso; lia ].
  - (* fvar_f *) intros; simpl; reflexivity.
  - (* num *) intros; simpl; reflexivity.
  - (* dec *) intros; simpl; reflexivity.
  - (* true *) intros; simpl; reflexivity.
  - (* false *) intros; simpl; reflexivity.
  - (* abs *) intros e0 IH n H k w Hle; simpl in *; f_equal; apply (IH (S n) H (S k) w); lia.
  - (* app *) intros a IHa b IHb n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHa n H1 k w Hle) | apply (IHb n H2 k w Hle) ].
  - (* let *) intros a IHa b IHb n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHa n H1 k w Hle) | apply (IHb (S n) H2 (S k) w); lia ].
  - (* letrec *) intros fs IHfs e2 IHe2 n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHfs (S n) H1 (S k) w); lia | apply (IHe2 (S n) H2 (S k) w); lia ].
  - (* rec *) intros fs IH n H k w Hle; simpl in *; f_equal; apply (IH n H k w Hle).
  - (* proj *) intros e0 IH l n H k w Hle; simpl in *; f_equal; apply (IH n H k w Hle).
  - (* unit *) intros; simpl; reflexivity.
  - (* str *) intros; simpl; reflexivity.
  - (* ite *) intros a IHa b IHb c IHc n [H1 [H2 H3]] k w Hle; simpl; f_equal;
      [ apply (IHa n H1 k w Hle) | apply (IHb n H2 k w Hle) | apply (IHc n H3 k w Hle) ].
  - (* bin *) intros a IHa o b IHb n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHa n H1 k w Hle) | apply (IHb n H2 k w Hle) ].
  - (* tofloat *) intros e0 IH n H k w Hle; simpl; f_equal; apply (IH n H k w Hle).
  - (* con *) intros w0 tg e0 IH n H k w Hle; simpl in *; f_equal; apply (IH n H k w Hle).
  - (* match *) intros w0 e0 IHe ars IHa n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHe n H1 k w Hle) | apply (IHa n H2 k w Hle) ].
  - (* spread *) intros a IHa l b IHb n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHa n H1 k w Hle) | apply (IHb n H2 k w Hle) ].
  - (* restrict *) intros e0 IH l n H k w Hle; simpl in *; f_equal; apply (IH n H k w Hle).
  - (* fold *) intros e0 IH n H k w Hle; simpl; f_equal; apply (IH n H k w Hle).
  - (* unfold *) intros e0 IH n H k w Hle; simpl; f_equal; apply (IH n H k w Hle).
  - (* fs_nil *) intros; simpl; reflexivity.
  - (* fs_cons *) intros l e0 IHe fs0 IHfs n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHe n H1 k w Hle) | apply (IHfs n H2 k w Hle) ].
  - (* fs_meth *) intros l e0 IHe fs0 IHfs n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHe n H1 k w Hle) | apply (IHfs n H2 k w Hle) ].
  - (* arms_nil *) intros; simpl; reflexivity.
  - (* arms_else *) intros e0 IH n H k w Hle; simpl in *; f_equal; apply (IH n H k w Hle).
  - (* arms_cons *) intros tg e0 IHe ars IHa n [H1 H2] k w Hle; simpl; f_equal;
      [ apply (IHe (S n) H1 (S k) w); lia | apply (IHa n H2 k w Hle) ].

Qed.

Lemma open_lc : forall e w, lc e -> open_exp_wrt_exp e w = e.
Proof.
  intros e w H. unfold open_exp_wrt_exp, lc in *.
  apply (proj1 lc_at_open_id_mut) with (n := 0); [ assumption | lia ].
Qed.

(* Pointwise substitution facts, proved on clean goals so the [eq_dec] case
   split reduces (it does not reduce inside the deeper opening goals, which is
   why those use targeted [cbn [open_exp_wrt_exp_rec]] and rewrite these). *)
Lemma subst_self : forall u x, subst_exp u x (e_fvar_f x) = u.
Proof. intros. simpl. destruct (x == x) as [?|?]; [ reflexivity | contradiction ]. Qed.

Lemma subst_neq : forall u x y, x <> y -> subst_exp u x (e_fvar_f y) = e_fvar_f y.
Proof.
  intros u x y H. simpl. destruct (y == x) as [?|?];
    [ subst; contradiction | reflexivity ].
Qed.

(* substitution introduction: [open e v = (open e x)[x:=v]] when x fresh. *)
Lemma subst_intro_rec_mut :
  (forall e x v k, x `notin` fv_exp e ->
     open_exp_wrt_exp_rec k v e =
     subst_exp v x (open_exp_wrt_exp_rec k (e_fvar_f x) e)) /\
  (forall fs x v k, x `notin` fv_fields fs ->
     open_fields_wrt_exp_rec k v fs =
     subst_fields v x (open_fields_wrt_exp_rec k (e_fvar_f x) fs)) /\
  (forall ars x v k, x `notin` fv_arms ars ->
     open_arms_wrt_exp_rec k v ars =
     subst_arms v x (open_arms_wrt_exp_rec k (e_fvar_f x) ars)).
Proof.
  apply exp_fields_mutind.
  - (* fvar_b *) intros i x v k Hfv. cbn [open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; try reflexivity.
    rewrite subst_self; reflexivity.
  - (* fvar_f *) intros y x v k Hfv. cbn [open_exp_wrt_exp_rec].
    rewrite subst_neq by (simpl in Hfv; fsetdec). reflexivity.
  - (* num *) intros; reflexivity.
  - (* dec *) intros; reflexivity.
  - (* true *) intros; reflexivity.
  - (* false *) intros; reflexivity.
  - (* abs *) intros e0 IH x v k Hfv; simpl in *; f_equal; apply IH; auto.
  - (* app *) intros a IHa b IHb x v k Hfv; simpl in *; f_equal;
      [ apply IHa | apply IHb ]; fsetdec.
  - (* let *) intros a IHa b IHb x v k Hfv; simpl in *; f_equal;
      [ apply IHa | apply IHb ]; fsetdec.
  - (* letrec *) intros fs IHfs e2 IHe2 x v k Hfv; simpl in *; f_equal;
      [ apply IHfs | apply IHe2 ]; fsetdec.
  - (* rec *) intros fs IH x v k Hfv; simpl in *; f_equal; apply IH; auto.
  - (* proj *) intros e0 IH l x v k Hfv; simpl in *; f_equal; apply IH; auto.
  - (* unit *) intros; reflexivity.
  - (* str *) intros; reflexivity.
  - (* ite *) intros a IHa b IHb c IHc x v k Hfv; simpl in *; f_equal;
      [ apply IHa | apply IHb | apply IHc ]; fsetdec.
  - (* bin *) intros a IHa o b IHb x v k Hfv; simpl in *; f_equal;
      [ apply IHa | apply IHb ]; fsetdec.
  - (* tofloat *) intros e0 IH x v k Hfv; simpl in *; f_equal; apply IH; fsetdec.
  - (* con *) intros w0 tg e0 IH x v k Hfv; simpl in *; f_equal; apply IH; fsetdec.
  - (* match *) intros w0 e0 IHe ars IHa x v k Hfv; simpl in *; f_equal;
      [ apply IHe | apply IHa ]; fsetdec.
  - (* spread *) intros a IHa l b IHb x v k Hfv; simpl in *; f_equal;
      [ apply IHa | apply IHb ]; fsetdec.
  - (* restrict *) intros e0 IH l x v k Hfv; simpl in *; f_equal; apply IH; fsetdec.
  - (* fold *) intros e0 IH x v k Hfv; simpl in *; f_equal; apply IH; fsetdec.
  - (* unfold *) intros e0 IH x v k Hfv; simpl in *; f_equal; apply IH; fsetdec.
  - (* fs_nil *) intros; reflexivity.
  - (* fs_cons *) intros l e0 IHe fs0 IHfs x v k Hfv; simpl in *; f_equal;
      [ apply IHe | apply IHfs ]; fsetdec.
  - (* fs_meth *) intros l e0 IHe fs0 IHfs x v k Hfv; simpl in *; f_equal;
      [ apply IHe | apply IHfs ]; fsetdec.
  - (* arms_nil *) intros; reflexivity.
  - (* arms_else *) intros e0 IH x v k Hfv; simpl in *; f_equal; apply IH; fsetdec.
  - (* arms_cons *) intros tg e0 IHe ars IHa x v k Hfv; simpl in *; f_equal;
      [ apply IHe | apply IHa ]; fsetdec.

Qed.

Lemma subst_intro : forall e x v,
  x `notin` fv_exp e ->
  open_exp_wrt_exp e v = subst_exp v x (open_exp_wrt_exp e (e_fvar_f x)).
Proof.
  intros. unfold open_exp_wrt_exp. apply (proj1 subst_intro_rec_mut); auto.
Qed.

Lemma subst_intro_fields : forall fs x v,
  x `notin` fv_fields fs ->
  open_fields_wrt_exp fs v = subst_fields v x (open_fields_wrt_exp fs (e_fvar_f x)).
Proof.
  intros. unfold open_fields_wrt_exp. apply (proj1 (proj2 subst_intro_rec_mut)); auto.
Qed.

(* substitution commutes with opening (needs the substituted term lc) *)
Lemma subst_open_rec_mut :
  (forall e u x w k, lc u ->
     subst_exp u x (open_exp_wrt_exp_rec k w e) =
     open_exp_wrt_exp_rec k (subst_exp u x w) (subst_exp u x e)) /\
  (forall fs u x w k, lc u ->
     subst_fields u x (open_fields_wrt_exp_rec k w fs) =
     open_fields_wrt_exp_rec k (subst_exp u x w) (subst_fields u x fs)) /\
  (forall ars u x w k, lc u ->
     subst_arms u x (open_arms_wrt_exp_rec k w ars) =
     open_arms_wrt_exp_rec k (subst_exp u x w) (subst_arms u x ars)).
Proof.
  apply exp_fields_mutind.
  - (* fvar_b *) intros i u x w k Hlc. cbn [open_exp_wrt_exp_rec subst_exp].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?];
      cbn [open_exp_wrt_exp_rec subst_exp]; reflexivity.
  - (* fvar_f *) intros y u x w k Hlc. cbn [open_exp_wrt_exp_rec].
    destruct (y == x) as [Hyx|Hyx].
    + subst y. rewrite !subst_self.
      symmetry. unfold lc in Hlc.
      apply (proj1 lc_at_open_id_mut) with (n := 0); [ assumption | lia ].
    + rewrite !subst_neq by congruence.
      cbn [open_exp_wrt_exp_rec]; reflexivity.
  - (* num *) intros; reflexivity.
  - (* dec *) intros; reflexivity.
  - (* true *) intros; reflexivity.
  - (* false *) intros; reflexivity.
  - (* abs *) intros e0 IH u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* app *) intros a IHa b IHb u x w k Hlc; simpl; f_equal;
      [ apply IHa | apply IHb ]; auto.
  - (* let *) intros a IHa b IHb u x w k Hlc; simpl; f_equal;
      [ apply IHa | apply IHb ]; auto.
  - (* letrec *) intros fs IHfs e2 IHe2 u x w k Hlc; simpl; f_equal;
      [ apply IHfs | apply IHe2 ]; auto.
  - (* rec *) intros fs IH u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* proj *) intros e0 IH l u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* unit *) intros; reflexivity.
  - (* str *) intros; reflexivity.
  - (* ite *) intros a IHa b IHb c IHc u x w k Hlc; simpl; f_equal;
      [ apply IHa | apply IHb | apply IHc ]; auto.
  - (* bin *) intros a IHa o b IHb u x w k Hlc; simpl; f_equal;
      [ apply IHa | apply IHb ]; auto.
  - (* tofloat *) intros e0 IH u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* con *) intros w0 tg e0 IH u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* match *) intros w0 e0 IHe ars IHa u x w k Hlc; simpl; f_equal;
      [ apply IHe | apply IHa ]; auto.
  - (* spread *) intros a IHa l b IHb u x w k Hlc; simpl; f_equal;
      [ apply IHa | apply IHb ]; auto.
  - (* restrict *) intros e0 IH l u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* fold *) intros e0 IH u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* unfold *) intros e0 IH u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* fs_nil *) intros; reflexivity.
  - (* fs_cons *) intros l e0 IHe fs0 IHfs u x w k Hlc; simpl; f_equal;
      [ apply IHe | apply IHfs ]; auto.
  - (* fs_meth *) intros l e0 IHe fs0 IHfs u x w k Hlc; simpl; f_equal;
      [ apply IHe | apply IHfs ]; auto.
  - (* arms_nil *) intros; reflexivity.
  - (* arms_else *) intros e0 IH u x w k Hlc; simpl; f_equal; apply IH; auto.
  - (* arms_cons *) intros tg e0 IHe ars IHa u x w k Hlc; simpl; f_equal;
      [ apply IHe | apply IHa ]; auto.

Qed.

Lemma subst_open_var : forall e u x y,
  y <> x -> lc u ->
  subst_exp u x (open_exp_wrt_exp e (e_fvar_f y)) =
  open_exp_wrt_exp (subst_exp u x e) (e_fvar_f y).
Proof.
  intros e u x y Hneq Hlc. unfold open_exp_wrt_exp.
  rewrite (proj1 subst_open_rec_mut) by assumption.
  rewrite subst_neq by congruence. reflexivity.
Qed.

Lemma subst_open_fields_var : forall fs u x y,
  y <> x -> lc u ->
  subst_fields u x (open_fields_wrt_exp fs (e_fvar_f y)) =
  open_fields_wrt_exp (subst_fields u x fs) (e_fvar_f y).
Proof.
  intros fs u x y Hneq Hlc. unfold open_fields_wrt_exp.
  rewrite (proj1 (proj2 subst_open_rec_mut)) by assumption.
  rewrite subst_neq by congruence. reflexivity.
Qed.

(* ================================================================== *)
(* The value restriction is stable under substituting or opening with a  *)
(* syntactic value, and a recursive group stays a group of functions.     *)
(* ================================================================== *)

Lemma is_gen_subst_mut :
  (forall e u x, is_gen_value u = true -> is_gen_value e = true ->
     is_gen_value (subst_exp u x e) = true) /\
  (forall fs u x, is_gen_value u = true -> is_gen_fields fs = true ->
     is_gen_fields (subst_fields u x fs) = true) /\
  (forall (ars : arms) (u : exp) (x : termvar), True).
Proof.
  apply exp_fields_mutind.
  - (* fvar_b *) intros; reflexivity.
  - (* fvar_f *) intros y u x Hu He. simpl.
    destruct (eq_var y x); [ exact Hu | reflexivity ].
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - (* abs *) intros; reflexivity.
  - (* app *) intros a IHa b IHb u x Hu He; discriminate He.
  - (* let *) intros a IHa b IHb u x Hu He; discriminate He.
  - (* letrec *) intros fs IHfs e2 IHe2 u x Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHfs u x Hu H1), (IHe2 u x Hu H2). reflexivity.
  - (* rec *) intros fs IH u x Hu He. simpl in He |- *. apply IH; assumption.
  - (* proj *) intros e0 IH l u x Hu He; discriminate He.
  - intros; reflexivity.
  - intros; reflexivity.
  - (* ite *) intros a IHa b IHb c IHc u x Hu He; discriminate He.
  - (* bin *) intros a IHa o b IHb u x Hu He; discriminate He.
  - (* tofloat *) intros e0 IH u x Hu He. simpl in He |- *. apply IH; assumption.
  - (* con *) intros w0 tg e0 IH u x Hu He. simpl in He |- *. apply IH; assumption.
  - (* match *) intros w0 e0 IHe ars IHa u x Hu He; discriminate He.
  - (* spread *) intros a IHa l b IHb u x Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHa u x Hu H1), (IHb u x Hu H2). reflexivity.
  - (* restrict *) intros e0 IH l u x Hu He; discriminate He.
  - (* fold *) intros e0 IH u x Hu He. simpl in He |- *. apply IH; assumption.
  - (* unfold *) intros e0 IH u x Hu He. simpl in He |- *. apply IH; assumption.
  - (* fs_nil *) intros; reflexivity.
  - (* fs_cons *) intros l e0 IHe fs0 IHfs u x Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHe u x Hu H1), (IHfs u x Hu H2). reflexivity.
  - (* fs_meth *) intros l e0 IHe fs0 IHfs u x Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHe u x Hu H1), (IHfs u x Hu H2). reflexivity.
  - (* arms_nil *) intros; exact I.
  - (* arms_else *) intros; exact I.
  - (* arms_cons *) intros; exact I.

Qed.

Lemma is_gen_subst : forall e u x,
  is_gen_value u = true -> is_gen_value e = true ->
  is_gen_value (subst_exp u x e) = true.
Proof. apply is_gen_subst_mut. Qed.

Lemma is_gen_open_mut :
  (forall e u k, is_gen_value u = true -> is_gen_value e = true ->
     is_gen_value (open_exp_wrt_exp_rec k u e) = true) /\
  (forall fs u k, is_gen_value u = true -> is_gen_fields fs = true ->
     is_gen_fields (open_fields_wrt_exp_rec k u fs) = true) /\
  (forall (ars : arms) (u : exp) (k : nat), True).
Proof.
  apply exp_fields_mutind.
  - (* fvar_b *) intros i u k Hu He. cbn [open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; first [ exact Hu | reflexivity ].
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - (* abs *) intros; reflexivity.
  - (* app *) intros a IHa b IHb u k Hu He; discriminate He.
  - (* let *) intros a IHa b IHb u k Hu He; discriminate He.
  - (* letrec *) intros fs IHfs e2 IHe2 u k Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHfs u (S k) Hu H1), (IHe2 u (S k) Hu H2). reflexivity.
  - (* rec *) intros fs IH u k Hu He. simpl in He |- *. apply IH; assumption.
  - (* proj *) intros e0 IH l u k Hu He; discriminate He.
  - intros; reflexivity.
  - intros; reflexivity.
  - (* ite *) intros a IHa b IHb c IHc u k Hu He; discriminate He.
  - (* bin *) intros a IHa o b IHb u k Hu He; discriminate He.
  - (* tofloat *) intros e0 IH u k Hu He. simpl in He |- *. apply IH; assumption.
  - (* con *) intros w0 tg e0 IH u k Hu He. simpl in He |- *. apply IH; assumption.
  - (* match *) intros w0 e0 IHe ars IHa u k Hu He; discriminate He.
  - (* spread *) intros a IHa l b IHb u k Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHa u k Hu H1), (IHb u k Hu H2). reflexivity.
  - (* restrict *) intros e0 IH l u k Hu He; discriminate He.
  - (* fold *) intros e0 IH u k Hu He. simpl in He |- *. apply IH; assumption.
  - (* unfold *) intros e0 IH u k Hu He. simpl in He |- *. apply IH; assumption.
  - (* fs_nil *) intros; reflexivity.
  - (* fs_cons *) intros l e0 IHe fs0 IHfs u k Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHe u k Hu H1), (IHfs u k Hu H2). reflexivity.
  - (* fs_meth *) intros l e0 IHe fs0 IHfs u k Hu He. simpl in He |- *.
    apply andb_prop in He. destruct He as [H1 H2].
    rewrite (IHe u k Hu H1), (IHfs u k Hu H2). reflexivity.
  - (* arms_nil *) intros; exact I.
  - (* arms_else *) intros; exact I.
  - (* arms_cons *) intros; exact I.

Qed.

Lemma is_gen_open : forall e u,
  is_gen_value u = true -> is_gen_value e = true ->
  is_gen_value (open_exp_wrt_exp e u) = true.
Proof. intros. apply (proj1 is_gen_open_mut); assumption. Qed.

Lemma is_gen_open_fields : forall fs u,
  is_gen_value u = true -> is_gen_fields fs = true ->
  is_gen_fields (open_fields_wrt_exp fs u) = true.
Proof. intros. apply (proj1 (proj2 is_gen_open_mut)); assumption. Qed.

Lemma fn_group_subst : forall fs u x,
  fn_group fs -> fn_group (subst_fields u x fs).
Proof. induction 1; simpl; constructor; try assumption; rewrite labels_subst_fields; assumption. Qed.

Lemma fn_group_open : forall fs u k,
  fn_group fs -> fn_group (open_fields_wrt_exp_rec k u fs).
Proof. induction 1; simpl; constructor; try assumption; rewrite labels_open_fields; assumption. Qed.

Lemma fn_group_gen : forall fs, fn_group fs -> is_gen_fields fs = true.
Proof. induction 1; simpl; auto. Qed.

Scheme value_mut := Induction for value Sort Prop
with   rec_value_mut := Induction for rec_value Sort Prop.
Combined Scheme value_rec_value_mutind from value_mut, rec_value_mut.

Lemma value_gen_mut :
  (forall v, value v -> is_gen_value v = true) /\
  (forall fs, rec_value fs -> is_gen_fields fs = true).
Proof.
  apply value_rec_value_mutind; try (intros; reflexivity).
  - intros v Hv IH. simpl. exact IH.
  - intros w tg v Hv IH. simpl. exact IH.
  - intros fs Hrv IH. simpl. exact IH.
  - intros l v fs Hv IHv Hrv IHrv. simpl. rewrite IHv, IHrv. reflexivity.
  - intros l v fs Hv IHv Hrv IHrv. simpl. rewrite IHv, IHrv. reflexivity.
Qed.

Lemma value_gen : forall v, value v -> is_gen_value v = true.
Proof. apply value_gen_mut. Qed.
