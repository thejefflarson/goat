(* Declarative typing. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Compare_dec.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Types.
Require Import Goat.Calculus.Values.
Require Import Goat.Calculus.Operators.
Require Import Goat.Calculus.Step.

(* ================================================================== *)
(* Declarative typing (section 4), mutual with record-field typing.      *)
(* Binder rules are cofinite.  The leaf rules carry [uniq G] so that a     *)
(* derivable judgment has a well-formed context.                           *)
(* ================================================================== *)

Inductive typing : denv -> ctx -> exp -> typ -> Prop :=
 | T_Var : forall D G x s T,
     uniq G -> binds x s G -> inst D T s -> typing D G (e_fvar_f x) T
 | T_Num : forall D G n T, uniq G -> sat D k_Literal T -> typing D G (e_num n) T
 | T_Dec : forall D G d, uniq G -> typing D G (e_dec d) typ_Float
 | T_True : forall D G, uniq G -> typing D G e_true typ_Bool
 | T_False : forall D G, uniq G -> typing D G e_false typ_Bool
 | T_Abs : forall (L : vars) D G e T1 T2,
     (forall x, x `notin` L ->
        typing D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
     typing D G (e_abs e) (typ_Arrow T1 T2)
 | T_App : forall D G e1 e2 T1 T2,
     typing D G e1 (typ_Arrow T1 T2) ->
     typing D G e2 T1 ->
     typing D G (e_app e1 e2) T2
 | T_Let : forall (L : vars) D G e1 e2 T1 T2 (k : sort_fn) (rk : rkind_fn) (Tm : typ),
     is_gen_value e1 = true ->
     lit_pinned e1 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k ->
     typing (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
                  (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk) G e1 T1 ->
     (forall x, x `notin` L ->
        typing D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
     typing D G (e_let e1 e2) T2
 | T_LetMono : forall (L : vars) D G e1 e2 T1 T2,
     typing D G e1 T1 ->
     (forall x, x `notin` L ->
        typing D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
     typing D G (e_let e1 e2) T2
 | T_Letrec : forall (L : vars) D G fs e2 R T (k : sort_fn) (rk : rkind_fn),
     fn_group fs ->
     (forall p, p `notin` L ->
        field_typing (extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k)
                           (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk)
          ((p ~ sch_mono (typ_Record R)) ++ G)
          (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
     (forall p, p `notin` L ->
        typing D ((p ~ gen G (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f p)) T) ->
     typing D G (e_letrec fs e2) T
 | T_Record : forall D G fs R,
     field_typing D G fs R -> no_meth fs = true -> NoDup (fs_labels fs) ->
     typing D G (e_rec fs) (typ_Record R)
 | T_Obj : forall D G fs R Rt,
     field_typing D G fs R -> meths_shared (row_tail_with R Rt) fs R -> NoDup (fs_labels fs) ->
     typing D G (e_rec fs) (typ_Record R)
 | T_Proj : forall D G e l T R,
     typing D G e (typ_Record (row_Ext l T R)) -> typing D G (e_proj e l) T
 | T_ConvD : forall D G e T T',
     typing D G e T -> teqD D T T' -> typing D G e T'
 | T_Unit : forall D G, uniq G -> typing D G e_unit typ_Unit
 | T_Str : forall D G q, uniq G -> typing D G (e_str q) typ_String
 | T_If : forall D G e1 e2 e3 T,
     typing D G e1 typ_Bool -> typing D G e2 T -> typing D G e3 T ->
     typing D G (e_ite e1 e2 e3) T
 | T_ToFloat : forall D G e A,
     typing D G e A -> sat D k_Literal A -> typing D G (e_tofloat e) typ_Float
 | T_Bin : forall D G e1 o e2 A B R,
     typing D G e1 A -> typing D G e2 B -> bin_sig D o A B R ->
     typing D G (e_bin e1 o e2) R
 | T_Spread : forall D G e1 l e2 P T R,
     typing D G e1 (typ_Record (row_Maybe l P T R)) ->
     typing D G e2 T ->
     typing D G (e_spread e1 l e2) (typ_Record (row_Ext l T R))
 | T_SpreadL : forall D G e1 l e2 T R,
     typing D G e1 (typ_Record R) -> rlacksD D l R = true ->
     typing D G e2 T ->
     typing D G (e_spread e1 l e2) (typ_Record (row_Ext l T R))
 | T_Restrict : forall D G e l R0 T R,
     typing D G e (typ_Record R0) -> rm l R0 T R ->
     typing D G (e_restrict e l) (typ_Record R)
 | T_Fold : forall D G e B,
     lct 0 (typ_Mu B) -> guarded B ->
     typing D G e (open_typ 0 (typ_Mu B) B) -> typing D G (e_fold e) (typ_Mu B)
 | T_Unfold : forall D G e B,
     lct 0 (typ_Mu B) -> guarded B ->
     typing D G e (typ_Mu B) -> typing D G (e_unfold e) (open_typ 0 (typ_Mu B) B)
 | T_Con : forall D G w tg e Ts,
     tg < length (gtags w) ->
     typing D G e (tag_payload w Ts tg) ->
     typing D G (e_con w tg e) (typ_Grp w (spine Ts))
 | T_Match : forall (L : vars) D G w Ts e ars T,
     typing D G e (typ_Grp w (spine Ts)) ->
     arms_wf w ars ->
     (forall tg body, arms_find tg ars = Some body ->
        forall x, x `notin` L ->
          typing D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G)
            (open_exp_wrt_exp body (e_fvar_f x)) T) ->
     (forall e0, arms_default ars = Some e0 -> typing D G e0 T) ->
     typing D G (e_match w e ars) T
with field_typing : denv -> ctx -> fields -> row -> Prop :=
 | FT_nil : forall D G, uniq G -> field_typing D G fs_nil row_Empty
 | FT_cons : forall D G l e T fs R,
     typing D G e T -> field_typing D G fs R ->
     field_typing D G (fs_cons l e fs) (row_Ext l T R)
 | FT_meth : forall D G l e T fs R,
     typing D G e T -> field_typing D G fs R ->
     field_typing D G (fs_meth l e fs) (row_Ext l T R).

#[export] Hint Constructors typing field_typing : core.

(* Distinct literal labels, for a record literal written out in an example. *)
Ltac solve_nodup := repeat (apply NoDup_cons; [ simpl; intuition discriminate | ]); apply NoDup_nil.

Lemma rlacks_rlacksD : forall D l R, rlacks l R = true -> rlacksD D l R = true.
Proof.
  intros D l. induction R; simpl; intros H; try reflexivity; try discriminate.
  - apply andb_prop in H as [H1 H2]. rewrite H1. simpl. auto.
  - apply andb_prop in H as [H1 H2]. apply negb_true_iff in H1. rewrite H1. auto.
Qed.

Lemma nfT_is_abs : forall D T, is_abs (nfT D T) = is_abs T.
Proof. intros. destruct T; reflexivity. Qed.

Lemma nf_rlacksD : forall D l R, rlacksD D l (nfR D R) = rlacksD D l R.
Proof.
  intros D l. induction R as [ | | l0 t R IHR | l0 t t0 R IHR]; try reflexivity.
  - cbn [nfR rlacksD]. rewrite IHR. reflexivity.
  - cbn [nfR]. destruct (is_abs t && rlacksD D l0 (nfR D R)) eqn:Ec.
    + apply andb_prop in Ec as [Ha Hr]. cbn [rlacksD]. rewrite IHR.
      destruct (Nat.eqb l l0); [ rewrite Ha; reflexivity | reflexivity ].
    + cbn [rlacksD]. rewrite nfT_is_abs, IHR. reflexivity.
Qed.

Lemma req_rlacksD_mut :
  (forall T T' : typ, teq T T' -> True) /\
  (forall R R', req R R' -> forall D l, rlacksD D l R = rlacksD D l R').
Proof.
  apply teq_req_mutind; intros; try exact I.
  - reflexivity.
  - reflexivity.
  - rename H0 into IH. cbn [rlacksD]. rewrite (IH D l0). reflexivity.
  - cbn [rlacksD].
    destruct (Nat.eqb l0 l) eqn:E1; destruct (Nat.eqb l0 l') eqn:E2; simpl; try reflexivity;
      try (apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; congruence).
  - rename H1 into IH. cbn [rlacksD]. rewrite (IH D l0). apply teq_is_abs in t. rewrite t. reflexivity.
  - cbn [rlacksD]. destruct (Nat.eqb l0 l); reflexivity.
  - cbn [rlacksD]. destruct (Nat.eqb l0 l); reflexivity.
  - cbn [rlacksD]. reflexivity.
  - cbn [rlacksD].
    destruct (Nat.eqb l0 l) eqn:E1; destruct (Nat.eqb l0 l') eqn:E2; simpl; try reflexivity;
      try (apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; congruence).
  - cbn [rlacksD].
    destruct (Nat.eqb l0 l) eqn:E1; destruct (Nat.eqb l0 l') eqn:E2; simpl; try reflexivity;
      try (apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; congruence).
  - etransitivity; [ apply H | apply H0 ].
  - symmetry. apply H.
Qed.

Lemma req_rlacksD : forall R R', req R R' -> forall D l, rlacksD D l R = rlacksD D l R'.
Proof. intros. apply (proj2 req_rlacksD_mut); assumption. Qed.

Lemma nfR_ext : forall D l T R,
  nfR D (row_Ext l T R) = row_Ext l (nfT D T) (nfR D R).
Proof. reflexivity. Qed.

Lemma nfR_maybe : forall D l P T R,
  nfR D (row_Maybe l P T R) =
    if is_abs P && rlacksD D l (nfR D R) then nfR D R
    else row_Maybe l (nfT D P) (nfT D T) (nfR D R).
Proof. reflexivity. Qed.

Lemma rlacksD_maybe_ne : forall D l l' P T R, l <> l' ->
  rlacksD D l (row_Maybe l' P T R) = rlacksD D l R.
Proof.
  intros. cbn [rlacksD]. apply Nat.eqb_neq in H. rewrite H. reflexivity.
Qed.

Lemma rlacksD_ext_ne : forall D l l' T R, l <> l' ->
  rlacksD D l (row_Ext l' T R) = rlacksD D l R.
Proof.
  intros. cbn [rlacksD]. apply Nat.eqb_neq in H. rewrite H. reflexivity.
Qed.

Lemma rlacksD_if_maybe : forall D l l', l <> l' ->
  forall (b : bool) P T R1,
  rlacksD D l (if b then R1 else row_Maybe l' P T R1) = rlacksD D l R1.
Proof. intros. destruct b; [ reflexivity | apply rlacksD_maybe_ne; exact H ]. Qed.

Lemma teq_nf_mut :
  (forall T T', teq T T' -> forall D, teq (nfT D T) (nfT D T')) /\
  (forall R R', req R R' -> forall D, req (nfR D R) (nfR D R')).
Proof.
  apply teq_req_mutind.
  - intros D. apply teq_refl.
  - intros D. apply teq_refl.
  - intros D. apply teq_refl.
  - intros D. apply teq_refl.
  - intros D. apply teq_refl.
  - intros a D. apply teq_refl.
  - intros T1 T2 T1' T2' H1 IH1 H2 IH2 D. cbn [nfT]. apply teq_arrow; auto.
  - intros i D. apply teq_refl.
  - intros T T' H IH D. cbn [nfT]. apply teq_mu; exact H.
  - intros w T T' H IH D. cbn [nfT]. apply teq_grp; apply IH.
  - intros R R' H IH D. cbn [nfT]. apply teq_rec; apply IH.
  - intros T1 T3 T2 H1 IH1 H2 IH2 D. eapply teq_trans; [ apply IH1 | apply IH2 ].
  - intros T2 T1 H IH D. apply teq_sym; apply IH.
  - intros D. apply req_refl.
  - intros r D. apply req_refl.
  - intros l T R T' R' H1 IH1 H2 IH2 D. rewrite !nfR_ext. apply req_head; auto.
  - intros l T l' T' R Hne D. rewrite !nfR_ext. apply req_swap; exact Hne.
  - intros l T1 T2 R T1' T2' R' H1 IH1 H2 IH2 H3 IH3 D.
    rewrite !nfR_maybe.
    assert (Hl : rlacksD D l (nfR D R) = rlacksD D l (nfR D R')).
    { rewrite !nf_rlacksD. apply req_rlacksD; exact H3. }
    rewrite Hl, (teq_is_abs _ _ H1).
    destruct (is_abs T1' && rlacksD D l (nfR D R')).
    + apply IH3.
    + apply req_maybe; [ apply IH1 | apply IH2 | apply IH3 ].
  - intros l T R D. rewrite nfR_maybe, nfR_ext. cbn [is_abs andb nfT]. apply req_pre.
  - intros l T R H D. rewrite nfR_maybe.
    assert (Hd : rlacksD D l (nfR D R) = true)
      by (rewrite nf_rlacksD; apply rlacks_rlacksD; exact H).
    rewrite Hd. cbn [is_abs andb]. apply req_refl.
  - intros l T R T' D. rewrite !nfR_maybe. cbn [is_abs andb].
    destruct (rlacksD D l (nfR D R)); [ apply req_refl | apply req_absf ].
  - intros l T1 T l' T' R Hne D. rewrite nfR_maybe, !nfR_ext, nfR_maybe.
    rewrite (rlacksD_ext_ne D l l' (nfT D T') (nfR D R) Hne).
    destruct (is_abs T1 && rlacksD D l (nfR D R)).
    + apply req_refl.
    + apply req_swap_em; exact Hne.
  - intros l T1 T l' T1' T' R Hne D. rewrite !nfR_maybe.
    rewrite (rlacksD_if_maybe D l l' Hne), (rlacksD_if_maybe D l' l (not_eq_sym Hne)).
    destruct (is_abs T1' && rlacksD D l' (nfR D R)) eqn:E1;
      destruct (is_abs T1 && rlacksD D l (nfR D R)) eqn:E2; cbv iota;
      try apply req_refl.
    apply req_swap_mm; exact Hne.
  - intros R1 R3 R2 H1 IH1 H2 IH2 D. eapply req_trans; [ apply IH1 | apply IH2 ].
  - intros R2 R1 H IH D. apply req_sym; apply IH.
Qed.

Lemma teq_teqD : forall D T T', teq T T' -> teqD D T T'.
Proof. intros. apply (proj1 teq_nf_mut); assumption. Qed.

Lemma T_Conv : forall D G e T T',
  typing D G e T -> teq T T' -> typing D G e T'.
Proof. intros. eapply T_ConvD; [ eassumption | apply teq_teqD; assumption ]. Qed.

#[export] Hint Resolve T_Conv : core.

Lemma no_meth_plain : forall fs, no_meth (fs_plain fs) = true.
Proof. induction fs as [|l e fs IH|l e fs IH]; simpl; auto. Qed.

Lemma labels_plain : forall fs, fs_labels (fs_plain fs) = fs_labels fs.
Proof. induction fs as [|l e fs IH|l e fs IH]; simpl; auto; rewrite IH; reflexivity. Qed.

Lemma labels_replace : forall l v fs, fs_labels (fs_replace l v fs) = fs_labels fs.
Proof.
  intros l v fs. induction fs as [|l' e fs IH|l' e fs IH]; simpl; auto;
    destruct (Nat.eqb l l'); simpl; auto; rewrite IH; reflexivity.
Qed.

Lemma lookup_first_none_labels : forall l fs, lookup_first l fs = None -> ~ In l (fs_labels fs).
Proof.
  intros l fs. induction fs as [|l' e fs IH|l' e fs IH]; simpl; intros H Hin.
  - exact Hin.
  - destruct (Nat.eqb l l') eqn:E; [ discriminate H | ].
    apply Nat.eqb_neq in E. destruct Hin as [Hin | Hin]; [ apply E; symmetry; exact Hin | exact (IH H Hin) ].
  - destruct (Nat.eqb l l') eqn:E; [ discriminate H | ].
    apply Nat.eqb_neq in E. destruct Hin as [Hin | Hin]; [ apply E; symmetry; exact Hin | exact (IH H Hin) ].
Qed.

Lemma labels_drop_in : forall l fs x, In x (fs_labels (fs_drop l fs)) -> In x (fs_labels fs).
Proof.
  intros l fs x. induction fs as [|l' e fs IH|l' e fs IH]; simpl; intros H.
  - exact H.
  - destruct (Nat.eqb l l'); simpl in H; [ right; exact H | ].
    destruct H as [H | H]; [ left; exact H | right; apply IH; exact H ].
  - destruct (Nat.eqb l l'); simpl in H; [ right; exact H | ].
    destruct H as [H | H]; [ left; exact H | right; apply IH; exact H ].
Qed.

Lemma nodup_labels_drop : forall l fs, NoDup (fs_labels fs) -> NoDup (fs_labels (fs_drop l fs)).
Proof.
  intros l fs. induction fs as [|l' e fs IH|l' e fs IH]; simpl; intros H.
  - exact H.
  - inversion H as [|? ? Hn Ht]; subst. destruct (Nat.eqb l l'); [ exact Ht | ].
    simpl. constructor; [ intro Hin; apply Hn; eapply labels_drop_in; exact Hin | apply IH; exact Ht ].
  - inversion H as [|? ? Hn Ht]; subst. destruct (Nat.eqb l l'); [ exact Ht | ].
    simpl. constructor; [ intro Hin; apply Hn; eapply labels_drop_in; exact Hin | apply IH; exact Ht ].
Qed.

Lemma lookup_first_plain : forall l fs, lookup_first l (fs_plain fs) = lookup_first l fs.
Proof. induction fs as [|l' e fs IH|l' e fs IH]; simpl; auto; destruct (Nat.eqb l l'); auto. Qed.

Lemma field_typing_fs_plain : forall D G fs R,
  field_typing D G fs R -> field_typing D G (fs_plain fs) R.
Proof. intros D G fs R H. induction H; simpl; auto. Qed.

(* The row of a record literal is a spine of [Ext] entries ending in [Empty]. *)
Fixpoint plain_spine (R : row) : bool :=
  match R with
  | row_Empty => true
  | row_Ext _ _ R' => plain_spine R'
  | _ => false
  end.

Lemma field_typing_plain_spine : forall D G fs R,
  field_typing D G fs R -> plain_spine R = true.
Proof. intros D G fs R H. induction H; simpl; auto. Qed.

(* Which fields of a spine are methods.  Substitution and a step in a field
   keep it, and it is all that [no_meth] and [meths_shared] read. *)
Fixpoint marks (fs : fields) : list (bool * label) :=
  match fs with
  | fs_nil => nil
  | fs_cons l _ fs' => (false, l) :: marks fs'
  | fs_meth l _ fs' => (true, l) :: marks fs'
  end.

Lemma no_meth_marks : forall fs fs', marks fs = marks fs' -> no_meth fs = no_meth fs'.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros [|l' e' fs'|l' e' fs'] H; simpl in *;
    try discriminate; try reflexivity;
    injection H as _ H; apply IH; exact H.
Qed.

Lemma labels_marks : forall fs fs', marks fs = marks fs' -> fs_labels fs = fs_labels fs'.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros [|l' e' fs'|l' e' fs'] H; simpl in *;
    try discriminate; try reflexivity;
    inversion H; subst; f_equal; apply IH; assumption.
Qed.

Lemma meths_shared_marks : forall Rs fs R fs',
  meths_shared Rs fs R -> marks fs = marks fs' -> meths_shared Rs fs' R.
Proof.
  intros Rs fs R fs' H. revert fs'. induction H; intros fs' Hm;
    destruct fs' as [|l' e' fs'|l' e' fs']; try discriminate Hm.
  - apply MS_nil.
  - simpl in Hm. injection Hm as Hl Hm. subst. apply MS_cons. auto.
  - simpl in Hm. injection Hm as Hl Hm. subst. eapply MS_meth; [ exact H | auto ].
Qed.

Lemma marks_subst_fields : forall fs u x, marks (subst_fields u x fs) = marks fs.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros; simpl; auto; rewrite IH; reflexivity.
Qed.

Lemma fs_plain_drop : forall l fs, fs_plain (fs_drop l fs) = fs_drop l (fs_plain fs).
Proof.
  intros l. induction fs as [|l' e fs IH|l' e fs IH]; simpl; auto;
    destruct (Nat.eqb l l'); simpl; auto; rewrite IH; reflexivity.
Qed.

Lemma marks_open_fields : forall fs k u, marks (open_fields_wrt_exp_rec k u fs) = marks fs.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros; simpl; auto; rewrite IH; reflexivity.
Qed.

Lemma fn_group_no_meth : forall fs, fn_group fs -> no_meth fs = true.
Proof. intros fs H. induction H; simpl; auto. Qed.

Lemma fn_group_nodup : forall fs, fn_group fs -> NoDup (fs_labels fs).
Proof. intros fs H. induction H; simpl; constructor; assumption. Qed.

Lemma labels_subst_fields : forall fs u x, fs_labels (subst_fields u x fs) = fs_labels fs.
Proof. intros. apply labels_marks, marks_subst_fields. Qed.

Lemma labels_open_fields : forall fs k u, fs_labels (open_fields_wrt_exp_rec k u fs) = fs_labels fs.
Proof. intros. apply labels_marks, marks_open_fields. Qed.

(* A record literal is typed by T_Record when it has no method field and by
   T_Obj otherwise; [rec_ok] is the side condition either rule asks. *)
Definition rec_ok (fs : fields) (R : row) : Prop :=
  no_meth fs = true \/ exists Rt, meths_shared (row_tail_with R Rt) fs R.

Lemma rec_ok_marks : forall fs R fs', rec_ok fs R -> marks fs = marks fs' -> rec_ok fs' R.
Proof.
  intros fs R fs' [H | [Rt H]] Hm.
  - left. rewrite <- (no_meth_marks _ _ Hm). exact H.
  - right. exists Rt. eapply meths_shared_marks; eauto.
Qed.

Lemma T_rec_ok : forall D G fs R,
  field_typing D G fs R -> rec_ok fs R -> NoDup (fs_labels fs) -> typing D G (e_rec fs) (typ_Record R).
Proof.
  intros D G fs R Hf [H | [Rt H]] Hd; [ apply T_Record | eapply T_Obj ]; eauto.
Qed.

Lemma marks_step_fields : forall G0 fs fs', @hstep_fields G0 fs fs' -> marks fs' = marks fs.
Proof. intros G0 fs fs' H. induction H; simpl; try rewrite IHhstep_fields; reflexivity. Qed.

(* Reflexive-transitive closure, for the soundness corollary. *)
Inductive hmultistep {G : ctx} : exp -> exp -> Prop :=
 | ms_refl : forall e, @hmultistep G e e
 | ms_step : forall e1 e2 e3, @hstep G e1 e2 -> @hmultistep G e2 e3 -> @hmultistep G e1 e3.

Notation multistep := (@hmultistep nil).

(* A term is stuck if it is not a value, cannot step, and raises no error
   (section 7). *)
Definition stuck (e : exp) : Prop :=
  ~ value e /\ (forall e', ~ step e e') /\ (forall k, ~ traps e k).
