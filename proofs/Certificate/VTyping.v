(* The checkable reading of [typing_eq] (ADR 0045, decisions 2 and 5).

   [vtyping] has one constructor per constructor of [typing_eq], and a derivation
   of it is a certificate: every choice the declarative rules leave to the
   proof is data in the constructor.
   - A binder opens its body at one atom the certificate names, with the
     freshness of that atom a premise; [typing] quantifies over every fresh
     atom (cofinitely).
   - A use of a name carries the instantiation of the scheme's quantified
     variables as finite maps, and its type is the scheme's body under them.
   - A [let] and a [letrec] carry the generalized variables and the sort and
     row kind chosen for each, as finite maps defaulting to [Any].
   - [V_Conv] is the only rule that changes a type.  It carries the target and
     a list of assumed pairs that is [checked] (Calculus/ConvEqCheck.v), so the
     two types are equal with every recursive type unrolled where need be.  It
     has no [fold] or [unfold] rule: beside this conversion they would let a
     [fold] sit at an arrow type, where an application of it is stuck.

   Every side condition is decidable by a procedure over the data.  [checked] and
   [agree] are: the verifier builds the list itself and decides [teqD] soundly
   (possibly rejecting a true equation) rather than completely.  The environment
   [D] is a pair of functions here; the verifier represents it by finite maps
   whose default is [Any].  The rest ([sat], [rkok], [rlacksD], [bin_sig],
   [lct], [arms_wf], [fn_group], [no_meth], [NoDup], [rm], [is_gen_value],
   [lit_pinned]) range over finite structure, and [meths_shared] reads a bounded
   unrolling whose fuel [MS_meth] carries. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Renaming.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Calculus.ConvEqCheck.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Calculus.TypingEqSubst.
Require Import Goat.Calculus.TypingEqRename.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Finite maps the certificate carries                                  *)
(* ------------------------------------------------------------------ *)

Fixpoint lookup_c {A : Type} (a : atom) (l : list (atom * A)) : option A :=
  match l with
  | nil => None
  | (b, v) :: l' => if Atom.eq_dec a b then Some v else lookup_c a l'
  end.

Lemma lookup_c_in : forall (A : Type) a (l : list (atom * A)) v,
  lookup_c a l = Some v -> In (a, v) l.
Proof.
  induction l as [|[b w] l IH]; simpl; intros v H; [ discriminate | ].
  destruct (Atom.eq_dec a b) as [->|Hne]; [ inversion H; subst; left; reflexivity | right; apply IH; exact H ].
Qed.

Lemma lookup_c_none : forall (A : Type) a (l : list (atom * A)),
  (forall p, In p l -> fst p `in` {{a}} -> False) -> lookup_c a l = None.
Proof.
  induction l as [|[b w] l IH]; simpl; intros H; [ reflexivity | ].
  destruct (Atom.eq_dec a b) as [->|Hne].
  - exfalso. apply (H (b, w)); [ left; reflexivity | simpl; fsetdec ].
  - apply IH. intros p Hp. apply H. right. exact Hp.
Qed.

Definition csub := list (typvar * typ).
Definition crsub := list (rowvar * row).
Definition csort := list (typvar * sort).
Definition crkind := list (rowvar * (sort * list label)).

Definition tsub_of (c : csub) : tsub :=
  fun a => match lookup_c a c with Some T => T | None => typ_Var a end.

Definition rsub_of (c : crsub) : rsub :=
  fun r => match lookup_c r c with Some R => R | None => row_Var r end.

Definition sortfn_of (c : csort) : sort_fn :=
  fun a => match lookup_c a c with Some s => s | None => k_Any end.

Definition rkfn_of (c : crkind) : rkind_fn :=
  fun r => match lookup_c r c with
           | Some (s, ls) => RK s (fun l => existsb (Nat.eqb l) ls)
           | None => rk_any
           end.

(* The checks on an instantiation of [s] by [cs] and [cr]: the maps move only
   quantified variables, each image has its variable's sort or row kind and is
   locally closed. *)
Definition vinst (D : denv) (s : scheme) (cs : csub) (cr : crsub) : Prop :=
  (forall p, In p cs -> fst p `in` s_tq s) /\
  (forall p, In p cr -> fst p `in` s_rq s) /\
  (forall a, a `in` s_tq s -> sat D (s_sk s a) (tsub_of cs a)) /\
  (forall r, r `in` s_rq s -> rkok D (s_rk s r) (rsub_of cr r)) /\
  Forall (fun p => lct 0 (snd p)) cs /\
  Forall (fun p => lcr 0 (snd p)) cr.

Lemma vinst_inst : forall D s cs cr,
  vinst D s cs cr -> inst D (ap_typ (tsub_of cs) (rsub_of cr) (s_body s)) s.
Proof.
  intros D s cs cr (Hc1 & Hc2 & Hs & Hr & Hl1 & Hl2).
  exists (tsub_of cs), (rsub_of cr).
  refine (conj _ (conj _ (conj eq_refl (conj Hs (conj Hr (conj _ _)))))).
  - intros a Ha. unfold tsub_of.
    destruct (lookup_c a cs) as [T|] eqn:E; [ | reflexivity ].
    exfalso. apply Ha. apply (Hc1 (a, T)); [ apply lookup_c_in; exact E ].
  - intros r Hr'. unfold rsub_of.
    destruct (lookup_c r cr) as [R|] eqn:E; [ | reflexivity ].
    exfalso. apply Hr'. apply (Hc2 (r, R)); [ apply lookup_c_in; exact E ].
  - intros a. unfold tsub_of. destruct (lookup_c a cs) as [T|] eqn:E.
    + apply lookup_c_in in E. rewrite Forall_forall in Hl1. exact (Hl1 _ E).
    + exact I.
  - intros r. unfold rsub_of. destruct (lookup_c r cr) as [R|] eqn:E.
    + apply lookup_c_in in E. rewrite Forall_forall in Hl2. exact (Hl2 _ E).
    + exact I.
Qed.

(* ------------------------------------------------------------------ *)
(* The relation                                                         *)
(* ------------------------------------------------------------------ *)

(* The environment a generalizing binding is checked in: the quantified
   variables [Vt] and [Vr] at the sorts [ks] and kinds [rks]. *)
Definition gen_env (D : denv) (Vt Vr : atoms) (ks : csort) (rks : crkind) : denv :=
  extr (ext D Vt (sortfn_of ks)) Vr (rkfn_of rks).

Inductive vtyping : denv -> ctx -> exp -> typ -> Prop :=
 | V_Var : forall D G x s cs cr,
     uniq G -> binds x s G -> vinst D s cs cr ->
     vtyping D G (e_fvar_f x) (ap_typ (tsub_of cs) (rsub_of cr) (s_body s))
 | V_Num : forall D G n T, uniq G -> sat D k_Literal T -> vtyping D G (e_num n) T
 | V_Dec : forall D G d, uniq G -> vtyping D G (e_dec d) typ_Float
 | V_True : forall D G, uniq G -> vtyping D G e_true typ_Bool
 | V_False : forall D G, uniq G -> vtyping D G e_false typ_Bool
 | V_Abs : forall D G e T1 T2 x,
     x `notin` dom G `union` fv_exp e ->
     vtyping D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T2 ->
     vtyping D G (e_abs e) (typ_Arrow T1 T2)
 | V_App : forall D G e1 e2 T1 T2,
     vtyping D G e1 (typ_Arrow T1 T2) -> vtyping D G e2 T1 ->
     vtyping D G (e_app e1 e2) T2
 | V_Let : forall D G e1 e2 T1 T2 Tm Vt Vr ks rks x,
     is_gen_value e1 = true ->
     Vt [=] AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G)) ->
     Vr [=] AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G)) ->
     lit_pinned e1 Vt (sortfn_of ks) ->
     vtyping (gen_env D Vt Vr ks rks) G e1 T1 ->
     x `notin` dom G `union` fv_exp e2 ->
     vtyping D ((x ~ gen (pin_ctx Tm G) T1 (sortfn_of ks) (rkfn_of rks)) ++ G)
       (open_exp_wrt_exp e2 (e_fvar_f x)) T2 ->
     vtyping D G (e_let e1 e2) T2
 | V_LetMono : forall D G e1 e2 T1 T2 x,
     vtyping D G e1 T1 ->
     x `notin` dom G `union` fv_exp e2 ->
     vtyping D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2 ->
     vtyping D G (e_let e1 e2) T2
 | V_Letrec : forall D G fs e2 R T Vt Vr ks rks p q,
     fn_group fs ->
     Vt [=] AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G) ->
     Vr [=] AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G) ->
     p `notin` dom G `union` fv_fields fs ->
     vfield_typing (gen_env D Vt Vr ks rks) ((p ~ sch_mono (typ_Record R)) ++ G)
       (open_fields_wrt_exp fs (e_fvar_f p)) R ->
     q `notin` dom G `union` fv_exp e2 ->
     vtyping D ((q ~ gen G (typ_Record R) (sortfn_of ks) (rkfn_of rks)) ++ G)
       (open_exp_wrt_exp e2 (e_fvar_f q)) T ->
     vtyping D G (e_letrec fs e2) T
 | V_Record : forall D G fs R,
     vfield_typing D G fs R -> no_meth fs = true -> NoDup (fs_labels fs) ->
     vtyping D G (e_rec fs) (typ_Record R)
 | V_Obj : forall D G fs R Rt,
     vfield_typing D G fs R -> meths_shared (row_tail_with R Rt) fs R -> NoDup (fs_labels fs) ->
     vtyping D G (e_rec fs) (typ_Record R)
 | V_Proj : forall D G e l T R,
     vtyping D G e (typ_Record (row_Ext l T R)) -> vtyping D G (e_proj e l) T
 | V_Conv : forall D G e T T' V,
     vtyping D G e T -> checked D V -> agree D V T T' -> vtyping D G e T'
 | V_Unit : forall D G, uniq G -> vtyping D G e_unit typ_Unit
 | V_Str : forall D G q, uniq G -> vtyping D G (e_str q) typ_String
 | V_If : forall D G e1 e2 e3 T,
     vtyping D G e1 typ_Bool -> vtyping D G e2 T -> vtyping D G e3 T ->
     vtyping D G (e_ite e1 e2 e3) T
 | V_ToFloat : forall D G e A,
     vtyping D G e A -> sat D k_Literal A -> vtyping D G (e_tofloat e) typ_Float
 | V_Bin : forall D G e1 o e2 A B R,
     vtyping D G e1 A -> vtyping D G e2 B -> bin_sig D o A B R ->
     vtyping D G (e_bin e1 o e2) R
 | V_Spread : forall D G e1 l e2 P T R,
     vtyping D G e1 (typ_Record (row_Maybe l P T R)) -> vtyping D G e2 T ->
     vtyping D G (e_spread e1 l e2) (typ_Record (row_Ext l T R))
 | V_SpreadL : forall D G e1 l e2 T R,
     vtyping D G e1 (typ_Record R) -> rlacksD D l R = true -> vtyping D G e2 T ->
     vtyping D G (e_spread e1 l e2) (typ_Record (row_Ext l T R))
 | V_Restrict : forall D G e l R0 T R,
     vtyping D G e (typ_Record R0) -> rm l R0 T R ->
     vtyping D G (e_restrict e l) (typ_Record R)
 | V_Con : forall D G w tg e Ts,
     tg < length (gtags w) ->
     vtyping D G e (tag_payload w Ts tg) ->
     vtyping D G (e_con w tg e) (typ_Grp w (spine Ts))
 | V_Match : forall D G w Ts e ars T,
     vtyping D G e (typ_Grp w (spine Ts)) ->
     arms_wf w ars ->
     varms D G w Ts T ars ->
     vtyping D G (e_match w e ars) T
with vfield_typing : denv -> ctx -> fields -> row -> Prop :=
 | VF_nil_vtyping : forall D G, uniq G -> vfield_typing D G fs_nil row_Empty
 | VF_cons_vtyping : forall D G l e T fs R,
     vtyping D G e T -> vfield_typing D G fs R ->
     vfield_typing D G (fs_cons l e fs) (row_Ext l T R)
 | VF_meth_vtyping : forall D G l e T fs R,
     vtyping D G e T -> vfield_typing D G fs R ->
     vfield_typing D G (fs_meth l e fs) (row_Ext l T R)
(* The arms of a match, each payload binder opened at its own atom. *)
with varms : denv -> ctx -> gdecl -> list typ -> typ -> arms -> Prop :=
 | VA_nil_vtyping : forall D G w Ts T, varms D G w Ts T arms_nil
 | VA_else_vtyping : forall D G w Ts T e,
     vtyping D G e T -> varms D G w Ts T (arms_else e)
 | VA_cons_vtyping : forall D G w Ts T tg e ars x,
     x `notin` dom G `union` fv_exp e ->
     vtyping D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T ->
     varms D G w Ts T ars ->
     varms D G w Ts T (arms_cons tg e ars).

#[export] Hint Constructors vtyping vfield_typing varms : core.

Scheme vtyping_ind' := Induction for vtyping Sort Prop
  with vfield_typing_ind' := Induction for vfield_typing Sort Prop
  with varms_ind' := Induction for varms Sort Prop.
Combined Scheme vtyping_mutind from vtyping_ind', vfield_typing_ind', varms_ind'.

(* ------------------------------------------------------------------ *)
(* Soundness                                                            *)
(* ------------------------------------------------------------------ *)

(* The derivation at the one atom the certificate names gives the derivation
   at every fresh atom, which is what the cofinite rules ask for. *)
Lemma open_all_fresh : forall D G x sc e T,
  typing_eq D ((x ~ sc) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T ->
  x `notin` dom G `union` fv_exp e ->
  forall y, y `notin` dom G `union` fv_exp e `union` {{x}} ->
  typing_eq D ((y ~ sc) ++ G) (open_exp_wrt_exp e (e_fvar_f y)) T.
Proof.
  intros D G x sc e T H Hx y Hy.
  apply (typing_rename_var_q D G x y sc e T H); fsetdec.
Qed.

Lemma open_fields_all_fresh : forall D G x sc fs R,
  field_typing_eq D ((x ~ sc) ++ G) (open_fields_wrt_exp fs (e_fvar_f x)) R ->
  x `notin` dom G `union` fv_fields fs ->
  forall y, y `notin` dom G `union` fv_fields fs `union` {{x}} ->
  field_typing_eq D ((y ~ sc) ++ G) (open_fields_wrt_exp fs (e_fvar_f y)) R.
Proof.
  intros D G x sc fs R H Hx y Hy.
  pose proof (proj2 (typing_rename_var_mut_q x y sc G) _ _ _ _ H nil eq_refl) as H'.
  simpl in H'. rewrite (subst_intro_fields fs x (e_fvar_f y)) by fsetdec.
  apply H'. simpl. fsetdec.
Qed.

Lemma gen_env_denv_eq : forall D Vt Vr ks rks V V',
  V [=] Vt -> V' [=] Vr -> denv_eq (gen_env D Vt Vr ks rks) (extr (ext D V (sortfn_of ks)) V' (rkfn_of rks)).
Proof.
  intros D Vt Vr ks rks V V' H1 H2. unfold gen_env.
  apply denv_eq_trans with (D2 := extr (ext D V (sortfn_of ks)) Vr (rkfn_of rks)).
  - apply extr_pw. apply ext_set_eq_d. symmetry. exact H1.
  - apply extr_set_eq. rewrite H2. reflexivity.
Qed.

Theorem vtyping_sound_mut :
  (forall D G e T, vtyping D G e T -> typing_eq D G e T) /\
  (forall D G fs R, vfield_typing D G fs R -> field_typing_eq D G fs R) /\
  (forall D G w Ts T ars, varms D G w Ts T ars ->
     exists (L : vars),
       (forall tg body, arms_find tg ars = Some body ->
          forall x, x `notin` L ->
            typing_eq D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) (open_exp_wrt_exp body (e_fvar_f x)) T) /\
       (forall e0, arms_default ars = Some e0 -> typing_eq D G e0 T)).
Proof.
  apply vtyping_mutind.
  - (* V_Var *)
    intros D G x s cs cr Hu Hb Hv. eapply TQ_Var; [ exact Hu | exact Hb | apply vinst_inst; exact Hv ].
  - intros; eapply TQ_Num; eauto.
  - intros; apply TQ_Dec; auto.
  - intros; apply TQ_True; auto.
  - intros; apply TQ_False; auto.
  - (* V_Abs *)
    intros D G e T1 T2 x Hx _ IH.
    apply TQ_Abs with (L := dom G `union` fv_exp e `union` {{x}}).
    intros y Hy. eapply open_all_fresh; eauto.
  - intros; eapply TQ_App; eauto.
  - (* V_Let *)
    intros D G e1 e2 T1 T2 Tm Vt Vr ks rks x Hgv Ht Hr Hlp _ IH1 Hx _ IH2.
    apply TQ_Let with (L := dom G `union` fv_exp e2 `union` {{x}}) (T1 := T1)
      (k := sortfn_of ks) (rk := rkfn_of rks) (Tm := Tm).
    + exact Hgv.
    + intros Hc a Ha. apply (Hlp Hc a). rewrite Ht. exact Ha.
    + eapply typing_pw_q; [ exact IH1 | ].
      apply gen_env_denv_eq; [ symmetry; exact Ht | symmetry; exact Hr ].
    + intros y Hy. eapply open_all_fresh; eauto.
  - (* V_LetMono *)
    intros D G e1 e2 T1 T2 x _ IH1 Hx _ IH2.
    apply TQ_LetMono with (L := dom G `union` fv_exp e2 `union` {{x}}) (T1 := T1); [ exact IH1 | ].
    intros y Hy. eapply open_all_fresh; eauto.
  - (* V_Letrec *)
    intros D G fs e2 R T Vt Vr ks rks p q Hfg Ht Hr Hp _ IHf Hq _ IH2.
    apply TQ_Letrec with (L := dom G `union` fv_fields fs `union` fv_exp e2 `union` {{p}} `union` {{q}})
      (R := R) (k := sortfn_of ks) (rk := rkfn_of rks).
    + exact Hfg.
    + intros y Hy.
      eapply field_typing_eq_pw.
      * eapply open_fields_all_fresh; [ exact IHf | exact Hp | fsetdec ].
      * apply gen_env_denv_eq; [ symmetry; exact Ht | symmetry; exact Hr ].
    + intros y Hy. eapply open_all_fresh; [ exact IH2 | exact Hq | fsetdec ].
  - intros D G fs R _ IH Hnm Hd. apply TQ_Record; assumption.
  - intros D G fs R Rt _ IH Hms Hd. eapply TQ_Obj; eassumption.
  - intros; eapply TQ_Proj; eauto.
  - (* V_Conv *)
    intros D G e T T' V _ IH Hc Ha. eapply TQ_Conv; [ exact IH | ].
    exact (checked_sound D V Hc T T' Ha).
  - intros; apply TQ_Unit; auto.
  - intros; apply TQ_Str; auto.
  - intros; apply TQ_If; auto.
  - intros; eapply TQ_ToFloat; eauto.
  - intros; eapply TQ_Bin; eauto.
  - intros; eapply TQ_Spread; eauto.
  - intros; eapply TQ_SpreadL; eauto.
  - intros; eapply TQ_Restrict; eauto.
  - intros; eapply TQ_Con; eauto.
  - (* V_Match *)
    intros D G w Ts e ars T _ IHe Hwf _ (L & Hr & Hd).
    eapply TQ_Match with (L := L); eauto.
  - intros; apply FQ_nil_typing_eq; auto.
  - intros; eapply FQ_cons_typing_eq; eauto.
  - intros; eapply FQ_meth; eauto.
  - (* VA_nil_vtyping *)
    intros D G w Ts T. exists {}. split; intros; discriminate.
  - (* VA_else_vtyping *)
    intros D G w Ts T e _ IH. exists {}. split.
    + intros tg body H. discriminate H.
    + intros e0 H. inversion H; subst. exact IH.
  - (* VA_cons_vtyping *)
    intros D G w Ts T tg e ars x Hx _ IH _ (L & Hr & Hd).
    exists (L `union` dom G `union` fv_exp e `union` {{x}}). split.
    + intros tg0 body Hf y Hy. cbn [arms_find] in Hf.
      destruct (Nat.eqb tg0 tg) eqn:E.
      * apply Nat.eqb_eq in E; subst tg0. inversion Hf; subst. eapply open_all_fresh; [ exact IH | exact Hx | fsetdec ].
      * apply Hr; [ exact Hf | fsetdec ].
    + intros e0 H. cbn [arms_default] in H. apply Hd. exact H.
Qed.

Theorem vtyping_sound : forall D G e T, vtyping D G e T -> typing_eq D G e T.
Proof. exact (proj1 vtyping_sound_mut). Qed.

Theorem vfield_typing_sound : forall D G fs R, vfield_typing D G fs R -> field_typing_eq D G fs R.
Proof. exact (proj1 (proj2 vtyping_sound_mut)). Qed.
