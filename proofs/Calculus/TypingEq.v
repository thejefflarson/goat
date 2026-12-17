(* [typing_eq]: the typing relation of the fold-free equi-recursive calculus (ADR
   0045, decision 5, amended 2026-12-16; docs/design/equi-recursive-conversion.md).

   Its rules are those of [typing] (Calculus/Defs.v) except [T_Fold] and [T_Unfold]; the
   conversion rule is over [geq_conv_eq D] (Calculus/ConvEq.v), the equality in which a
   recursive type equals its unrolling and which contains [teqD D].  A term with a
   [fold] or an [unfold] has no derivation, so the runtime boxes that make
   [e_fold f] a stuck application at an arrow type never occur.

   [typing D G e T] gives [typing_eq D G e T] when [e] has no [fold] or [unfold]
   ([typing_typing_eq]).  Type safety of [typing_eq] is in Soundness/TypingEqSound.v.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Equi.
Require Import Goat.Calculus.ConvEq.
Require Import Stdlib.Lists.List.

Inductive typing_eq : denv -> ctx -> exp -> typ -> Prop :=
 | TQ_Var : forall D G x s T,
     uniq G -> binds x s G -> inst D T s -> typing_eq D G (e_fvar_f x) T
 | TQ_Num : forall D G n T, uniq G -> sat D k_Literal T -> typing_eq D G (e_num n) T
 | TQ_Dec : forall D G d, uniq G -> typing_eq D G (e_dec d) typ_Float
 | TQ_True : forall D G, uniq G -> typing_eq D G e_true typ_Bool
 | TQ_False : forall D G, uniq G -> typing_eq D G e_false typ_Bool
 | TQ_Abs : forall (L : vars) D G e T1 T2,
     (forall x, x `notin` L ->
        typing_eq D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
     typing_eq D G (e_abs e) (typ_Arrow T1 T2)
 | TQ_App : forall D G e1 e2 T1 T2,
     typing_eq D G e1 (typ_Arrow T1 T2) ->
     typing_eq D G e2 T1 ->
     typing_eq D G (e_app e1 e2) T2
 | TQ_Let : forall (L : vars) D G e1 e2 T1 T2 (k : sort_fn) (rk : rkind_fn) (Tm : typ),
     is_gen_value e1 = true ->
     lit_pinned e1 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k ->
     typing_eq (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
                  (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk) G e1 T1 ->
     (forall x, x `notin` L ->
        typing_eq D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
     typing_eq D G (e_let e1 e2) T2
 | TQ_LetMono : forall (L : vars) D G e1 e2 T1 T2,
     typing_eq D G e1 T1 ->
     (forall x, x `notin` L ->
        typing_eq D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
     typing_eq D G (e_let e1 e2) T2
 | TQ_Letrec : forall (L : vars) D G fs e2 R T (k : sort_fn) (rk : rkind_fn),
     fn_group fs ->
     (forall p, p `notin` L ->
        field_typing_eq (extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k)
                           (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk)
          ((p ~ sch_mono (typ_Record R)) ++ G)
          (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
     (forall p, p `notin` L ->
        typing_eq D ((p ~ gen G (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f p)) T) ->
     typing_eq D G (e_letrec fs e2) T
 | TQ_Record : forall D G fs R,
     field_typing_eq D G fs R -> no_meth fs = true -> NoDup (fs_labels fs) ->
     typing_eq D G (e_rec fs) (typ_Record R)
 | TQ_Obj : forall D G fs R Rt,
     field_typing_eq D G fs R -> meths_shared (row_tail_with R Rt) fs R -> NoDup (fs_labels fs) ->
     typing_eq D G (e_rec fs) (typ_Record R)
 | TQ_Proj : forall D G e l T R,
     typing_eq D G e (typ_Record (row_Ext l T R)) -> typing_eq D G (e_proj e l) T
 | TQ_Conv : forall D G e T T',
     typing_eq D G e T -> geq_conv_eq D T T' -> typing_eq D G e T'
 | TQ_Unit : forall D G, uniq G -> typing_eq D G e_unit typ_Unit
 | TQ_Str : forall D G q, uniq G -> typing_eq D G (e_str q) typ_String
 | TQ_If : forall D G e1 e2 e3 T,
     typing_eq D G e1 typ_Bool -> typing_eq D G e2 T -> typing_eq D G e3 T ->
     typing_eq D G (e_ite e1 e2 e3) T
 | TQ_ToFloat : forall D G e A,
     typing_eq D G e A -> sat D k_Literal A -> typing_eq D G (e_tofloat e) typ_Float
 | TQ_Bin : forall D G e1 o e2 A B R,
     typing_eq D G e1 A -> typing_eq D G e2 B -> bin_sig D o A B R ->
     typing_eq D G (e_bin e1 o e2) R
 | TQ_Spread : forall D G e1 l e2 P T R,
     typing_eq D G e1 (typ_Record (row_Maybe l P T R)) ->
     typing_eq D G e2 T ->
     typing_eq D G (e_spread e1 l e2) (typ_Record (row_Ext l T R))
 | TQ_SpreadL : forall D G e1 l e2 T R,
     typing_eq D G e1 (typ_Record R) -> rlacksD D l R = true ->
     typing_eq D G e2 T ->
     typing_eq D G (e_spread e1 l e2) (typ_Record (row_Ext l T R))
 | TQ_Restrict : forall D G e l R0 T R,
     typing_eq D G e (typ_Record R0) -> rm l R0 T R ->
     typing_eq D G (e_restrict e l) (typ_Record R)
 | TQ_Con : forall D G w tg e Ts,
     tg < length (gtags w) ->
     typing_eq D G e (tag_payload w Ts tg) ->
     typing_eq D G (e_con w tg e) (typ_Grp w (spine Ts))
 | TQ_Match : forall (L : vars) D G w Ts e ars T,
     typing_eq D G e (typ_Grp w (spine Ts)) ->
     arms_wf w ars ->
     (forall tg body, arms_find tg ars = Some body ->
        forall x, x `notin` L ->
          typing_eq D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G)
            (open_exp_wrt_exp body (e_fvar_f x)) T) ->
     (forall e0, arms_default ars = Some e0 -> typing_eq D G e0 T) ->
     typing_eq D G (e_match w e ars) T
with field_typing_eq : denv -> ctx -> fields -> row -> Prop :=
 | FQ_nil_typing_eq : forall D G, uniq G -> field_typing_eq D G fs_nil row_Empty
 | FQ_cons_typing_eq : forall D G l e T fs R,
     typing_eq D G e T -> field_typing_eq D G fs R ->
     field_typing_eq D G (fs_cons l e fs) (row_Ext l T R)
 | FQ_meth : forall D G l e T fs R,
     typing_eq D G e T -> field_typing_eq D G fs R ->
     field_typing_eq D G (fs_meth l e fs) (row_Ext l T R).


#[export] Hint Constructors typing_eq field_typing_eq : core.

Scheme typing_eq_mut := Induction for typing_eq Sort Prop
with   field_typing_eq_mut := Induction for field_typing_eq Sort Prop.
Combined Scheme typing_eq_field_mutind from typing_eq_mut, field_typing_eq_mut.

(* ================================================================== *)
(* Conversion rules                                                      *)
(* ================================================================== *)

Lemma TQ_ConvD : forall D G e T T',
  typing_eq D G e T -> teqD D T T' -> typing_eq D G e T'.
Proof. intros. eapply TQ_Conv; [ eassumption | apply geq_teqD; assumption ]. Qed.

Lemma TQ_Conv_teq : forall D G e T T',
  typing_eq D G e T -> teq T T' -> typing_eq D G e T'.
Proof. intros. eapply TQ_ConvD; [ eassumption | apply teq_teqD; assumption ]. Qed.

Lemma TQ_Unfold_conv : forall D G e B,
  typing_eq D G e (typ_Mu B) -> typing_eq D G e (open_typ 0 (typ_Mu B) B).
Proof. intros. eapply TQ_Conv; [ eassumption | apply geq_unfold ]. Qed.

Lemma TQ_Fold_conv : forall D G e B,
  typing_eq D G e (open_typ 0 (typ_Mu B) B) -> typing_eq D G e (typ_Mu B).
Proof. intros. eapply TQ_Conv; [ eassumption | apply geq_fold ]. Qed.

#[export] Hint Resolve TQ_Conv_teq : core.

(* ================================================================== *)
(* Fold-free terms                                                       *)
(* ================================================================== *)

Fixpoint fold_free (e : exp) {struct e} : Prop :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => True
  | e_abs e => fold_free e
  | e_app a b => fold_free a /\ fold_free b
  | e_let a b => fold_free a /\ fold_free b
  | e_letrec fs e2 => fold_free_f fs /\ fold_free e2
  | e_rec fs => fold_free_f fs
  | e_proj e _ => fold_free e
  | e_ite a b c => fold_free a /\ fold_free b /\ fold_free c
  | e_bin a _ b => fold_free a /\ fold_free b
  | e_tofloat a => fold_free a
  | e_con _ _ a => fold_free a
  | e_match _ a ars => fold_free a /\ fold_free_a ars
  | e_spread a _ b => fold_free a /\ fold_free b
  | e_restrict a _ => fold_free a
  | e_fold _ => False
  | e_unfold _ => False
  end
with fold_free_f (fs : fields) {struct fs} : Prop :=
  match fs with
  | fs_nil => True
  | fs_cons _ e fs' => fold_free e /\ fold_free_f fs'
  | fs_meth _ e fs' => fold_free e /\ fold_free_f fs'
  end
with fold_free_a (ars : arms) {struct ars} : Prop :=
  match ars with
  | arms_nil => True
  | arms_else e => fold_free e
  | arms_cons _ e ars' => fold_free e /\ fold_free_a ars'
  end.

Lemma fold_free_open_mut :
  (forall e k u, fold_free u -> fold_free e -> fold_free (open_exp_wrt_exp_rec k u e)) /\
  (forall fs k u, fold_free u -> fold_free_f fs -> fold_free_f (open_fields_wrt_exp_rec k u fs)) /\
  (forall ars k u, fold_free u -> fold_free_a ars -> fold_free_a (open_arms_wrt_exp_rec k u ars)).
Proof.
  apply exp_fields_mutind; simpl; intros; try tauto;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; tauto);
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto.
Qed.

Lemma fold_free_open : forall e x, fold_free e ->
  fold_free (open_exp_wrt_exp e (e_fvar_f x)).
Proof. intros. apply (proj1 fold_free_open_mut); [ exact I | assumption ]. Qed.

Lemma fold_free_open_fields : forall fs x, fold_free_f fs ->
  fold_free_f (open_fields_wrt_exp fs (e_fvar_f x)).
Proof. intros. apply (proj1 (proj2 fold_free_open_mut)); [ exact I | assumption ]. Qed.

Lemma arms_find_fold_free : forall ars tg b, fold_free_a ars -> arms_find tg ars = Some b -> fold_free b.
Proof.
  induction ars as [|e|tg0 e ars IH]; simpl; intros tg b H Hf; try discriminate.
  destruct (Nat.eqb tg tg0).
  - inversion Hf; subst. exact (proj1 H).
  - eapply IH; [ exact (proj2 H) | exact Hf ].
Qed.

Lemma arms_default_fold_free : forall ars e0, fold_free_a ars -> arms_default ars = Some e0 -> fold_free e0.
Proof.
  induction ars as [|e|tg0 e ars IH]; simpl; intros e0 H Hf; try discriminate.
  - inversion Hf; subst. exact H.
  - eapply IH; [ exact (proj2 H) | exact Hf ].
Qed.

(* ================================================================== *)
(* [typing] gives [typing_eq] on fold-free terms                          *)
(* ================================================================== *)

Lemma typing_typing_eq_mut :
  (forall D G e T, typing D G e T -> fold_free e -> typing_eq D G e T) /\
  (forall D G fs R, field_typing D G fs R -> fold_free_f fs -> field_typing_eq D G fs R).
Proof.
  apply typing_field_mutind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (exfalso; assumption).
  - eapply TQ_Var; eassumption.
  - apply TQ_Num; assumption.
  - apply TQ_Dec; assumption.
  - apply TQ_True; assumption.
  - apply TQ_False; assumption.
  - apply TQ_Abs with (L := L). intros x Hx. apply H; [ exact Hx | apply fold_free_open; assumption ].
  - eapply TQ_App; eauto.
  - eapply TQ_Let with (L := L) (T1 := T1) (k := k) (rk := rk) (Tm := Tm); try assumption.
    + apply H; assumption.
    + intros x Hx. apply H0; [ exact Hx | apply fold_free_open; assumption ].
  - eapply TQ_LetMono with (L := L) (T1 := T1).
    + apply H; assumption.
    + intros x Hx. apply H0; [ exact Hx | apply fold_free_open; assumption ].
  - eapply TQ_Letrec with (L := L) (R := R) (k := k) (rk := rk); try assumption.
    + intros p Hp. apply H; [ exact Hp | apply fold_free_open_fields; assumption ].
    + intros p Hp. apply H0; [ exact Hp | apply fold_free_open; assumption ].
  - eapply TQ_Record; eauto.
  - eapply TQ_Obj; eauto.
  - eapply TQ_Proj; eauto.
  - eapply TQ_ConvD; eauto.
  - apply TQ_Unit; assumption.
  - apply TQ_Str; assumption.
  - eapply TQ_If; eauto.
  - eapply TQ_ToFloat; eauto.
  - eapply TQ_Bin; eauto.
  - eapply TQ_Spread; eauto.
  - eapply TQ_SpreadL; eauto.
  - eapply TQ_Restrict; eauto.
  - eapply TQ_Con; eauto.
  - eapply TQ_Match with (L := L) (w := w) (Ts := Ts); try assumption.
    + auto.
    + intros tg body Hf x Hx. apply H0; [ exact Hf | exact Hx | apply fold_free_open; eapply arms_find_fold_free; eassumption ].
    + intros e0 Hd. apply H1; [ exact Hd | eapply arms_default_fold_free; eassumption ].
  - apply FQ_nil_typing_eq; assumption.
  - eapply FQ_cons_typing_eq; eauto.
  - eapply FQ_meth; eauto.
Qed.

Theorem typing_typing_eq : forall D G e T,
  typing D G e T -> fold_free e -> typing_eq D G e T.
Proof. exact (proj1 typing_typing_eq_mut). Qed.
