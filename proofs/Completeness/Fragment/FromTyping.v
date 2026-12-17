(* Completeness of algorithm W, stage 7.9i: the conversion from [typing]
   (docs/archive/phase7-proof-plan.md).

   [qtyping] is the fragment of [typing] that [ctypingQ] (Completeness/Fragment/Induction.v)
   covers, written in [typing]'s own premises.  [qtyping_typing] shows each of its
   derivations is one of [typing].  Completeness/Fragment/AnyHeadline.v converts it, through
   [atyping], to [ctypingQ] and proves [infer_complete_typing_records], the
   closed headline.  Every limit of the
   fragment is a named premise of one rule of the class, so a derivation that
   steps outside it is not in the class:

   - types in the fragment ([PQ]: even atoms, no absent entry, no recursive
     type): the types a rule invents are premises of [QT_Num], [QT_Abs],
     [QT_App], [QT_ToFloat], [QT_Bin], [QT_Proj], [QT_Restrict], [QT_Con],
     [QT_Match] and [QT_Let], and a variable's instance ([instQ]) has them for
     its images;
   - no [Bool] presence: a variable's instance sends each presence atom to
     [Unit] ([PresI], in [instQ]);
   - the conversion rule is [teq]: [QT_Conv] does not move a type by the
     sort-aware [teqD], whose steps erase an absent entry;
   - a [let] of a value is a [QT_Let], never a [QT_LetMono] ([LetMono] holds the
     non-values), so that the bound variable's scheme is the one [ctypingQ]
     reads; a [QT_Let] may generalize (Completeness/Fragment/AnyLet.v renames it to the
     avoid-sets [ctypingQ] reads);
   - no spread, no [fold] or [unfold]: the class has no rule for them;
   - an object literal (a method field) is [QT_Obj], with each method's type [teq] to a function
     from the shared receiver, not [unroll_eq] ([meths_flat], Completeness/Fragment/ObjectLiteral.v).  The receiver
     holds the method's own entry, so that equality has no solution without a recursive type
     (the class asks for none): [meths_flat_no_meth] shows such a literal has no method field;
   - a restriction reads the entry at the head of the row ([QT_Restrict]), and
     the rest of the row is in the fragment and lacks the label.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.Recursion.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.Induction.
Require Import Goat.Completeness.Fragment.PolyCore.
Require Import Goat.Completeness.Fragment.ObjectLiteral.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- the class ---- *)

Inductive qtyping : denv -> ctx -> exp -> typ -> Prop :=
  | QT_Var : forall D G x s T, uniq G -> binds x s G -> instQ PQ D T s -> qtyping D G (e_fvar_f x) T
  | QT_Num : forall D G n T, uniq G -> sat D k_Literal T -> PQ T -> qtyping D G (e_num n) T
  | QT_Dec : forall D G d, uniq G -> qtyping D G (e_dec d) typ_Float
  | QT_True : forall D G, uniq G -> qtyping D G e_true typ_Bool
  | QT_False : forall D G, uniq G -> qtyping D G e_false typ_Bool
  | QT_Unit : forall D G, uniq G -> qtyping D G e_unit typ_Unit
  | QT_Str : forall D G q, uniq G -> qtyping D G (e_str q) typ_String
  | QT_Abs : forall D G e T1 T2, PQ T1 ->
      (forall x, x `notin` dom G `union` fv_exp e ->
         qtyping D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
      qtyping D G (e_abs e) (typ_Arrow T1 T2)
  | QT_App : forall D G e1 e2 T1 T2, PQ T2 ->
      qtyping D G e1 (typ_Arrow T1 T2) -> qtyping D G e2 T1 -> qtyping D G (e_app e1 e2) T2
  | QT_If : forall D G e1 e2 e3 T,
      qtyping D G e1 typ_Bool -> qtyping D G e2 T -> qtyping D G e3 T -> qtyping D G (e_ite e1 e2 e3) T
  | QT_ToFloat : forall D G e A, sat D k_Literal A -> PQ A ->
      qtyping D G e A -> qtyping D G (e_tofloat e) typ_Float
  | QT_Bin : forall D G e1 o e2 A B R, bin_sig D o A B R -> PQ A ->
      qtyping D G e1 A -> qtyping D G e2 B -> qtyping D G (e_bin e1 o e2) R
  | QT_LetMono : forall D G e1 e2 T1 T2, is_gen_value e1 = false ->
      qtyping D G e1 T1 ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         qtyping D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      qtyping D G (e_let e1 e2) T2
  | QT_Let : forall D G e1 e2 T1 T2 (k : sort_fn) (rk : rkind_fn) (Tm : typ),
      is_gen_value e1 = true -> PQ T1 ->
      lit_pinned e1 (LVt G Tm T1) k ->
      qtyping (LEnv D G Tm T1 k rk) G e1 T1 ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         qtyping D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      qtyping D G (e_let e1 e2) T2
  | QT_Letrec : forall D G fs e2 R T (k : sort_fn) (rk : rkind_fn),
      is_fn_group fs = true -> PQ (typ_Record R) ->
      (forall p, p `notin` dom G `union` fv_fields fs ->
         qftyping (LEnv D G typ_Unit (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G)
                  (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         qtyping D ((x ~ gen (pin_ctx typ_Unit G) (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T) ->
      qtyping D G (e_letrec fs e2) T
  | QT_Proj : forall D G e l T R, PQ T -> prf R -> EvR R ->
      qtyping D G e (typ_Record (row_Ext l T R)) -> qtyping D G (e_proj e l) T
  | QT_Restrict : forall D G e l T R, PQ T -> prf R -> EvR R -> rlacksD D l R = true ->
      qtyping D G e (typ_Record (row_Ext l T R)) -> qtyping D G (e_restrict e l) (typ_Record R)
  | QT_Rec : forall D G fs R, no_meth fs = true -> NoDup (fs_labels fs) -> qftyping D G fs R ->
      qtyping D G (e_rec fs) (typ_Record R)
  | QT_Obj : forall D G fs R Rt, meths_flat (row_tail_with R Rt) fs R -> NoDup (fs_labels fs) ->
      qftyping D G (fs_plain fs) R ->
      qtyping D G (e_rec fs) (typ_Record R)
  | QT_Con : forall D G w tg e Ts, tg < length (gtags w) -> length Ts = nparams w ->
      PQ (typ_Grp w (spine Ts)) -> qtyping D G e (tag_payload w Ts tg) ->
      qtyping D G (e_con w tg e) (typ_Grp w (spine Ts))
  | QT_Match : forall D G w Ts e ars T, length Ts = nparams w -> PQ (typ_Grp w (spine Ts)) -> PQ T ->
      arms_wf w ars -> qtyping D G e (typ_Grp w (spine Ts)) -> qarms D G w Ts T ars ->
      qtyping D G (e_match w e ars) T
  | QT_Conv : forall D G e T T', qtyping D G e T -> teq T T' -> qtyping D G e T'
with qftyping : denv -> ctx -> fields -> row -> Prop :=
  | QF_nil : forall D G, uniq G -> qftyping D G fs_nil row_Empty
  | QF_cons : forall D G l e T fs R,
      qtyping D G e T -> qftyping D G fs R -> qftyping D G (fs_cons l e fs) (row_Ext l T R)
with qarms : denv -> ctx -> gdecl -> list typ -> typ -> arms -> Prop :=
  | QA_nil : forall D G w Ts T, qarms D G w Ts T arms_nil
  | QA_else : forall D G w Ts T e, qtyping D G e T -> qarms D G w Ts T (arms_else e)
  | QA_cons : forall D G w Ts T tg e rest,
      (forall x, x `notin` dom G `union` fv_exp e ->
         qtyping D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T) ->
      qarms D G w Ts T rest -> qarms D G w Ts T (arms_cons tg e rest).

Scheme qtyping_ind' := Induction for qtyping Sort Prop
  with qftyping_ind' := Induction for qftyping Sort Prop
  with qarms_ind' := Induction for qarms Sort Prop.
Combined Scheme qtyping_mutind from qtyping_ind', qftyping_ind', qarms_ind'.

(* ---- the class is a restriction of [typing] ---- *)

(* A group that generalizes over the context itself, read through the unit type that pins
   nothing ([LEnv], [gen] over [pin_ctx]): [T_Letrec]. *)
Lemma T_Letrec_unit : forall (L : vars) D G fs e2 R T (k : sort_fn) (rk : rkind_fn),
  fn_group fs ->
  (forall p, p `notin` L ->
     field_typing (LEnv D G typ_Unit (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G)
       (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
  (forall p, p `notin` L ->
     typing D ((p ~ gen (pin_ctx typ_Unit G) (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f p)) T) ->
  typing D G (e_letrec fs e2) T.
Proof.
  intros L D G fs e2 R T k rk Hfg H1 H2.
  apply T_Letrec with (L := L) (R := R) (k := k) (rk := rk); [ exact Hfg | | ].
  - intros p Hp. eapply field_typing_pw; [ apply H1; exact Hp | ].
    unfold LEnv, LVt, LVr.
    apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k)
                 (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx (pin_ctx typ_Unit G))) rk).
    + apply extr_pw. apply ext_set_eq_d. rewrite ftv_pin_ctx. simpl. fsetdec.
    + apply extr_set_eq. rewrite frv_pin_ctx. simpl. fsetdec.
  - intros p Hp. eapply typing_sch_equiv_ctx; [ apply H2; exact Hp | ].
    apply ctx_equiv_cons; [ | apply ctx_equiv_refl ].
    unfold sch_equiv, gen. cbn [s_tq s_rq s_body s_sk s_rk].
    rewrite ftv_pin_ctx, frv_pin_ctx. simpl.
    split; [ | split; [ | split; [ reflexivity | split; intros; reflexivity ] ] ]; fsetdec.
Qed.

Lemma instQ_inst : forall Pt D T s, instQ Pt D T s -> inst D T s.
Proof.
  intros Pt D T s (st & sr & (t1 & t2 & t3 & t4 & t5 & t6 & _) & _). exists st, sr.
  exact (conj t1 (conj t2 (conj t3 (conj t4 (conj t5 t6))))).
Qed.

Theorem qtyping_typing_mut :
  (forall D G e T, qtyping D G e T -> typing D G e T) /\
  (forall D G fs R, qftyping D G fs R -> field_typing D G fs R) /\
  (forall D G w Ts T ars, qarms D G w Ts T ars ->
     arms_typ (dom G `union` fv_arms ars) D G w Ts ars T).
Proof.
  apply (qtyping_mutind (fun D G e T _ => typing D G e T) (fun D G fs R _ => field_typing D G fs R)
           (fun D G w Ts T ars _ => arms_typ (dom G `union` fv_arms ars) D G w Ts ars T)).
  - intros D G x s T Hu Hb Hi. exact (T_Var D G x s T Hu Hb (instQ_inst _ _ _ _ Hi)).
  - intros D G n T Hu Hs _. exact (T_Num D G n T Hu Hs).
  - intros D G d Hu. exact (T_Dec D G d Hu).
  - intros D G Hu. exact (T_True D G Hu).
  - intros D G Hu. exact (T_False D G Hu).
  - intros D G Hu. exact (T_Unit D G Hu).
  - intros D G q Hu. exact (T_Str D G q Hu).
  - intros D G e T1 T2 _ _ IH. exact (T_Abs (dom G `union` fv_exp e) D G e T1 T2 IH).
  - intros D G e1 e2 T1 T2 _ _ IH1 _ IH2. exact (T_App D G e1 e2 T1 T2 IH1 IH2).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3. exact (T_If D G e1 e2 e3 T IH1 IH2 IH3).
  - intros D G e A Hs _ _ IH. exact (T_ToFloat D G e A IH Hs).
  - intros D G e1 o e2 A B R Hs _ _ IH1 _ IH2. exact (T_Bin D G e1 o e2 A B R IH1 IH2 Hs).
  - intros D G e1 e2 T1 T2 _ _ IH1 _ IH2. exact (T_LetMono (dom G `union` fv_exp e2) D G e1 e2 T1 T2 IH1 IH2).
  - intros D G e1 e2 T1 T2 k rk Tm Hg _ Hl _ IH1 _ IH2.
    exact (T_Let (dom G `union` fv_exp e2) D G e1 e2 T1 T2 k rk Tm Hg Hl IH1 IH2).
  - intros D G fs e2 R T k rk Hfg _ _ IHf _ IHb.
    exact (T_Letrec_unit (dom G `union` fv_fields fs `union` fv_exp e2) D G fs e2 R T k rk (is_fn_group_sound _ Hfg)
             (fun p Hp => IHf p ltac:(fsetdec)) (fun p Hp => IHb p ltac:(fsetdec))).
  - intros D G e l T R _ _ _ _ IH. exact (T_Proj D G e l T R IH).
  - intros D G e l T R _ _ _ _ _ IH.
    refine (T_Restrict D G e l (row_Ext l T R) T R IH _).
    unfold rm. simpl. rewrite Nat.eqb_refl. reflexivity.
  - intros D G fs R Hn Hd _ IH. exact (T_Record D G fs R IH Hn Hd).
  - intros D G fs R Rt Hm Hd _ IH.
    exact (T_Obj D G fs R Rt (field_typing_unplain D G fs R IH) (meths_flat_shared _ _ _ Hm) Hd).
  - intros D G w tg e Ts Htg _ _ _ IH. exact (T_Con D G w tg e Ts Htg IH).
  - intros D G w Ts e ars T _ _ _ Hwf _ IH _ IHA.
    destruct IHA as [Hf Hd].
    exact (T_Match (dom G `union` fv_arms ars) D G w Ts e ars T IH Hwf Hf Hd).
  - intros D G e T T' _ IH Ht. exact (T_ConvD D G e T T' IH (teq_teqD D T T' Ht)).
  - intros D G Hu. exact (FT_nil D G Hu).
  - intros D G l e T fs R _ IH1 _ IH2. exact (FT_cons D G l e T fs R IH1 IH2).
  - intros D G w Ts T. exact (arms_typ_nil _ D G w Ts T).
  - intros D G w Ts T e _ IH. exact (arms_typ_else _ D G w Ts e T IH).
  - intros D G w Ts T tg e rest Hb IHb _ IHr.
    apply arms_typ_cons.
    + intros y Hy. apply IHb. simpl in Hy. fsetdec.
    + eapply arms_typ_L; [ | exact IHr ]. simpl. fsetdec.
Qed.

Theorem qtyping_typing : forall D G e T, qtyping D G e T -> typing D G e T.
Proof. exact (proj1 qtyping_typing_mut). Qed.

(* ---- the conversion to [ctypingQ] ---- *)

Lemma nodup_b_complete : forall l, NoDup l -> nodup_b l = true.
Proof.
  induction l as [|a l IH]; intros H; [ reflexivity | ]. simpl.
  inversion H; subst. rewrite (IH H3).
  assert (Hn : existsb (Nat.eqb a) l = false).
  { destruct (existsb (Nat.eqb a) l) eqn:E; [ | reflexivity ].
    apply existsb_exists in E. destruct E as (y & Hy & Hq). apply Nat.eqb_eq in Hq. subst. contradiction. }
  rewrite Hn. reflexivity.
Qed.

Lemma arms_wf_b_complete : forall w ars, arms_wf w ars -> arms_wf_b w ars = true.
Proof.
  intros w ars (H1 & H2 & H3). unfold arms_wf_b. rewrite !Bool.andb_true_iff.
  refine (conj (conj (nodup_b_complete _ H1) _) _).
  - apply forallb_forall. intros tg Hin. apply Nat.ltb_lt. exact (H2 tg Hin).
  - destruct (arms_default ars) as [e|]; [ reflexivity | ].
    apply forallb_forall. intros tg Hin. apply in_seq in Hin.
    apply existsb_exists. exists tg. split; [ | apply Nat.eqb_refl ].
    destruct H3 as [H3|H3]; [ exfalso; apply H3; reflexivity | ]. apply H3. lia.
Qed.

Lemma bin_sig_cases : forall D o A B R, bin_sig D o A B R ->
  (kind o <> k_cmp /\ B = A /\ R = A /\ sat D (generic_sort o) A) \/
  (kind o = k_cmp /\ B = A /\ R = typ_Bool /\ sat D k_Eq A).
Proof.
  intros D o A B R H. inversion H; subst.
  - left. refine (conj _ (conj eq_refl (conj eq_refl _))).
    + rewrite H0. intro Hc. discriminate Hc.
    + unfold generic_sort. rewrite H0. assumption.
  - left. refine (conj _ (conj eq_refl (conj eq_refl _))).
    + simpl. intro Hc. discriminate Hc.
    + unfold generic_sort. simpl. assumption.
  - left. refine (conj _ (conj eq_refl (conj eq_refl _))).
    + rewrite H0. intro Hc. discriminate Hc.
    + unfold generic_sort. rewrite H0. assumption.
  - right. exact (conj H0 (conj eq_refl (conj eq_refl H1))).
Qed.
