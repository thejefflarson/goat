(* Completeness of algorithm W, stage 7.9i: the conversion from [typing]
   (docs/design/phase7-proof-plan.md).

   [qtyping] is the fragment of [typing] that [ctypingQ] (GoatCompleteQ.v)
   covers, written in [typing]'s own premises.  [qtyping_typing] shows each of its
   derivations is one of [typing]; [qtyping_ctypingQ] converts it to [ctypingQ];
   [infer_complete_typing_records] is the closed headline.  Every limit of the
   fragment is a named premise of one rule of the class, so a derivation that
   steps outside it is not in the class:

   - types in the fragment ([PQ]: even atoms, no absent entry, no recursive
     type): the types a rule invents are premises of [QT_Num], [QT_Abs],
     [QT_App], [QT_ToFloat], [QT_Bin], [QT_Proj], [QT_Restrict], [QT_Con],
     [QT_Match] and [QT_Let], and a variable's instance ([instQ]) has them for
     its images;
   - no [Bool] presence: a variable's instance sends each presence atom to
     [Unit] ([PresI], in [instQ]);
   - no arithmetic on a record ([NoRecordArith], issue #720): the operator's
     sort is [Numeric] or [Quot] only at a type that is not a record;
   - the conversion rule is [teq]: [QT_Conv] does not move a type by the
     sort-aware [teqD], whose steps erase an absent entry;
   - a [let] of a value that generalizes nothing ([NoGenLet]): the atoms of the
     binding's type that the context lacks are none, in types and in rows.
     [ctypingQ] reads a generalizing [let] at every avoid-set, which asks for the
     derivation renamed to fresh even atoms; the class does not rename, so it
     stops there.  A [let] of a value whose type is polymorphic is in
     [ptyping]'s class when it is record-free (GoatCompleteQPoly.v);
   - a [let] of a value is a [QT_Let], never a [QT_LetMono] ([LetMono] holds the
     non-values), so that the bound variable's scheme is the one [ctypingQ]
     reads;
   - no spread, no [letrec], no object literal (a method), no [fold] or
     [unfold]: the class has no rule for them;
   - a restriction reads the entry at the head of the row ([QT_Restrict]), and
     the rest of the row is in the fragment and lacks the label.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferW.
Require Import Goat.GoatInferSound.
Require Import Goat.GoatElab.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteLetH.
Require Import Goat.GoatCompleteQ.
Require Import Goat.GoatCompleteQPoly.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- the limits, by name ---- *)

Definition NoRecordArith (o : bop) (A : typ) : Prop :=
  NQ (generic_sort o) -> forall R, A <> typ_Record R.

Definition NoGenLet (G : ctx) (Tm T1 : typ) : Prop :=
  LVt G Tm T1 [=] {} /\ LVr G Tm T1 [=] {}.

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
  | QT_Bin : forall D G e1 o e2 A B R, bin_sig D o A B R -> PQ A -> NoRecordArith o A ->
      qtyping D G e1 A -> qtyping D G e2 B -> qtyping D G (e_bin e1 o e2) R
  | QT_LetMono : forall D G e1 e2 T1 T2, is_gen_value e1 = false ->
      qtyping D G e1 T1 ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         qtyping D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      qtyping D G (e_let e1 e2) T2
  | QT_Let : forall D G e1 e2 T1 T2 (k : sort_fn) (rk : rkind_fn) (Tm : typ),
      is_gen_value e1 = true -> PQ T1 -> NoGenLet G Tm T1 ->
      lit_pinned e1 (LVt G Tm T1) k ->
      qtyping (LEnv D G Tm T1 k rk) G e1 T1 ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         qtyping D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      qtyping D G (e_let e1 e2) T2
  | QT_Proj : forall D G e l T R, PQ T -> prf R -> EvR R ->
      qtyping D G e (typ_Record (row_Ext l T R)) -> qtyping D G (e_proj e l) T
  | QT_Restrict : forall D G e l T R, PQ T -> prf R -> EvR R -> rlacksD D l R = true ->
      qtyping D G e (typ_Record (row_Ext l T R)) -> qtyping D G (e_restrict e l) (typ_Record R)
  | QT_Rec : forall D G fs R, no_meth fs = true -> qftyping D G fs R -> qtyping D G (e_rec fs) (typ_Record R)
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
  - intros D G e1 o e2 A B R Hs _ _ _ IH1 _ IH2. exact (T_Bin D G e1 o e2 A B R IH1 IH2 Hs).
  - intros D G e1 e2 T1 T2 _ _ IH1 _ IH2. exact (T_LetMono (dom G `union` fv_exp e2) D G e1 e2 T1 T2 IH1 IH2).
  - intros D G e1 e2 T1 T2 k rk Tm Hg _ _ Hl _ IH1 _ IH2.
    exact (T_Let (dom G `union` fv_exp e2) D G e1 e2 T1 T2 k rk Tm Hg Hl IH1 IH2).
  - intros D G e l T R _ _ _ _ IH. exact (T_Proj D G e l T R IH).
  - intros D G e l T R _ _ _ _ _ IH.
    refine (T_Restrict D G e l (row_Ext l T R) T R IH _).
    unfold rm. simpl. rewrite Nat.eqb_refl. reflexivity.
  - intros D G fs R Hn _ IH. exact (T_Record D G fs R IH Hn).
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

Theorem qtyping_ctypingQ_mut :
  (forall D G e T, qtyping D G e T -> ctypingQ D G e T) /\
  (forall D G fs R, qftyping D G fs R -> ftypingQ D G fs R) /\
  (forall D G w Ts T ars, qarms D G w Ts T ars -> armsQ D G w Ts T ars).
Proof.
  apply (qtyping_mutind (fun D G e T _ => ctypingQ D G e T) (fun D G fs R _ => ftypingQ D G fs R)
           (fun D G w Ts T ars _ => armsQ D G w Ts T ars)).
  - intros D G x s T Hu Hb Hi. exact (CQ_Var D G x s T Hu Hb Hi).
  - intros D G n T _ Hs HP. exact (CQ_Num D G n T Hs HP).
  - intros D G d _. exact (CQ_Dec D G d).
  - intros D G _. exact (CQ_True D G).
  - intros D G _. exact (CQ_False D G).
  - intros D G _. exact (CQ_Unit D G).
  - intros D G q _. exact (CQ_Str D G q).
  - intros D G e T1 T2 HP _ IH. exact (CQ_Abs D G e T1 T2 HP IH).
  - intros D G e1 e2 T1 T2 HP _ IH1 _ IH2. exact (CQ_App D G e1 e2 T1 T2 HP IH1 IH2).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3. exact (CQ_If D G e1 e2 e3 T IH1 IH2 IH3).
  - intros D G e A Hs HP _ IH. exact (CQ_ToFloat D G e A IH Hs HP).
  - intros D G e1 o e2 A B R Hs HP HN _ IH1 _ IH2.
    destruct (bin_sig_cases _ _ _ _ _ Hs) as [(Hk & -> & -> & Hsat) | (Hk & -> & -> & Hsat)].
    + exact (CQ_Arith D G e1 o e2 A Hk Hsat HP HN IH1 IH2).
    + exact (CQ_Cmp D G e1 o e2 A Hk Hsat HP IH1 IH2).
  - intros D G e1 e2 T1 T2 Hv _ IH1 _ IH2. exact (CQ_LetMono D G e1 e2 T1 T2 Hv IH1 IH2).
  - intros D G e1 e2 T1 T2 k rk Tm Hg HP Hng Hl _ IH1 _ IH2.
    refine (CQ_Let D G e1 e2 T2 (fun _ => T1) (fun _ => k) (fun _ => rk) (fun _ => Tm) Hg
              (fun _ => HP) (fun _ => Hl) _ _ (fun _ => IH1) (fun _ x Hx => IH2 x Hx)).
    + intros B a Ha. exfalso. assert (Hn : a `in` {}) by (rewrite <- (proj1 Hng); exact Ha). revert Hn. fsetdec.
    + intros B r Hr. exfalso. assert (Hn : r `in` {}) by (rewrite <- (proj2 Hng); exact Hr). revert Hn. fsetdec.
  - intros D G e l T R HP Hp HE _ IH. exact (CQ_Proj D G e l T R HP Hp HE IH).
  - intros D G e l T R HP Hp HE Hl _ IH. exact (CQ_Restrict D G e l T R HP Hp HE Hl IH).
  - intros D G fs R Hn _ IH. exact (CQ_Rec D G fs R Hn IH).
  - intros D G w tg e Ts Htg Hlen HP _ IH. exact (CQ_Con D G w tg e Ts Htg Hlen HP IH).
  - intros D G w Ts e ars T Hlen HP HPT Hwf _ IH _ IHA.
    exact (CQ_Match D G w Ts e ars T Hlen HP HPT (arms_wf_b_complete _ _ Hwf) IH IHA).
  - intros D G e T T' _ IH Ht. exact (CQ_Conv D G e T T' IH Ht).
  - intros D G _. exact (FQ_nil D G).
  - intros D G l e T fs R _ IH1 _ IH2. exact (FQ_cons D G l e T fs R IH1 IH2).
  - intros D G w Ts T. exact (AQ_nil D G w Ts T).
  - intros D G w Ts T e _ IH. exact (AQ_else D G w Ts T e IH).
  - intros D G w Ts T tg e rest _ IHb _ IHr. exact (AQ_cons D G w Ts T tg e rest IHb IHr).
Qed.

Theorem qtyping_ctypingQ : forall D G e T, qtyping D G e T -> ctypingQ D G e T.
Proof. exact (proj1 qtyping_ctypingQ_mut). Qed.

(* A closed derivation of the fragment of [typing]: the closed entry point
   succeeds from some fuel on, the result erases to the program, and its type has
   an instance, under a substitution that respects the environment's sorts and
   row kinds, convertible to the derivation's type. *)
Theorem infer_complete_typing_records : forall e T, qtyping d_any nil e T ->
  exists D T' e' S, Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') T /\ pf T'.
Proof.
  intros e T H. exact (infer_complete_records_poly e T (qtyping_ctypingQ _ _ _ _ H)).
Qed.

(* A record literal with one field, typed by [typing]'s own rules. *)
Example typing_record_literal : exists D T' e' S,
  Stable (fun f => infer_closed_elab f (e_rec (fs_cons 0 e_true fs_nil)) = Some (D, T', e')) /\
  erase e' = e_rec (fs_cons 0 e_true fs_nil) /\
  kres D d_any (sT S) /\ rkres D d_any (sR S) /\
  teqD d_any (apT S T') (typ_Record (row_Ext 0 typ_Bool row_Empty)) /\ pf T'.
Proof.
  apply infer_complete_typing_records. apply QT_Rec; [ reflexivity | ].
  apply QF_cons; [ apply QT_True; constructor | apply QF_nil; constructor ].
Qed.
