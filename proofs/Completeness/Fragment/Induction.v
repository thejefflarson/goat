(* Completeness of algorithm W, stage 7.9d: the induction over the fragment
   (docs/archive/phase7-proof-plan.md).

   [ctypingQ] is [ctyping] (Completeness/Core/Constructs.v) over the fragment: the types a
   rule names are even and in the fragment ([PQ]), so a record is a legitimate
   premise or result type, and nothing in a rule mentions an absent entry or a
   spread.  A variable is read at an instance of the scheme its context binds
   ([instQ], Completeness/Conversion/ImageClass.v), whose quantified presence atoms are sent to
   [Unit].  The generalizing [let] ([CQ_Let]) takes its premises as functions of a finite set
   [B] of atoms that the generalized atoms avoid (Completeness/Fragment/LetGeneralizing.v), in place of [ctyping]'s
   bound [Av].
   Arithmetic asks that the operand type not be a record when the operator's
   sort is Numeric or Quot, as the fragment sends no such atom to a record
   (Completeness/Unifier/RecordRows.v, [NN]).

   [infer_complete_Q] is the theorem: from any state [QS] (Completeness/Fragment/Kit.v)
   the run of the term is a [DoneQ] whose type is convertible to the
   derivation's.  Each case is a lemma of Completeness/Fragment/Cases*.v.  The
   projection and restriction cases are Completeness/Fragment/RecordFreeCore.v's; the record
   literal (a method-free [e_rec], whose fields are [ftypingQ]) is
   Completeness/Fragment/RecordLiteral.v's, tag construction Completeness/Fragment/TagConstruct.v's, and [match]
   (its arms are [armsQ]) Completeness/Fragment/Arms.v's and Completeness/Fragment/Match.v's.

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
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Completeness.Conversion.Discharge.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Unifier.RowKinds.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.ContextW.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Fragment.CasesFunctionCall.
Require Import Goat.Completeness.Fragment.CasesSequence.
Require Import Goat.Completeness.Fragment.CasesConditional.
Require Import Goat.Completeness.Fragment.CasesOperators.
Require Import Goat.Completeness.Fragment.CasesVariables.
Require Import Goat.Completeness.Fragment.RecordLiteral.
Require Import Goat.Completeness.Fragment.TagPayload.
Require Import Goat.Completeness.Fragment.TagConstruct.
Require Import Goat.Completeness.Fragment.Arms.
Require Import Goat.Completeness.Fragment.Match.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.LetGeneralizing.
Require Import Goat.Completeness.Groups.Shape.
Require Import Goat.Completeness.Groups.Letrec.
Require Import Stdlib.Lists.List.
Import ListNotations.

Inductive ctypingQ : denv -> ctx -> exp -> typ -> Prop :=
  | CQ_Var : forall Dd Gd x s T, uniq Gd -> binds x s Gd -> instQ PQ Dd T s -> ctypingQ Dd Gd (e_fvar_f x) T
  | CQ_Num : forall Dd Gd i T, sat Dd k_Literal T -> PQ T -> ctypingQ Dd Gd (e_num i) T
  | CQ_Dec : forall Dd Gd d, ctypingQ Dd Gd (e_dec d) typ_Float
  | CQ_True : forall Dd Gd, ctypingQ Dd Gd e_true typ_Bool
  | CQ_False : forall Dd Gd, ctypingQ Dd Gd e_false typ_Bool
  | CQ_Unit : forall Dd Gd, ctypingQ Dd Gd e_unit typ_Unit
  | CQ_Str : forall Dd Gd q, ctypingQ Dd Gd (e_str q) typ_String
  | CQ_Abs : forall Dd Gd e T1 T2, PQ T1 ->
      (forall x, x `notin` dom Gd `union` fv_exp e ->
         ctypingQ Dd ((x ~ sch_mono T1) ++ Gd) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
      ctypingQ Dd Gd (e_abs e) (typ_Arrow T1 T2)
  | CQ_App : forall Dd Gd e1 e2 T1 T2, PQ T2 ->
      ctypingQ Dd Gd e1 (typ_Arrow T1 T2) -> ctypingQ Dd Gd e2 T1 -> ctypingQ Dd Gd (e_app e1 e2) T2
  | CQ_If : forall Dd Gd e1 e2 e3 T,
      ctypingQ Dd Gd e1 typ_Bool -> ctypingQ Dd Gd e2 T -> ctypingQ Dd Gd e3 T ->
      ctypingQ Dd Gd (e_ite e1 e2 e3) T
  | CQ_ToFloat : forall Dd Gd e A,
      ctypingQ Dd Gd e A -> sat Dd k_Literal A -> PQ A -> ctypingQ Dd Gd (e_tofloat e) typ_Float
  | CQ_Arith : forall Dd Gd e1 o e2 A, kind o <> k_cmp -> sat Dd (generic_sort o) A -> PQ A ->
      ctypingQ Dd Gd e1 A -> ctypingQ Dd Gd e2 A -> ctypingQ Dd Gd (e_bin e1 o e2) A
  | CQ_Cmp : forall Dd Gd e1 o e2 A, kind o = k_cmp -> sat Dd k_Eq A -> PQ A ->
      ctypingQ Dd Gd e1 A -> ctypingQ Dd Gd e2 A -> ctypingQ Dd Gd (e_bin e1 o e2) typ_Bool
  | CQ_LetMono : forall Dd Gd e1 e2 T1 T2, is_gen_value e1 = false ->
      ctypingQ Dd Gd e1 T1 ->
      (forall x, x `notin` dom Gd `union` fv_exp e2 ->
         ctypingQ Dd ((x ~ sch_mono T1) ++ Gd) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      ctypingQ Dd Gd (e_let e1 e2) T2
  | CQ_Let : forall Dd Gd e1 e2 T2 (T1f : atoms -> typ) (kf : atoms -> sort_fn) (rkf : atoms -> rkind_fn)
      (Tmf : atoms -> typ), is_gen_value e1 = true ->
      (forall B, PQ (T1f B)) ->
      (forall B, lit_pinned e1 (LVt Gd (Tmf B) (T1f B)) (kf B)) ->
      (forall B a, a `in` LVt Gd (Tmf B) (T1f B) -> a `notin` B) ->
      (forall B r, r `in` LVr Gd (Tmf B) (T1f B) -> r `notin` B) ->
      (forall B, ctypingQ (LEnv Dd Gd (Tmf B) (T1f B) (kf B) (rkf B)) Gd e1 (T1f B)) ->
      (forall B x, x `notin` dom Gd `union` fv_exp e2 ->
         ctypingQ Dd ((x ~ gen (pin_ctx (Tmf B) Gd) (T1f B) (kf B) (rkf B)) ++ Gd)
                  (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      ctypingQ Dd Gd (e_let e1 e2) T2
  | CQ_Letrec : forall Dd Gd fs e2 T (Rf : atoms -> row) (kf : atoms -> sort_fn) (rkf : atoms -> rkind_fn),
      is_fn_group fs = true ->
      (forall B, PQ (typ_Record (Rf B))) ->
      (forall B a, a `in` LVt Gd typ_Unit (typ_Record (Rf B)) -> a `notin` B) ->
      (forall B r, r `in` LVr Gd typ_Unit (typ_Record (Rf B)) -> r `notin` B) ->
      (forall B p, p `notin` dom Gd `union` fv_fields fs ->
         ftypingQ (LEnv Dd Gd typ_Unit (typ_Record (Rf B)) (kf B) (rkf B)) ((p ~ sch_mono (typ_Record (Rf B))) ++ Gd)
                  (open_fields_wrt_exp fs (e_fvar_f p)) (Rf B)) ->
      (forall B x, x `notin` dom Gd `union` fv_exp e2 ->
         ctypingQ Dd ((x ~ gen (pin_ctx typ_Unit Gd) (typ_Record (Rf B)) (kf B) (rkf B)) ++ Gd)
                  (open_exp_wrt_exp e2 (e_fvar_f x)) T) ->
      ctypingQ Dd Gd (e_letrec fs e2) T
  | CQ_Proj : forall Dd Gd e1 l A R, PQ A -> prf R -> EvR R ->
      ctypingQ Dd Gd e1 (typ_Record (row_Ext l A R)) -> ctypingQ Dd Gd (e_proj e1 l) A
  | CQ_Restrict : forall Dd Gd e1 l A R, PQ A -> prf R -> EvR R -> rlacksD Dd l R = true ->
      ctypingQ Dd Gd e1 (typ_Record (row_Ext l A R)) -> ctypingQ Dd Gd (e_restrict e1 l) (typ_Record R)
  | CQ_Rec : forall Dd Gd fs R, no_meth fs = true -> NoDup (fs_labels fs) -> ftypingQ Dd Gd fs R ->
      ctypingQ Dd Gd (e_rec fs) (typ_Record R)
  | CQ_Con : forall Dd Gd w tg e Ts, tg < length (gtags w) -> length Ts = nparams w ->
      PQ (typ_Grp w (spine Ts)) -> ctypingQ Dd Gd e (tag_payload w Ts tg) ->
      ctypingQ Dd Gd (e_con w tg e) (typ_Grp w (spine Ts))
  | CQ_Match : forall Dd Gd w Ts e ars T, length Ts = nparams w -> PQ (typ_Grp w (spine Ts)) -> PQ T ->
      arms_wf_b w ars = true -> ctypingQ Dd Gd e (typ_Grp w (spine Ts)) -> armsQ Dd Gd w Ts T ars ->
      ctypingQ Dd Gd (e_match w e ars) T
  | CQ_Conv : forall Dd Gd e T T', ctypingQ Dd Gd e T -> teq T T' -> ctypingQ Dd Gd e T'
with ftypingQ : denv -> ctx -> fields -> row -> Prop :=
  | FQ_nil : forall Dd Gd, ftypingQ Dd Gd fs_nil row_Empty
  | FQ_cons : forall Dd Gd l e T fs R,
      ctypingQ Dd Gd e T -> ftypingQ Dd Gd fs R -> ftypingQ Dd Gd (fs_cons l e fs) (row_Ext l T R)
with armsQ : denv -> ctx -> gdecl -> list typ -> typ -> arms -> Prop :=
  | AQ_nil : forall Dd Gd w Ts T, armsQ Dd Gd w Ts T arms_nil
  | AQ_else : forall Dd Gd w Ts T e, ctypingQ Dd Gd e T -> armsQ Dd Gd w Ts T (arms_else e)
  | AQ_cons : forall Dd Gd w Ts T tg e rest,
      (forall x, x `notin` dom Gd `union` fv_exp e ->
         ctypingQ Dd ((x ~ sch_mono (tag_payload w Ts tg)) ++ Gd) (open_exp_wrt_exp e (e_fvar_f x)) T) ->
      armsQ Dd Gd w Ts T rest -> armsQ Dd Gd w Ts T (arms_cons tg e rest).

Scheme ctypingQ_ind' := Induction for ctypingQ Sort Prop
  with ftypingQ_ind' := Induction for ftypingQ Sort Prop
  with armsQ_ind' := Induction for armsQ Sort Prop.
Combined Scheme ctypingQ_mutind from ctypingQ_ind', ftypingQ_ind', armsQ_ind'.

Lemma ftypingQ_rll : forall fs Dd Gd R, ftypingQ Dd Gd fs R -> rll (flabs fs) R.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros Dd Gd R H; inversion H; subst.
  - constructor.
  - simpl. constructor. exact (IH _ _ _ H7).
Qed.

Theorem infer_complete_Q_mut :
  (forall Dd Gd e T, ctypingQ Dd Gd e T -> QStmt Dd Gd e T) /\
  (forall Dd Gd fs R, ftypingQ Dd Gd fs R -> QFields Dd Gd fs R) /\
  (forall Dd Gd w Ts T ars, armsQ Dd Gd w Ts T ars -> ArmsStmt Dd Gd w Ts T ars).
Proof.
  apply (ctypingQ_mutind (fun Dd Gd e T _ => QStmt Dd Gd e T) (fun Dd Gd fs R _ => QFields Dd Gd fs R)
           (fun Dd Gd w Ts T ars _ => ArmsStmt Dd Gd w Ts T ars)).
  - intros Dd Gd x s T Hu Hb Hi. exact (Q_var Dd Gd x s T Hu Hb Hi).
  - intros Dd Gd i T Hs HP. exact (Q_num Dd Gd i T Hs HP).
  - intros Dd Gd d. apply (Q_const Dd Gd (e_dec d) typ_Float typ_Float); [ intros D G n f; reflexivity | right; left; reflexivity | apply teq_refl ].
  - intros Dd Gd. apply (Q_const Dd Gd e_true typ_Bool typ_Bool); [ intros D G n f; reflexivity | right; right; left; reflexivity | apply teq_refl ].
  - intros Dd Gd. apply (Q_const Dd Gd e_false typ_Bool typ_Bool); [ intros D G n f; reflexivity | right; right; left; reflexivity | apply teq_refl ].
  - intros Dd Gd. apply (Q_const Dd Gd e_unit typ_Unit typ_Unit); [ intros D G n f; reflexivity | right; right; right; left; reflexivity | apply teq_refl ].
  - intros Dd Gd q. apply (Q_const Dd Gd (e_str q) typ_String typ_String); [ intros D G n f; reflexivity | right; right; right; right; reflexivity | apply teq_refl ].
  - intros Dd Gd e T1 T2 HP H IH. exact (Q_abs Dd Gd e T1 T2 HP IH).
  - intros Dd Gd e1 e2 T1 T2 HP H1 IH1 H2 IH2. exact (Q_app Dd Gd e1 e2 T1 T2 HP IH1 IH2).
  - intros Dd Gd e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3. exact (Q_if Dd Gd e1 e2 e3 T IH1 IH2 IH3).
  - intros Dd Gd e A H IH Hs HP. exact (Q_tofloat Dd Gd e A Hs HP IH).
  - intros Dd Gd e1 o e2 A Hk Hs HP H1 IH1 H2 IH2. exact (Q_arith Dd Gd e1 o e2 A Hk Hs HP IH1 IH2).
  - intros Dd Gd e1 o e2 A Hk Hs HP H1 IH1 H2 IH2. exact (Q_cmp Dd Gd e1 o e2 A Hk Hs HP IH1 IH2).
  - intros Dd Gd e1 e2 T1 T2 Hv H1 IH1 H2 IH2. exact (Q_letmono Dd Gd e1 e2 T1 T2 Hv IH1 IH2).
  - intros Dd Gd e1 e2 T2 T1f kf rkf Tmf Hg HP Hl Hv Hr H1 IH1 H2 IH2.
    exact (Q_let Dd Gd e1 e2 T2 T1f kf rkf Tmf Hg HP Hl Hv Hr IH1 IH2).
  - intros Dd Gd fs e2 T Rf kf rkf Hfg HP Hv Hr Hf IHf Hb IHb.
    destruct (atom_fresh (dom Gd `union` fv_fields fs)) as [p0 Hp0].
    refine (Q_letrec Dd Gd fs e2 T Rf kf rkf Hfg HP _ Hv Hr (fun B p Hp => IHf B p Hp) (fun B x Hx => IHb B x Hx)).
    intros B. pose proof (ftypingQ_rll _ _ _ _ (Hf B p0 Hp0)) as H0.
    unfold open_fields_wrt_exp in H0. rewrite flabs_open in H0. exact H0.
  - intros Dd Gd e1 l A R HP HpR HER H IH. exact (Q_proj Dd Gd e1 l A R HP HpR HER IH).
  - intros Dd Gd e1 l A R HP HpR HER Hl H IH. exact (Q_restrict Dd Gd e1 l A R HP HpR HER Hl IH).
  - intros Dd Gd fs R Hno Hd H IH. exact (Q_rec Dd Gd fs R Hno Hd IH).
  - intros Dd Gd w tg e Ts Htg Hlen HPQ H IH. exact (Q_con Dd Gd w tg e Ts Htg Hlen HPQ IH).
  - intros Dd Gd w Ts e ars T Hlen HPQ HPQT Hwb H IH HA IHA. exact (Q_match Dd Gd w Ts e ars T Hlen HPQ HPQT Hwb IH IHA).
  - intros Dd Gd e T T' H IH Ht. exact (Q_conv Dd Gd e T T' IH Ht).
  - intros Dd Gd. exact (Q_fields_nil Dd Gd).
  - intros Dd Gd l e T fs R H1 IH1 H2 IH2. exact (Q_fields_cons Dd Gd l e T fs R IH1 IH2).
  - intros Dd Gd w Ts T. exact (Q_arms_nil Dd Gd w Ts T).
  - intros Dd Gd w Ts T e H IH. exact (Q_arms_else Dd Gd w Ts T e IH).
  - intros Dd Gd w Ts T tg e rest H IH H2 IH2. exact (Q_arms_cons Dd Gd w Ts T tg e rest IH IH2).
Qed.

Theorem infer_complete_Q : forall Dd Gd e T, ctypingQ Dd Gd e T -> QStmt Dd Gd e T.
Proof. exact (proj1 infer_complete_Q_mut). Qed.

(* A closed derivation: the run of the term in the empty context from the
   initial supply. *)
Theorem infer_complete_Q_closed : forall e T, ctypingQ d_any nil e T ->
  DoneQ {} {} d_any nil e d_any 0 sid T.
Proof.
  intros e T H.
  refine (infer_complete_Q d_any nil e T H {} {} d_any 0 sid nil _).
  pose proof (d_any_DOk 0) as h1. pose proof (DrowW_of_RA _ RA_d_any) as h2.
  pose proof (LOld_nil 0) as h3. pose proof LEv_empty as h5.
  pose proof (LiveG_empty evA evA d_any d_any sid) as h7. pose proof (GOkP_nil 0) as h8.
  pose proof (GLiveP_nil {} {}) as h9. pose proof (GPsP_nil sid) as h10.
  pose proof (CIP_nil PQ d_any sid) as h11.
  exact (conj h1 (conj h2 (conj h3 (conj h3 (conj h5 (conj h5 (conj h7 (conj h8 (conj h9 (conj h10 (conj h11 GNvP_nil))))))))))).
Qed.

(* A record literal is a derivation of the fragment, and its run is a [DoneQ]. *)
Example rec_literal_done : DoneQ {} {} d_any nil (e_rec (fs_cons 0 e_true fs_nil)) d_any 0 sid
  (typ_Record (row_Ext 0 typ_Bool row_Empty)).
Proof.
  apply infer_complete_Q_closed. apply CQ_Rec; [ reflexivity | repeat constructor; simpl; tauto | ].
  apply FQ_cons; [ apply CQ_True | apply FQ_nil ].
Qed.

(* A variable bound to a monotype is read at that type: [instQ_mono] is the
   instance [CQ_Var] asks for. *)
Example var_at_mono_deriv : forall x,
  ctypingQ d_any ((x ~ sch_mono typ_Int) ++ nil) (e_fvar_f x) typ_Int.
Proof.
  intros x. apply (CQ_Var d_any _ x (sch_mono typ_Int) typ_Int).
  - solve_uniq.
  - apply binds_one; reflexivity.
  - apply instQ_mono.
Qed.
