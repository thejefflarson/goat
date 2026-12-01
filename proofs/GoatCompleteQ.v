(* Completeness of algorithm W, stage 7.9d: the induction over the fragment
   (docs/design/phase7-proof-plan.md).

   [ctypingQ] is [ctyping] (GoatCompleteCore.v) over the fragment: the types a
   rule names are even and in the fragment ([PQ]), so a record is a legitimate
   premise or result type, and nothing in a rule mentions an absent entry or a
   spread.  Contexts bind monotypes: a variable bound to a scheme belongs with
   the generalizing [let], which this induction does not have.  [Av], the bound
   the generalizing [let] reads, is not a parameter yet for the same reason.
   Arithmetic asks that the operand type not be a record when the operator's
   sort is Numeric or Quot, as the fragment sends no such atom to a record
   (GoatCompleteRfRows.v, [NN]).

   [infer_complete_Q] is the theorem: from any state [QS] (GoatCompleteQKit.v)
   the run of the term is a [DoneQ] whose type is convertible to the
   derivation's.  Each case is a lemma of GoatCompleteQCases*.v.  The
   projection and restriction cases are GoatCompleteRecs.v's.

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
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferW.
Require Import Goat.GoatHeld.
Require Import Goat.GoatCompleteHeld.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteCore.
Require Import Goat.GoatCompleteLive.
Require Import Goat.GoatCompleteBound.
Require Import Goat.GoatCompleteCtxW.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteCtxP.
Require Import Goat.GoatCompleteDoneQ.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteQCases.
Require Import Goat.GoatCompleteQCases2.
Require Import Goat.GoatCompleteQCases3.
Require Import Goat.GoatCompleteQCases4.
Require Import Goat.GoatCompleteQCases5.
Require Import Goat.GoatCompleteQCases6.
Require Import Stdlib.Lists.List.
Import ListNotations.

Inductive ctypingQ : denv -> ctx -> exp -> typ -> Prop :=
  | CQ_Var : forall Dd Gd x T, uniq Gd -> binds x (sch_mono T) Gd -> ctypingQ Dd Gd (e_fvar_f x) T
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
      (NQ (generic_sort o) -> forall R, A <> typ_Record R) ->
      ctypingQ Dd Gd e1 A -> ctypingQ Dd Gd e2 A -> ctypingQ Dd Gd (e_bin e1 o e2) A
  | CQ_Cmp : forall Dd Gd e1 o e2 A, kind o = k_cmp -> sat Dd k_Eq A -> PQ A ->
      ctypingQ Dd Gd e1 A -> ctypingQ Dd Gd e2 A -> ctypingQ Dd Gd (e_bin e1 o e2) typ_Bool
  | CQ_LetMono : forall Dd Gd e1 e2 T1 T2, is_gen_value e1 = false ->
      ctypingQ Dd Gd e1 T1 ->
      (forall x, x `notin` dom Gd `union` fv_exp e2 ->
         ctypingQ Dd ((x ~ sch_mono T1) ++ Gd) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      ctypingQ Dd Gd (e_let e1 e2) T2
  | CQ_Proj : forall Dd Gd e1 l A R, PQ A -> prf R -> EvR R ->
      ctypingQ Dd Gd e1 (typ_Record (row_Ext l A R)) -> ctypingQ Dd Gd (e_proj e1 l) A
  | CQ_Restrict : forall Dd Gd e1 l A R, PQ A -> prf R -> EvR R -> rlacksD Dd l R = true ->
      ctypingQ Dd Gd e1 (typ_Record (row_Ext l A R)) -> ctypingQ Dd Gd (e_restrict e1 l) (typ_Record R)
  | CQ_Conv : forall Dd Gd e T T', ctypingQ Dd Gd e T -> teq T T' -> ctypingQ Dd Gd e T'.

Theorem infer_complete_Q : forall Dd Gd e T, ctypingQ Dd Gd e T -> QStmt Dd Gd e T.
Proof.
  intros Dd Gd e T H.
  induction H as
    [ Dd Gd x T Hu Hb
    | Dd Gd i T Hs HP
    | Dd Gd d | Dd Gd | Dd Gd | Dd Gd | Dd Gd q
    | Dd Gd e T1 T2 HP H IH
    | Dd Gd e1 e2 T1 T2 HP H1 IH1 H2 IH2
    | Dd Gd e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3
    | Dd Gd e A H IH Hs HP
    | Dd Gd e1 o e2 A Hk Hs HP HN H1 IH1 H2 IH2
    | Dd Gd e1 o e2 A Hk Hs HP H1 IH1 H2 IH2
    | Dd Gd e1 e2 T1 T2 Hv H1 IH1 H2 IH2
    | Dd Gd e1 l A R HP HpR HER H IH
    | Dd Gd e1 l A R HP HpR HER Hl H IH
    | Dd Gd e T T' H IH Ht ].
  - exact (Q_var Dd Gd x T Hu Hb).
  - exact (Q_num Dd Gd i T Hs HP).
  - apply (Q_const Dd Gd (e_dec d) typ_Float typ_Float); [ intros D G n f; reflexivity | right; left; reflexivity | apply teq_refl ].
  - apply (Q_const Dd Gd e_true typ_Bool typ_Bool); [ intros D G n f; reflexivity | right; right; left; reflexivity | apply teq_refl ].
  - apply (Q_const Dd Gd e_false typ_Bool typ_Bool); [ intros D G n f; reflexivity | right; right; left; reflexivity | apply teq_refl ].
  - apply (Q_const Dd Gd e_unit typ_Unit typ_Unit); [ intros D G n f; reflexivity | right; right; right; left; reflexivity | apply teq_refl ].
  - apply (Q_const Dd Gd (e_str q) typ_String typ_String); [ intros D G n f; reflexivity | right; right; right; right; reflexivity | apply teq_refl ].
  - exact (Q_abs Dd Gd e T1 T2 HP IH).
  - exact (Q_app Dd Gd e1 e2 T1 T2 HP IH1 IH2).
  - exact (Q_if Dd Gd e1 e2 e3 T IH1 IH2 IH3).
  - exact (Q_tofloat Dd Gd e A Hs HP IH).
  - exact (Q_arith Dd Gd e1 o e2 A Hk Hs HP HN IH1 IH2).
  - exact (Q_cmp Dd Gd e1 o e2 A Hk Hs HP IH1 IH2).
  - exact (Q_letmono Dd Gd e1 e2 T1 T2 Hv IH1 IH2).
  - exact (Q_proj Dd Gd e1 l A R HP HpR HER IH).
  - exact (Q_restrict Dd Gd e1 l A R HP HpR HER Hl IH).
  - exact (Q_conv Dd Gd e T T' IH Ht).
Qed.

(* A closed derivation: the run of the term in the empty context from the
   initial supply. *)
Theorem infer_complete_Q_closed : forall e T, ctypingQ d_any nil e T ->
  DoneQ {} {} d_any nil e d_any 0 sid T.
Proof.
  intros e T H.
  refine (infer_complete_Q d_any nil e T H {} {} d_any 0 sid nil _).
  exact (conj (d_any_DOk 0) (conj (Drow_of_RA _ RA_d_any) (conj (LOld_nil 0) (conj (LOld_nil 0)
           (conj LEv_empty (conj LEv_empty (conj (LiveG_empty _ _ _ _ _) (conj (GOkP_nil 0)
           (conj (GLiveP_nil {} {}) (conj (GPsP_nil sid) (conj (CIP_nil _ d_any sid) (Forall_nil _))))))))))).
Qed.

(* A record literal's projection, from the record's own derivation. *)
Example proj_of_record : forall Dd Gd e1 l A R, PQ A -> prf R -> EvR R ->
  ctypingQ Dd Gd e1 (typ_Record (row_Ext l A R)) -> QStmt Dd Gd (e_proj e1 l) A.
Proof. intros. apply infer_complete_Q. apply CQ_Proj; assumption. Qed.
