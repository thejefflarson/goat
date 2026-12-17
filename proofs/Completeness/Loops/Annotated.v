(* Typing annotated with the types it chose at each position of the program
   (docs/archive/phase7-proof-plan.md, stage 7.8bf, slice S3).

   [ptyping_annotated D G A u e T Sd Sr] is [typing D G e T] for the node of [e] at path
   [u] of the let-expanded program (Completeness/Loops/Equations.v), with [Sd] and [Sr] reading
   the derivation's type at each position: a node's [ro_ty] is its type after
   any conversion, and the rule's other roles are the types it names (a
   function's parameter, an operator's operands, a spread's presence, old
   field and rest, a restriction's dropped field and rest, a group's
   parameters, an object's receiver tail and its methods' results).  Positions
   are syntactic, so one [Sd] serves every name a binder opens with.

   A name bound by a [let] of a value, or by a recursive group in its body_equations, is
   a copy of its definition at each use, as in [cgen].  [A] maps such a name to
   its definition's path, and a use at [v] reads every position under [v] as
   the instance substitution applied to the same position under the
   definition ([Copy]).  The roles the use's parent gives it are not read
   that way: conversions move its type, and an object reads a method's
   result.

   Statement A's one named hypothesis, [CutLoops e Sd Sr], speaks of these
   [Sd] and [Sr].  This file has no inference algorithm in it. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Completeness.Loops.Equations.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition pa : Type := list (atom * gpath).

Fixpoint pa_get (x : atom) (A : pa) : option gpath :=
  match A with
  | nil => None
  | (y, u) :: A' => if eq_dec x y then Some u else pa_get x A'
  end.

Definition inst_by (D : denv) (st : tsub) (sr : rsub) (T : typ) (s : scheme) : Prop :=
  (forall a, a `notin` s_tq s -> st a = typ_Var a) /\
  (forall r, r `notin` s_rq s -> sr r = row_Var r) /\
  T = ap_typ st sr (s_body s) /\
  (forall a, a `in` s_tq s -> sat D (s_sk s a) (st a)) /\
  (forall r, r `in` s_rq s -> rkok D (s_rk s r) (sr r)) /\
  lc_sub st sr.

(* The roles a node's parent gives it: its type, which conversions move, and
   a method's result, which the enclosing object reads. *)
Definition parent_role (r : grole) : Prop := r = ro_ty \/ r = ro_res.

Definition Copy (st : tsub) (sr : rsub) (u0 v : gpath) (Sd : gpos -> typ) (Sr : gpos -> row) : Prop :=
  (forall p r, ~ (p = nil /\ parent_role r) -> Sd (p ++ v, r) = ap_typ st sr (Sd (p ++ u0, r))) /\
  (forall p r, ~ (p = nil /\ parent_role r) -> Sr (p ++ v, r) = ap_row st sr (Sr (p ++ u0, r))).

Definition ext_env (D : denv) (G : ctx) (Tm T1 : typ) (k : sort_fn) (rk : rkind_fn) : denv :=
  extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
       (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk.

Definition grp_env_annotated (D : denv) (G : ctx) (R : row) (k : sort_fn) (rk : rkind_fn) : denv :=
  extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k)
       (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk.

(* A [let]'s name is a copy of its definition exactly when [cgen] copies it. *)
Definition let_pa (e1 : exp) (x : atom) (u : gpath) (A : pa) : pa :=
  if is_gen_value e1 then (x, 0 :: u) :: A else A.

(* [meths_shared], with each method's result read at its node's [ro_res]. *)
Inductive pmeths (Sd : gpos -> typ) (u : gpath) (Rs : row) : nat -> fields -> row -> Prop :=
 | PM_nil : forall i, pmeths Sd u Rs i fs_nil row_Empty
 | PM_cons : forall i l e fs T R,
     pmeths Sd u Rs (S i) fs R -> pmeths Sd u Rs i (fs_cons l e fs) (row_Ext l T R)
 | PM_meth : forall i l e fs T R n,
     unroll_eq n T (typ_Arrow (typ_Record Rs) (Sd (i :: u, ro_res))) ->
     pmeths Sd u Rs (S i) fs R -> pmeths Sd u Rs i (fs_meth l e fs) (row_Ext l T R).

Section Ann.
Variables (Sd : gpos -> typ) (Sr : gpos -> row).

Definition at_ty (u : gpath) (T : typ) : Prop := Sd (u, ro_ty) = T.
Definition pars_at (u : gpath) (Ts : list typ) : Prop := forall j, Sd (u, ro_par j) = nth j Ts typ_Unit.

End Ann.

Inductive ptyping_annotated : denv -> ctx -> pa -> gpath -> exp -> typ -> (gpos -> typ) -> (gpos -> row) -> Prop :=
 | P_Var_annotated : forall D G A (u : gpath) x s T st sr Sd Sr,
     uniq G -> binds x s G -> inst_by D st sr T s -> at_ty Sd u T ->
     (forall u0, pa_get x A = Some u0 -> Copy st sr u0 u Sd Sr) ->
     ptyping_annotated D G A u (e_fvar_f x) T Sd Sr
 | P_Num_annotated : forall D G A (u : gpath) n T Sd Sr, uniq G -> sat D k_Literal T -> at_ty Sd u T ->
     ptyping_annotated D G A u (e_num n) T Sd Sr
 | P_Dec_annotated : forall D G A (u : gpath) d Sd Sr, uniq G -> at_ty Sd u typ_Float -> ptyping_annotated D G A u (e_dec d) typ_Float Sd Sr
 | P_True_annotated : forall D G A (u : gpath) Sd Sr, uniq G -> at_ty Sd u typ_Bool -> ptyping_annotated D G A u e_true typ_Bool Sd Sr
 | P_False_annotated : forall D G A (u : gpath) Sd Sr, uniq G -> at_ty Sd u typ_Bool -> ptyping_annotated D G A u e_false typ_Bool Sd Sr
 | P_Abs_annotated : forall (L : vars) D G A (u : gpath) e T1 T2 Sd Sr,
     (forall x, x `notin` L ->
        ptyping_annotated D ((x ~ sch_mono T1) ++ G) A (0 :: u) (open_exp_wrt_exp e (e_fvar_f x)) T2 Sd Sr) ->
     Sd (u, ro_arg) = T1 -> at_ty Sd u (typ_Arrow T1 T2) ->
     ptyping_annotated D G A u (e_abs e) (typ_Arrow T1 T2) Sd Sr
 | P_App_annotated : forall D G A (u : gpath) e1 e2 T1 T2 Sd Sr,
     ptyping_annotated D G A (0 :: u) e1 (typ_Arrow T1 T2) Sd Sr ->
     ptyping_annotated D G A (1 :: u) e2 T1 Sd Sr -> at_ty Sd u T2 ->
     ptyping_annotated D G A u (e_app e1 e2) T2 Sd Sr
 | P_Let_annotated : forall (L : vars) D G A (u : gpath) e1 e2 T1 T2 (k : sort_fn) (rk : rkind_fn) (Tm : typ) Sd Sr,
     is_gen_value e1 = true ->
     lit_pinned e1 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k ->
     ptyping_annotated (ext_env D G Tm T1 k rk) G A (0 :: u) e1 T1 Sd Sr ->
     (forall x, x `notin` L ->
        ptyping_annotated D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) ((x, 0 :: u) :: A) (1 :: u)
          (open_exp_wrt_exp e2 (e_fvar_f x)) T2 Sd Sr) ->
     at_ty Sd u T2 ->
     ptyping_annotated D G A u (e_let e1 e2) T2 Sd Sr
 | P_LetMono_annotated : forall (L : vars) D G A (u : gpath) e1 e2 T1 T2 Sd Sr,
     ptyping_annotated D G A (0 :: u) e1 T1 Sd Sr ->
     (forall x, x `notin` L ->
        ptyping_annotated D ((x ~ sch_mono T1) ++ G) (let_pa e1 x u A) (1 :: u)
          (open_exp_wrt_exp e2 (e_fvar_f x)) T2 Sd Sr) ->
     at_ty Sd u T2 ->
     ptyping_annotated D G A u (e_let e1 e2) T2 Sd Sr
 | P_Letrec : forall (L : vars) D G A (u : gpath) fs e2 R T (k : sort_fn) (rk : rkind_fn) Sd Sr,
     fn_group fs ->
     (forall p, p `notin` L ->
        pftyping (grp_env_annotated D G R k rk) ((p ~ sch_mono (typ_Record R)) ++ G) A (0 :: u) 0
          (open_fields_wrt_exp fs (e_fvar_f p)) R Sd Sr) ->
     at_ty Sd (0 :: u) (typ_Record R) ->
     (forall p, p `notin` L ->
        ptyping_annotated D ((p ~ gen G (typ_Record R) k rk) ++ G) ((p, 0 :: u) :: A) (1 :: u)
          (open_exp_wrt_exp e2 (e_fvar_f p)) T Sd Sr) ->
     at_ty Sd u T ->
     ptyping_annotated D G A u (e_letrec fs e2) T Sd Sr
 | P_Record : forall D G A (u : gpath) fs R Sd Sr,
     pftyping D G A u 0 fs R Sd Sr -> no_meth fs = true -> NoDup (fs_labels fs) ->
     at_ty Sd u (typ_Record R) ->
     ptyping_annotated D G A u (e_rec fs) (typ_Record R) Sd Sr
 | P_Obj : forall D G A (u : gpath) fs R Rt Sd Sr,
     pftyping D G A u 0 fs R Sd Sr -> pmeths Sd u (row_tail_with R Rt) 0 fs R ->
     NoDup (fs_labels fs) -> Sr (u, ro_tail) = Rt -> at_ty Sd u (typ_Record R) ->
     ptyping_annotated D G A u (e_rec fs) (typ_Record R) Sd Sr
 | P_Proj : forall D G A (u : gpath) e l T R Sd Sr,
     ptyping_annotated D G A (0 :: u) e (typ_Record (row_Ext l T R)) Sd Sr ->
     Sr (u, ro_rest) = R -> at_ty Sd u T ->
     ptyping_annotated D G A u (e_proj e l) T Sd Sr
 | P_ConvD : forall D G A (u : gpath) e T T' Sd' Sd Sr,
     ptyping_annotated D G A u e T Sd' Sr -> teqD D T T' ->
     (forall q, q <> (u, ro_ty) -> Sd' q = Sd q) -> at_ty Sd u T' ->
     ptyping_annotated D G A u e T' Sd Sr
 | P_Unit_annotated : forall D G A (u : gpath) Sd Sr, uniq G -> at_ty Sd u typ_Unit -> ptyping_annotated D G A u e_unit typ_Unit Sd Sr
 | P_Str_annotated : forall D G A (u : gpath) q Sd Sr, uniq G -> at_ty Sd u typ_String -> ptyping_annotated D G A u (e_str q) typ_String Sd Sr
 | P_If_annotated : forall D G A (u : gpath) e1 e2 e3 T Sd Sr,
     ptyping_annotated D G A (0 :: u) e1 typ_Bool Sd Sr -> ptyping_annotated D G A (1 :: u) e2 T Sd Sr ->
     ptyping_annotated D G A (2 :: u) e3 T Sd Sr -> at_ty Sd u T ->
     ptyping_annotated D G A u (e_ite e1 e2 e3) T Sd Sr
 | P_ToFloat_annotated : forall D G A (u : gpath) e T Sd Sr,
     ptyping_annotated D G A (0 :: u) e T Sd Sr -> sat D k_Literal T -> at_ty Sd u typ_Float ->
     ptyping_annotated D G A u (e_tofloat e) typ_Float Sd Sr
 | P_Bin : forall D G A (u : gpath) e1 o e2 T1 T2 T Sd Sr,
     ptyping_annotated D G A (0 :: u) e1 T1 Sd Sr -> ptyping_annotated D G A (1 :: u) e2 T2 Sd Sr -> bin_sig D o T1 T2 T ->
     Sd (u, ro_opnd) = T1 -> at_ty Sd u T ->
     ptyping_annotated D G A u (e_bin e1 o e2) T Sd Sr
 | P_Spread : forall D G A (u : gpath) e1 l e2 P T R Sd Sr,
     ptyping_annotated D G A (0 :: u) e1 (typ_Record (row_Maybe l P T R)) Sd Sr ->
     ptyping_annotated D G A (1 :: u) e2 T Sd Sr ->
     Sd (u, ro_pres) = P -> Sd (u, ro_fld) = T -> Sr (u, ro_rest) = R ->
     at_ty Sd u (typ_Record (row_Ext l T R)) ->
     ptyping_annotated D G A u (e_spread e1 l e2) (typ_Record (row_Ext l T R)) Sd Sr
 | P_SpreadL : forall D G A (u : gpath) e1 l e2 T R Sd Sr,
     ptyping_annotated D G A (0 :: u) e1 (typ_Record R) Sd Sr -> rlacksD D l R = true ->
     ptyping_annotated D G A (1 :: u) e2 T Sd Sr ->
     Sd (u, ro_pres) = typ_Bool -> Sd (u, ro_fld) = T -> Sr (u, ro_rest) = R ->
     at_ty Sd u (typ_Record (row_Ext l T R)) ->
     ptyping_annotated D G A u (e_spread e1 l e2) (typ_Record (row_Ext l T R)) Sd Sr
 | P_Restrict : forall D G A (u : gpath) e l R0 T R Sd Sr,
     ptyping_annotated D G A (0 :: u) e (typ_Record R0) Sd Sr -> rm l R0 T R ->
     Sd (u, ro_fld) = T -> Sr (u, ro_rest) = R -> at_ty Sd u (typ_Record R) ->
     ptyping_annotated D G A u (e_restrict e l) (typ_Record R) Sd Sr
 | P_Fold : forall D G A (u : gpath) e B Sd Sr,
     lct 0 (typ_Mu B) -> guarded B ->
     ptyping_annotated D G A (0 :: u) e (open_typ 0 (typ_Mu B) B) Sd Sr -> at_ty Sd u (typ_Mu B) ->
     ptyping_annotated D G A u (e_fold e) (typ_Mu B) Sd Sr
 | P_Unfold : forall D G A (u : gpath) e B Sd Sr,
     lct 0 (typ_Mu B) -> guarded B ->
     ptyping_annotated D G A (0 :: u) e (typ_Mu B) Sd Sr -> at_ty Sd u (open_typ 0 (typ_Mu B) B) ->
     ptyping_annotated D G A u (e_unfold e) (open_typ 0 (typ_Mu B) B) Sd Sr
 | P_Con : forall D G A (u : gpath) w tg e Ts Sd Sr,
     tg < length (gtags w) ->
     ptyping_annotated D G A (0 :: u) e (tag_payload w Ts tg) Sd Sr ->
     pars_at Sd u Ts -> at_ty Sd u (typ_Grp w (spine Ts)) ->
     ptyping_annotated D G A u (e_con w tg e) (typ_Grp w (spine Ts)) Sd Sr
 | P_Match : forall D G A (u : gpath) w Ts e ars T Sd Sr,
     ptyping_annotated D G A (0 :: u) e (typ_Grp w (spine Ts)) Sd Sr ->
     arms_wf w ars -> parms D G A u w Ts T 1 ars Sd Sr ->
     pars_at Sd u Ts -> at_ty Sd u T ->
     ptyping_annotated D G A u (e_match w e ars) T Sd Sr
with pftyping : denv -> ctx -> pa -> gpath -> nat -> fields -> row -> (gpos -> typ) -> (gpos -> row) -> Prop :=
 | PF_nil : forall D G A (u : gpath) i Sd Sr, uniq G -> pftyping D G A u i fs_nil row_Empty Sd Sr
 | PF_cons : forall D G A (u : gpath) i l e T fs R Sd Sr,
     ptyping_annotated D G A (i :: u) e T Sd Sr -> pftyping D G A u (S i) fs R Sd Sr ->
     pftyping D G A u i (fs_cons l e fs) (row_Ext l T R) Sd Sr
 | PF_meth : forall D G A (u : gpath) i l e T fs R Sd Sr,
     ptyping_annotated D G A (i :: u) e T Sd Sr -> pftyping D G A u (S i) fs R Sd Sr ->
     pftyping D G A u i (fs_meth l e fs) (row_Ext l T R) Sd Sr
with parms : denv -> ctx -> pa -> gpath -> gdecl -> list typ -> typ -> nat -> arms ->
             (gpos -> typ) -> (gpos -> row) -> Prop :=
 | PA_nil : forall D G A (u : gpath) w Ts T i Sd Sr, parms D G A u w Ts T i arms_nil Sd Sr
 | PA_else : forall D G A (u : gpath) w Ts T i e Sd Sr,
     ptyping_annotated D G A (i :: u) e T Sd Sr -> parms D G A u w Ts T i (arms_else e) Sd Sr
 | PA_cons : forall (L : vars) D G A (u : gpath) w Ts T i tg e rest Sd Sr,
     (forall x, x `notin` L ->
        ptyping_annotated D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) A (i :: u)
          (open_exp_wrt_exp e (e_fvar_f x)) T Sd Sr) ->
     parms D G A u w Ts T (S i) rest Sd Sr ->
     parms D G A u w Ts T i (arms_cons tg e rest) Sd Sr.

Scheme ptyping_ind' := Induction for ptyping_annotated Sort Prop
  with pftyping_ind' := Induction for pftyping Sort Prop
  with parms_ind' := Induction for parms Sort Prop.
Combined Scheme ptyping_mutind from ptyping_ind', pftyping_ind', parms_ind'.

Lemma ptyping_at : forall D G A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr -> Sd (u, ro_ty) = T.
Proof. intros. inversion H; subst; unfold at_ty in *; assumption. Qed.

(* ---- erasing the annotation ---- *)

Lemma inst_by_inst : forall D st sr T s, inst_by D st sr T s -> inst D T s.
Proof. intros D st sr T s H. exists st, sr. exact H. Qed.

Lemma pmeths_shared : forall Sd u Rs i fs R, pmeths Sd u Rs i fs R -> meths_shared Rs fs R.
Proof. intros Sd u Rs i fs R H. induction H; econstructor; eauto. Qed.

Definition arms_typing (D : denv) (G : ctx) (w : gdecl) (Ts : list typ) (T : typ) (ars : arms) : Prop :=
  exists L : vars,
    (forall tg body_equations, arms_find tg ars = Some body_equations ->
       forall x, x `notin` L ->
         typing D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) (open_exp_wrt_exp body_equations (e_fvar_f x)) T) /\
    (forall e0, arms_default ars = Some e0 -> typing D G e0 T).

Theorem ptyping_typing_mut :
  (forall D G A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr -> typing D G e T) /\
  (forall D G A u i fs R Sd Sr, pftyping D G A u i fs R Sd Sr -> field_typing D G fs R) /\
  (forall D G A u w Ts T i ars Sd Sr, parms D G A u w Ts T i ars Sd Sr -> arms_typing D G w Ts T ars).
Proof.
  apply ptyping_mutind; intros; unfold ext_env, grp_env_annotated in *; eauto using inst_by_inst, pmeths_shared;
    try (destruct H0 as (L & Hf & Hd); eapply T_Match; eauto; fail).
  - exists {}. split; intros; discriminate.
  - exists {}. split; [ intros; discriminate | intros e0 He; injection He as <-; exact H ].
  - destruct H0 as (L' & Hf & Hd). exists (L `union` L'). split.
    + intros tg' body_equations Hb x Hx. cbn [arms_find] in Hb. destruct (Nat.eqb tg' tg) eqn:E.
      * apply Nat.eqb_eq in E. subst tg'. injection Hb as <-. apply H. fsetdec.
      * apply (Hf tg' body_equations Hb x). fsetdec.
    + intros e0 He. exact (Hd e0 He).
Qed.

Theorem ptyping_typing : forall D G A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr -> typing D G e T.
Proof. exact (proj1 ptyping_typing_mut). Qed.

(* ---- a derivation reads its own subtree and its copies' definitions ---- *)

Lemma grole_eq_dec : forall r r' : grole, {r = r'} + {r <> r'}.
Proof. decide equality; apply Nat.eq_dec. Qed.

Lemma gpos_eq_dec : forall q q' : gpos, {q = q'} + {q <> q'}.
Proof. intros [u r] [u' r']. decide equality; [ apply grole_eq_dec | apply list_eq_dec, Nat.eq_dec ]. Qed.

Definition under (u : gpath) (q : gpos) : Prop := exists p, fst q = p ++ u.

Definition Reads (A : pa) (u : gpath) (q : gpos) : Prop :=
  under u q \/ exists x u0, pa_get x A = Some u0 /\ under u0 q.

Lemma under_here : forall u r, under u (u, r).
Proof. intros. exists nil. reflexivity. Qed.

Lemma under_child : forall i u q, under (i :: u) q -> under u q.
Proof. intros i u q [p Hp]. exists (p ++ [i]). rewrite Hp, <- app_assoc. reflexivity. Qed.

Lemma under_app : forall p u r, under u (p ++ u, r).
Proof. intros. exists p. reflexivity. Qed.

Lemma Reads_child : forall A i u q, Reads A (i :: u) q -> Reads A u q.
Proof. intros A i u q [H|H]; [ left; exact (under_child _ _ _ H) | right; exact H ]. Qed.

Lemma Reads_here : forall A u r, Reads A u (u, r).
Proof. intros. left. apply under_here. Qed.

Lemma Reads_child_here : forall A i u r, Reads A u (i :: u, r).
Proof. intros. left. exists [i]. reflexivity. Qed.

Lemma Reads_def : forall A x u0 u p r, pa_get x A = Some u0 -> Reads A u (p ++ u0, r).
Proof. intros. right. exists x, u0. split; [ assumption | apply under_app ]. Qed.

Lemma Reads_let : forall A x i u q, Reads ((x, 0 :: u) :: A) (i :: u) q -> Reads A u q.
Proof.
  intros A x i u q [H|(y & u0 & Hg & Hu)]; [ left; exact (under_child _ _ _ H) | ].
  cbn [pa_get] in Hg. destruct (eq_dec y x).
  - injection Hg as <-. left. exact (under_child _ _ _ Hu).
  - right. exists y, u0. split; assumption.
Qed.

Lemma Reads_let_pa : forall e1 A x i u q, Reads (let_pa e1 x u A) (i :: u) q -> Reads A u q.
Proof.
  intros e1 A x i u q H. unfold let_pa in H. destruct (is_gen_value e1).
  - exact (Reads_let _ _ _ _ _ H).
  - exact (Reads_child _ _ _ _ H).
Qed.

Lemma pmeths_local : forall Sd Sd' u Rs i fs R, pmeths Sd u Rs i fs R ->
  (forall q, under u q -> Sd q = Sd' q) -> pmeths Sd' u Rs i fs R.
Proof.
  intros Sd Sd' u Rs i fs R H Hq. induction H; [ constructor | constructor; assumption | ].
  apply PM_meth with (n := n); [ | assumption ].
  rewrite <- (Hq (i :: u, ro_res)); [ assumption | exists [i]; reflexivity ].
Qed.

Definition Agree (A : pa) (u : gpath) (Sd Sd' : gpos -> typ) (Sr Sr' : gpos -> row) : Prop :=
  (forall q, Reads A u q -> Sd q = Sd' q) /\ (forall q, Reads A u q -> Sr q = Sr' q).

Lemma Agree_child : forall A i u Sd Sd' Sr Sr', Agree A u Sd Sd' Sr Sr' -> Agree A (i :: u) Sd Sd' Sr Sr'.
Proof. intros A i u Sd Sd' Sr Sr' [H1 H2]. split; intros q Hq; [ apply H1 | apply H2 ]; exact (Reads_child _ _ _ _ Hq). Qed.

Lemma Agree_let : forall A x i u Sd Sd' Sr Sr', Agree A u Sd Sd' Sr Sr' ->
  Agree ((x, 0 :: u) :: A) (i :: u) Sd Sd' Sr Sr'.
Proof. intros A x i u Sd Sd' Sr Sr' [H1 H2]. split; intros q Hq; [ apply H1 | apply H2 ]; exact (Reads_let _ _ _ _ _ Hq). Qed.

Lemma Agree_let_pa : forall e1 A x i u Sd Sd' Sr Sr', Agree A u Sd Sd' Sr Sr' ->
  Agree (let_pa e1 x u A) (i :: u) Sd Sd' Sr Sr'.
Proof. intros e1 A x i u Sd Sd' Sr Sr' [H1 H2]. split; intros q Hq; [ apply H1 | apply H2 ]; exact (Reads_let_pa _ _ _ _ _ _ Hq). Qed.

Lemma Agree_here : forall A u r Sd Sd' Sr Sr', Agree A u Sd Sd' Sr Sr' -> Sd (u, r) = Sd' (u, r).
Proof. intros A u r Sd Sd' Sr Sr' [H _]. apply H, Reads_here. Qed.

Lemma Agree_here_r : forall A u r Sd Sd' Sr Sr', Agree A u Sd Sd' Sr Sr' -> Sr (u, r) = Sr' (u, r).
Proof. intros A u r Sd Sd' Sr Sr' [_ H]. apply H, Reads_here. Qed.

Lemma Agree_child_here : forall A i u r Sd Sd' Sr Sr', Agree A u Sd Sd' Sr Sr' ->
  Sd (@pair gpath grole (i :: u) r) = Sd' (@pair gpath grole (i :: u) r).
Proof. intros A i u r Sd Sd' Sr Sr' [H _]. apply H, Reads_child_here. Qed.

Ltac agree_at :=
  match goal with
  | Hg : Agree _ ?u ?Sd ?Sd' _ _, H : ?Sd (?u, ?r) = ?X |- ?Sd' (?u, ?r) = ?X =>
      rewrite <- (Agree_here _ _ r _ _ _ _ Hg); exact H
  | Hg : Agree _ ?u _ _ ?Sr ?Sr', H : ?Sr (?u, ?r) = ?X |- ?Sr' (?u, ?r) = ?X =>
      rewrite <- (Agree_here_r _ _ r _ _ _ _ Hg); exact H
  | Hg : Agree _ ?u ?Sd ?Sd' _ _, H : ?Sd (@pair gpath grole (?i :: ?u) ?r) = ?X
    |- ?Sd' (@pair gpath grole (?i :: ?u) ?r) = ?X =>
      rewrite <- (Agree_child_here _ i _ r _ _ _ _ Hg); exact H
  end.

Ltac fin := unfold at_ty, pars_at in *; first [ agree_at | eauto using Agree_child, Agree_let, Agree_let_pa ].

Theorem ptyping_local_mut :
  (forall D G A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr ->
     forall Sd' Sr', Agree A u Sd Sd' Sr Sr' -> ptyping_annotated D G A u e T Sd' Sr') /\
  (forall D G A u i fs R Sd Sr, pftyping D G A u i fs R Sd Sr ->
     forall Sd' Sr', Agree A u Sd Sd' Sr Sr' -> pftyping D G A u i fs R Sd' Sr') /\
  (forall D G A u w Ts T i ars Sd Sr, parms D G A u w Ts T i ars Sd Sr ->
     forall Sd' Sr', Agree A u Sd Sd' Sr Sr' -> parms D G A u w Ts T i ars Sd' Sr').
Proof.
  apply ptyping_mutind; intros; unfold at_ty, pars_at in *;
    try (econstructor; fin; fail);
    try (match goal with Lv : atoms |- _ => eapply P_Abs_annotated with (L := Lv); fin end; fail);
    try (match goal with Lv : atoms |- _ => eapply P_Let_annotated with (L := Lv); fin end; fail);
    try (match goal with Lv : atoms |- _ => eapply P_LetMono_annotated with (L := Lv); fin end; fail);
    try (match goal with Lv : atoms |- _ => eapply P_Letrec with (L := Lv); fin end; fail);
    try (match goal with Lv : atoms |- _ => eapply PA_cons with (L := Lv); fin end; fail).
  - (* P_Var_annotated *)
    apply P_Var_annotated with (s := s) (st := st) (sr := sr); try assumption; unfold at_ty; [ agree_at | ].
    intros w0 Hg. destruct (c w0 Hg) as [Hc1 Hc2]. destruct H as [Hd Hr]. split.
    + intros p r Hpr. rewrite <- (Hd (p ++ u, r)) by (left; apply under_app).
      rewrite <- (Hd (p ++ w0, r)) by exact (Reads_def _ _ _ _ _ _ Hg). apply Hc1, Hpr.
    + intros p r Hpr. rewrite <- (Hr (p ++ u, r)) by (left; apply under_app).
      rewrite <- (Hr (p ++ w0, r)) by exact (Reads_def _ _ _ _ _ _ Hg). apply Hc2, Hpr.
  - (* P_Obj *)
    apply P_Obj with (Rt := Rt); [ eauto | | assumption | agree_at | unfold at_ty; agree_at ].
    apply (pmeths_local Sd); [ assumption | intros q Hq; apply (proj1 H0); left; exact Hq ].
  - (* P_ConvD *)
    set (Sd2 := fun q => if gpos_eq_dec q (u, ro_ty) then Sd' q else Sd'0 q).
    apply P_ConvD with (T := T) (Sd' := Sd2); try assumption.
    + apply H. split; [ | exact (proj2 H0) ]. intros q Hq. unfold Sd2.
      destruct (gpos_eq_dec q (u, ro_ty)) as [->|Hne]; [ reflexivity | ].
      rewrite (e0 q Hne). exact (proj1 H0 q Hq).
    + intros q Hq. unfold Sd2. destruct (gpos_eq_dec q (u, ro_ty)); [ contradiction | reflexivity ].
    + unfold at_ty in *. agree_at.
  - (* P_Con *)
    apply P_Con; [ assumption | eauto using Agree_child | | unfold at_ty in *; agree_at ].
    match goal with Hp : forall j, Sd (u, ro_par j) = _ |- _ =>
      intros j; rewrite <- (Hp j); symmetry; exact (Agree_here _ _ _ _ _ _ _ H0) end.
  - (* P_Match *)
    apply P_Match with (Ts := Ts); [ eauto using Agree_child | assumption | eauto | | unfold at_ty in *; agree_at ].
    match goal with Hp : forall j, Sd (u, ro_par j) = _, Hg : Agree _ _ _ _ _ _ |- _ =>
      intros j; rewrite <- (Hp j); symmetry; exact (Agree_here _ _ _ _ _ _ _ Hg) end.
Qed.

Lemma ptyping_local : forall D G A u e T Sd Sr Sd' Sr', ptyping_annotated D G A u e T Sd Sr ->
  Agree A u Sd Sd' Sr Sr' -> ptyping_annotated D G A u e T Sd' Sr'.
Proof. intros. exact (proj1 ptyping_local_mut _ _ _ _ _ _ _ _ H _ _ H0). Qed.
