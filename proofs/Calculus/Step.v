(* Small-step call-by-value reduction. *)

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

(* ================================================================== *)
(* Small-step, call-by-value, left-to-right (section 6).                 *)
(* No local-closure side conditions: the soundness theorems quantify over  *)
(* well-typed terms, and every typeable term is locally closed            *)
(* (Goat.Soundness.Meta.typing_regular), so reduction need not re-assert it.  [open]   *)
(* is the capture-avoiding substitution of the single bound variable.       *)
(* ================================================================== *)

(* The field-wise operator on two records (ADR 0012): each field of the first
   record meets the first field of the second with its label, in the first
   record's order; the second record's field is then spent.  The result is a
   record of operator applications, which the field rules then evaluate, so a
   trap in one field is the record's trap.  Typing leaves nothing of the
   second record once the first is used up. *)
Inductive rec_zip (o : bop) : fields -> fields -> fields -> Prop :=
 | rz_nil : forall fs2, rec_zip o fs_nil fs2 fs_nil
 | rz_cons : forall l v1 r1 fs2 v2 rs,
     lookup_first l fs2 = Some v2 ->
     rec_zip o r1 (fs_drop l fs2) rs ->
     rec_zip o (fs_cons l v1 r1) fs2 (fs_cons l (e_bin v1 o v2) rs).

#[export] Hint Constructors rec_zip : core.

Inductive hstep {G : ctx} : exp -> exp -> Prop :=
 | st_beta : forall e v,
     value v ->
     @hstep G (e_app (e_abs e) v) (open_exp_wrt_exp e v)
 | st_app1 : forall e1 e1' e2,
     @hstep G e1 e1' -> @hstep G (e_app e1 e2) (e_app e1' e2)
 | st_app2 : forall v e2 e2',
     value v -> @hstep G e2 e2' -> @hstep G (e_app v e2) (e_app v e2')
 | st_letv : forall v e2,
     value v ->
     @hstep G (e_let v e2) (open_exp_wrt_exp e2 v)
 | st_let1 : forall e1 e1' e2,
     @hstep G e1 e1' -> @hstep G (e_let e1 e2) (e_let e1' e2)
 | st_letrec : forall fs e2,
     fn_group fs ->
     @hstep G (e_letrec fs e2)
       (open_exp_wrt_exp e2
          (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))))
 | st_proj : forall e e' l,
     @hstep G e e' -> @hstep G (e_proj e l) (e_proj e' l)
 | st_projrec : forall fs l v,
     rec_value fs -> lookup_first l fs = Some v ->
     @hstep G (e_proj (e_rec fs) l) v
 | st_rec : forall fs fs',
     @hstep_fields G fs fs' -> @hstep G (e_rec fs) (e_rec fs')
 | st_ite1 : forall e1 e1' e2 e3,
     @hstep G e1 e1' -> @hstep G (e_ite e1 e2 e3) (e_ite e1' e2 e3)
 | st_ite_true : forall e2 e3, @hstep G (e_ite e_true e2 e3) e2
 | st_ite_false : forall e2 e3, @hstep G (e_ite e_false e2 e3) e3
 | st_bin1 : forall e1 e1' o e2,
     @hstep G e1 e1' -> @hstep G (e_bin e1 o e2) (e_bin e1' o e2)
 | st_bin2 : forall v o e2 e2',
     value v -> @hstep G e2 e2' -> @hstep G (e_bin v o e2) (e_bin v o e2')
 | st_bin : forall v1 o v2 v,
     value v1 -> value v2 -> bin_step o v1 v2 v ->
     @hstep G (e_bin v1 o v2) v
 | st_binrec : forall fs1 o fs2 fs,
     kind o <> k_cmp -> rec_value fs1 -> rec_value fs2 -> rec_zip o (fs_plain fs1) (fs_plain fs2) fs ->
     @hstep G (e_bin (e_rec fs1) o (e_rec fs2)) (e_rec fs)
 | st_tofloat1 : forall e e', @hstep G e e' -> @hstep G (e_tofloat e) (e_tofloat e')
 | st_tofloat : forall z d, @hstep G (e_tofloat (e_num z)) (e_dec d)
 | st_tofloat_dec : forall d, @hstep G (e_tofloat (e_dec d)) (e_dec d)
 | st_spread1 : forall e1 e1' l e2,
     @hstep G e1 e1' -> @hstep G (e_spread e1 l e2) (e_spread e1' l e2)
 | st_spread2 : forall v1 l e2 e2',
     value v1 -> @hstep G e2 e2' -> @hstep G (e_spread v1 l e2) (e_spread v1 l e2')
 | st_spread : forall fs l v,
     rec_value fs -> value v ->
     @hstep G (e_spread (e_rec fs) l v) (e_rec (fs_plain (fs_set l v fs)))
 | st_restrict1 : forall e e' l,
     @hstep G e e' -> @hstep G (e_restrict e l) (e_restrict e' l)
 | st_restrict : forall fs l,
     rec_value fs -> @hstep G (e_restrict (e_rec fs) l) (e_rec (fs_plain (fs_drop l fs)))
 | st_fold1 : forall e e', @hstep G e e' -> @hstep G (e_fold e) (e_fold e')
 | st_unfold1 : forall e e', @hstep G e e' -> @hstep G (e_unfold e) (e_unfold e')
 | st_unfold_fold : forall v, value v -> @hstep G (e_unfold (e_fold v)) v
 | st_con1 : forall w tg e e', @hstep G e e' -> @hstep G (e_con w tg e) (e_con w tg e')
 | st_match1 : forall w e e' ars,
     @hstep G e e' -> @hstep G (e_match w e ars) (e_match w e' ars)
 | st_match_arm : forall w w' tg v ars body,
     value v -> arms_find tg ars = Some body ->
     @hstep G (e_match w (e_con w' tg v) ars) (open_exp_wrt_exp body v)
 | st_match_else : forall w w' tg v ars e0,
     value v -> arms_find tg ars = None -> arms_default ars = Some e0 ->
     @hstep G (e_match w (e_con w' tg v) ars) e0
 | st_host : forall x T v,
     binds x (sch_mono T) G -> host_ty T -> host_val T v ->
     @hstep G (e_fvar_f x) v
with hstep_fields {G : ctx} : fields -> fields -> Prop :=
 | stf_here : forall l e e' fs,
     @hstep G e e' -> @hstep_fields G (fs_cons l e fs) (fs_cons l e' fs)
 | stf_cons : forall l v fs fs',
     value v -> @hstep_fields G fs fs' -> @hstep_fields G (fs_cons l v fs) (fs_cons l v fs')
 | stf_meth_here : forall l e e' fs,
     @hstep G e e' -> @hstep_fields G (fs_meth l e fs) (fs_meth l e' fs)
 | stf_meth_cons : forall l v fs fs',
     value v -> @hstep_fields G fs fs' -> @hstep_fields G (fs_meth l v fs) (fs_meth l v fs').

Notation step := (@hstep nil).
Notation step_fields := (@hstep_fields nil).

#[export] Hint Constructors hstep hstep_fields : core.

(* A runtime trap: the same evaluation order as [step], with the error
   rising out of the one operator that raises it.  Progress says a well-typed
   term is a value, steps, or traps. *)
Inductive htraps {G : ctx} : exp -> trap_kind -> Prop :=
 | tr_app1 : forall e1 e2 k, @htraps G e1 k -> @htraps G (e_app e1 e2) k
 | tr_app2 : forall v e2 k, value v -> @htraps G e2 k -> @htraps G (e_app v e2) k
 | tr_let1 : forall e1 e2 k, @htraps G e1 k -> @htraps G (e_let e1 e2) k
 | tr_proj : forall e l k, @htraps G e k -> @htraps G (e_proj e l) k
 | tr_rec : forall fs k, @htraps_fields G fs k -> @htraps G (e_rec fs) k
 | tr_ite1 : forall e1 e2 e3 k, @htraps G e1 k -> @htraps G (e_ite e1 e2 e3) k
 | tr_bin1 : forall e1 o e2 k, @htraps G e1 k -> @htraps G (e_bin e1 o e2) k
 | tr_bin2 : forall v o e2 k,
     value v -> @htraps G e2 k -> @htraps G (e_bin v o e2) k
 | tr_tofloat : forall e k, @htraps G e k -> @htraps G (e_tofloat e) k
 | tr_spread1 : forall e1 l e2 k, @htraps G e1 k -> @htraps G (e_spread e1 l e2) k
 | tr_spread2 : forall v1 l e2 k,
     value v1 -> @htraps G e2 k -> @htraps G (e_spread v1 l e2) k
 | tr_restrict : forall e l k, @htraps G e k -> @htraps G (e_restrict e l) k
 | tr_fold : forall e k, @htraps G e k -> @htraps G (e_fold e) k
 | tr_unfold : forall e k, @htraps G e k -> @htraps G (e_unfold e) k
 | tr_con : forall w tg e k, @htraps G e k -> @htraps G (e_con w tg e) k
 | tr_match : forall w e ars k, @htraps G e k -> @htraps G (e_match w e ars) k
 | tr_bin : forall v1 o v2 k,
     value v1 -> value v2 -> bin_trap o v1 v2 k -> @htraps G (e_bin v1 o v2) k
 | tr_host : forall x T,
     binds x (sch_mono T) G -> host_ty T ->
     @htraps G (e_fvar_f x) trap_host
with htraps_fields {G : ctx} : fields -> trap_kind -> Prop :=
 | trf_here : forall l e fs k, @htraps G e k -> @htraps_fields G (fs_cons l e fs) k
 | trf_cons : forall l v fs k,
     value v -> @htraps_fields G fs k -> @htraps_fields G (fs_cons l v fs) k
 | trf_meth_here : forall l e fs k, @htraps G e k -> @htraps_fields G (fs_meth l e fs) k
 | trf_meth_cons : forall l v fs k,
     value v -> @htraps_fields G fs k -> @htraps_fields G (fs_meth l v fs) k.


Notation traps := (@htraps nil).
Notation traps_fields := (@htraps_fields nil).

#[export] Hint Constructors htraps htraps_fields : core.

(* [unroll_eq n T T'] holds when T and T' are equal after at most [n]
   unrollings of a mu on either side, at any depth of the types.  Equality
   up to [teq] is free, and budgets add along a chain of equalities.  A
   reordering or a presence rewrite of rows is [req], which is free too.  There
   is no mu/mu congruence rule: two unequal mus are compared by unrolling. *)
Inductive unroll_eq : nat -> typ -> typ -> Prop :=
 | UE_teq : forall n T T', teq T T' -> unroll_eq n T T'
 | UE_trans : forall m n T1 T2 T3,
     unroll_eq m T1 T2 -> unroll_eq n T2 T3 -> unroll_eq (m + n) T1 T3
 | UE_unfold : forall n B, unroll_eq (S n) (typ_Mu B) (open_typ 0 (typ_Mu B) B)
 | UE_fold : forall n B, unroll_eq (S n) (open_typ 0 (typ_Mu B) B) (typ_Mu B)
 | UE_arrow : forall n T1 T1' T2 T2',
     unroll_eq n T1 T1' -> unroll_eq n T2 T2' ->
     unroll_eq n (typ_Arrow T1 T2) (typ_Arrow T1' T2')
 | UE_record : forall n R R', unroll_row n R R' -> unroll_eq n (typ_Record R) (typ_Record R')
 | UE_grp : forall n w T T', unroll_eq n T T' -> unroll_eq n (typ_Grp w T) (typ_Grp w T')
with unroll_row : nat -> row -> row -> Prop :=
 | UR_req : forall n R R', req R R' -> unroll_row n R R'
 | UR_trans : forall m n R1 R2 R3,
     unroll_row m R1 R2 -> unroll_row n R2 R3 -> unroll_row (m + n) R1 R3
 | UR_ext : forall n l T T' R R',
     unroll_eq n T T' -> unroll_row n R R' ->
     unroll_row n (row_Ext l T R) (row_Ext l T' R')
 | UR_maybe : forall n l P P' T T' R R',
     unroll_eq n P P' -> unroll_eq n T T' -> unroll_row n R R' ->
     unroll_row n (row_Maybe l P T R) (row_Maybe l P' T' R').

#[export] Hint Constructors unroll_eq unroll_row : core.

Scheme unroll_eq_ind' := Induction for unroll_eq Sort Prop
  with unroll_row_ind' := Induction for unroll_row Sort Prop.
Combined Scheme unroll_mutind from unroll_eq_ind', unroll_row_ind'.

(* The methods of a record literal share one receiver (ADR 0034 decision 2):
   the literal's own fields at their types, and a row [Rt] for what a use
   adds.  [row_tail_with R Rt] is [R] with [Rt] for its empty tail, and
   [meths_shared Rs fs R] says each method field of [fs], whose type in the
   row [R] is [T], is a function of that receiver [Rs], up to unrolling. *)
Fixpoint row_tail_with (R Rt : row) {struct R} : row :=
  match R with
  | row_Empty => Rt
  | row_Var a => row_Var a
  | row_Ext l T R' => row_Ext l T (row_tail_with R' Rt)
  | row_Maybe l P T R' => row_Maybe l P T (row_tail_with R' Rt)
  end.

Inductive meths_shared (Rs : row) : fields -> row -> Prop :=
 | MS_nil : meths_shared Rs fs_nil row_Empty
 | MS_cons : forall l e fs T R,
     meths_shared Rs fs R -> meths_shared Rs (fs_cons l e fs) (row_Ext l T R)
 | MS_meth : forall l e fs T R n Rr,
     unroll_eq n T (typ_Arrow (typ_Record Rs) Rr) ->
     meths_shared Rs fs R -> meths_shared Rs (fs_meth l e fs) (row_Ext l T R).

#[export] Hint Constructors meths_shared : core.
