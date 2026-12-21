(* Unrolling equality and the shared receiver of a record's methods. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Types.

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
