(* Equal canonical forms are [teq] (ADR 0044; docs/design/vtyping-audit.md).

   The certificate checker decides [teq] by comparing canonical forms: each row's
   entries in label order (equal labels keep their order) and a present [Maybe]
   entry_canonical_forms written as the field it is.  [canon_typ] and [canon_row] are that
   function, clause for clause as [canon_typ] and [canon_row] in
   [cert/src/spec.rs].  [canon_teq] says a type is [teq] to its canonical form,
   so two types with one canonical form are [teq]: the decision accepts only
   pairs the relation relates.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Stdlib.Arith.PeanoNat.
From Stdlib Require Import Lia.

Inductive entry_canonical_forms : Set :=
  | E_ext (l : label) (T : typ)
  | E_maybe (l : label) (P T : typ).

Definition entry_label (e : entry_canonical_forms) : label :=
  match e with E_ext l _ => l | E_maybe l _ _ => l end.

Definition entry_row (e : entry_canonical_forms) (R : row) : row :=
  match e with
  | E_ext l T => row_Ext l T R
  | E_maybe l P T => row_Maybe l P T R
  end.

(* Puts [e] ahead of the first entry_canonical_forms whose label is not smaller. *)
Fixpoint ins (e : entry_canonical_forms) (R : row) {struct R} : row :=
  match R with
  | row_Ext l2 T R' =>
      if Nat.ltb l2 (entry_label e) then row_Ext l2 T (ins e R') else entry_row e R
  | row_Maybe l2 P T R' =>
      if Nat.ltb l2 (entry_label e) then row_Maybe l2 P T (ins e R') else entry_row e R
  | _ => entry_row e R
  end.

Fixpoint canon_typ (T : typ) {struct T} : typ :=
  match T with
  | typ_Arrow A B => typ_Arrow (canon_typ A) (canon_typ B)
  | typ_Record R => typ_Record (canon_row R)
  | typ_Mu B => typ_Mu (canon_typ B)
  | typ_Grp w A => typ_Grp w (canon_typ A)
  | _ => T
  end
with canon_row (R : row) {struct R} : row :=
  match R with
  | row_Ext l T R' => ins (E_ext l (canon_typ T)) (canon_row R')
  | row_Maybe l P T R' =>
      let P2 := canon_typ P in
      let T2 := canon_typ T in
      ins (if is_unit P2 then E_ext l T2 else E_maybe l P2 T2) (canon_row R')
  | _ => R
  end.

Lemma ins_req : forall e R, req (entry_row e R) (ins e R).
Proof.
  intros e R. induction R as [| r | l2 T R IH | l2 P T R IH]; cbn [ins];
    try apply req_refl.
  - destruct (Nat.ltb l2 (entry_label e)) eqn:E; [| apply req_refl].
    apply Nat.ltb_lt in E.
    destruct e as [l T0 | l P0 T0]; cbn [entry_label entry_row] in *.
    + eapply req_trans.
      * apply req_swap. lia.
      * apply req_head; [apply teq_refl | exact IH].
    + eapply req_trans.
      * apply req_swap_em. lia.
      * apply req_head; [apply teq_refl | exact IH].
  - destruct (Nat.ltb l2 (entry_label e)) eqn:E; [| apply req_refl].
    apply Nat.ltb_lt in E.
    destruct e as [l T0 | l P0 T0]; cbn [entry_label entry_row] in *.
    + eapply req_trans.
      * apply req_sym. apply req_swap_em. lia.
      * apply req_maybe; [apply teq_refl | apply teq_refl | exact IH].
    + eapply req_trans.
      * apply req_swap_mm. lia.
      * apply req_maybe; [apply teq_refl | apply teq_refl | exact IH].
Qed.

Lemma canon_teq_mut :
  (forall T, teq T (canon_typ T)) /\ (forall R, req R (canon_row R)).
Proof.
  apply typ_row_mutind; cbn [canon_typ canon_row]; intros;
    try apply teq_refl; try apply req_refl.
  - apply teq_arrow; assumption.
  - apply teq_rec; assumption.
  - apply teq_mu; assumption.
  - apply teq_grp; assumption.
  - eapply req_trans; [| apply ins_req].
    apply req_head; assumption.
  - destruct (is_unit (canon_typ T1)) eqn:U.
    + destruct (canon_typ T1) eqn:C; try discriminate.
      eapply req_trans; [| apply ins_req]. cbn [entry_row].
      eapply req_trans; [apply req_maybe; [exact H | exact H0 | exact H1] |].
      apply req_pre.
    + eapply req_trans; [| apply ins_req]. cbn [entry_row].
      apply req_maybe; assumption.
Qed.

Theorem canon_teq : forall T T', canon_typ T = canon_typ T' -> teq T T'.
Proof.
  intros T T' E.
  apply teq_trans with (T2 := canon_typ T); [apply canon_teq_mut |].
  rewrite E. apply teq_sym. apply canon_teq_mut.
Qed.
