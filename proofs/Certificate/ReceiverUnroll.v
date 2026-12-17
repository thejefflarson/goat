(* A method receiver the certificate checker accepts is [unroll_eq] to a function from the
   shared row (ADR 0044; docs/design/vtyping-audit.md).

   The checker decides the receiver by unrolling a leading [mu] at most [n] times and then
   comparing the argument of the arrow with the shared record by [teq].  [unroll_receiver] is that
   function, clause for clause as [unroll_receiver] in [cert/src/spec.rs], with its [teq] the
   decision of [cert/src/spec.rs] ([teq_dec_receiver_unroll]: equal types or equal canonical forms).
   [unroll_receiver_unroll_eq] says it implies [unroll_eq]; the converse fails, because [unroll_eq]
   can also unroll inside the argument and the result.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Rows.
Require Import Goat.Certificate.CanonicalForms.

Definition teq_dec_receiver_unroll (A B : typ) : Prop := A = B \/ canon_typ A = canon_typ B.

Fixpoint unroll_receiver (n : nat) (T : typ) (Rs : row) {struct n} : Prop :=
  match T with
  | typ_Arrow A _ => teq_dec_receiver_unroll A (typ_Record Rs)
  | typ_Mu B =>
      match n with
      | 0 => False
      | S m => unroll_receiver m (open_typ 0 T B) Rs
      end
  | _ => False
  end.

Lemma teq_dec_teq : forall A B, teq_dec_receiver_unroll A B -> teq A B.
Proof.
  intros A B [E | E].
  - subst. apply teq_refl.
  - apply canon_teq. exact E.
Qed.

Theorem unroll_receiver_unroll_eq : forall n T Rs,
  unroll_receiver n T Rs ->
  exists Rr, unroll_eq n T (typ_Arrow (typ_Record Rs) Rr).
Proof.
  induction n as [| m IH]; intros T Rs H; destruct T; cbn [unroll_receiver] in H;
    try contradiction.
  - exists T2. apply UE_arrow.
    + apply UE_teq. apply teq_dec_teq. exact H.
    + apply UE_teq. apply teq_refl.
  - exists T2. apply UE_arrow.
    + apply UE_teq. apply teq_dec_teq. exact H.
    + apply UE_teq. apply teq_refl.
  - destruct (IH _ _ H) as [Rr U]. exists Rr.
    change (S m) with (S 0 + m).
    eapply UE_trans; [apply UE_unfold | exact U].
Qed.
