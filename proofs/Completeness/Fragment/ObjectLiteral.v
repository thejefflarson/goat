(* Completeness of algorithm W, stage 7.10b: the object literal in the fragment
   (docs/archive/phase7-proof-plan.md; ADR 0034, ADR 0037).

   [T_Obj] types a record literal with a method field when every method's type
   equals, up to unrolling, a function from the shared receiver [Rs], the
   literal's own row [R] with a tail [Rt] (ADR 0034 decision 2).  The receiver
   holds the method's own entry, so the method's type has to contain itself:
   the method is typed through a recursive type, and the equality needs an
   [UE_unfold] or [UE_fold] step.  [meths_flat] is [meths_shared] with the
   unrolling taken out: the method's type is [teq] to the function, which is
   what the fragment's types ([pf]: no recursive type) can reach.  [sz] counts
   a type's constructors, treating an absent entry as nothing, and [teq] keeps
   it, so a type [teq] to a function from a record that holds the type itself
   would be bigger than itself.  [meths_flat_no_meth] is that argument: a
   literal whose methods meet the shared receiver without unrolling has no
   method field.

   So every object literal [typing] accepts is outside the fragment, and the
   place where it leaves is the recursive type.  What is not proved is the
   inversion that would let the fragment's own premise be [unroll_eq] itself:
   two types of the fragment that are [unroll_eq] are [teq] (ADR 0034's proof
   addendum names the same missing lemma).  Until it is, the fragment's rule
   carries [meths_flat], and statement B takes the rest.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Stdlib.micromega.Lia.

(* ---- the size of a type, which [teq] keeps ---- *)

Definition bw (P : typ) (n : nat) : nat :=
  match P with typ_Bool => 0 | _ => n end.

Fixpoint sz (T : typ) {struct T} : nat :=
  match T with
  | typ_Arrow A B => S (sz A + sz B)
  | typ_Record R => S (srow R)
  | typ_Mu B => S (sz B)
  | typ_Grp _ A => S (sz A)
  | _ => 1
  end
with srow (R : row) {struct R} : nat :=
  match R with
  | row_Ext _ T R' => sz T + srow R'
  | row_Maybe _ P T R' => bw P (sz T) + srow R'
  | _ => 0
  end.

Lemma teq_bw : forall P P' n, teq P P' -> bw P n = bw P' n.
Proof.
  intros P P' n H. apply teq_thead in H.
  destruct P, P'; simpl in H |- *; try discriminate; reflexivity.
Qed.

Lemma teq_req_sz :
  (forall T T', teq T T' -> sz T = sz T') /\ (forall R R', req R R' -> srow R = srow R').
Proof.
  apply (teq_req_mutind (fun T T' _ => sz T = sz T') (fun R R' _ => srow R = srow R'));
    intros; simpl; try reflexivity; try lia;
    match goal with
    | Ht : teq ?a ?b |- context [bw ?a _] => rewrite (teq_bw a b _ Ht)
    end;
    try match goal with
    | Hs : sz ?a = sz ?b |- context [bw _ (sz ?a)] => rewrite Hs
    end; lia.
Qed.

Lemma teq_sz : forall T T', teq T T' -> sz T = sz T'.
Proof. exact (proj1 teq_req_sz). Qed.

(* ---- a method that meets the shared receiver without unrolling ---- *)

Inductive meths_flat (Rs : row) : fields -> row -> Prop :=
 | MF_nil : meths_flat Rs fs_nil row_Empty
 | MF_cons : forall l e fs T R,
     meths_flat Rs fs R -> meths_flat Rs (fs_cons l e fs) (row_Ext l T R)
 | MF_meth : forall l e fs T R Rr,
     teq T (typ_Arrow (typ_Record Rs) Rr) ->
     meths_flat Rs fs R -> meths_flat Rs (fs_meth l e fs) (row_Ext l T R).

Lemma meths_flat_shared : forall Rs fs R, meths_flat Rs fs R -> meths_shared Rs fs R.
Proof.
  intros Rs fs R H. induction H.
  - apply MS_nil.
  - apply MS_cons. exact IHmeths_flat.
  - eapply MS_meth with (n := 0); [ apply UE_teq; exact H | exact IHmeths_flat ].
Qed.

Lemma srow_tail_with : forall R Rt, srow R <= srow (row_tail_with R Rt).
Proof.
  induction R as [ | | l T R IH | l P T R IH ]; intros Rt; simpl; try lia.
  - specialize (IH Rt). lia.
  - specialize (IH Rt). lia.
Qed.

Lemma meths_flat_no_meth_gen : forall Rs fs R,
  meths_flat Rs fs R -> srow R <= srow Rs -> no_meth fs = true.
Proof.
  intros Rs fs R H. induction H; intros Hle; simpl in *.
  - reflexivity.
  - apply IHmeths_flat. lia.
  - exfalso. rewrite (teq_sz _ _ H) in Hle. simpl in Hle. lia.
Qed.

Theorem meths_flat_no_meth : forall R Rt fs,
  meths_flat (row_tail_with R Rt) fs R -> no_meth fs = true.
Proof.
  intros R Rt fs H. apply (meths_flat_no_meth_gen _ _ _ H). apply srow_tail_with.
Qed.

(* ---- the fields of a literal, read without their markers ---- *)

Lemma no_meth_plain_object_literal : forall fs, no_meth fs = true -> fs_plain fs = fs.
Proof.
  induction fs as [ | l e fs IH | l e fs IH ]; simpl; intros H; try reflexivity; try discriminate.
  rewrite (IH H). reflexivity.
Qed.

Lemma field_typing_unplain : forall D G fs R,
  field_typing D G (fs_plain fs) R -> field_typing D G fs R.
Proof.
  intros D G fs. induction fs as [ | l e fs IH | l e fs IH ]; simpl; intros R H; try exact H.
  - inversion H; subst. apply FT_cons; auto.
  - inversion H; subst. apply FT_meth; auto.
Qed.
