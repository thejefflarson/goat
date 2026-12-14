(* What statement A assumes of the row unifier (docs/adr/0044, amendment 2026-12-11).

   Coq no longer proves that [unify_tD] is most general on rows with entries of uncertain
   presence.  [UnifierMostGeneral] says it, in the shape of [unify_tD_complete_full]
   (GoatCompleteRfRows.v) with its premise that every entry is read present widened to an
   admissibility class: the witness reads each entry present or absent ([psA]), an absent
   entry's rest lacks its label ([ldT]), its field has the sort its row asks ([af]), the
   entries the rows' alignment pairs agree in their fields when one is read absent
   ([RowsAgree]), and the witness unifies the inputs ([teqD]).  The Verus proofs of the
   real unifier carry the claim (proofs/verus/README.md, the D5 table).

   The predicates and the package [PkgF] live here so that they outlive the row
   induction that first used them.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Stdlib.Lists.List.

(* ---- the admissibility class ---- *)

(* Every presence of an entry is sent to [Unit] or [Bool]; the field of an absent entry is in the
   fragment whatever its image ([req_absf] makes it free). *)
Fixpoint psA (S : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => psA S A /\ psA S B
  | typ_Record R => psAr S R
  | typ_Grp _ A => psA S A
  | _ => True
  end
with psAr (S : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => psA S T /\ psAr S R'
  | row_Maybe _ P T R' => (apT S P = typ_Unit \/ apT S P = typ_Bool) /\ psA S T /\ psAr S R'
  | _ => True
  end.

(* Every entry [S] makes absent has a rest [D] says lacks its label: the side condition of
   [req_abs]. *)
Fixpoint ldT (D : denv) (S : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => ldT D S A /\ ldT D S B
  | typ_Record R => ldR D S R
  | typ_Grp _ A => ldT D S A
  | _ => True
  end
with ldR (D : denv) (S : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => ldT D S T /\ ldR D S R'
  | row_Maybe l P T R' =>
      (is_abs (apT S P) = true -> rlacksD D l R' = true) /\ ldT D S T /\ ldR D S R'
  | _ => True
  end.

(* An entry [S] makes absent keeps a field of the sort the row's kind asks, which is
   [Eq] at the most (the kinds in the fragment are [Any] and [Eq]). *)
Fixpoint af (DT : denv) (S : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => af DT S A /\ af DT S B
  | typ_Record R => afr DT S R
  | typ_Grp _ A => af DT S A
  | _ => True
  end
with afr (DT : denv) (S : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => af DT S T /\ afr DT S R'
  | row_Maybe _ P T R' => (is_abs (apT S P) = true -> sat DT k_Eq (apT S T)) /\ af DT S T /\ afr DT S R'
  | _ => True
  end.

(* The row kinds keep their lacks sets and their sorts are [Any] or [Eq]: a row
   variable's sort is pushed onto the presence variables of the rows it is bound to,
   and a presence variable's image [Unit] satisfies exactly these two sorts.  This is
   the Numeric presence hypothesis, on the rows: a row of sort [Numeric] or [Literal]
   is not in the fragment. *)
Definition DrowA (D : denv) : Prop :=
  forall r, rk_sort (drk D r) = k_Any \/ rk_sort (drk D r) = k_Eq.

(* A type variable of sort [Numeric] or [Quot] is not sent to a record.  A record is
   [Numeric] or [Quot] only through its fields, and the presence variables of its
   entries would be pushed to that sort by [bind_prop], where [Unit] does not satisfy
   it.  Record division, which [/] allows on records, is outside the fragment: a
   [Quot] atom is never sent to a record. *)
Definition NNA (D : denv) (S : sub) : Prop :=
  forall y, NQ (D y) -> forall R, sT S y <> typ_Record R.

(* What the sorts of the environment ask of a substitution, beyond [KR]. *)
Definition DsrtA (D : denv) (S : sub) : Prop := DrowA D /\ NNA D S.

(* ---- the shape of the inputs ---- *)

(* The labels along a row's spine, an entry of uncertain presence included. *)
Fixpoint spine (R : row) {struct R} : list label :=
  match R with
  | row_Empty | row_Var _ => nil
  | row_Ext l _ R' => l :: spine R'
  | row_Maybe l _ _ R' => l :: spine R'
  end.

(* No label repeats on any record spine of [T]; a row's rest may be any variable.  It is read
   syntactically, with no [D], and a field's type is checked with a fresh spine. *)
Fixpoint nodupT (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => nodupT A /\ nodupT B
  | typ_Record R => NoDup (spine R) /\ nodupR R
  | typ_Grp _ A => nodupT A
  | _ => True
  end
with nodupR (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => nodupT T /\ nodupR R'
  | row_Maybe _ _ T R' => nodupT T /\ nodupR R'
  | _ => True
  end.

(* ---- rows agree ---- *)

(* The entries of one label, in order, each with whether its presence reads [Bool], and its field. *)
Fixpoint rents (l : label) (R : row) {struct R} : list (bool * typ) :=
  match R with
  | row_Empty | row_Var _ => nil
  | row_Ext l' T R' => if Nat.eqb l l' then (false, T) :: rents l R' else rents l R'
  | row_Maybe l' P T R' => if Nat.eqb l l' then (is_abs P, T) :: rents l R' else rents l R'
  end.

Definition other_shape (A B : typ) : Prop :=
  match A, B with
  | typ_Arrow _ _, typ_Arrow _ _ => False
  | typ_Record _, typ_Record _ => False
  | _, _ => True
  end.

(* [AgT A B]: the entries of one label that the two rows' alignment pairs (the k-th entry of the
   label on each side), at any depth, have [teqD]-equal fields whenever one of the pair is read
   absent.  The walk enters the fields of entries read absent too, whatever the outer presences,
   and a tag group is not entered.  The pairing is that of [hco] in differential/rowfuzz. *)
Inductive AgT : typ -> typ -> Prop :=
  | AgArrow : forall A1 A2 B1 B2, AgT A1 B1 -> AgT A2 B2 -> AgT (typ_Arrow A1 A2) (typ_Arrow B1 B2)
  | AgRecord : forall R1 R2, (forall l, AgL (rents l R1) (rents l R2)) -> AgT (typ_Record R1) (typ_Record R2)
  | AgOther : forall A B, other_shape A B -> AgT A B
with AgL : list (bool * typ) -> list (bool * typ) -> Prop :=
  | AgNilL : forall ys, AgL nil ys
  | AgNilR : forall xs, AgL xs nil
  | AgLive : forall A B xs ys, AgT A B -> AgL xs ys -> AgL ((false, A) :: xs) ((false, B) :: ys)
  | AgDeadL : forall A B xs ys, teqD d_any A B -> AgT A B -> AgL xs ys -> AgL ((true, A) :: xs) ((false, B) :: ys)
  | AgDeadR : forall A B xs ys, teqD d_any A B -> AgT A B -> AgL xs ys -> AgL ((false, A) :: xs) ((true, B) :: ys)
  | AgDead : forall A B xs ys, teqD d_any A B -> AgT A B -> AgL xs ys -> AgL ((true, A) :: xs) ((true, B) :: ys).

(* Two entries with one label that the rows' alignment pairs, at least one read absent, have
   [teqD]-equal fields under [Sg].  It is [hco] of differential/rowfuzz without its scalar-clash
   disjunct. *)
Definition RowsAgree (Sg : sub) (T1 T2 : typ) : Prop := AgT (apT Sg T1) (apT Sg T2).

(* ---- the re-choice ---- *)

(* [p] stands in [T], as a type or a row variable. *)
Fixpoint occT (p : atom) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Var q => q = p
  | typ_Arrow A B => occT p A \/ occT p B
  | typ_Record R => occR p R
  | typ_Grp _ A => occT p A
  | typ_Mu A => occT p A
  | _ => False
  end
with occR (p : atom) (R : row) {struct R} : Prop :=
  match R with
  | row_Empty => False
  | row_Var q => q = p
  | row_Ext _ T R' => occT p T \/ occR p R'
  | row_Maybe _ P T R' => occT p P \/ occT p T \/ occR p R'
  end.

(* Every occurrence of [p] in [T], as a type or a row variable, is where [Sg] reads it dead:
   inside a field of an entry whose presence [Sg] reads [Bool].  [d] says the walk is already
   inside such a place.  The walk is over [T] itself, not [apT Sg T], because a re-choice changes
   the atoms that stand in [T], not those inside the images [Sg] gives its variables. *)
Fixpoint deadT (Sg : sub) (p : atom) (d : Prop) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Var q => q = p -> d
  | typ_Arrow A B => deadT Sg p d A /\ deadT Sg p d B
  | typ_Record R => deadR Sg p d R
  | typ_Grp _ A => deadT Sg p d A
  | typ_Mu A => deadT Sg p d A
  | _ => True
  end
with deadR (Sg : sub) (p : atom) (d : Prop) (R : row) {struct R} : Prop :=
  match R with
  | row_Var q => q = p -> d
  | row_Ext _ T R' => deadT Sg p d T /\ deadR Sg p d R'
  | row_Maybe _ P T R' =>
      deadT Sg p d P /\ deadT Sg p (d \/ is_abs (apT Sg P) = true) T /\ deadR Sg p d R'
  | _ => True
  end.

Definition deadOnly (Sg : sub) (p : atom) (T : typ) : Prop := deadT Sg p False T.

(* [Sg'] is [Sg] with any images at atoms that stand in [T1] or [T2] and only where [Sg] reads
   them dead (ADR 0044, amendment 2026-12-14). *)
Definition ReChoice (Sg Sg' : sub) (T1 T2 : typ) : Prop :=
  forall p, (sT Sg' p = sT Sg p /\ sR Sg' p = sR Sg p) \/
            ((occT p T1 \/ occT p T2) /\ deadOnly Sg p T1 /\ deadOnly Sg p T2).

(* ---- the package of a step ---- *)

Definition PkgD (DT : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  n <= n' /\ DOk D' n' /\ DrowW D' /\ KR D' DT S2 /\
  (forall x, old n x -> pf (sT s x) /\ atT n' (sT s x) /\ psA S2 (sT s x) /\
     teqD DT (sT Sg x) (apT S2 (sT s x))) /\
  (forall q, old n q -> prf (sR s q) /\ atR n' (sR s q) /\ psAr S2 (sR s q) /\
     reqD DT (sR Sg q) (apR S2 (sR s q))) /\
  Cov Sg S2.

Definition PkgE (DT : denv) (D : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  PkgD DT Sg n s D' n' S2 /\ kres D D' (sT s) /\ rkres D D' (sR s) /\
  (forall x, old n x -> ldT D' S2 (sT s x)) /\ (forall q, old n q -> ldR D' S2 (sR s q)).

Definition PkgF (DT : denv) (D : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  PkgE DT D Sg n s D' n' S2 /\
  (forall x, old n x -> af DT S2 (sT s x)) /\ (forall q, old n q -> afr DT S2 (sR s q)) /\
  DsrtA D' S2.

(* ---- the hypothesis ---- *)

(* [unify_tD_complete_full] with the premise that [Sg] reads every entry present widened to the
   admissibility class, and its conclusion up to a re-choice [Sg'] of [Sg] at atoms that matter
   only inside dead fields.  [PkgF] says [Sg'] factors through the step, the step only refines
   the environment, and the images of the old atoms meet the premises again at [S2] and [D'], so
   the next call meets them too.  [DOk] and [DsrtA] are premises because [PkgF] carries them. *)
Definition UnifierMostGeneral : Prop :=
  forall (D : denv) Sg T1 T2 n,
    DOk D n -> DsrtA D Sg -> KR D d_any Sg ->
    pf T1 -> pf T2 -> atT n T1 -> atT n T2 ->
    nodupT T1 -> nodupT T2 ->
    psA Sg T1 -> psA Sg T2 ->
    ldT D Sg T1 -> ldT D Sg T2 ->
    af d_any Sg T1 -> af d_any Sg T2 ->
    RowsAgree Sg T1 T2 ->
    teqD d_any (apT Sg T1) (apT Sg T2) ->
    exists s D' n' S2 Sg',
      Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\
      ReChoice Sg Sg' T1 T2 /\
      teqD d_any (apT Sg' T1) (apT Sg T1) /\
      teqD d_any (apT Sg' T2) (apT Sg T2) /\
      PkgF d_any D Sg' n s D' n' S2.

(* [RowsAgree] asks nothing of two present entries' fields and rejects a dead field that
   disagrees with the entry it is paired with. *)
Example rowsagree_live_free :
  RowsAgree sid (typ_Record (row_Ext 0 typ_Int row_Empty)) (typ_Record (row_Ext 0 typ_Bool row_Empty)).
Proof.
  unfold RowsAgree, apT. simpl. apply AgRecord. intros l. simpl. destruct (Nat.eqb l 0).
  - apply AgLive; [ apply AgOther; exact I | apply AgNilL ].
  - apply AgNilL.
Qed.

Example rowsagree_rejects_dead_clash :
  ~ RowsAgree sid (typ_Record (row_Maybe 0 typ_Bool typ_Int row_Empty))
                  (typ_Record (row_Maybe 0 typ_Bool typ_Bool row_Empty)).
Proof.
  unfold RowsAgree, apT. simpl. intros H. inversion H as [ | R1 R2 Hl | A B Hs ]; subst.
  - specialize (Hl 0). simpl in Hl. inversion Hl; subst.
    match goal with Heq : teqD _ _ _ |- _ => apply teqD_thead in Heq; simpl in Heq; discriminate Heq end.
  - exact Hs.
Qed.

Example rowsagree_accepts_dead_agreement :
  RowsAgree sid (typ_Record (row_Maybe 0 typ_Bool typ_Int row_Empty))
                (typ_Record (row_Ext 0 typ_Int row_Empty)).
Proof.
  unfold RowsAgree, apT. simpl. apply AgRecord. intros l. simpl. destruct (Nat.eqb l 0).
  - apply AgDeadL; [ apply teqD_refl | apply AgOther; exact I | apply AgNilL ].
  - apply AgNilL.
Qed.

(* The counterexample of #1021, against [{a: v, b: v}]: [y] is no presence atom, the unifier binds
   it to [Bool], and [Sg] reads it [Int] inside a field [Sg] reads absent.  [Sg] with [y] read
   [Bool] is a re-choice. *)
Example rechoice_dead_field_var : forall Sg v r q y,
  v <> y -> r <> y -> q <> y -> sT Sg r = typ_Bool ->
  ReChoice Sg (Sub (fun x => if Atom.eq_dec x y then typ_Bool else sT Sg x) (sR Sg))
    (typ_Record (row_Ext 0 (typ_Var v) (row_Ext 1 (typ_Var v) row_Empty)))
    (typ_Record (row_Ext 0 (typ_Record (row_Maybe 2 (typ_Var r) (typ_Var y) row_Empty))
                (row_Ext 1 (typ_Record (row_Maybe 2 (typ_Var q) typ_Bool row_Empty)) row_Empty))).
Proof.
  intros Sg v r q y Hv Hr Hq HSr p. destruct (Atom.eq_dec p y) as [-> | Hp].
  - right. unfold deadOnly. simpl.
    split; [ right; left; right; left; reflexivity | ].
    split; repeat split; intros; subst; try contradiction; auto.
    right. unfold apT. simpl. rewrite HSr. reflexivity.
  - left. simpl. destruct (Atom.eq_dec p y); [ contradiction | split; reflexivity ].
Qed.
