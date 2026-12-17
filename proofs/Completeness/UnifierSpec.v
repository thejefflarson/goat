(* What statement A assumes of the row unifier (docs/adr/0044, amendment 2026-12-11).

   Coq no longer proves that [unify_tD] is most general on rows with entries of uncertain
   presence.  [UnifierMostGeneral] says it, in the shape of [unify_tD_complete_full]
   (Completeness/Unifier/RecordRows.v) with its premise that every entry is read present widened to an
   admissibility class: the witness reads each entry present or absent ([psA_unifier_spec]), an absent
   entry's rest lacks its label ([ldT]), its field has the sort its row asks ([af]), the
   entries the rows' alignment pairs agree in their fields when one is read absent ([RowsAgree]),
   so do the entries that meet only through a shared variable, up to a re-choice
   ([MeetsAgree]), and the witness unifies the inputs ([teqD]).  It splits in two
   ([unifier_most_general_of_parts]).  The Verus proofs of the real unifier restate the part on
   inputs with no entry of uncertain presence and no tag group, or a variable against a
   non-record ([UnifierMostGeneralCertain]; proofs/verus/README.md, the D5 table).  The rest
   ([UnifierMostGeneralUncertain]) is proved nowhere.

   The predicates and the package [PkgF] live here so that they outlive the row
   induction that first used them.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.UnifySound.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.Sorts.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Stdlib.Lists.List.

(* ---- the admissibility class ---- *)

(* Every presence of an entry is sent to [Unit] or [Bool]; the field of an absent entry is in the
   fragment whatever its image ([req_absf] makes it free). *)
Fixpoint psA_unifier_spec (S : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => psA_unifier_spec S A /\ psA_unifier_spec S B
  | typ_Record R => psAr_unifier_spec S R
  | typ_Grp _ A => psA_unifier_spec S A
  | _ => True
  end
with psAr_unifier_spec (S : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => psA_unifier_spec S T /\ psAr_unifier_spec S R'
  | row_Maybe _ P T R' => (apT S P = typ_Unit \/ apT S P = typ_Bool) /\ psA_unifier_spec S T /\ psAr_unifier_spec S R'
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

(* The labels along a row's spine_unifier_spec, an entry of uncertain presence included. *)
Fixpoint spine_unifier_spec (R : row) {struct R} : list label :=
  match R with
  | row_Empty | row_Var _ => nil
  | row_Ext l _ R' => l :: spine_unifier_spec R'
  | row_Maybe l _ _ R' => l :: spine_unifier_spec R'
  end.

(* No label repeats on any record spine_unifier_spec of [T]; a row's rest may be any variable.  It is read
   syntactically, with no [D], and a field's type is checked with a fresh spine_unifier_spec. *)
Fixpoint nodupT (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => nodupT A /\ nodupT B
  | typ_Record R => NoDup (spine_unifier_spec R) /\ nodupR R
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

(* ---- the pairs the inputs meet ---- *)

Fixpoint rtail_unifier_spec (R : row) {struct R} : row :=
  match R with
  | row_Ext _ _ R' => rtail_unifier_spec R'
  | row_Maybe _ _ _ R' => rtail_unifier_spec R'
  | _ => R
  end.

(* [R] less its first entry labeled [l]. *)
Fixpoint rless (l : label) (R : row) {struct R} : row :=
  match R with
  | row_Ext l' T R' => if Nat.eqb l l' then R' else row_Ext l' T (rless l R')
  | row_Maybe l' P T R' => if Nat.eqb l l' then R' else row_Maybe l' P T (rless l R')
  | _ => R
  end.

(* [R2] less one entry of each label for each entry of [R1]. *)
Fixpoint rdrop_unifier_spec (R1 R2 : row) {struct R1} : row :=
  match R1 with
  | row_Ext l _ R1' => rdrop_unifier_spec R1' (rless l R2)
  | row_Maybe l _ _ R1' => rdrop_unifier_spec R1' (rless l R2)
  | _ => R2
  end.

(* [R] less the entries whose label [D] says [q] lacks: W settles such an entry absent and does
   not hand it to [q]. *)
Fixpoint rkeep (D : denv) (q : atom) (R : row) {struct R} : row :=
  match R with
  | row_Ext l T R' => if rk_lacks (drk D q) l then rkeep D q R' else row_Ext l T (rkeep D q R')
  | row_Maybe l P T R' => if rk_lacks (drk D q) l then rkeep D q R' else row_Maybe l P T (rkeep D q R')
  | _ => R
  end.

(* Every entry of [R1] has a partner in [R2], or [R2]'s end takes none of it.  Then [R1]'s row
   variable meets exactly [R2] less [R1]'s entries; otherwise both row variables meet rows that
   end in one fresh variable, which no pair of the inputs names. *)
Definition covered (D : denv) (R1 R2 : row) : Prop :=
  forall l, length (rents l R1) <= length (rents l R2) \/ rtail_unifier_spec R2 = row_Empty \/
            exists q, rtail_unifier_spec R2 = row_Var q /\ rk_lacks (drk D q) l = true.

(* Two types that meet a junction meet each other: W binds it to the first and unifies the
   second with that binding. *)
Definition junction (T : typ) : Prop :=
  match T with
  | typ_Var _ => True
  | typ_Record (row_Var _) => True
  | _ => False
  end.

(* [Meets D T1 T2 A B]: unifying [T1] with [T2] unifies [A] with [B], read over the inputs and
   [D]'s lacks alone, not over [Sg] or W's run.  The k-th entries of one label in two rows meet,
   live or dead, and a row's variable meets the other row less the entries the first row lists
   and the labels the variable lacks.  A tag group and a recursive type are not entered, as [AgT]
   does not enter them. *)
Inductive Meets (D : denv) (T1 T2 : typ) : typ -> typ -> Prop :=
  | MeTop : Meets D T1 T2 T1 T2
  | MeSym : forall A B, Meets D T1 T2 A B -> Meets D T1 T2 B A
  | MeJunction : forall A J B, junction J -> Meets D T1 T2 A J -> Meets D T1 T2 J B -> Meets D T1 T2 A B
  | MeArrowL : forall A1 A2 B1 B2,
      Meets D T1 T2 (typ_Arrow A1 A2) (typ_Arrow B1 B2) -> Meets D T1 T2 A1 B1
  | MeArrowR : forall A1 A2 B1 B2,
      Meets D T1 T2 (typ_Arrow A1 A2) (typ_Arrow B1 B2) -> Meets D T1 T2 A2 B2
  | MeEntry : forall R1 R2 l k b1 A b2 B,
      Meets D T1 T2 (typ_Record R1) (typ_Record R2) ->
      nth_error (rents l R1) k = Some (b1, A) -> nth_error (rents l R2) k = Some (b2, B) ->
      Meets D T1 T2 A B
  | MeTail : forall R1 R2 q,
      Meets D T1 T2 (typ_Record R1) (typ_Record R2) -> rtail_unifier_spec R1 = row_Var q -> covered D R1 R2 ->
      Meets D T1 T2 (typ_Record (row_Var q)) (typ_Record (rkeep D q (rdrop_unifier_spec R1 R2))).

(* ---- the re-choice ---- *)

(* [p] stands in [T], as a type or a row variable. *)
Fixpoint occT_unifier_spec (p : atom) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Var q => q = p
  | typ_Arrow A B => occT_unifier_spec p A \/ occT_unifier_spec p B
  | typ_Record R => occR_unifier_spec p R
  | typ_Grp _ A => occT_unifier_spec p A
  | typ_Mu A => occT_unifier_spec p A
  | _ => False
  end
with occR_unifier_spec (p : atom) (R : row) {struct R} : Prop :=
  match R with
  | row_Empty => False
  | row_Var q => q = p
  | row_Ext _ T R' => occT_unifier_spec p T \/ occR_unifier_spec p R'
  | row_Maybe _ P T R' => occT_unifier_spec p P \/ occT_unifier_spec p T \/ occR_unifier_spec p R'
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
            ((occT_unifier_spec p T1 \/ occT_unifier_spec p T2) /\ deadOnly Sg p T1 /\ deadOnly Sg p T2).

(* Some re-choice of [Sg] makes every pair the inputs meet agree.  An optional field keeps one type
   whether or not it is present, so two entries that meet through a shared variable agree even
   where [Sg]'s image of the variable drops them; the re-choice lets a witness differ from an
   agreeing one at atoms it reads only in dead fields (ADR 0044, amendment 2026-12-14, second
   part). *)
Definition MeetsAgree (D : denv) (Sg : sub) (T1 T2 : typ) : Prop :=
  exists Sg', ReChoice Sg Sg' T1 T2 /\ forall A B, Meets D T1 T2 A B -> AgT (apT Sg' A) (apT Sg' B).

(* ---- the package of a step ---- *)

Definition PkgD (DT : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  n <= n' /\ DOk D' n' /\ DrowW D' /\ KR D' DT S2 /\
  (forall x, old n x -> pf (sT s x) /\ atT n' (sT s x) /\ psA_unifier_spec S2 (sT s x) /\
     teqD DT (sT Sg x) (apT S2 (sT s x))) /\
  (forall q, old n q -> prf (sR s q) /\ atR n' (sR s q) /\ psAr_unifier_spec S2 (sR s q) /\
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
   the next call meets them too.  [DOk] and [DsrtA] are premises because [PkgF] carries them.
   [C] restricts the inputs. *)
Definition UnifierMostGeneralOn (C : typ -> typ -> Prop) : Prop :=
  forall (D : denv) Sg T1 T2 n, C T1 T2 ->
    DOk D n -> DsrtA D Sg -> KR D d_any Sg ->
    pf T1 -> pf T2 -> atT n T1 -> atT n T2 ->
    nodupT T1 -> nodupT T2 ->
    psA_unifier_spec Sg T1 -> psA_unifier_spec Sg T2 ->
    ldT D Sg T1 -> ldT D Sg T2 ->
    af d_any Sg T1 -> af d_any Sg T2 ->
    RowsAgree Sg T1 T2 -> MeetsAgree D Sg T1 T2 ->
    teqD d_any (apT Sg T1) (apT Sg T2) ->
    exists s D' n' S2 Sg',
      Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\
      ReChoice Sg Sg' T1 T2 /\
      teqD d_any (apT Sg' T1) (apT Sg T1) /\
      teqD d_any (apT Sg' T2) (apT Sg T2) /\
      PkgF d_any D Sg' n s D' n' S2.

Definition UnifierMostGeneral : Prop := UnifierMostGeneralOn (fun _ _ => True).

(* ---- the part the Verus theorem restates, and the part nothing proves ---- *)

(* [T] holds no entry of uncertain presence, no tag group and no recursive type.  It is the
   Verus class [xf_t] (unify/src/plain.rs) read over Rocq's types; a tag group is excluded whole,
   since the checker writes one as a variant or, when it is recursive, as a recursive type, and
   no audit row maps [typ_Grp] to either. *)
Fixpoint certainT (T : typ) {struct T} : bool :=
  match T with
  | typ_Arrow A B => certainT A && certainT B
  | typ_Record R => certainR R
  | typ_Grp _ _ | typ_Mu _ => false
  | _ => true
  end
with certainR (R : row) {struct R} : bool :=
  match R with
  | row_Ext _ T R' => certainT T && certainR R'
  | row_Maybe _ _ _ _ => false
  | _ => true
  end.

(* [X] is a variable and [T] is neither that variable nor a record: the first disjunct of the
   Verus [mg_arm]. *)
Definition bindsTo (X T : typ) : bool :=
  match X, T with
  | typ_Var x, typ_Var y => if Atom.eq_dec x y then false else true
  | typ_Var _, typ_Record _ => false
  | typ_Var _, _ => true
  | _, _ => false
  end.

(* The inputs whose step the Verus theorem restates ([most_general], [mg_arm]). *)
Definition verusClass (T1 T2 : typ) : bool :=
  bindsTo T1 T2 || bindsTo T2 T1 || (certainT T1 && certainT T2).

(* What the Verus theorem carries, through the audit of proofs/verus/README.md. *)
Definition UnifierMostGeneralCertain : Prop :=
  UnifierMostGeneralOn (fun T1 T2 => verusClass T1 T2 = true).

(* The gap (ADR 0044, amendment 2026-12-14, fourth part): two inputs, neither a variable against
   a non-record, one of which holds an entry of uncertain presence or a tag group.  Neither Rocq
   nor Verus proves it; [differential/rowfuzz] tests it. *)
Definition UnifierMostGeneralUncertain : Prop :=
  UnifierMostGeneralOn (fun T1 T2 => verusClass T1 T2 = false).

Lemma unifier_most_general_of_parts :
  UnifierMostGeneralCertain -> UnifierMostGeneralUncertain -> UnifierMostGeneral.
Proof.
  unfold UnifierMostGeneral, UnifierMostGeneralCertain, UnifierMostGeneralUncertain,
    UnifierMostGeneralOn.
  intros HC HU D Sg T1 T2 n _.
  destruct (verusClass T1 T2) eqn:Hc; [ exact (HC D Sg T1 T2 n Hc) | exact (HU D Sg T1 T2 n Hc) ].
Qed.

(* The gap is not empty: an entry of uncertain presence against an extension of its label. *)
Example uncertain_entry_in_gap : forall p a,
  verusClass (typ_Record (row_Maybe 0 (typ_Var p) (typ_Var a) row_Empty))
             (typ_Record (row_Ext 0 typ_Int row_Empty)) = false.
Proof. reflexivity. Qed.

(* A variable against a type holding such an entry is in the Verus class: the bind arm. *)
Example uncertain_entry_bound : forall x p a,
  verusClass (typ_Var x) (typ_Arrow (typ_Record (row_Maybe 0 (typ_Var p) (typ_Var a) row_Empty)) typ_Int)
  = true.
Proof. reflexivity. Qed.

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

(* The counterexample of #1021 against [{a: v, b: v, c: y}]: the two [l] entries both meet [v],
   so they meet each other, and [Sg] reads both absent with fields [Bool] and [Int].  No
   re-choice helps, since [r], [q] and [y] each stand where [Sg] reads them live.  [RowsAgree]
   admits [Sg]; [MeetsAgree] excludes it. *)
Example meetsagree_excludes_live_copy : forall D Sg v r q y w,
  sT Sg r = typ_Bool -> sT Sg q = typ_Bool -> sT Sg y = typ_Bool ->
  ~ MeetsAgree D Sg
    (typ_Record (row_Ext 0 (typ_Var v) (row_Ext 1 (typ_Var v) (row_Ext 2 (typ_Var y) row_Empty))))
    (typ_Record (row_Ext 0 (typ_Record (row_Maybe 3 (typ_Var r) (typ_Var y) row_Empty))
                (row_Ext 1 (typ_Record (row_Maybe 3 (typ_Var q) typ_Int row_Empty))
                (row_Ext 2 (typ_Var w) row_Empty)))).
Proof.
  intros D Sg v r q y w HSr HSq HSy (Sg' & Hre & H).
  assert (Hlive : forall p, (p = r \/ p = q \/ p = y) -> sT Sg' p = sT Sg p).
  { intros p Hp. destruct (Hre p) as [[Hs _] | (_ & Hd1 & Hd2)]; [ exact Hs | exfalso ].
    unfold deadOnly in Hd1, Hd2. simpl in Hd1, Hd2.
    destruct Hp as [-> | [-> | ->]]; decompose [and] Hd1; decompose [and] Hd2;
      match goal with Hx : ?x = ?x -> False |- _ => exact (Hx eq_refl) end. }
  pose (A := typ_Record (row_Maybe 3 (typ_Var r) (typ_Var y) row_Empty)).
  pose (B := typ_Record (row_Maybe 3 (typ_Var q) typ_Int row_Empty)).
  pose (R1 := row_Ext 0 (typ_Var v) (row_Ext 1 (typ_Var v) (row_Ext 2 (typ_Var y) row_Empty))).
  pose (R2 := row_Ext 0 A (row_Ext 1 B (row_Ext 2 (typ_Var w) row_Empty))).
  assert (Ha : Meets D (typ_Record R1) (typ_Record R2) (typ_Var v) A)
    by exact (MeEntry _ _ _ R1 R2 0 0 false (typ_Var v) false A (MeTop _ _ _) eq_refl eq_refl).
  assert (Hb : Meets D (typ_Record R1) (typ_Record R2) (typ_Var v) B)
    by exact (MeEntry _ _ _ R1 R2 1 0 false (typ_Var v) false B (MeTop _ _ _) eq_refl eq_refl).
  assert (Hab : Meets D (typ_Record R1) (typ_Record R2) A B)
    by exact (MeJunction _ _ _ A (typ_Var v) B I (MeSym _ _ _ _ _ Ha) Hb).
  specialize (H A B Hab). unfold A, B, apT in H. simpl in H.
  rewrite (Hlive r (or_introl eq_refl)), (Hlive q (or_intror (or_introl eq_refl))),
    (Hlive y (or_intror (or_intror eq_refl))), HSr, HSq, HSy in H.
  inversion H as [ | R3 R4 Hl | A' B' Hs ]; subst.
  - specialize (Hl 3). simpl in Hl.
    inversion Hl; subst;
      match goal with Heq : teqD _ _ _ |- _ => apply teqD_thead in Heq; simpl in Heq; discriminate Heq end.
  - exact Hs.
Qed.
