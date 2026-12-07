(* Loops among a program's own equations, and statement A's hypothesis over
   them (docs/design/phase7-proof-plan.md, 7.8bf as amended, slice S2).

   [gsimT ax] is the least congruence on generator terms containing the
   equations [ax], closed under decomposition of arrows, records and groups,
   under reading a row by label, and under eta ([sR_eta]: a row is its entry
   at any label followed by its rest there), which the rewrite step of W
   needs when it splits a row variable.  A held triple is live when the rule
   equations alone do not make its presence [Bool]; only live triples join
   the equality, and only they can be demanded absent.  A loop presence is
   the presence of a live triple whose field returns to itself through one
   or more steps into a type: an arrow's parts, a group's arguments, or a
   record's field under a presence that is not [Bool].

   Like GoatLoops.v, nothing here mentions algorithm W. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatLoops.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Operators.
Import ListNotations.

Section Sim.

Variable ax : gty -> gty -> Prop.

Inductive gsimT : gty -> gty -> Prop :=
  | sT_ax : forall A B, ax A B -> gsimT A B
  | sT_refl : forall A, gsimT A A
  | sT_sym : forall A B, gsimT A B -> gsimT B A
  | sT_trans : forall A B C, gsimT A B -> gsimT B C -> gsimT A C
  | sT_arrow : forall A B A' B', gsimT A A' -> gsimT B B' -> gsimT (gt_Arrow A B) (gt_Arrow A' B')
  | sT_record : forall R R', gsimR R R' -> gsimT (gt_Record R) (gt_Record R')
  | sT_grp : forall w A A', gsimT A A' -> gsimT (gt_Grp w A) (gt_Grp w A')
  | sT_fld : forall R R' l, gsimR R R' -> gsimT (gfld R l) (gfld R' l)
  | sT_pres : forall R R' l, gsimR R R' -> gsimT (gpres R l) (gpres R' l)
  | sT_arrow_l : forall A B A' B', gsimT (gt_Arrow A B) (gt_Arrow A' B') -> gsimT A A'
  | sT_arrow_r : forall A B A' B', gsimT (gt_Arrow A B) (gt_Arrow A' B') -> gsimT B B'
  | sT_grp_arg : forall w A A', gsimT (gt_Grp w A) (gt_Grp w A') -> gsimT A A'
  | sT_pres_ext : forall l T R, gsimT (gpres (gw_Ext l T R) l) gt_Unit
  | sT_fld_ext : forall l T R, gsimT (gfld (gw_Ext l T R) l) T
  | sT_pres_maybe : forall l P T R, gsimT (gpres (gw_Maybe l P T R) l) P
  | sT_fld_maybe : forall l P T R, gsimT (gfld (gw_Maybe l P T R) l) T
  | sT_pres_ext_o : forall l l' T R, l <> l' -> gsimT (gpres (gw_Ext l' T R) l) (gpres R l)
  | sT_fld_ext_o : forall l l' T R, l <> l' -> gsimT (gfld (gw_Ext l' T R) l) (gfld R l)
  | sT_pres_maybe_o : forall l l' P T R, l <> l' -> gsimT (gpres (gw_Maybe l' P T R) l) (gpres R l)
  | sT_fld_maybe_o : forall l l' P T R, l <> l' -> gsimT (gfld (gw_Maybe l' P T R) l) (gfld R l)
  | sT_pres_empty : forall l, gsimT (gpres gw_Empty l) gt_Bool
  | sT_pres_rest : forall R l, gsimT (gpres (grest R l) l) gt_Bool
  | sT_pres_rest_o : forall R l l', l <> l' -> gsimT (gpres (grest R l') l) (gpres R l)
  | sT_fld_rest_o : forall R l l', l <> l' -> gsimT (gfld (grest R l') l) (gfld R l)
with gsimR : grow -> grow -> Prop :=
  | sR_refl : forall R, gsimR R R
  | sR_sym : forall R R', gsimR R R' -> gsimR R' R
  | sR_trans : forall R1 R2 R3, gsimR R1 R2 -> gsimR R2 R3 -> gsimR R1 R3
  | sR_ext : forall l T T' R R', gsimT T T' -> gsimR R R' -> gsimR (gw_Ext l T R) (gw_Ext l T' R')
  | sR_maybe : forall l P P' T T' R R', gsimT P P' -> gsimT T T' -> gsimR R R' ->
      gsimR (gw_Maybe l P T R) (gw_Maybe l P' T' R')
  | sR_rest : forall R R' l, gsimR R R' -> gsimR (grest R l) (grest R' l)
  | sR_record : forall R R', gsimT (gt_Record R) (gt_Record R') -> gsimR R R'
  | sR_rest_ext : forall R l l' T, l <> l' -> gsimR (grest (gw_Ext l' T R) l) (gw_Ext l' T (grest R l))
  | sR_rest_maybe : forall R l l' P T, l <> l' ->
      gsimR (grest (gw_Maybe l' P T R) l) (gw_Maybe l' P T (grest R l))
  | sR_eta : forall R l, gsimR R (gw_Maybe l (gpres R l) (gfld R l) (grest R l)).

Scheme gsimT_ind' := Induction for gsimT Sort Prop
  with gsimR_ind' := Induction for gsimR Sort Prop.
Combined Scheme gsim_mutind from gsimT_ind', gsimR_ind'.

(* [T] contains [S] in one step. *)
Inductive gstep : gty -> gty -> Prop :=
  | st_arrow_l : forall T S A B, gsimT T (gt_Arrow A B) -> gsimT S A -> gstep T S
  | st_arrow_r : forall T S A B, gsimT T (gt_Arrow A B) -> gsimT S B -> gstep T S
  | st_grp : forall T S w A, gsimT T (gt_Grp w A) -> gsimT S A -> gstep T S
  | st_fld : forall T S R l, gsimT T (gt_Record R) -> gsimT S (gfld R l) ->
      ~ gsimT (gpres R l) gt_Bool -> gstep T S.

End Sim.

Definition ax_hard (E : geqs) (A B : gty) : Prop := In (A, B) (hard E).

Definition live (E : geqs) (P : gty) : Prop := ~ gsimT (ax_hard E) P gt_Bool.

Definition ax_live (E : geqs) (A B : gty) : Prop :=
  In (A, B) (hard E) \/ exists P, In (P, A, B) (held E) /\ live E P.

Definition gsim (E : geqs) : gty -> gty -> Prop := gsimT (ax_live E).

Definition loop_pres (E : geqs) (P : gty) : Prop :=
  exists F V, In (P, F, V) (held E) /\ live E P /\ clos_trans _ (gstep (ax_live E)) F F.

(* Reading a generator term through the types a derivation chose at each
   position.  A row that does not show label [l] reads it absent. *)
Fixpoint rpres (l : label) (R : row) : typ :=
  match R with
  | row_Empty | row_Var _ => typ_Bool
  | row_Ext l' _ R' => if Nat.eqb l l' then typ_Unit else rpres l R'
  | row_Maybe l' P _ R' => if Nat.eqb l l' then P else rpres l R'
  end.

Fixpoint rfld (l : label) (R : row) : typ :=
  match R with
  | row_Empty | row_Var _ => typ_Unit
  | row_Ext l' T R' | row_Maybe l' _ T R' => if Nat.eqb l l' then T else rfld l R'
  end.

Fixpoint rdrop (l : label) (R : row) : row :=
  match R with
  | row_Empty | row_Var _ => R
  | row_Ext l' T R' => if Nat.eqb l l' then R' else row_Ext l' T (rdrop l R')
  | row_Maybe l' P T R' => if Nat.eqb l l' then R' else row_Maybe l' P T (rdrop l R')
  end.

Section Gev.

Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Fixpoint gevT (A : gty) : typ :=
  match A with
  | gt_Int => typ_Int
  | gt_Float => typ_Float
  | gt_Bool => typ_Bool
  | gt_Unit => typ_Unit
  | gt_String => typ_String
  | gt_Arrow A B => typ_Arrow (gevT A) (gevT B)
  | gt_Record R => typ_Record (gevR R)
  | gt_Var p => Sd p
  | gt_Grp w A => typ_Grp w (gevT A)
  | gfld R l => rfld l (gevR R)
  | gpres R l => rpres l (gevR R)
  end
with gevR (R : grow) : row :=
  match R with
  | gw_Empty => row_Empty
  | gw_Var p => Sr p
  | gw_Ext l T R => row_Ext l (gevT T) (gevR R)
  | gw_Maybe l P T R => row_Maybe l (gevT P) (gevT T) (gevR R)
  | grest R l => rdrop l (gevR R)
  end.

End Gev.

(* Statement A's one named hypothesis: every loop presence of the program is
   absent in the derivation's choice. *)
Definition CutLoops (e : exp) (Sd : gpos -> typ) (Sr : gpos -> row) : Prop :=
  forall P, loop_pres (cgen_prog e) P -> gevT Sd Sr P = typ_Bool.

Definition LoopFree (e : exp) : Prop := forall P, ~ loop_pres (cgen_prog e) P.

Lemma cutloops_of_loopfree : forall e Sd Sr, LoopFree e -> CutLoops e Sd Sr.
Proof. intros e Sd Sr H P HP. exfalso. exact (H P HP). Qed.

(* Two types whose outermost constructors are different scalars, other than
   [Int] against [Float].  Only scalars: W's [clash] gives a variable a head
   only against a scalar its sort refuses, so a field that is a variable in W
   against an arrow or a record fails the field call without a clash, and the
   derivation cannot see which fields are variables in W.  [Int] against
   [Float] is not a clash: a literal's type in W is a [Literal] variable that
   unifies with [Float], while [typing] gives the literal [Int]. *)
Definition thead (A : typ) : option nat :=
  match A with
  | typ_Int => Some 0
  | typ_Float => Some 1
  | typ_Bool => Some 2
  | typ_Unit => Some 3
  | typ_String => Some 4
  | _ => None
  end.

Definition head_clash (A B : typ) : Prop :=
  match thead A, thead B with
  | Some a, Some b => a <> b /\ ~ (a <= 1 /\ b <= 1)
  | _, _ => False
  end.

(* Statement A's second named hypothesis (owner, 2026-12-07: W and the
   checker keep refusing this case).  Two live held triples whose fields the
   program's equality joins are two entries of one label that W may meet.  When
   the derivation makes the first absent, the values the two spreads hold must
   have the same type or types with different heads: values whose types agree
   at the head and differ below it are what neither W nor the checker accepts
   in an entry both decide absent. *)
Definition HeadClashOnly (e : exp) (Sd : gpos -> typ) (Sr : gpos -> row) : Prop :=
  forall P1 F1 V1 P2 F2 V2,
    In (P1, F1, V1) (held (cgen_prog e)) -> In (P2, F2, V2) (held (cgen_prog e)) ->
    live (cgen_prog e) P1 -> live (cgen_prog e) P2 -> gsim (cgen_prog e) F1 F2 ->
    gevT Sd Sr P1 = typ_Bool ->
    teqD d_any (gevT Sd Sr V1) (gevT Sd Sr V2) \/ head_clash (gevT Sd Sr V1) (gevT Sd Sr V2).

(* No two live held triples have fields the program's equality joins.  It
   reads the program alone, like [LoopFree]. *)
Definition JoinFree (e : exp) : Prop :=
  forall P1 F1 V1 P2 F2 V2,
    In (P1, F1, V1) (held (cgen_prog e)) -> In (P2, F2, V2) (held (cgen_prog e)) ->
    live (cgen_prog e) P1 -> live (cgen_prog e) P2 -> gsim (cgen_prog e) F1 F2 ->
    (P1, F1, V1) = (P2, F2, V2).

Lemma headclash_of_agree : forall e Sd Sr,
  (forall P1 F1 V1 P2 F2 V2,
     In (P1, F1, V1) (held (cgen_prog e)) -> In (P2, F2, V2) (held (cgen_prog e)) ->
     live (cgen_prog e) P1 -> live (cgen_prog e) P2 -> gsim (cgen_prog e) F1 F2 ->
     gevT Sd Sr P1 = typ_Bool -> teqD d_any (gevT Sd Sr V1) (gevT Sd Sr V2)) ->
  HeadClashOnly e Sd Sr.
Proof.
  intros e Sd Sr H P1 F1 V1 P2 F2 V2 H1 H2 L1 L2 Hs Hb. left. exact (H _ _ _ _ _ _ H1 H2 L1 L2 Hs Hb).
Qed.

Lemma headclash_of_joinfree : forall e Sd Sr, JoinFree e -> HeadClashOnly e Sd Sr.
Proof.
  intros e Sd Sr H. apply headclash_of_agree.
  intros P1 F1 V1 P2 F2 V2 H1 H2 L1 L2 Hs _.
  pose proof (H _ _ _ _ _ _ H1 H2 L1 L2 Hs) as E. inversion E; subst. apply teqD_refl.
Qed.

(* ------------------------------------------------------------------ *)
(* A program whose equations have a finite solution has no loop.  The    *)
(* solutions are finite trees whose records are total maps from labels   *)
(* to a presence and a field, so an absent entry keeps its field.        *)
(* ------------------------------------------------------------------ *)

Inductive sty : Type :=
  | SInt
  | SFloat
  | SBool
  | SUnit
  | SString
  | SArrow (A B : sty)
  | SRec (pres fld : label -> sty)
  | SGrp (w : gdecl) (A : sty).

(* Equality of solutions, pointwise on records (no functional
   extensionality). *)
Fixpoint seq (X Y : sty) {struct X} : Prop :=
  match X, Y with
  | SInt, SInt | SFloat, SFloat | SBool, SBool | SUnit, SUnit | SString, SString => True
  | SArrow A B, SArrow A' B' => seq A A' /\ seq B B'
  | SRec p f, SRec p' f' => forall l, seq (p l) (p' l) /\ seq (f l) (f' l)
  | SGrp w A, SGrp w' A' => w = w' /\ seq A A'
  | _, _ => False
  end.

Lemma seq_refl : forall X, seq X X.
Proof. induction X; simpl; auto. Qed.

Lemma seq_sym : forall X Y, seq X Y -> seq Y X.
Proof.
  induction X; destruct Y; simpl; try tauto.
  - intros [H1 H2]. auto.
  - intros Hq l. destruct (Hq l). auto.
  - intros [-> Hq]. auto.
Qed.

Lemma seq_trans : forall X Y Z, seq X Y -> seq Y Z -> seq X Z.
Proof.
  induction X; destruct Y; destruct Z; simpl; try tauto.
  - intros [H1 H2] [H3 H4]. eauto.
  - intros H1 H2 l. destruct (H1 l), (H2 l). eauto.
  - intros [-> H1] [-> H2]. eauto.
Qed.

Section Model.

Variable sv : gpos -> sty.
Variable rp rf : gpos -> label -> sty.

Fixpoint mT (A : gty) : sty :=
  match A with
  | gt_Int => SInt
  | gt_Float => SFloat
  | gt_Bool => SBool
  | gt_Unit => SUnit
  | gt_String => SString
  | gt_Arrow A B => SArrow (mT A) (mT B)
  | gt_Record R => SRec (fun l => fst (mR R l)) (fun l => snd (mR R l))
  | gt_Var p => sv p
  | gt_Grp w A => SGrp w (mT A)
  | gfld R l => snd (mR R l)
  | gpres R l => fst (mR R l)
  end
with mR (R : grow) (l : label) : sty * sty :=
  match R with
  | gw_Empty => (SBool, SUnit)
  | gw_Var p => (rp p l, rf p l)
  | gw_Ext l' T R' => if Nat.eqb l' l then (SUnit, mT T) else mR R' l
  | gw_Maybe l' P T R' => if Nat.eqb l' l then (mT P, mT T) else mR R' l
  | grest R' l' => if Nat.eqb l' l then (SBool, SUnit) else mR R' l
  end.

Definition rseq (R R' : grow) : Prop :=
  forall l, seq (fst (mR R l)) (fst (mR R' l)) /\ seq (snd (mR R l)) (snd (mR R' l)).

Variable ax : gty -> gty -> Prop.
Hypothesis Hax : forall A B, ax A B -> seq (mT A) (mT B).

Ltac sim_tac :=
  repeat (match goal with
  | H : ?a <> ?b |- context [Nat.eqb ?b ?a] => rewrite (proj2 (Nat.eqb_neq b a) (not_eq_sym H))
  | |- context [Nat.eqb ?a ?a] => rewrite Nat.eqb_refl
  | H : forall _ : label, _ |- context [mR _ ?k] => specialize (H k)
  | H : _ /\ _ |- _ => destruct H
  | |- _ /\ _ => split
  | |- forall _ : label, _ => intro
  | |- context [Nat.eqb ?a ?b] =>
      let E := fresh in destruct (Nat.eqb a b) eqn:E; [ apply Nat.eqb_eq in E; subst | ]
  end; cbn [fst snd] in * );
  first [ exact I | apply seq_refl | assumption | apply seq_sym; assumption
        | eapply seq_trans; eassumption | apply Hax; assumption | contradiction | congruence ].

Lemma gsim_sound :
  (forall A B, gsimT ax A B -> seq (mT A) (mT B)) /\
  (forall R R', gsimR ax R R' -> rseq R R').
Proof.
  apply (gsim_mutind ax (fun A B _ => seq (mT A) (mT B)) (fun R R' _ => rseq R R'));
    unfold rseq; cbn [mT mR seq]; intros; sim_tac.
Qed.

End Model.

Inductive isub : sty -> sty -> Prop :=
  | is_arrow_l : forall A B, isub A (SArrow A B)
  | is_arrow_r : forall A B, isub B (SArrow A B)
  | is_rec_p : forall p f l, isub (p l) (SRec p f)
  | is_rec_f : forall p f l, isub (f l) (SRec p f)
  | is_grp : forall w A, isub A (SGrp w A).

Lemma isub_seq : forall C Y Y', isub C Y -> seq Y Y' -> exists C', isub C' Y' /\ seq C C'.
Proof.
  intros C Y Y' Hs Hq. destruct Hs; destruct Y'; cbn in Hq; try contradiction.
  - destruct Hq. eexists; split; [ apply is_arrow_l | eauto ].
  - destruct Hq. eexists; split; [ apply is_arrow_r | eauto ].
  - destruct (Hq l). eexists; split; [ apply is_rec_p | eauto ].
  - destruct (Hq l). eexists; split; [ apply is_rec_f | eauto ].
  - destruct Hq. eexists; split; [ apply is_grp | eauto ].
Qed.

Lemma tsub_seq : forall C Y Y', clos_trans _ isub C Y -> seq Y Y' ->
  exists C', clos_trans _ isub C' Y' /\ seq C C'.
Proof.
  intros C Y Y' H. revert Y'. induction H as [C Y H|C M Y H1 IH1 H2 IH2]; intros Y' Hq.
  - destruct (isub_seq _ _ _ H Hq) as [C' [? ?]]. exists C'. split; [ constructor | ]; auto.
  - destruct (IH2 _ Hq) as [M' [HM HqM]]. destruct (IH1 _ HqM) as [C' [HC HqC]].
    exists C'. split; [ econstructor 2; eauto | exact HqC ].
Qed.

Lemma tsub_last : forall Z Y, clos_trans _ isub Z Y ->
  exists C, isub C Y /\ clos_refl_trans _ isub Z C.
Proof.
  intros Z Y H. induction H as [Z Y H|Z M Y H1 _ _ [C [HC Hrt]]].
  - exists Z. split; [ exact H | apply rt_refl ].
  - exists C. split; [ exact HC | ]. apply rt_trans with M; [ | exact Hrt ].
    clear - H1. induction H1; [ apply rt_step | eapply rt_trans ]; eauto.
Qed.

Lemma t_rt : forall b c, clos_refl_trans _ isub b c ->
  forall a, clos_trans _ isub a b -> clos_trans _ isub a c.
Proof.
  intros b c H. induction H; intros a Ha; auto.
  econstructor 2; [ exact Ha | constructor; exact H ].
Qed.

(* No solution is equal to a proper part of itself. *)
Lemma no_cycle : forall Y Z, clos_trans _ isub Z Y -> ~ seq Z Y.
Proof.
  induction Y as [| | | | |A IHA B IHB|p IHp f IHf|w A IHA]; intros Z HZ Hq;
    destruct (tsub_last _ _ HZ) as [C [HC Hrt]];
    destruct (isub_seq _ _ _ HC (seq_sym _ _ Hq)) as [C' [HC' HqC]];
    assert (Ht : clos_trans _ isub C' C)
      by (apply (t_rt _ _ Hrt); constructor; exact HC');
    inversion HC; subst.
  - exact (IHA _ Ht (seq_sym _ _ HqC)).
  - exact (IHB _ Ht (seq_sym _ _ HqC)).
  - exact (IHp _ _ Ht (seq_sym _ _ HqC)).
  - exact (IHf _ _ Ht (seq_sym _ _ HqC)).
  - exact (IHA _ Ht (seq_sym _ _ HqC)).
Qed.

Lemma step_below : forall sv rp rf ax,
  (forall A B, ax A B -> seq (mT sv rp rf A) (mT sv rp rf B)) ->
  forall T S, gstep ax T S -> exists C, isub C (mT sv rp rf T) /\ seq (mT sv rp rf S) C.
Proof.
  intros sv rp rf ax Hax T S Hs. destruct (gsim_sound sv rp rf ax Hax) as [HT _].
  destruct Hs as [T S A B H1 H2|T S A B H1 H2|T S w A H1 H2|T S R l H1 H2 _];
    apply HT in H1; apply HT in H2; cbn [mT] in H1, H2.
  - destruct (isub_seq _ _ _ (is_arrow_l (mT sv rp rf A) (mT sv rp rf B)) (seq_sym _ _ H1)) as [C [? ?]].
    exists C. split; [ auto | eapply seq_trans; eauto ].
  - destruct (isub_seq _ _ _ (is_arrow_r (mT sv rp rf A) (mT sv rp rf B)) (seq_sym _ _ H1)) as [C [? ?]].
    exists C. split; [ auto | eapply seq_trans; eauto ].
  - destruct (isub_seq _ _ _ (is_grp w (mT sv rp rf A)) (seq_sym _ _ H1)) as [C [? ?]].
    exists C. split; [ auto | eapply seq_trans; eauto ].
  - destruct (isub_seq _ _ _
      (is_rec_f (fun l => fst (mR sv rp rf R l)) (fun l => snd (mR sv rp rf R l)) l)
      (seq_sym _ _ H1)) as [C [? ?]].
    exists C. split; [ auto | eapply seq_trans; eauto ].
Qed.

Lemma walk_below : forall sv rp rf ax,
  (forall A B, ax A B -> seq (mT sv rp rf A) (mT sv rp rf B)) ->
  forall T S, clos_trans _ (gstep ax) T S ->
  exists Z, clos_trans _ isub Z (mT sv rp rf T) /\ seq (mT sv rp rf S) Z.
Proof.
  intros sv rp rf ax Hax T S H. induction H as [T S H|T M S H1 IH1 H2 IH2].
  - destruct (step_below _ _ _ _ Hax _ _ H) as [C [? ?]]. exists C. split; [ constructor | ]; auto.
  - destruct IH1 as [Z1 [HZ1 Hq1]]. destruct IH2 as [Z2 [HZ2 Hq2]].
    destruct (tsub_seq _ _ _ HZ2 Hq1) as [Z [HZ Hq]].
    exists Z. split; [ econstructor 2; eauto | eapply seq_trans; eauto ].
Qed.

(* [loopfree_of_solution]: an assignment that satisfies every rule equation
   and every live held equation of [cgen e] leaves [e] without a loop. *)
Theorem loopfree_of_solution : forall e sv rp rf,
  (forall A B, ax_live (cgen_prog e) A B -> seq (mT sv rp rf A) (mT sv rp rf B)) ->
  LoopFree e.
Proof.
  intros e sv rp rf Hax P [F [V [_ [_ Hw]]]].
  destruct (walk_below _ _ _ _ Hax _ _ Hw) as [Z [HZ Hq]].
  exact (no_cycle _ _ HZ (seq_sym _ _ Hq)).
Qed.
