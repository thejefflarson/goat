(* Completeness of algorithm W, stage 7.8da: the spine premise of the row-variable leaf,
   proved at the leaf (docs/design/phase7-proof-plan.md, slice (2) of 7.8cw).

   [row_var_bind] takes the spine route when [rocc_ex_row r R = true] and needs [R] to be
   a spine of entries for labels [r]'s kind lacks, ending in [r].  An occurrence that
   [rocc_ex_row] counts and that is not on the spine sits under entries the derivation
   reads present, so [Sg R] is larger than [Sg r] (sizes, [pos_size]); every spine entry
   is then read absent, and [ld] gives its label to the rest, whose tail is [r].

   [rocc_ex] counts any free occurrence inside a tag group's arguments, where the row cut
   does not enter, so the size argument needs one occurrence there that no optional entry
   hides.  [rgexR] says so for the groups [rocc_ex_row] reaches.  Without it the lemma is
   false: on [r ~ {l: G({k^p: {| r}} -> Unit)}] W refuses, and [p := Bool] unifies.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteBindN.

Fixpoint rgexT (r : atom) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => rgexT r A /\ rgexT r B
  | typ_Record R => rgexR r R
  | typ_Grp _ A => (AtomSetImpl.mem r (frv_typ A) = true -> rocc_ex r A = true) /\ rgexT r A
  | _ => True
  end
with rgexR (r : atom) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => rgexT r T /\ rgexR r R'
  | row_Maybe _ (typ_Var _) _ R' => rgexR r R'
  | row_Maybe _ P T R' => (is_abs P = false -> rgexT r T) /\ rgexR r R'
  | _ => True
  end.

Lemma rocc_ex_po : forall Sg r,
  (forall T, pf T -> psA Sg T -> rgexT r T -> rocc_ex r T = true -> po Sg (fun _ => False) (eq r) T) /\
  (forall R, prf R -> psAr Sg R -> rgexR r R -> rocc_ex_row r R = true -> por Sg (fun _ => False) (eq r) R).
Proof.
  intros Sg r. apply typ_row_mutind; cbn [pf prf psA psAr rgexT rgexR rocc_ex rocc_ex_row po por];
    try (intros; contradiction);
    try (intros; discriminate);
    try (intros; match goal with H : AtomSetImpl.mem _ _ = true |- _ =>
           apply AtomSetFacts.mem_iff in H; cbn [frv_typ frv_row] in H; clear -H; fsetdec end).
  - intros A IHA B IHB [HA HB] [PA PB] [GA GB] H. apply Bool.orb_true_iff in H as [H|H];
      [ left; exact (IHA HA PA GA H) | right; exact (IHB HB PB GB H) ].
  - intros R IH HR PR GR H. exact (IH HR PR GR H).
  - intros w A IH [HA _] PA [Gm GA] H. exact (IH HA PA GA (Gm H)).
  - intros l T IHT R IHR [HT HR] [PT PR] [GT GR] H. apply Bool.orb_true_iff in H as [H|H];
      [ left; exact (IHT HT PT GT H) | right; exact (IHR HR PR GR H) ].
  - intros l P _ T IHT R IHR [HP [HT HR]] [PP [PT PR]] G H.
    destruct (presA_shape Sg P HP PP) as [->|[->|(v & -> & _)]]; cbn [rgexR] in G.
    + destruct G as [GT GR]. change (rocc_ex r T || rocc_ex_row r R = true) in H. apply Bool.orb_true_iff in H as [H|H].
      * left. exact (conj eq_refl (IHT HT PT (GT eq_refl) H)).
      * right. exact (IHR HR PR GR H).
    + destruct G as [_ GR]. change (rocc_ex_row r R = true) in H. right. exact (IHR HR PR GR H).
    + change (rocc_ex_row r R = true) in H. right. exact (IHR HR PR G H).
Qed.

Lemma spine_rlacks : forall D r l R, spine_lacks D r R -> rlacksD D l R = true -> rk_lacks (drk D r) l = true.
Proof.
  intros D r l R. induction R as [ | q | l' T R IH | l' P T R IH ]; cbn [spine_lacks rlacksD]; intros Hs Hl;
    try contradiction.
  - subst q. exact Hl.
  - apply Bool.andb_true_iff in Hl. exact (IH (proj2 Hs) (proj2 Hl)).
  - destruct (Nat.eqb l l'); [ apply Bool.andb_true_iff in Hl; exact (IH (proj2 Hs) (proj2 Hl)) | exact (IH (proj2 Hs) Hl) ].
Qed.

(* An occurrence [rocc_ex_row] counts is on the spine, or under an entry read present. *)
Lemma rocc_spine : forall (D : denv) Sg r R, prf R -> psAr Sg R -> ldR D Sg R -> rgexR r R ->
  rocc_ex_row r R = true -> pos Sg (fun _ => False) (eq r) R \/ spine_lacks D r R.
Proof.
  intros D Sg r R. induction R as [ | q | l T R IH | l P T R IH ]; intros HR PR LR GR H.
  - discriminate H.
  - right. cbn [rocc_ex_row frv_row] in H. apply AtomSetFacts.mem_iff in H. cbn [spine_lacks]. clear -H. fsetdec.
  - left. destruct HR as [HT HR]. destruct PR as [PT PR]. destruct GR as [GT GR]. cbn [rocc_ex_row] in H.
    apply Bool.orb_true_iff in H as [H|H];
      [ left; exact (proj1 (rocc_ex_po Sg r) T HT PT GT H) | right; exact (proj2 (rocc_ex_po Sg r) R HR PR GR H) ].
  - destruct HR as [HP [HT HR]]. destruct PR as [PP [PT PR]]. destruct LR as [Lab [_ LR]].
    assert (Rest : rgexR r R -> rocc_ex_row r R = true ->
              pos Sg (fun _ => False) (eq r) (row_Maybe l P T R) \/ spine_lacks D r (row_Maybe l P T R)).
    { intros GR' H'. destruct (IH HR PR LR GR' H') as [Hp|Hs]; [ left; right; exact Hp | ].
      destruct (is_abs (apT Sg P)) eqn:Ea.
      - right. cbn [spine_lacks]. exact (conj (spine_rlacks D r l R Hs (Lab eq_refl)) Hs).
      - left. left. exact (conj Ea (or_intror (spine_por Sg D r R Hs))). }
    destruct (presA_shape Sg P HP PP) as [->|[->|(v & -> & _)]]; cbn [rgexR] in GR.
    + destruct GR as [GT GR]. rewrite rocc_ex_row_unit in H. apply Bool.orb_true_iff in H as [H|H].
      * left. left. exact (conj eq_refl (or_introl (proj1 (rocc_ex_po Sg r) T HT PT (GT eq_refl) H))).
      * left. left. exact (conj eq_refl (or_intror (proj2 (rocc_ex_po Sg r) R HR PR GR H))).
    + rewrite rocc_ex_row_bool in H. exact (Rest (proj2 GR) H).
    + rewrite rocc_ex_row_var in H. exact (Rest GR H).
Qed.

(* The spine premise of [row_var_bind], from the equation the derivation makes. *)
Lemma spine_of_req : forall DT (D : denv) Sg r R, prf R -> psAr Sg R -> ldR D Sg R -> rgexR r R ->
  reqD DT (sR Sg r) (apR Sg R) -> rocc_ex_row r R = true -> spine_lacks D r R.
Proof.
  intros DT D Sg r R HR PR LR GR Hreq H.
  destruct (rocc_spine D Sg r R HR PR LR GR H) as [Hp|Hs]; [ exfalso | exact Hs ].
  pose proof (pos_size Sg (fun _ => False) (eq r) (rsz (sR Sg r))
                (fun b Hb => match Hb with end) (fun q Hq => ltac:(subst; apply le_n)) R Hp) as Hlt.
  pose proof (reqD_rsz _ _ _ Hreq) as E. rewrite E in Hlt. exact (Nat.lt_irrefl _ Hlt).
Qed.
