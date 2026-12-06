(* Completeness of algorithm W, stage 7.8bd: the bind step's cut transfer
   (docs/design/phase7-proof-plan.md, stages 7.8bb to 7.8bd).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteOccRen.
Require Import Stdlib.Lists.List.

Lemma occ_any_ftv_mut :
  (forall T a, occ_any a T = true -> a `in` ftv_typ T) /\
  (forall R a, occ_any_row a R = true -> a `in` ftv_row R).
Proof.
  apply typ_row_mutind; cbn [occ_any occ_any_row ftv_typ ftv_row].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros A IHA B IHB a H. apply Bool.orb_true_iff in H as [H|H];
      [ apply IHA in H | apply IHB in H ]; fsetdec.
  - intros R IH a H. exact (IH a H).
  - intros x a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros i a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros B IH a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros w B IH a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. discriminate H.
  - intros r a H. cbn in H. discriminate H.
  - intros l T IHT R IHR a H. apply Bool.orb_true_iff in H as [H|H];
      [ apply IHT in H | apply IHR in H ]; fsetdec.
  - intros l P IHP T IHT R IHR a H. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [_ H]. apply IHT in H. fsetdec.
    + apply IHR in H. fsetdec.
Qed.

Lemma occ_pres_src_mut :
  (forall T x z, In x (occ_pres z T) -> z `in` ftv_typ T) /\
  (forall R x z, In x (occ_pres_row z R) -> z `in` ftv_row R).
Proof.
  apply typ_row_mutind; cbn [ftv_typ ftv_row].
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros A IHA B IHB x z H. cbn [occ_pres] in H. apply in_app_or in H as [H|H];
      [ apply IHA in H | apply IHB in H ]; fsetdec.
  - intros R IH x z H. cbn [occ_pres] in H. exact (IH x z H).
  - intros y x z H. contradiction.
  - intros i x z H. contradiction.
  - intros B IH x z H. contradiction.
  - intros w B IH x z H. contradiction.
  - intros x z H. contradiction.
  - intros r x z H. contradiction.
  - intros l T IHT R IHR x z H. cbn [occ_pres_row] in H. apply in_app_or in H as [H|H];
      [ apply IHT in H | apply IHR in H ]; fsetdec.
  - intros l P IHP T IHT R IHR x z H. destruct (var_dec P) as [[q ->]|Hnv].
    + cbn [occ_pres_row] in H. apply in_app_or in H as [H|H].
      * destruct (occ_any z T) eqn:Eo; [ | contradiction ].
        pose proof (proj1 occ_any_ftv_mut T z Eo). cbn [ftv_typ]. fsetdec.
      * apply in_app_or in H as [H|H]; [ apply IHT in H | apply IHR in H ]; cbn [ftv_typ]; fsetdec.
    + rewrite (occ_pres_row_nonvar _ _ _ _ _ Hnv) in H. apply in_app_or in H as [H|H].
      * destruct (is_abs P); [ contradiction | apply IHT in H; fsetdec ].
      * apply IHR in H. fsetdec.
Qed.

Lemma occ_pres_src : forall T x z, In x (occ_pres z T) -> z `in` ftv_typ T.
Proof. intros T x z H. exact (proj1 occ_pres_src_mut T x z H). Qed.
