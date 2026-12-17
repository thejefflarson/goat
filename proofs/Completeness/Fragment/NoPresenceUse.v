(* Completeness of algorithm W, stage 7.9g (partial): a use of a scheme that
   quantifies no presence atom holds no equation
   (docs/archive/phase7-proof-plan.md).

   [rh_t] (Inference/Held/Held.v) re-holds an equation only at an entry whose presence is
   one of the fresh atoms [ps] a use gave the scheme's quantified presences.
   [NoPres ps T] says no atom of [ps] is the presence of an entry of [T]
   ([qprT], Completeness/Conversion/ImageClass.v); then [rh_t] returns [T] and no equation.  This
   is the step that makes the held equations [nil] once no scheme in the
   context quantifies a presence atom.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition NoPres (ps : list atom) (T : typ) : Prop := forall a, In a ps -> ~ qprT a T.

Lemma fresh_pres_false : forall ps P, (forall a, In a ps -> P <> typ_Var a) -> fresh_pres ps P = false.
Proof.
  intros ps P H. unfold fresh_pres. destruct P; try reflexivity.
  destruct (in_dec Atom.eq_dec a ps) as [Hi|]; [ exfalso; exact (H a Hi eq_refl) | reflexivity ].
Qed.

Lemma rh_nil : forall ps,
  (forall T m, NoPres ps T -> rh_t ps T m = (T, nil, m)) /\
  (forall R m, (forall a, In a ps -> ~ qprR a R) -> rh_r ps R m = (R, nil, m)).
Proof.
  intros ps. apply typ_row_mutind; try (intros; reflexivity).
  - intros A IHA B IHB m H. cbn [rh_t].
    rewrite (IHA m (fun a Ha Hq => H a Ha (or_introl Hq))).
    rewrite (IHB m (fun a Ha Hq => H a Ha (or_intror Hq))). reflexivity.
  - intros R IH m H. cbn [rh_t]. unfold NoPres in H. cbn [qprT] in H.
    rewrite (IH m H). reflexivity.
  - intros l T IHT R IHR m H. cbn [rh_r].
    rewrite (IHT m (fun a Ha Hq => H a Ha (or_introl Hq))).
    rewrite (IHR m (fun a Ha Hq => H a Ha (or_intror Hq))). reflexivity.
  - intros l P IHP T IHT R IHR m H. cbn [rh_r].
    rewrite (IHT m (fun a Ha Hq => H a Ha (or_intror (or_introl Hq)))).
    rewrite (IHR m (fun a Ha Hq => H a Ha (or_intror (or_intror Hq)))).
    rewrite (fresh_pres_false ps P); [ reflexivity | ].
    intros a Ha E. apply (H a Ha). left. exact E.
Qed.

Theorem rh_t_nil_no_presence_use : forall ps T m, NoPres ps T -> rh_t ps T m = (T, nil, m).
Proof. intros ps T m H. exact (proj1 (rh_nil ps) T m H). Qed.
