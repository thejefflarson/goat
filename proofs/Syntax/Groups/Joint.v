(* An instance of one row's scheme is an instance of a bigger row's (phase 8,
   group placement).  The scheme of a row `Tk` and the scheme of a row `T3`
   that contains it, generalized over the same context, differ in the
   variables only `T3` mentions.  An instance of the first, by a substitution
   `st`, is an instance of the second by the substitution that agrees with
   `st` on `Tk` and sends those other variables to `Float` and the empty row
   (`inst_wide`), provided the second's sorts and kinds agree with the first's
   on the first's variables.  This is the step that makes the two schemes of a
   split group, each used at its own instance, a use of the whole group's
   scheme at one instance. *)

From Stdlib Require Import List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Soundness.Sound.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.
Require Import Goat.Syntax.Groups.Sorts.

Notation dropt G Tk T3 := (AtomSetImpl.diff (qt G T3) (qt G Tk)).
Notation dropr G Tk T3 := (AtomSetImpl.diff (qr G T3) (qr G Tk)).

Lemma inst_wide : forall D G Tk T3 kk rkk k3 rk3 T0,
  ftv_typ Tk [<=] ftv_typ T3 -> frv_typ Tk [<=] frv_typ T3 ->
  (forall a, a `in` qt G Tk -> k3 a = kk a) ->
  (forall r, r `in` qr G Tk -> rk3 r = rkk r) ->
  inst D T0 (gen G Tk kk rkk) ->
  exists st sr st3 sr3, T0 = ap_typ st sr Tk /\
    inst D (ap_typ st3 sr3 T3) (gen G T3 k3 rk3) /\
    (forall a, a `in` ftv_typ Tk -> st3 a = st a) /\
    (forall r, r `in` frv_typ Tk -> sr3 r = sr r).
Proof.
  intros D G Tk T3 kk rkk k3 rk3 T0 Hft Hfr Hk Hrk Hi.
  destruct Hi as (st & sr & Ht & Hr & Heq & Hs & Hkd & Hl).
  unfold gen in Ht, Hr, Hs, Hkd, Heq. cbn [s_tq s_rq s_body s_sk s_rk] in Ht, Hr, Hs, Hkd, Heq.
  exists st, sr, (fun a => if AtomSetImpl.mem a (dropt G Tk T3) then typ_Float else st a),
               (fun r => if AtomSetImpl.mem r (dropr G Tk T3) then row_Empty else sr r).
  refine (conj Heq (conj _ (conj _ _))).
  - unfold inst, gen. cbn [s_tq s_rq s_body s_sk s_rk].
    exists (fun a => if AtomSetImpl.mem a (dropt G Tk T3) then typ_Float else st a),
           (fun r => if AtomSetImpl.mem r (dropr G Tk T3) then row_Empty else sr r).
    refine (conj _ (conj _ (conj eq_refl (conj _ (conj _ _))))).
    + intros a Ha. destruct (AtomSetImpl.mem a (dropt G Tk T3)) eqn:E.
      * apply AtomSetFacts.mem_iff in E. exfalso. apply Ha. fsetdec.
      * apply Ht. clear -Ha Hft. fsetdec.
    + intros r Hr'. destruct (AtomSetImpl.mem r (dropr G Tk T3)) eqn:E.
      * apply AtomSetFacts.mem_iff in E. exfalso. apply Hr'. fsetdec.
      * apply Hr. clear -Hr' Hfr. fsetdec.
    + intros a Ha. destruct (AtomSetImpl.mem a (dropt G Tk T3)) eqn:E.
      * exact I.
      * apply AtomSetFacts.not_mem_iff in E. assert (Hin : a `in` qt G Tk) by (clear -Ha E; fsetdec).
        rewrite (Hk a Hin). apply Hs. exact Hin.
    + intros r Hr'. destruct (AtomSetImpl.mem r (dropr G Tk T3)) eqn:E.
      * split; [ exact I | intros l _; reflexivity ].
      * apply AtomSetFacts.not_mem_iff in E. assert (Hin : r `in` qr G Tk) by (clear -Hr' E; fsetdec).
        rewrite (Hrk r Hin). apply Hkd. exact Hin.
    + split; intros a.
      * destruct (AtomSetImpl.mem a (dropt G Tk T3)); [ exact I | exact (proj1 Hl a) ].
      * destruct (AtomSetImpl.mem a (dropr G Tk T3)); [ exact I | exact (proj2 Hl a) ].
  - intros a Ha. destruct (AtomSetImpl.mem a (dropt G Tk T3)) eqn:E; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in E. exfalso. clear -Ha E Hft. fsetdec.
  - intros r Hr'. destruct (AtomSetImpl.mem r (dropr G Tk T3)) eqn:E; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in E. exfalso. clear -Hr' E Hfr. fsetdec.
Qed.
