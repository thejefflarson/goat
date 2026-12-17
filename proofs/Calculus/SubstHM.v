(* Toward closing the two canonical HM lemmas (issue #151): the capture-avoiding
   type/row substitution of a scheme, and its central property -- substituting a
   scheme capture-avoidingly preserves its instance set ([casch_inst]).  This is
   the re-chosen-instance step that the L5 [T-Var] leaf and instantiation turn
   on, and the piece Calculus/Freshening's freshening was building toward.

   [casch_inst] is the reusable core.  Soundness/Sound then supplies the missing
   T-Let step -- the let-generalized variables are renamed fresh for the
   substitution and the target context at each use ([mk_rename]), so that [gen]
   commutes with the capture-avoiding substitution ([casch_gen_sch_equiv]) --
   and with it closes both HM lemmas, preservation and soundness, axiom-free.
   The derivation-level freshness lives in that proof, not in the typing rule,
   so the accepted language is unchanged. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Freshening.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ap_typ by a substitution that fixes a type's free variables is the identity. *)
Lemma ap_typ_fix : forall st sr T,
  (forall a, a `in` ftv_typ T -> st a = typ_Var a) ->
  (forall r, r `in` frv_typ T -> sr r = row_Var r) ->
  ap_typ st sr T = T.
Proof.
  intros st sr T Ht Hr.
  transitivity (ap_typ idt idr T).
  - apply ap_typ_ext; auto.
  - apply ap_typ_pointwise_id; reflexivity.
Qed.

Lemma ap_row_fix : forall st sr R,
  (forall a, a `in` ftv_row R -> st a = typ_Var a) ->
  (forall r, r `in` frv_row R -> sr r = row_Var r) ->
  ap_row st sr R = R.
Proof.
  intros st sr R Ht Hr.
  transitivity (ap_row idt idr R).
  - apply (proj2 ap_ext_mut); auto.
  - apply (proj2 ap_pointwise_id_mut); reflexivity.
Qed.

(* Capture-avoiding type/row substitution of a scheme by [st,sr], using an
   involutive renaming [g,gr] that moves the scheme's quantifiers to atoms
   fresh for the substitution (so [st,sr] fix them and never capture into
   them).  The body is the substituted, quantifier-renamed monotype. *)
Definition casch (st:tsub) (sr:rsub) (g gr:atom->atom) (s:scheme) : scheme :=
  Sch (amap g (s_tq s)) (amap gr (s_rq s))
      (ap_typ st sr (ren_typ g gr (s_body s)))
      (fun a => s_sk s (g a)) (fun r => s_rk s (gr r)).

(* The key lemma: capture-avoiding substitution preserves instances. *)
Lemma casch_inst : forall st sr g gr s,
  (forall a, g (g a) = a) -> (forall r, gr (gr r) = r) ->
  (forall a, a `in` ftv_sch s -> g a = a) ->
  (forall r, r `in` frv_sch s -> gr r = r) ->
  (forall a, a `in` amap g (s_tq s) -> st a = typ_Var a) ->
  (forall r, r `in` amap gr (s_rq s) -> sr r = row_Var r) ->
  (forall a b, b `in` ftv_sch s -> a `in` amap g (s_tq s) -> a `notin` ftv_typ (st b)) ->
  (forall a r, r `in` frv_sch s -> a `in` amap g (s_tq s) -> a `notin` ftv_row (sr r)) ->
  (forall p b, b `in` ftv_sch s -> p `in` amap gr (s_rq s) -> p `notin` frv_typ (st b)) ->
  (forall p r, r `in` frv_sch s -> p `in` amap gr (s_rq s) -> p `notin` frv_row (sr r)) ->
  lc_sub st sr ->
  forall D D', kres D D' st -> rkres D D' sr ->
  forall W, inst D W s -> inst D' (ap_typ st sr W) (casch st sr g gr s).
Proof.
  intros st sr g gr s Hgi Hgri Hgf Hgrf Hfx1 Hfx2 Hnc1 Hnc2 Hnc3 Hnc4 Hl D D' Hk Hkr W [pt [pr [Hpt [Hpr [HW [Hsat [Hrks Hpl]]]]]]].
  exists (fun b => if AtomSetImpl.mem b (amap g (s_tq s)) then ap_typ st sr (pt (g b)) else typ_Var b),
         (fun p => if AtomSetImpl.mem p (amap gr (s_rq s)) then ap_row st sr (pr (gr p)) else row_Var p).
  split; [| split; [| split; [| split; [| split]]]].
  - intros a Ha. cbn [casch s_tq] in Ha.
    destruct (AtomSetImpl.mem a (amap g (s_tq s))) eqn:Em;
      [ apply AtomSetFacts.mem_iff in Em; contradiction | reflexivity ].
  - intros p Hp. cbn [casch s_rq] in Hp.
    destruct (AtomSetImpl.mem p (amap gr (s_rq s))) eqn:Em;
      [ apply AtomSetFacts.mem_iff in Em; contradiction | reflexivity ].
  - cbn [casch s_body]. rewrite HW. unfold ren_typ. rewrite !ap_typ_comp.
    apply ap_typ_ext.
    + intros a Ha. unfold tcomp, rt. cbn [ap_typ].
      destruct (AtomSetImpl.mem a (s_tq s)) eqn:Eq.
      * apply AtomSetFacts.mem_iff in Eq.
        assert (Hga : g a `in` amap g (s_tq s)) by (apply amap_in; exists a; auto).
        rewrite (Hfx1 (g a) Hga). cbn [ap_typ].
        destruct (AtomSetImpl.mem (g a) (amap g (s_tq s))) eqn:Em.
        -- rewrite Hgi. reflexivity.
        -- apply AtomSetFacts.not_mem_iff in Em. contradiction.
      * apply AtomSetFacts.not_mem_iff in Eq.
        assert (Hafsch : a `in` ftv_sch s) by (unfold ftv_sch; apply AtomSetImpl.diff_3; auto).
        rewrite (Hpt a Eq). cbn [ap_typ]. rewrite (Hgf a Hafsch).
        symmetry. apply ap_typ_fix.
        -- intros b Hb. destruct (AtomSetImpl.mem b (amap g (s_tq s))) eqn:Em; [|reflexivity].
           apply AtomSetFacts.mem_iff in Em. exfalso. apply (Hnc1 b a Hafsch Em). exact Hb.
        -- intros q Hq. destruct (AtomSetImpl.mem q (amap gr (s_rq s))) eqn:Em; [|reflexivity].
           apply AtomSetFacts.mem_iff in Em. exfalso. apply (Hnc3 q a Hafsch Em). exact Hq.
    + intros r Hr. unfold rcomp, rr. cbn [ap_row].
      destruct (AtomSetImpl.mem r (s_rq s)) eqn:Eq.
      * apply AtomSetFacts.mem_iff in Eq.
        assert (Hgr : gr r `in` amap gr (s_rq s)) by (apply amap_in; exists r; auto).
        rewrite (Hfx2 (gr r) Hgr). cbn [ap_row].
        destruct (AtomSetImpl.mem (gr r) (amap gr (s_rq s))) eqn:Em.
        -- rewrite Hgri. reflexivity.
        -- apply AtomSetFacts.not_mem_iff in Em. contradiction.
      * apply AtomSetFacts.not_mem_iff in Eq.
        assert (Hrfsch : r `in` frv_sch s) by (unfold frv_sch; apply AtomSetImpl.diff_3; auto).
        rewrite (Hpr r Eq). cbn [ap_row]. rewrite (Hgrf r Hrfsch).
        symmetry. apply ap_row_fix.
        -- intros b Hb. destruct (AtomSetImpl.mem b (amap g (s_tq s))) eqn:Em; [|reflexivity].
           apply AtomSetFacts.mem_iff in Em. exfalso. apply (Hnc2 b r Hrfsch Em). exact Hb.
        -- intros q Hq. destruct (AtomSetImpl.mem q (amap gr (s_rq s))) eqn:Em; [|reflexivity].
           apply AtomSetFacts.mem_iff in Em. exfalso. apply (Hnc4 q r Hrfsch Em). exact Hq.
  - intros b Hb. cbn [casch s_tq] in Hb. cbn [casch s_sk].
    assert (Hm : AtomSetImpl.mem b (amap g (s_tq s)) = true) by (apply AtomSetFacts.mem_iff; exact Hb).
    rewrite Hm. apply amap_in in Hb. destruct Hb as [a [Ha Hga]]. subst b.
    rewrite Hgi. eapply sat_ap; [ exact Hk | exact Hkr | apply Hsat; exact Ha ].
  - intros b Hb. cbn [casch s_rq] in Hb. cbn [casch s_rk].
    assert (Hm : AtomSetImpl.mem b (amap gr (s_rq s)) = true) by (apply AtomSetFacts.mem_iff; exact Hb).
    rewrite Hm. apply amap_in in Hb. destruct Hb as [a [Ha Hga]]. subst b.
    rewrite Hgri. eapply rkok_ap; [ exact Hk | exact Hkr | apply Hrks; exact Ha ].
  - split.
    + intros b. cbv beta. destruct (AtomSetImpl.mem b (amap g (s_tq s)));
        [ apply ap_lc; [ exact Hl | apply (proj1 Hpl) ] | exact I ].
    + intros p. cbv beta. destruct (AtomSetImpl.mem p (amap gr (s_rq s)));
        [ apply ap_lcr; [ exact Hl | apply (proj2 Hpl) ] | exact I ].
Qed.
