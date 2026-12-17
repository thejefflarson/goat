(* Instantiation and generalization in algorithm W (Inference/Infer.v): what the
   scheme the algorithm builds at a [let] and the instance it takes at a
   variable mean against [inst] and [gen]. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.SubstHM.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.TypingSubst.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma ftv_ctx_even : forall G a, WfCtx G -> a `in` ftv_ctx G -> ev a.
Proof.
  intros G a [Hu Hw] Ha. destruct (ftv_ctx_has _ _ Ha) as [x [sc [Hb Hin]]].
  exact ((proj1 (proj2 (proj2 (Hw _ _ Hb)))) a Hin).
Qed.

Lemma frv_ctx_even : forall G a, WfCtx G -> a `in` frv_ctx G -> ev a.
Proof.
  intros G a [Hu Hw] Ha. destruct (frv_ctx_has _ _ Ha) as [x [sc [Hb Hin]]].
  exact ((proj2 (proj2 (proj2 (Hw _ _ Hb)))) a Hin).
Qed.

(* ------------------------------------------------------------------ *)
(* Instantiation                                                        *)
(* ------------------------------------------------------------------ *)

Lemma lc_sub_rename : forall la lr, lc_sub (rename_t la) (rename_r lr).
Proof.
  intros la lr. split.
  - intros a. unfold rename_t. destruct (in_dec Atom.eq_dec a la); exact I.
  - intros r. unfold rename_r. destruct (in_dec Atom.eq_dec r lr); exact I.
Qed.

Lemma instantiate_sound : forall D sc n T D' n',
  instantiate D sc n = (T, D', n') -> WfSch sc -> DOk D n ->
  inst D' T sc /\ EvT T /\ DOk D' n' /\ KR D D' sid.
Proof.
  intros D sc n T D' n' H (Hq & Hr & Hf & Hfr) HD.
  unfold instantiate in H. inversion H; subst T D' n'; clear H.
  split; [|split; [|split]].
  - exists (sT (inst_sub sc n)), (sR (inst_sub sc n)). split; [|split; [|split; [|split; [|split]]]].
    + intros a Ha. unfold inst_sub; cbn [sT].
      destruct (in_dec Atom.eq_dec a (AtomSetImpl.elements (s_tq sc))) as [Hin|Hin];
        [ apply In_elements in Hin; contradiction | reflexivity ].
    + intros r Hr0. unfold inst_sub; cbn [sR].
      destruct (in_dec Atom.eq_dec r (AtomSetImpl.elements (s_rq sc))) as [Hin|Hin];
        [ apply In_elements in Hin; contradiction | reflexivity ].
    + reflexivity.
    + intros a Ha. unfold inst_sub; cbn [sT].
      assert (Hin : In a (AtomSetImpl.elements (s_tq sc))) by (apply In_elements; exact Ha).
      destruct (in_dec Atom.eq_dec a (AtomSetImpl.elements (s_tq sc))) as [_|Hn];
        [ | contradiction ].
      cbn [sat]. rewrite (inst_den_at D sc n a Hin). apply finer_refl.
    + intros r Hr0. unfold inst_sub; cbn [sR].
      assert (Hin : In r (AtomSetImpl.elements (s_rq sc))) by (apply In_elements; exact Hr0).
      destruct (in_dec Atom.eq_dec r (AtomSetImpl.elements (s_rq sc))) as [_|Hn]; [ | contradiction ].
      rewrite <- (inst_rden_at D sc n r Hin). exact (rkok_self _ _).
    + split.
      * intros a. unfold inst_sub; cbn [sT].
        destruct (in_dec Atom.eq_dec a (AtomSetImpl.elements (s_tq sc))); exact I.
      * intros r. unfold inst_sub; cbn [sR].
        destruct (in_dec Atom.eq_dec r (AtomSetImpl.elements (s_rq sc))); exact I.
  - split; intros c Hc.
    + apply ftv_ap_typ in Hc. destruct Hc as [[b [Hb Hc]]|[p [Hp Hc]]].
      * unfold inst_sub in Hc; cbn [sT] in Hc.
        destruct (in_dec Atom.eq_dec b (AtomSetImpl.elements (s_tq sc))) as [Hin|Hin].
        -- simpl in Hc. apply AtomSetFacts.singleton_iff in Hc. subst. apply ev_ea.
        -- simpl in Hc. apply AtomSetFacts.singleton_iff in Hc. subst.
           apply Hf. unfold ftv_sch. apply AtomSetFacts.diff_iff. split; [exact Hb|].
           intro Hq0. apply Hin. apply In_elements. exact Hq0.
      * unfold inst_sub in Hc; cbn [sR] in Hc.
        destruct (in_dec Atom.eq_dec p (AtomSetImpl.elements (s_rq sc))); simpl in Hc; fsetdec.
    + apply frv_ap_typ in Hc. destruct Hc as [[b [Hb Hc]]|[p [Hp Hc]]].
      * unfold inst_sub in Hc; cbn [sT] in Hc.
        destruct (in_dec Atom.eq_dec b (AtomSetImpl.elements (s_tq sc))); simpl in Hc; fsetdec.
      * unfold inst_sub in Hc; cbn [sR] in Hc.
        destruct (in_dec Atom.eq_dec p (AtomSetImpl.elements (s_rq sc))) as [Hin|Hin].
        -- simpl in Hc. apply AtomSetFacts.singleton_iff in Hc. subst. apply ev_ea.
        -- simpl in Hc. apply AtomSetFacts.singleton_iff in Hc. subst.
           apply Hfr. unfold frv_sch. apply AtomSetFacts.diff_iff. split; [exact Hp|].
           intro Hq0. apply Hin. apply In_elements. exact Hq0.
  - apply DOk_inst_den. exact HD.
  - apply KR_inst_den. exact HD.
Qed.

(* ------------------------------------------------------------------ *)
(* Generalization                                                       *)
(* ------------------------------------------------------------------ *)

Section Gen.
Variables (D : denv) (G : ctx) (T : typ).

Let la := gen_vars_t G T.
Let lr := gen_vars_r G T.

Lemma In_la : forall a, In a la <-> a `in` ftv_typ T /\ a `notin` ftv_ctx G.
Proof.
  intros a. unfold la, gen_vars_t. rewrite In_elements, AtomSetFacts.diff_iff. tauto.
Qed.

Lemma In_lr : forall a, In a lr <-> a `in` frv_typ T /\ a `notin` frv_ctx G.
Proof.
  intros a. unfold lr, gen_vars_r. rewrite In_elements, AtomSetFacts.diff_iff. tauto.
Qed.

Lemma gen_ren_tq : forall a,
  a `in` s_tq (gen_ren D G T) <-> exists b, In b la /\ a = oa (idx b la).
Proof.
  intros a. cbn [gen_ren s_tq]. fold la. rewrite aset_in, in_map_iff. split.
  - intros [b [Hb Hin]]. exists b. split; [exact Hin | symmetry; exact Hb].
  - intros [b [Hb Hin]]. exists b. split; [symmetry; exact Hin | exact Hb].
Qed.

Lemma gen_ren_rq : forall a,
  a `in` s_rq (gen_ren D G T) <-> exists b, In b lr /\ a = oa (idx b lr).
Proof.
  intros a. cbn [gen_ren s_rq]. fold lr. rewrite aset_in, in_map_iff. split.
  - intros [b [Hb Hin]]. exists b. split; [exact Hin | symmetry; exact Hb].
  - intros [b [Hb Hin]]. exists b. split; [symmetry; exact Hin | exact Hb].
Qed.

Lemma gen_body : s_body (gen_ren D G T) = ap_typ (rename_t la) (rename_r lr) T.
Proof. reflexivity. Qed.

(* A generalization quantifies at the sorts its variables have in [D]. *)
Lemma gen_ren_sk_not : forall k,
  (forall b, In b la -> D b <> k) ->
  forall a, a `in` s_tq (gen_ren D G T) -> s_sk (gen_ren D G T) a <> k.
Proof.
  intros k H a Ha. apply gen_ren_tq in Ha. destruct Ha as [b [Hb ->]].
  cbn [gen_ren s_sk]. fold la. rewrite (gen_sk_at D la b Hb). apply H. exact Hb.
Qed.

(* Where the free variables of the renamed body come from. *)
Lemma body_ftv : forall a, a `in` ftv_typ (s_body (gen_ren D G T)) ->
  a `in` s_tq (gen_ren D G T) \/ (a `in` ftv_typ T /\ ~ In a la).
Proof.
  intros a Ha. rewrite gen_body in Ha. apply ftv_ap_typ in Ha.
  destruct Ha as [[b [Hb Ha]]|[p [Hp Ha]]].
  - unfold rename_t in Ha.
    destruct (in_dec Atom.eq_dec b la) as [Hin|Hin].
    + simpl in Ha. apply AtomSetFacts.singleton_iff in Ha. subst a. left.
      apply gen_ren_tq. exists b. split; auto.
    + simpl in Ha. apply AtomSetFacts.singleton_iff in Ha. subst a. right. split; auto.
  - unfold rename_r in Ha. destruct (in_dec Atom.eq_dec p lr); simpl in Ha; fsetdec.
Qed.

Lemma body_frv : forall a, a `in` frv_typ (s_body (gen_ren D G T)) ->
  a `in` s_rq (gen_ren D G T) \/ (a `in` frv_typ T /\ ~ In a lr).
Proof.
  intros a Ha. rewrite gen_body in Ha. apply frv_ap_typ in Ha.
  destruct Ha as [[b [Hb Ha]]|[p [Hp Ha]]].
  - unfold rename_t in Ha. destruct (in_dec Atom.eq_dec b la); simpl in Ha; fsetdec.
  - unfold rename_r in Ha.
    destruct (in_dec Atom.eq_dec p lr) as [Hin|Hin].
    + simpl in Ha. apply AtomSetFacts.singleton_iff in Ha. subst a. left.
      apply gen_ren_rq. exists p. split; auto.
    + simpl in Ha. apply AtomSetFacts.singleton_iff in Ha. subst a. right. split; auto.
Qed.

(* Every quantified atom is a free variable of the renamed body. *)
Lemma tq_in_body : forall a, a `in` s_tq (gen_ren D G T) ->
  a `in` ftv_typ (s_body (gen_ren D G T)).
Proof.
  intros a Ha. apply gen_ren_tq in Ha. destruct Ha as [b [Hb ->]].
  apply In_la in Hb. rewrite gen_body.
  eapply ftv_ap_in1; [ exact (proj1 Hb) | ].
  unfold rename_t. destruct (in_dec Atom.eq_dec b la) as [Hin|Hin];
    [ simpl; fsetdec | exfalso; apply Hin; apply In_la; exact Hb ].
Qed.

Lemma rq_in_body : forall a, a `in` s_rq (gen_ren D G T) ->
  a `in` frv_typ (s_body (gen_ren D G T)).
Proof.
  intros a Ha. apply gen_ren_rq in Ha. destruct Ha as [b [Hb ->]].
  apply In_lr in Hb. rewrite gen_body.
  eapply frv_ap_in2; [ exact (proj1 Hb) | ].
  unfold rename_r. destruct (in_dec Atom.eq_dec b lr) as [Hin|Hin];
    [ simpl; fsetdec | exfalso; apply Hin; apply In_lr; exact Hb ].
Qed.

Lemma gen_ren_od_t : forall a, a `in` s_tq (gen_ren D G T) -> od a.
Proof. intros a Ha. apply gen_ren_tq in Ha. destruct Ha as [b [_ ->]]. apply od_oa. Qed.

Lemma gen_ren_od_r : forall a, a `in` s_rq (gen_ren D G T) -> od a.
Proof. intros a Ha. apply gen_ren_rq in Ha. destruct Ha as [b [_ ->]]. apply od_oa. Qed.

Lemma gen_ren_wf : EvT T -> WfSch (gen_ren D G T).
Proof.
  intros [HT1 HT2]. split; [exact gen_ren_od_t | split; [exact gen_ren_od_r | split ]].
  - intros a Ha. unfold ftv_sch in Ha. apply AtomSetFacts.diff_iff in Ha. destruct Ha as [Ha Hnq].
    destruct (body_ftv a Ha) as [H|[H _]]; [contradiction | exact (HT1 a H)].
  - intros a Ha. unfold frv_sch in Ha. apply AtomSetFacts.diff_iff in Ha. destruct Ha as [Ha Hnq].
    destruct (body_frv a Ha) as [H|[H _]]; [contradiction | exact (HT2 a H)].
Qed.

(* A derivation for the type carries over to the renamed type, in the
   environment that records the renamed variables at their kinds. *)
Definition Dgen : denv := Dsc D (gen_ren D G T).

Lemma kres_rename : forall n,
  DOk D n -> kres D Dgen (rename_t la).
Proof.
  intros n HD a. unfold rename_t. unfold Dgen, Dsc.
  destruct (in_dec Atom.eq_dec a la) as [Hin|Hin].
  - cbn [sat].
    assert (Hq : oa (idx a la) `in` s_tq (gen_ren D G T))
      by (apply gen_ren_tq; exists a; split; [ exact Hin | reflexivity ]).
    rewrite extr_dsort. rewrite (ext_in _ _ _ _ Hq). cbn [gen_ren s_sk]. fold la.
    rewrite (gen_sk_at D la a Hin). apply finer_refl.
  - cbn [sat]. rewrite extr_dsort. destruct (AtomSetImpl.mem a (s_tq (gen_ren D G T))) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em.
      rewrite (ext_in _ _ _ _ Em).
      rewrite (DOk_odd D n a HD (gen_ren_od_t a Em)). apply finer_any.
    + rewrite ext_out; [ apply finer_refl | apply AtomSetFacts.not_mem_iff; exact Em ].
Qed.

Lemma rkres_rename : forall n,
  DOk D n -> rkres D Dgen (rename_r lr).
Proof.
  intros n HD r. unfold rename_r. unfold Dgen, Dsc.
  destruct (in_dec Atom.eq_dec r lr) as [Hin|Hin].
  - assert (Hq : oa (idx r lr) `in` s_rq (gen_ren D G T))
      by (apply gen_ren_rq; exists r; split; [ exact Hin | reflexivity ]).
    assert (Hk : drk (extr (ext D (s_tq (gen_ren D G T)) (s_sk (gen_ren D G T)))
                           (s_rq (gen_ren D G T)) (s_rk (gen_ren D G T))) (oa (idx r lr)) = drk D r).
    { rewrite (extr_in _ _ _ _ Hq). cbn [gen_ren s_rk]. fold lr. apply gen_rk_at. exact Hin. }
    rewrite <- Hk. exact (rkok_self _ _).
  - destruct (AtomSetImpl.mem r (s_rq (gen_ren D G T))) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em.
      rewrite (DOk_rodd D n r HD (gen_ren_od_r r Em)). apply rkok_any.
    + assert (Hn : r `notin` s_rq (gen_ren D G T)) by (apply AtomSetFacts.not_mem_iff; exact Em).
      assert (Hk : drk (extr (ext D (s_tq (gen_ren D G T)) (s_sk (gen_ren D G T)))
                             (s_rq (gen_ren D G T)) (s_rk (gen_ren D G T))) r = drk D r).
      { rewrite (extr_out _ _ _ _ Hn). reflexivity. }
      rewrite <- Hk. exact (rkok_self _ _).
Qed.

(* The environment that records the quantified variables refines [D]. *)
Lemma KR_Dgen : forall n, DOk D n -> KR D Dgen sid.
Proof.
  intros n HD. split.
  - intros a. cbn [sT sid]. unfold idt. cbn [sat]. unfold Dgen, Dsc. rewrite extr_dsort.
    destruct (AtomSetImpl.mem a (s_tq (gen_ren D G T))) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em. rewrite (ext_in _ _ _ _ Em).
      rewrite (DOk_odd D n a HD (gen_ren_od_t a Em)). apply finer_any.
    + rewrite ext_out; [ apply finer_refl | apply AtomSetFacts.not_mem_iff; exact Em ].
  - intros r. change (sR sid r) with (row_Var r).
    destruct (AtomSetImpl.mem r (s_rq (gen_ren D G T))) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em.
      rewrite (DOk_rodd D n r HD (gen_ren_od_r r Em)). apply rkok_any.
    + assert (Hn : r `notin` s_rq (gen_ren D G T)) by (apply AtomSetFacts.not_mem_iff; exact Em).
      assert (Hk : drk Dgen r = drk D r) by (unfold Dgen, Dsc; rewrite (extr_out _ _ _ _ Hn); reflexivity).
      rewrite <- Hk. exact (rkok_self _ _).
Qed.

Lemma typing_gen_ren : forall n e,
  DOk D n -> typing D G e T -> typing Dgen G e (s_body (gen_ren D G T)).
Proof.
  intros n e HD Hty. rewrite gen_body.
  destruct (DOk_supp D n HD) as [S HS].
  apply typing_tsubst_fix_k with (D := D) (S := S)
    (S' := S `union` s_tq (gen_ren D G T) `union` s_rq (gen_ren D G T)) (A := aset la `union` aset lr);
    [ exact Hty | exact HS | apply supp_ok_ext2; exact HS
    | apply (kres_rename n); exact HD | apply (rkres_rename n); exact HD | | | ].
  - split; [ | split; [ | apply lc_sub_rename ] ].
    + intros a Ha. unfold rename_t. destruct (in_dec Atom.eq_dec a la) as [Hin|Hin]; [ | reflexivity ].
      exfalso. apply Ha. apply AtomSetFacts.union_iff. left. apply aset_in. exact Hin.
    + intros r Ha. unfold rename_r. destruct (in_dec Atom.eq_dec r lr) as [Hin|Hin]; [ | reflexivity ].
      exfalso. apply Ha. apply AtomSetFacts.union_iff. right. apply aset_in. exact Hin.
  - intros a Ha. unfold rename_t. destruct (in_dec Atom.eq_dec a la) as [Hin|Hin];
      [ apply In_la in Hin; destruct Hin as [_ Hin]; contradiction | reflexivity ].
  - intros a Ha. unfold rename_r. destruct (in_dec Atom.eq_dec a lr) as [Hin|Hin];
      [ apply In_lr in Hin; destruct Hin as [_ Hin]; contradiction | reflexivity ].
Qed.

(* The same for a term typed in a context [G0] the generalization is taken
   over a wider context than: a [let] that keeps some variables monomorphic
   generalizes over its context extended by a binding that mentions them. *)
Lemma typing_gen_ren_on : forall G0 n e,
  ftv_ctx G0 [<=] ftv_ctx G -> frv_ctx G0 [<=] frv_ctx G ->
  DOk D n -> typing D G0 e T -> typing Dgen G0 e (s_body (gen_ren D G T)).
Proof.
  intros G0 n e Hft Hfr HD Hty. rewrite gen_body.
  destruct (DOk_supp D n HD) as [S HS].
  apply typing_tsubst_fix_k with (D := D) (S := S)
    (S' := S `union` s_tq (gen_ren D G T) `union` s_rq (gen_ren D G T)) (A := aset la `union` aset lr);
    [ exact Hty | exact HS | apply supp_ok_ext2; exact HS
    | apply (kres_rename n); exact HD | apply (rkres_rename n); exact HD | | | ].
  - split; [ | split; [ | apply lc_sub_rename ] ].
    + intros a Ha. unfold rename_t. destruct (in_dec Atom.eq_dec a la) as [Hin|Hin]; [ | reflexivity ].
      exfalso. apply Ha. apply AtomSetFacts.union_iff. left. apply aset_in. exact Hin.
    + intros r Ha. unfold rename_r. destruct (in_dec Atom.eq_dec r lr) as [Hin|Hin]; [ | reflexivity ].
      exfalso. apply Ha. apply AtomSetFacts.union_iff. right. apply aset_in. exact Hin.
  - intros a Ha. unfold rename_t. destruct (in_dec Atom.eq_dec a la) as [Hin|Hin];
      [ apply In_la in Hin; destruct Hin as [_ Hin]; exfalso; apply Hin; apply Hft; exact Ha | reflexivity ].
  - intros a Ha. unfold rename_r. destruct (in_dec Atom.eq_dec a lr) as [Hin|Hin];
      [ apply In_lr in Hin; destruct Hin as [_ Hin]; exfalso; apply Hin; apply Hfr; exact Ha | reflexivity ].
Qed.

(* Substituting after generalizing is generalizing after substituting. *)
Lemma gen_ren_equiv : forall s, OkS s -> WfCtx G -> EvT T ->
  sch_equiv (apS s (gen_ren D G T))
            (gen (apC s G) (apT s (s_body (gen_ren D G T))) (s_sk (gen_ren D G T)) (s_rk (gen_ren D G T))).
Proof.
  intros s Hs HG HT.
  pose proof (tr_compat_apC s G Hs HG) as (C1 & C2 & C3 & C4).
  pose proof (WfCtx_ap s G Hs HG) as HG'.
  pose proof Hs as Hs0.
  destruct Hs as [_ [Ht [Hrw [Hfx Hfxr]]]].
  unfold sch_equiv, gen. cbn [apS s_tq s_rq s_body].
  split; [|split; [|split; [ reflexivity | split; [ intros a Ha; reflexivity | intros r Hr; reflexivity ] ]]].
  - intros a. split.
    + intros Ha. apply AtomSetFacts.diff_iff. split.
      * unfold apT. eapply ftv_ap_in1; [ apply tq_in_body; exact Ha | ].
        rewrite (Hfx a (not_ev_od a (gen_ren_od_t a Ha))). simpl. fsetdec.
      * intro Hc. exact (not_ev_od a (gen_ren_od_t a Ha) (ftv_ctx_even _ _ HG' Hc)).
    + intros Ha. apply AtomSetFacts.diff_iff in Ha. destruct Ha as [Ha Hnc].
      unfold apT in Ha. apply ftv_ap_typ in Ha. destruct Ha as [[c [Hc Ha]]|[p [Hp Ha]]].
      * destruct (body_ftv c Hc) as [Hq|[Hc1 Hc2]].
        -- rewrite (Hfx c (not_ev_od c (gen_ren_od_t c Hq))) in Ha. simpl in Ha.
           apply AtomSetFacts.singleton_iff in Ha. subst. exact Hq.
        -- exfalso. apply Hnc. apply (C1 c).
           ++ destruct (in_dec_set c (ftv_ctx G)) as [H|H]; [exact H|].
              exfalso. apply Hc2. apply In_la. split; auto.
           ++ exact Ha.
      * destruct (body_frv p Hp) as [Hq|[Hc1 Hc2]].
        -- rewrite (Hfxr p (not_ev_od p (gen_ren_od_r p Hq))) in Ha. simpl in Ha. fsetdec.
        -- exfalso. apply Hnc. apply (C3 p).
           ++ destruct (in_dec_set p (frv_ctx G)) as [H|H]; [exact H|].
              exfalso. apply Hc2. apply In_lr. split; auto.
           ++ exact Ha.
  - intros a. split.
    + intros Ha. apply AtomSetFacts.diff_iff. split.
      * unfold apT. eapply frv_ap_in2; [ apply rq_in_body; exact Ha | ].
        rewrite (Hfxr a (not_ev_od a (gen_ren_od_r a Ha))). simpl. fsetdec.
      * intro Hc. exact (not_ev_od a (gen_ren_od_r a Ha) (frv_ctx_even _ _ HG' Hc)).
    + intros Ha. apply AtomSetFacts.diff_iff in Ha. destruct Ha as [Ha Hnc].
      unfold apT in Ha. apply frv_ap_typ in Ha. destruct Ha as [[c [Hc Ha]]|[p [Hp Ha]]].
      * destruct (body_ftv c Hc) as [Hq|[Hc1 Hc2]].
        -- rewrite (Hfx c (not_ev_od c (gen_ren_od_t c Hq))) in Ha. simpl in Ha. fsetdec.
        -- exfalso. apply Hnc. apply (C2 c).
           ++ destruct (in_dec_set c (ftv_ctx G)) as [H|H]; [exact H|].
              exfalso. apply Hc2. apply In_la. split; auto.
           ++ exact Ha.
      * destruct (body_frv p Hp) as [Hq|[Hc1 Hc2]].
        -- rewrite (Hfxr p (not_ev_od p (gen_ren_od_r p Hq))) in Ha. simpl in Ha.
           apply AtomSetFacts.singleton_iff in Ha. subst. exact Hq.
        -- exfalso. apply Hnc. apply (C4 p).
           ++ destruct (in_dec_set p (frv_ctx G)) as [H|H]; [exact H|].
              exfalso. apply Hc2. apply In_lr. split; auto.
           ++ exact Ha.
Qed.

End Gen.
