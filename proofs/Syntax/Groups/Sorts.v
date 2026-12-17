(* The sorts of a group put back together (phase 8, group placement).  A
   member typed in the environment `grp_env D G T1 k1 rk1` of one row is typed
   in the environment of a bigger row `T3` that chooses sorts `k3`, `rk3`
   agreeing with `k1`, `rk1` on the first row's generalized variables: the
   variables only the bigger row generalizes are not used by the derivation, so
   the substitution that sends them to `Float` and the empty row moves it
   (`typing_wide_env`), the dual of `typing_own_row`.  `k_join` is the sort
   function of the joint group of two rows whose generalized variables are
   disjoint: the second row's sorts on its variables, the first's elsewhere. *)

From Stdlib Require Import List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.SubstHM.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.

(* ---- the variables a row generalizes ---- *)

Notation qt G T := (AtomSetImpl.diff (ftv_typ T) (ftv_ctx G)).
Notation qr G T := (AtomSetImpl.diff (frv_typ T) (frv_ctx G)).

(* Two rows generalize no variable in common. *)
Definition rows_apart (G : ctx) (T1 T2 : typ) : Prop :=
  (forall a, a `in` qt G T1 -> a `notin` qt G T2) /\
  (forall r, r `in` qr G T1 -> r `notin` qr G T2).

Definition k_join (Q : atoms) (k2 k : sort_fn) : sort_fn :=
  fun a => if AtomSetImpl.mem a Q then k2 a else k a.

Definition rk_join_sorts (Q : atoms) (rk2 rk : rkind_fn) : rkind_fn :=
  fun r => if AtomSetImpl.mem r Q then rk2 r else rk r.

Lemma k_join_in : forall Q k2 k a, a `in` Q -> k_join Q k2 k a = k2 a.
Proof. intros Q k2 k a H. unfold k_join. apply AtomSetFacts.mem_iff in H. rewrite H. reflexivity. Qed.

Lemma k_join_out : forall Q k2 k a, a `notin` Q -> k_join Q k2 k a = k a.
Proof. intros Q k2 k a H. unfold k_join. apply AtomSetFacts.not_mem_iff in H. rewrite H. reflexivity. Qed.

Lemma rk_join_in : forall Q rk2 rk r, r `in` Q -> rk_join_sorts Q rk2 rk r = rk2 r.
Proof. intros Q rk2 rk r H. unfold rk_join_sorts. apply AtomSetFacts.mem_iff in H. rewrite H. reflexivity. Qed.

Lemma rk_join_out : forall Q rk2 rk r, r `notin` Q -> rk_join_sorts Q rk2 rk r = rk r.
Proof. intros Q rk2 rk r H. unfold rk_join_sorts. apply AtomSetFacts.not_mem_iff in H. rewrite H. reflexivity. Qed.

(* ---- the environments of two rows, one inside the other ---- *)

Lemma grp_env_sort_wide : forall D G T1 T3 k1 rk1 k3 rk3 a,
  ftv_typ T1 [<=] ftv_typ T3 ->
  (forall a, a `in` qt G T1 -> k3 a = k1 a) ->
  a `notin` AtomSetImpl.diff (qt G T3) (qt G T1) ->
  grp_env D G T3 k3 rk3 a = grp_env D G T1 k1 rk1 a.
Proof.
  intros D G T1 T3 k1 rk1 k3 rk3 a Hft Hk Ha. unfold grp_env, ext, extr. simpl.
  destruct (AtomSetImpl.mem a (qt G T3)) eqn:E3, (AtomSetImpl.mem a (qt G T1)) eqn:E1; try reflexivity.
  - apply Hk. apply AtomSetFacts.mem_iff in E1. exact E1.
  - exfalso. apply Ha. apply AtomSetImpl.diff_3;
      [ apply AtomSetFacts.mem_iff in E3; exact E3 | apply AtomSetFacts.not_mem_iff in E1; exact E1 ].
  - exfalso. apply AtomSetFacts.not_mem_iff in E3. apply E3. apply AtomSetFacts.mem_iff in E1.
    apply AtomSetImpl.diff_3; [ apply Hft; apply (AtomSetImpl.diff_1 E1) | apply (AtomSetImpl.diff_2 E1) ].
Qed.

Lemma grp_env_kind_wide : forall D G T1 T3 k1 rk1 k3 rk3 r,
  frv_typ T1 [<=] frv_typ T3 ->
  (forall r, r `in` qr G T1 -> rk3 r = rk1 r) ->
  r `notin` AtomSetImpl.diff (qr G T3) (qr G T1) ->
  drk (grp_env D G T3 k3 rk3) r = drk (grp_env D G T1 k1 rk1) r.
Proof.
  intros D G T1 T3 k1 rk1 k3 rk3 r Hfr Hk Hr. unfold grp_env, ext, extr. simpl.
  destruct (AtomSetImpl.mem r (qr G T3)) eqn:E3, (AtomSetImpl.mem r (qr G T1)) eqn:E1; try reflexivity.
  - apply Hk. apply AtomSetFacts.mem_iff in E1. exact E1.
  - exfalso. apply Hr. apply AtomSetImpl.diff_3;
      [ apply AtomSetFacts.mem_iff in E3; exact E3 | apply AtomSetFacts.not_mem_iff in E1; exact E1 ].
  - exfalso. apply AtomSetFacts.not_mem_iff in E3. apply E3. apply AtomSetFacts.mem_iff in E1.
    apply AtomSetImpl.diff_3; [ apply Hfr; apply (AtomSetImpl.diff_1 E1) | apply (AtomSetImpl.diff_2 E1) ].
Qed.

Lemma wide_env_respects : forall D G T1 T3 k1 rk1 k3 rk3,
  ftv_typ T1 [<=] ftv_typ T3 -> frv_typ T1 [<=] frv_typ T3 ->
  (forall a, a `in` qt G T1 -> k3 a = k1 a) ->
  (forall r, r `in` qr G T1 -> rk3 r = rk1 r) ->
  kres (grp_env D G T1 k1 rk1) (grp_env D G T3 k3 rk3) (drop_t (AtomSetImpl.diff (qt G T3) (qt G T1))) /\
  rkres (grp_env D G T1 k1 rk1) (grp_env D G T3 k3 rk3) (drop_r (AtomSetImpl.diff (qr G T3) (qr G T1))).
Proof.
  intros D G T1 T3 k1 rk1 k3 rk3 Hft Hfr Hk Hrk. split.
  - intros a. unfold kres.
    destruct (AtomSetImpl.mem a (AtomSetImpl.diff (qt G T3) (qt G T1))) eqn:Ex.
    + apply AtomSetFacts.mem_iff in Ex. rewrite (drop_t_in _ _ Ex). exact I.
    + apply AtomSetFacts.not_mem_iff in Ex. rewrite (drop_t_out _ _ Ex).
      pose proof (grp_env_sort_wide D G T1 T3 k1 rk1 k3 rk3 a Hft Hk Ex) as Hs.
      unfold grp_env, ext, extr in Hs |- *. simpl in Hs |- *. rewrite Hs. apply finer_refl.
  - intros r. unfold rkres.
    destruct (AtomSetImpl.mem r (AtomSetImpl.diff (qr G T3) (qr G T1))) eqn:Ex.
    + apply AtomSetFacts.mem_iff in Ex. rewrite (drop_r_in _ _ Ex).
      split; [ exact I | intros l _; reflexivity ].
    + apply AtomSetFacts.not_mem_iff in Ex. rewrite (drop_r_out _ _ Ex).
      rewrite <- (grp_env_kind_wide D G T1 T3 k1 rk1 k3 rk3 r Hfr Hrk Ex). apply rkok_self.
Qed.

(* ---- a derivation moves to the bigger row's environment ---- *)

Theorem typing_wide_env : forall D S Gb Gt T1 T3 k1 rk1 k3 rk3 e T,
  supp_ok D S -> uniq Gt ->
  ftv_typ T1 [<=] ftv_typ T3 -> frv_typ T1 [<=] frv_typ T3 ->
  (forall a, a `in` qt Gb T1 -> k3 a = k1 a) ->
  (forall r, r `in` qr Gb T1 -> rk3 r = rk1 r) ->
  ftv_ctx Gt [<=] ftv_ctx Gb `union` ftv_typ T1 -> frv_ctx Gt [<=] frv_ctx Gb `union` frv_typ T1 ->
  ftv_typ T [<=] ftv_ctx Gb `union` ftv_typ T1 -> frv_typ T [<=] frv_ctx Gb `union` frv_typ T1 ->
  typing (grp_env D Gb T1 k1 rk1) Gt e T -> typing (grp_env D Gb T3 k3 rk3) Gt e T.
Proof.
  intros D S Gb Gt T1 T3 k1 rk1 k3 rk3 e T HS Hu Hft Hfr Hk Hrk Hgt Hgr HTt HTr H.
  destruct (own_row_data D S Gb Gt T3 T1 k1 rk1 HS Hft Hfr Hgt Hgr) as (_ & _ & _ & _ & Hcs & Htr & Hcp).
  destruct (wide_env_respects D Gb T1 T3 k1 rk1 k3 rk3 Hft Hfr Hk Hrk) as [Hkr Hrr].
  pose proof (proj1 typing_tsubst_gen_mut _ Gt e T H _ _ Gt (grp_env D Gb T3 k3 rk3) _ _ _
                Hu (supp_ok_ext2 _ _ _ _ _ _ HS) (supp_ok_ext2 _ _ _ _ _ _ HS) Hkr Hrr Hcs Htr Hcp) as Hres.
  rewrite (ap_typ_fix _ _ T) in Hres; [ exact Hres | | ].
  - intros a Ha. apply drop_t_out. apply notin_drop_t. apply HTt. exact Ha.
  - intros r Hr'. apply drop_r_out. apply notin_drop_r. apply HTr. exact Hr'.
Qed.

Theorem field_typing_wide_env : forall D S Gb Gt T1 T3 k1 rk1 k3 rk3 fs R,
  supp_ok D S -> uniq Gt ->
  ftv_typ T1 [<=] ftv_typ T3 -> frv_typ T1 [<=] frv_typ T3 ->
  (forall a, a `in` qt Gb T1 -> k3 a = k1 a) ->
  (forall r, r `in` qr Gb T1 -> rk3 r = rk1 r) ->
  ftv_ctx Gt [<=] ftv_ctx Gb `union` ftv_typ T1 -> frv_ctx Gt [<=] frv_ctx Gb `union` frv_typ T1 ->
  ftv_row R [<=] ftv_ctx Gb `union` ftv_typ T1 -> frv_row R [<=] frv_ctx Gb `union` frv_typ T1 ->
  field_typing (grp_env D Gb T1 k1 rk1) Gt fs R -> field_typing (grp_env D Gb T3 k3 rk3) Gt fs R.
Proof.
  intros D S Gb Gt T1 T3 k1 rk1 k3 rk3 fs R HS Hu Hft Hfr Hk Hrk Hgt Hgr HTt HTr H.
  destruct (own_row_data D S Gb Gt T3 T1 k1 rk1 HS Hft Hfr Hgt Hgr) as (_ & _ & _ & _ & Hcs & Htr & Hcp).
  destruct (wide_env_respects D Gb T1 T3 k1 rk1 k3 rk3 Hft Hfr Hk Hrk) as [Hkr Hrr].
  pose proof (proj2 typing_tsubst_gen_mut _ Gt fs R H _ _ Gt (grp_env D Gb T3 k3 rk3) _ _ _
                Hu (supp_ok_ext2 _ _ _ _ _ _ HS) (supp_ok_ext2 _ _ _ _ _ _ HS) Hkr Hrr Hcs Htr Hcp) as Hres.
  rewrite (ap_row_fix _ _ R) in Hres; [ exact Hres | | ].
  - intros a Ha. apply drop_t_out. apply notin_drop_t. apply HTt. exact Ha.
  - intros r Hr'. apply drop_r_out. apply notin_drop_r. apply HTr. exact Hr'.
Qed.
