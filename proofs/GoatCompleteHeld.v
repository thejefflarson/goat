(* Completeness of algorithm W, stage 7.8a: the discharge of held equations
   (docs/design/phase7-proof-plan.md).

   A spread holds the equation [p => y = T] (GoatHeld.v), and a generalizing
   [let], a recursive group and the end of a closed run discharge what they hold
   with [dis].  Completeness has to say that [dis] succeeds when the
   derivation's substitution solves the equations, and that it leaves the
   substitution factoring through its result, as the unifier does
   ([Pkg], GoatCompleteRfRows.v).

   [dis] skips an equation whose presence is already [Bool], and otherwise
   unifies the field variable with the value's type.  Each such unification is
   an instance of [unify_tD_complete_full], so the discharge is the unifier's
   completeness iterated down the list, with the equations that remain carried
   through each step ([apH]).  The hypothesis on an equation that [dis] unifies
   is [HEq]: its two types are in the fragment of 7.6 and the substitution makes
   them one type.  A substitution that solves an equation only because it makes
   the presence [Bool] while the two types differ is outside [HEq]: [dis] meets
   that case through [clash_d], and what [clash_d] needs is not proved here.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferW.
Require Import Goat.GoatHeld.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* What [dis] asks of an equation it unifies: both types are in the fragment
   over atoms below the supply with every entry present, and [Sg] makes them
   one type.  An equation whose presence is [Bool] is skipped and asks
   nothing. *)
Definition HEq (Sg : sub) (n : nat) (h : heq) : Prop :=
  pf (h_fld h) /\ pf (h_val h) /\ atT n (h_fld h) /\ atT n (h_val h) /\
  ps Sg (h_fld h) /\ ps Sg (h_val h) /\ teq (apT Sg (h_fld h)) (apT Sg (h_val h)).

Definition HOkC (Sg : sub) (n : nat) (H : list heq) : Prop :=
  Forall (fun h => is_bool (h_pres h) = false -> HEq Sg n h) H.

Lemma is_bool_ap : forall s P, is_bool (apT s P) = false -> is_bool P = false.
Proof.
  intros s P H. destruct P; try reflexivity.
  unfold apT in H. simpl in H. discriminate H.
Qed.

Section Held.

Variable DT : denv.

(* A step carries the equations that remain: each one that [dis] would still
   unify stays in the fragment, and [S2] makes its two types one type because
   [Sg] did. *)
Lemma HOkC_step : forall Sg n s D' n' S2 H,
  Pkg DT Sg n s D' n' S2 -> HOkC Sg n H -> HOkC S2 n' (apH s H).
Proof.
  intros Sg n s D' n' S2 H HP. induction H as [|h H IH]; intros Hk; simpl; [ constructor | ].
  inversion Hk as [|h' H' Hh Hrest]; subst. constructor.
  - intros Hb. cbn [apE h_pres] in Hb. pose proof (Hh (is_bool_ap s _ Hb)) as (F1 & V1 & A1 & AV & P1 & PV & Ht).
    destruct (pkg_ap_T DT Sg n s D' n' S2 _ HP F1 A1 P1) as (F2 & A2 & P2).
    destruct (pkg_ap_T DT Sg n s D' n' S2 _ HP V1 AV PV) as (V2 & AV2 & PV2).
    refine (conj F2 (conj V2 (conj A2 (conj AV2 (conj P2 (conj PV2 _)))))).
    cbn [apE h_fld h_val].
    eapply teq_trans; [ apply teq_sym; exact (pkg_fac_T DT Sg n s D' n' S2 _ HP A1) | ].
    eapply teq_trans; [ exact Ht | exact (pkg_fac_T DT Sg n s D' n' S2 _ HP AV) ].
  - exact (IH Hrest).
Qed.

(* The discharge of a list of equations is complete: from some unifier fuel on
   it succeeds, and the derivation's substitution factors through its result by
   an extension that respects the environment it returns.  [k] is the bound on
   the number of equations, as in [dis_top]. *)
Lemma dis_core_complete : forall k H Sg D n,
  length H <= k -> DOk D n -> DrowW D -> KR D DT Sg -> HOkC Sg n H ->
  exists s D' n' S2, Stable (fun f => dis_core k f D H n = Some (s, D', n')) /\ Pkg DT Sg n s D' n' S2.
Proof.
  induction k as [|k IH]; intros H Sg D n Hl Hd Ht Hk HO.
  - destruct H as [|h H]; [ | simpl in Hl; lia ].
    exists sid, D, n, Sg. split; [ | exact (Pkg_id DT Sg D n Hd Ht Hk) ].
    exists 0. intros f _. reflexivity.
  - destruct H as [|h H].
    + exists sid, D, n, Sg. split; [ | exact (Pkg_id DT Sg D n Hd Ht Hk) ].
      exists 0. intros f _. reflexivity.
    + inversion HO as [|h' H' Hh Hrest]; subst. simpl in Hl.
      destruct (is_bool (h_pres h)) eqn:Hb.
      * destruct (IH H Sg D n ltac:(lia) Hd Ht Hk Hrest) as (s & D' & n' & S2 & St & HP).
        exists s, D', n', S2. split; [ | exact HP ].
        eapply Stable_mono; [ | exact St ]. intros f Hf. cbn [dis_core]. rewrite Hb. exact Hf.
      * destruct (Hh eq_refl) as (F1 & V1 & A1 & AV & P1 & PV & Ht1).
        destruct (unify_tD_complete_full DT D Sg (h_fld h) (h_val h) n Hd Ht Hk F1 V1 A1 AV P1 PV Ht1)
          as (s1 & D1 & n1 & S2 & St1 & HP1).
        pose proof HP1 as HP1'. destruct HP1 as (Hl1 & Hd1 & Ht1' & Hk1 & _).
        destruct (IH (apH s1 H) S2 D1 n1 ltac:(unfold apH; rewrite length_map; lia) Hd1 Ht1' Hk1
                    (HOkC_step Sg n s1 D1 n1 S2 H HP1' Hrest)) as (s2 & D2 & n2 & S3 & St2 & HP2).
        exists (scomp s2 s1), D2, n2, S3. split.
        -- pose proof (Stable_and _ _ (Stable_mono _ _ (fun f H => proj1 H) St1) St2) as HSt.
           eapply Stable_mono; [ | exact HSt ]. intros f (E1 & E2). cbn [dis_core]. rewrite Hb, E1, E2. reflexivity.
        -- exact (Pkg_comp DT Sg n s1 D1 n1 S2 s2 D2 n2 S3 HP1' HP2).
Qed.

(* A substitution that makes the presences of the cut set [Bool] steps along them as it
   does along any unification: the step changes nothing it already said. *)
Lemma Pkg_bs : forall Sg D n ps,
  DOk D n -> DrowW D -> KR D DT Sg -> (forall p, In p ps -> sT Sg p = typ_Bool) ->
  Pkg DT Sg n (bool_sub ps) D n Sg.
Proof.
  intros Sg D n ps Hd Ht Hk Hps.
  destruct (bool_sub_agree Sg ps Hps) as [A0t A0r].
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  refine (conj (le_n n) (conj Hd (conj Ht (conj Hk (conj _ (conj _ (Cov_refl Sg))))))).
  - intros x Hx. refine (conj _ (conj _ (conj _ _))).
    + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex.
      * exact (atT_V DT n x Hx).
      * exact (atT_scalar n typ_Bool (fun y => ltac:(simpl; fsetdec)) (fun y => ltac:(simpl; fsetdec))).
    + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    + rewrite <- (A0t x). apply teq_refl.
  - intros q Hq. rewrite Hu2. refine (conj I (conj (atR_V DT n q Hq) (conj I _))).
    exact (req_refl _).
Qed.

(* The discharge cuts the cycles first ([joint_cut]); a substitution that solves the
   equations as the derivation's does makes each presence of the cut set [Bool]. *)
Lemma dis_complete : forall k H Sg D n,
  length H <= k -> DOk D n -> DrowW D -> KR D DT Sg -> HOkC Sg n H ->
  (forall p, In p (joint_cut D H) -> sT Sg p = typ_Bool) ->
  exists s D' n' S2, Stable (fun f => dis k f D H n = Some (s, D', n')) /\ Pkg DT Sg n s D' n' S2.
Proof.
  intros k H Sg D n Hl Hd Ht Hk HO Hc. unfold dis.
  destruct (joint_cut D H) as [|p0 ps0] eqn:Ej.
  - exact (dis_core_complete k H Sg D n Hl Hd Ht Hk HO).
  - assert (HP0 : Pkg DT Sg n (bool_sub (p0 :: ps0)) D n Sg)
      by (apply Pkg_bs; [ exact Hd | exact Ht | exact Hk | exact Hc ]).
    destruct (dis_core_complete k (apH (bool_sub (p0 :: ps0)) H) Sg D n
                ltac:(unfold apH; rewrite length_map; exact Hl) Hd Ht Hk
                (HOkC_step Sg n _ D n Sg H HP0 HO)) as (s & D' & n' & S2 & St & HP).
    exists (scomp s (bool_sub (p0 :: ps0))), D', n', S2. split.
    + eapply Stable_mono; [ | exact St ]. intros f Hf. rewrite Hf. reflexivity.
    + exact (Pkg_comp DT Sg n _ D n Sg s D' n' S2 HP0 HP).
Qed.

Lemma dis_top_complete : forall H Sg D n,
  DOk D n -> DrowW D -> KR D DT Sg -> HOkC Sg n H ->
  (forall p, In p (joint_cut D H) -> sT Sg p = typ_Bool) ->
  exists s D' n' S2, Stable (fun f => dis_top f D H n = Some (s, D', n')) /\ Pkg DT Sg n s D' n' S2.
Proof.
  intros H Sg D n Hd Ht Hk HO Hc.
  exact (dis_complete (S (length H)) H Sg D n (Nat.le_succ_diag_r _) Hd Ht Hk HO Hc).
Qed.

(* The closed entry point: a run of [infer] that holds equations, whose type and
   equations the derivation's substitution reads, is discharged, and the type
   the closed run returns is the run's type under the discharge. *)
Theorem infer_closed_elab_held : forall e s D T n e' H Sg,
  Stable (fun f => infer f d_any nil e 0 = Some (s, D, T, n, e', H)) ->
  DOk D n -> DrowW D -> KR D DT Sg -> HOkC Sg n H -> atT n T ->
  (forall p, In p (joint_cut D H) -> sT Sg p = typ_Bool) ->
  exists d D' n' S2,
    Stable (fun f => infer_closed_elab f e = Some (D', apT d T, e')) /\
    Pkg DT Sg n d D' n' S2 /\ teq (apT Sg T) (apT S2 (apT d T)).
Proof.
  intros e s D T n e' H Sg Hinf Hd Ht Hk HO HT Hc.
  destruct (dis_top_complete H Sg D n Hd Ht Hk HO Hc) as (d & D' & n' & S2 & St & HP).
  exists d, D', n', S2.
  refine (conj _ (conj HP (pkg_fac_T DT Sg n d D' n' S2 T HP HT))).
  pose proof (Stable_and _ _ Hinf St) as HSt.
  eapply Stable_mono; [ | exact HSt ]. intros f (E1 & E2).
  unfold infer_closed_elab. rewrite E1. rewrite E2. reflexivity.
Qed.

End Held.
