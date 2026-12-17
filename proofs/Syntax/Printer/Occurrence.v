(* A bound index that occurs in a term is mentioned by its instantiation: the
   bound index [i] read at depth [k + D] is the free variable the parser gives
   its binder's name, and a projection of member [l] from a group is the member's
   own name. This turns the syntactic condition of [LateSyn] into the mentions
   [DK_late] and [DK_group_late] ask for. *)

From Stdlib Require Import String List Arith Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Printer.Printer.
Require Import Goat.Syntax.Printer.Arm.
Require Import Goat.Syntax.Printer.Instantiate.
Require Import Goat.Syntax.Denotation.Runs.
Open Scope string_scope.
Open Scope list_scope.

Section HostGen.
Context {HS : HostSig}.

(* What the instantiated term must mention for the occurrence at [N]: the
   binder's name, or a member of the group bound there. *)
Definition HY (var_of : string -> termvar) (y : termvar) (p : option nat) (N : nat) (G : Grp) : Prop :=
  match p with
  | None => grp_size G N = None /\ y = var_of (nm N)
  | Some l => (exists m, grp_size G N = Some m) /\ y = var_of (gm N l)
  end.

Lemma hy_cons : forall var_of y p N G L m,
  N <> L -> HY var_of y p N G -> HY var_of y p N ((L, m) :: G).
Proof.
  intros var_of y p N G L m Hne H. destruct p as [l |]; cbn [HY] in *.
  - destruct H as [[m0 Hm] Hy]. split; [ exists m0 | exact Hy ].
    rewrite grp_size_there; [ exact Hm | exact (fun E => Hne (eq_sym E)) ].
  - destruct H as [Hg Hy]. split; [ | exact Hy ].
    rewrite grp_size_there; [ exact Hg | exact (fun E => Hne (eq_sym E)) ].
Qed.

Lemma occ_proj_other : forall p i a l,
  (forall j, a <> e_fvar_b j) -> occ p i (e_proj a l) = occ p i a.
Proof. intros p i a l H. destruct a; try reflexivity. exfalso. exact (H _ eq_refl). Qed.

Lemma occ_mention : forall var_of y,
  (forall e p i G k D N, k <= i -> i < k + D -> N = k + D - 1 - i -> HY var_of y p N G ->
     occ p i e -> y `in` fv_exp (inst_rec var_of G k D e)) /\
  (forall fs p i G k D N, k <= i -> i < k + D -> N = k + D - 1 - i -> HY var_of y p N G ->
     occ_fields p i fs -> y `in` fv_fields (inst_fields var_of G k D fs)) /\
  (forall ars : arms, forall (w : gdecl) p i G k D N, k <= i -> i < k + D -> N = k + D - 1 - i ->
     HY var_of y p N G ->
     occ_arms p i ars -> y `in` fv_arms (inst_arms var_of G k D ars)).
Proof.
  intros var_of y. apply exp_fields_mutind.
  - (* bound index *)
    intros j p i G k D N Hki Hik HN Hy Ho.
    cbn [occ] in Ho. destruct p as [l |]; [ destruct Ho | ]. subst j.
    cbn [inst_rec]. assert (Hlt : Nat.ltb i k = false) by (apply Nat.ltb_ge; exact Hki).
    rewrite Hlt. cbn [fv_exp]. destruct Hy as [_ ->]. subst N.
    fsetdec.
  - intros z p i G k D N _ _ _ _ Ho. destruct Ho.
  - intros n p i G k D N _ _ _ _ Ho. destruct Ho.
  - intros d p i G k D N _ _ _ _ Ho. destruct Ho.
  - intros p i G k D N _ _ _ _ Ho. destruct Ho.
  - intros p i G k D N _ _ _ _ Ho. destruct Ho.
  - (* abs *)
    intros b IH p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    exact (IH p (S i) G (S k) D N ltac:(lia) ltac:(lia) ltac:(lia) Hy Ho).
  - (* app *)
    intros a IHa b IHb p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    destruct Ho as [Ho | Ho].
    + pose proof (IHa p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHb p i G k D N Hki Hik HN Hy Ho). fsetdec.
  - (* let *)
    intros a IHa b IHb p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    destruct Ho as [Ho | Ho].
    + pose proof (IHa p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHb p (S i) G (S k) D N ltac:(lia) ltac:(lia) ltac:(lia) Hy Ho). fsetdec.
  - (* letrec *)
    intros fs IHfs b IHb p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    assert (Hy' : HY var_of y p N ((k + D, flen fs) :: G)) by (apply hy_cons; [ lia | exact Hy ]).
    destruct Ho as [Ho | Ho].
    + pose proof (IHfs p (S i) ((k + D, flen fs) :: G) (S k) D N
                    ltac:(lia) ltac:(lia) ltac:(lia) Hy' Ho). fsetdec.
    + pose proof (IHb p (S i) ((k + D, flen fs) :: G) (S k) D N
                    ltac:(lia) ltac:(lia) ltac:(lia) Hy' Ho). fsetdec.
  - (* record *)
    intros fs IH p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    exact (IH p i G k D N Hki Hik HN Hy Ho).
  - (* projection *)
    intros a IH l p i G k D N Hki Hik HN Hy Ho.
    destruct (bvar_or_not a) as [[j ->] | Hnb].
    + cbn [occ] in Ho. cbn [inst_rec].
      assert (Hj : j = i) by (destruct p as [l0 |]; [ destruct Ho as [Hj _]; exact Hj | exact Ho ]).
      subst j. assert (Hlt : Nat.ltb i k = false) by (apply Nat.ltb_ge; exact Hki).
      rewrite Hlt. rewrite <- HN.
      destruct p as [l0 |]; cbn [HY] in Hy.
      * destruct Ho as [_ <-]. destruct Hy as [[m Hm] ->]. rewrite Hm. cbn [fv_exp]. fsetdec.
      * destruct Hy as [Hg ->]. rewrite Hg. cbn [fv_exp]. fsetdec.
    + rewrite (occ_proj_other p i a l Hnb) in Ho.
      rewrite (inst_proj_other var_of G k D a l Hnb). cbn [fv_exp].
      exact (IH p i G k D N Hki Hik HN Hy Ho).
  - intros p i G k D N _ _ _ _ Ho. destruct Ho.
  - intros q p i G k D N _ _ _ _ Ho. destruct Ho.
  - (* conditional *)
    intros a IHa b IHb c IHc p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    destruct Ho as [Ho | [Ho | Ho]].
    + pose proof (IHa p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHb p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHc p i G k D N Hki Hik HN Hy Ho). fsetdec.
  - (* operation *)
    intros a IHa o b IHb p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    destruct Ho as [Ho | Ho].
    + pose proof (IHa p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHb p i G k D N Hki Hik HN Hy Ho). fsetdec.
  - intros a IH p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    exact (IH p i G k D N Hki Hik HN Hy Ho).
  - intros w tg a IH p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    exact (IH p i G k D N Hki Hik HN Hy Ho).
  - (* match *)
    intros w a IHa ars IHars p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    destruct Ho as [Ho | Ho].
    + pose proof (IHa p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHars w p i G k D N Hki Hik HN Hy Ho). fsetdec.
  - (* spread *)
    intros a IHa l b IHb p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    destruct Ho as [Ho | Ho].
    + pose proof (IHa p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHb p i G k D N Hki Hik HN Hy Ho). fsetdec.
  - intros a IH l p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    exact (IH p i G k D N Hki Hik HN Hy Ho).
  - intros a IH p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    exact (IH p i G k D N Hki Hik HN Hy Ho).
  - intros a IH p i G k D N Hki Hik HN Hy Ho. cbn [occ] in Ho. cbn [inst_rec fv_exp].
    exact (IH p i G k D N Hki Hik HN Hy Ho).
  - intros p i G k D N _ _ _ _ Ho. destruct Ho.
  - (* field *)
    intros l e IHe fs IHfs p i G k D N Hki Hik HN Hy Ho. cbn [occ_fields] in Ho.
    cbn [inst_fields fv_fields].
    destruct Ho as [Ho | Ho].
    + pose proof (IHe p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHfs p i G k D N Hki Hik HN Hy Ho). fsetdec.
  - intros l e IHe fs IHfs p i G k D N Hki Hik HN Hy Ho. cbn [occ_fields] in Ho.
    cbn [inst_fields fv_fields].
    destruct Ho as [Ho | Ho].
    + pose proof (IHe p i G k D N Hki Hik HN Hy Ho). fsetdec.
    + pose proof (IHfs p i G k D N Hki Hik HN Hy Ho). fsetdec.
  - intros w p i G k D N _ _ _ _ Ho. destruct Ho.
  - intros e IH w p i G k D N Hki Hik HN Hy Ho. cbn [occ_arms] in Ho.
    cbn [inst_arms fv_arms]. exact (IH p i G k D N Hki Hik HN Hy Ho).
  - intros tg b IHb ars IHars w p i G k D N Hki Hik HN Hy Ho. cbn [occ_arms] in Ho.
    cbn [inst_arms fv_arms].
    destruct Ho as [Ho | Ho].
    + pose proof (IHb p (S i) G (S k) D N ltac:(lia) ltac:(lia) ltac:(lia) Hy Ho). fsetdec.
    + pose proof (IHars w p i G k D N Hki Hik HN Hy Ho). fsetdec.
Qed.

Lemma nth_error_gnames : forall D n l i, l < n ->
  nth_error (gnames D i n) l = Some (gm D (i + l)).
Proof.
  intros D n. induction n as [| n IH]; intros l i Hl; [ lia | ].
  cbn [gnames]. destruct l as [| l]; cbn [nth_error].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH l (S i) ltac:(lia)). replace (S i + l) with (i + S l) by lia. reflexivity.
Qed.

Lemma late_mentions : forall var_of G1 y p i D N v,
  i < D -> N = D - 1 - i -> HY var_of y p N G1 -> occ p i v ->
  mentions y (inst_rec var_of G1 0 D v) = true.
Proof.
  intros var_of G1 y p i D N v Hi HN Hy Ho. unfold mentions. apply AtomSetImpl.mem_1.
  exact (proj1 (occ_mention var_of y) v p i G1 0 D N ltac:(lia) ltac:(lia) ltac:(lia) Hy Ho).
Qed.

(* The syntactic condition on a group after a binding gives the mentions that
   keep it where it is written. The binding is at depth [P], the group's binder
   at [S P]. *)
Lemma late_sem : forall var_of G P fs ctx0,
  grp_size G P = None -> LateSyn fs ->
  existsb (mentions_any (var_of (nm P) :: ctx0))
    (List.map (inst_rec var_of ((S P, flen fs) :: G) 0 (S (S P))) (fvals fs)) = true /\
  run_linked (List.map var_of (gnames (S P) 0 (flen fs)))
    (List.map (inst_rec var_of ((S P, flen fs) :: G) 0 (S (S P))) (fvals fs)) /\
  (flen fs = 1 ->
   existsb (mentions_any (List.map var_of (gnames (S P) 0 (flen fs))))
     (List.map (inst_rec var_of ((S P, flen fs) :: G) 0 (S (S P))) (fvals fs)) = true).
Proof.
  intros var_of G P fs ctx0 HG (Hx & Hlink & Hself).
  refine (conj _ (conj _ _)).
  - destruct Hx as (v & Hin & Ho). apply existsb_exists.
    exists (inst_rec var_of ((S P, flen fs) :: G) 0 (S (S P)) v).
    split; [ apply in_map; exact Hin | ].
    apply mentions_any_iff. exists (var_of (nm P)). split; [ left; reflexivity | ].
    refine (late_mentions var_of _ _ None 1 (S (S P)) P v ltac:(lia) ltac:(lia) _ Ho).
    cbn [HY]. split; [ | reflexivity ]. rewrite grp_size_there; [ exact HG | lia ].
  - intros j Hj0 Hjn. rewrite length_map, gnames_length in Hjn.
    destruct (Hlink j Hj0 Hjn) as (a & l & v & Ha & Hjl & Hl & Hnth & Ho).
    unfold cut_linked. apply existsb_exists.
    exists (inst_rec var_of ((S P, flen fs) :: G) 0 (S (S P)) v). split.
    + apply (List.nth_error_In _ a). rewrite nth_error_firstn.
      assert (Hab : Nat.ltb a j = true) by (apply Nat.ltb_lt; exact Ha). rewrite Hab.
      rewrite nth_error_map, Hnth. reflexivity.
    + apply mentions_any_iff. exists (var_of (gm (S P) l)). split.
      * apply (List.nth_error_In _ (l - j)). rewrite nth_error_skipn.
        replace (j + (l - j)) with l by lia.
        rewrite nth_error_map, (nth_error_gnames (S P) (flen fs) l 0 Hl). reflexivity.
      * refine (late_mentions var_of _ _ (Some l) 0 (S (S P)) (S P) v ltac:(lia) ltac:(lia) _ Ho).
        cbn [HY]. split; [ exists (flen fs); apply grp_size_here | reflexivity ].
  - intros H1. destruct (Hself H1) as (v & Hnth & Ho). apply existsb_exists.
    exists (inst_rec var_of ((S P, flen fs) :: G) 0 (S (S P)) v). split.
    + apply (List.nth_error_In _ 0). rewrite nth_error_map, Hnth. reflexivity.
    + apply mentions_any_iff. exists (var_of (gm (S P) 0)). split.
      * apply (List.nth_error_In _ 0).
        rewrite nth_error_map, (nth_error_gnames (S P) (flen fs) 0 0 ltac:(lia)). reflexivity.
      * refine (late_mentions var_of _ _ (Some 0) 0 (S (S P)) (S P) v ltac:(lia) ltac:(lia) _ Ho).
        cbn [HY]. split; [ exists (flen fs); apply grp_size_here | reflexivity ].
Qed.

End HostGen.
