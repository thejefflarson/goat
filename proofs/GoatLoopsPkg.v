(* The simulation carried across W's steps (docs/design/phase7-proof-plan.md,
   7.8bl, slice S4).

   [PA] is the set of presence atoms: they occur in W's types only as an
   entry's presence, and no other atom does there ([Pos]).  [Ptw] says a
   step [s] (from [D], [Sg] and the supply [n] to [D'], [S2]) keeps the
   simulation at a new map [ht']/[hr'] and presence set [PA']: each old
   type atom's generator term simulates its image, each old row atom's
   likewise, and each old presence atom's image is [Bool], [Unit] (with a
   [Unit] generator term) or a presence atom with the same generator term
   and the same derivation choice ([PresImg]).  [Ptw_ap] moves a simulated
   type across such a step, and [Ptw_comp] composes two steps.

   [XT]/[XR] are what a unifier call promises for the simulation: for every
   map and presence set under which one generator term simulates both sides
   of the call, the step it returns is a [Ptw] step.  [SimT]/[SimR] name that
   premise for one map, for statements that take the map before the step. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Stdlib.Lists.List.

Definition Pos (PA : atom -> Prop) (T : typ) : Prop := tok (fun x => ~ PA x) (fun _ => True) PA T.
Definition PosR (PA : atom -> Prop) (R : row) : Prop := rok (fun x => ~ PA x) (fun _ => True) PA R.

Lemma tok_at : forall n (A B C : atom -> Prop),
  (forall T, tok A B C T -> atT n T ->
     tok (fun x => A x /\ old n x) (fun q => B q /\ old n q) (fun p => C p /\ old n p) T) /\
  (forall R, rok A B C R -> atR n R ->
     rok (fun x => A x /\ old n x) (fun q => B q /\ old n q) (fun p => C p /\ old n p) R).
Proof.
  intros n A B C. split.
  - intros T H [A1 A2]. refine (proj1 (tok_and A B C (old n) (old n) (old n)) T H _).
    apply (proj1 (tok_of_ftv (old n) (old n) (old n))); [ intros x Hx; exact (conj (A1 x Hx) (A1 x Hx)) | exact A2 ].
  - intros R H [A1 A2]. refine (proj2 (tok_and A B C (old n) (old n) (old n)) R H _).
    apply (proj2 (tok_of_ftv (old n) (old n) (old n))); [ intros x Hx; exact (conj (A1 x Hx) (A1 x Hx)) | exact A2 ].
Qed.

Lemma lack_tail_lacks : forall D n l R r m,
  rk_lacks (drk D r) m = true -> rk_lacks (drk (lack_tail D n l R) r) m = true.
Proof.
  intros D n l R r m H. unfold lack_tail. destruct (row_tail R) as [q|]; [ | exact H ].
  destruct (inb q n); [ | exact H ]. cbn [drk rupd]. destruct (Atom.eq_dec r q) as [->|_]; [ | exact H ].
  cbn [rk_lacks rk_lack]. rewrite H. apply Bool.orb_true_r.
Qed.

Lemma tok_nf : forall (A B C : atom -> Prop) D,
  (forall T, tok A B C T -> tok A B C (nfT D T)) /\ (forall R, rok A B C R -> rok A B C (nfR D R)).
Proof.
  intros A B C D. apply typ_row_mutind; cbn [tok rok nfT nfR]; try (intros; assumption).
  - intros X IHA Y IHB [H1 H2]. exact (conj (IHA H1) (IHB H2)).
  - intros R IH H. exact (IH H).
  - intros w X IH H. exact (IH H).
  - intros l T IHT R IHR [H1 H2]. exact (conj (IHT H1) (IHR H2)).
  - intros l P _ T IHT R IHR (H0 & H1 & H2). destruct (is_abs P && rlacksD D l (nfR D R)).
    + exact (IHR H2).
    + cbn [rok]. refine (conj _ (conj (IHT H1) (IHR H2))). destruct P; exact H0.
Qed.

Lemma Pos_nfT : forall PA D T, Pos PA T -> Pos PA (nfT D T).
Proof. intros PA D T H. exact (proj1 (tok_nf _ _ _ D) T H). Qed.

Lemma Pos_nf : forall PA D R, PosR PA R -> PosR PA (nfR D R).
Proof. intros PA D R H. exact (proj2 (tok_nf _ _ _ D) R H). Qed.

Section Ptw.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Local Notation sim := (gsimT (ax_live E)).

(* An environment that lacks more keeps the simulation. *)
Lemma hsim_lacks : forall ht hr D D1 Sg,
  (forall r m, rk_lacks (drk D r) m = true -> rk_lacks (drk D1 r) m = true) ->
  (forall T G, hsim E ht hr D DT Sd Sr Sg G T -> hsim E ht hr D1 DT Sd Sr Sg G T) /\
  (forall R X, hsimR E ht hr D DT Sd Sr Sg X R -> hsimR E ht hr D1 DT Sd Sr Sg X R).
Proof.
  intros ht hr D D1 Sg Hl. apply typ_row_mutind; cbn [hsim hsimR]; try (intros; assumption).
  - intros A IHA B IHB G (GA & GB & Hg & HA & HB). exists GA, GB. exact (conj Hg (conj (IHA _ HA) (IHB _ HB))).
  - intros R IH G (GR & Hg & HR). exists GR. exact (conj Hg (IH _ HR)).
  - intros w A IH G (GA & Hg & HA). exists GA. exact (conj Hg (IH _ HA)).
  - intros r X H m Hm. apply H. destruct (rk_lacks (drk D r) m) eqn:Ek; [ | reflexivity ].
    rewrite (Hl r m Ek) in Hm. discriminate Hm.
  - intros l T IHT R IHR X (Hp & HT & HR). exact (conj Hp (conj (IHT _ HT) (IHR _ HR))).
  - intros l P _ T IHT R IHR X (Hi & HR). refine (conj _ (IHR _ HR)).
    intros Ha. destruct (Hi Ha) as (Hn & Hpp & HT). exact (conj Hn (conj Hpp (IHT _ HT))).
Qed.

(* The front entry of a row whose presence is not absent. *)
Lemma front_sim : forall ht hr D Sg PA GR R l P T R', row_head R = Some (l, P, T, R') -> is_abs P = false ->
  hsimR E ht hr D DT Sd Sr Sg GR R -> PosR PA R ->
  hsim E ht hr D DT Sd Sr Sg (gfld GR l) T /\ Pos PA T /\
  hsimR E ht hr D DT Sd Sr Sg (grest GR l) R' /\ PosR PA R'.
Proof.
  intros ht hr D Sg PA GR R l P T R' Hh Ha H O.
  destruct R as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; cbn [row_head] in Hh; try discriminate Hh;
    injection Hh as <- <- <- <-.
  - destruct H as (_ & HT & HR). destruct O as [OT OR]. exact (conj HT (conj OT (conj HR OR))).
  - destruct H as (Hi & HR). destruct (Hi Ha) as (_ & _ & HT). destruct O as (_ & OT & OR).
    exact (conj HT (conj OT (conj HR OR))).
Qed.

Definition Ptw (D : denv) (PA PA' : atom -> Prop) (ht ht' : atom -> gty) (hr hr' : atom -> grow)
  (n : nat) (Sg s : sub) (D' : denv) (S2 : sub) : Prop :=
  (forall x, old n x -> ~ PA x ->
     hsim E ht' hr' D' DT Sd Sr S2 (ht x) (sT s x) /\ Pos PA' (sT s x)) /\
  (forall q, old n q -> hsimR E ht' hr' D' DT Sd Sr S2 (hr q) (sR s q) /\ PosR PA' (sR s q)) /\
  (forall p, old n p -> PA p -> PresImg E DT ht ht' Sg S2 s p /\ presok PA' (sT s p)).

Definition XT (D : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (S2 : sub) (T1 T2 : typ) : Prop :=
  forall ht hr PA G, hsim E ht hr D DT Sd Sr Sg G T1 -> hsim E ht hr D DT Sd Sr Sg G T2 ->
    Pos PA T1 -> Pos PA T2 -> exists ht' hr' PA', Ptw D PA PA' ht ht' hr hr' n Sg s D' S2.

Definition XR (D : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (S2 : sub) (R1 R2 : row) : Prop :=
  forall ht hr PA GR, hsimR E ht hr D DT Sd Sr Sg GR R1 -> hsimR E ht hr D DT Sd Sr Sg GR R2 ->
    PosR PA R1 -> PosR PA R2 -> exists ht' hr' PA', Ptw D PA PA' ht ht' hr hr' n Sg s D' S2.

(* One map and presence set under which one generator term simulates both sides of a call. *)
Definition SimT (ht : atom -> gty) (hr : atom -> grow) (PA : atom -> Prop) (G : gty) (D : denv) (Sg : sub)
  (T1 T2 : typ) : Prop :=
  hsim E ht hr D DT Sd Sr Sg G T1 /\ hsim E ht hr D DT Sd Sr Sg G T2 /\ Pos PA T1 /\ Pos PA T2.

Definition SimR (ht : atom -> gty) (hr : atom -> grow) (PA : atom -> Prop) (GR : grow) (D : denv) (Sg : sub)
  (R1 R2 : row) : Prop :=
  hsimR E ht hr D DT Sd Sr Sg GR R1 /\ hsimR E ht hr D DT Sd Sr Sg GR R2 /\ PosR PA R1 /\ PosR PA R2.

Lemma Ptw_ap : forall D PA PA' ht ht' hr hr' n Sg s D' n' S2,
  Ptw D PA PA' ht ht' hr hr' n Sg s D' S2 -> PkgF DT D Sg n s D' n' S2 ->
  (forall T G, hsim E ht hr D DT Sd Sr Sg G T -> Pos PA T -> atT n T ->
     hsim E ht' hr' D' DT Sd Sr S2 G (apT s T) /\ Pos PA' (apT s T)) /\
  (forall R X, hsimR E ht hr D DT Sd Sr Sg X R -> PosR PA R -> atR n R ->
     hsimR E ht' hr' D' DT Sd Sr S2 X (apR s R) /\ PosR PA' (apR s R)).
Proof.
  intros D PA PA' ht ht' hr hr' n Sg s D' n' S2 (Px & Pq & Pp) Pk.
  destruct Pk as ((_ & _ & Hrk & _) & _).
  set (Ot := fun x => ~ PA x /\ old n x). set (Or := fun q : atom => True /\ old n q).
  set (Op := fun p => PA p /\ old n p).
  pose proof (hsim_ap E DT Sd Sr ht ht' hr hr' D D' Sg S2 s Ot Or Op Hub
    (fun x H => proj1 (Px x (proj2 H) (proj1 H))) (fun q H => proj1 (Pq q (proj2 H)))
    (fun q m H Hm => proj2 (Hrk q) m Hm) (fun p H => proj1 (Pp p (proj2 H) (proj1 H)))) as [HT HR].
  pose proof (tok_ap Ot Or Op (fun x => ~ PA' x) (fun _ => True) PA' s
    (fun x H => proj2 (Px x (proj2 H) (proj1 H))) (fun q H => proj2 (Pq q (proj2 H)))
    (fun p H => proj2 (Pp p (proj2 H) (proj1 H)))) as [OT OR].
  split.
  - intros T G H HP HA. pose proof (proj1 (tok_at n _ _ _) T HP HA) as O.
    exact (conj (HT T G H O) (OT T O)).
  - intros R X H HP HA. pose proof (proj2 (tok_at n _ _ _) R HP HA) as O.
    exact (conj (HR R X H O) (OR R O)).
Qed.

Lemma Ptw_comp : forall D PA PA1 PA2 ht ht1 ht2 hr hr1 hr2 n Sg s1 D1 n1 S2 s2 D2 n2 S3,
  Ptw D PA PA1 ht ht1 hr hr1 n Sg s1 D1 S2 -> PkgF DT D Sg n s1 D1 n1 S2 ->
  Ptw D1 PA1 PA2 ht1 ht2 hr1 hr2 n1 S2 s2 D2 S3 -> PkgF DT D1 S2 n1 s2 D2 n2 S3 ->
  Ptw D PA PA2 ht ht2 hr hr2 n Sg (scomp s2 s1) D2 S3.
Proof.
  intros D PA PA1 PA2 ht ht1 ht2 hr hr1 hr2 n Sg s1 D1 n1 S2 s2 D2 n2 S3 P1 K1 P2 K2.
  destruct (Ptw_ap _ _ _ _ _ _ _ _ _ _ _ _ _ P2 K2) as [AT AR].
  destruct P1 as (Px & Pq & Pp). pose proof K1 as (((_ & _ & _ & _ & Kx & Kq & _) & _) & _).
  refine (conj _ (conj _ _)).
  - intros x Hx Hn. destruct (Px x Hx Hn) as [H O]. destruct (Kx x Hx) as (_ & A & _).
    exact (AT _ _ H O A).
  - intros q Hq. destruct (Pq q Hq) as [H O]. destruct (Kq q Hq) as (_ & A & _).
    exact (AR _ _ H O A).
  - intros p Hp Hpa. destruct (Pp p Hp Hpa) as [I1 O1]. destruct (Kx p Hp) as (_ & [A1 _] & _).
    unfold PresImg. change (sT (scomp s2 s1) p) with (apT s2 (sT s1 p)).
    unfold PresImg in I1. destruct I1 as [Eb|[[Eu Hu]|(p' & Ev & Hs & Hd)]].
    + rewrite Eb. split; [ left; reflexivity | exact I ].
    + rewrite Eu. split; [ right; left; exact (conj eq_refl Hu) | exact I ].
    + rewrite Ev in O1 |- *. rewrite Ev in A1. cbn [presok] in O1.
      assert (Ho : old n1 p') by (apply A1; cbn [ftv_typ]; fsetdec).
      destruct P2 as (_ & _ & Pp2). destruct (Pp2 p' Ho O1) as [I2 O2].
      change (apT s2 (typ_Var p')) with (sT s2 p'). refine (conj _ O2).
      unfold PresImg in I2. destruct I2 as [Eb|[[Eu Hu]|(p'' & Ev2 & Hs2 & Hd2)]].
      * left. exact Eb.
      * right. left. exact (conj Eu (sT_trans _ _ _ _ Hs Hu)).
      * right. right. exists p''. exact (conj Ev2 (conj (sT_trans _ _ _ _ Hs Hs2) (teqD_trans _ _ _ _ Hd2 Hd))).
Qed.

Lemma Ptw_id : forall D D' PA ht hr n Sg, Ptw D PA PA ht ht hr hr n Sg sid D' Sg.
Proof.
  intros D D' PA ht hr n Sg. refine (conj _ (conj _ _)).
  - intros x _ Hn. exact (conj (sT_refl _ _) Hn).
  - intros q _. split; [ | exact I ]. cbn [sR sid idr hsimR].
    intros m _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
  - intros p _ Hp. split; [ | exact Hp ]. right. right. exists p.
    exact (conj eq_refl (conj (sT_refl _ _) (teqD_refl _ _))).
Qed.

(* Deciding presence atoms absent. *)
Lemma Ptw_bs : forall D PA ht hr n Sg ps, (forall p, In p ps -> PA p) ->
  Ptw D PA PA ht ht hr hr n Sg (bool_sub ps) D Sg.
Proof.
  intros D PA ht hr n Sg ps Hps. refine (conj _ (conj _ _)).
  - intros x _ Hn. rewrite (bool_sub_out ps x (fun H => Hn (Hps x H))). exact (conj (sT_refl _ _) Hn).
  - intros q _. rewrite bool_sub_R. split; [ | exact I ]. cbn [hsimR].
    intros m _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
  - intros p _ Hp. unfold PresImg. destruct (in_dec Atom.eq_dec p ps) as [Hin|Hin].
    + rewrite (bool_sub_in ps p Hin). split; [ left; reflexivity | exact I ].
    + rewrite (bool_sub_out ps p Hin). split; [ | exact Hp ]. right. right. exists p.
      exact (conj eq_refl (conj (sT_refl _ _) (teqD_refl _ _))).
Qed.

End Ptw.
