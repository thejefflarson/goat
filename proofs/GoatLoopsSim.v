(* The cut premise of a bind read off the program's loops, through a
   simulation (docs/design/phase7-proof-plan.md, 7.8bf (2) as amended by
   7.8bl, slice S4).

   [hsim G T] says the generator term [G] simulates W's type [T]: it has
   [T]'s shape down to the variables, which it reads through [ht]/[hr], and
   a record's row [GR] gives every entry [T] holds present its presence and
   field ([gpres GR l], [gfld GR l]) and continues at [grest GR l].  An entry
   whose presence is [Bool] in [T] asks for nothing, and a tail row variable
   asks only for the labels its kind in [D] does not lack.  So W making an
   entry absent, dropping it at normalization, or recording a lack only
   weakens what [hsim] asks for, which a pairwise [gsim] of whole images
   would not survive.  A present entry whose presence is a variable names a
   live held triple whose field is the entry's field ([Prov]), with W's
   choice for the presence the derivation's at that triple.  [Int] and
   [Float] ask nothing: a literal's type is a sort, not an equation, and
   the sort pushes of W turn a variable into [Float] with no equation behind
   it; the walk never steps through a scalar.

   Because each entry continues at the rest of its label, a present entry
   whose label an earlier entry has would need [gpres (grest R l) l], which
   is [Bool], not to be [Bool]: rows [hsim] relates repeat no present label.

   (H1) for a pair [(T1, T2)] is one [G] that simulates both.  At a bind
   [a := T] with [hsim G (typ_Var a)] and [hsim G T], each presence [p] the
   bind cuts ([occ_pres a T]) is on an entry whose field returns to itself
   through [gstep]s, so [CutLoops] makes [p] [Bool]. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsCut.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Operators.

Section Sim.

Variable E : geqs.
Variable ht : atom -> gty.
Variable hr : atom -> grow.
Variable D : denv.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.
Variable Sg : sub.

Local Notation sim := (gsimT (ax_live E)).
Local Notation simR := (gsimR (ax_live E)).
Local Notation step := (gstep (ax_live E)).

Definition Prov (p : atom) (GF : gty) : Prop :=
  exists pi phi nu, In (pi, phi, nu) (held E) /\ live E pi /\ sim GF phi /\
    teqD DT (sT Sg p) (gevT Sd Sr pi).

Definition hpres (G GF : gty) (P : typ) : Prop :=
  match P with
  | typ_Var p => sim G (ht p) /\ Prov p GF
  | typ_Unit => sim G gt_Unit
  | _ => False
  end.

Fixpoint hsim (G : gty) (T : typ) : Prop :=
  match T with
  | typ_Int | typ_Float => True
  | typ_Bool => sim G gt_Bool
  | typ_Unit => sim G gt_Unit
  | typ_String => sim G gt_String
  | typ_Arrow A B => exists GA GB, sim G (gt_Arrow GA GB) /\ hsim GA A /\ hsim GB B
  | typ_Record R => exists GR, sim G (gt_Record GR) /\ hsimR GR R
  | typ_Var a => sim G (ht a)
  | typ_Grp w A => exists GA, sim G (gt_Grp w GA) /\ hsim GA A
  | typ_Bvar _ | typ_Mu _ => True
  end
with hsimR (GR : grow) (R : row) : Prop :=
  match R with
  | row_Empty => True
  | row_Var r => forall m, rk_lacks (drk D r) m = false ->
      sim (gpres GR m) (gpres (hr r) m) /\
      (~ sim (gpres GR m) gt_Bool -> sim (gfld GR m) (gfld (hr r) m))
  | row_Ext l T R' => sim (gpres GR l) gt_Unit /\ hsim (gfld GR l) T /\ hsimR (grest GR l) R'
  | row_Maybe l P T R' =>
      (is_abs P = false ->
         ~ sim (gpres GR l) gt_Bool /\ hpres (gpres GR l) (gfld GR l) P /\ hsim (gfld GR l) T) /\
      hsimR (grest GR l) R'
  end.

Lemma Prov_sim : forall p G G', Prov p G -> sim G G' -> Prov p G'.
Proof.
  intros p G G' (pi & phi & nu & Hh & Hl & Hs & Hd) H.
  exists pi, phi, nu. refine (conj Hh (conj Hl (conj _ Hd))). exact (sT_trans _ _ _ _ (sT_sym _ _ _ H) Hs).
Qed.

Lemma hpres_sim : forall G GF G' GF' P, hpres G GF P -> sim G G' -> sim GF GF' -> hpres G' GF' P.
Proof.
  intros G GF G' GF' P H Hg Hf. destruct P; cbn [hpres] in *; try contradiction.
  - exact (sT_trans _ _ _ _ (sT_sym _ _ _ Hg) H).
  - destruct H as [H1 H2]. exact (conj (sT_trans _ _ _ _ (sT_sym _ _ _ Hg) H1) (Prov_sim _ _ _ H2 Hf)).
Qed.

Lemma hsim_sim :
  (forall T G G', hsim G T -> sim G G' -> hsim G' T) /\
  (forall R X X', hsimR X R -> simR X X' -> hsimR X' R).
Proof.
  apply typ_row_mutind; cbn [hsim hsimR];
    try (intros G G' H Hg; exact (sT_trans _ _ _ _ (sT_sym _ _ _ Hg) H));
    try (intros; exact I).
  - intros A _ B _ G G' (GA & GB & H & HA & HB) Hg.
    exists GA, GB. exact (conj (sT_trans _ _ _ _ (sT_sym _ _ _ Hg) H) (conj HA HB)).
  - intros R _ G G' (GR & H & HR) Hg. exists GR. exact (conj (sT_trans _ _ _ _ (sT_sym _ _ _ Hg) H) HR).
  - intros x G G' H Hg. exact (sT_trans _ _ _ _ (sT_sym _ _ _ Hg) H).
  - intros w A _ G G' (GA & H & HA) Hg. exists GA. exact (conj (sT_trans _ _ _ _ (sT_sym _ _ _ Hg) H) HA).
  - intros r X X' H Hx m Hm. destruct (H m Hm) as [H1 H2].
    pose proof (sT_pres _ _ _ m Hx) as Ep. pose proof (sT_fld _ _ _ m Hx) as Ef.
    split; [ exact (sT_trans _ _ _ _ (sT_sym _ _ _ Ep) H1) | ].
    intros Hn. refine (sT_trans _ _ _ _ (sT_sym _ _ _ Ef) (H2 _)).
    intros Hb. exact (Hn (sT_trans _ _ _ _ (sT_sym _ _ _ Ep) Hb)).
  - intros l T IHT R IHR X X' (Hp & HT & HR) Hx.
    refine (conj (sT_trans _ _ _ _ (sT_sym _ _ _ (sT_pres _ _ _ l Hx)) Hp) (conj _ _)).
    + exact (IHT _ _ HT (sT_fld _ _ _ l Hx)).
    + exact (IHR _ _ HR (sR_rest _ _ _ l Hx)).
  - intros l P _ T IHT R IHR X X' (Hi & HR) Hx.
    pose proof (sT_pres _ _ _ l Hx) as Ep. pose proof (sT_fld _ _ _ l Hx) as Ef.
    refine (conj _ (IHR _ _ HR (sR_rest _ _ _ l Hx))).
    intros Ha. destruct (Hi Ha) as (Hn & Hpp & HT). refine (conj _ (conj _ (IHT _ _ HT Ef))).
    + intros Hb. exact (Hn (sT_trans _ _ _ _ Ep Hb)).
    + exact (hpres_sim _ _ _ _ P Hpp Ep Ef).
Qed.

(* [X] reads like the row [GR] at every label it has not already passed. *)
Definition Rd (X GR : grow) : Prop :=
  forall l, sim (gpres X l) gt_Bool \/ (sim (gpres X l) (gpres GR l) /\ sim (gfld X l) (gfld GR l)).

Lemma Rd_refl : forall GR, Rd GR GR.
Proof. intros GR l. right. exact (conj (sT_refl _ _) (sT_refl _ _)). Qed.

Lemma Rd_rest : forall X GR l, Rd X GR -> Rd (grest X l) GR.
Proof.
  intros X GR l H m. destruct (Nat.eq_dec m l) as [<-|Hne].
  - left. exact (sT_pres_rest _ X m).
  - destruct (H m) as [Hb|[Hp Hf]].
    + left. exact (sT_trans _ _ _ _ (sT_pres_rest_o _ X m l Hne) Hb).
    + right. exact (conj (sT_trans _ _ _ _ (sT_pres_rest_o _ X m l Hne) Hp)
                         (sT_trans _ _ _ _ (sT_fld_rest_o _ X m l Hne) Hf)).
Qed.

Lemma Rd_at : forall X GR l, Rd X GR -> ~ sim (gpres X l) gt_Bool ->
  sim (gpres X l) (gpres GR l) /\ sim (gfld X l) (gfld GR l).
Proof. intros X GR l H Hn. destruct (H l) as [Hb|Hs]; [ contradiction | exact Hs ]. Qed.

Lemma fld_step : forall X GR l, Rd X GR -> ~ sim (gpres X l) gt_Bool -> step (gt_Record GR) (gfld X l).
Proof.
  intros X GR l H Hn. destruct (Rd_at X GR l H Hn) as [Hp Hf].
  refine (st_fld _ _ _ GR l (sT_refl _ _) Hf _).
  intros Hb. exact (Hn (sT_trans _ _ _ _ Hp Hb)).
Qed.

Hypothesis Hub : ~ sim gt_Unit gt_Bool.

Lemma unit_not_bool : forall G, sim G gt_Unit -> ~ sim G gt_Bool.
Proof. intros G H Hb. exact (Hub (sT_trans _ _ _ _ (sT_sym _ _ _ H) Hb)). Qed.

Lemma occ_walk : forall a,
  (forall T G, occ_g a T = true -> hsim G T -> exists Z, clos_refl_trans _ step G Z /\ sim Z (ht a)) /\
  (forall R X GR, occ_g_row a R = true -> hsimR X R -> Rd X GR ->
     exists Z, clos_trans _ step (gt_Record GR) Z /\ sim Z (ht a)).
Proof.
  intros a. apply typ_row_mutind; cbn [occ_g occ_g_row hsim hsimR]; try (intros; discriminate).
  - intros A IHA B IHB G H (GA & GB & Hg & HA & HB). apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHA GA H HA) as (Z & W & Hz). exists Z. refine (conj _ Hz).
      eapply rt_trans; [ apply rt_step; exact (st_arrow_l _ _ _ GA GB Hg (sT_refl _ _)) | exact W ].
    + destruct (IHB GB H HB) as (Z & W & Hz). exists Z. refine (conj _ Hz).
      eapply rt_trans; [ apply rt_step; exact (st_arrow_r _ _ _ GA GB Hg (sT_refl _ _)) | exact W ].
  - intros R IH G H (GR & Hg & HR). destruct (IH GR GR H HR (Rd_refl GR)) as (Z & W & Hz).
    exists Z. refine (conj _ Hz). apply (t_rt0 E). exact (walk_l E _ _ W _ (sT_sym _ _ _ Hg)).
  - intros x G H Hg. destruct (Atom.eq_dec a x) as [<-|_]; [ | discriminate H ].
    exists G. exact (conj (rt_refl _ _ _) Hg).
  - intros w A IH G H (GA & Hg & HA). destruct (IH GA H HA) as (Z & W & Hz). exists Z. refine (conj _ Hz).
    eapply rt_trans; [ apply rt_step; exact (st_grp _ _ _ w GA Hg (sT_refl _ _)) | exact W ].
  - intros l T IHT R IHR X GR H (Hp & HT & HR) Hrd. apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHT _ H HT) as (Z & W & Hz). exists Z. refine (conj _ Hz).
      exact (t_rt E _ _ _ (t_step _ _ _ _ (fld_step X GR l Hrd (unit_not_bool _ Hp))) W).
    + exact (IHR (grest X l) GR H HR (Rd_rest X GR l Hrd)).
  - intros l P _ T IHT R IHR X GR H (Hi & HR) Hrd. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [Hn H]. apply Bool.negb_true_iff in Hn.
      destruct (Hi Hn) as (Hnb & _ & HT). destruct (IHT _ H HT) as (Z & W & Hz). exists Z. refine (conj _ Hz).
      exact (t_rt E _ _ _ (t_step _ _ _ _ (fld_step X GR l Hrd Hnb)) W).
    + exact (IHR (grest X l) GR H HR (Rd_rest X GR l Hrd)).
Qed.

Definition Ent (a p : atom) (GF : gty) (F : typ) : Prop :=
  hsim GF F /\ occ_any a F = true /\ gok a F /\ Prov p GF.

Lemma occ_pres_sim : forall a p,
  (forall T G, In p (occ_pres a T) -> hsim G T -> gok a T ->
     exists GF F, clos_trans _ step G GF /\ Ent a p GF F) /\
  (forall R X GR, In p (occ_pres_row a R) -> hsimR X R -> Rd X GR -> rgok a R ->
     exists GF F, clos_trans _ step (gt_Record GR) GF /\ Ent a p GF F).
Proof.
  intros a p. apply typ_row_mutind; cbn [occ_pres occ_pres_row hsim hsimR gok rgok];
    try (intros; contradiction).
  - intros A IHA B IHB G H (GA & GB & Hg & HA & HB) [KA KB]. apply in_app_or in H as [H|H].
    + destruct (IHA GA H HA KA) as (GF & F & W & En). exists GF, F. refine (conj _ En).
      exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (st_arrow_l _ _ _ GA GB Hg (sT_refl _ _))) W).
    + destruct (IHB GB H HB KB) as (GF & F & W & En). exists GF, F. refine (conj _ En).
      exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (st_arrow_r _ _ _ GA GB Hg (sT_refl _ _))) W).
  - intros R IH G H (GR & Hg & HR) K. destruct (IH GR GR H HR (Rd_refl GR) K) as (GF & F & W & En).
    exists GF, F. exact (conj (walk_l E _ _ W _ (sT_sym _ _ _ Hg)) En).
  - intros w A IH G H (GA & Hg & HA) K. destruct (IH GA H HA K) as (GF & F & W & En). exists GF, F.
    refine (conj _ En). exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (st_grp _ _ _ w GA Hg (sT_refl _ _))) W).
  - intros l T IHT R IHR X GR H (Hp & HT & HR) Hrd [KT KR]. apply in_app_or in H as [H|H].
    + destruct (IHT _ H HT KT) as (GF & F & W & En). exists GF, F. refine (conj _ En).
      exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (fld_step X GR l Hrd (unit_not_bool _ Hp))) W).
    + exact (IHR (grest X l) GR H HR (Rd_rest X GR l Hrd) KR).
  - intros l P _ T IHT R IHR X GR H (Hi & HR) Hrd [KT KR].
    assert (Inner : In p (occ_pres a T) -> is_abs P = false ->
      exists GF F, clos_trans _ step (gt_Record GR) GF /\ Ent a p GF F).
    { intros H' Hn. destruct (Hi Hn) as (Hnb & _ & HT). destruct (IHT _ H' HT KT) as (GF & F & W & En).
      exists GF, F. refine (conj _ En). exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (fld_step X GR l Hrd Hnb)) W). }
    assert (Rest : In p (occ_pres_row a R) ->
      exists GF F, clos_trans _ step (gt_Record GR) GF /\ Ent a p GF F)
      by (intros H'; exact (IHR (grest X l) GR H' HR (Rd_rest X GR l Hrd) KR)).
    destruct P as [ | | | | | A B | R0 | x | i | B | w A ]; simpl in H;
      try (apply in_app_or in H as [H|H]; [ exact (Inner H eq_refl) | exact (Rest H) ]).
    + exact (Rest H).
    + apply in_app_or in H as [H|H].
      * destruct (occ_any a T) eqn:Eo; [ | destruct H ]. destruct H as [<-|[]].
        destruct (Hi eq_refl) as (Hnb & [_ Pv] & HT). exists (gfld X l), T.
        exact (conj (t_step _ _ _ _ (fld_step X GR l Hrd Hnb)) (conj HT (conj Eo (conj KT Pv)))).
      * apply in_app_or in H as [H|H]; [ exact (Inner H eq_refl) | exact (Rest H) ].
Qed.

Lemma loop_of : forall p GF, Prov p GF -> clos_trans _ step GF GF ->
  (forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool) -> sT Sg p = typ_Bool.
Proof.
  intros p GF (pi & phi & nu & Hh & Hl & Hphi & Hd) Loop Hcut.
  assert (Lp : loop_pres E pi).
  { exists phi, nu. refine (conj Hh (conj Hl _)).
    exact (walk_r E _ _ (walk_l E _ _ Loop _ Hphi) _ Hphi). }
  rewrite (Hcut pi Lp) in Hd. exact (teqD_Bool_inv _ _ (teqD_sym _ _ _ Hd)).
Qed.

(* Statement A's hypothesis gives the cut premise at a bind, from (H1). *)
Theorem cut_sim : forall a T G,
  (forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool) ->
  sim G (ht a) -> hsim G T -> gok a T ->
  forall p, In p (occ_pres a T) -> sT Sg p = typ_Bool.
Proof.
  intros a T G Hcut H1 HT GT p Hp.
  destruct (proj1 (occ_pres_sim a p) T G Hp HT GT) as (GF & F & W & HF & Eo & GF' & Pv).
  destruct (proj1 (occ_walk a) F GF (proj1 (occ_any_g E a) F Eo GF') HF) as (Z & Back & Hz).
  assert (Loop : clos_trans _ step GF GF).
  { refine (rt_t E _ _ _ Back (walk_l E _ _ W _ _)). exact (sT_trans _ _ _ _ H1 (sT_sym _ _ _ Hz)). }
  exact (loop_of p GF Pv Loop Hcut).
Qed.

(* The row twin: a row variable [r] bound to a row [R] that holds it.  The
   walk ends at a record whose row reaches the tail [r]. *)
Definition AtTail (r : atom) (Z : gty) : Prop :=
  exists Y Y', sim Z (gt_Record Y) /\ Rd Y' Y /\ hsimR Y' (row_Var r).

Lemma rocc_walk : forall r,
  (forall T G, rocc_g r T = true -> hsim G T ->
     exists Z, clos_refl_trans _ step G Z /\ AtTail r Z) /\
  (forall R X GR, rocc_g_row r R = true -> hsimR X R -> Rd X GR ->
     (exists X', Rd X' GR /\ hsimR X' (row_Var r)) \/
     exists Z, clos_trans _ step (gt_Record GR) Z /\ AtTail r Z).
Proof.
  intros r. apply typ_row_mutind; cbn [rocc_g rocc_g_row hsim hsimR]; try (intros; discriminate).
  - intros A IHA B IHB G H (GA & GB & Hg & HA & HB). apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHA GA H HA) as (Z & W & At). exists Z. refine (conj _ At).
      eapply rt_trans; [ apply rt_step; exact (st_arrow_l _ _ _ GA GB Hg (sT_refl _ _)) | exact W ].
    + destruct (IHB GB H HB) as (Z & W & At). exists Z. refine (conj _ At).
      eapply rt_trans; [ apply rt_step; exact (st_arrow_r _ _ _ GA GB Hg (sT_refl _ _)) | exact W ].
  - intros R IH G H (GR & Hg & HR). destruct (IH GR GR H HR (Rd_refl GR)) as [(X' & Hd & Hv)|(Z & W & At)].
    + exists G. exact (conj (rt_refl _ _ _) (ex_intro _ GR (ex_intro _ X' (conj Hg (conj Hd Hv))))).
    + exists Z. refine (conj _ At). apply (t_rt0 E). exact (walk_l E _ _ W _ (sT_sym _ _ _ Hg)).
  - intros w A IH G H (GA & Hg & HA). destruct (IH GA H HA) as (Z & W & At). exists Z. refine (conj _ At).
    eapply rt_trans; [ apply rt_step; exact (st_grp _ _ _ w GA Hg (sT_refl _ _)) | exact W ].
  - intros q X GR H Hv Hrd. left. destruct (Atom.eq_dec r q) as [<-|_]; [ exists X; exact (conj Hrd Hv) | discriminate H ].
  - intros l T IHT R IHR X GR H (Hp & HT & HR) Hrd. apply Bool.orb_true_iff in H as [H|H].
    + right. destruct (IHT _ H HT) as (Z & W & At). exists Z. refine (conj _ At).
      exact (t_rt E _ _ _ (t_step _ _ _ _ (fld_step X GR l Hrd (unit_not_bool _ Hp))) W).
    + exact (IHR (grest X l) GR H HR (Rd_rest X GR l Hrd)).
  - intros l P _ T IHT R IHR X GR H (Hi & HR) Hrd. apply Bool.orb_true_iff in H as [H|H].
    + right. apply Bool.andb_true_iff in H as [Hn H]. apply Bool.negb_true_iff in Hn.
      destruct (Hi Hn) as (Hnb & _ & HT). destruct (IHT _ H HT) as (Z & W & At). exists Z. refine (conj _ At).
      exact (t_rt E _ _ _ (t_step _ _ _ _ (fld_step X GR l Hrd Hnb)) W).
    + exact (IHR (grest X l) GR H HR (Rd_rest X GR l Hrd)).
Qed.

Definition REnt (r p : atom) (GF : gty) (F : typ) : Prop :=
  hsim GF F /\ rocc_any r F = true /\ rgokT r F /\ Prov p GF.

Lemma rocc_pres_sim : forall r p,
  (forall T G, In p (rocc_pres r T) -> hsim G T -> rgokT r T ->
     exists GF F, clos_trans _ step G GF /\ REnt r p GF F) /\
  (forall R X GR, In p (rocc_pres_row r R) -> hsimR X R -> Rd X GR -> rgokR r R ->
     exists l Z0 GF F, ~ sim (gpres GR l) gt_Bool /\ rlacksD D l R = false /\
       sim Z0 (gfld GR l) /\ clos_refl_trans _ step Z0 GF /\ REnt r p GF F).
Proof.
  intros r p. apply typ_row_mutind; cbn [rocc_pres rocc_pres_row hsim hsimR rgokT rgokR];
    try (intros; contradiction).
  - intros A IHA B IHB G H (GA & GB & Hg & HA & HB) [KA KB]. apply in_app_or in H as [H|H].
    + destruct (IHA GA H HA KA) as (GF & F & W & En). exists GF, F. refine (conj _ En).
      exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (st_arrow_l _ _ _ GA GB Hg (sT_refl _ _))) W).
    + destruct (IHB GB H HB KB) as (GF & F & W & En). exists GF, F. refine (conj _ En).
      exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (st_arrow_r _ _ _ GA GB Hg (sT_refl _ _))) W).
  - intros R IH G H (GR & Hg & HR) K.
    destruct (IH GR GR H HR (Rd_refl GR) K) as (l & Z0 & GF & F & Hn & _ & Hz & W & En).
    exists GF, F. refine (conj _ En). refine (walk_l E _ _ _ _ (sT_sym _ _ _ Hg)).
    exact (t_rt E _ _ _ (t_step _ _ _ _ (st_fld _ _ _ GR l (sT_refl _ _) Hz Hn)) W).
  - intros w A IH G H (GA & Hg & HA) K. destruct (IH GA H HA K) as (GF & F & W & En). exists GF, F.
    refine (conj _ En). exact (t_trans _ _ _ _ _ (t_step _ _ _ _ (st_grp _ _ _ w GA Hg (sT_refl _ _))) W).
  - intros l T IHT R IHR X GR H (Hp & HT & HR) Hrd [KT KR]. apply in_app_or in H as [H|H].
    + destruct (IHT _ H HT KT) as (GF & F & W & En).
      pose proof (unit_not_bool _ Hp) as Hnb. destruct (Rd_at X GR l Hrd Hnb) as [Ep Ef].
      exists l, (gfld X l), GF, F. refine (conj _ (conj _ (conj Ef (conj (t_rt0 E _ _ W) En)))).
      * intros Hb. exact (Hnb (sT_trans _ _ _ _ Ep Hb)).
      * cbn [rlacksD]. rewrite Nat.eqb_refl. reflexivity.
    + destruct (IHR (grest X l) GR H HR (Rd_rest X GR l Hrd) KR) as (l2 & Z0 & GF & F & Hn & Hl & Hz & W & En).
      exists l2, Z0, GF, F. refine (conj Hn (conj _ (conj Hz (conj W En)))).
      cbn [rlacksD]. rewrite Hl. apply Bool.andb_false_r.
  - intros l P _ T IHT R IHR X GR H (Hi & HR) Hrd [KT KR].
    assert (Top : is_abs P = false -> forall GF F, clos_refl_trans _ step (gfld X l) GF -> REnt r p GF F ->
      exists l2 Z0 GF F, ~ sim (gpres GR l2) gt_Bool /\ rlacksD D l2 (row_Maybe l P T R) = false /\
        sim Z0 (gfld GR l2) /\ clos_refl_trans _ step Z0 GF /\ REnt r p GF F).
    { intros Hn GF F W En. destruct (Hi Hn) as (Hnb & _ & _). destruct (Rd_at X GR l Hrd Hnb) as [Ep Ef].
      exists l, (gfld X l), GF, F. refine (conj _ (conj _ (conj Ef (conj W En)))).
      - intros Hb. exact (Hnb (sT_trans _ _ _ _ Ep Hb)).
      - cbn [rlacksD]. rewrite Nat.eqb_refl, Hn. reflexivity. }
    assert (Inner : In p (rocc_pres r T) -> is_abs P = false ->
      exists l2 Z0 GF F, ~ sim (gpres GR l2) gt_Bool /\ rlacksD D l2 (row_Maybe l P T R) = false /\
        sim Z0 (gfld GR l2) /\ clos_refl_trans _ step Z0 GF /\ REnt r p GF F).
    { intros H' Hn. destruct (Hi Hn) as (_ & _ & HT). destruct (IHT _ H' HT KT) as (GF & F & W & En).
      exact (Top Hn GF F (t_rt0 E _ _ W) En). }
    assert (Rest : In p (rocc_pres_row r R) ->
      exists l2 Z0 GF F, ~ sim (gpres GR l2) gt_Bool /\ rlacksD D l2 (row_Maybe l P T R) = false /\
        sim Z0 (gfld GR l2) /\ clos_refl_trans _ step Z0 GF /\ REnt r p GF F).
    { intros H'. destruct (IHR (grest X l) GR H' HR (Rd_rest X GR l Hrd) KR)
        as (l2 & Z0 & GF & F & Hn & Hl & Hz & W & En).
      exists l2, Z0, GF, F. refine (conj Hn (conj _ (conj Hz (conj W En)))).
      cbn [rlacksD]. rewrite Hl. destruct (Nat.eqb l2 l); [ apply Bool.andb_false_r | reflexivity ]. }
    destruct P as [ | | | | | A B | R0 | x | i | B | w A ]; simpl in H;
      try (apply in_app_or in H as [H|H]; [ exact (Inner H eq_refl) | exact (Rest H) ]).
    + exact (Rest H).
    + apply in_app_or in H as [H|H].
      * destruct (rocc_any r T) eqn:Eo; [ | destruct H ]. destruct H as [<-|[]].
        destruct (Hi eq_refl) as (_ & [_ Pv] & HT).
        exact (Top eq_refl (gfld X l) T (rt_refl _ _ _) (conj HT (conj Eo (conj KT Pv)))).
      * apply in_app_or in H as [H|H]; [ exact (Inner H eq_refl) | exact (Rest H) ].
Qed.

(* The row twin of [cut_sim]: the premise of [pkg_bind_rowE3].  [Hk] is the
   bind's kind check: what [r] lacks, [R] lacks. *)
Theorem rcut_sim : forall r R GR,
  (forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool) ->
  hsimR GR (row_Var r) -> hsimR GR R -> rgokR r R ->
  (forall l, rk_lacks (drk D r) l = true -> rlacksD D l R = true) ->
  forall p, In p (rocc_pres_row r R) -> sT Sg p = typ_Bool.
Proof.
  intros r R GR Hcut Hv HR GK Hk p Hp.
  destruct (proj2 (rocc_pres_sim r p) R GR GR Hp HR (Rd_refl GR) GK)
    as (l & Z0 & GF & F & Hnb & Hl & Hz & W0 & HF & Eo & KF & Pv).
  destruct (proj1 (rocc_walk r) F GF (proj1 (rocc_any_g E r) F Eo KF) HF) as (Z & Back & Y & Y' & HZ & Hrd & HY).
  assert (Hkl : rk_lacks (drk D r) l = false)
    by (destruct (rk_lacks (drk D r) l) eqn:Ek; [ rewrite (Hk l Ek) in Hl; discriminate Hl | reflexivity ]).
  destruct (Hv l Hkl) as [Gp Gf]. destruct (HY l Hkl) as [Yp Yf].
  assert (Ynb : ~ sim (gpres Y' l) gt_Bool).
  { intros Hb. apply Hnb. exact (sT_trans _ _ _ _ Gp (sT_trans _ _ _ _ (sT_sym _ _ _ Yp) Hb)). }
  destruct (Rd_at Y' Y l Hrd Ynb) as [Ep Ef].
  assert (Close : step Z Z0).
  { refine (st_fld _ _ _ Y l HZ _ _).
    - refine (sT_trans _ _ _ _ Hz (sT_trans _ _ _ _ (Gf Hnb) _)).
      exact (sT_trans _ _ _ _ (sT_sym _ _ _ (Yf Ynb)) Ef).
    - intros Hb. exact (Ynb (sT_trans _ _ _ _ Ep Hb)). }
  exact (loop_of p GF Pv (rt_t E _ _ _ Back (t_rt E _ _ _ (t_step _ _ _ _ Close) W0)) Hcut).
Qed.

End Sim.
