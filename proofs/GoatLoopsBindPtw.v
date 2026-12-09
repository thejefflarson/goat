(* The bind producers as [Ptw] steps (docs/design/phase7-proof-plan.md, 7.8bn, slice S4).

   A bind [a := T] (or [r := R]) first decides some presence atoms absent ([b], a
   [bool_sub] or two), then renames by the sort pushes ([rho]), then binds the
   variable to the renamed type.  The new map reads a fresh atom through the atom
   it renames ([ht' y = ht (f y)], with [f] a left inverse of [rho] on the old
   atoms, [LInvT]), so every renamed atom is simulated by its own generator term,
   and the bound variable's image by the variable's.  The pushes rename only the
   variables of the fields ([ftv_fld]), which [Pos] keeps the presence atoms out
   of, so the presences are fixed.  A row variable's bound row is simulated by the
   generator row both sides share, and moves to the variable's own generator row
   at the labels the variable does not lack: what the variable lacks the bound row
   lacks after the step, by the bind's kind check ([rkres] of the package). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Stdlib.Lists.List.

(* ---- where the presence atoms are ---- *)

Lemma tok_fld : forall (A B C : atom -> Prop) p, ~ A p ->
  (forall T, pf T -> tok A B C T -> p `notin` ftv_fld T) /\
  (forall R, prf R -> rok A B C R -> p `notin` ftv_fld_row R).
Proof.
  intros A B C p Hp. apply typ_row_mutind; cbn [tok rok ftv_fld ftv_fld_row pf prf];
    try (intros; fsetdec); try (intros; contradiction).
  - intros X IHA Y IHB [H1 H2] [O1 O2] Hin. apply AtomSetFacts.union_iff in Hin as [Hin|Hin];
      [ exact (IHA H1 O1 Hin) | exact (IHB H2 O2 Hin) ].
  - intros R IH H O. exact (IH H O).
  - intros x _ O Hin. apply AtomSetFacts.singleton_iff in Hin. subst. exact (Hp O).
  - intros w X IH [H _] O. exact (IH H O).
  - intros l T IHT R IHR [H1 H2] [O1 O2] Hin. apply AtomSetFacts.union_iff in Hin as [Hin|Hin];
      [ exact (IHT H1 O1 Hin) | exact (IHR H2 O2 Hin) ].
  - intros l P _ T IHT R IHR (_ & H1 & H2) (_ & O1 & O2) Hin. apply AtomSetFacts.union_iff in Hin as [Hin|Hin];
      [ exact (IHT H1 O1 Hin) | exact (IHR H2 O2 Hin) ].
Qed.

Lemma occ_pres_tok : forall (A B C : atom -> Prop) a,
  (forall T p, In p (occ_pres a T) -> tok A B C T -> C p) /\
  (forall R p, In p (occ_pres_row a R) -> rok A B C R -> C p).
Proof.
  intros A B C a. apply typ_row_mutind; cbn [occ_pres occ_pres_row tok rok]; try (intros; contradiction).
  - intros X IHA Y IHB p Hp [O1 O2]. apply in_app_or in Hp as [Hp|Hp]; [ exact (IHA p Hp O1) | exact (IHB p Hp O2) ].
  - intros R IH p Hp O. exact (IH p Hp O).
  - intros w X IH p Hp O. exact (IH p Hp O).
  - intros l T IHT R IHR p Hp [O1 O2]. apply in_app_or in Hp as [Hp|Hp]; [ exact (IHT p Hp O1) | exact (IHR p Hp O2) ].
  - intros l P _ T IHT R IHR p Hp (O0 & O1 & O2).
    destruct P as [| | | | | | | q | | | ]; cbn [occ_pres_row is_abs] in Hp;
      try (apply in_app_or in Hp as [Hp|Hp]; [ exact (IHT p Hp O1) | exact (IHR p Hp O2) ]);
      try exact (IHR p Hp O2).
    apply in_app_or in Hp as [Hp|Hp].
    + destruct (occ_any a T); [ destruct Hp as [<-|[]]; exact O0 | contradiction ].
    + apply in_app_or in Hp as [Hp|Hp]; [ exact (IHT p Hp O1) | exact (IHR p Hp O2) ].
Qed.

Lemma rocc_pres_tok : forall (A B C : atom -> Prop) r,
  (forall T p, In p (rocc_pres r T) -> tok A B C T -> C p) /\
  (forall R p, In p (rocc_pres_row r R) -> rok A B C R -> C p).
Proof.
  intros A B C r. apply typ_row_mutind; cbn [rocc_pres rocc_pres_row tok rok]; try (intros; contradiction).
  - intros X IHA Y IHB p Hp [O1 O2]. apply in_app_or in Hp as [Hp|Hp]; [ exact (IHA p Hp O1) | exact (IHB p Hp O2) ].
  - intros R IH p Hp O. exact (IH p Hp O).
  - intros w X IH p Hp O. exact (IH p Hp O).
  - intros l T IHT R IHR p Hp [O1 O2]. apply in_app_or in Hp as [Hp|Hp]; [ exact (IHT p Hp O1) | exact (IHR p Hp O2) ].
  - intros l P _ T IHT R IHR p Hp (O0 & O1 & O2).
    destruct P as [| | | | | | | q | | | ]; cbn [rocc_pres_row is_abs] in Hp;
      try (apply in_app_or in Hp as [Hp|Hp]; [ exact (IHT p Hp O1) | exact (IHR p Hp O2) ]);
      try exact (IHR p Hp O2).
    apply in_app_or in Hp as [Hp|Hp].
    + destruct (rocc_any r T); [ destruct Hp as [<-|[]]; exact O0 | contradiction ].
    + apply in_app_or in Hp as [Hp|Hp]; [ exact (IHT p Hp O1) | exact (IHR p Hp O2) ].
Qed.

Lemma abs_vars_tok : forall (A B C : atom -> Prop) K R p, In p (abs_vars K R) -> rok A B C R -> C p.
Proof.
  intros A B C K R. induction R as [ | q | l T R IH | l P T R IH ]; intros p Hp O; cbn [abs_vars] in Hp;
    try contradiction.
  - exact (IH p Hp (proj2 O)).
  - destruct O as (O0 & _ & O2). destruct P as [| | | | | | | v | | | ]; try exact (IH p Hp O2).
    destruct (rk_lacks K l); [ destruct Hp as [<-|Hp]; [ exact O0 | exact (IH p Hp O2) ] | exact (IH p Hp O2) ].
Qed.

Lemma cut_vars_tok : forall (A B C : atom -> Prop) D r R p, In p (cut_vars D r R) -> rok A B C R -> C p.
Proof.
  intros A B C D r R p Hp O. unfold cut_vars in Hp. apply in_app_or in Hp as [Hp|Hp];
    [ exact (abs_vars_tok A B C _ R p Hp O) | exact (proj2 (rocc_pres_tok A B C r) R p Hp O) ].
Qed.

Lemma bs_ftv_out_T : forall ps p T, In p ps -> p `notin` ftv_typ (apT (bool_sub ps) T).
Proof.
  intros ps p T Hp Hin. unfold apT in Hin.
  destruct (proj1 ftv_ap_mut T _ _ p Hin) as [[b [Hb Ha]]|[q [Hq Ha]]].
  - destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E in Ha; simpl in Ha.
    + apply AtomSetFacts.singleton_iff in Ha. subst b.
      rewrite (bool_sub_in ps p Hp) in E. discriminate E.
    + fsetdec.
  - rewrite bool_sub_R in Ha. simpl in Ha. fsetdec.
Qed.

(* ---- the absence decision before a bind ---- *)

(* [b] decides some presence atoms absent and fixes every other atom. *)
Definition Bs (PA : atom -> Prop) (b : sub) : Prop :=
  (forall x, sT b x = typ_Var x \/ (sT b x = typ_Bool /\ PA x)) /\ (forall q, sR b q = row_Var q).

Lemma Bs_bool_sub : forall PA ps, (forall p, In p ps -> PA p) -> Bs PA (bool_sub ps).
Proof.
  intros PA ps H. split; [ | exact (bool_sub_R ps) ].
  intros x. destruct (in_dec Atom.eq_dec x ps) as [Hi|Hi];
    [ right; exact (conj (bool_sub_in ps x Hi) (H x Hi)) | left; exact (bool_sub_out ps x Hi) ].
Qed.

Lemma Bs_comp : forall PA b1 b2, Bs PA b1 -> Bs PA b2 -> Bs PA (scomp b2 b1).
Proof.
  intros PA b1 b2 [T1 R1] [T2 R2]. split.
  - intros x. change (apT b2 (sT b1 x) = typ_Var x \/ (apT b2 (sT b1 x) = typ_Bool /\ PA x)).
    destruct (T1 x) as [E|[E Hp]]; rewrite E; [ exact (T2 x) | right; exact (conj eq_refl Hp) ].
  - intros q. change (apR b2 (sR b1 q) = row_Var q). rewrite R1. exact (R2 q).
Qed.

Section Bind.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Local Notation sim := (gsimT (ax_live E)).

Lemma ren_var_sim : forall ht hr D Sg n rho f x y, LInvT n rho f -> old n x -> sT rho x = typ_Var y ->
  hsim E (fun z => ht (f z)) hr D DT Sd Sr Sg (ht x) (typ_Var y).
Proof. intros ht hr D Sg n rho f x y L Hx Ey. cbn [hsim]. rewrite (L x y Hx Ey). apply sT_refl. Qed.

Lemma ren_row_sim : forall ht hr D Sg n rho g q q', LInvR n rho g -> old n q -> sR rho q = row_Var q' ->
  hsimR E ht (fun z => hr (g z)) D DT Sd Sr Sg (hr q) (row_Var q').
Proof.
  intros ht hr D Sg n rho g q q' L Hq Eq. cbn [hsimR]. rewrite (L q q' Hq Eq).
  intros m _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
Qed.

(* An image under a renaming of an old atom outside [PA] is outside the new set. *)
Lemma ren_pos : forall PA n n' rho x, RenN n n' rho -> old n x -> ~ PA x ->
  tok (fun y => ~ (PA y /\ old n y)) (fun _ => True) (fun p => PA p /\ old n p) (sT rho x).
Proof.
  intros PA n n' rho x (_ & Rt & _) Hx Hn. destruct (Rt x Hx) as [(y & Ey & Hy)|Ef]; [ rewrite Ey; cbn [tok] | rewrite Ef; exact I ].
  intros [Hp Ho]. destruct Hy as [->|(m & Hm & _ & ->)]; [ exact (Hn Hp) | exact (Ho m Hm eq_refl) ].
Qed.

(* The facts of a renamed and bound step that both cores read. *)
Lemma ren_transfer : forall D PA ht hr n Sg rho f g s D' n' S2 n1 Ot Or Op,
  PkgF DT D Sg n s D' n' S2 -> RenN n n1 rho -> LInvT n rho f -> LInvR n rho g ->
  (forall x, Ot x -> ~ PA x /\ old n x) -> (forall q, Or q -> old n q) -> (forall p, Op p -> PA p /\ old n p) ->
  (forall p, Op p -> sT rho p = typ_Var p /\ teqD DT (sT S2 p) (sT Sg p)) ->
  (forall q m, Or q -> rk_lacks (drk D q) m = true -> rlacksD D' m (sR rho q) = true) ->
  (forall T G, hsim E ht hr D DT Sd Sr Sg G T -> tok Ot Or Op T ->
     hsim E (fun z => ht (f z)) (fun z => hr (g z)) D' DT Sd Sr S2 G (apT rho T) /\
     tok (fun y => ~ (PA y /\ old n y)) (fun _ => True) (fun p => PA p /\ old n p) (apT rho T)) /\
  (forall R X, hsimR E ht hr D DT Sd Sr Sg X R -> rok Ot Or Op R ->
     hsimR E (fun z => ht (f z)) (fun z => hr (g z)) D' DT Sd Sr S2 X (apR rho R) /\
     rok (fun y => ~ (PA y /\ old n y)) (fun _ => True) (fun p => PA p /\ old n p) (apR rho R)).
Proof.
  intros D PA ht hr n Sg rho f g s D' n' S2 n1 Ot Or Op Pk Rho Lf Lg HOt HOr HOp Hfix Hk.
  pose proof Rho as (_ & Rt & Rr).
  pose proof (hsim_ap E DT Sd Sr ht (fun z => ht (f z)) hr (fun z => hr (g z)) D D' Sg S2 rho Ot Or Op Hub) as HA.
  pose proof (tok_ap Ot Or Op (fun y => ~ (PA y /\ old n y)) (fun _ => True) (fun p => PA p /\ old n p) rho) as TA.
  destruct HA as [AT AR].
  - intros x Hx. destruct (HOt x Hx) as [Hn Ho]. destruct (Rt x Ho) as [(y & Ey & _)|Ef].
    + rewrite Ey. exact (ren_var_sim ht hr D' S2 n rho f x y Lf Ho Ey).
    + rewrite Ef. exact I.
  - intros q Hq. destruct (Rr q (HOr q Hq)) as (q' & Eq & _). rewrite Eq.
    exact (ren_row_sim (fun z => ht (f z)) hr D' S2 n rho g q q' Lg (HOr q Hq) Eq).
  - exact Hk.
  - intros p Hp. destruct (Hfix p Hp) as [Ep Ht]. right. right. exists p.
    refine (conj Ep (conj _ Ht)). rewrite (Lf p p (proj2 (HOp p Hp)) Ep). apply sT_refl.
  - destruct TA as [TT TR].
    + intros x Hx. destruct (HOt x Hx) as [Hn Ho]. exact (ren_pos PA n n1 rho x Rho Ho Hn).
    + intros q Hq. destruct (Rr q (HOr q Hq)) as (q' & Eq & _). rewrite Eq. exact I.
    + intros p Hp. rewrite (proj1 (Hfix p Hp)). exact (HOp p Hp).
    + split; [ intros T G H O; exact (conj (AT T G H O) (TT T O)) | intros R X H O; exact (conj (AR R X H O) (TR R O)) ].
Qed.

(* A type variable [a] bound to [T0] renamed by [rho], after [b] decided presence
   atoms absent. *)
Lemma Ptw_bindT : forall D PA ht hr n Sg a T0 rho f g b s D' n' S2 n1,
  PkgF DT D Sg n s D' n' S2 ->
  (forall x, sT s x = sT (scomp (scomp (sbT a (apT rho T0)) rho) b) x) ->
  (forall q, sR s q = sR (scomp (scomp (sbT a (apT rho T0)) rho) b) q) ->
  Bs PA b -> (forall x, x `in` ftv_typ T0 -> sT b x = typ_Var x) ->
  RenN n n1 rho -> LInvT n rho f -> LInvR n rho g ->
  sT rho a = typ_Var a -> (forall p, old n p -> PA p -> sT rho p = typ_Var p) ->
  old n a -> ~ PA a ->
  hsim E ht hr D DT Sd Sr Sg (ht a) T0 -> Pos PA T0 -> atT n T0 ->
  Ptw E DT Sd Sr D PA (fun p => PA p /\ old n p) ht (fun y => ht (f y)) hr (fun q => hr (g q)) n Sg s D' S2.
Proof.
  intros D PA ht hr n Sg a T0 rho f g b s D' n' S2 n1 Pk Hs Hr [Hb1 Hb2] Hb3 Rho Lf Lg Ha Hfix Hao Hpa HT OT AT.
  pose proof Rho as (_ & Rt & Rr).
  pose proof Pk as (((_ & _ & _ & _ & Kx & _) & _ & Krk & _) & _).
  set (X := apT rho T0).
  assert (Es : forall x, sT b x = typ_Var x -> sT s x = apT (sbT a X) (sT rho x)).
  { intros x Eb. rewrite Hs. change (apT (scomp (sbT a X) rho) (sT b x) = apT (sbT a X) (sT rho x)).
    rewrite Eb. reflexivity. }
  assert (Er : forall q, old n q -> sR s q = sR rho q).
  { intros q Hq. rewrite Hr. change (apR (scomp (sbT a X) rho) (sR b q) = sR rho q). rewrite Hb2.
    change (apR (sbT a X) (sR rho q) = sR rho q). destruct (Rr q Hq) as (q' & -> & _). reflexivity. }
  assert (Hpv : forall p, old n p -> PA p -> sT b p = typ_Var p -> sT s p = typ_Var p).
  { intros p Hp Hpa' Eb. rewrite (Es p Eb), (Hfix p Hp Hpa').
    change (sT (sbT a X) p = typ_Var p). cbn [sT sbT].
    destruct (Atom.eq_dec p a) as [->|_]; [ contradiction | reflexivity ]. }
  assert (Hpt : forall p, old n p -> PA p -> sT b p = typ_Var p -> teqD DT (sT S2 p) (sT Sg p)).
  { intros p Hp Hpa' Eb. pose proof (proj2 (proj2 (proj2 (Kx p Hp)))) as F.
    rewrite (Hpv p Hp Hpa' Eb) in F. exact (teqD_sym _ _ _ F). }
  set (Ot := fun x => (~ PA x /\ old n x) /\ True).
  set (Or := fun q : atom => (True /\ old n q) /\ True).
  set (Op := fun p => (PA p /\ old n p) /\ sT b p = typ_Var p).
  assert (O0 : tok Ot Or Op T0).
  { refine (proj1 (tok_and _ _ _ (fun _ => True) (fun _ => True) (fun p => sT b p = typ_Var p)) T0
              (proj1 (tok_at n _ _ _) T0 OT AT) _).
    apply (proj1 (tok_of_ftv _ _ _)); [ intros x Hx; exact (conj I (Hb3 x Hx)) | intros q _; exact I ]. }
  destruct (ren_transfer D PA ht hr n Sg rho f g s D' n' S2 n1 Ot Or Op Pk Rho Lf Lg
              (fun x H => proj1 H) (fun q H => proj2 (proj1 H)) (fun p H => proj1 H)
              (fun p H => conj (Hfix p (proj2 (proj1 H)) (proj1 (proj1 H)))
                               (Hpt p (proj2 (proj1 H)) (proj1 (proj1 H)) (proj2 H)))) as [TrT _].
  { intros q m Hq Hm. pose proof (proj2 (Krk q) m Hm) as L. rewrite (Er q (proj2 (proj1 Hq))) in L. exact L. }
  destruct (TrT T0 (ht a) HT O0) as [HX OX].
  refine (conj _ (conj _ _)).
  - intros x Hx Hn. assert (Eb : sT b x = typ_Var x) by (destruct (Hb1 x) as [E1|[_ Hp]]; [ exact E1 | contradiction ]).
    rewrite (Es x Eb). destruct (Atom.eq_dec x a) as [->|Hxa].
    + rewrite Ha. change (apT (sbT a X) (typ_Var a)) with (sT (sbT a X) a). cbn [sT sbT].
      destruct (Atom.eq_dec a a) as [_|Hn']; [ exact (conj HX OX) | exfalso; exact (Hn' eq_refl) ].
    + destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
      * assert (Hya : y <> a) by (intros ->; apply Hxa; rewrite <- (Lf x a Hx Ey); exact (Lf a a Hao Ha)).
        rewrite Ey. change (apT (sbT a X) (typ_Var y)) with (sT (sbT a X) y). cbn [sT sbT].
        destruct (Atom.eq_dec y a) as [Eya|_]; [ exfalso; exact (Hya Eya) | ].
        pose proof (ren_pos PA n n1 rho x Rho Hx Hn) as Oy. rewrite Ey in Oy.
        exact (conj (ren_var_sim ht hr D' S2 n rho f x y Lf Hx Ey) Oy).
      * rewrite Ef. exact (conj I I).
  - intros q Hq. rewrite (Er q Hq). destruct (Rr q Hq) as (q' & Eq & _). rewrite Eq.
    exact (conj (ren_row_sim (fun z => ht (f z)) hr D' S2 n rho g q q' Lg Hq Eq) I).
  - intros p Hp Hpa'. unfold PresImg. destruct (Hb1 p) as [Eb|[Eb _]].
    + rewrite (Hpv p Hp Hpa' Eb). refine (conj _ (conj Hpa' Hp)). right. right. exists p.
      refine (conj eq_refl (conj _ (Hpt p Hp Hpa' Eb))).
      rewrite (Lf p p Hp (Hfix p Hp Hpa')). apply sT_refl.
    + assert (Esb : sT s p = typ_Bool).
      { rewrite Hs. change (apT (scomp (sbT a X) rho) (sT b p) = typ_Bool). rewrite Eb. reflexivity. }
      rewrite Esb. split; [ left; reflexivity | exact I ].
Qed.

(* A row variable [r] bound to [R0] renamed by [rho], after [b] decided presence atoms
   absent.  [GR] simulates both [r] and [R0]. *)
Lemma Ptw_bindR : forall D PA ht hr n Sg r R0 rho f g b s D' n' S2 n1 GR,
  PkgF DT D Sg n s D' n' S2 ->
  (forall x, sT s x = sT (scomp (scomp (sbR r (apR rho R0)) rho) b) x) ->
  (forall q, sR s q = sR (scomp (scomp (sbR r (apR rho R0)) rho) b) q) ->
  Bs PA b -> (forall x, x `in` ftv_row R0 -> sT b x = typ_Var x) ->
  RenN n n1 rho -> LInvT n rho f -> LInvR n rho g ->
  sR rho r = row_Var r -> (forall p, old n p -> PA p -> sT rho p = typ_Var p) ->
  old n r -> r `notin` frv_row R0 ->
  hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R0 -> PosR PA R0 -> atR n R0 ->
  Ptw E DT Sd Sr D PA (fun p => PA p /\ old n p) ht (fun y => ht (f y)) hr (fun q => hr (g q)) n Sg s D' S2.
Proof.
  intros D PA ht hr n Sg r R0 rho f g b s D' n' S2 n1 GR Pk Hs Hr [Hb1 Hb2] Hb3 Rho Lf Lg Hrr Hfix Hro Hnot
    Hv HR OR AR.
  pose proof Rho as (_ & Rt & Rr).
  pose proof Pk as (((_ & _ & _ & _ & Kx & _) & _ & Krk & _) & _).
  set (X := apR rho R0).
  assert (Es : forall x, old n x -> sT b x = typ_Var x -> sT s x = sT rho x).
  { intros x Hx Eb. rewrite Hs. change (apT (scomp (sbR r X) rho) (sT b x) = sT rho x).
    rewrite Eb. change (apT (sbR r X) (sT rho x) = sT rho x).
    destruct (Rt x Hx) as [(y & -> & _)| ->]; reflexivity. }
  assert (Er : forall q, sR s q = apR (sbR r X) (sR rho q)).
  { intros q. rewrite Hr. change (apR (scomp (sbR r X) rho) (sR b q) = apR (sbR r X) (sR rho q)).
    rewrite Hb2. reflexivity. }
  assert (ErX : sR s r = X).
  { rewrite Er, Hrr. change (sR (sbR r X) r = X). cbn [sR sbR].
    destruct (Atom.eq_dec r r) as [_|Hn']; [ reflexivity | exfalso; exact (Hn' eq_refl) ]. }
  assert (Erq : forall q q', old n q -> q <> r -> sR rho q = row_Var q' -> q' <> r /\ sR s q = row_Var q').
  { intros q q' Hq Hqr Eq. assert (Hq'r : q' <> r).
    { intros ->. apply Hqr. rewrite <- (Lg q r Hq Eq). exact (Lg r r Hro Hrr). }
    refine (conj Hq'r _). rewrite Er, Eq. change (sR (sbR r X) q' = row_Var q'). cbn [sR sbR].
    destruct (Atom.eq_dec q' r) as [E1|_]; [ contradiction | reflexivity ]. }
  assert (Hpv : forall p, old n p -> PA p -> sT b p = typ_Var p -> sT s p = typ_Var p).
  { intros p Hp Hpa' Eb. rewrite (Es p Hp Eb). exact (Hfix p Hp Hpa'). }
  assert (Hpt : forall p, old n p -> PA p -> sT b p = typ_Var p -> teqD DT (sT S2 p) (sT Sg p)).
  { intros p Hp Hpa' Eb. pose proof (proj2 (proj2 (proj2 (Kx p Hp)))) as F.
    rewrite (Hpv p Hp Hpa' Eb) in F. exact (teqD_sym _ _ _ F). }
  set (Ot := fun x => (~ PA x /\ old n x) /\ True).
  set (Or := fun q : atom => (True /\ old n q) /\ q <> r).
  set (Op := fun p => (PA p /\ old n p) /\ sT b p = typ_Var p).
  assert (O0 : rok Ot Or Op R0).
  { refine (proj2 (tok_and _ _ _ (fun _ => True) (fun q => q <> r) (fun p => sT b p = typ_Var p)) R0
              (proj2 (tok_at n _ _ _) R0 OR AR) _).
    apply (proj2 (tok_of_ftv _ _ _)); [ intros x Hx; exact (conj I (Hb3 x Hx)) | ].
    intros q Hq ->. exact (Hnot Hq). }
  destruct (ren_transfer D PA ht hr n Sg rho f g s D' n' S2 n1 Ot Or Op Pk Rho Lf Lg
              (fun x H => proj1 H) (fun q H => proj2 (proj1 H)) (fun p H => proj1 H)
              (fun p H => conj (Hfix p (proj2 (proj1 H)) (proj1 (proj1 H)))
                               (Hpt p (proj2 (proj1 H)) (proj1 (proj1 H)) (proj2 H)))) as [_ TrR].
  { intros q m [[_ Hq] Hqr] Hm. pose proof (proj2 (Krk q) m Hm) as L.
    destruct (Rr q Hq) as (q' & Eq & _). destruct (Erq q q' Hq Hqr Eq) as [_ E1].
    rewrite E1 in L. rewrite Eq. exact L. }
  destruct (TrR R0 GR HR O0) as [HX OX].
  assert (HXr : hsimR E (fun z => ht (f z)) (fun z => hr (g z)) D' DT Sd Sr S2 (hr r) X).
  { refine (hsimR_agree E _ _ D' DT Sd Sr S2 Hub X GR (hr r) HX _).
    intros m Hm. destruct (rk_lacks (drk D r) m) eqn:Ek.
    - pose proof (proj2 (Krk r) m Ek) as L. rewrite ErX in L. fold X in L. rewrite L in Hm. discriminate Hm.
    - cbn [hsimR] in Hv. exact (Hv m Ek). }
  refine (conj _ (conj _ _)).
  - intros x Hx Hn. assert (Eb : sT b x = typ_Var x) by (destruct (Hb1 x) as [E1|[_ Hp]]; [ exact E1 | contradiction ]).
    rewrite (Es x Hx Eb). destruct (Rt x Hx) as [(y & Ey & _)|Ef].
    + pose proof (ren_pos PA n n1 rho x Rho Hx Hn) as Oy. rewrite Ey in Oy |- *.
      exact (conj (ren_var_sim ht hr D' S2 n rho f x y Lf Hx Ey) Oy).
    + rewrite Ef. exact (conj I I).
  - intros q Hq. destruct (Atom.eq_dec q r) as [->|Hqr].
    + rewrite ErX. exact (conj HXr OX).
    + destruct (Rr q Hq) as (q' & Eq & _). destruct (Erq q q' Hq Hqr Eq) as [_ E1]. rewrite E1.
      exact (conj (ren_row_sim (fun z => ht (f z)) hr D' S2 n rho g q q' Lg Hq Eq) I).
  - intros p Hp Hpa'. unfold PresImg. destruct (Hb1 p) as [Eb|[Eb _]].
    + rewrite (Hpv p Hp Hpa' Eb). refine (conj _ (conj Hpa' Hp)). right. right. exists p.
      refine (conj eq_refl (conj _ (Hpt p Hp Hpa' Eb))).
      rewrite (Lf p p Hp (Hfix p Hp Hpa')). apply sT_refl.
    + assert (Esb : sT s p = typ_Bool).
      { rewrite Hs. change (apT (scomp (sbR r X) rho) (sT b p) = typ_Bool). rewrite Eb. reflexivity. }
      rewrite Esb. split; [ left; reflexivity | exact I ].
Qed.

End Bind.
