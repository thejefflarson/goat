(* The variable leaves of the unifier as [Ptw] steps (docs/design/phase7-proof-plan.md,
   7.8bl, slice S4): a variable bound to another variable keeps the map, since the pair's
   generator term already makes the two atoms' generator terms equal; a variable bound to
   [Float] asks nothing ([hsim] of a scalar sort is [True]).  The presence atoms are none
   of these: [Pos] keeps them out of type positions.

   [vv_callF] is a call on two variables and [pres_callF] a call on two presences ([Unit],
   [Bool] or a variable): neither recurses, so each is proved outright, with no measure. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteLeafE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatLoopsBind.
Require Import Stdlib.micromega.Lia.

Section Leaf.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Lemma XT_sym : forall D Sg n s D' S2 T1 T2,
  XT E DT Sd Sr D Sg n s D' S2 T1 T2 -> XT E DT Sd Sr D Sg n s D' S2 T2 T1.
Proof. intros D Sg n s D' S2 T1 T2 H ht hr PA G H1 H2 O1 O2. exact (H ht hr PA G H2 H1 O2 O1). Qed.

(* A step that binds one type atom outside [PA] to [T] and fixes every other atom. *)
Lemma Ptw_bind1 : forall D PA ht hr n Sg a T S2,
  ~ PA a -> hsim E ht hr D DT Sd Sr S2 (ht a) T -> Pos PA T ->
  (forall p, PA p -> teqD DT (sT S2 p) (sT Sg p)) ->
  Ptw E DT Sd Sr D PA PA ht ht hr hr n Sg (sbT a T) D S2.
Proof.
  intros D PA ht hr n Sg a T S2 Ha HT OT Hp. refine (conj _ (conj _ _)).
  - intros x _ Hn. cbn [sT sbT]. destruct (Atom.eq_dec x a) as [->|_]; [ exact (conj HT OT) | ].
    exact (conj (sT_refl _ _) Hn).
  - intros q _. cbn [sR sbT idr hsimR]. split; [ | exact I ].
    intros m _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
  - intros p _ Hpa. unfold PresImg. cbn [sT sbT]. destruct (Atom.eq_dec p a) as [->|_]; [ contradiction | ].
    split; [ | exact Hpa ]. right. right. exists p. exact (conj eq_refl (conj (sT_refl _ _) (Hp p Hpa))).
Qed.

Lemma pkg_sbT_var : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a' -> finer_b (D a') (D a) = true ->
  teqD DT (sT Sg a) (sT Sg a') ->
  PkgF DT D Sg n (sbT a (typ_Var a')) D n Sg /\
  XT E DT Sd Sr D Sg n (sbT a (typ_Var a')) D Sg (typ_Var a) (typ_Var a').
Proof.
  intros D Sg n a a' Hd Hs Hk Ha' Hf Heq. split.
  - refine (PkgF_of_PkgE DT _ _ _ _ _ _ _ (PkgE_sbT_var DT D Sg n a a' Hd Hs Hk Ha' Hf Heq) _ _ Hs).
    + intros x _. change (af DT Sg (sT (sbT a (typ_Var a')) x)). cbn [sT sbT].
      destruct (Atom.eq_dec x a); exact I.
    + intros q _. exact I.
  - intros ht hr PA G H1 H2 O1 O2. exists ht, hr, PA. cbn [hsim Pos tok] in H1, H2, O1, O2.
    refine (Ptw_bind1 D PA ht hr n Sg a (typ_Var a') Sg O1 _ O2 (fun p _ => teqD_refl _ _)).
    cbn [hsim]. exact (sT_trans _ _ _ _ (sT_sym _ _ _ H1) H2).
Qed.

Lemma pkg_float : forall (D : denv) Sg n a,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> teqD DT (sT Sg a) typ_Float ->
  PkgF DT D Sg n (sbT a typ_Float) D n Sg /\
  (forall PA ht hr, ~ PA a -> Ptw E DT Sd Sr D PA PA ht ht hr hr n Sg (sbT a typ_Float) D Sg).
Proof.
  intros D Sg n a Hd Hs Hk Ha Heq. split.
  - refine (PkgF_of_PkgE DT _ _ _ _ _ _ _ (PkgE_float DT D Sg n a Hd Hs Hk Ha Heq) _ _ Hs).
    + intros x _. change (af DT Sg (sT (sbT a typ_Float) x)). cbn [sT sbT].
      destruct (Atom.eq_dec x a); exact I.
    + intros q _. exact I.
  - intros PA ht hr Hn. exact (Ptw_bind1 D PA ht hr n Sg a typ_Float Sg Hn I I (fun p _ => teqD_refl _ _)).
Qed.

Lemma pkg_meet : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> old n a' ->
  finer_b (D a') (D a) = false -> finer_b (D a) (D a') = false ->
  teqD DT (sT Sg a) (sT Sg a') ->
  PkgF DT D Sg n (meet_float a a') D n Sg /\
  XT E DT Sd Sr D Sg n (meet_float a a') D Sg (typ_Var a) (typ_Var a').
Proof.
  intros D Sg n a a' Hd Hs Hk Ha Ha' F1 F2 Heq.
  assert (Hf : teqD DT (sT Sg a) typ_Float /\ teqD DT (sT Sg a') typ_Float).
  { destruct (finer_b_cmp _ _ F1 F2) as [[E1 E2]|[E1 E2]];
      pose proof (proj1 Hk a) as Sa; pose proof (proj1 Hk a') as Sa'; rewrite E2 in Sa; rewrite E1 in Sa'.
    - pose proof (lit_quot_floatD DT _ _ Sa' Sa (teqD_sym _ _ _ Heq)) as Hb.
      exact (conj (teqD_trans _ _ _ _ Heq Hb) Hb).
    - pose proof (lit_quot_floatD DT _ _ Sa Sa' Heq) as Ha0.
      exact (conj Ha0 (teqD_trans _ _ _ _ (teqD_sym _ _ _ Heq) Ha0)). }
  destruct Hf as [Ha0 Hb].
  destruct (pkg_float D Sg n a Hd Hs Hk Ha Ha0) as [P1 X1].
  destruct (pkg_float D Sg n a' Hd Hs Hk Ha' Hb) as [P2 X2].
  unfold meet_float. split; [ exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ P1 P2) | ].
  intros ht hr PA G _ _ O1 O2. exists ht, hr, PA.
  exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (X1 PA ht hr O1) P1 (X2 PA ht hr O2) P2).
Qed.

Lemma stable_one : forall (D : denv) T1 T2 n x,
  (forall f, unify_tD (S f) D T1 T2 n = Some x) -> Stable (fun f => unify_tD f D T1 T2 n = Some x).
Proof. intros D T1 T2 n x H. exists 1. intros [|f] Hf; [ lia | exact (H f) ]. Qed.

(* A variable against a variable never recurses, so the call needs no measure. *)
Lemma vv_callF : forall (D : denv) Sg a b n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> old n b -> teqD DT (sT Sg a) (sT Sg b) ->
  exists s D' n' S2, Stable (fun f => unify_tD f D (typ_Var a) (typ_Var b) n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ XT E DT Sd Sr D Sg n s D' S2 (typ_Var a) (typ_Var b).
Proof.
  intros D Sg a b n Hd Hs Hk Ha Hb Heq.
  destruct (Atom.eq_dec a b) as [<-|Hab].
  - exists sid, D, n, Sg. refine (conj _ (conj (PkgF_id DT Sg D n Hd Hs Hk) _)).
    + apply stable_one. intros f. cbn [unify_tD]. destruct (Atom.eq_dec a a) as [_|C]; [ reflexivity | contradiction ].
    + intros ht hr PA G _ _ _ _. exists ht, hr, PA. exact (Ptw_id E DT Sd Sr D D PA ht hr n Sg).
  - destruct (finer_b (D b) (D a)) eqn:F1.
    + destruct (pkg_sbT_var D Sg n a b Hd Hs Hk Hb F1 Heq) as [P X].
      exists (sbT a (typ_Var b)), D, n, Sg. refine (conj _ (conj P X)).
      apply stable_one. intros f. cbn [unify_tD]. destruct (Atom.eq_dec a b) as [C|_]; [ contradiction | ].
      rewrite F1. reflexivity.
    + destruct (finer_b (D a) (D b)) eqn:F2.
      * destruct (pkg_sbT_var D Sg n b a Hd Hs Hk Ha F2 (teqD_sym _ _ _ Heq)) as [P X].
        exists (sbT b (typ_Var a)), D, n, Sg. refine (conj _ (conj P (XT_sym _ _ _ _ _ _ _ _ X))).
        apply stable_one. intros f. cbn [unify_tD]. destruct (Atom.eq_dec a b) as [C|_]; [ contradiction | ].
        rewrite F1, F2. reflexivity.
      * destruct (pkg_meet D Sg n a b Hd Hs Hk Ha Hb F1 F2 Heq) as [P X].
        exists (meet_float a b), D, n, Sg. refine (conj _ (conj P X)).
        apply stable_one. intros f. cbn [unify_tD]. destruct (Atom.eq_dec a b) as [C|_]; [ contradiction | ].
        rewrite F1, F2. reflexivity.
Qed.

Definition PresSh (P : typ) : Prop := P = typ_Unit \/ P = typ_Bool \/ exists p, P = typ_Var p.

Lemma pres_scalar : forall (D : denv) Sg n P, P = typ_Unit \/ P = typ_Bool ->
  pf P /\ atT n P /\ psA Sg P /\ af DT Sg P /\ na P = true /\ ldT D Sg P /\ EvT P /\
  (forall v, P <> typ_Var v) /\ (forall a, a `notin` ftv_typ P).
Proof.
  intros D Sg n P [-> | ->]; (refine (conj I (conj _ (conj I (conj I (conj eq_refl (conj I (conj _ (conj _ _)))))))));
    first [ split; intros x Hx; cbn in Hx; fsetdec | exact EvT_Unit | exact EvT_Bool
          | intros v C; discriminate C | intros a; cbn; fsetdec ].
Qed.

(* The presence call: each side is [Unit], [Bool] or a variable, so the call is a leaf. *)
Lemma pres_callF : forall (D : denv) Sg P P' n,
  PresSh P -> PresSh P' -> DOk D n -> DsrtA D Sg -> KR D DT Sg -> atT n P -> atT n P' -> EvT P -> EvT P' ->
  teqD DT (apT Sg P) (apT Sg P') ->
  exists s D' n' S2, Stable (fun f => unify_tD f D P P' n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ XT E DT Sd Sr D Sg n s D' S2 P P'.
Proof.
  intros D Sg P P' n SP SP' Hd Hs Hk AP AP' EP EP' Heq.
  assert (Id : forall X, X = typ_Unit \/ X = typ_Bool ->
    exists s D' n' S2, Stable (fun f => unify_tD f D X X n = Some (s, D', n')) /\
      PkgF DT D Sg n s D' n' S2 /\ XT E DT Sd Sr D Sg n s D' S2 X X).
  { intros X HX. exists sid, D, n, Sg. refine (conj _ (conj (PkgF_id DT Sg D n Hd Hs Hk) _)).
    - apply stable_one. intros f. destruct HX as [-> | ->]; reflexivity.
    - intros ht hr PA G _ _ _ _. exists ht, hr, PA. exact (Ptw_id E DT Sd Sr D D PA ht hr n Sg). }
  assert (Bind : forall p X, X = typ_Unit \/ X = typ_Bool -> atT n (typ_Var p) -> EvT (typ_Var p) -> teqD DT (sT Sg p) (apT Sg X) ->
    exists s D' n' S2, bind_propD D p X n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
      XT E DT Sd Sr D Sg n s D' S2 (typ_Var p) X).
  { intros p X HX Ap Ep Hpx.
    destruct (pres_scalar D Sg n X HX) as (a1 & a2 & a3 & a4 & _ & a6 & a7 & a8 & a9).
    assert (Op : old n p) by (apply (proj1 Ap); cbn; fsetdec).
    exact (pkg_bind_propE_X E DT Sd Sr Hub D Sg p X n Hd Hs Hk Op a1 a2 a3 a4 a6 Ep a7 a8 (a9 p) Hpx). }
  destruct SP as [-> | [-> | (p & ->)]]; destruct SP' as [-> | [-> | (q & ->)]];
    try (exfalso; cbn in Heq; first [ pose proof (teqD_Unit_inv _ _ Heq) as C | pose proof (teqD_Bool_inv _ _ Heq) as C ];
         discriminate C).
  - exact (Id _ (or_introl eq_refl)).
  - destruct (Bind q typ_Unit (or_introl eq_refl) AP' EP' (teqD_sym _ _ _ Heq)) as (s & D' & n' & S2 & Eb & Pk & X).
    exists s, D', n', S2. refine (conj _ (conj Pk (XT_sym _ _ _ _ _ _ _ _ X))).
    apply stable_one. intros f. exact Eb.
  - exact (Id _ (or_intror eq_refl)).
  - destruct (Bind q typ_Bool (or_intror eq_refl) AP' EP' (teqD_sym _ _ _ Heq)) as (s & D' & n' & S2 & Eb & Pk & X).
    exists s, D', n', S2. refine (conj _ (conj Pk (XT_sym _ _ _ _ _ _ _ _ X))).
    apply stable_one. intros f. exact Eb.
  - destruct (Bind p typ_Unit (or_introl eq_refl) AP EP Heq) as (s & D' & n' & S2 & Eb & Pk & X).
    exists s, D', n', S2. refine (conj _ (conj Pk X)). apply stable_one. intros f. exact Eb.
  - destruct (Bind p typ_Bool (or_intror eq_refl) AP EP Heq) as (s & D' & n' & S2 & Eb & Pk & X).
    exists s, D', n', S2. refine (conj _ (conj Pk X)). apply stable_one. intros f. exact Eb.
  - apply vv_callF; [ exact Hd | exact Hs | exact Hk | apply (proj1 AP); cbn; fsetdec | apply (proj1 AP'); cbn; fsetdec | exact Heq ].
Qed.

End Leaf.
