(* Completeness of algorithm W, stage 7.8bz: the variable arm of [unify_tD] at a type
   against a variable, at a given simulation map ([VarLeafS], docs/design/phase7-proof-plan.md
   7.8bx and 7.8by).

   Two variables are [vv_callF].  Otherwise W binds the variable to the type.  When the
   variable occurs in the type, the occurrence sits behind entries the derivation makes
   absent ([occ_ex] is false by size, [occ_ex_po] and [bind_prop_occ]), and the bind cuts
   them: [pkg_bind_propE2_loops], whose cut premise is read off the map, so its extension
   depends on the map.  When it does not occur, [pkg_bind_propE_X].

   The only hypothesis beyond the induction's is the cut one, [CutLoops] (7.8bp). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteMeasure.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsCut.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsBind.
Require Import Goat.GoatLoopsLeaf.

(* [gok] constrains only [Mu], which [pf] excludes. *)
Lemma pf_gok : forall a, (forall T, pf T -> gok a T) /\ (forall R, prf R -> rgok a R).
Proof.
  intros a. apply typ_row_mutind; cbn [pf prf gok rgok]; try (intros; exact I); try (intros; contradiction).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros w A IH [H _]. exact (IH H).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P _ T IHT R IHR (_ & HT & HR). exact (conj (IHT HT) (IHR HR)).
Qed.

(* An occurrence [occ_ex] counts is behind present entries only. *)
Lemma occ_ex_po : forall S a,
  (forall T, pf T -> occ_ex a T = true -> po S (eq a) (fun _ => False) T) /\
  (forall R, prf R -> occ_ex_row a R = true -> por S (eq a) (fun _ => False) R).
Proof.
  intros S a. apply typ_row_mutind; cbn [pf prf occ_ex occ_ex_row po por]; try (intros; contradiction);
    try (intros; discriminate);
    try (intros _ H; apply AtomSetFacts.mem_iff in H; cbn [ftv_typ] in H; fsetdec).
  - intros A IHA B IHB [HA HB] H. apply Bool.orb_true_iff in H as [H|H]; [ left; exact (IHA HA H) | right; exact (IHB HB H) ].
  - intros R IH HR H. exact (IH HR H).
  - intros x _ H. apply AtomSetFacts.mem_iff in H. cbn [ftv_typ] in H.
    apply AtomSetFacts.singleton_iff in H. symmetry. exact H.
  - intros w A IH [HA _] H. exact (IH HA H).
  - intros l T IHT R IHR [HT HR] H. apply Bool.orb_true_iff in H as [H|H]; [ left; exact (IHT HT H) | right; exact (IHR HR H) ].
  - intros l P _ T IHT R IHR (HP & HT & HR) H.
    destruct P as [ | | | | | A B | R0 | v | i | B0 | w A ]; cbn [pf] in HP; try contradiction;
      try (right; exact (IHR HR H));
      (apply Bool.orb_true_iff in H as [H|H]; [ | right; exact (IHR HR H) ]);
      apply Bool.andb_true_iff in H as [Ha H]; try discriminate Ha;
      (left; split; [ reflexivity | exact (IHT HT H) ]).
Qed.

Section VarLeaf.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hcut : forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool.
Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Lemma unify_var_r : forall f D X b n, (forall v, X <> typ_Var v) ->
  unify_tD (S f) D X (typ_Var b) n = bind_propD D b X n.
Proof. intros f D X b n Hv. destruct X; try reflexivity. exfalso. exact (Hv _ eq_refl). Qed.

Lemma varleafS : VarLeafS DT E Sd Sr.
Proof.
  intros D Sg X b n ht hr PA G Hd Hs Hk HX _ AX Ab PX _ FX _ LX _ EX Eb Heq Sim.
  assert (Ob : old n b) by (apply (proj1 Ab); cbn [ftv_typ]; fsetdec).
  assert (Heq' : teqD DT (sT Sg b) (apT Sg X)) by exact (teqD_sym _ _ _ Heq).
  assert (Cx : (exists a, X = typ_Var a) \/ (forall v, X <> typ_Var v))
    by (destruct X; first [ left; eexists; reflexivity | right; intros v C; discriminate C ]).
  destruct Cx as [(a & ->)|Hv].
  - assert (Oa : old n a) by (apply (proj1 AX); cbn [ftv_typ]; fsetdec).
    exact (xt_use DT E Sd Sr D Sg _ _ n ht hr PA G (vv_callF DT E Sd Sr Hub D Sg a b n Hd Hs Hk Oa Ob Heq) Sim).
  - destruct Sim as (H1 & H2 & O1 & O2).
    assert (Done : forall s D' n' S2, bind_propD D b X n = Some (s, D', n') -> PkgF DT D Sg n s D' n' S2 ->
                     XT E DT Sd Sr D Sg n s D' S2 (typ_Var b) X ->
                     exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_tD f D X (typ_Var b) n = Some (s, D', n')) /\
                       PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2).
    { intros s D' n' S2 Eb' Pk XU. destruct (XU ht hr PA G H2 H1 O2 O1) as (ht' & hr' & PA' & Pt).
      exists s, D', n', S2, ht', hr', PA'. refine (conj _ (conj Pk Pt)).
      apply stable_one. intros f. rewrite (unify_var_r f D X b n Hv). exact Eb'. }
    destruct (AtomSetImpl.mem b (ftv_typ X)) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em.
      assert (Hocc : occ_ex b X = false).
      { destruct (occ_ex b X) eqn:Eo; [ | reflexivity ]. exfalso.
        exact (bind_prop_occ Sg DT b X Hv Heq' (fun _ => proj1 (occ_ex_po Sg b) X HX Eo) Em). }
      assert (Hra : ra X).
      { destruct X as [ | | | | | A B | R | v | i | B0 | w A ]; cbn [ra]; try exact I;
          try (exfalso; exact (Hv _ eq_refl)); try (cbn [pf] in HX; contradiction);
          cbn [ftv_typ] in Em; fsetdec. }
      destruct (pkg_bind_propE2_loops E ht hr DT Sd Sr Hcut Hub D Sg b X n G H2 H1 (proj1 (pf_gok b) X HX)
                  Hd Hs Hk Ob HX AX PX FX LX Hra Eb EX Hocc Em Heq')
        as (s & D' & n' & S2 & Eb' & Pk & XU).
      exact (Done s D' n' S2 Eb' Pk XU).
    + assert (Hn : b `notin` ftv_typ X) by (intros Hi; apply AtomSetFacts.mem_iff in Hi; rewrite Hi in Em; discriminate Em).
      destruct (pkg_bind_propE_X E DT Sd Sr Hub D Sg b X n Hd Hs Hk Ob HX AX PX FX LX Eb EX Hv Hn Heq')
        as (s & D' & n' & S2 & Eb' & Pk & XU).
      exact (Done s D' n' S2 Eb' Pk XU).
Qed.

End VarLeaf.
