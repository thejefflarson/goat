(* Completeness of algorithm W, stage 7.8cm: the re-choice of the field-succeeds arm's clash
   case (docs/design/phase7-proof-plan.md, 7.8ca item (ii)).

   In the found case of the field-succeeds arm, a derivation may read the two absent fields
   as scalars of different heads, say [Bool] and [Int].  W's field call still succeeds: each
   field is a variable or that scalar, so the call is a leaf that binds one field variable.
   No extension of the derivation's substitution [Sg] factors that bind, so the leaf
   concludes at a re-choice [Sg'] that reads the bound field variables differently.

   [ReOk AO D Sg Sg'] says [Sg'] differs from [Sg] only at atoms of the finite set [AO], and
   only between scalars; that it reads every row atom as [Sg] does; and that it meets the
   environment's sorts.  [clash_leafF] is the leaf.  [PkgF_pull] pulls a later re-choice
   back through an earlier step: [AoStep] says each old atom is itself re-chosen (in [AO],
   read as a scalar) or has an image in which the later set's atoms sit only below entries
   read absent ([Ao]) and at no presence position ([NoPres]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsBind.
Require Import Goat.GoatLoopsLeaf.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteAcE.
Require Import Goat.GoatCompleteRechoose.
Require Import Stdlib.micromega.Lia.

Definition NoPres (AO : atoms) : typ -> Prop := tok (fun _ => True) (fun _ => True) (fun p => p `notin` AO).
Definition NoPresR (AO : atoms) : row -> Prop := rok (fun _ => True) (fun _ => True) (fun p => p `notin` AO).

Lemma scalar_closed : forall T x, scalar_of T -> x `notin` ftv_typ T /\ x `notin` frv_typ T.
Proof. intros T x H. destruct H as [->|[->|[->|[->| ->]]]]; cbn; split; fsetdec. Qed.

Lemma scalar_sat_eq : forall D T, scalar_of T -> sat D k_Eq T.
Proof. intros D T H. destruct H as [->|[->|[->|[->| ->]]]]; cbn; auto. Qed.

Lemma scalar_EvT : forall T, scalar_of T -> EvT T.
Proof.
  intros T H. destruct H as [->|[->|[->|[->| ->]]]];
    first [ exact EvT_Float | exact EvT_Bool | exact EvT_Unit | split; intros a Ha; simpl in Ha; fsetdec ].
Qed.

Lemma scalar_dec : forall T, {scalar_of T} + {~ scalar_of T}.
Proof.
  intros T. destruct (is_scalar_typ T) eqn:E.
  - left. destruct T; cbn in E; try discriminate E; unfold scalar_of; sc.
  - right. intros H. destruct H as [->|[->|[->|[->| ->]]]]; discriminate E.
Qed.

Lemma scalar_teqD : forall DT T V, teqD DT T V -> scalar_of V -> T = V.
Proof.
  intros DT T V H Hv. apply teqD_sym in H.
  destruct Hv as [->|[->|[->|[->| ->]]]];
    [ exact (teqD_Int_inv _ _ H) | exact (teqD_Float_inv _ _ H) | exact (teqD_Bool_inv _ _ H)
    | exact (teqD_Unit_inv _ _ H) | exact (teqD_String_inv _ _ H) ].
Qed.

(* ---- what a re-choice between scalars leaves unchanged ---- *)

Section Re.

Variable AO : atoms.
Variables S0 S1 : sub.
Hypothesis Ht : forall x, x `notin` AO -> sT S1 x = sT S0 x.
Hypothesis Hr : forall q, sR S1 q = sR S0 q.
Hypothesis Hsc : forall x, x `in` AO -> sT S1 x = sT S0 x \/ scalar_of (sT S1 x).

Local Definition PNo (P : typ) : Prop := match P with typ_Var p => p `notin` AO | _ => True end.

Lemma pres_abs_re : forall P, PNo P -> is_abs (apT S1 P) = is_abs (apT S0 P).
Proof.
  intros P HP. destruct P; try reflexivity. change (is_abs (sT S1 a) = is_abs (sT S0 a)). rewrite (Ht a HP).
  reflexivity.
Qed.

Lemma pres_eq_re : forall P, PNo P -> (apT S0 P = typ_Unit \/ apT S0 P = typ_Bool) -> apT S1 P = apT S0 P.
Proof.
  intros P HP H. destruct P; try reflexivity; try (destruct H as [C|C]; discriminate C).
  change (sT S1 a = sT S0 a). exact (Ht a HP).
Qed.

Lemma psA_re : (forall T, NoPres AO T -> psA S0 T -> psA S1 T) /\
               (forall R, NoPresR AO R -> psAr S0 R -> psAr S1 R).
Proof.
  apply typ_row_mutind; cbn [NoPres NoPresR tok rok psA psAr]; try (intros; exact I).
  - intros A IHA B IHB [OA OB] [HA HB]. exact (conj (IHA OA HA) (IHB OB HB)).
  - intros R IH O H. exact (IH O H).
  - intros w A IH O H. exact (IH O H).
  - intros l T IHT R IHR [OT OR] [HT HR]. exact (conj (IHT OT HT) (IHR OR HR)).
  - intros l P _ T IHT R IHR (OP & OT & OR) (HP & HT & HR).
    refine (conj _ (conj (IHT OT HT) (IHR OR HR))). rewrite (pres_eq_re P OP HP). exact HP.
Qed.

Lemma ld_re : forall D, (forall T, NoPres AO T -> ldT D S0 T -> ldT D S1 T) /\
                        (forall R, NoPresR AO R -> ldR D S0 R -> ldR D S1 R).
Proof.
  intros D. apply typ_row_mutind; cbn [NoPres NoPresR tok rok ldT ldR]; try (intros; exact I).
  - intros A IHA B IHB [OA OB] [HA HB]. exact (conj (IHA OA HA) (IHB OB HB)).
  - intros R IH O H. exact (IH O H).
  - intros w A IH O H. exact (IH O H).
  - intros l T IHT R IHR [OT OR] [HT HR]. exact (conj (IHT OT HT) (IHR OR HR)).
  - intros l P _ T IHT R IHR (OP & OT & OR) (HP & HT & HR).
    refine (conj _ (conj (IHT OT HT) (IHR OR HR))). rewrite (pres_abs_re P OP). exact HP.
Qed.

Lemma sat_re : forall DT,
  (forall T, NoPres AO T -> pf T ->
     (sat DT k_Eq (apT S0 T) -> sat DT k_Eq (apT S1 T)) /\
     (forall w j, spn w j T -> spine_sat DT w j (apT S0 T) -> spine_sat DT w j (apT S1 T))) /\
  (forall R, NoPresR AO R -> prf R -> rsat DT k_Eq (apR S0 R) -> rsat DT k_Eq (apR S1 R)).
Proof.
  intros DT. apply typ_row_mutind; cbn [NoPres NoPresR tok rok pf prf spn].
  1-5: intros _ _; split; [ intros H; exact H | intros w j Hs _; first [ contradiction | exact I ] ].
  - intros A IHA B IHB [OA OB] [PA PB]. split.
    + intros H. change (k_Eq = k_Any) in H. discriminate H.
    + intros w j [Hc Hs] H. change (((exists cs, In cs (gtags w) /\ In (6 + j) cs) -> sat DT k_Eq (apT S0 A)) /\
        spine_sat DT w (S j) (apT S0 B)) in H.
      change (((exists cs, In cs (gtags w) /\ In (6 + j) cs) -> sat DT k_Eq (apT S1 A)) /\
        spine_sat DT w (S j) (apT S1 B)).
      destruct H as [H1 H2]. split.
      * intros C. exact (proj1 (IHA OA PA) (H1 C)).
      * exact (proj2 (IHB OB PB) w (S j) Hs H2).
  - intros R IH O P. split; [ | intros w j Hs; contradiction ].
    intros H. change (rsat DT k_Eq (apR S0 R)) in H. change (rsat DT k_Eq (apR S1 R)). exact (IH O P H).
  - intros a _ _. split; [ | intros w j Hs; contradiction ].
    intros H. change (sat DT k_Eq (sT S0 a)) in H. change (sat DT k_Eq (sT S1 a)).
    destruct (AtomSetProperties.In_dec a AO) as [Hin|Hout].
    + destruct (Hsc a Hin) as [E|E]; [ rewrite E; exact H | exact (scalar_sat_eq _ _ E) ].
    + rewrite (Ht a Hout). exact H.
  - intros i _ P. contradiction.
  - intros B _ _ P. contradiction.
  - intros w A IH O [P Hs]. split; [ | intros w' j Hs'; contradiction ].
    intros H. change (spine_sat DT w 0 (apT S0 A)) in H. change (spine_sat DT w 0 (apT S1 A)).
    exact (proj2 (IH O P) w 0 Hs H).
  - intros _ _ H. exact H.
  - intros q _ _ H. change (rsat DT k_Eq (sR S0 q)) in H. change (rsat DT k_Eq (sR S1 q)). rewrite Hr. exact H.
  - intros l T IHT R IHR [OT OR] [PT PR] H. rewrite apR_Ext in H |- *. destruct H as [HT HR].
    exact (conj (proj1 (IHT OT PT) HT) (IHR OR PR HR)).
  - intros l P _ T IHT R IHR (OP & OT & OR) (_ & PT & PR) H. rewrite apR_Maybe in H |- *.
    destruct H as [HP HR]. refine (conj _ (IHR OR PR HR)).
    destruct HP as [HP|HT]; [ left | right; exact (proj1 (IHT OT PT) HT) ].
    apply is_abs_Bool. rewrite (pres_abs_re P OP), HP. reflexivity.
Qed.

Lemma af_re : forall DT, (forall T, NoPres AO T -> pf T -> af DT S0 T -> af DT S1 T) /\
                         (forall R, NoPresR AO R -> prf R -> afr DT S0 R -> afr DT S1 R).
Proof.
  intros DT. apply typ_row_mutind; cbn [NoPres NoPresR tok rok pf prf af afr]; try (intros; exact I).
  - intros A IHA B IHB [OA OB] [PA PB] [HA HB]. exact (conj (IHA OA PA HA) (IHB OB PB HB)).
  - intros R IH O P H. exact (IH O P H).
  - intros w A IH O [P _] H. exact (IH O P H).
  - intros l T IHT R IHR [OT OR] [PT PR] [HT HR]. exact (conj (IHT OT PT HT) (IHR OR PR HR)).
  - intros l P _ T IHT R IHR (OP & OT & OR) (_ & PT & PR) (HP & HT & HR).
    refine (conj _ (conj (IHT OT PT HT) (IHR OR PR HR))).
    intros Ha. rewrite (pres_abs_re P OP) in Ha. exact (proj1 (proj1 (sat_re DT) T OT PT) (HP Ha)).
Qed.

End Re.

(* ---- the re-choice ---- *)

Definition ReOk (DT : denv) (AO : atoms) (D : denv) (Sg Sg' : sub) : Prop :=
  (forall x, x `notin` AO -> sT Sg' x = sT Sg x) /\ (forall q, sR Sg' q = sR Sg q) /\
  (forall x, x `in` AO -> sT Sg' x = sT Sg x \/ (scalar_of (sT Sg x) /\ scalar_of (sT Sg' x))) /\
  KR D DT Sg'.

Lemma ReOk_ReAgree : forall DT AO D Sg Sg', ReOk DT AO D Sg Sg' -> ReAgree AO Sg Sg'.
Proof. intros DT AO D Sg Sg' (Ht & Hr & _ & _). exact (conj Ht Hr). Qed.

Lemma ReOk_refl : forall DT AO D Sg, KR D DT Sg -> ReOk DT AO D Sg Sg.
Proof. intros DT AO D Sg Hk. refine (conj (fun _ _ => eq_refl) (conj (fun _ => eq_refl) (conj _ Hk))). intros; left; reflexivity. Qed.

Lemma ReOk_mono : forall DT AO AO' D Sg Sg', AO [<=] AO' -> ReOk DT AO D Sg Sg' -> ReOk DT AO' D Sg Sg'.
Proof.
  intros DT AO AO' D Sg Sg' Hs (Ht & Hr & Hc & Hk). refine (conj _ (conj Hr (conj _ Hk))).
  - intros x Hx. apply Ht. intros C. exact (Hx (Hs x C)).
  - intros x Hx. destruct (AtomSetProperties.In_dec x AO) as [Hin|Hout]; [ exact (Hc x Hin) | left; exact (Ht x Hout) ].
Qed.

Lemma ReOk_sc : forall DT AO D Sg Sg', ReOk DT AO D Sg Sg' ->
  forall x, x `in` AO -> sT Sg' x = sT Sg x \/ scalar_of (sT Sg' x).
Proof. intros DT AO D Sg Sg' (_ & _ & Hc & _) x Hx. destruct (Hc x Hx) as [E|[_ E]]; [ left | right ]; exact E. Qed.

Lemma ReOk_DsrtA : forall DT AO D Sg Sg', ReOk DT AO D Sg Sg' -> DsrtA D Sg -> DsrtA D Sg'.
Proof.
  intros DT AO D Sg Sg' (Ht & _ & Hc & _) [Hd Hn]. refine (conj Hd _). intros y Hq R E.
  destruct (AtomSetProperties.In_dec y AO) as [Hin|Hout].
  - destruct (Hc y Hin) as [E'|[_ Hs]].
    + rewrite E' in E. exact (Hn y Hq R E).
    + rewrite E in Hs. destruct Hs as [C|[C|[C|[C|C]]]]; discriminate C.
  - rewrite (Ht y Hout) in E. exact (Hn y Hq R E).
Qed.

(* [Cov] reads only the atoms of the images, and a scalar has none. *)
Lemma ReOk_Bnd : forall DT AO D Sg Sg' (P Q : atom -> Prop), ReOk DT AO D Sg Sg' ->
  (Bnd P Q Sg -> Bnd P Q Sg') /\ (Bnd P Q Sg' -> Bnd P Q Sg).
Proof.
  intros DT AO D Sg Sg' P Q (Ht & Hr & Hc & _).
  assert (Hx : forall z, sT Sg' z = sT Sg z \/ (scalar_of (sT Sg z) /\ scalar_of (sT Sg' z))).
  { intros z. destruct (AtomSetProperties.In_dec z AO) as [Hin|Hout]; [ exact (Hc z Hin) | left; exact (Ht z Hout) ]. }
  split; intros (B1 & B2 & B3 & B4); refine (conj _ (conj _ (conj _ _))).
  - intros z a Ha. destruct (Hx z) as [E|[_ E]]; [ rewrite E in Ha; exact (B1 z a Ha) | exfalso; exact (proj1 (scalar_closed _ a E) Ha) ].
  - intros z q Hq. destruct (Hx z) as [E|[_ E]]; [ rewrite E in Hq; exact (B2 z q Hq) | exfalso; exact (proj2 (scalar_closed _ q E) Hq) ].
  - intros r a Ha. rewrite Hr in Ha. exact (B3 r a Ha).
  - intros r q Hq. rewrite Hr in Hq. exact (B4 r q Hq).
  - intros z a Ha. destruct (Hx z) as [E|[E _]]; [ rewrite <- E in Ha; exact (B1 z a Ha) | exfalso; exact (proj1 (scalar_closed _ a E) Ha) ].
  - intros z q Hq. destruct (Hx z) as [E|[E _]]; [ rewrite <- E in Hq; exact (B2 z q Hq) | exfalso; exact (proj2 (scalar_closed _ q E) Hq) ].
  - intros r a Ha. rewrite <- Hr in Ha. exact (B3 r a Ha).
  - intros r q Hq. rewrite <- Hr in Hq. exact (B4 r q Hq).
Qed.

(* What a caller's step owes a later re-choice [AO1] at [S2]: every old atom is re-chosen
   itself (in [AO], read as a scalar) or has an image that reads alike at [S2] and at any
   re-choice on [AO1] ([Ao]); and no atom of [AO1] sits at a presence position of an image. *)
Definition AoStep (DT : denv) (AO AO1 : atoms) (Sg : sub) (n : nat) (s S2 : sub) : Prop :=
  (forall x, x `in` AO -> old n x) /\
  (forall x, old n x -> (x `in` AO /\ scalar_of (sT Sg x)) \/ Ao DT AO1 S2 (sT s x)) /\
  (forall q, old n q -> AoR DT AO1 S2 (sR s q)) /\
  (forall x, old n x -> NoPres AO1 (sT s x)) /\ (forall q, old n q -> NoPresR AO1 (sR s q)).

Definition pull_sub (AO : atoms) (Sg s S2' : sub) : sub :=
  Sub (fun x => if AtomSetImpl.mem x AO && is_scalar_typ (sT Sg x) then apT S2' (sT s x) else sT Sg x) (sR Sg).

Lemma scalar_is : forall T, scalar_of T -> is_scalar_typ T = true.
Proof. intros T H. destruct H as [->|[->|[->|[->| ->]]]]; reflexivity. Qed.

Lemma is_scalar : forall T, is_scalar_typ T = true -> scalar_of T.
Proof. intros T E. destruct T; cbn in E; try discriminate E; unfold scalar_of; sc. Qed.

Lemma PkgF_pull : forall DT (D : denv) Sg n s D1 n1 S2 AO AO1 S2',
  KR D DT Sg -> PkgF DT D Sg n s D1 n1 S2 -> AoStep DT AO AO1 Sg n s S2 -> ReOk DT AO1 D1 S2 S2' ->
  ReOk DT AO D Sg (pull_sub AO Sg s S2') /\ PkgF DT D (pull_sub AO Sg s S2') n s D1 n1 S2'.
Proof.
  intros DT D Sg n s D1 n1 S2 AO AO1 S2' Hk Pk (Hold & Hx & Hq & Nx & Nq) Ro.
  destruct Pk as ((Pd & Kr & Rk & Lx & Lq) & Ax & Aq & Ds).
  destruct Pd as (Hle & Hd1 & Hw1 & Hk1 & Px & Pq & Cv).
  pose proof Ro as (Rt & Rr & Rc & Rk').
  pose proof (ReOk_sc _ _ _ _ _ Ro) as Rs.
  pose proof (ReOk_ReAgree _ _ _ _ _ Ro) as Ra.
  set (Sg1 := pull_sub AO Sg s S2').
  assert (Ch : forall x, AtomSetImpl.mem x AO && is_scalar_typ (sT Sg x) = true ->
            old n x /\ scalar_of (sT Sg x) /\ sT Sg1 x = apT S2' (sT s x) /\ scalar_of (sT Sg1 x)).
  { intros x E. pose proof E as E'. apply andb_prop in E' as [E1 E2]. apply AtomSetImpl.mem_2 in E1.
    pose proof (Hold x E1) as Ox. pose proof (is_scalar _ E2) as Sx.
    assert (Ex : sT Sg1 x = apT S2' (sT s x)) by (cbn [Sg1 pull_sub sT]; rewrite E; reflexivity).
    refine (conj Ox (conj Sx (conj Ex _))). rewrite Ex.
    destruct (Px x Ox) as (_ & _ & _ & F).
    destruct (img_scalar DT S2 (sT s x) (sT Sg x) (teqD_sym _ _ _ F) Sx) as [Ei|[y Ey]].
    - rewrite Ei. destruct Sx as [Q|[Q|[Q|[Q|Q]]]]; rewrite Q; unfold scalar_of; sc.
    - pose proof (scalar_teqD _ _ _ (teqD_sym _ _ _ F) Sx) as F'.
      rewrite Ey in F'. change (sT S2 y = sT Sg x) in F'. rewrite Ey. change (scalar_of (sT S2' y)).
      destruct (AtomSetProperties.In_dec y AO1) as [Hin|Hout].
      + destruct (Rs y Hin) as [Q|Q]; [ rewrite Q, F'; exact Sx | exact Q ].
      + rewrite (Rt y Hout), F'. exact Sx. }
  assert (Kp : forall x, AtomSetImpl.mem x AO && is_scalar_typ (sT Sg x) = false -> sT Sg1 x = sT Sg x).
  { intros x E. cbn [Sg1 pull_sub sT]. rewrite E. reflexivity. }
  assert (RO : ReOk DT AO D Sg Sg1).
  { refine (conj _ (conj (fun q => eq_refl) (conj _ _))).
    - intros x Hx'. apply Kp. destruct (AtomSetImpl.mem x AO) eqn:Em; [ | reflexivity ].
      exfalso. exact (Hx' (AtomSetImpl.mem_2 Em)).
    - intros x _. destruct (AtomSetImpl.mem x AO && is_scalar_typ (sT Sg x)) eqn:E.
      + destruct (Ch x E) as (_ & S1 & _ & S2x). right. exact (conj S1 S2x).
      + left. exact (Kp x E).
    - split; [ | exact (proj2 Hk) ].
      intros x. destruct (AtomSetImpl.mem x AO && is_scalar_typ (sT Sg x)) eqn:E.
      + destruct (Ch x E) as (_ & _ & Ex & _). change (sat DT (D x) (sT Sg1 x)). rewrite Ex.
        exact (proj1 (proj1 (sat_ap_mut D1 DT (sT S2') (sR S2') (proj1 Rk') (proj2 Rk')) (sT s x)) _ (Kr x)).
      + change (sat DT (D x) (sT Sg1 x)). rewrite (Kp x E). exact (proj1 Hk x). }
  refine (conj RO _).
  assert (Fx : forall x, old n x -> teqD DT (sT Sg1 x) (apT S2' (sT s x))).
  { intros x Ox. destruct (AtomSetImpl.mem x AO && is_scalar_typ (sT Sg x)) eqn:E.
    - destruct (Ch x E) as (_ & _ & Ex & _). rewrite Ex. apply teqD_refl.
    - rewrite (Kp x E). destruct (Px x Ox) as (_ & _ & _ & F).
      destruct (Hx x Ox) as [[Hin Hsx]|HAo].
      + exfalso. rewrite (AtomSetImpl.mem_1 Hin), (scalar_is _ Hsx) in E. discriminate E.
      + exact (teqD_trans _ _ _ _ F (proj1 (ao_teqD DT AO1 S2 S2' Ra) _ HAo)). }
  refine (conj (conj (conj Hle (conj Hd1 (conj Hw1 (conj Rk' (conj _ (conj _ _)))))) (conj Kr (conj Rk (conj _ _))))
            (conj _ (conj _ (ReOk_DsrtA _ _ _ _ _ Ro Ds)))).
  - intros x Ox. destruct (Px x Ox) as (A1 & A2 & A3 & _).
    exact (conj A1 (conj A2 (conj (proj1 (psA_re AO1 S2 S2' Rt) _ (Nx x Ox) A3) (Fx x Ox)))).
  - intros q Oq. destruct (Pq q Oq) as (A1 & A2 & A3 & F).
    refine (conj A1 (conj A2 (conj (proj2 (psA_re AO1 S2 S2' Rt) _ (Nq q Oq) A3) _))).
    exact (reqD_trans _ _ _ _ F (proj2 (ao_teqD DT AO1 S2 S2' Ra) _ (Hq q Oq))).
  - intros P Q B. apply (proj1 (ReOk_Bnd _ _ _ _ _ P Q Ro)). apply Cv. exact (proj2 (ReOk_Bnd _ _ _ _ _ P Q RO) B).
  - intros x Ox. exact (proj1 (ld_re AO1 S2 S2' Rt D1) _ (Nx x Ox) (Lx x Ox)).
  - intros q Oq. exact (proj2 (ld_re AO1 S2 S2' Rt D1) _ (Nq q Oq) (Lq q Oq)).
  - intros x Ox. destruct (Px x Ox) as (A1 & _).
    exact (proj1 (af_re AO1 S2 S2' Rt Rr Rs DT) _ (Nx x Ox) A1 (Ax x Ox)).
  - intros q Oq. destruct (Pq q Oq) as (A1 & _).
    exact (proj2 (af_re AO1 S2 S2' Rt Rr Rs DT) _ (Nq q Oq) A1 (Aq q Oq)).
Qed.

Lemma ReOk_trans : forall DT AO D Sg S1 S2, ReOk DT AO D Sg S1 -> ReOk DT AO D S1 S2 -> ReOk DT AO D Sg S2.
Proof.
  intros DT AO D Sg S1 S2 (Ht1 & Hr1 & Hc1 & _) (Ht2 & Hr2 & Hc2 & Hk2).
  refine (conj _ (conj _ (conj _ Hk2))).
  - intros x Hx. rewrite (Ht2 x Hx). exact (Ht1 x Hx).
  - intros q. rewrite Hr2. exact (Hr1 q).
  - intros x Hx. destruct (Hc1 x Hx) as [E1|[A1 B1]]; destruct (Hc2 x Hx) as [E2|[A2 B2]].
    + left. rewrite E2. exact E1.
    + right. rewrite <- E1. exact (conj A2 B2).
    + right. rewrite E2. exact (conj A1 B1).
    + right. exact (conj A1 B2).
Qed.

Lemma ReOk_upd : forall DT AO (D : denv) Sg a U, KR D DT Sg -> a `in` AO -> scalar_of (sT Sg a) -> scalar_of U ->
  sat DT (D a) U -> ReOk DT AO D Sg (supd Sg a U).
Proof.
  intros DT AO D Sg a U Hk Ha Sa SU HU. refine (conj _ (conj (fun q => eq_refl) (conj _ _))).
  - intros x Hx. cbn [supd sT]. destruct (Atom.eq_dec x a) as [->|_]; [ contradiction | reflexivity ].
  - intros x _. cbn [supd sT]. destruct (Atom.eq_dec x a) as [->|_]; [ right; exact (conj Sa SU) | left; reflexivity ].
  - split; [ | exact (proj2 Hk) ]. intros x. change (sat DT (D x) (sT (supd Sg a U) x)). cbn [supd sT].
    destruct (Atom.eq_dec x a) as [->|_]; [ exact HU | exact (proj1 Hk x) ].
Qed.

(* ---- the leaf ---- *)

Definition ScalSh (X : typ) : Prop := scalar_of X \/ exists a, X = typ_Var a.

Lemma scalar_apT : forall S T, scalar_of T -> apT S T = T.
Proof. intros S T H. destruct H as [->|[->|[->|[->| ->]]]]; reflexivity. Qed.

Lemma scalar_atT : forall n T, scalar_of T -> atT n T.
Proof. intros n T H. split; intros x Hx; exfalso; [ exact (proj1 (scalar_closed T x H) Hx) | exact (proj2 (scalar_closed T x H) Hx) ]. Qed.

Lemma sat_scalar_env : forall D1 D2 k T, scalar_of T -> sat D1 k T -> sat D2 k T.
Proof. intros D1 D2 k T H. destruct H as [->|[->|[->|[->| ->]]]]; intros S; exact S. Qed.

Lemma var_scal_eval : forall f D a c n, scalar_of c -> unify_tD (S f) D (typ_Var a) c n = bind_propD D a c n.
Proof. intros f D a c n H. destruct H as [->|[->|[->|[->| ->]]]]; reflexivity. Qed.

Lemma scal_var_eval : forall f D b c n, scalar_of c -> unify_tD (S f) D c (typ_Var b) n = bind_propD D b c n.
Proof. intros f D b c n H. destruct H as [->|[->|[->|[->| ->]]]]; reflexivity. Qed.

(* W binds a variable to a scalar only when the variable's sort admits it. *)
Lemma bind_scal_sat : forall DT D a c n s D' n', scalar_of c -> bind_propD D a c n = Some (s, D', n') ->
  DOk D n -> EvT (typ_Var a) -> sat DT (D a) c.
Proof.
  intros DT D a c n s D' n' Hc Eb Hd Ea.
  destruct (bind_propD_sound _ _ _ _ _ _ _ Eb Hd Ea (scalar_EvT _ Hc)) as (_ & Hq & [_ Hg]).
  destruct (Hg Hd) as (_ & _ & _ & _ & _ & [Hks _]).
  pose proof (Hks a) as Sa. change (sat D' (D a) (sT s a)) in Sa.
  rewrite (scalar_apT s c Hc) in Hq. change (teqD D' (sT s a) c) in Hq.
  rewrite (scalar_teqD _ _ _ Hq Hc) in Sa. exact (sat_scalar_env _ _ _ _ Hc Sa).
Qed.

Lemma stable_unique : forall D T1 T2 n x y f,
  Stable (fun f => unify_tD f D T1 T2 n = Some x) -> unify_tD f D T1 T2 n = Some y -> x = y.
Proof.
  intros D T1 T2 n x y f [f0 H] Hy. pose proof (H (Nat.max f0 f) (Nat.le_max_l _ _)) as Hx.
  rewrite (unify_tD_mono f (Nat.max f0 f) _ _ _ _ _ (Nat.le_max_r _ _) Hy) in Hx. injection Hx as ->. reflexivity.
Qed.

Section Leaf.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* A call on two scalars or variables that [Sg] reads alike: [pres_callF] for every scalar. *)
Lemma scal_callF : forall (D : denv) Sg X1 X2 n,
  ScalSh X1 -> ScalSh X2 -> DOk D n -> DsrtA D Sg -> KR D DT Sg -> atT n X1 -> atT n X2 -> EvT X1 -> EvT X2 ->
  teqD DT (apT Sg X1) (apT Sg X2) ->
  exists s D' n' S2, Stable (fun f => unify_tD f D X1 X2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ XT E DT Sd Sr D Sg n s D' S2 X1 X2.
Proof.
  intros D Sg X1 X2 n S1 S2 Hd Hs Hk A1 A2 E1 E2 Heq.
  assert (Bind : forall p X, scalar_of X -> atT n (typ_Var p) -> EvT (typ_Var p) -> teqD DT (sT Sg p) (apT Sg X) ->
    exists s D' n' S2, bind_propD D p X n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
      XT E DT Sd Sr D Sg n s D' S2 (typ_Var p) X).
  { intros p X HX Ap Ep Hpx.
    assert (Op : old n p) by (apply (proj1 Ap); cbn; fsetdec).
    assert (Hv : forall v, X <> typ_Var v) by (intros v C; rewrite C in HX; destruct HX as [Q|[Q|[Q|[Q|Q]]]]; discriminate Q).
    refine (pkg_bind_propE_X E DT Sd Sr Hub D Sg p X n Hd Hs Hk Op _ (scalar_atT n X HX) _ _ _ Ep (scalar_EvT X HX) Hv
              (proj1 (scalar_closed X p HX)) Hpx);
      destruct HX as [->|[->|[->|[->| ->]]]]; exact I. }
  destruct S1 as [S1|[a ->]]; destruct S2 as [S2|[b ->]].
  - rewrite (scalar_apT Sg X1 S1), (scalar_apT Sg X2 S2) in Heq. pose proof (scalar_teqD _ _ _ Heq S2) as <-.
    exists sid, D, n, Sg. refine (conj _ (conj (PkgF_id DT Sg D n Hd Hs Hk) _)).
    + apply stable_one. intros f. destruct S1 as [->|[->|[->|[->| ->]]]]; reflexivity.
    + intros ht hr PA G _ _ _ _. exists ht, hr, PA. exact (Ptw_id E DT Sd Sr D D PA ht hr n Sg).
  - destruct (Bind b X1 S1 A2 E2 (teqD_sym _ _ _ Heq)) as (s & D' & n' & S3 & Eb & Pk & X).
    exists s, D', n', S3. refine (conj _ (conj Pk (XT_sym DT E Sd Sr _ _ _ _ _ _ _ _ X))).
    apply stable_one. intros f. rewrite (scal_var_eval f D b X1 n S1). exact Eb.
  - destruct (Bind a X2 S2 A1 E1 Heq) as (s & D' & n' & S3 & Eb & Pk & X).
    exists s, D', n', S3. refine (conj _ (conj Pk X)).
    apply stable_one. intros f. rewrite (var_scal_eval f D a X2 n S2). exact Eb.
  - apply vv_callF; [ exact Hub | exact Hd | exact Hs | exact Hk | apply (proj1 A1); cbn; fsetdec
                    | apply (proj1 A2); cbn; fsetdec | exact Heq ].
Qed.

(* The re-choice: a successful call on two fields that [Sg] reads as scalars, perhaps of
   different heads, has a re-choice of its variables that reads both sides alike. *)
Lemma rechoose_leaf : forall (D : denv) Sg AO X1 X2 n f s D' n' V1 V2,
  ScalSh X1 -> ScalSh X2 -> DOk D n -> KR D DT Sg -> EvT X1 -> EvT X2 ->
  teqD DT (apT Sg X1) V1 -> teqD DT (apT Sg X2) V2 -> scalar_of V1 -> scalar_of V2 ->
  (forall a, a `in` ftv_typ X1 `union` ftv_typ X2 -> a `in` AO) ->
  unify_tD f D X1 X2 n = Some (s, D', n') ->
  exists Sg', ReOk DT AO D Sg Sg' /\ teqD DT (apT Sg' X1) (apT Sg' X2).
Proof.
  intros D Sg AO X1 X2 n f s D' n' V1 V2 S1 S2 Hd Hk E1 E2 H1 H2 V1s V2s Hao Hev.
  destruct f as [|f]; [ discriminate Hev | ].
  destruct S1 as [S1|[a ->]]; destruct S2 as [S2|[b ->]].
  - exists Sg. refine (conj (ReOk_refl DT AO D Sg Hk) _).
    destruct S1 as [->|[->|[->|[->| ->]]]]; destruct S2 as [->|[->|[->|[->| ->]]]];
      cbn [unify_tD] in Hev; try discriminate Hev; apply teqD_refl.
  - rewrite (scal_var_eval f D b X1 n S1) in Hev.
    pose proof (bind_scal_sat DT _ _ _ _ _ _ _ S1 Hev Hd E2) as Hsat.
    assert (Sb : scalar_of (sT Sg b)) by (change (teqD DT (sT Sg b) V2) in H2; rewrite (scalar_teqD _ _ _ H2 V2s); exact V2s).
    exists (supd Sg b X1). refine (conj (ReOk_upd DT AO D Sg b X1 Hk (Hao b ltac:(cbn; fsetdec)) Sb S1 Hsat) _).
    rewrite (scalar_apT _ X1 S1). change (teqD DT X1 (sT (supd Sg b X1) b)). cbn [supd sT]. rewrite dec_same.
    apply teqD_refl.
  - rewrite (var_scal_eval f D a X2 n S2) in Hev.
    pose proof (bind_scal_sat DT _ _ _ _ _ _ _ S2 Hev Hd E1) as Hsat.
    assert (Sa : scalar_of (sT Sg a)) by (change (teqD DT (sT Sg a) V1) in H1; rewrite (scalar_teqD _ _ _ H1 V1s); exact V1s).
    exists (supd Sg a X2). refine (conj (ReOk_upd DT AO D Sg a X2 Hk (Hao a ltac:(cbn; fsetdec)) Sa S2 Hsat) _).
    rewrite (scalar_apT _ X2 S2). change (teqD DT (sT (supd Sg a X2) a) X2). cbn [supd sT]. rewrite dec_same.
    apply teqD_refl.
  - assert (Sa : scalar_of (sT Sg a)) by (change (teqD DT (sT Sg a) V1) in H1; rewrite (scalar_teqD _ _ _ H1 V1s); exact V1s).
    assert (Sb : scalar_of (sT Sg b)) by (change (teqD DT (sT Sg b) V2) in H2; rewrite (scalar_teqD _ _ _ H2 V2s); exact V2s).
    assert (Aa : a `in` AO) by (apply Hao; cbn; fsetdec).
    assert (Ab : b `in` AO) by (apply Hao; cbn; fsetdec).
    destruct (Atom.eq_dec a b) as [<-|Hab].
    { exists Sg. exact (conj (ReOk_refl DT AO D Sg Hk) (teqD_refl _ _)). }
    destruct (finer_b (D b) (D a)) eqn:F1.
    + exists (supd Sg a (sT Sg b)).
      refine (conj (ReOk_upd DT AO D Sg a _ Hk Aa Sa Sb (sat_finer _ _ _ _ (proj1 (finer_b_iff _ _) F1) (proj1 Hk b))) _).
      change (teqD DT (sT (supd Sg a (sT Sg b)) a) (sT (supd Sg a (sT Sg b)) b)). cbn [supd sT].
      rewrite dec_same, (dec_diff _ b a _ _ (fun C => Hab (eq_sym C))). apply teqD_refl.
    + destruct (finer_b (D a) (D b)) eqn:F2.
      * exists (supd Sg b (sT Sg a)).
        refine (conj (ReOk_upd DT AO D Sg b _ Hk Ab Sb Sa (sat_finer _ _ _ _ (proj1 (finer_b_iff _ _) F2) (proj1 Hk a))) _).
        change (teqD DT (sT (supd Sg b (sT Sg a)) a) (sT (supd Sg b (sT Sg a)) b)). cbn [supd sT].
        rewrite dec_same, (dec_diff _ a b _ _ Hab). apply teqD_refl.
      * assert (Fl : scalar_of typ_Float) by sc.
        pose proof (ReOk_upd DT AO D Sg a typ_Float Hk Aa Sa Fl I) as R1.
        assert (Sb' : scalar_of (sT (supd Sg a typ_Float) b)).
        { cbn [supd sT]. rewrite (dec_diff _ b a _ _ (fun C => Hab (eq_sym C))). exact Sb. }
        pose proof (ReOk_upd DT AO D _ b typ_Float (proj2 (proj2 (proj2 R1))) Ab Sb' Fl I) as R2.
        exists (supd (supd Sg a typ_Float) b typ_Float). refine (conj (ReOk_trans _ _ _ _ _ _ R1 R2) _).
        change (teqD DT (sT (supd (supd Sg a typ_Float) b typ_Float) a) (sT (supd (supd Sg a typ_Float) b typ_Float) b)).
        cbn [supd sT]. rewrite dec_same, (dec_diff _ a b _ _ Hab), dec_same. apply teqD_refl.
Qed.

(* The clash leaf: W's field call on two absent fields that the derivation reads as scalars,
   [true] against [1] say, concludes at the re-choice. *)
Lemma clash_leafF : forall (D : denv) Sg AO X1 X2 n f s D' n' V1 V2 ht hr PA G,
  ScalSh X1 -> ScalSh X2 -> DOk D n -> DsrtA D Sg -> KR D DT Sg ->
  atT n X1 -> atT n X2 -> EvT X1 -> EvT X2 ->
  teqD DT (apT Sg X1) V1 -> teqD DT (apT Sg X2) V2 -> scalar_of V1 -> scalar_of V2 ->
  (forall a, a `in` ftv_typ X1 `union` ftv_typ X2 -> a `in` AO) ->
  unify_tD f D X1 X2 n = Some (s, D', n') ->
  SimT E DT Sd Sr ht hr PA G D Sg X1 X2 ->
  exists Sg' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_tD f D X1 X2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2.
Proof.
  intros D Sg AO X1 X2 n f s D' n' V1 V2 ht hr PA G S1 S2 Hd Hs Hk A1 A2 E1 E2 H1 H2 V1s V2s Hao Hev
    (Hs1 & Hs2 & O1 & O2).
  destruct (rechoose_leaf D Sg AO X1 X2 n f s D' n' V1 V2 S1 S2 Hd Hk E1 E2 H1 H2 V1s V2s Hao Hev) as (Sg' & Ro & Heq).
  pose proof (ReOk_DsrtA _ _ _ _ _ Ro Hs) as Hs'.
  destruct (scal_callF D Sg' X1 X2 n S1 S2 Hd Hs' (proj2 (proj2 (proj2 Ro))) A1 A2 E1 E2 Heq)
    as (s0 & D0 & n0 & S3 & St & Pk & X).
  pose proof (stable_unique _ _ _ _ _ _ _ St Hev) as Eq. injection Eq as -> -> ->.
  assert (Hm : forall Y, ScalSh Y -> hsim E ht hr D DT Sd Sr Sg G Y -> hsim E ht hr D DT Sd Sr Sg' G Y).
  { intros Y [Y0|[y ->]] H; [ destruct Y0 as [->|[->|[->|[->| ->]]]] | ]; exact H. }
  destruct (X ht hr PA G (Hm _ S1 Hs1) (Hm _ S2 Hs2) O1 O2) as (ht' & hr' & PA' & Pt).
  exists Sg', S3, ht', hr', PA'. exact (conj Ro (conj St (conj Pk Pt))).
Qed.

End Leaf.
