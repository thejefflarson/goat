(* Completeness of algorithm W, stage 7.8cz: the pieces the row arms use to carry FieldClass
   and conclude [FcStep] (docs/design/phase7-proof-plan.md, 7.8cw slice (1)).

   [FcStepO_comp] composes two steps whose second is stated over the atoms the first step's
   images use; [FcStepO_join] is [FcStepW_join] over such atoms.  [fc_join_arm] packages the
   presence call on two old presence variables with the field call after it, and
   [fc_join_fresh] the same after a rewrite onto a fresh tail, which joins an old presence
   variable with a fresh one.  [fc_tleaf_r], [fc_tleaf_l], [fc_vleaf] and [fc_scal_leaf] are
   the field call's leaves, and [fc_flat_leaf]/[fc_flat_leaf2] the prefixes that only send
   presence atoms to constants.  [fc_rw_rest] and [fc_rw_gen] carry FieldClass to a rewrite's
   rest.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompleteAcE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteFcStep.
Require Import Goat.GoatCompleteFcLeaf.
Require Import Goat.GoatCompleteClash.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteProgress.
Require Import Stdlib.micromega.Lia.

Lemma FcStepO_comp : forall Ot Or Ot1 Or1 PA PA1 C C1 C2 s1 s2 (D1 D2 : denv),
  (forall a, Ot a -> PA a -> presok PA1 (sT s1 a) /\ atOT Ot1 Or1 (sT s1 a)) ->
  (forall x, Ot x -> ~ PA x -> Pos PA1 (sT s1 x) /\ atOT Ot1 Or1 (sT s1 x)) ->
  (forall q, Or q -> PosR PA1 (sR s1 q) /\ atOR Ot1 Or1 (sR s1 q)) ->
  rkres D1 D2 (sR s2) ->
  FcStepO Ot Or PA C s1 D1 C1 -> FcStepO Ot1 Or1 PA1 C1 s2 D2 C2 -> FcStepO Ot Or PA C (scomp s2 s1) D2 C2.
Proof.
  intros Ot Or Ot1 Or1 PA PA1 C C1 C2 s1 s2 D1 D2 Hp Hx Hq Hk W1 W2.
  pose proof (FcT_apO D1 D2 C1 C2 s2 Ot1 Or1 PA1 Hk W2) as [AT AR].
  destruct W1 as (I1 & Q1 & X1). destruct W2 as (I2 & _ & _).
  refine (conj _ (conj _ _)).
  - intros a b Oa Pa Eb. change (apT s2 (sT s1 a) = typ_Var b) in Eb.
    destruct (apT_var_inv s2 _ b Eb) as (a1 & E1 & E2).
    destruct (Hp a Oa Pa) as [Pk At]. rewrite E1 in Pk, At. cbn [presok] in Pk.
    assert (O1 : Ot1 a1) by (apply (proj1 At); cbn [ftv_typ]; clear; fsetdec).
    rewrite <- apT_comp. eapply teqD_trans; [ | exact (I2 a1 b O1 Pk E2) ].
    exact (teqD_ap D1 D2 (sT s2) (sR s2) _ _ Hk (I1 a a1 Oa Pa E1)).
  - intros q Oq. change (FcR D2 C2 (apR s2 (sR s1 q))). destruct (Hq q Oq) as [Pq Aq].
    exact (AR _ Pq Aq (Q1 q Oq)).
  - intros x Ox Px. change (FcT D2 C2 (apT s2 (sT s1 x))). destruct (Hx x Ox Px) as [Pq Aq].
    exact (AT _ Pq Aq (X1 x Ox Px)).
Qed.

Lemma FcStepO_mono : forall (Ot Or Ot' Or' PA : atom -> Prop) C s D' C',
  (forall x, Ot' x -> Ot x) -> (forall q, Or' q -> Or q) ->
  FcStepO Ot Or PA C s D' C' -> FcStepO Ot' Or' PA C s D' C'.
Proof.
  intros Ot Or Ot' Or' PA C s D' C' Ht Hr (I & Q & X).
  exact (conj (fun a b Oa => I a b (Ht a Oa)) (conj (fun q Oq => Q q (Hr q Oq)) (fun x Ox => X x (Ht x Ox)))).
Qed.

Lemma apT_sext : forall s s' T, (forall x, sT s' x = sT s x) -> (forall q, sR s' q = sR s q) -> apT s' T = apT s T.
Proof. intros s s' T Et Er. unfold apT. apply ap_typ_ext; intros; [ apply Et | apply Er ]. Qed.

Lemma apR_sext : forall s s' R, (forall x, sT s' x = sT s x) -> (forall q, sR s' q = sR s q) -> apR s' R = apR s R.
Proof. intros s s' R Et Er. unfold apR. apply (proj2 ap_ext_mut); intros; [ apply Et | apply Er ]. Qed.

Lemma FcStepO_ext : forall Ot Or PA C s s' D' C', (forall x, sT s' x = sT s x) -> (forall q, sR s' q = sR s q) ->
  FcStepO Ot Or PA C s D' C' -> FcStepO Ot Or PA C s' D' C'.
Proof.
  intros Ot Or PA C s s' D' C' Et Er (I & Q & X). refine (conj _ (conj _ _)).
  - intros a b Oa Pa Eb. rewrite Et in Eb. rewrite (apT_sext s s' _ Et Er). exact (I a b Oa Pa Eb).
  - intros q Oq. rewrite Er. exact (Q q Oq).
  - intros x Ox Px. rewrite Et. exact (X x Ox Px).
Qed.

Lemma FcStepW_ext : forall PA n C s s' D' C', (forall x, sT s' x = sT s x) -> (forall q, sR s' q = sR s q) ->
  FcStepW PA n C s D' C' -> FcStepW PA n C s' D' C'.
Proof. intros PA n C s s' D' C' Et Er W. exact (FcStepO_ext _ _ PA C s s' D' C' Et Er W). Qed.

Lemma FcStepO_join : forall (Ot Or PA PA1 : atom -> Prop) C K C2 sp s2 (D2 : denv) p q z,
  JoinAt sp p q z -> PA p -> PA q -> Ot p -> Ot q ->
  (forall a, Ot a -> PA a -> presok PA1 (sT sp a)) -> (forall x, Ot x -> ~ PA x -> Pos PA1 (sT sp x)) ->
  (K = apT sp (C p) \/ K = apT sp (C q)) ->
  teqD D2 (apT s2 (apT sp (C p))) (apT s2 (apT sp (C q))) ->
  FcStepO Ot Or PA1 (joinC sp C z K) s2 D2 C2 -> FcStepO Ot Or PA C (scomp s2 sp) D2 C2.
Proof.
  intros Ot Or PA PA1 C K C2 sp s2 D2 p q z J Pp Pq Op Oq Hpa Hx HK Hm (I2 & Q2 & X2).
  pose proof J as (Hz & Ep & Eq & Ey & Er).
  assert (Oz : Ot z) by (destruct Hz as [->| ->]; assumption).
  assert (Pz : PA1 z) by (pose proof (Hpa p Op Pp) as H; rewrite Ep in H; exact H).
  assert (Kz : joinC sp C z K z = K) by (unfold joinC; destruct (Atom.eq_dec z z); [ reflexivity | contradiction ]).
  refine (conj _ (conj _ _)).
  - intros a b Oa Pa Eb. change (apT s2 (sT sp a) = typ_Var b) in Eb. rewrite <- apT_comp.
    destruct (Atom.eq_dec a p) as [->|Hp]; [ | destruct (Atom.eq_dec a q) as [->|Hq] ].
    + rewrite Ep in Eb. eapply teqD_trans; [ | exact (I2 z b Oz Pz Eb) ]. rewrite Kz.
      destruct HK as [->| ->]; [ apply teqD_refl | exact Hm ].
    + rewrite Eq in Eb. eapply teqD_trans; [ | exact (I2 z b Oz Pz Eb) ]. rewrite Kz.
      destruct HK as [->| ->]; [ exact (teqD_sym _ _ _ Hm) | apply teqD_refl ].
    + rewrite (Ey a Hp Hq) in Eb. pose proof (Hpa a Oa Pa) as H. rewrite (Ey a Hp Hq) in H.
      assert (Ja : joinC sp C z K a = apT sp (C a)).
      { unfold joinC. destruct (Atom.eq_dec a z) as [->|_]; [ destruct Hz; contradiction | reflexivity ]. }
      rewrite <- Ja. exact (I2 a b Oa H Eb).
  - intros r Or'. change (FcR D2 C2 (apR s2 (sR sp r))). rewrite Er. exact (Q2 r Or').
  - intros x Ox Px. change (FcT D2 C2 (apT s2 (sT sp x))).
    assert (Hp : x <> p) by (intros ->; exact (Px Pp)). assert (Hq : x <> q) by (intros ->; exact (Px Pq)).
    pose proof (Hx x Ox Px) as H. rewrite (Ey x Hp Hq) in H |- *. exact (X2 x Ox H).
Qed.

Lemma atOT_old : forall n T, atT n T -> atOT (old n) (old n) T.
Proof. intros n T H. exact H. Qed.

Lemma atOR_old : forall n R, atR n R -> atOR (old n) (old n) R.
Proof. intros n R H. exact H. Qed.

Section Ptw.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

(* What [FcStepO_comp] reads of a packaged step: presence images stay presence atoms, and
   the images are old after the step.  It does not read the step's base. *)
Lemma ptw_facts : forall D Sg n s D1 n1 S2 PA PA1 ht ht1 hr hr1,
  PkgF DT D Sg n s D1 n1 S2 -> Ptw E DT Sd Sr D PA PA1 ht ht1 hr hr1 n Sg s D1 S2 ->
  (forall a, old n a -> PA a -> presok PA1 (sT s a) /\ atOT (old n1) (old n1) (sT s a)) /\
  (forall x, old n x -> ~ PA x -> Pos PA1 (sT s x) /\ atOT (old n1) (old n1) (sT s x)) /\
  (forall q, old n q -> PosR PA1 (sR s q) /\ atOR (old n1) (old n1) (sR s q)).
Proof.
  intros D Sg n s D1 n1 S2 PA PA1 ht ht1 hr hr1 K1 (Px & Pq & Pp).
  destruct (PkgF_PkgD DT _ _ _ _ _ _ _ K1) as (_ & _ & _ & _ & Ax & Aq & _).
  refine (conj _ (conj _ _)).
  - intros a Oa Pa. exact (conj (proj2 (Pp a Oa Pa)) (proj1 (proj2 (Ax a Oa)))).
  - intros x Ox Px'. exact (conj (proj2 (Px x Ox Px')) (proj1 (proj2 (Ax x Ox)))).
  - intros q Oq. exact (conj (proj2 (Pq q Oq)) (proj1 (proj2 (Aq q Oq)))).
Qed.

(* Two calls in sequence; the second's base may be a re-choice of the first's extension. *)
Lemma FcStepW_seq : forall D Sg n s1 D1 n1 S2 S2' s2 D2 n2 S3 PA PA1 ht ht1 hr hr1 C C1 C2,
  PkgF DT D Sg n s1 D1 n1 S2 -> Ptw E DT Sd Sr D PA PA1 ht ht1 hr hr1 n Sg s1 D1 S2 ->
  PkgF DT D1 S2' n1 s2 D2 n2 S3 ->
  FcStepW PA n C s1 D1 C1 -> FcStepW PA1 n1 C1 s2 D2 C2 -> FcStepW PA n C (scomp s2 s1) D2 C2.
Proof.
  intros D Sg n s1 D1 n1 S2 S2' s2 D2 n2 S3 PA PA1 ht ht1 hr hr1 C C1 C2 K1 Pt K2 W1 W2.
  destruct (ptw_facts D Sg n s1 D1 n1 S2 PA PA1 ht ht1 hr hr1 K1 Pt) as (Hp & Hx & Hq).
  destruct K2 as ((_ & _ & Rk & _) & _).
  exact (FcStepO_comp _ _ _ _ PA PA1 C C1 C2 s1 s2 D1 D2 Hp Hx Hq Rk W1 W2).
Qed.

End Ptw.

Lemma FcLeaf_flat : forall PA C s (D : denv),
  (forall y, sT s y = typ_Var y \/ sT s y = typ_Unit \/ sT s y = typ_Bool) -> (forall q, sR s q = row_Var q) ->
  FcLeaf PA C s D.
Proof.
  intros PA C s D Hy Hq. refine (conj _ (conj _ _)).
  - intros y b _ Eb. destruct (Hy y) as [E|[E|E]]; rewrite E in Eb; [ injection Eb as <-; reflexivity | discriminate Eb | discriminate Eb ].
  - intros q. rewrite Hq. exact I.
  - intros x _. destruct (Hy x) as [E|[E|E]]; rewrite E; exact I.
Qed.

Lemma FcLeaf_sid : forall PA C (D : denv), FcLeaf PA C sid D.
Proof. intros PA C D. apply FcLeaf_flat; [ intros y; left; reflexivity | intros q; reflexivity ]. Qed.

(* FieldClass after a leaf, in normal form at the leaf's environment. *)
Lemma FcLeaf_ap : forall PA C s (D D' : denv), FcLeaf PA C s D' -> rkres D D' (sR s) ->
  (forall T, Pos PA T -> FcT D C T -> FcT D' (fun b => apT s (C b)) (nfT D' (apT s T))) /\
  (forall R, PosR PA R -> FcR D C R -> FcR D' (fun b => apT s (C b)) (nfR D' (apR s R))).
Proof.
  intros PA C s D D' (Lp & Lq & Lx) Hk.
  pose proof (fc_img D D' C s PA (fun _ => True) (fun _ => True) Hk
                (fun y b _ => Lp y b) (fun x _ => Lx x) (fun q _ => Lq q)) as [FT FR].
  split; [ intros T O F | intros R O F ];
    [ apply (proj1 (FcT_nf D' _)), FT | apply (proj2 (FcT_nf D' _)), FR ]; try assumption;
    first [ exact (proj1 atO_all _) | exact (proj2 atO_all _) ].
Qed.

Lemma FcT_ScalSh : forall (D : denv) C X, ScalSh X -> FcT D C X.
Proof. intros D C X [S|(a & ->)]; [ destruct S as [->|[->|[->|[->| ->]]]] | ]; exact I. Qed.

(* The type-variable leaves: a variable against a type, either side. *)
Lemma fc_tleaf_r : forall f D X b n s D' n' C PA,
  unify_tD f D X (typ_Var b) n = Some (s, D', n') -> DOk D n -> EvT X -> EvT (typ_Var b) -> old n b ->
  pf X -> Pos PA X -> Pos PA (typ_Var b) -> FcT D C X -> FcLeaf PA C s D'.
Proof.
  intros [|f] D X b n s D' n' C PA H Hd EX Eb Ob HX OX Pb FX; [ discriminate H | ].
  destruct X; cbn [unify_tD] in H; try (exact (fc_bind_propD D b _ n s D' n' C PA H Hd Eb EX Ob Pb HX OX FX)).
  destruct (Atom.eq_dec a b) as [_|_]; [ injection H as <- <- _; apply FcLeaf_sid | ].
  destruct (finer_b (D b) (D a)); [ injection H as <- <- _; exact (proj1 (fc_vv PA C a b _ OX Pb)) | ].
  destruct (finer_b (D a) (D b)); [ injection H as <- <- _; exact (proj1 (fc_vv PA C b a _ Pb OX)) | ].
  injection H as <- <- _. exact (proj2 (fc_vv PA C a b _ OX Pb)).
Qed.

Lemma fc_tleaf_l : forall f D a X n s D' n' C PA,
  unify_tD f D (typ_Var a) X n = Some (s, D', n') -> DOk D n -> EvT (typ_Var a) -> EvT X -> old n a ->
  pf X -> Pos PA (typ_Var a) -> Pos PA X -> FcT D C X -> FcLeaf PA C s D'.
Proof.
  intros [|f] D a X n s D' n' C PA H Hd Ea EX Oa HX Pa OX FX; [ discriminate H | ].
  destruct X; cbn [unify_tD] in H; try (exact (fc_bind_propD D a _ n s D' n' C PA H Hd Ea EX Oa Pa HX OX FX)).
  rename a0 into b.
  destruct (Atom.eq_dec a b) as [_|_]; [ injection H as <- <- _; apply FcLeaf_sid | ].
  destruct (finer_b (D b) (D a)); [ injection H as <- <- _; exact (proj1 (fc_vv PA C a b _ Pa OX)) | ].
  destruct (finer_b (D a) (D b)); [ injection H as <- <- _; exact (proj1 (fc_vv PA C b a _ OX Pa)) | ].
  injection H as <- <- _. exact (proj2 (fc_vv PA C a b _ Pa OX)).
Qed.

(* The presence call on two old presence variables, then whatever follows it: the field
   call's inputs have FieldClass at the joined class map, and once the steps after the
   presence call make the two fields equal, the whole has [FcStepW] at the original map. *)
Lemma fc_join_arm : forall (Dz : denv) C Sg PA PA1 n sp p q z T T',
  JoinAt sp p q z -> PA p -> PA q -> old n p -> old n q ->
  (forall a, old n a -> PA a -> presok PA1 (sT sp a)) -> (forall x, old n x -> ~ PA x -> Pos PA1 (sT sp x)) ->
  pf T -> psA Sg T -> ldT Dz Sg T -> Pos PA T -> FcT Dz C T -> teqD Dz T (C p) ->
  pf T' -> psA Sg T' -> ldT Dz Sg T' -> Pos PA T' -> FcT Dz C T' -> teqD Dz T' (C q) ->
  exists K, FcT Dz (joinC sp C z K) (nfT Dz (apT sp T)) /\ FcT Dz (joinC sp C z K) (nfT Dz (apT sp T')) /\
    forall s2 (D2 : denv) C2, rkres Dz D2 (sR s2) ->
      teqD D2 (apT s2 (nfT Dz (apT sp T))) (apT s2 (nfT Dz (apT sp T'))) ->
      FcStepW PA1 n (joinC sp C z K) s2 D2 C2 -> FcStepW PA n C (scomp s2 sp) D2 C2.
Proof.
  intros Dz C Sg PA PA1 n sp p q z T T' J Pp Pq Op Oq Hpa Hx HT ST LT OT FT CT HT' ST' LT' OT' FT' CT'.
  destruct (fc_join Dz C Sg PA sp p q z T T' J Pp Pq HT ST LT OT FT CT HT' ST' LT' OT' FT' CT') as (K & HK & F1 & F2).
  exists K. refine (conj F1 (conj F2 _)). intros s2 D2 C2 Rk Hm W.
  exact (FcStepO_join (old n) (old n) PA PA1 C K C2 sp s2 D2 p q z J Pp Pq Op Oq Hpa Hx HK
           (fc_join_meet Dz D2 C sp s2 p q z T T' J Rk CT CT' Hm) W).
Qed.

Lemma Pos_tok_old : forall PA n,
  (forall T, Pos PA T -> atT n T -> tok (fun x => ~ PA x /\ old n x) (fun q => True /\ old n q) (fun p => PA p /\ old n p) T).
Proof. intros PA n T O A. exact (proj1 (tok_at n _ _ _) T O A). Qed.

(* The rewrite onto a fresh tail [r := {l^e: a | r'}], then the presence call joining the
   front's presence [p] with [e], then whatever follows.  [e]'s class is [a] after the
   rewrite; the join takes the class of [p] or of [e] as [fc_join] picks. *)
Lemma fc_join_fresh : forall (D D0 : denv) C Sg PA PA1 n n1 l r e a r' sp p z T,
  let s0 := sbR r (row_Maybe l (typ_Var e) (typ_Var a) (row_Var r')) in
  ~ old n e -> ~ old n a -> e <> a -> old n1 e -> old n1 a -> old n1 r' -> (forall y, old n y -> old n1 y) ->
  JoinAt sp p e z -> PA p -> old n p -> rkres D D0 (sR s0) ->
  (forall b, old n b -> PA b -> presok PA1 (sT sp b)) -> (forall x, old n x -> ~ PA x -> Pos PA1 (sT sp x)) ->
  presok PA1 (sT sp e) -> Pos PA1 (sT sp a) ->
  atT n T -> Pos PA T -> FcT D C T -> teqD D T (C p) ->
  pf (apT s0 T) -> psA Sg (apT s0 T) -> ldT D0 Sg (apT s0 T) -> psA Sg (typ_Var a) -> ldT D0 Sg (typ_Var a) ->
  exists C1 K, FcT D0 (joinC sp C1 z K) (nfT D0 (apT sp (apT s0 T))) /\
    FcT D0 (joinC sp C1 z K) (nfT D0 (apT sp (typ_Var a))) /\
    forall s2 (D2 : denv) C2, rkres D0 D2 (sR s2) ->
      teqD D2 (apT s2 (nfT D0 (apT sp (apT s0 T)))) (apT s2 (nfT D0 (apT sp (typ_Var a)))) ->
      FcStepW PA1 n1 (joinC sp C1 z K) s2 D2 C2 -> FcStepW PA n C (scomp s2 (scomp sp s0)) D2 C2.
Proof.
  intros D D0 C Sg PA PA1 n n1 l r e a r' sp p z T s0 Ne Na Nea O1e O1a O1r Oup J Pp Op Rk Hpa Hx Hpe Hpa' AT OT FT CT
    HT ST LT SA LA.
  set (X := row_Maybe l (typ_Var e) (typ_Var a) (row_Var r')) in *.
  set (C1 := fun b => if Atom.eq_dec b e then typ_Var a else apT s0 (C b)).
  set (PA0 := fun y => (PA y /\ old n y) \/ y = e).
  set (Ot1 := fun y => old n y \/ y = e \/ y = a). set (Or1 := fun q => old n q \/ q = r').
  assert (Hne : forall y, old n y -> y <> e) by (intros y Oy ->; exact (Ne Oy)).
  assert (C1o : forall y, old n y -> C1 y = apT s0 (C y)).
  { intros y Oy. unfold C1. destruct (Atom.eq_dec y e) as [E0|_]; [ exfalso; exact (Hne y Oy E0) | reflexivity ]. }
  assert (C1e : C1 e = typ_Var a) by (unfold C1; destruct (Atom.eq_dec e e); [ reflexivity | contradiction ]).
  assert (S0r : forall q, sR s0 q = if Atom.eq_dec q r then X else row_Var q) by reflexivity.
  assert (W0 : FcStepW PA n C s0 D0 C1).
  { refine (conj _ (conj _ _)).
    - intros y b Oy _ Eb. change (typ_Var y = typ_Var b) in Eb. injection Eb as <-. rewrite (C1o y Oy). apply teqD_refl.
    - intros q _. rewrite S0r. destruct (Atom.eq_dec q r); [ | exact I ]. refine (conj _ (conj I I)).
      intros b Eb. injection Eb as <-. rewrite C1e. apply teqD_refl.
    - intros x _ _. exact I. }
  assert (Pa0 : ~ PA0 a).
  { unfold PA0. intros [(_ & C0)|C0]; [ exact (Na C0) | exact (Nea (eq_sym C0)) ]. }
  assert (OT0 : Pos PA0 (apT s0 T)).
  { unfold Pos. refine (proj1 (tok_ap _ _ _ (fun x => ~ PA0 x) (fun _ => True) PA0 s0 _ _ _) T (Pos_tok_old PA n T OT AT)).
    - intros x (Px & Ox). change (~ PA0 x). unfold PA0. intros [(C0 & _)|C0]; [ exact (Px C0) | exact (Hne x Ox C0) ].
    - intros q _. rewrite S0r. destruct (Atom.eq_dec q r); [ | exact I ].
      refine (conj (or_intror eq_refl) (conj Pa0 I)).
    - intros b (Pb & Ob). change (PA0 b). left. exact (conj Pb Ob). }
  assert (FT0 : FcT D0 C1 (apT s0 T)) by exact (proj1 (FcT_ap D D0 C C1 s0 PA n Rk W0) T OT AT FT).
  assert (CT0 : teqD D0 (apT s0 T) (C1 p)).
  { rewrite (C1o p Op). exact (teqD_ap D D0 (sT s0) (sR s0) _ _ Rk CT). }
  assert (CTa : teqD D0 (typ_Var a) (C1 e)) by (rewrite C1e; apply teqD_refl).
  assert (Pp0 : PA0 p) by (left; exact (conj Pp Op)). assert (Pe0 : PA0 e) by (right; reflexivity).
  destruct (fc_join D0 C1 Sg PA0 sp p e z (apT s0 T) (typ_Var a) J Pp0 Pe0 HT ST LT OT0 FT0 CT0
              I SA LA Pa0 I CTa) as (K & HK & F1 & F2).
  exists C1, K. refine (conj F1 (conj F2 _)). intros s2 D2 C2 Rk2 Hm W.
  pose proof J as (_ & _ & _ & Ey & Er).
  assert (Wj : FcStepO Ot1 Or1 PA0 C1 (scomp s2 sp) D2 C2).
  { refine (FcStepO_join Ot1 Or1 PA0 PA1 C1 K C2 sp s2 D2 p e z J Pp0 Pe0 (or_introl Op) (or_intror (or_introl eq_refl))
              _ _ HK (fc_join_meet D0 D2 C1 sp s2 p e z _ _ J Rk2 CT0 CTa Hm) _).
    - intros b [Ob|[->| ->]] Pb; [ | exact Hpe | exfalso; exact (Pa0 Pb) ].
      destruct Pb as [(Pb & _)| ->]; [ exact (Hpa b Ob Pb) | exact Hpe ].
    - intros x [Ox|[->| ->]] Px; [ | exfalso; exact (Px Pe0) | exact Hpa' ].
      apply Hx; [ exact Ox | ]. intros C0. apply Px. left. exact (conj C0 Ox).
    - refine (FcStepO_mono (old n1) (old n1) Ot1 Or1 PA1 _ s2 D2 C2 _ _ W).
      + intros y [Oy|[->| ->]]; [ exact (Oup y Oy) | exact O1e | exact O1a ].
      + intros q [Oq| ->]; [ exact (Oup q Oq) | exact O1r ]. }
  assert (Rk' : rkres D0 D2 (sR (scomp s2 sp))).
  { intros q. change (rkok D2 (drk D0 q) (apR s2 (sR sp q))). rewrite Er. exact (Rk2 q). }
  assert (Wc : FcStepO (old n) (old n) PA C (scomp (scomp s2 sp) s0) D2 C2).
  { refine (FcStepO_comp (old n) (old n) Ot1 Or1 PA PA0 C C1 C2 s0 (scomp s2 sp) D0 D2 _ _ _ Rk' W0 Wj).
    - intros b Ob Pb. split; [ left; exact (conj Pb Ob) | ].
      split; intros y Hy; cbn in Hy; [ left; assert (y = b) as -> by fsetdec; exact Ob | fsetdec ].
    - intros x Ox Px. split.
      + change (~ PA0 x). intros [(C0 & _)|C0]; [ exact (Px C0) | exact (Hne x Ox C0) ].
      + split; intros y Hy; cbn in Hy; [ left; assert (y = x) as -> by fsetdec; exact Ox | fsetdec ].
    - intros q Oq. rewrite S0r. destruct (Atom.eq_dec q r).
      + refine (conj (conj Pe0 (conj Pa0 I)) _). split; intros y Hy; cbn in Hy.
        * right. destruct (Atom.eq_dec y e) as [E0|Hye]; [ left; exact E0 | right; clear -Hy Hye; fsetdec ].
        * right. clear -Hy. fsetdec.
      + refine (conj I _). split; intros y Hy; cbn in Hy; [ fsetdec | left; assert (y = q) as -> by fsetdec; exact Oq ]. }
  refine (FcStepO_ext _ _ PA C _ _ D2 C2 _ _ Wc); intros y;
    [ change (apT s2 (apT sp (sT s0 y)) = apT (scomp s2 sp) (sT s0 y))
    | change (apR s2 (apR sp (sR s0 y)) = apR (scomp s2 sp) (sR s0 y)) ];
    [ rewrite apT_comp | rewrite apR_comp ]; reflexivity.
Qed.

(* A rewrite that finds its label removes one entry, which keeps FieldClass of the rest. *)
Lemma fc_rw_rest : forall De C l av D R n P' T' R' D0 n1,
  rewrite_row l av D R n = Some (P', T', R', sid, D0, n1) -> raw l R <> nil -> FcR De C R -> FcR De C R'.
Proof.
  intros De C l av D R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros n P' T' R' D0 n1 Er Hr HF;
    cbn [rewrite_row raw] in Er, Hr.
  - exfalso; exact (Hr eq_refl).
  - exfalso; exact (Hr eq_refl).
  - destruct (Nat.eqb l l'); [ injection Er as _ _ <- _ _; exact (proj2 HF) | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ _ <- Es _ _. subst s1. rewrite apT_id.
    exact (conj (proj1 HF) (IH _ _ _ _ _ _ E1 Hr (proj2 HF))).
  - destruct (Nat.eqb l l'); [ injection Er as _ _ <- _ _; exact (proj2 (proj2 HF)) | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ _ <- Es _ _. subst s1. rewrite !apT_id.
    exact (conj (proj1 HF) (conj (proj1 (proj2 HF)) (IH _ _ _ _ _ _ E1 Hr (proj2 (proj2 HF))))).
Qed.

(* The leaf between two scalars or variables. *)
Lemma fc_scal_leaf : forall f D X Y n s D' n' C PA, ScalSh X -> ScalSh Y ->
  unify_tD f D X Y n = Some (s, D', n') -> DOk D n -> EvT X -> EvT Y -> atT n X -> atT n Y ->
  Pos PA X -> Pos PA Y -> FcLeaf PA C s D'.
Proof.
  intros f D X Y n s D' n' C PA SX SY H Hd EX EY AX AY OX OY.
  destruct SX as [SX|(a & ->)].
  - destruct SY as [SY|(b & ->)].
    + destruct f as [|f]; [ discriminate H | ].
      destruct SX as [->|[->|[->|[->| ->]]]]; destruct SY as [->|[->|[->|[->| ->]]]]; cbn [unify_tD] in H;
        try discriminate H; injection H as <- <- _; apply FcLeaf_sid.
    + refine (fc_tleaf_r f D X b n s D' n' C PA H Hd EX EY _ _ OX OY (FcT_ScalSh D C X (or_introl SX))).
      * apply (proj1 AY). cbn. clear. fsetdec.
      * destruct SX as [->|[->|[->|[->| ->]]]]; exact I.
  - refine (fc_tleaf_l f D a Y n s D' n' C PA H Hd EX EY _ _ OX OY (FcT_ScalSh D C Y SY)).
    + apply (proj1 AX). cbn. clear. fsetdec.
    + destruct SY as [S0|(b & ->)]; [ destruct S0 as [->|[->|[->|[->| ->]]]] | ]; exact I.
Qed.

(* The presence call on two presence variables that it makes equal joins them. *)
Lemma pshape_join : forall p q sp z, PShape (typ_Var p) (typ_Var q) sp -> sT sp p = sT sp q ->
  sT sp q = typ_Var z -> JoinAt sp p q z.
Proof.
  intros p q sp z (Hr & Hy & _) Epq Ez.
  assert (Hfix : forall y, y <> p -> y <> q -> sT sp y = typ_Var y).
  { intros y Hp Hq. destruct (Hy y) as [E0|[[Hi|Hi] _]]; [ exact E0 | | ];
      injection Hi as Hi; subst; contradiction. }
  refine (conj _ (conj (eq_trans Epq Ez) (conj Ez (conj Hfix Hr)))).
  destruct (Hy q) as [E0|[_ [(z' & [Hi|Hi] & E0)|(E0 & [Hu|Hu])]]]; try discriminate Hu;
    rewrite Ez in E0; injection E0 as E0; subst; try injection Hi as Hi; subst; auto.
Qed.

Lemma teqD_mono : forall (D D' : denv) X Y, rkres D D' idr -> teqD D X Y -> teqD D' X Y.
Proof.
  intros D D' X Y Hk H. pose proof (teqD_ap D D' idt idr X Y Hk H) as H'.
  change (teqD D' (apT sid X) (apT sid Y)) in H'. rewrite !apT_id in H'. exact H'.
Qed.

Lemma rkres_comp : forall (D1 D2 D3 : denv) s1 s2, rkres D1 D2 (sR s1) -> kres D2 D3 (sT s2) ->
  rkres D2 D3 (sR s2) -> rkres D1 D3 (sR (scomp s2 s1)).
Proof.
  intros D1 D2 D3 s1 s2 H1 K2 H2 r. change (rkok D3 (drk D1 r) (apR s2 (sR s1 r))).
  exact (rkok_ap D2 D3 (sT s2) (sR s2) _ _ K2 H2 (H1 r)).
Qed.

(* The found field of a rewrite has FieldClass when the row does. *)
Lemma fc_found_T : forall De C l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> raw l R <> nil -> FcR De C R -> FcT De C T'.
Proof.
  intros De C l av D R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros n P' T' R' s0 D0 n1 Er Hr HF;
    cbn [rewrite_row raw] in Er, Hr.
  - exfalso; exact (Hr eq_refl).
  - exfalso; exact (Hr eq_refl).
  - destruct (Nat.eqb l l'); [ injection Er as _ <- _ _ _ _; exact (proj1 HF) | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ <- _ _ _ _. exact (IH _ _ _ _ _ _ _ E1 Hr (proj2 HF)).
  - destruct (Nat.eqb l l'); [ injection Er as _ <- _ _ _ _; exact (proj1 (proj2 HF)) | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ <- _ _ _ _. exact (IH _ _ _ _ _ _ _ E1 Hr (proj2 (proj2 HF))).
Qed.

(* The presence call between [Unit] or presence variables: it joins two variables, or it
   sends the variables to [Unit] and fixes every other atom. *)
Lemma pshape_cases : forall (D : denv) P P' sp, PShape P P' sp ->
  (P = typ_Unit \/ exists p, P = typ_Var p) -> (P' = typ_Unit \/ exists q, P' = typ_Var q) ->
  teqD D (apT sp P) (apT sp P') ->
  (exists p q z, P = typ_Var p /\ P' = typ_Var q /\ JoinAt sp p q z) \/
  ((forall y, sT sp y = typ_Var y \/ sT sp y = typ_Unit) /\
   (forall y, InP P P' y -> sT sp y = typ_Unit) /\ (forall q, sR sp q = row_Var q)).
Proof.
  intros D P P' sp Sh HP HP' Ht. pose proof Sh as (Hr & Hy & Hu).
  destruct HP as [->|(p & ->)]; destruct HP' as [->|(q & ->)].
  - right. refine (conj _ (conj _ Hr)).
    + intros y. destruct (Hy y) as [E0|[[Hi|Hi] _]]; [ left; exact E0 | discriminate Hi | discriminate Hi ].
    + intros y [Hi|Hi]; discriminate Hi.
  - right. refine (conj _ (conj (fun y Hi => Hu y Hi (or_introl eq_refl)) Hr)).
    intros y. destruct (Hy y) as [E0|[[Hi|Hi] [(z & [Hz|Hz] & E0)|(E0 & _)]]]; try discriminate Hi; try discriminate Hz;
      [ left; exact E0 | | right; exact E0 ].
    injection Hi as Hi. injection Hz as Hz. subst. left. exact E0.
  - right. refine (conj _ (conj (fun y Hi => Hu y Hi (or_intror eq_refl)) Hr)).
    intros y. destruct (Hy y) as [E0|[[Hi|Hi] [(z & [Hz|Hz] & E0)|(E0 & _)]]]; try discriminate Hi; try discriminate Hz;
      [ left; exact E0 | | right; exact E0 ].
    injection Hi as Hi. injection Hz as Hz. subst. left. exact E0.
  - left.
    assert (Vw : forall y, (y = p \/ y = q) -> exists w, sT sp y = typ_Var w).
    { intros y Hy0. destruct (Hy y) as [E0|[_ [(z & _ & E0)|(_ & [Hz|Hz])]]];
        [ eexists; exact E0 | eexists; exact E0 | discriminate Hz | discriminate Hz ]. }
    destruct (Vw p (or_introl eq_refl)) as (w & Ew). destruct (Vw q (or_intror eq_refl)) as (w' & Ew').
    change (teqD D (sT sp p) (sT sp q)) in Ht. rewrite Ew, Ew' in Ht.
    pose proof (teqD_Var_inv _ _ _ Ht) as Eq.
    exists p, q, w'. refine (conj eq_refl (conj eq_refl _)).
    apply (pshape_join p q sp w' Sh); [ rewrite Ew, Ew'; exact (eq_sym Eq) | exact Ew' ].
Qed.

(* The rewrite (none, or onto a tail whose fresh presence the presence call sends to [Unit])
   followed by a presence call that sends its variables to [Unit] is a leaf. *)
Lemma fc_flat_leaf : forall PA C sp s0 (D : denv),
  (forall y, sT sp y = typ_Var y \/ sT sp y = typ_Unit) -> (forall q, sR sp q = row_Var q) ->
  (forall y, sT s0 y = typ_Var y) ->
  (forall q, sR s0 q = row_Var q \/
     exists l e a r', sR s0 q = row_Maybe l (typ_Var e) (typ_Var a) (row_Var r') /\ sT sp e = typ_Unit) ->
  FcLeaf PA C (scomp sp s0) D.
Proof.
  intros PA C sp s0 D Hy Hr H0 Hq.
  assert (Ey : forall y, sT (scomp sp s0) y = sT sp y).
  { intros y. change (apT sp (sT s0 y) = sT sp y). rewrite (H0 y). reflexivity. }
  refine (conj _ (conj _ _)).
  - intros y b _ Eb. rewrite Ey in Eb. destruct (Hy y) as [E1|E1]; rewrite E1 in Eb;
      [ injection Eb as <-; reflexivity | discriminate Eb ].
  - intros q. change (FcR D (fun b => apT (scomp sp s0) (C b)) (apR sp (sR s0 q))).
    destruct (Hq q) as [E1|(l & e & a & r' & E1 & He)]; rewrite E1.
    + change (FcR D (fun b => apT (scomp sp s0) (C b)) (sR sp q)). rewrite Hr. exact I.
    + rewrite apR_Maybe. change (apT sp (typ_Var e)) with (sT sp e). rewrite He.
      change (apR sp (row_Var r')) with (sR sp r'). rewrite Hr. cbn [FcR].
      split; [ intros b Eb; discriminate Eb | split; [ | exact I ] ].
      change (apT sp (typ_Var a)) with (sT sp a). destruct (Hy a) as [E2|E2]; rewrite E2; exact I.
  - intros x _. rewrite Ey. destruct (Hy x) as [E1|E1]; rewrite E1; exact I.
Qed.

Lemma fc_head : forall De C R l P T R', row_head R = Some (l, P, T, R') -> FcR De C R ->
  (forall a, P = typ_Var a -> teqD De T (C a)) /\ FcT De C T /\ FcR De C R'.
Proof.
  intros De C R l P T R' Hh HF.
  destruct (row_head_facts _ _ _ _ _ Hh) as (_ & _ & _ & _ & _ & _ & _ & [(-> & ->)| ->]).
  - split; [ intros a Ea; discriminate Ea | exact HF ].
  - exact HF.
Qed.

(* The field call against a variable, after the normal form. *)
Lemma fc_vleaf : forall f D X b n s D' n' C PA,
  unify_tD f D (nfT D X) (nfT D (typ_Var b)) n = Some (s, D', n') -> DOk D n -> EvT X -> EvT (typ_Var b) ->
  old n b -> pf X -> Pos PA X -> ~ PA b -> FcT D C (nfT D X) -> FcLeaf PA C s D'.
Proof.
  intros f D X b n s D' n' C PA H Hd EX Eb Ob HX OX Pb FX. cbn [nfT] in H.
  exact (fc_tleaf_r f D (nfT D X) b n s D' n' C PA H Hd (EvT_nfT _ _ EX) Eb Ob (proj1 (pf_nf D) X HX)
           (Pos_nfT PA D X OX) Pb FX).
Qed.

Lemma FcT_nf_triv : forall (D : denv) C X, (exists a, X = typ_Var a) \/ X = typ_Unit -> FcT D C (nfT D X).
Proof. intros D C X [(a & ->)| ->]; exact I. Qed.

(* A rewrite's rest, read through any later step [s], keeps FieldClass of the row it rewrote,
   read through the rewrite's own step and then [s]. *)
Lemma fc_rw_gen : forall De C l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> forall s,
  FcR De C (apR s (apR s0 R)) -> FcR De C (apR s R').
Proof.
  intros De C l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 E s HA; cbn [rewrite_row] in E.
  - injection E as <- <- <- <- _ _. exact I.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk D r) l); injection E as <- <- <- <- _ _;
      rewrite apR_sbR_self, apR_Maybe in HA; exact (proj2 (proj2 HA)).
  - destruct (Nat.eqb l l') eqn:Ell.
    + injection E as <- <- <- <- _ _. rewrite apR_id, apR_Ext in HA. exact (proj2 HA).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- _ _. rewrite apR_Ext, apR_Ext in HA. destruct HA as [HT HR].
      rewrite apR_Ext. exact (conj HT (IH _ _ _ _ _ _ _ E1 s HR)).
  - destruct (Nat.eqb l l') eqn:Ell.
    + injection E as <- <- <- <- _ _. rewrite apR_id, apR_Maybe in HA. exact (proj2 (proj2 HA)).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- _ _. rewrite apR_Maybe, apR_Maybe in HA. destruct HA as (HP & HT & HR).
      rewrite apR_Maybe. exact (conj HP (conj HT (IH _ _ _ _ _ _ _ E1 s HR))).
Qed.

(* A rewrite that does not find the label draws a fresh atom. *)
Lemma rewrite_row_raw_nil : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> raw l R = nil -> n < n1.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 Er Hr; cbn [rewrite_row] in Er; cbn [raw] in Hr.
  - injection Er as _ _ _ _ _ <-. lia.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate Er | ].
    destruct (rk_lacks (drk D r) l); injection Er as _ _ _ _ _ <-; lia.
  - destruct (Nat.eqb l l'); [ discriminate Hr | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ _ _ _ _ <-. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr).
  - destruct (Nat.eqb l l'); [ discriminate Hr | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ _ _ _ _ <-. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr).
Qed.

(* [fc_flat_leaf] for a presence call that may also send its variables to [Bool], after a
   rewrite whose fresh entry's presence the call reads as a constant. *)
Lemma fc_flat_leaf2 : forall PA C sp s0 (D : denv),
  (forall y, sT sp y = typ_Var y \/ sT sp y = typ_Unit \/ sT sp y = typ_Bool) -> (forall q, sR sp q = row_Var q) ->
  (forall y, sT s0 y = typ_Var y) ->
  (forall q, sR s0 q = row_Var q \/
     exists l P a r', sR s0 q = row_Maybe l P (typ_Var a) (row_Var r') /\ (apT sp P = typ_Unit \/ apT sp P = typ_Bool)) ->
  FcLeaf PA C (scomp sp s0) D.
Proof.
  intros PA C sp s0 D Hy Hr H0 Hq.
  assert (Ey : forall y, sT (scomp sp s0) y = sT sp y).
  { intros y. change (apT sp (sT s0 y) = sT sp y). rewrite (H0 y). reflexivity. }
  refine (conj _ (conj _ _)).
  - intros y b _ Eb. rewrite Ey in Eb. destruct (Hy y) as [E1|[E1|E1]]; rewrite E1 in Eb;
      [ injection Eb as <-; reflexivity | discriminate Eb | discriminate Eb ].
  - intros q. change (FcR D (fun b => apT (scomp sp s0) (C b)) (apR sp (sR s0 q))).
    destruct (Hq q) as [E1|(l & P & a & r' & E1 & He)]; rewrite E1.
    + change (FcR D (fun b => apT (scomp sp s0) (C b)) (sR sp q)). rewrite Hr. exact I.
    + rewrite apR_Maybe. change (apR sp (row_Var r')) with (sR sp r'). rewrite Hr. cbn [FcR].
      split; [ intros b Eb; destruct He as [He|He]; rewrite He in Eb; discriminate Eb | split; [ | exact I ] ].
      change (apT sp (typ_Var a)) with (sT sp a). destruct (Hy a) as [E2|[E2|E2]]; rewrite E2; exact I.
  - intros x _. rewrite Ey. destruct (Hy x) as [E1|[E1|E1]]; rewrite E1; exact I.
Qed.
