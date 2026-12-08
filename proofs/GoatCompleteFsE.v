(* Completeness of algorithm W, stage 7.8ca: the field-succeeds arm
   (docs/design/phase7-proof-plan.md).

   In the found case both entries are read absent, so the field call is not bounded by
   [rsz]; it must count strictly fewer atoms than its caller.  When the presence call binds
   one presence atom to the other, it does not rename the rows' atoms injectively
   ([sbT_not_RenInj]), and [nuT_prog_lt] turns that into the strict bound.

   [fs_agreeF] is the found case when the derivation already reads the two fields alike:
   the field call and the rest call are induction calls at the current substitution.  The
   rest call is below the triple by its atoms, or, when the atoms stay as many, because
   the presence and field calls only rename the rows' atoms ([nuR_prog_ren]), which keeps
   their lengths ([rlen_apR_ren]) while the two found entries leave the rows.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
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
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatCompleteMeasure.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteArmAD.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteRwF.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteArm2E.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatLoopsLeaf.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteProgress.
Require Import Goat.GoatCompleteAcE.
Require Import Stdlib.micromega.Lia.

Lemma nuT_prog_lt : forall n n' s Y1 Y2 X1 X2,
  Prog n n' s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2) ->
  ~ RenInj s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2) ->
  ftv_typ X1 `union` ftv_typ X2 [<=] ftv_row Y1 `union` ftv_row Y2 ->
  frv_typ X1 `union` frv_typ X2 [<=] frv_row Y1 `union` frv_row Y2 ->
  nuT (apT s X1) (apT s X2) < nuR Y1 Y2.
Proof.
  intros n n' s Y1 Y2 X1 X2 [B [C1 C2]] Hn H1 H2.
  destruct (Base_apT _ _ _ _ _ X1 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P1 & Q1).
  destruct (Base_apT _ _ _ _ _ X2 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P2 & Q2).
  assert (K : nuT (apT s X1) (apT s X2) <=
              nu (imgT s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))
                 (imgR s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))).
  { apply nu_sub; intros y Hy; [ clear -Hy P1 P2 | clear -Hy Q1 Q2 ]; fsetdec. }
  assert (Lt : nu (imgT s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))
                 (imgR s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2)) <> nuR Y1 Y2).
  { intros E. exact (Hn (C2 E)). }
  unfold nuR in *. lia.
Qed.

Lemma sbT_not_RenInj : forall p q A Q, p <> q -> p `in` A -> q `in` A -> ~ RenInj (sbT p (typ_Var q)) A Q.
Proof.
  intros p q A Q Hne Hp Hq (_ & _ & I & _). apply Hne. apply (I p q Hp Hq).
  cbn [sT sbT]. destruct (Atom.eq_dec p p) as [_|C]; [ | contradiction ].
  destruct (Atom.eq_dec q p) as [E|_]; [ symmetry in E; contradiction | reflexivity ].
Qed.

Lemma not_RenInj_eq : forall s p q A Q, p <> q -> p `in` A -> q `in` A -> sT s p = sT s q -> ~ RenInj s A Q.
Proof. intros s p q A Q Hne Hp Hq E (_ & _ & I & _). exact (Hne (I p q Hp Hq E)). Qed.

(* A step that keeps the rows' atoms as many renames them, so it keeps a row's length. *)
Lemma nuR_prog_ren : forall n n' s Y1 Y2 X1 X2,
  Prog n n' s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2) ->
  ftv_row X1 `union` ftv_row X2 [<=] ftv_row Y1 `union` ftv_row Y2 ->
  frv_row X1 `union` frv_row X2 [<=] frv_row Y1 `union` frv_row Y2 ->
  nuR Y1 Y2 <= nuR (apR s X1) (apR s X2) ->
  RenInj s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2).
Proof.
  intros n n' s Y1 Y2 X1 X2 [B [C1 C2]] H1 H2 Hge.
  destruct (Base_apR _ _ _ _ _ X1 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P1 & Q1).
  destruct (Base_apR _ _ _ _ _ X2 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P2 & Q2).
  assert (K : nuR (apR s X1) (apR s X2) <=
              nu (imgT s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))
                 (imgR s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))).
  { apply nu_sub; intros y Hy; [ clear -Hy P1 P2 | clear -Hy Q1 Q2 ]; fsetdec. }
  apply C2. unfold nuR at 1 in Hge. lia.
Qed.

Lemma rlen_apR_ren : forall s R, (forall q, q `in` frv_row R -> exists q', sR s q = row_Var q') ->
  rlen (apR s R) = rlen R.
Proof.
  intros s R. induction R as [ | q | l0 T R IH | l0 P T R IH ]; intros H.
  - reflexivity.
  - destruct (H q ltac:(cbn [frv_row]; fsetdec)) as (q' & E). unfold apR. cbn [ap_row].
    change (rlen (sR s q) = rlen (row_Var q)). rewrite E. reflexivity.
  - rewrite apR_Ext. cbn [rlen]. f_equal. apply IH. intros y Hy. apply H. cbn [frv_row]. fsetdec.
  - rewrite apR_Maybe. cbn [rlen]. f_equal. apply IH. intros y Hy. apply H. cbn [frv_row]. fsetdec.
Qed.

(* A call against a variable leaves every row variable a row variable. *)
Lemma field_var_rows : forall f D X b n s D' n', unify_tD f D X (typ_Var b) n = Some (s, D', n') ->
  old n b -> atT n X -> forall q, exists q', sR s q = row_Var q'.
Proof.
  intros f D X b n s D' n' E Ob AX q.
  assert (Gen : X <> typ_Var b -> exists q', sR s q = row_Var q').
  { intros Hne. destruct (vcall _ _ _ _ _ _ _ _ E Hne Ob AX) as (_ & Rr & _).
    destruct (Rr q) as (q' & Eq & _). exists q'. exact Eq. }
  destruct X as [ | | | | | A B | R | y | i | B | w A ]; try (apply Gen; discriminate).
  destruct (Atom.eq_dec y b) as [->|Hne]; [ | apply Gen; intros C; injection C as C; exact (Hne C) ].
  destruct f as [|f]; [ discriminate E | ]. cbn [unify_tD] in E. rewrite dec_same in E.
  injection E as <- _ _. exists q. reflexivity.
Qed.


(* FieldClass (7.8cl): every entry whose presence is a variable [a] has a field equal, up to
   [teqD De], to the class [C a]. *)
Fixpoint FcT (De : denv) (C : atom -> typ) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => FcT De C A /\ FcT De C B
  | typ_Record R => FcR De C R
  | typ_Grp _ A => FcT De C A
  | _ => True
  end
with FcR (De : denv) (C : atom -> typ) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => FcT De C T /\ FcR De C R'
  | row_Maybe _ P T R' => (forall a, P = typ_Var a -> teqD De T (C a)) /\ FcT De C T /\ FcR De C R'
  | _ => True
  end.

Lemma pres_shape : forall Sg P, apT Sg P = typ_Unit \/ apT Sg P = typ_Bool ->
  P = typ_Unit \/ P = typ_Bool \/ exists a, P = typ_Var a.
Proof.
  intros Sg P H. destruct P; try (left; reflexivity); try (right; left; reflexivity);
    try (right; right; eexists; reflexivity); destruct H as [H|H]; discriminate H.
Qed.

(* A presence atom kept by the normal form at [D1] sits in an entry strictly inside: [ld] at
   [D1] makes the normal form drop every entry already read absent, and [tsz] counts every
   entry it keeps. *)
Lemma fc_live : forall (De D1 : denv) C Sg PA p, PA p ->
  (forall T, pf T -> psA Sg T -> ldT D1 Sg T -> Pos PA T -> FcT De C T -> p `in` ftv_typ (nfT D1 T) ->
     exists X, teqD De X (C p) /\ tsz X < tsz T) /\
  (forall R, prf R -> psAr Sg R -> ldR D1 Sg R -> PosR PA R -> FcR De C R -> p `in` ftv_row (nfR D1 R) ->
     exists X, teqD De X (C p) /\ tsz X < rsz R).
Proof.
  intros De D1 C Sg PA p Hp. unfold Pos, PosR. apply typ_row_mutind; cbn [nfT nfR pf prf psA psAr ldT ldR tok rok FcT FcR].
  1-5: intros _ _ _ _ _ Hi; cbn [ftv_typ] in Hi; exfalso; clear -Hi; fsetdec.
  - intros A IHA B IHB [PfA PfB] [SA SB] [LA LB] [OA OB] [FA FB] Hi. cbn [ftv_typ] in Hi.
    apply AtomSetFacts.union_iff in Hi as [Hi|Hi].
    + destruct (IHA PfA SA LA OA FA Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [tsz]; lia ].
    + destruct (IHB PfB SB LB OB FB Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [tsz]; lia ].
  - intros R IH PfR SR LR OR FR Hi. cbn [ftv_typ] in Hi.
    destruct (IH PfR SR LR OR FR Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [tsz]; lia ].
  - intros a _ _ _ Oa _ Hi. cbn [ftv_typ] in Hi. apply AtomSetFacts.singleton_iff in Hi. subst a.
    exfalso. exact (Oa Hp).
  - intros i _ _ _ _ _ Hi. cbn [ftv_typ] in Hi. exfalso; clear -Hi; fsetdec.
  - intros B _ Pf. contradiction Pf.
  - intros w A IH [PfA _] SA LA OA FA Hi. cbn [ftv_typ] in Hi.
    destruct (IH PfA SA LA OA FA Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [tsz]; lia ].
  - intros _ _ _ _ _ Hi. cbn [ftv_row] in Hi. exfalso; clear -Hi; fsetdec.
  - intros r _ _ _ _ _ Hi. cbn [ftv_row] in Hi. exfalso; clear -Hi; fsetdec.
  - intros l T IHT R IHR [PfT PfR] [ST SR] [LT LR] [OT OR] [FT FR] Hi. cbn [ftv_row] in Hi.
    apply AtomSetFacts.union_iff in Hi as [Hi|Hi].
    + destruct (IHT PfT ST LT OT FT Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [rsz]; lia ].
    + destruct (IHR PfR SR LR OR FR Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [rsz]; lia ].
  - intros l P _ T IHT R IHR [PfP [PfT PfR]] [SP [ST SR]] [LP [LT LR]] [OP [OT OR]] [FP [FT FR]] Hi.
    cbv zeta in Hi. destruct (is_abs P) eqn:Ea.
    + assert (Hl : rlacksD D1 l (nfR D1 R) = true).
      { rewrite nf_rlacksD. apply LP. rewrite (is_abs_is_Bool P Ea). reflexivity. }
      rewrite Hl in Hi. cbn [andb] in Hi.
      destruct (IHR PfR SR LR OR FR Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [rsz]; rewrite Ea; lia ].
    + cbn [andb ftv_row] in Hi.
      apply AtomSetFacts.union_iff in Hi as [Hi|Hi]; [ | apply AtomSetFacts.union_iff in Hi as [Hi|Hi] ].
      * apply (proj1 (nf_ftv_sub D1) P) in Hi.
        destruct (pres_shape Sg P SP) as [->|[->|(a & ->)]]; cbn [ftv_typ] in Hi;
          [ exfalso; clear -Hi; fsetdec | exfalso; clear -Hi; fsetdec | ].
        apply AtomSetFacts.singleton_iff in Hi. subst a.
        exists T. split; [ exact (FP p eq_refl) | cbn [rsz]; rewrite Ea; lia ].
      * destruct (IHT PfT ST LT OT FT Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [rsz]; rewrite Ea; lia ].
      * destruct (IHR PfR SR LR OR FR Hi) as (X & HX & Lt). exists X. split; [ exact HX | cbn [rsz]; rewrite Ea; lia ].
Qed.

(* FsPresOut from FieldClass: an entry of [p] kept inside a field of class [C p] would make the
   field the same size as a strict part of itself. *)
Lemma fc_out : forall (De D1 : denv) C Sg PA p T, PA p -> teqD De T (C p) ->
  pf T -> psA Sg T -> ldT D1 Sg T -> Pos PA T -> FcT De C T -> p `notin` ftv_typ (nfT D1 T).
Proof.
  intros De D1 C Sg PA p T Hp Hc HT PT LT OT FT Hi.
  destruct (proj1 (fc_live De D1 C Sg PA p Hp) T HT PT LT OT FT Hi) as (X & HX & Lt).
  pose proof (teqD_tsz _ _ _ HX) as E1. pose proof (teqD_tsz _ _ _ Hc) as E2. lia.
Qed.

(* The entry the rewrite finds is an entry of the row, so FieldClass reads its field. *)
Lemma fc_found : forall De C l av D R n q T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (typ_Var q, T', R', s0, D0, n1) -> raw l R <> nil -> FcR De C R ->
  teqD De T' (C q) /\ FcT De C T'.
Proof.
  intros De C l av D R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros n q T' R' s0 D0 n1 Er Hr HF;
    cbn [rewrite_row raw] in Er, Hr.
  - exfalso; exact (Hr eq_refl).
  - exfalso; exact (Hr eq_refl).
  - destruct (Nat.eqb l l'); [ discriminate Er | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as -> -> _ _ _ _. exact (IH _ _ _ _ _ _ _ E1 Hr (proj2 HF)).
  - destruct (Nat.eqb l l').
    + injection Er as -> -> _ _ _ _. exact (conj (proj1 HF q eq_refl) (proj1 (proj2 HF))).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as -> -> _ _ _ _. exact (IH _ _ _ _ _ _ _ E1 Hr (proj2 (proj2 HF))).
Qed.

Section Arm.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* The found case when the two fields agree under [Sg]: the presence call joins the two
   presence variables, and the field call and the rest call run below the triple at the
   current substitution.  [Hout] is [FsPresOut] and [HTT] is the agree half of [FsW]
   (7.8ca). *)
Lemma fs_agreeF : forall v m k, TRIS DT E Sd Sr v m k ->
  forall (D : denv) Sg l p T R1' R2 n q T' R2' ht hr PA GR (De : denv) (Cl : atom -> typ),
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = Some (typ_Var q, T', R2', sid, D, n) ->
  raw l R2 <> nil -> FcR De Cl (row_Maybe l (typ_Var p) T R1') -> FcR De Cl R2 ->
  teqD DT (apT Sg T) (apT Sg T') ->
  rsz (apR Sg (row_Maybe l (typ_Var p) T R1')) <= m -> rlen (row_Maybe l (typ_Var p) T R1') + rlen R2 <= k ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l (typ_Var p) T R1') -> prf R2 -> atR n (row_Maybe l (typ_Var p) T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l (typ_Var p) T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l (typ_Var p) T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  EvR (row_Maybe l (typ_Var p) T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l (typ_Var p) T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l (typ_Var p) T R1') R2 ->
  exists s D' n' S2 ht' hr' PA',
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros v m k IH D Sg l p T R1' R2 n q T' R2' ht hr PA GR De Cl Hn2 HPb Er Hraw HF1 HF2 HTT Hm Hk Hv
    Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r, R1 <> row_Var r) by (intros r C; discriminate C).
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  destruct (rewrite_row_sound _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (_ & EvP' & EvT' & EvR2' & _ & _).
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  pose proof HR1 as HR1c. destruct HR1c as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; rewrite HPb'; reflexivity).
  destruct (found_abs DT D Sg R1 R2 l (typ_Var p) T R1' n (typ_Var q) T' R2' Hd Hs Hkr Hh HPb' Hreq HR2 AR2 PR2
              HsatT Hraw Er) as (HqB & HE).
  change (sT Sg q = typ_Bool) in HqB.
  destruct (rw_factsD DT l (side_av R1) Sg Sg sid D n n (PkgD_id DT Sg D n Hd (DsrtA_DrowW _ _ Hs) Hkr)
              R2 D (typ_Var q) T' R2' (proj1 Hs) Er HR2 AR2 PR2)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  pose proof (PkgF_id DT Sg D n Hd Hs Hkr) as K0.
  destruct (rw_ldafF DT l (side_av R1) D Sg Sg sid D n n K0 R2 (typ_Var q) T' R2' Er HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  (* the rewrite records that [R2'] lacks [l], since [R1'] does *)
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  assert (Habq : is_abs (apT Sg (typ_Var q)) = true) by (change (is_abs (sT Sg q) = true); rewrite HqB; reflexivity).
  pose proof (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Er Hraw LR2 Habq) as LkR2.
  assert (ErD : rewrite_rowD l (side_av R1) D R1' R2 n = Some (typ_Var q, T', R2', sid, lack_tail D n l R2', n)).
  { unfold rewrite_rowD. rewrite Er. unfold lack_rest. rewrite apR_id, (Lab Habp). reflexivity. }
  pose proof (lack_pkg DT D Sg n l R2' Hd Hs Hkr (rlacksD_ap D DT (sT Sg) (sR Sg) l R2' (proj2 Hkr) LkR2)) as LP0.
  set (Dz := lack_tail D n l R2') in *.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP0) as (Hdz & Hsz0 & Hkz).
  assert (Hlk : forall r m0, rk_lacks (drk D r) m0 = true -> rk_lacks (drk Dz r) m0 = true)
    by (intros r m0 Hm0; exact (lack_tail_lacks D n l _ r m0 Hm0)).
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D Dz Sg Hlk) _ _ H1) as H1z.
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D Dz Sg Hlk) _ _ H2) as H2z.
  pose proof (proj1 (ld_lack_mono D n l R2' Sg) _ LT) as LTz.
  pose proof (proj1 (ld_lack_mono D n l R2' Sg) _ LdT') as LdTz'.
  pose proof (ldR_lack_mono D n l R2' Sg _ LR1') as LR1z'.
  pose proof (ldR_lack_mono D n l R2' Sg _ LdR2') as LdR2z'.
  pose proof (PkgF_id DT Sg Dz n Hdz Hsz0 Hkz) as K0z.
  (* the presence call *)
  assert (hA : teqD DT (sT Sg p) (sT Sg q)) by (rewrite HPb, HqB; apply teqD_refl).
  assert (Op : old n p) by (apply (proj1 AP); cbn [ftv_typ]; fsetdec).
  assert (Oq : old n q) by (apply (proj1 F2); cbn [ftv_typ]; fsetdec).
  destruct (vv_callF DT E Sd Sr Hub Dz Sg p q n Hdz Hsz0 Hkz Op Oq hA) as (sp & D1 & n2 & S3 & EA & KA & _).
  destruct EA as (f0 & EA). pose proof (EA f0 (le_n _)) as EA0.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EA0) as ED1. subst D1.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K0z KA) as K01.
  destruct (proj1 (unify_tD_sound f0) _ _ _ _ _ _ _ EA0 Hdz EvP EvP') as (Hsp & Hteq & _).
  assert (HqB' : apT Sg (typ_Var q) = typ_Bool) by exact HqB.
  destruct (pres_triv DT Dz Sg (typ_Var q) F1 (or_intror HqB')) as (PsQ & AfQ & LdQ).
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 (typ_Var q) KA F1 F2 PsQ AfQ LdQ) as (_ & _ & _ & _ & _ & cq).
  rewrite HqB' in cq.
  assert (Hnf : forall q0, typ_Var q = typ_Var q0 -> sT sp q0 <> typ_Float).
  { intros q0 Eq0 Hf. injection Eq0 as <-. change (apT sp (typ_Var q)) with (sT sp q) in cq. rewrite Hf in cq.
    pose proof (teqD_Bool_inv _ _ cq) as C. unfold apT in C. cbn [ap_typ] in C. discriminate C. }
  pose proof (pres_call_shape _ _ _ _ _ _ _ _ EA0 (or_intror (ex_intro _ p eq_refl))
                (or_intror (ex_intro _ q eq_refl)) Hnf) as Sh.
  assert (Epq : sT sp p = sT sp q /\ exists z, sT sp q = typ_Var z).
  { change (apT sp (typ_Var p)) with (sT sp p) in Hteq. change (apT sp (typ_Var q)) with (sT sp q) in Hteq.
    destruct (proj1 (proj2 Sh) p) as [Ev | [_ [(z & _ & Ev) | (_ & [Hu|Hu])]]]; try discriminate Hu;
      rewrite Ev in Hteq |- *; pose proof (teqD_Var_inv _ _ _ Hteq) as Eq; rewrite Eq;
      (split; [ reflexivity | eexists; reflexivity ]). }
  destruct Epq as (Epq & zq & Ezq).
  (* the simulation after the presence call *)
  destruct (front_pres E DT Sd Sr ht hr Dz Sg Hub R1 l (typ_Var p) T R1' GR Hh eq_refl H1z) as (Gnb & Ghp).
  pose proof (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) as GPos.
  set (G := gpres GR l) in *.
  assert (H2' : hsimR E ht hr Dz DT Sd Sr Sg GR (apR sid (apR sid R2))) by (rewrite !apR_id; exact H2z).
  assert (O2' : PosR PA (apR sid (apR sid R2))) by (rewrite !apR_id; exact O2).
  assert (Has : is_abs (apT sid (typ_Var q)) = false) by (rewrite apT_id; reflexivity).
  destruct (hsim_rm E DT Sd Sr ht hr Dz Sg Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Er Has H2') as (_ & Fhp & FhT & _).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl O2') as (FPos & FTpos & _).
  rewrite apT_id in Fhp, FPos, FhT, FTpos.
  assert (Pt1 : Ptw E DT Sd Sr Dz PA PA ht ht hr hr n Sg (scomp sp sid) Dz S3).
  { refine (Ptw_pres E DT Sd Sr Dz PA PA ht ht hr hr n Sg _ Dz n2 S3 sp (typ_Var p) (typ_Var q) G K01 _ Sh
              (fun _ _ => eq_refl) (fun _ _ => iff_refl _) _ _ _ _).
    - intros y _. reflexivity.
    - intros x _ Hn [Hx|Hx]; injection Hx as <-; [ exact (Hn GPos) | exact (Hn FPos) ].
    - intros y [Hy|Hy]; injection Hy as <-; cbn [hpres presok] in *.
      + exact (conj (proj1 Ghp) GPos).
      + exact (conj (proj1 Fhp) FPos).
    - intros [Hu|Hu]; discriminate Hu.
    - intros q0 _. change (sR (scomp sp sid) q0) with (apR sp (row_Var q0)).
      change (apR sp (row_Var q0)) with (sR sp q0). rewrite (proj1 Sh q0). split; [ | exact I ].
      cbn [hsimR]. intros k0 _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  destruct (front_sim E DT Sd Sr ht hr Dz Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1z O1)
    as (HTs & OTs & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HTs OTs AT) as [HTa OTa]. rewrite <- apT_comp, apT_id in HTa, OTa.
  destruct (A1T T' _ FhT FTpos F4) as [HTa' OTa']. rewrite <- apT_comp, apT_id in HTa', OTa'.
  (* the field call *)
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 T KA HTf AT PT FT LTz) as (b1 & b2 & b3 & b4 & b5 & b6).
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 T' KA F3 F4 F5 AfT' LdTz') as (c1 & c2 & c3 & c4 & c5 & c6).
  assert (hB : teqD DT (apT S3 (apT sp T)) (apT S3 (apT sp T'))).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. eapply teqD_trans; [ exact HTT | exact c6 ]. }
  assert (EvB : EvT (apT sp T)) by exact (EvT_ap sp _ Hsp EvTT).
  assert (EvB' : EvT (apT sp T')) by exact (EvT_ap sp _ Hsp EvT').
  pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OA.
  pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
  destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & Cs). rewrite apR_id in W1, W2.
  assert (Wq : ftv_typ (typ_Var q) [<=] ftv_row R2 /\ frv_typ (typ_Var q) [<=] frv_row R2 /\
               ftv_typ T' [<=] ftv_row R2 /\ frv_typ T' [<=] frv_row R2).
  { destruct Cs as [(_ & _ & _ & W3 & W4 & W5 & W6)|[(_ & _ & En & _)|[(r & _ & _ & _ & _ & _ & _ & _ & En)|(r & _ & _ & _ & _ & _ & _ & En)]]];
      [ exact (conj W3 (conj W4 (conj W5 W6))) | exfalso; clear -En; lia | exfalso; clear -En; lia | exfalso; clear -En; lia ]. }
  destruct Wq as (Wq1 & Wq2 & Wq3 & Wq4).
  destruct (row_head_facts _ _ _ _ _ Hh) as (G1 & G2 & G3 & G4 & G5 & G6 & _ & _).
  assert (Pp : Prog n n2 sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { apply (unify_atoms_progress f0 Dz (typ_Var p) (typ_Var q) n sp Dz n2 EA0 Hdz EvP EvP' AP F2);
      [ clear -G1 Wq1; fsetdec | clear -G2 Wq2; fsetdec | exact OA | exact OQ ]. }
  assert (I5 : ftv_typ T `union` ftv_typ T' [<=] ftv_row R1 `union` ftv_row R2) by (clear -G3 Wq3; fsetdec).
  assert (I6 : frv_typ T `union` frv_typ T' [<=] frv_row R1 `union` frv_row R2) by (clear -G4 Wq4; fsetdec).
  assert (NuT : nuT (nfT Dz (apT sp T)) (nfT Dz (apT sp T')) < nuR R1 R2).
  { destruct (Atom.eq_dec p q) as [<-|Hne].
    - assert (Esp : sp = sid).
      { destruct f0 as [|f0]; [ discriminate EA0 | ]. cbn [unify_tD] in EA0.
        destruct (Atom.eq_dec p p) as [_|C]; [ injection EA0 as Es _; exact (eq_sym Es) | contradiction ]. }
      subst sp. rewrite !apT_id.
      assert (Hout : p `notin` ftv_typ (nfT Dz T) `union` ftv_typ (nfT Dz T')).
      { destruct HF1 as (HFp & HFT & _).
        destruct (fc_found De Cl l _ D R2 n p T' R2' sid D n Er Hraw HF2) as (HFq & HFT').
        pose proof (fc_out De Dz Cl Sg PA p T GPos (HFp p eq_refl) HTf PT LTz OTs HFT) as N1.
        pose proof (fc_out De Dz Cl Sg PA p T' GPos HFq F3 F5 LdTz' FTpos HFT') as N2.
        clear -N1 N2. fsetdec. }
      pose proof (proj1 (nf_ftv_sub Dz) T) as M1. pose proof (proj1 (nf_ftv_sub Dz) T') as M2.
      pose proof (proj1 (nf_frv_sub Dz) T) as M3. pose proof (proj1 (nf_frv_sub Dz) T') as M4.
      assert (I5' : ftv_typ (nfT Dz T) `union` ftv_typ (nfT Dz T') [<=] ftv_row R1 `union` ftv_row R2)
        by (clear -I5 M1 M2; fsetdec).
      assert (I6' : frv_typ (nfT Dz T) `union` frv_typ (nfT Dz T') [<=] frv_row R1 `union` frv_row R2)
        by (clear -I6 M3 M4; fsetdec).
      assert (Hp : p `in` ftv_row R1 `union` ftv_row R2) by (clear -G1; cbn [ftv_typ] in G1; fsetdec).
      pose proof (AtomSetProperties.subset_cardinal_lt I5' Hp Hout) as Lt.
      pose proof (AtomSetProperties.subset_cardinal I6') as Le.
      unfold nuT, nuR, nu. lia.
    - eapply Nat.le_lt_trans; [ apply nuT_nf | ].
      apply (nuT_prog_lt n n2 sp R1 R2 T T' Pp); [ | exact I5 | exact I6 ].
      apply (not_RenInj_eq sp p q _ _ Hne); [ clear -G1; cbn [ftv_typ] in G1; fsetdec
                                             | clear -Wq1; cbn [ftv_typ] in Wq1; fsetdec | exact Epq ]. }
  destruct (tris_fnf DT E Sd Sr Hub v m k IH Dz S3 (apT sp T) (apT sp T') n2 ht hr PA (gfld GR l))
    as (s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & EB & KBF & Pt2).
  - unfold Below3. left. lia.
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact b1.
  - exact c1.
  - exact b2.
  - exact c2.
  - exact b3.
  - exact c3.
  - exact b4.
  - exact c4.
  - exact b5.
  - exact c5.
  - exact EvB.
  - exact EvB'.
  - exact hB.
  - exact (conj HTa (conj HTa' (conj OTa OTa'))).
  - destruct (stable_okS_T Dz _ _ n2 s1 D2 n3 EB Hd1 (EvT_nfT _ _ EvB) (EvT_nfT _ _ EvB')) as (Hs1' & _).
    destruct (PkgF_basic DT _ _ _ _ _ _ _ KBF) as (Hd2 & Hss2 & Hk2).
    (* the rests *)
    destruct (pkg_next_R DT Dz Sg n sp Dz n2 S3 R1' KA HR1' AR1' PR1' FR1' LR1z') as (e1 & e2 & e3 & e4 & e5 & e6).
    destruct (pkg_next_R DT Dz S3 n2 s1 D2 n3 S4 _ KBF e1 e2 e3 e4 e5) as (g1 & g2 & g3 & g4 & g5 & g6).
    destruct (pkg_next_R DT Dz Sg n sp Dz n2 S3 R2' KA F6 F7 F8 AfR2' LdR2z') as (e1' & e2' & e3' & e4' & e5' & e6').
    destruct (pkg_next_R DT Dz S3 n2 s1 D2 n3 S4 _ KBF e1' e2' e3' e4' e5') as (g1' & g2' & g3' & g4' & g5' & g6').
    assert (EvR1c : EvR (apR s1 (apR sp R1'))) by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp EvR1')).
    assert (EvR2c : EvR (apR s1 (apR sp R2'))) by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp EvR2')).
    assert (Hf1 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp R1')))).
    { eapply reqD_trans; [ exact e6 | exact g6 ]. }
    assert (HC : reqD DT (apR S4 (apR s1 (apR sp R1'))) (apR S4 (apR s1 (apR sp R2')))).
    { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ exact HE | ].
      eapply reqD_trans; [ exact e6' | exact g6' ]. }
    destruct (nf_pair DT D2 S4 n3 _ _ (proj2 Hk2) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
      as (n1' & n2' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
    (* the rest call is below the triple *)
    destruct (sound_t _ _ _ _ _ _ _ _ EA0 Hdz EvP EvP') as (_ & Hd0' & _).
    destruct (Base_apT _ _ _ _ _ T (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX1 & S1 & S2).
    destruct (Base_apT _ _ _ _ _ T' (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX2 & S1' & S2').
    destruct (OldS_img _ _ _ _ _ (proj1 Pp)) as (Oi1 & Oi2).
    destruct EB as (f1 & EB). pose proof (EB (Nat.max f0 f1) (Nat.le_max_r _ _)) as EB0.
    assert (P1 : Prog n2 n3 s1 (imgT sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
    { apply (unify_atoms_progress_nf _ Dz (apT sp T) (apT sp T') n2 s1 D2 n3 EB0 Hd0' EvB EvB' AX1 AX2);
        [ clear -S1 S1'; fsetdec | clear -S2 S2'; fsetdec | exact Oi1 | exact Oi2 ]. }
    pose proof (Prog_chain _ _ _ _ _ _ _ _ _ Pp P1 (fun y H => H) (fun y H => H)) as P01.
    assert (I7 : ftv_row R1' `union` ftv_row R2' [<=] ftv_row R1 `union` ftv_row R2) by (clear -G5 W1; fsetdec).
    assert (I8 : frv_row R1' `union` frv_row R2' [<=] frv_row R1 `union` frv_row R2) by (clear -G6 W2; fsetdec).
    pose proof (nuR_prog _ _ _ _ _ _ _ P01 I7 I8) as Nle.
    pose proof (nuR_nf D2 (apR s1 (apR sp R1')) (apR s1 (apR sp R2'))) as Nnf.
    rewrite !apR_comp in Nnf.
    assert (HmR : rsz (apR Sg R1') <= m).
    { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
    assert (Hsz : rsz (apR S4 (nfR D2 (apR s1 (apR sp R1')))) = rsz (apR Sg R1')).
    { rewrite Hszn. symmetry. exact (reqD_rsz _ _ _ Hf1). }
    assert (Bl : Below3 (nuR (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2'))))
                   (rsz (apR S4 (nfR D2 (apR s1 (apR sp R1')))))
                   (rlen (nfR D2 (apR s1 (apR sp R1'))) + rlen (nfR D2 (apR s1 (apR sp R2')))) v m k).
    { unfold Below3. rewrite Hsz.
      destruct (Nat.lt_ge_cases (nuR (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2')))) v)
        as [Hlt|Hge]; [ left; exact Hlt | right ].
      rewrite !apR_comp in Hge |- *.
      assert (Ren : RenInj (scomp s1 sp) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
      { apply (nuR_prog_ren _ _ _ _ _ _ _ P01 I7 I8). lia. }
      destruct Ren as (_ & Rq & _ & _).
      assert (L1 : rlen (apR (scomp s1 sp) R1') = rlen R1').
      { apply rlen_apR_ren. intros y Hy. apply Rq. clear -Hy I8. fsetdec. }
      assert (L2 : rlen (apR (scomp s1 sp) R2') = rlen R2').
      { apply rlen_apR_ren. intros y Hy. apply Rq. clear -Hy I8. fsetdec. }
      pose proof (rlen_nfR_le D2 (apR (scomp s1 sp) R1')) as A1.
      pose proof (rlen_nfR_le D2 (apR (scomp s1 sp) R2')) as A2.
      destruct (rw_found_or_fresh _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl (fun q0 => eq_refl))
        as [(_ & _ & _ & _ & Hlen) | Hc].
      2:{ exfalso. rewrite apR_id in Hc. rewrite (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Er Hraw LR2 ltac:(rewrite HqB'; reflexivity)) in Hc.
          discriminate Hc. }
      subst R1. cbn [rlen] in Hk.
      split; [ lia | ].
      destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ exact Heq | lia ] | left; lia ]. }
    destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 KBF) as [_ A2R].
    destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp, apR_id in HRa, ORa.
    destruct (A2R _ _ HRa ORa e2) as [HRb ORb].
    destruct (A1R R2 _ H2z O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
    assert (Haq : is_abs (apT sp (typ_Var q)) = false).
    { change (apT sp (typ_Var q)) with (sT sp q). rewrite Ezq. reflexivity. }
    destruct (hsim_rm E DT Sd Sr ht hr Dz S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Er Haq HB) as (_ & _ & _ & HR2s).
    destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Er eq_refl OB) as (_ & _ & OR2s).
    destruct (A2R _ _ HR2s OR2s e2') as [HRb' ORb'].
    pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb) as HRc.
    pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb') as HRc'.
    destruct (proj2 IH D2 S4 (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2'))) n3
                ht2 hr2 PA2 (grest GR l) Bl Hd2 Hss2 Hk2 (snb_nf D2 S4 _ g5')
                n1' n2' n3' n4' n5' n6' n7' n8' n9' n10' n11' n12' hC
                (conj HRc (conj HRc' (conj (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb')))))
      as (s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & EC & KC & Pt3).
    pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 KBF) as K012.
    exists (scomp s2 (scomp s1 (scomp sp sid))), D3, n4, S5, ht3, hr3, PA3. refine (conj _ (conj _ _)).
    + eapply Stable_mono;
        [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EA) (Stable_and _ _ (ex_intro _ f1 EB) EC))) ].
      intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb & Hcc).
      refine (unify_rD_rw f D R1 R2 n l (typ_Var p) T R1' (typ_Var q) T' R2' sid Dz n sp Dz n2 s1 D2 n3 s2 D3 n4
                Hh eq_refl Hn1 Hn2 ErD _ _ _).
      * rewrite apT_id. exact Ha.
      * rewrite apT_id. exact Hb.
      * rewrite !apR_id. exact Hcc.
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP0 K012) KC).
    + exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (Ptw_id E DT Sd Sr D Dz PA ht hr n Sg) LP0
                  (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 KBF) K012)
               (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP0 K012) Pt3 KC).
Qed.

(* The field-succeeds arm after a rewrite onto a fresh tail: the presence call joins the
   front's presence with the fresh one ([vv_callF]), the field call meets the fresh field
   variable ([VarLeafS]), and the rest call is below the measure: its atoms do not grow
   ([atoms_N]), [rsz] stays (the front is absent) and the rows lose the front entry. *)
Lemma fs_armN : forall v m k, URFLS DT E Sd Sr v m k -> VarLeafS DT E Sd Sr ->
  forall (D : denv) Sg l p T R1' R2 n P' T' R2' s0 D0 n1 r ht hr PA GR,
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_rowD l (side_av (row_Maybe l (typ_Var p) T R1')) D R1' R2 n = Some (P', T', R2', s0, D0, n1) ->
  row_tail R2 = Some r -> r `notin` side_av (row_Maybe l (typ_Var p) T R1') ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> T' = typ_Var (ea (S n)) -> n1 = n + 3 ->
  rsz (apR Sg (row_Maybe l (typ_Var p) T R1')) <= m -> rlen (row_Maybe l (typ_Var p) T R1') + rlen R2 <= k ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l (typ_Var p) T R1') -> prf R2 -> atR n (row_Maybe l (typ_Var p) T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l (typ_Var p) T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l (typ_Var p) T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  EvR (row_Maybe l (typ_Var p) T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l (typ_Var p) T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l (typ_Var p) T R1') R2 ->
  exists s D' n' S2 ht' hr' PA',
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros v m k IH VL D Sg l p T R1' R2 n P' T' R2' s0 D0 n1 r ht hr PA GR Hn2 HPb Er Et Hav Es0
    EP'' ET'' En Hm Hk Hv Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r0, R1 <> row_Var r0) by (intros r0 C; discriminate C).
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  pose proof HR1 as HR1c. destruct HR1c as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; exact Habp).
  assert (HSide : SideOk Sg R1 R2).
  { intros l0 P0 T0 R0 _ _ _ r0 Ht1 Ht2. rewrite Et in Ht2. injection Ht2 as <-. apply Hav.
    unfold side_av. rewrite Ht1. cbv iota. clear. fsetdec. }
  destruct (pkg_rewriteAF DT D Sg R1 R2 l (typ_Var p) T R1' n Hd Hs Hkr Hh HPb' Hreq HR1 AR1 HR2 AR2 PR2
              HSide HsatT LR1 ER2)
    as (P2 & T2 & R2x & s0x & D0x & n1x & S2 & Erx & Pk0 & Hc & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HRR & HTr).
  rewrite Er in Erx. injection Erx as <- <- <- <- <- <-.
  subst P' T' n1.
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ Er) as (D0r & Err & ED0).
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (Hs0 & EvP' & EvT' & EvR2' & _ & _).
  destruct (rewrite_rowD_cases _ _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & _).
  assert (Hs0p : apT s0 (typ_Var p) = typ_Var p) by (rewrite Es0; reflexivity).
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  destruct (PkgF_basic DT _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  assert (Hraw : raw l R2 = nil).
  { destruct (raw l R2) as [|e es] eqn:Ew; [ reflexivity | ]. exfalso.
    pose proof (rewrite_row_raw_found _ _ _ _ _ _ _ _ _ _ _ Err ltac:(rewrite Ew; discriminate)) as C. clear -C. lia. }
  (* the presence call *)
  assert (HS2p : teqD DT (sT Sg p) (sT S2 p)).
  { destruct Pk0 as (((_ & _ & _ & _ & Kx & _) & _) & _). destruct (Kx p (proj1 AP p ltac:(cbn [ftv_typ]; clear; fsetdec)))
      as (_ & _ & _ & K). rewrite Es0 in K. exact K. }
  assert (HS2a : sT S2 (ea n) = typ_Bool).
  { destruct Hc as [[Hb _]|Hb]; [ exact (teq_Bool_inv _ (teq_sym _ _ Hb)) | exact (is_abs_is_Bool _ Hb) ]. }
  assert (HS2pB : sT S2 p = typ_Bool).
  { apply (teqD_Bool_inv DT). rewrite <- HPb at 1. exact HS2p. }
  assert (hA : teqD DT (sT S2 p) (sT S2 (ea n))) by (rewrite HS2pB, HS2a; apply teqD_refl).
  assert (Opn : old n p) by (apply (proj1 AP); cbn [ftv_typ]; clear; fsetdec).
  assert (Op : old (n + 3) p) by exact (old_le n (n + 3) p ltac:(lia) Opn).
  assert (Oa : old (n + 3) (ea n)) by (apply old_ea; lia).
  destruct (vv_callF DT E Sd Sr Hub D0 S2 p (ea n) (n + 3) Hd0 Hss0 Hk0 Op Oa hA) as (sp & D1 & n2 & S3 & EA & KA & _).
  destruct EA as (f0 & EA). pose proof (EA (S f0) (le_S _ _ (le_n _))) as EP1.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EP1) as ED1. subst D1.
  pose proof (unify_vv_n _ _ _ _ _ _ _ _ EP1) as En2. subst n2.
  destruct (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP') as (Hsp & Hteq & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  assert (Hnf : forall q0, typ_Var (ea n) = typ_Var q0 -> sT sp q0 <> typ_Float).
  { intros q0 Eq0 Hf. injection Eq0 as <-.
    destruct (pkg_next_T DT D0 S2 (n + 3) sp D0 (n + 3) S3 (typ_Var (ea n)) KA I (atT_var DT (n + 3) n ltac:(lia))
                (proj1 (pres_triv DT D0 S2 (typ_Var (ea n)) I (or_intror HS2a)))
                (proj1 (proj2 (pres_triv DT D0 S2 (typ_Var (ea n)) I (or_intror HS2a))))
                (proj2 (proj2 (pres_triv DT D0 S2 (typ_Var (ea n)) I (or_intror HS2a))))) as (_ & _ & _ & _ & _ & c).
    change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in c. rewrite Hf in c.
    change (apT S2 (typ_Var (ea n))) with (sT S2 (ea n)) in c. rewrite HS2a in c.
    pose proof (teqD_Bool_inv _ _ c) as C. discriminate C. }
  pose proof (pres_call_shape _ _ _ _ _ _ _ _ EP1 (or_intror (ex_intro _ p eq_refl))
                (or_intror (ex_intro _ (ea n) eq_refl)) Hnf) as Sh.
  assert (Ep : exists p', apT sp (typ_Var p) = typ_Var p').
  { change (apT sp (typ_Var p)) with (sT sp p).
    destruct (proj1 (proj2 Sh) p) as [Ev | [_ [(z & _ & Ev) | (_ & [Hu|Hu])]]];
      [ exists p; exact Ev | exists z; exact Ev | discriminate Hu | discriminate Hu ]. }
  destruct Ep as (p' & Ep').
  rewrite Ep' in Hteq. pose proof (teqD_Var_inv _ _ _ Hteq) as HP'.
  destruct (pres_triv DT D0 S2 (typ_Var p) HP0 (or_intror HS2pB)) as (PsP & AfP & LdP).
  destruct (pkg_next_T DT D0 S2 (n + 3) sp D0 (n + 3) S3 (typ_Var p) KA HP0 (atT_mono n (n + 3) _ ltac:(lia) AP)
              PsP AfP LdP) as (_ & _ & _ & _ & _ & c6).
  rewrite Ep' in c6. change (apT S2 (typ_Var p)) with (sT S2 p) in c6.
  assert (HS3 : sT S3 p' = typ_Bool).
  { apply (teqD_Bool_inv DT). rewrite <- HS2pB at 1. exact c6. }
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KA) as K01.
  (* the simulation of the rewrite and the presence call *)
  destruct (rw_presA_sim DT E Sd Sr Hub D Sg l p T R1' R2 n R2' s0 D0r D0 sp S3 p' r ht hr PA GR Err Et Es0 K01 Sh HP'
              HS3 HPb Opn H1 H2 O1) as (ht' & hr' & PA' & Pt1 & _).
  (* the field call *)
  assert (N1 : ~ old n (ea (S n))) by (intros H; exact (H (S n) (le_S _ _ (le_n _)) eq_refl)).
  assert (Fa : apT sp (typ_Var (ea (S n))) = typ_Var (ea (S n))).
  { change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))).
    destruct (proj1 (proj2 Sh) (ea (S n))) as [Ev | [[Hi|Hi] _]]; [ exact Ev | | ].
    - injection Hi as C. exfalso. apply N1. rewrite <- C. exact Opn.
    - injection Hi as C. apply ea_inj in C. lia. }
  destruct (rw_ldafFD DT l (side_av R1) D Sg S2 s0 D0 n (n + 3) Pk0 R2 _ _ R2' D0r Err HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  destruct (pkg_next_T DT D Sg n _ D0 (n + 3) S3 T K01 HTf AT PT FT LT) as (b1 & b2 & b3 & b4 & b5 & b6).
  rewrite <- apT_comp in b1, b2, b3, b4, b5, b6.
  destruct (pkg_next_T DT D0 S2 (n + 3) sp D0 (n + 3) S3 _ KA F3 F4 F5 AfT' LdT') as (c1 & c2 & c3 & c4 & c5 & c6').
  rewrite Fa in c1, c2, c3, c4, c5, c6'.
  assert (hB : teqD DT (apT S3 (apT sp (apT s0 T))) (apT S3 (typ_Var (ea (S n))))).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. rewrite <- (HTr Hraw). exact c6'. }
  assert (EvX : EvT (apT sp (apT s0 T))) by exact (EvT_ap sp _ Hsp (EvT_ap s0 T Hs0 EvTT)).
  destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1 O1)
    as (HT & OT & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HT OT AT) as [HTa OTa]. rewrite <- apT_comp in HTa, OTa.
  destruct (A1R R2 _ H2 O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  assert (Haq : is_abs (apT sp (typ_Var (ea n))) = false) by (rewrite HP'; reflexivity).
  destruct (hsim_rm E DT Sd Sr ht' hr' D0 S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Err Haq HB) as (_ & _ & HTb & HR2s).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Err eq_refl OB) as (_ & OTb & OR2s).
  rewrite Fa in HTb, OTb.
  destruct (vl_fnf DT E Sd Sr Hub D0 S3 (apT sp (apT s0 T)) (ea (S n)) (n + 3) ht' hr' PA' (gfld GR l) VL Hd1 Hs1 Hk1
              b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 EvX (EvT_ea (S n)) hB (conj HTa (conj HTb (conj OTa OTb))))
    as (s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & EB & KB & Pt2).
  destruct (stable_okS_T D0 _ _ (n + 3) s1 D2 n3 EB Hd1 (EvT_nfT _ _ EvX) (EvT_nfT _ _ (EvT_ea (S n)))) as (Hs1' & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KB) as (Hd2 & Hss2 & Hk2).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 KB) as K012.
  (* the rests *)
  destruct (pkg_next_R DT D Sg n _ D0 (n + 3) S3 R1' K01 HR1' AR1' PR1' FR1' LR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  rewrite <- apR_comp in e1, e2, e3, e4, e5, e6.
  destruct (pkg_next_R DT D0 S3 (n + 3) s1 D2 n3 S4 _ KB e1 e2 e3 e4 e5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT D0 S2 (n + 3) sp D0 (n + 3) S3 R2' KA F6 F7 F8 AfR2' LdR2') as (e1' & e2' & e3' & e4' & e5' & e6').
  destruct (pkg_next_R DT D0 S3 (n + 3) s1 D2 n3 S4 _ KB e1' e2' e3' e4' e5') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR s1 (apR sp (apR s0 R1'))))
    by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp (EvR_ap s0 _ Hs0 EvR1'))).
  assert (EvR2c : EvR (apR s1 (apR sp R2'))) by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp EvR2')).
  assert (Hf1 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp (apR s0 R1'))))).
  { eapply reqD_trans; [ exact e6 | exact g6 ]. }
  assert (HC : reqD DT (apR S4 (apR s1 (apR sp (apR s0 R1')))) (apR S4 (apR s1 (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ apply reqD_sym; exact HRR | ].
    eapply reqD_trans; [ exact e6' | exact g6' ]. }
  destruct (nf_pair DT D2 S4 n3 _ _ (proj2 Hk2) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2'' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  assert (Hnu : nuR (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) <= v).
  { destruct (Stable_and _ _ (ex_intro _ f0 EA) EB) as (f1 & EAB). destruct (EAB f1 (le_n _)) as (EA1 & EB1).
    eapply Nat.le_trans; [ | exact Hv ].
    exact (atoms_N f1 D R1 R2 n l (typ_Var p) T R1' (typ_Var (ea n)) (typ_Var (ea (S n))) R2' s0 D0 (n + 3)
             sp D0 (n + 3) s1 D2 n3 r Hh Hd ER1 ER2 AR1 AR2 Er ltac:(rewrite Hs0p; exact EA1) Et Es0
             eq_refl eq_refl eq_refl W1 W2 ltac:(rewrite Fa; exact EB1) D2). }
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 KB) as [_ A2R].
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
  destruct (A2R _ _ HRa ORa e2) as [HRb ORb].
  destruct (A2R _ _ HR2s OR2s e2') as [HRb' ORb'].
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb) as HRc.
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb') as HRc'.
  assert (Rows : forall q, exists q', sR s1 q = row_Var q').
  { destruct EB as (f2 & EB2). refine (field_var_rows f2 D0 _ (ea (S n)) (n + 3) s1 D2 n3 (EB2 f2 (le_n _)) _ (proj1 (at_nf _ D0) _ b2)).
    apply old_ea. lia. }
  destruct (IH D2 S4 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 ht2 hr2 PA2 (grest GR l))
    as (s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & EC & KC & Pt3).
  - exact Hnu.
  - assert (Hsz : rsz (apR S4 (nfR D2 (apR s1 (apR sp (apR s0 R1'))))) = rsz (apR Sg R1')).
    { rewrite Hszn. symmetry. exact (reqD_rsz _ _ _ Hf1). }
    assert (HmR : rsz (apR Sg R1') <= m).
    { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
    assert (Rt1 : forall X, (forall t, row_tail X = Some t -> exists q, sR s1 t = row_Var q))
      by (intros X t _; exact (Rows t)).
    pose proof (rlen_nfR_le D2 (apR s1 (apR sp (apR s0 R1')))) as A1.
    pose proof (rlen_nfR_le D2 (apR s1 (apR sp R2'))) as A2.
    rewrite (rlen_apR_tl s1 _ (Rt1 _)), (rlen_apR_fix sp _ (proj1 Sh)) in A1.
    rewrite (rlen_apR_tl s1 _ (Rt1 _)), (rlen_apR_fix sp _ (proj1 Sh)) in A2.
    rewrite (rlen_apR_tl s0 R1') in A1.
    2:{ intros t Ht. exists t. rewrite Es0. cbn [sR sbR]. destruct (Atom.eq_dec t r) as [->|_]; [ | reflexivity ].
        exfalso. apply Hav. unfold side_av. subst R1. cbn [row_tail]. rewrite Ht. cbv iota. clear. fsetdec. }
    pose proof (rewrite_row_rlen_le _ _ _ _ _ _ _ _ _ _ _ Err) as A3.
    subst R1. cbn [rlen] in Hk.
    destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ lia | lia ] | left; lia ].
  - exact Hd2.
  - exact Hss2.
  - exact Hk2.
  - exact (snb_nf D2 S4 _ g5').
  - exact n1'.
  - exact n2''.
  - exact n3'.
  - exact n4'.
  - exact n5'.
  - exact n6'.
  - exact n7'.
  - exact n8'.
  - exact n9'.
  - exact n10'.
  - exact n11'.
  - exact n12'.
  - exact hC.
  - exact (conj HRc (conj HRc' (conj (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb')))).
  - exists (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5, ht3, hr3, PA3.
    refine (conj _ (conj _ _)).
    + eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EA) (Stable_and _ _ EB EC))) ].
      intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb & Hcc).
      exact (unify_rD_rw f D R1 R2 n l (typ_Var p) T R1' (typ_Var (ea n)) (typ_Var (ea (S n))) R2' s0 _ (n + 3) sp _ (n + 3)
               s1 D2 n3 s2 D3 n4 Hh eq_refl Hn1 Hn2 Er ltac:(rewrite Hs0p; exact Ha) ltac:(rewrite Fa; exact Hb) Hcc).
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K012 KC).
    + exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 KB) K012 Pt3 KC).
Qed.

End Arm.
