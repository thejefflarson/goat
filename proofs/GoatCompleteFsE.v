(* Completeness of algorithm W, stage 7.8ca: facts for the field-succeeds arm
   (docs/design/phase7-proof-plan.md).

   In the found case both entries are read absent, so the field call is not bounded by
   [rsz]; it must count strictly fewer atoms than its caller.  When the presence call binds
   one presence atom to the other, it does not rename the rows' atoms injectively
   ([sbT_not_RenInj]), and [nuT_prog_lt] turns that into the strict bound.

   The found case itself, [fs_agreeA], is in [GoatCompleteThreadB.v]; this file holds the
   measure and FieldClass facts it reads ([nuT_prog_lt], [fc_out], [fc_found]).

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
