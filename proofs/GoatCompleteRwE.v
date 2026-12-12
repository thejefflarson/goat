(* Completeness of algorithm W, stage 7.8am (seventh slice of the induction): the rewrite for
   a present front at [PkgF] (docs/design/phase7-proof-plan.md).

   [pkg_rewriteUD] (GoatCompleteArmD.v) gives the step that rewrites the second row to
   present the label of a present front, at [PkgA].  [pkg_rewriteUF] adds what the
   induction's package carries: the kinds of the step (from [rewrite_row_sound]), the
   D-lacks invariant and the field condition of the images (the rewritten entry's
   presence is read [Unit] by the extension, so neither condition constrains it), and the
   sorts of the new environment.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompleteSide.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteArmD.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.

Section Rewrite.

Variable DT : denv.

Lemma pkg_rewriteUF : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Unit ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 -> EvR R2 ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgF DT D Sg n s0 D0 n1 S2 /\
    apT S2 P' = typ_Unit /\ pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\
    teqD DT (apT S2 T') (apT Sg T) /\ reqD DT (apR S2 R2') (apR Sg R1').
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR AR PR HeR.
  destruct (pkg_rewriteUD DT D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR AR PR)
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & E & Hpk & HPU & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HTT & HRR).
  destruct (rewrite_row_sound l (side_av R1) D R2 n P' T' R2' s0 D0 n1 E HeR) as (_ & _ & _ & _ & _ & Hg).
  pose proof (GoodU_Good _ _ _ _ _ Hd Hg) as HG.
  destruct (rw_shapeA DT l (side_av R1) R2 D n P' T' R2' s0 D0 n1 (proj1 Hs) E) as (_ & Hrow0 & Hnum & Hsh0).
  assert (Hsh : s0 = sid \/ exists r, r `in` frv_row R2 /\ P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\
     n1 = n + 3 /\
     s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2))))).
  { destruct Hsh0 as [-> | [(r & _ & HPb & _) | H]]; [ left; reflexivity | | right; exact H ].
    exfalso. subst P'. unfold apT in HPU. cbn [ap_typ] in HPU. discriminate HPU. }
  assert (Hsx : forall x, sT s0 x = typ_Var x).
  { intros x. destruct Hsh as [-> | (r & _ & _ & _ & _ & ->)]; reflexivity. }
  pose proof (PkgA_PkgD DT Sg n s0 D0 n1 S2 Hpk) as Hpd.
  destruct Hpk as (_ & _ & _ & _ & Hx & _ & _).
  assert (Ht0 : DsrtA D0 S2).
  { refine (conj Hrow0 _). intros y Hy. pose proof (nq_oldA D n y Hd (Hnum y Hy)) as Hold.
    destruct (Hx y Hold) as (_ & _ & _ & F). rewrite (Hsx y) in F.
    exact (teq_not_recordA _ _ F (proj2 Hs y (Hnum y Hy))). }
  assert (Hnotabs : is_abs (apT S2 P') = false) by (rewrite HPU; reflexivity).
  exists P', T', R2', s0, D0, n1, S2.
  refine (conj E (conj _ (conj HPU (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj HTT HRR)))))))))))).
  refine (conj (conj Hpd (conj (Good_kres _ _ _ _ _ HG) (conj (Good_rkres _ _ _ _ _ HG) (conj _ _)))) (conj _ (conj _ Ht0))).
  - intros x _. rewrite (Hsx x). exact I.
  - intros q _. destruct Hsh as [-> | (r & _ & HP' & _ & _ & ->)]; cbn [sR sid idr]; [ exact I | ].
    cbn [sR sbR]. destruct (Atom.eq_dec q r) as [_|_]; [ | exact I ].
    cbn [ldR]. refine (conj _ (conj I I)). intros Ha. rewrite HP' in Hnotabs. rewrite Hnotabs in Ha. discriminate Ha.
  - intros x _. rewrite (Hsx x). exact I.
  - intros q _. destruct Hsh as [-> | (r & _ & HP' & _ & _ & ->)]; cbn [sR sid idr]; [ exact I | ].
    cbn [sR sbR]. destruct (Atom.eq_dec q r) as [_|_]; [ | exact I ].
    cbn [afr]. refine (conj _ (conj I I)). intros Ha. rewrite HP' in Hnotabs. rewrite Hnotabs in Ha. discriminate Ha.
Qed.

End Rewrite.
