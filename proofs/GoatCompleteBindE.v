(* Completeness of algorithm W, stage 7.8t (partial): the binding leaves at [teqD]/[reqD]
   without the occurrence predicates (docs/design/phase7-proof-plan.md).

   [pkg_bind_propE]/[pkg_bind_rowE] bind through [bind_prop]/[bind_row] (the first route
   of [bind_propD]/[bind_rowD]) from a unifier at the invariant [PkgD]: the bound
   variable is [teqD]/[reqD] to its type, and the package returned is [PkgD].  They take
   no [OccT]/[OccR]: the variable simply does not occur in the type or row
   ([a `notin` ftv_typ T]).  The leaf [bind_prop0_sorted_complete] already reads the
   variable's equation through [teqX], so it applies at [teqD] as it stands; what is new
   is the renaming closure ([pkg_close_TD]/[pkg_close_RD]) at [teqD]/[reqD].

   For a row, the entries of labels the variable's kind lacks need not be absent already:
   [abs_vars] may be non-empty, and [bool_sub] is threaded through the renaming
   ([pkg_close_RD]'s second clause for the presence variables that [bind_row0] sends to
   [Bool]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteUnify.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatSubst.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteAfE.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

Lemma teqD_not_record : forall D X Y, teqD D X Y -> (forall R, X <> typ_Record R) ->
  forall R, Y <> typ_Record R.
Proof.
  intros D X Y H HX R EY. pose proof (teqD_thead _ _ _ H) as Hh. subst Y.
  destruct X; simpl in Hh; try discriminate Hh. exact (HX _ eq_refl).
Qed.

Section Sorted.

Variable DT : denv.

(* ---- renamings carry the fragment at [teqD] ---- *)

Lemma ren_psA_TD : forall Sg S2 rho n n' T, RenN n n' rho -> pf T -> atT n T -> psA Sg T ->
  (forall x, x `in` ftv_typ T -> teqD DT (sT Sg x) (apT S2 (sT rho x))) -> psA S2 (apT rho T).
Proof.
  intros Sg S2 rho n n' T (Hl & Rt & Rr) PT [A1 A2] PS Hf.
  apply (proj1 (psA_pullD DT Sg S2 rho)); [ exact PT | exact PS | | ].
  - intros x Hx. destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef].
    + refine (conj (Hf x Hx) _). rewrite Ey. exact I.
    + refine (conj (Hf x Hx) _). rewrite Ef. exact I.
  - intros q Hq. destruct (Rr q (A2 q Hq)) as (q' & Eq' & _). rewrite Eq'. exact I.
Qed.

Lemma ren_psA_RD : forall Sg S2 rho n n' R, RenN n n' rho -> prf R -> atR n R -> psAr Sg R ->
  (forall x, x `in` ftv_row R -> teqD DT (sT Sg x) (apT S2 (sT rho x))) -> psAr S2 (apR rho R).
Proof.
  intros Sg S2 rho n n' R (Hl & Rt & Rr) PR [A1 A2] PS Hf.
  apply (proj2 (psA_pullD DT Sg S2 rho)); [ exact PR | exact PS | | ].
  - intros x Hx. destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef].
    + refine (conj (Hf x Hx) _). rewrite Ey. exact I.
    + refine (conj (Hf x Hx) _). rewrite Ef. exact I.
  - intros q Hq. destruct (Rr q (A2 q Hq)) as (q' & Eq' & _). rewrite Eq'. exact I.
Qed.

(* ---- binding a type variable ---- *)

(* The step that binds [a] to [T] renamed by [rho]: the images of the old atoms are
   renamings, except [a], whose image is the renamed type. *)
Lemma pkg_close_TD : forall Sg S2 n n' a T rho s,
  RenN n n' rho -> old n a -> pf T -> atT n T -> psA Sg T -> a `notin` ftv_typ T ->
  (forall x, sT s x = apT (sbT a (apT rho T)) (sT rho x)) ->
  (forall q, sR s q = apR (sbT a (apT rho T)) (sR rho q)) ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q))) ->
  (forall x, old n x -> pf (sT s x) /\ atT n' (sT s x) /\ psA S2 (sT s x) /\
     teqD DT (sT Sg x) (apT S2 (sT s x))) /\
  (forall q, old n q -> prf (sR s q) /\ atR n' (sR s q) /\ psAr S2 (sR s q) /\
     reqD DT (sR Sg q) (apR S2 (sR s q))).
Proof.
  intros Sg S2 n n' a T rho s Rho Ha HT AT PT Hna Hsx Hsr Fx Fr.
  pose proof Rho as (Hl & Rt & Rr).
  destruct (ren_ap_T DT n n' rho T Rho HT AT) as [P1 A1].
  assert (Hother : forall x, x `in` ftv_typ T -> sT s x = sT rho x).
  { intros x Hx. rewrite (Hsx x). destruct (Rt x (proj1 AT x Hx)) as [(y & Ey & Hy)|Ef].
    - rewrite Ey.
      change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT].
      destruct (Atom.eq_dec y a) as [Hya|Hya]; [ exfalso | reflexivity ].
      destruct Hy as [Hyx|[m [H1 [H2 H3]]]].
      + apply Hna. rewrite <- Hya, Hyx. exact Hx.
      + exact (Ha m H1 (eq_trans (eq_sym Hya) H3)).
    - rewrite Ef. reflexivity. }
  assert (PS : psA S2 (apT rho T)).
  { refine (ren_psA_TD Sg S2 rho n n' T Rho HT AT PT _). intros x Hx.
    pose proof (Fx x (proj1 AT x Hx)) as F. rewrite (Hother x Hx) in F. exact F. }
  refine (conj _ _).
  - intros x Hx. destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
    + pose proof (Fx x Hx) as F.
      assert (Esx : sT s x = if Atom.eq_dec y a then apT rho T else typ_Var y).
      { rewrite (Hsx x), Ey.
        change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT]. reflexivity. }
      rewrite Esx in F |- *.
      revert F. destruct (Atom.eq_dec y a) as [Hya|Hya]; intro F.
      * exact (conj P1 (conj A1 (conj PS F))).
      * exact (conj I (conj (atT_V DT n' y (old_ren n n' x y Hl Hx Hy)) (conj I F))).
    + pose proof (Fx x Hx) as F.
      assert (Esx : sT s x = typ_Float) by (rewrite (Hsx x), Ef; reflexivity).
      rewrite Esx in F |- *. exact (conj I (conj (atT_float DT n') (conj I F))).
  - intros q Hq. destruct (Rr q Hq) as (q' & Eq' & Hq').
    assert (Esr : sR s q = row_Var q').
    { rewrite (Hsr q), Eq'.
      change (apR (sbT a (apT rho T)) (row_Var q')) with (sR (sbT a (apT rho T)) q'). reflexivity. }
    pose proof (Fr q Hq) as F. rewrite Esr in F |- *.
    exact (conj I (conj (atR_V DT n' q' (old_ren n n' q q' Hl Hq Hq')) (conj I F))).
Qed.

(* The images of the old atoms under the step that binds [a] to [T] renamed by [rho] meet the
   D-lacks invariant when [T] does: every image but [a]'s is a variable, and [a]'s is [T]
   read through the step. *)
Lemma ld_close_TD : forall (D D' : denv) Sg S2 n n' a T rho s,
  RenN n n' rho -> pf T -> atT n T -> a `notin` ftv_typ T -> old n a ->
  rkres D D' (sR s) -> ldT D Sg T -> af DT Sg T ->
  (forall x, sT s x = apT (sbT a (apT rho T)) (sT rho x)) ->
  (forall q, sR s q = apR (sbT a (apT rho T)) (sR rho q)) ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q))) ->
  ((forall x, old n x -> ldT D' S2 (sT s x)) /\ (forall q, old n q -> ldR D' S2 (sR s q))) /\
  ((forall x, old n x -> af DT S2 (sT s x)) /\ (forall q, old n q -> afr DT S2 (sR s q))).
Proof.
  intros D D' Sg S2 n n' a T rho s Rho HT AT Hna Ha Hr LT FT Hsx Hsr Fx Fr.
  pose proof Rho as (Hl & Rt & Rr).
  assert (Hrow : forall q, old n q -> exists q', sR s q = row_Var q').
  { intros q Hq. destruct (Rr q Hq) as (q' & Eq' & _). exists q'. rewrite (Hsr q), Eq'. reflexivity. }
  assert (Hother : forall x, x `in` ftv_typ T -> sT s x = sT rho x).
  { intros x Hx. rewrite (Hsx x). destruct (Rt x (proj1 AT x Hx)) as [(y & Ey & Hy)|Ef].
    - rewrite Ey.
      change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT].
      destruct (Atom.eq_dec y a) as [Hya|Hya]; [ exfalso | reflexivity ].
      destruct Hy as [Hyx|[m [H1 [H2 H3]]]].
      + apply Hna. rewrite <- Hya, Hyx. exact Hx.
      + exact (Ha m H1 (eq_trans (eq_sym Hya) H3)).
    - rewrite Ef. reflexivity. }
  assert (Hvar : forall x, x `in` ftv_typ T -> ldT D' S2 (sT s x)).
  { intros x Hx. rewrite (Hother x Hx). destruct (Rt x (proj1 AT x Hx)) as [(y & Ey & _)|Ef];
      [ rewrite Ey | rewrite Ef ]; exact I. }
  assert (Hs_rho : apT s T = apT rho T).
  { unfold apT. apply ap_typ_ext.
    - intros x Hx. exact (Hother x Hx).
    - intros q Hq. rewrite (Hsr q). destruct (Rr q (proj2 AT q Hq)) as (q' & Eq' & _). rewrite Eq'.
      reflexivity. }
  assert (LS : ldT D' S2 (apT s T)).
  { refine (proj1 (ldT_ap DT D D' Sg S2 s Hr) T HT LT _ _).
    - intros x Hx. exact (conj (Fx x (proj1 AT x Hx)) (Hvar x Hx)).
    - intros q Hq. destruct (Hrow q (proj2 AT q Hq)) as (q' & ->). exact I. }
  assert (AFS : af DT S2 (apT s T)).
  { refine (proj1 (af_pullD DT Sg S2 s) T HT FT _ _).
    - intros x Hx. refine (conj (Fx x (proj1 AT x Hx)) _). rewrite (Hother x Hx).
      destruct (Rt x (proj1 AT x Hx)) as [(y & Ey & _)|Ef]; [ rewrite Ey | rewrite Ef ]; exact I.
    - intros q Hq. refine (conj (Fr q (proj2 AT q Hq)) _). destruct (Hrow q (proj2 AT q Hq)) as (q' & ->). exact I. }
  refine (conj (conj _ _) (conj _ _)).
  - intros x Hx. destruct (Rt x Hx) as [(y & Ey & _)|Ef].
    + rewrite (Hsx x), Ey.
      change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT].
      destruct (Atom.eq_dec y a) as [_|_]; [ | exact I ].
      rewrite <- Hs_rho. exact LS.
    + rewrite (Hsx x), Ef. exact I.
  - intros q Hq. destruct (Hrow q Hq) as (q' & ->). exact I.
  - intros x Hx. destruct (Rt x Hx) as [(y & Ey & _)|Ef].
    + rewrite (Hsx x), Ey.
      change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT].
      destruct (Atom.eq_dec y a) as [_|_]; [ | exact I ].
      rewrite <- Hs_rho. exact AFS.
    + rewrite (Hsx x), Ef. exact I.
  - intros q Hq. destruct (Hrow q Hq) as (q' & ->). exact I.
Qed.

(* Every atom goes to a type variable or [Float] and every row atom to a row variable:
   what the pushes of [bind_prop] produce, whatever the atom. *)
Definition RenShape (s : sub) : Prop :=
  (forall x, (exists y, sT s x = typ_Var y) \/ sT s x = typ_Float) /\
  (forall q, exists q', sR s q = row_Var q').

Lemma RenShape_sid : RenShape sid.
Proof.
  split; [ intros x; left; exists x; reflexivity | intros q; exists q; reflexivity ].
Qed.

Lemma RenShape_comp : forall r1 r2, RenShape r1 -> RenShape r2 -> RenShape (scomp r2 r1).
Proof.
  intros r1 r2 [T1 R1] [T2 R2]. split.
  - intros x. destruct (T1 x) as [[y E]|E].
    + change ((exists z, apT r2 (sT r1 x) = typ_Var z) \/ apT r2 (sT r1 x) = typ_Float). rewrite E. destruct (T2 y) as [[z Ez]|Ez].
      * left. exists z. exact Ez.
      * right. exact Ez.
    + right. change (apT r2 (sT r1 x) = typ_Float). rewrite E. reflexivity.
  - intros q. destruct (R1 q) as [q' E]. change (exists q'', apR r2 (sR r1 q) = row_Var q'').
    rewrite E. exact (R2 q').
Qed.

Lemma RenShape_of_rren : forall s, rren s -> RenShape s.
Proof. intros s [H1 H2]. split; [ intros x; left; exists x; exact (H1 x) | exact H2 ]. Qed.

Lemma RenShape_push : forall l D k n sp D' n',
  push_sort D k l n = (sp, D', n') -> (forall c, In c l -> old n c) -> RenShape sp.
Proof.
  intros l D k n sp D' n' H Hold.
  destruct (push_sort_facts _ _ _ _ _ _ _ H Hold) as (P1 & _).
  destruct (push_sort_shape _ _ _ _ _ _ _ H Hold) as (P4 & _).
  split.
  - intros x. destruct (P4 x) as [(y & Ey & _)|(Ef & _)]; [ left; exists y; exact Ey | right; exact Ef ].
  - intros q. exists q. exact (P1 q).
Qed.

Lemma RenShape_push_r : forall l D k n sr D' n',
  push_sort_r D k l n = (sr, D', n') -> (forall c, In c l -> old n c) -> RenShape sr.
Proof.
  intros l D k n sr D' n' H Hold.
  destruct (push_sort_r_facts _ _ _ _ _ _ _ H Hold) as (Q1 & _ & _ & _ & Q5 & _).
  split.
  - intros x. left. exists x. exact (Q1 x).
  - exact Q5.
Qed.

(* A variable of sort [Any] or [Eq] bound to a type of the fragment with absent entries:
   the field condition comes from [af]. *)
Lemma pkg_bind_prop_aeE : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> EvT (typ_Var a) -> EvT T ->
  a `notin` ftv_typ T -> (D a = k_Any \/ D a = k_Eq) -> teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2 rho, bind_prop D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    RenN n n' rho /\ RenShape rho /\ sT rho a = typ_Var a /\ s = scomp (sbT a (apT rho T)) rho /\
    (exists f g, LInvT n rho f /\ LInvR n rho g) /\ (forall x, x `notin` ftv_fld T -> sT rho x = typ_Var x).
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT LT Hea HeT Hocc HaE Heq.
  assert (Hlc : lcb 0 T = true) by exact (proj1 pf_lcb T HT 0).
  assert (Hfld : fld DT Sg (D a) T) by exact (proj1 (psA_fld DT Sg (D a) HaE) T HT PT FT).
  destruct (bind_prop0_sorted_completeL true D DT Sg a T n Hd Hk Ha Hocc (proj1 AT) (proj2 AT)
              (fun q _ => cmpb_any_eq _ _ HaE) HT Hlc Hfld Heq)
    as (s & D' & n' & S2 & E & Hk' & Hl & Hd' & Fx & Fr & _ & Cv).
  destruct (bind_prop_unfoldL D a T n s D' n' E) as (sp & D1 & n1 & sr & Ep & Er & Es).
  assert (Holdl : forall b, In b (AtomSetImpl.elements (ftv_live T)) -> old n b)
    by (intros b Hb; apply (proj1 AT); apply ftv_live_sub; apply in_elts; exact Hb).
  assert (R1 : RenN n n1 sp) by exact (RenN_push _ _ _ _ _ _ _ Ep Holdl).
  assert (Holdr : forall q, In q (AtomSetImpl.elements (frv_live T)) -> old n1 q).
  { intros q Hq. exact (old_le n n1 q (proj1 R1) (proj2 AT q (frv_live_sub T q (proj1 (in_elts _ _) Hq)))). }
  assert (R2 : RenN n1 n' sr) by exact (RenN_push_r _ _ _ _ _ _ _ Er Holdr).
  assert (Rho : RenN n n' (scomp sr sp)) by exact (RenN_comp _ _ _ _ _ R1 R2).
  destruct (push_sort_facts _ _ _ _ _ _ _ Ep Holdl) as (_ & _ & _ & _ & P5 & _).
  destruct (push_sort_r_facts _ _ _ _ _ _ _ Er Holdr) as (Q1 & _ & Q3 & _ & _ & _ & _).
  assert (HD1a : D1 a = D a) by exact (P5 a Ha).
  assert (Hrow1 : DrowA D1) by exact (push_sort_drowA _ _ _ _ _ _ _ Ep (proj1 Hs) HaE).
  assert (Hrow' : DrowA D') by exact (push_sort_r_drowA _ _ _ _ _ _ _ Er Hrow1 (eq_ind_r (fun k => k = k_Any \/ k = k_Eq) HaE HD1a)).
  assert (Hcomp : apT sr (apT sp T) = apT (scomp sr sp) T) by exact (apT_comp sr sp T).
  rewrite Hcomp in Es.
  destruct (pkg_close_TD Sg S2 n n' a T (scomp sr sp) s Rho Ha HT AT PT Hocc
              (fun x => ltac:(rewrite Es; reflexivity)) (fun q => ltac:(rewrite Es; reflexivity))
              Fx (fun q Hq => ltac:(rewrite (Fr q Hq); apply reqD_refl))) as (Ct & Cr).
  assert (HNN : NNA D' S2).
  { intros y Hy R.
    assert (HD'y : NQ (D1 y)).
    { change (NQ (dsort D' y)) in Hy. rewrite Q3 in Hy. exact Hy. }
    destruct (push_sort_sortsA _ _ _ _ _ _ _ Ep y) as [H1|H1].
    2: { rewrite H1 in HD'y. destruct HaE as [E1|E1]; rewrite E1 in HD'y; destruct HD'y as [Ez|Ez]; discriminate Ez. }
    rewrite H1 in HD'y.
    pose proof (nq_oldA D n y Hd HD'y) as Hyo.
    assert (Hya : y <> a).
    { intros ->. destruct HaE as [E1|E1]; rewrite E1 in HD'y; destruct HD'y as [Ez|Ez]; discriminate Ez. }
    assert (Hspy : sT sp y = typ_Var y).
    { refine (push_sort_keepsA _ _ _ _ _ _ _ Ep y _ Hyo).
      destruct HD'y as [Ez|Ez]; rewrite Ez; destruct HaE as [E1|E1]; rewrite E1; reflexivity. }
    assert (Hsy : sT s y = typ_Var y).
    { rewrite Es. change (apT (sbT a (apT (scomp sr sp) T)) (apT sr (sT sp y)) = typ_Var y).
      rewrite Hspy. change (apT sr (typ_Var y)) with (sT sr y). rewrite (Q1 y).
      change (apT (sbT a (apT (scomp sr sp) T)) (typ_Var y)) with (sT (sbT a (apT (scomp sr sp) T)) y).
      cbn [sT sbT]. destruct (Atom.eq_dec y a) as [E1|_]; [ exfalso; exact (Hya E1) | reflexivity ]. }
    pose proof (Fx y Hyo) as F. rewrite Hsy in F.
    exact (teqD_not_record _ _ _ F (proj2 Hs y HD'y) R). }
  destruct (bind_prop_sound D a T n s D' n' (bind_prop_of0 _ _ _ _ _ E) Hea HeT) as (_ & _ & Hg).
  pose proof (GoodU_Good _ _ _ _ _ Hd Hg) as HG.
  destruct (ld_close_TD D D' Sg S2 n n' a T (scomp sr sp) s Rho HT AT Hocc Ha (Good_rkres _ _ _ _ _ HG) LT FT
              (fun x => ltac:(rewrite Es; reflexivity)) (fun q => ltac:(rewrite Es; reflexivity)) Fx (fun q Hq => ltac:(rewrite (Fr q Hq); apply reqD_refl)))
    as ((Lx & Lq) & (Ax & Aq)).
  assert (Hrho_a : sT (scomp sr sp) a = typ_Var a).
  { change (apT sr (sT sp a) = typ_Var a).
    rewrite (push_sort_keepsA _ _ _ _ _ _ _ Ep a (finer_b_refl _) Ha). exact (Q1 a). }
  assert (LI : exists f g, LInvT n (scomp sr sp) f /\ LInvR n (scomp sr sp) g).
  { destruct (push_sort_linv _ _ _ _ _ _ _ Ep Holdl) as (f1 & L1).
    destruct (push_sort_r_linv _ _ _ _ _ _ _ Er Holdr) as (g2 & L2).
    destruct (push_sort_facts _ _ _ _ _ _ _ Ep Holdl) as (P1 & _).
    exists (fun y => f1 y), (fun y => g2 y). split.
    - exact (LInvT_comp n n1 sp sr f1 (fun y => y) R1 L1 (LInvT_fix n1 sr Q1)).
    - exact (LInvR_comp n n1 sp sr (fun q => q) g2 R1 (LInvR_fix n sp P1) L2). }
  assert (FX : forall x, x `notin` ftv_fld T -> sT (scomp sr sp) x = typ_Var x).
  { intros x Hx. destruct (push_sort_facts _ _ _ _ _ _ _ Ep Holdl) as (_ & _ & P3 & _).
    change (apT sr (sT sp x) = typ_Var x). rewrite P3; [ exact (Q1 x) | ].
    intros Hin. apply Hx. apply ftv_live_fld. apply in_elts. exact Hin. }
  exists s, D', n', S2, (scomp sr sp). refine (conj (bind_prop_of0 _ _ _ _ _ E) (conj _ (conj Rho (conj (RenShape_comp _ _ (RenShape_push _ _ _ _ _ _ _ Ep Holdl) (RenShape_push_r _ _ _ _ _ _ _ Er Holdr)) (conj Hrho_a (conj Es (conj LI FX))))))).
  refine (conj (conj (conj Hl (conj Hd' (conj (DsrtA_DrowW _ _ (conj Hrow' HNN)) (conj Hk' (conj Ct (conj Cr Cv))))))
              (conj (Good_kres _ _ _ _ _ HG) (conj (Good_rkres _ _ _ _ _ HG) (conj Lx Lq)))) (conj Ax (conj Aq (conj Hrow' HNN)))).
Qed.

(* A variable of sort [Numeric], [Literal] or [Quot] is bound to a scalar, which has no
   entry. *)
Lemma pkg_bind_prop_nlE : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  (forall v, T <> typ_Var v) -> (D a = k_Numeric \/ D a = k_Literal \/ D a = k_Quot) ->
  teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2 rho, bind_prop D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    RenN n n' rho /\ RenShape rho /\ sT rho a = typ_Var a /\ s = scomp (sbT a (apT rho T)) rho /\
    (exists f g, LInvT n rho f /\ LInvR n rho g) /\ (forall x, x `notin` ftv_fld T -> sT rho x = typ_Var x).
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT Hv HaN Heq.
  assert (Hsat : sat DT (D a) (apT Sg T)) by exact (sat_teqD DT (D a) _ _ Heq (proj1 Hk a)).
  assert (Hsc : (T = typ_Int /\ D a <> k_Quot) \/ T = typ_Float).
  { destruct T as [ | | | | | A B | R | x | i | B | w A ]; try (right; reflexivity);
      try (simpl in HT; contradiction); try (exfalso; exact (Hv _ eq_refl));
      try (exfalso; destruct HaN as [E|[E|E]]; rewrite E in Hsat; simpl in Hsat;
           first [ discriminate Hsat | contradiction | (destruct Hsat as [H|H]; discriminate H) ]; fail).
    - left. split; [ reflexivity | intros E; rewrite E in Hsat; simpl in Hsat; exact Hsat ].
    - exfalso. destruct HaN as [E|[E|E]]; rewrite E in Hsat; simpl in Hsat.
      + exact (teqD_not_record _ _ _ Heq (proj2 Hs a (or_introl E)) (apR Sg R) eq_refl).
      + exact Hsat.
      + exact (teqD_not_record _ _ _ Heq (proj2 Hs a (or_intror E)) (apR Sg R) eq_refl). }
  assert (Hsb : sat_b D (D a) T = true).
  { destruct Hsc as [[HT0 HQ]|HT0]; rewrite HT0; destruct HaN as [E|[E|E]]; rewrite E; first [ reflexivity | (exfalso; exact (HQ E)) ]. }
  assert (Hscl : T = typ_Int \/ T = typ_Float \/ T = typ_Bool \/ T = typ_Unit \/ T = typ_String)
    by (destruct Hsc as [[H _]|H]; [ left; exact H | right; left; exact H ]).
  assert (Hap : apT (scomp sid sid) T = T)
    by (destruct Hscl as [E|[E|[E|[E|E]]]]; rewrite E; reflexivity).
  exists (scomp (sbT a T) (scomp sid sid)), D, n, Sg, (scomp sid sid).
  refine (conj (bind_prop_scalar D a T n Hscl Hsb) (conj _ (conj (RenN_comp _ _ _ _ _ (RenN_id n) (RenN_id n)) (conj (RenShape_comp _ _ RenShape_sid RenShape_sid) (conj eq_refl (conj _ (conj _ _))))))).
  2: { rewrite Hap. reflexivity. }
  2: { exists (fun y => y), (fun q => q).
       exact (conj (LInvT_fix n (scomp sid sid) (fun x => eq_refl)) (LInvR_fix n (scomp sid sid) (fun q => eq_refl))). }
  2: { intros x _. reflexivity. }
  - assert (HPk : PkgD DT Sg n (scomp (sbT a T) (scomp sid sid)) D n Sg).
    { refine (conj (le_n n) (conj Hd (conj (DsrtA_DrowW _ _ Hs) (conj Hk (conj _ (conj _ (Cov_refl Sg))))))).
    + intros x Hx. change (pf (apT (sbT a T) (typ_Var x)) /\ atT n (apT (sbT a T) (typ_Var x)) /\
        psA Sg (apT (sbT a T) (typ_Var x)) /\ teqD DT (sT Sg x) (apT Sg (apT (sbT a T) (typ_Var x)))).
      change (apT (sbT a T) (typ_Var x)) with (sT (sbT a T) x). cbn [sT sbT].
      destruct (Atom.eq_dec x a) as [->|Hne].
      * exact (conj HT (conj AT (conj PT Heq))).
      * refine (conj I (conj _ (conj I (teqD_refl _ _)))). split; intros y Hy; simpl in Hy; [ | fsetdec ].
        apply AtomSetFacts.singleton_iff in Hy. subst. exact Hx.
    + intros q Hq. change (prf (apR (sbT a T) (row_Var q)) /\ atR n (apR (sbT a T) (row_Var q)) /\
        psAr Sg (apR (sbT a T) (row_Var q)) /\ reqD DT (sR Sg q) (apR Sg (apR (sbT a T) (row_Var q)))).
      change (apR (sbT a T) (row_Var q)) with (sR (sbT a T) q). cbn [sR sbT idr].
      refine (conj I (conj _ (conj I (reqD_refl _ _)))). split; intros y Hy; simpl in Hy; [ fsetdec | ].
      apply AtomSetFacts.singleton_iff in Hy. subst. exact Hq. }
    refine (conj (conj HPk (conj _ (conj _ (conj _ _)))) (conj _ (conj _ _))).
    + intros b. change (sat D (D b) (apT (sbT a T) (typ_Var b))).
      change (apT (sbT a T) (typ_Var b)) with (sT (sbT a T) b). cbn [sT sbT].
      destruct (Atom.eq_dec b a) as [->|_]; [ exact (proj1 (sat_b_iff D (D a) T) Hsb) | exact (kres_id D b) ].
    + intros q. change (rkok D (drk D q) (apR (sbT a T) (row_Var q))).
      change (apR (sbT a T) (row_Var q)) with (sR (sbT a T) q). cbn [sR sbT idr]. exact (rkok_self D q).
    + intros x _. change (ldT D Sg (apT (sbT a T) (typ_Var x))).
      change (apT (sbT a T) (typ_Var x)) with (sT (sbT a T) x). cbn [sT sbT].
      destruct (Atom.eq_dec x a) as [_|_]; [ | exact I ].
      destruct Hscl as [E|[E|[E|[E|E]]]]; rewrite E; exact I.
    + intros q _. change (ldR D Sg (apR (sbT a T) (row_Var q))).
      change (apR (sbT a T) (row_Var q)) with (sR (sbT a T) q). cbn [sR sbT idr]. exact I.
    + intros x _. change (af DT Sg (apT (sbT a T) (typ_Var x))).
      change (apT (sbT a T) (typ_Var x)) with (sT (sbT a T) x). cbn [sT sbT].
      destruct (Atom.eq_dec x a) as [_|_]; [ | exact I ].
      destruct Hscl as [E|[E|[E|[E|E]]]]; rewrite E; exact I.
    + intros q _. change (afr DT Sg (apR (sbT a T) (row_Var q))).
      change (apR (sbT a T) (row_Var q)) with (sR (sbT a T) q). cbn [sR sbT idr]. exact I.
    + exact Hs.
Qed.

(* A variable bound to a type of the fragment with absent entries that is not a variable
   and does not occur in it.  An entry whose presence is the type [Bool] may stay in the
   type: [bind_prop] pushes the sort only onto the live variables, and the sort does not
   read such an entry's field. *)
Lemma pkg_bind_propE : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> EvT (typ_Var a) -> EvT T ->
  (forall v, T <> typ_Var v) -> a `notin` ftv_typ T ->
  teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2 rho, bind_prop D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    RenN n n' rho /\ RenShape rho /\ sT rho a = typ_Var a /\ s = scomp (sbT a (apT rho T)) rho /\
    (exists f g, LInvT n rho f /\ LInvR n rho g) /\ (forall x, x `notin` ftv_fld T -> sT rho x = typ_Var x).
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT LT Hea HeT Hv Hocc Heq.
  destruct (D a) eqn:Eda.
  - exact (pkg_bind_prop_aeE D Sg a T n Hd Hs Hk Ha HT AT PT FT LT Hea HeT Hocc (or_introl Eda) Heq).
  - exact (pkg_bind_prop_aeE D Sg a T n Hd Hs Hk Ha HT AT PT FT LT Hea HeT Hocc (or_intror Eda) Heq).
  - exact (pkg_bind_prop_nlE D Sg a T n Hd Hs Hk Ha HT AT PT Hv (or_introl Eda) Heq).
  - exact (pkg_bind_prop_nlE D Sg a T n Hd Hs Hk Ha HT AT PT Hv (or_intror (or_introl Eda)) Heq).
  - exact (pkg_bind_prop_nlE D Sg a T n Hd Hs Hk Ha HT AT PT Hv (or_intror (or_intror Eda)) Heq).
Qed.

(* ---- binding a row variable ---- *)

(* A presence variable [bind_row0] sends to [Bool] occurs in no field of the row it
   leaves. *)
Lemma bs_ftv_out : forall ps p R, In p ps -> p `notin` ftv_row (apR (bool_sub ps) R).
Proof.
  intros ps p R Hp Hin. unfold apR in Hin.
  destruct (proj2 ftv_ap_mut R _ _ p Hin) as [[b [Hb Ha]]|[q [Hq Ha]]].
  - destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E in Ha; simpl in Ha.
    + apply AtomSetFacts.singleton_iff in Ha. subst b.
      rewrite (bool_sub_in ps p Hp) in E. discriminate E.
    + fsetdec.
  - rewrite bool_sub_R in Ha. simpl in Ha. fsetdec.
Qed.

Lemma ftv_fld_rren : forall s, rren s ->
  (forall T x, x `in` ftv_fld (apT s T) -> x `in` ftv_fld T) /\
  (forall R x, x `in` ftv_fld_row (apR s R) -> x `in` ftv_fld_row R).
Proof.
  intros s [Hs Hr]. unfold apT, apR. apply typ_row_mutind; simpl; intros;
    try (rewrite Hs in *);
    try (match goal with H : context [sR s ?r] |- _ => destruct (Hr r) as [? E]; rewrite E in H end);
    simpl in *;
    repeat match goal with H : _ `in` union _ _ |- _ => apply AtomSetFacts.union_iff in H; destruct H end;
    first [ fsetdec | (apply AtomSetFacts.union_iff; first [ left; eauto; fail | right; eauto ]) | eauto ].
Qed.

Lemma bind_row0_unfold_gen : forall D r R n s D' n',
  bind_row0 D r R n = Some (s, D', n') ->
  exists sr D1 n1 s',
    push_sort_r D (rk_sort (drk D r))
      (AtomSetImpl.elements (frv_fld_row (apR (bool_sub (abs_vars (drk D r) R)) R))) n = (sr, D1, n1) /\
    bind_row_core D1 r (apR sr (apR (bool_sub (abs_vars (drk D r) R)) R)) n1 = Some (s', D', n') /\
    s = scomp s' (scomp sr (bool_sub (abs_vars (drk D r) R))).
Proof.
  intros D r R n s D' n' H. unfold bind_row0 in H. cbv zeta in H.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) (abs_vars (drk D r) R)); [ | discriminate ].
  destruct (occR r (apR (bool_sub (abs_vars (drk D r) R)) R)); [ discriminate | ].
  destruct (push_sort_r D (rk_sort (drk D r))
              (AtomSetImpl.elements (frv_fld_row (apR (bool_sub (abs_vars (drk D r) R)) R))) n)
    as [[sr D1] n1] eqn:E1.
  destruct (bind_row_core D1 r (apR sr (apR (bool_sub (abs_vars (drk D r) R)) R)) n1)
    as [[[s1 D2] n2]|] eqn:E2; [ | discriminate ].
  inversion H; subst. exists sr, D1, n1, s1. repeat split; first [ assumption | reflexivity ].
Qed.

(* The step that binds [r] to [R] renamed by [rho], where the presence variables
   [bind_row0] sent to [Bool] are already out of [R]: the images of the old atoms are
   renamings, [Bool] for a presence variable, and the renamed row for [r]. *)
Lemma pkg_close_RD : forall Sg S2 n n' r R rho s,
  RenN n n' rho -> old n r -> prf R -> atR n R -> psAr Sg R -> r `notin` frv_row R ->
  (forall x, old n x -> sT s x = apT (sbR r (apR rho R)) (sT rho x) \/ sT s x = typ_Bool) ->
  (forall x, x `in` ftv_row R -> sT s x = apT (sbR r (apR rho R)) (sT rho x)) ->
  (forall q, sR s q = apR (sbR r (apR rho R)) (sR rho q)) ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q))) ->
  (forall x, old n x -> pf (sT s x) /\ atT n' (sT s x) /\ psA S2 (sT s x) /\
     teqD DT (sT Sg x) (apT S2 (sT s x))) /\
  (forall q, old n q -> prf (sR s q) /\ atR n' (sR s q) /\ psAr S2 (sR s q) /\
     reqD DT (sR Sg q) (apR S2 (sR s q))).
Proof.
  intros Sg S2 n n' r R rho s Rho Hr HR AR PR Hnot Hsx Hsxf Hsr Fx Fr.
  pose proof Rho as (Hl & Rt & Rr).
  destruct (ren_ap_R DT n n' rho R Rho HR AR) as [P1 A1].
  assert (Hty : forall x, x `in` ftv_row R -> sT s x = sT rho x).
  { intros x Hx. rewrite (Hsxf x Hx). destruct (Rt x (proj1 AR x Hx)) as [(y & Ey & _)|Ef];
      [ rewrite Ey | rewrite Ef ]; reflexivity. }
  assert (PS : psAr S2 (apR rho R)).
  { refine (ren_psA_RD Sg S2 rho n n' R Rho HR AR PR _). intros x Hx.
    pose proof (Fx x (proj1 AR x Hx)) as F. rewrite (Hty x Hx) in F. exact F. }
  refine (conj _ _).
  - intros x Hx. pose proof (Fx x Hx) as F. destruct (Hsx x Hx) as [Hx1|Hx1].
    + destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
      * rewrite Hx1, Ey in F |- *.
        change (apT (sbR r (apR rho R)) (typ_Var y)) with (sT (sbR r (apR rho R)) y) in F |- *.
        cbn [sT sbR] in F |- *.
        exact (conj I (conj (atT_V DT n' y (old_ren n n' x y Hl Hx Hy)) (conj I F))).
      * rewrite Hx1, Ef in F |- *. exact (conj I (conj (atT_float DT n') (conj I F))).
    + rewrite Hx1 in F |- *.
      exact (conj I (conj (atT_scalar n' typ_Bool (fun y => ltac:(simpl; fsetdec)) (fun y => ltac:(simpl; fsetdec)))
                          (conj I F))).
  - intros q Hq. destruct (Rr q Hq) as (q' & Eq' & Hq').
    pose proof (Fr q Hq) as F. rewrite (Hsr q), Eq' in F |- *.
    change (apR (sbR r (apR rho R)) (row_Var q')) with (sR (sbR r (apR rho R)) q') in F |- *.
    cbn [sR sbR] in F |- *.
    revert F. destruct (Atom.eq_dec q' r) as [Hqr|Hqr]; intro F.
    + exact (conj P1 (conj A1 (conj PS F))).
    + exact (conj I (conj (atR_V DT n' q' (old_ren n n' q q' Hl Hq Hq')) (conj I F))).
Qed.

(* The images of the old atoms under the step that binds [r] to [R] renamed by [rho] meet
   the D-lacks invariant when [R] does: an image is a variable or [Bool], except [r]'s
   (and any atom [rho] sends to [r]), which is [R] read through the step. *)
Lemma ld_close_RD : forall (D D' : denv) Sg S2 n n' r R rho s,
  RenN n n' rho -> old n r -> prf R -> atR n R -> r `notin` frv_row R ->
  rkres D D' (sR s) -> ldR D Sg R -> afr DT Sg R ->
  (forall x, old n x -> sT s x = apT (sbR r (apR rho R)) (sT rho x) \/ sT s x = typ_Bool) ->
  (forall x, x `in` ftv_row R -> sT s x = apT (sbR r (apR rho R)) (sT rho x)) ->
  (forall q, sR s q = apR (sbR r (apR rho R)) (sR rho q)) ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q))) ->
  ((forall x, old n x -> ldT D' S2 (sT s x)) /\ (forall q, old n q -> ldR D' S2 (sR s q))) /\
  ((forall x, old n x -> af DT S2 (sT s x)) /\ (forall q, old n q -> afr DT S2 (sR s q))).
Proof.
  intros D D' Sg S2 n n' r R rho s Rho Hr HR AR Hnot Hrk LR FR Hsx Hsxf Hsr Fx Fr.
  pose proof Rho as (Hl & Rt & Rr).
  assert (Hty : forall x, x `in` ftv_row R -> sT s x = sT rho x).
  { intros x Hx. rewrite (Hsxf x Hx). destruct (Rt x (proj1 AR x Hx)) as [(y & Ey & _)|Ef];
      [ rewrite Ey | rewrite Ef ]; reflexivity. }
  assert (Hrow : forall q, old n q -> exists q', sR rho q = row_Var q' /\
                   sR s q = (if Atom.eq_dec q' r then apR rho R else row_Var q')).
  { intros q Hq. destruct (Rr q Hq) as (q' & Eq' & _). exists q'. split; [ exact Eq' | ].
    rewrite (Hsr q), Eq'.
    change (apR (sbR r (apR rho R)) (row_Var q')) with (sR (sbR r (apR rho R)) q'). cbn [sR sbR].
    reflexivity. }
  assert (Hfrv : forall q, q `in` frv_row R -> exists q', sR rho q = row_Var q' /\ sR s q = row_Var q').
  { intros q Hq. destruct (Rr q (proj2 AR q Hq)) as (q' & Eq' & Hq'). exists q'. split; [ exact Eq' | ].
    destruct (Hrow q (proj2 AR q Hq)) as (q'' & Eq'' & Es). rewrite Eq' in Eq''.
    inversion Eq''; subst q''. rewrite Es.
    destruct (Atom.eq_dec q' r) as [Hqr|Hqr]; [ exfalso | reflexivity ].
    destruct Hq' as [Hq1|(m & Hm1 & _ & Hm3)].
    - apply Hnot. rewrite <- Hqr, Hq1. exact Hq.
    - exact (Hr m Hm1 (eq_trans (eq_sym Hqr) Hm3)). }
  assert (Hs_rho : apR s R = apR rho R).
  { unfold apR. apply (proj2 ap_ext_mut).
    - intros x Hx. exact (Hty x Hx).
    - intros q Hq. destruct (Hfrv q Hq) as (q' & E1 & E2). rewrite E1, E2. reflexivity. }
  assert (Hvar : forall x, x `in` ftv_row R -> ldT D' S2 (sT s x)).
  { intros x Hx. rewrite (Hty x Hx). destruct (Rt x (proj1 AR x Hx)) as [(y & Ey & _)|Ef];
      [ rewrite Ey | rewrite Ef ]; exact I. }
  assert (LS : ldR D' S2 (apR s R)).
  { refine (proj2 (ldT_ap DT D D' Sg S2 s Hrk) R HR LR _ _).
    - intros x Hx. exact (conj (Fx x (proj1 AR x Hx)) (Hvar x Hx)).
    - intros q Hq. destruct (Hfrv q Hq) as (q' & _ & ->). exact I. }
  assert (AFS : afr DT S2 (apR s R)).
  { refine (proj2 (af_pullD DT Sg S2 s) R HR FR _ _).
    - intros x Hx. refine (conj (Fx x (proj1 AR x Hx)) _). rewrite (Hty x Hx).
      destruct (Rt x (proj1 AR x Hx)) as [(y & Ey & _)|Ef]; [ rewrite Ey | rewrite Ef ]; exact I.
    - intros q Hq. refine (conj (Fr q (proj2 AR q Hq)) _). destruct (Hfrv q Hq) as (q' & _ & ->). exact I. }
  refine (conj (conj _ _) (conj _ _)).
  - intros x Hx. destruct (Hsx x Hx) as [E|E]; rewrite E; [ | exact I ].
    destruct (Rt x Hx) as [(y & Ey & _)|Ef]; [ rewrite Ey | rewrite Ef ]; exact I.
  - intros q Hq. destruct (Hrow q Hq) as (q' & _ & Es). rewrite Es.
    destruct (Atom.eq_dec q' r) as [_|_]; [ | exact I ].
    rewrite <- Hs_rho. exact LS.
  - intros x Hx. destruct (Hsx x Hx) as [E|E]; rewrite E; [ | exact I ].
    destruct (Rt x Hx) as [(y & Ey & _)|Ef]; [ rewrite Ey | rewrite Ef ]; exact I.
  - intros q Hq. destruct (Hrow q Hq) as (q' & _ & Es). rewrite Es.
    destruct (Atom.eq_dec q' r) as [_|_]; [ | exact I ].
    rewrite <- Hs_rho. exact AFS.
Qed.

(* A row variable bound to a row of the fragment with absent entries that is not a
   variable and does not occur in it.  The entries of labels the kind of the variable
   lacks need not be absent yet: [bind_row0] decides their presence variables [Bool]
   first ([abs_vars]), and the package reads those variables as [Bool]. *)
Lemma pkg_bind_rowE : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  r `notin` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2 rho, bind_row D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    RenN n n' rho /\ RenShape rho /\ sR rho r = row_Var r /\
    prf (apR (bool_sub (abs_vars (drk D r) R)) R) /\ atR n (apR (bool_sub (abs_vars (drk D r) R)) R) /\
    r `notin` frv_row (apR (bool_sub (abs_vars (drk D r) R)) R) /\
    (forall x, sT s x = sT (scomp (scomp (sbR r (apR rho (apR (bool_sub (abs_vars (drk D r) R)) R))) rho)
                              (bool_sub (abs_vars (drk D r) R))) x) /\
    (forall q, sR s q = sR (scomp (scomp (sbR r (apR rho (apR (bool_sub (abs_vars (drk D r) R)) R))) rho)
                              (bool_sub (abs_vars (drk D r) R))) q) /\
    (exists f g, LInvT n rho f /\ LInvR n rho g) /\
    (forall x, x `notin` ftv_fld_row (apR (bool_sub (abs_vars (drk D r) R)) R) -> sT rho x = typ_Var x).
Proof.
  intros D Sg r R n Hd Hae Hk Hr HR AR PR FR LR Hev HeR Hnot Hreq.
  assert (Hlc : lcrb 0 R = true) by exact (proj2 pf_lcb R HR 0).
  assert (Hfld : frld DT Sg (rk_sort (drk D r)) R)
    by exact (proj2 (psA_fld DT Sg _ (proj1 Hae r)) R HR PR FR).
  destruct (bind_row0_sorted_complete true D DT Sg r R n Hd Hk Hr (proj1 AR) (proj2 AR) HR Hlc Hnot
              (fun q _ => cmpb_any_eq _ _ (proj1 Hae r))
              Hfld Hreq)
    as (s & D' & n' & S2 & E & Hk' & Hl & Hd' & Fx & Fr & Cv).
  set (ps := abs_vars (drk D r) R) in *.
  assert (HLK : LK DT (drk D r) (apR Sg R)).
  { apply LK_rkok. exact (rkok_reqD DT _ _ _ Hreq (proj2 Hk r)). }
  assert (Hps : forall p, In p ps -> sT Sg p = typ_Bool) by exact (abs_vars_bool DT _ Sg R HLK).
  set (R0 := apR (bool_sub ps) R).
  destruct (bool_sub_agree Sg ps Hps) as [A0t A0r].
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  assert (Hftv : forall x, x `in` ftv_row R0 -> x `in` ftv_row R) by exact (bs_ftv_in _ Hu1 Hu2 R).
  assert (Hfrv : forall q, q `in` frv_row R0 -> q `in` frv_row R) by exact (bs_frv_in _ Hu1 Hu2 R).
  assert (Hpfs : forall x, pf (sT (bool_sub ps) x))
    by (intros x; destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I).
  assert (HR0 : prf R0)
    by exact (proj2 (pf_ap (bool_sub ps)) R HR (fun x _ => Hpfs x) (fun q _ => ltac:(rewrite Hu2; exact I))).
  assert (AR0 : atR n R0).
  { split; [ intros x Hx; exact (proj1 AR x (Hftv x Hx)) | intros q Hq; exact (proj2 AR q (Hfrv q Hq)) ]. }
  assert (PR0 : psAr Sg R0).
  { refine (proj2 (psA_pull Sg Sg (bool_sub ps)) R HR PR _ _).
    - intros x _. rewrite <- (A0t x). refine (conj (teq_refl _) _).
      destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    - intros q _. rewrite Hu2. exact I. }
  assert (Hnot0 : r `notin` frv_row R0) by (intros H; exact (Hnot (Hfrv r H))).
  destruct (bind_row0_unfold_gen D r R n s D' n' E) as (sr & D1 & n1 & s' & Er & Ec & Es).
  fold ps in Er, Ec, Es.
  assert (Holdr : forall q, In q (AtomSetImpl.elements (frv_fld_row R0)) -> old n q)
    by (intros q Hq; apply (proj2 AR0); apply frv_fld_row_sub; apply in_elts; exact Hq).
  assert (Rsr : RenN n n1 sr) by exact (RenN_push_r _ _ _ _ _ _ _ Er Holdr).
  destruct (push_sort_r_facts _ _ _ _ _ _ _ Er Holdr) as (Q1 & _ & Q3 & Q4 & Q5 & _ & _).
  assert (Hrsr : rren sr) by exact (conj Q1 Q5).
  assert (Hae1 : DrowA D1) by exact (push_sort_r_drowA _ _ _ _ _ _ _ Er (proj1 Hae) (proj1 Hae r)).
  assert (Hcase : exists sq D0 n0, rren sq /\ RenN n1 n0 sq /\ DrowA D0 /\ (forall y, D0 y = D1 y) /\
            sR sq r = row_Var r /\ bind_row_fin r (apR sr R0) sq D0 n0 = Some (s', D', n') /\
            exists gq, LInvR n1 sq gq).
  { assert (Ec0 : bind_row_core D1 r (apR sr R0) n1 = Some (s', D', n')) by exact Ec.
    unfold bind_row_core in Ec0.
    destruct (occR r (apR sr R0)) eqn:Eo; [ discriminate Ec0 | ].
    destruct (row_tail (apR sr R0)) as [q|] eqn:Et.
    - assert (Hqr : q <> r).
      { intros ->. pose proof (row_tail_in _ _ Et) as Hin. unfold occR in Eo.
        apply Bool.orb_false_iff in Eo as [Eo _]. apply AtomSetFacts.not_mem_iff in Eo. exact (Eo Hin). }
      exists (sbR q (row_Var (ea n1))), (rupd D1 (ea n1) (rk_join (drk D1 r) (drk D1 q))), (S n1).
      refine (conj (rren_sbR q (ea n1)) (conj (RenN_tail n1 q)
               (conj (DrowA_rupd _ _ _ Hae1 (DrowA_join D1 r q Hae1)) (conj (fun y => eq_refl)
               (conj _ (conj Ec0 (ex_intro _ _ (LInvR_tail n1 q)))))))).
      cbn [sR sbR]. destruct (Atom.eq_dec r q) as [Erq|_]; [ exfalso; exact (Hqr (eq_sym Erq)) | reflexivity ].
    - exists sid, D1, n1.
      exact (conj rren_sid (conj (RenN_id n1) (conj Hae1 (conj (fun y => eq_refl) (conj eq_refl
               (conj Ec0 (ex_intro _ _ (LInvR_fix n1 sid (fun q => eq_refl))))))))). }
  destruct Hcase as (sq & D0 & n0 & Hrsq & Rsq & Hae0 & HD0 & Hsqr & Ef & gq & Lgq).
  destruct (bind_row_fin_unfold _ _ _ _ _ _ _ _ Ef) as (sp & Epp & Es').
  assert (Holdp : forall c, In c (AtomSetImpl.elements (ftv_fld_row (apR sq (apR sr R0)))) -> old n0 c).
  { intros c Hc. apply in_elts in Hc. apply ftv_fld_row_sub in Hc.
    rewrite (proj2 (ftv_rren sq Hrsq)), (proj2 (ftv_rren sr Hrsr)) in Hc.
    exact (old_le n n0 c (Nat.le_trans _ _ _ (proj1 Rsr) (proj1 Rsq)) (proj1 AR0 c Hc)). }
  assert (Rsp : RenN n0 n' sp) by exact (RenN_push _ _ _ _ _ _ _ Epp Holdp).
  assert (Hae' : DrowA D') by exact (push_sort_drowA _ _ _ _ _ _ _ Epp Hae0 (Hae0 r)).
  assert (Rsr' : RenN n n1 (scomp sr sid)) by exact (RenN_comp _ _ _ _ _ (RenN_id n) Rsr).
  assert (Rspq : RenN n1 n' (scomp sp sq)) by exact (RenN_comp _ _ _ _ _ Rsq Rsp).
  assert (Rho : RenN n n' (scomp (scomp sp sq) (scomp sr sid))) by exact (RenN_comp _ _ _ _ _ Rsr' Rspq).
  assert (HR1 : apR sp (apR sq (apR sr R0)) = apR (scomp (scomp sp sq) (scomp sr sid)) R0).
  { rewrite <- apR_comp, <- apR_comp, <- apR_comp, apR_id. reflexivity. }
  rewrite HR1 in Es'.
  set (rho := scomp (scomp sp sq) (scomp sr sid)) in *.
  assert (Hs : s = scomp (scomp (sbR r (apR rho R0)) (scomp sp sq)) (scomp sr (bool_sub ps))).
  { rewrite Es, Es'. reflexivity. }
  assert (HsT : forall x, sT s x = apT (sbR r (apR rho R0)) (apT (scomp sp sq) (apT sr (sT (bool_sub ps) x)))).
  { intros x. rewrite Hs, sT_comp3. reflexivity. }
  assert (Hrho : forall x, sT rho x = apT (scomp sp sq) (apT sr (typ_Var x))) by (intros x; reflexivity).
  assert (RS : RenShape rho).
  { exact (RenShape_comp _ _ (RenShape_comp _ _ RenShape_sid (RenShape_push_r _ _ _ _ _ _ _ Er Holdr))
             (RenShape_comp _ _ (RenShape_of_rren sq Hrsq) (RenShape_push _ _ _ _ _ _ _ Epp Holdp))). }
  assert (Hrr : sR rho r = row_Var r).
  { assert (Hsr0 : sR sr r = row_Var r).
    { apply Q4. intros Hin. apply Hnot0. apply frv_fld_row_sub. apply in_elts. exact Hin. }
    destruct (push_sort_facts _ _ _ _ _ _ _ Epp Holdp) as (P1sp & _).
    change (apR (scomp sp sq) (apR sr (row_Var r)) = row_Var r).
    change (apR sr (row_Var r)) with (sR sr r). rewrite Hsr0.
    change (apR sp (sR sq r) = row_Var r). rewrite Hsqr. exact (P1sp r). }
  assert (Erho : forall Y, apT rho Y = apT (scomp sp sq) (apT sr Y)).
  { intros Y. change (apT (scomp (scomp sp sq) (scomp sr sid)) Y = apT (scomp sp sq) (apT sr Y)).
    rewrite <- (apT_comp (scomp sp sq) (scomp sr sid)), <- (apT_comp sr sid), apT_id. reflexivity. }
  assert (ET : forall x, sT s x = sT (scomp (scomp (sbR r (apR rho R0)) rho) (bool_sub ps)) x).
  { intros x. rewrite HsT.
    change (sT (scomp (scomp (sbR r (apR rho R0)) rho) (bool_sub ps)) x)
      with (apT (scomp (sbR r (apR rho R0)) rho) (sT (bool_sub ps) x)).
    rewrite <- (apT_comp _ rho), Erho. reflexivity. }
  exists s, D', n', S2, rho. refine (conj (bind_row_of0 _ _ _ _ _ E) _).
  assert (Hsx : forall x, old n x -> sT s x = apT (sbR r (apR rho R0)) (sT rho x) \/ sT s x = typ_Bool).
  { intros x _. destruct (in_dec Atom.eq_dec x ps) as [Hin|Hin].
    - right. rewrite HsT, (bool_sub_in ps x Hin). reflexivity.
    - left. rewrite HsT, (bool_sub_out ps x Hin), Hrho. reflexivity. }
  assert (Hsxf : forall x, x `in` ftv_row R0 -> sT s x = apT (sbR r (apR rho R0)) (sT rho x)).
  { intros x Hx. destruct (in_dec Atom.eq_dec x ps) as [Hin|Hin].
    - exfalso. exact (bs_ftv_out ps x R Hin Hx).
    - rewrite HsT, (bool_sub_out ps x Hin), Hrho. reflexivity. }
  assert (Hsr : forall q, sR s q = apR (sbR r (apR rho R0)) (sR rho q)).
  { intros q. rewrite Hs, sR_comp3. change (sR (scomp (scomp sp sq) (scomp sr (bool_sub ps))) q) with
      (apR (scomp sp sq) (apR sr (sR (bool_sub ps) q))).
    rewrite bool_sub_R. reflexivity. }
  destruct (pkg_close_RD Sg S2 n n' r R0 rho s Rho Hr HR0 AR0 PR0 Hnot0 Hsx Hsxf Hsr
              (fun x Hx => teq_teqD DT _ _ (Fx x Hx)) Fr) as (Ct & Cr).
  assert (HNN : NNA D' S2).
  { intros y Hy R'.
    destruct (push_sort_sortsA _ _ _ _ _ _ _ Epp y) as [H1|H1].
    2: { rewrite H1 in Hy. destruct (Hae0 r) as [E1|E1]; rewrite E1 in Hy; destruct Hy as [Ez|Ez]; discriminate Ez. }
    rewrite H1, (HD0 y) in Hy. change (NQ (dsort D1 y)) in Hy. rewrite Q3 in Hy.
    change (NQ (D y)) in Hy.
    pose proof (nq_oldA D n y Hd Hy) as Hyo.
    assert (Hyn : ~ In y ps).
    { intros Hin. pose proof (proj1 Hk y) as Hs0. rewrite (Hps y Hin) in Hs0.
      destruct Hy as [E1|E1]; rewrite E1 in Hs0; simpl in Hs0;
        destruct Hs0 as [E2|E2]; discriminate E2. }
    assert (Hyo0 : old n0 y) by exact (old_le n n0 y (Nat.le_trans _ _ _ (proj1 Rsr) (proj1 Rsq)) Hyo).
    assert (Hspy : sT sp y = typ_Var y).
    { refine (push_sort_keepsA _ _ _ _ _ _ _ Epp y _ Hyo0).
      assert (HD1y : NQ (D1 y)) by (change (NQ (dsort D1 y)); rewrite Q3; exact Hy).
      rewrite (HD0 y). destruct HD1y as [Ez|Ez]; rewrite Ez; destruct (Hae0 r) as [E1|E1]; rewrite E1; reflexivity. }
    assert (Hsy : sT s y = typ_Var y).
    { rewrite HsT, (bool_sub_out ps y Hyn).
      change (apT (sbR r (apR rho R0)) (apT (scomp sp sq) (apT sr (typ_Var y))) = typ_Var y).
      change (apT sr (typ_Var y)) with (sT sr y). rewrite (proj1 Hrsr y).
      change (apT (scomp sp sq) (typ_Var y)) with (sT (scomp sp sq) y).
      change (sT (scomp sp sq) y) with (apT sp (sT sq y)). rewrite (proj1 Hrsq y).
      change (apT sp (typ_Var y)) with (sT sp y). rewrite Hspy. reflexivity. }
    pose proof (Fx y Hyo) as F. rewrite Hsy in F.
    exact (teqD_not_record _ _ _ (teq_teqD DT _ _ F) (proj2 Hae y Hy) R'). }
  destruct (bind_row_sound D r R n s D' n' (bind_row_of0 _ _ _ _ _ E) Hev HeR) as (_ & _ & Hg).
  pose proof (GoodU_Good _ _ _ _ _ Hd Hg) as HG.
  assert (LR0 : ldR D Sg R0).
  { refine (proj2 (ldT_ap DT D D Sg Sg (bool_sub ps) _) R HR LR _ _).
    - intros q. rewrite (bool_sub_R ps q). exact (rkok_self D q).
    - intros x _. rewrite <- (A0t x). refine (conj (teqD_refl _ _) _).
      destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    - intros q _. rewrite Hu2. exact I. }
  assert (FR0 : afr DT Sg R0).
  { refine (proj2 (af_pullD DT Sg Sg (bool_sub ps)) R HR FR _ _).
    - intros x _. rewrite <- (A0t x). refine (conj (teqD_refl _ _) _).
      destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    - intros q _. rewrite <- (A0r q). refine (conj (reqD_refl _ _) _). rewrite Hu2. exact I. }
  destruct (ld_close_RD D D' Sg S2 n n' r R0 rho s Rho Hr HR0 AR0 Hnot0 (Good_rkres _ _ _ _ _ HG) LR0 FR0
              Hsx Hsxf Hsr (fun x Hx => teq_teqD DT _ _ (Fx x Hx)) Fr)
    as ((Lx & Lq) & (Ax & Aq)).
  assert (ER : forall q, sR s q = sR (scomp (scomp (sbR r (apR rho R0)) rho) (bool_sub ps)) q).
  { intros q. rewrite Hsr.
    change (sR (scomp (scomp (sbR r (apR rho R0)) rho) (bool_sub ps)) q)
      with (apR (scomp (sbR r (apR rho R0)) rho) (sR (bool_sub ps) q)).
    rewrite bool_sub_R. reflexivity. }
  assert (LI : exists f g, LInvT n rho f /\ LInvR n rho g).
  { destruct (push_sort_linv _ _ _ _ _ _ _ Epp Holdp) as (fp & Lp).
    destruct (push_sort_r_linv _ _ _ _ _ _ _ Er Holdr) as (g2 & L2).
    destruct (push_sort_facts _ _ _ _ _ _ _ Epp Holdp) as (P1sp & _).
    exists (fun y => (fun y => y) ((fun y => (fun y => y) (fp y)) y)),
           (fun y => (fun q => q) (g2 ((fun y => gq ((fun q => q) y)) y))). split.
    - refine (LInvT_comp n n1 (scomp sr sid) (scomp sp sq) (fun y => y) _ Rsr' (LInvT_fix n _ _)
                (LInvT_comp n1 n0 sq sp (fun y => y) fp Rsq (LInvT_fix n1 sq (proj1 Hrsq)) Lp)).
      intros x. change (apT sr (typ_Var x) = typ_Var x). exact (Q1 x).
    - exact (LInvR_comp n n1 (scomp sr sid) (scomp sp sq) _ _ Rsr'
               (LInvR_comp n n sid sr (fun q => q) g2 (RenN_id n) (LInvR_fix n sid (fun q => eq_refl)) L2)
               (LInvR_comp n1 n0 sq sp gq (fun q => q) Rsq Lgq (LInvR_fix n0 sp P1sp))). }
  assert (FX : forall x, x `notin` ftv_fld_row R0 -> sT rho x = typ_Var x).
  { intros x Hx. rewrite Hrho. change (apT sr (typ_Var x)) with (sT sr x). rewrite (proj1 Hrsr x).
    change (apT sp (sT sq x) = typ_Var x). rewrite (proj1 Hrsq x).
    destruct (push_sort_facts _ _ _ _ _ _ _ Epp Holdp) as (_ & _ & P3 & _). apply P3.
    intros Hin. apply in_elts in Hin. apply Hx.
    exact (proj2 (ftv_fld_rren sr Hrsr) _ x (proj2 (ftv_fld_rren sq Hrsq) _ x Hin)). }
  refine (conj _ (conj Rho (conj RS (conj Hrr (conj HR0 (conj AR0 (conj Hnot0 (conj ET (conj ER (conj LI FX)))))))))).
  exact (conj (conj (conj Hl (conj Hd' (conj (DsrtA_DrowW _ _ (conj Hae' HNN)) (conj Hk' (conj Ct (conj Cr Cv))))))
              (conj (Good_kres _ _ _ _ _ HG) (conj (Good_rkres _ _ _ _ _ HG) (conj Lx Lq)))) (conj Ax (conj Aq (conj Hae' HNN)))).
Qed.

End Sorted.
