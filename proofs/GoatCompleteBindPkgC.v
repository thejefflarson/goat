(* Completeness of algorithm W, stage 7.8bd: the bind step carries the cut hypothesis
   (docs/design/phase7-proof-plan.md, stages 7.8bb to 7.8bd).

   [PkgC_bind_propE]: [bind_prop] returns the package [PkgC] for a type variable bound to a
   type, given that the reachability predicate is closed under the step.  The closure is the
   ratified explicit hypothesis: a type (row) reachable at the extension is the image under
   the step of one reachable, before the renaming, after the binding.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteCut.
Require Import Goat.GoatCompleteBindStep.
Require Import Goat.GoatCompletePkgC.
Require Import Goat.GoatCompleteProdE.
Require Import Stdlib.Lists.List.

Section BindC.

Variable DT : denv.
Variable RC : reach.

Lemma PkgC_bind_propE : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> na T = true -> ldT D Sg T -> EvT (typ_Var a) -> EvT T ->
  (forall v, T <> typ_Var v) -> a `notin` ftv_typ T ->
  teqD DT (sT Sg a) (apT Sg T) ->
  (forall n' rho, RenN n n' rho -> RenShape rho -> sT rho a = typ_Var a ->
     (forall T'', rcT RC n' T'' ->
        exists T0, T'' = apT (scomp (sbT a (apT rho T)) rho) T0 /\
          rcT RC n (apT (sbT a T) T0) /\ pf T0 /\ atT n T0) /\
     (forall R'', rcR RC n' R'' ->
        exists R0, R'' = apR (scomp (sbT a (apT rho T)) rho) R0 /\
          rcR RC n (apR (sbT a T) R0) /\ prf R0 /\ atR n R0)) ->
  exists s D' n' S2, bind_prop D a T n = Some (s, D', n') /\ PkgC DT RC D Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT Hna LT Hea HeT Hv Hocc Heq Hcl.
  destruct (pkg_bind_propE DT D Sg a T n Hd Hs Hk Ha HT AT PT FT Hna LT Hea HeT Hv Hocc Heq)
    as (s & D' & n' & S2 & rho & E & Pk & Rr & Rs & Ra & Es).
  exists s, D', n', S2. refine (conj E (conj Pk _)). intros Hc.
  destruct (proj1 (proj1 Pk)) as (_ & _ & _ & _ & Hx & Hq & _).
  assert (HX : forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x)))
    by (intros x Hox; exact (proj2 (proj2 (proj2 (Hx x Hox))))).
  assert (HQ : forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q)))
    by (intros q Hoq; exact (proj2 (proj2 (proj2 (Hq q Hoq))))).
  destruct (Hcl n' rho Rr Rs Ra) as (HclT & HclR).
  pose proof (bind_shape_T DT RC n n' rho a T Rr Ra Ha HT AT Hocc) as BS.
  rewrite Es in HX, HQ.
  split.
  - intros a'' T'' _ _ _ Hrc Hin Heq2 p Hp.
    exact (cut_step_T DT RC n n' Sg S2 rho _ _ Rr Rs BS HX HQ Hc HclT a'' T'' Hrc Heq2 p Hp).
  - intros r'' R'' _ _ _ Hrc Hin Heq2 p Hp.
    exact (cut_step_R DT RC n n' Sg S2 rho _ _ Rr Rs BS HX HQ Hc HclR r'' R'' Hrc Heq2 p Hp).
Qed.

(* The cut transfer of a step from its [PkgF] and the shape of its binding. *)
Lemma PkgC_of_shape : forall D Sg n s D' n' S2 rho u,
  PkgF DT D Sg n s D' n' S2 -> RenN n n' rho -> RenShape rho -> BindShape n rho s u ->
  StepClosure RC n n' s u -> PkgC DT RC D Sg n s D' n' S2.
Proof.
  intros D Sg n s D' n' S2 rho u Pk Rr Rs BS Cl. refine (conj Pk _).
  destruct (proj1 (proj1 Pk)) as (_ & _ & _ & _ & Hx & Hq & _).
  exact (cut_step DT RC n n' Sg S2 rho s u Rr Rs BS
           (fun x Hox => proj2 (proj2 (proj2 (Hx x Hox)))) (fun q Hoq => proj2 (proj2 (proj2 (Hq q Hoq)))) Cl).
Qed.

Lemma bs_fix_T : forall b a T2, BPre b -> (forall x, x `in` ftv_typ T2 -> sT b x = typ_Var x) ->
  (forall T0 x, x `in` ftv_typ (apT (sbT a T2) (apT b T0)) -> sT b x = typ_Var x) /\
  (forall R0 x, x `in` ftv_row (apR (sbT a T2) (apR b R0)) -> sT b x = typ_Var x).
Proof.
  intros b a T2 Hb Hfix. apply (BPre_fix b (sbT a T2) Hb).
  - intros y x Hx. change (x `in` ftv_typ (if Atom.eq_dec y a then T2 else typ_Var y)) in Hx.
    destruct (Atom.eq_dec y a); [ right; exact (Hfix x Hx) | ].
    cbn [ftv_typ] in Hx. apply AtomSetFacts.singleton_iff in Hx. left. symmetry. exact Hx.
  - intros q x Hx. change (x `in` ftv_row (row_Var q)) in Hx. cbn [ftv_row] in Hx. fsetdec.
Qed.

Lemma bs_fix_R : forall b r R0, BPre b -> (forall x, x `in` ftv_row R0 -> sT b x = typ_Var x) ->
  (forall T0 x, x `in` ftv_typ (apT (sbR r R0) (apT b T0)) -> sT b x = typ_Var x) /\
  (forall R1 x, x `in` ftv_row (apR (sbR r R0) (apR b R1)) -> sT b x = typ_Var x).
Proof.
  intros b r R0 Hb Hfix. apply (BPre_fix b (sbR r R0) Hb).
  - intros y x Hx. change (x `in` ftv_typ (typ_Var y)) in Hx.
    cbn [ftv_typ] in Hx. apply AtomSetFacts.singleton_iff in Hx. left. symmetry. exact Hx.
  - intros q x Hx. change (x `in` ftv_row (if Atom.eq_dec q r then R0 else row_Var q)) in Hx.
    destruct (Atom.eq_dec q r); [ exact (Hfix x Hx) | cbn [ftv_row] in Hx; fsetdec ].
Qed.

(* A row variable bound by [bind_row], after [bind_row0] decides the presence variables of
   the entries its kind lacks ([b]). *)
Lemma PkgC_bind_rowE : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  r `notin` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  (forall n' rho, RenN n n' rho -> RenShape rho -> sR rho r = row_Var r ->
     StepClosure RC n n'
       (scomp (scomp (sbR r (apR rho (apR (bool_sub (abs_vars (drk D r) R)) R))) rho) (bool_sub (abs_vars (drk D r) R)))
       (scomp (sbR r (apR (bool_sub (abs_vars (drk D r) R)) R)) (bool_sub (abs_vars (drk D r) R)))) ->
  exists s D' n' S2, bind_row D r R n = Some (s, D', n') /\ PkgC DT RC D Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hnot Heq Hcl.
  destruct (pkg_bind_rowE DT D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hnot Heq)
    as (s & D' & n' & S2 & rho & E & Pk & Rr & Rs & Rrr & P0 & A0 & N0 & ET & ER).
  exists s, D', n', S2. refine (conj E _).
  set (b := bool_sub (abs_vars (drk D r) R)) in *.
  set (R0 := apR b R) in *.
  assert (Hb : BPre b) by exact (BPre_bs _).
  destruct (bs_fix_R b r R0 Hb (fun x Hx => proj1 (proj2 (BPre_ftv b Hb) R x Hx))) as (FxT & FxR).
  assert (BS : BindShape n rho s (scomp (sbR r R0) b)).
  { refine (BindShape_ext _ _ _ _ _ ET ER _).
    refine (bind_shape_pre n rho _ (sbR r R0) b _ (bind_shape_R DT RC n n' rho r R0 Rr Rrr Hr P0 A0 N0) Hb FxT FxR _ _).
    - intros x. reflexivity.
    - intros q. change (apR (scomp (sbR r (apR rho R0)) rho) (sR b q) = sR (scomp (sbR r (apR rho R0)) rho) q).
      unfold b. rewrite bool_sub_R. reflexivity. }
  exact (PkgC_of_shape D Sg n s D' n' S2 rho _ Pk Rr Rs BS (StepClosure_ext _ _ _ _ _ _ ET ER (Hcl n' rho Rr Rs Rrr))).
Qed.

(* The cut route of a row variable: [bind_row_nf] decides the cut presence variables, then
   [bind_row] binds the normal form. *)
Lemma PkgC_bind_rowE3 : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  rocc_ex_row r R = false -> (forall p, In p (rocc_pres_row r R) -> sT Sg p = typ_Bool) ->
  r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  (let R2 := nfR D (apR (bool_sub (cut_vars D r R)) R) in
   let b := scomp (bool_sub (abs_vars (drk D r) R2)) (bool_sub (cut_vars D r R)) in
   forall n' rho, RenN n n' rho -> RenShape rho -> sR rho r = row_Var r ->
     StepClosure RC n n'
       (scomp (scomp (sbR r (apR rho (apR (bool_sub (abs_vars (drk D r) R2)) R2))) rho) b)
       (scomp (sbR r (apR (bool_sub (abs_vars (drk D r) R2)) R2)) b)) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgC DT RC D Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hex Hrp Hin Heq Hcl.
  destruct (pkg_bind_rowE3 DT D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hex Hrp Hin Heq)
    as (s & D' & n' & S2 & rho & E & Pk & Rr & Rs & Rrr & Hrest).
  cbv zeta in Hcl, Hrest. destruct Hrest as (P0 & A0 & N0 & ET & ER).
  exists s, D', n', S2. refine (conj E _).
  set (b1 := bool_sub (cut_vars D r R)) in *.
  set (R2 := nfR D (apR b1 R)) in *.
  set (b2 := bool_sub (abs_vars (drk D r) R2)) in *.
  set (R0 := apR b2 R2) in *.
  assert (Hb : BPre (scomp b2 b1)) by exact (BPre_comp _ _ (BPre_bs _) (BPre_bs _)).
  assert (Hfix : forall x, x `in` ftv_row R0 -> sT (scomp b2 b1) x = typ_Var x).
  { intros x Hx. destruct (proj2 (BPre_ftv b2 (BPre_bs _)) R2 x Hx) as (E2 & Hx2).
    pose proof (proj2 (nf_ftv_sub D) _ x Hx2) as Hx1.
    destruct (proj2 (BPre_ftv b1 (BPre_bs _)) R x Hx1) as (E1 & _).
    change (apT b2 (sT b1 x) = typ_Var x). rewrite E1. exact E2. }
  destruct (bs_fix_R (scomp b2 b1) r R0 Hb Hfix) as (FxT & FxR).
  assert (BS : BindShape n rho s (scomp (sbR r R0) (scomp b2 b1))).
  { refine (BindShape_ext _ _ _ _ _ ET ER _).
    refine (bind_shape_pre n rho _ (sbR r R0) (scomp b2 b1) _ (bind_shape_R DT RC n n' rho r R0 Rr Rrr Hr P0 A0 N0) Hb FxT FxR _ _).
    - intros x. reflexivity.
    - intros q. change (apR (scomp (sbR r (apR rho R0)) rho) (apR b2 (sR b1 q)) = sR (scomp (sbR r (apR rho R0)) rho) q).
      unfold b1. rewrite bool_sub_R. change (apR b2 (row_Var q)) with (sR b2 q).
      unfold b2. rewrite bool_sub_R. reflexivity. }
  exact (PkgC_of_shape D Sg n s D' n' S2 rho _ Pk Rr Rs BS (StepClosure_ext _ _ _ _ _ _ ET ER (Hcl n' rho Rr Rs Rrr))).
Qed.

(* The spine route of a row variable: the step is a presence decision, the extension the
   old substitution. *)
Lemma PkgC_bind_rowE2E : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> prf R -> psAr Sg R -> spine_lacks D r R ->
  (forall p, In p (rocc_pres_row r R) -> sT Sg p = typ_Bool) ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s, bind_rowD D r R n = Some (s, D, n) /\ PkgC DT RC D Sg n s D n Sg.
Proof.
  intros D Sg r R n Hd Hs Hk HR PR Hsp Hrp Heq.
  destruct (pkg_bind_rowE2E DT D Sg r R n Hd Hs Hk HR PR Hsp Hrp Heq) as (s & E & Pk).
  exists s. exact (conj E (PkgC_same DT RC D Sg n s D Pk)).
Qed.

(* The cut route of a type variable: [bind_prop_nf] decides the cut presence variables
   ([b]), then [bind_prop] binds the normal form [T2]. *)
Lemma PkgC_bind_propE2 : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> ra T -> EvT (typ_Var a) -> EvT T ->
  occ_ex a T = false -> (forall p, In p (occ_pres a T) -> sT Sg p = typ_Bool) ->
  a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  (let b := bool_sub (occ_pres a T) in
   let T2 := nfT D (apT b T) in
   forall n' rho, RenN n n' rho -> RenShape rho -> sT rho a = typ_Var a ->
     StepClosure RC n n' (scomp (scomp (sbT a (apT rho T2)) rho) b) (scomp (sbT a T2) b)) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgC DT RC D Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT LT HRA Hea HeT Hex Hps Hin Heq Hcl.
  destruct (pkg_bind_propE2 DT D Sg a T n Hd Hs Hk Ha HT AT PT FT LT HRA Hea HeT Hex Hps Hin Heq)
    as (s & D' & n' & S2 & rho & E & Pk & Rr & Rs & Ra & HT2 & AT2 & Hocc2 & Es).
  cbv zeta in Hcl.
  exists s, D', n', S2. refine (conj E _).
  set (b := bool_sub (occ_pres a T)) in *.
  set (T2 := nfT D (apT b T)) in *.
  assert (Hb : BPre b) by exact (BPre_bs _).
  assert (Hfix : forall x, x `in` ftv_typ T2 -> sT b x = typ_Var x)
    by (intros x Hx; exact (proj1 (proj1 (BPre_ftv b Hb) T x (proj1 (nf_ftv_sub D) _ x Hx)))).
  destruct (bs_fix_T b a T2 Hb Hfix) as (FxT & FxR).
  assert (BS : BindShape n rho s (scomp (sbT a T2) b)).
  { refine (bind_shape_pre n rho _ (sbT a T2) b s (bind_shape_T DT RC n n' rho a T2 Rr Ra Ha HT2 AT2 Hocc2) Hb FxT FxR _ _).
    - intros x. rewrite Es. reflexivity.
    - intros q. rewrite Es. change (apR (scomp (sbT a (apT rho T2)) rho) (sR b q) = sR (scomp (sbT a (apT rho T2)) rho) q).
      unfold b. rewrite bool_sub_R. reflexivity. }
  subst s.
  exact (PkgC_of_shape D Sg n _ D' n' S2 rho _ Pk Rr Rs BS (Hcl n' rho Rr Rs Ra)).
Qed.

End BindC.
