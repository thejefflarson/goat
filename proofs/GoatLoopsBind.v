(* The bind leaves with their cut premise read off the program's loops
   (docs/design/phase7-proof-plan.md, 7.8bf as amended by 7.8bl, slice S4):
   [cut_sim] and [rcut_sim] (GoatLoopsSim.v) supply it.  Each leaf also returns
   its step as a [Ptw] step for every map under which one generator term
   simulates both sides ([XT]/[XR], through [Ptw_bindT]/[Ptw_bindR], 7.8bn). *)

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
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteProdE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsCut.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsBindPtw.
Require Import Goat.GoatCompleteCutRe.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteBindRow.
Require Import Stdlib.Lists.List.

Section Bs.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* Deciding presence atoms absent keeps the simulation at the same map. *)
Lemma bs_transfer : forall (D : denv) Sg ps PA ht hr, (forall p, In p ps -> PA p) ->
  (forall T G, hsim E ht hr D DT Sd Sr Sg G T -> Pos PA T ->
     hsim E ht hr D DT Sd Sr Sg G (apT (bool_sub ps) T) /\ Pos PA (apT (bool_sub ps) T)) /\
  (forall R X, hsimR E ht hr D DT Sd Sr Sg X R -> PosR PA R ->
     hsimR E ht hr D DT Sd Sr Sg X (apR (bool_sub ps) R) /\ PosR PA (apR (bool_sub ps) R)).
Proof.
  intros D Sg ps PA ht hr Hps.
  assert (Hout : forall x, ~ PA x -> sT (bool_sub ps) x = typ_Var x)
    by (intros x Hn; apply bool_sub_out; intros Hin; exact (Hn (Hps x Hin))).
  destruct (hsim_ap E DT Sd Sr ht ht hr hr D D Sg Sg (bool_sub ps) (fun x => ~ PA x) (fun _ => True) PA Hub)
    as [AT AR].
  - intros x Hn. rewrite (Hout x Hn). apply sT_refl.
  - intros q _. rewrite bool_sub_R. cbn [hsimR]. intros m _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
  - intros q m _ Hm. rewrite bool_sub_R. exact Hm.
  - intros p Hp. unfold PresImg. destruct (in_dec Atom.eq_dec p ps) as [Hin|Hin].
    + left. exact (bool_sub_in ps p Hin).
    + right. right. exists p. exact (conj (bool_sub_out ps p Hin) (conj (sT_refl _ _) (teqD_refl _ _))).
  - destruct (tok_ap (fun x => ~ PA x) (fun _ => True) PA (fun x => ~ PA x) (fun _ => True) PA (bool_sub ps))
      as [TT TR].
    + intros x Hn. rewrite (Hout x Hn). exact Hn.
    + intros q _. rewrite bool_sub_R. exact I.
    + intros p Hp. destruct (bool_sub_T_cases ps p) as [Ep|Ep]; rewrite Ep; [ exact Hp | exact I ].
    + split; [ intros T G H O; exact (conj (AT T G H O) (TT T O)) | intros R X H O; exact (conj (AR R X H O) (TR R O)) ].
Qed.

(* A type variable bound through the first route, a type it does not occur in. *)
Lemma pkg_bind_propE_X : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> EvT (typ_Var a) -> EvT T ->
  (forall v, T <> typ_Var v) -> a `notin` ftv_typ T ->
  teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    XT E DT Sd Sr D Sg n s D' S2 (typ_Var a) T.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT LT Hea HeT Hv Hocc Heq.
  destruct (pkg_bind_propE DT D Sg a T n Hd Hs Hk Ha HT AT PT FT LT Hea HeT Hv Hocc Heq)
    as (s & D' & n' & S2 & rho & Eb & Pk & Rr & _ & Ra & Es & (f & g & Lf & Lg) & FX).
  exists s, D', n', S2. refine (conj (bind_propD_of _ _ _ _ _ Eb) (conj Pk _)).
  intros ht hr PA G H1 H2 O1 O2. cbn [hsim] in H1. unfold Pos in O1. cbn [tok] in O1.
  exists (fun y => ht (f y)), (fun q => hr (g q)), (fun p => PA p /\ old n p).
  refine (Ptw_bindT E DT Sd Sr Hub D PA ht hr n Sg a T rho f g (bool_sub nil) s D' n' S2 n' Pk _ _
            (Bs_bool_sub PA nil (fun p H => match H with end)) (fun x _ => eq_refl) Rr Lf Lg Ra _ Ha O1
            (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) T G (ht a) H2 H1) O2 AT).
  - intros x. rewrite Es. reflexivity.
  - intros q. rewrite Es. reflexivity.
  - intros p _ Hp. apply FX. exact (proj1 (tok_fld (fun x => ~ PA x) (fun _ => True) PA p (fun H => H Hp)) T HT O2).
Qed.

(* A row variable bound through the first route, a row it does not occur in.  The
   variable's own generator row reads the bound row at the labels the variable does not
   lack, and the bind's kind check gives that every label it lacks the bound row lacks. *)
Lemma pkg_bind_rowE_X : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  r `notin` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    XR E DT Sd Sr D Sg n s D' S2 (row_Var r) R.
Proof.
  intros D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hnot Hreq.
  destruct (pkg_bind_rowE DT D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hnot Hreq)
    as (s & D' & n' & S2 & rho & Eb & Pk & Rr & _ & Rrr & P0 & A0 & N0 & ET & ER & (f & g & Lf & Lg) & FX).
  exists s, D', n', S2. refine (conj (bind_rowD_of _ _ _ _ _ Eb) (conj Pk _)).
  intros ht hr PA GR H1 H2 O1 O2.
  set (ps := abs_vars (drk D r) R) in *.
  assert (Hps : forall p, In p ps -> PA p) by (intros p Hp; exact (abs_vars_tok _ _ _ _ R p Hp O2)).
  destruct (proj2 (bs_transfer D Sg ps PA ht hr Hps) R GR H2 O2) as [HR0 OR0].
  exists (fun y => ht (f y)), (fun q => hr (g q)), (fun p => PA p /\ old n p).
  refine (Ptw_bindR E DT Sd Sr Hub D PA ht hr n Sg r _ rho f g (bool_sub ps) s D' n' S2 n' GR Pk ET ER
            (Bs_bool_sub PA ps Hps) _ Rr Lf Lg Rrr _ Hr N0 H1 HR0 OR0 A0).
  - intros x Hx. apply bool_sub_out. intros Hin. exact (bs_ftv_out DT ps x R Hin Hx).
  - intros p _ Hp. apply FX. exact (proj2 (tok_fld (fun x => ~ PA x) (fun _ => True) PA p (fun H => H Hp)) _ P0 OR0).
Qed.

(* Deciding presence atoms absent as a whole step. *)
Lemma XR_bs : forall (D : denv) Sg n ps R1 R2,
  (forall PA, PosR PA R1 -> PosR PA R2 -> forall p, In p ps -> PA p) ->
  XR E DT Sd Sr D Sg n (bool_sub ps) D Sg R1 R2.
Proof.
  intros D Sg n ps R1 R2 H ht hr PA GR _ _ O1 O2. exists ht, hr, PA.
  exact (Ptw_bs E DT Sd Sr D PA ht hr n Sg ps (H PA O1 O2)).
Qed.

End Bs.

Section Leaves.

Variable E : geqs.
Variable ht : atom -> gty.
Variable hr : atom -> grow.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hcut : forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool.
Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Lemma pkg_bind_propE2_loops : forall (D : denv) Sg a T n G,
  gsimT (ax_live E) G (ht a) -> hsim E ht hr D DT Sd Sr Sg G T -> gok a T ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> ra T -> EvT (typ_Var a) -> EvT T ->
  occ_ex a T = false -> a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    XT E DT Sd Sr D Sg n s D' S2 (typ_Var a) T.
Proof.
  intros D Sg a T n G H1 HT GT Hd Hs Hk Ha HTf AT PsT FT LT HRA Hea HeT Hex Hin Heq.
  destruct (pkg_bind_propE2 DT D Sg a T n Hd Hs Hk Ha HTf AT PsT FT LT HRA Hea HeT Hex
              (cut_sim E ht hr D DT Sd Sr Sg Hub a T G Hcut H1 HT GT) Hin Heq)
    as (s & D' & n' & S2 & rho & Eb & Pk & Rr & _ & Ra & HT2 & AT2 & _ & Es & (f & g & Lf & Lg) & FX).
  exists s, D', n', S2. refine (conj Eb (conj Pk _)).
  intros ht0 hr0 PA G0 H01 H02 O1 O2. cbn [hsim] in H01. unfold Pos in O1. cbn [tok] in O1.
  set (ps := occ_pres a T) in *.
  assert (Hps : forall p, In p ps -> PA p)
    by (intros p Hp; exact (proj1 (occ_pres_tok (fun x => ~ PA x) (fun _ => True) PA a) T p Hp O2)).
  destruct (proj1 (bs_transfer E DT Sd Sr Hub D Sg ps PA ht0 hr0 Hps) T G0 H02 O2) as [HT1 OT1].
  pose proof (proj1 (hsim_nf E ht0 hr0 D DT Sd Sr Sg Hub) _ _ HT1) as HTn.
  pose proof (proj1 (tok_nf (fun x => ~ PA x) (fun _ => True) PA D) _ OT1) as OTn.
  exists (fun y => ht0 (f y)), (fun q => hr0 (g q)), (fun p => PA p /\ old n p).
  refine (Ptw_bindT E DT Sd Sr Hub D PA ht0 hr0 n Sg a _ rho f g (bool_sub ps) s D' n' S2 n' Pk _ _
            (Bs_bool_sub PA ps Hps) _ Rr Lf Lg Ra _ Ha O1
            (proj1 (hsim_sim E ht0 hr0 D DT Sd Sr Sg) _ G0 (ht0 a) HTn H01) OTn AT2).
  - intros x. rewrite Es. reflexivity.
  - intros q. rewrite Es. reflexivity.
  - intros x Hx. apply bool_sub_out. intros Hi. exact (bs_ftv_out_T ps x T Hi (proj1 (nf_ftv_sub D) _ x Hx)).
  - intros p _ Hp. apply FX. exact (proj1 (tok_fld (fun x => ~ PA x) (fun _ => True) PA p (fun H => H Hp)) _ HT2 OTn).
Qed.

Lemma pkg_bind_rowE3_loops : forall (D : denv) Sg r R n GR,
  hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R -> rgokR r R ->
  (forall l, rk_lacks (drk D r) l = true -> rlacksD D l R = true) ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  rocc_ex_row r R = false -> r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    XR E DT Sd Sr D Sg n s D' S2 (row_Var r) R.
Proof.
  intros D Sg r R n GR Hv HR GR' Hlk Hd Hs Hk Hr HRf AR PsR FR LR Hev HeR Hex Hin Hreq.
  destruct (pkg_bind_rowE3 DT D Sg r R n Hd Hs Hk Hr HRf AR PsR FR LR Hev HeR Hex
              (rcut_sim E ht hr D DT Sd Sr Sg Hub r R GR Hcut Hv HR GR' Hlk) Hin Hreq)
    as (s & D' & n' & S2 & rho & Eb & Pk & Rr & _ & Rrr & Rest).
  cbv zeta in Rest. destruct Rest as (P0 & A0 & N0 & ET & ER & (f & g & Lf & Lg) & FX).
  exists s, D', n', S2. refine (conj Eb (conj Pk _)).
  intros ht0 hr0 PA GR0 H01 H02 O1 O2.
  set (cut := cut_vars D r R) in *.
  set (R2 := nfR D (apR (bool_sub cut) R)) in *.
  set (abs2 := abs_vars (drk D r) R2) in *.
  assert (Hc : forall p, In p cut -> PA p)
    by (intros p Hp; exact (cut_vars_tok (fun x => ~ PA x) (fun _ => True) PA D r R p Hp O2)).
  destruct (proj2 (bs_transfer E DT Sd Sr Hub D Sg cut PA ht0 hr0 Hc) R GR0 H02 O2) as [HR1 OR1].
  pose proof (proj2 (hsim_nf E ht0 hr0 D DT Sd Sr Sg Hub) _ _ HR1) as HR2.
  pose proof (Pos_nf PA D _ OR1) as OR2. fold R2 in HR2, OR2.
  assert (Ha2 : forall p, In p abs2 -> PA p)
    by (intros p Hp; exact (abs_vars_tok (fun x => ~ PA x) (fun _ => True) PA _ R2 p Hp OR2)).
  destruct (proj2 (bs_transfer E DT Sd Sr Hub D Sg abs2 PA ht0 hr0 Ha2) R2 GR0 HR2 OR2) as [HR3 OR3].
  exists (fun y => ht0 (f y)), (fun q => hr0 (g q)), (fun p => PA p /\ old n p).
  refine (Ptw_bindR E DT Sd Sr Hub D PA ht0 hr0 n Sg r _ rho f g _ s D' n' S2 n' GR0 Pk ET ER
            (Bs_comp PA _ _ (Bs_bool_sub PA cut Hc) (Bs_bool_sub PA abs2 Ha2)) _ Rr Lf Lg Rrr _ Hr N0 H01 HR3 OR3 A0).
  - intros x Hx. change (apT (bool_sub abs2) (sT (bool_sub cut) x) = typ_Var x).
    pose proof (bs_ftv_in _ (bool_sub_T_cases abs2) (bool_sub_R abs2) R2 x Hx) as Hx2.
    rewrite bool_sub_out.
    + change (sT (bool_sub abs2) x = typ_Var x). apply bool_sub_out. intros Hi. exact (bs_ftv_out DT abs2 x R2 Hi Hx).
    + intros Hi. exact (bs_ftv_out DT cut x R Hi (proj2 (nf_ftv_sub D) _ x Hx2)).
  - intros p _ Hp. apply FX. exact (proj2 (tok_fld (fun x => ~ PA x) (fun _ => True) PA p (fun H => H Hp)) _ P0 OR3).
Qed.

Lemma pkg_bind_rowE2E_loops : forall (D : denv) Sg r R n GR,
  hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R -> rgokR r R ->
  (forall l, rk_lacks (drk D r) l = true -> rlacksD D l R = true) ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> prf R -> psAr Sg R -> ldR D Sg R -> spine_lacks D r R ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s, bind_rowD D r R n = Some (s, D, n) /\ PkgF DT D Sg n s D n Sg /\
    XR E DT Sd Sr D Sg n s D Sg (row_Var r) R.
Proof.
  intros D Sg r R n GR Hv HR GR' Hlk Hd Hs Hk HRf PsR LR Hsp Hreq.
  destruct (pkg_bind_rowE2E DT D Sg r R n Hd Hs Hk HRf PsR LR Hsp
              (rcut_sim E ht hr D DT Sd Sr Sg Hub r R GR Hcut Hv HR GR' Hlk) Hreq) as (s & Eb & Pk & ->).
  exists (bool_sub (cut_vars D r R)). refine (conj Eb (conj Pk _)).
  exact (XR_bs E DT Sd Sr D Sg n _ (row_Var r) R
           (fun PA _ O2 p Hp => cut_vars_tok (fun x => ~ PA x) (fun _ => True) PA D r R p Hp O2)).
Qed.

End Leaves.
