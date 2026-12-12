(* Completeness of algorithm W, stage 7.8ap (tenth slice of the induction): the induction's
   statements and the front of a row (docs/design/phase7-proof-plan.md).

   [UTF m] and [URF m] are the induction hypothesis at measure [m]: the unifier succeeds
   (from some fuel on) on a pair of types, resp. rows, whose first image has size below
   [m], with the package [PkgF] and the simulation's transfer [XT], resp. [XR]
   (GoatLoopsPkg.v).  The hypotheses are the invariants the packages carry: fragment, atoms, [psA], [af], [ldT], [EvT], the sorts [DsrtA] and [KR], and the old
   substitution's [teqD], resp. [reqD].  The group arm of [unify_tD] calls [unify_tD] on the
   contents, so no plain [unify_t] run accompanies it.

   [row_frontF] reads the front entry of a row whose first presence is [Unit] under the
   substitution: its pieces satisfy every invariant, and the size of the image of the row
   is one more than the sizes of the field and the rest.  [pres_triv] says a presence the
   substitution reads [Unit] or [Bool] meets the sort, field and D-lacks invariants for
   nothing.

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
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopsPkg.
Require Import Stdlib.micromega.Lia.

Section Induction.

Variable DT : denv.

Section Hyp.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Definition UTF (m : nat) : Prop := forall (D : denv) Sg T1 T2 n,
  tsz (apT Sg T1) < m -> DOk D n -> DsrtA D Sg -> KR D DT Sg ->
  pf T1 -> pf T2 -> atT n T1 -> atT n T2 -> psA Sg T1 -> psA Sg T2 ->
  af DT Sg T1 -> af DT Sg T2 -> ldT D Sg T1 -> ldT D Sg T2 -> EvT T1 -> EvT T2 ->
  teqD DT (apT Sg T1) (apT Sg T2) ->
  exists s D' n' S2, Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ XT E DT Sd Sr D Sg n s D' S2 T1 T2.

Definition URF (m : nat) : Prop := forall (D : denv) Sg R1 R2 n,
  rsz (apR Sg R1) < m -> DOk D n -> DsrtA D Sg -> KR D DT Sg ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) ->
  exists s D' n' S2, Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ XR E DT Sd Sr D Sg n s D' S2 R1 R2.

End Hyp.

Lemma pres_triv : forall (D : denv) S P, pf P -> (apT S P = typ_Unit \/ apT S P = typ_Bool) ->
  psA S P /\ af DT S P /\ ldT D S P.
Proof.
  intros D S P HP E. destruct (presA_shape S P HP E) as [->|[->|(v & -> & _)]]; exact (conj I (conj I I)).
Qed.

(* The front entry of a row whose first presence the substitution reads [Unit]. *)
Lemma row_frontF : forall (D : denv) Sg n R1 l P T R1', row_head R1 = Some (l, P, T, R1') ->
  prf R1 -> atR n R1 -> psAr Sg R1 -> afr DT Sg R1 -> ldR D Sg R1 -> EvR R1 -> apT Sg P = typ_Unit ->
  pf P /\ pf T /\ prf R1' /\ atT n P /\ atT n T /\ atR n R1' /\
  psA Sg T /\ psAr Sg R1' /\ af DT Sg T /\ afr DT Sg R1' /\ ldT D Sg T /\ ldR D Sg R1' /\
  EvT T /\ EvR R1' /\ EvT P /\
  rsz (apR Sg R1) = S (tsz (apT Sg T) + rsz (apR Sg R1')).
Proof.
  intros D Sg n R1 l P T R1' Hh HR AR PR FR LR HE HP.
  destruct R1 as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; simpl in Hh; try discriminate; inversion Hh; subst.
  - destruct HR as [HT HR']. destruct (atR_ext_inv DT _ _ _ _ AR) as [AT AR']. destruct PR as [PT PR'].
    destruct FR as [FT FR']. destruct LR as [LT LR']. destruct (EvR_ext_inv _ _ _ HE) as [ET ER'].
    refine (conj I (conj HT (conj HR' (conj _ (conj AT (conj AR' (conj PT (conj PR' (conj FT (conj FR'
      (conj LT (conj LR' (conj ET (conj ER' (conj EvT_Unit _))))))))))))))).
    + apply atT_scalar; intros; simpl; fsetdec.
    + rewrite apR_Ext. reflexivity.
  - destruct HR as [HP0 [HT HR']]. destruct (atR_maybe_inv DT _ _ _ _ _ AR) as [AP [AT AR']].
    destruct PR as [PP [PT PR']]. destruct FR as [FP [FT FR']]. destruct LR as [LP [LT LR']].
    destruct (EvR_maybe_inv _ _ _ _ HE) as (EP & ET & ER').
    refine (conj HP0 (conj HT (conj HR' (conj AP (conj AT (conj AR' (conj PT (conj PR' (conj FT (conj FR'
      (conj LT (conj LR' (conj ET (conj ER' (conj EP _))))))))))))))).
    rewrite apR_Maybe. cbn [rsz]. change (ap_typ (sT Sg) (sR Sg) P) with (apT Sg P). rewrite HP.
    reflexivity.
Qed.

End Induction.
