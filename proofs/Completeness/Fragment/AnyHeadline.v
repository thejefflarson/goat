(* Completeness of algorithm W, stage 7.9j: the headline over [atyping]
   (docs/archive/phase7-proof-plan.md).

   [infer_complete_typing_records_any] is [infer_complete_typing_records]
   (Completeness/Fragment/FromTyping.v) with the premises that fixed a derivation's atoms
   removed: the types a derivation invents need not be even, and a [let] may be
   a [T_LetMono] at a value.  [atyping_typing] shows each derivation of the
   class is one of [typing]; [qtyping_atyping] shows each closed [qtyping]
   derivation is one of [atyping], so the earlier headline is a corollary.
   Both read the same context of schemes: the class no longer relates a
   context of monotypes to one of schemes.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.Recursion.
Require Import Goat.Inference.UnifySound.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.Induction.
Require Import Goat.Completeness.Fragment.CasesVariables.
Require Import Goat.Completeness.Core.MonoConversion.
Require Import Goat.Completeness.Fragment.PolyLet.
Require Import Goat.Completeness.Fragment.PolyCore.
Require Import Goat.Completeness.Fragment.ObjectLiteral.
Require Import Goat.Completeness.Fragment.FromTyping.
Require Import Goat.Completeness.Fragment.AnySchemes.
Require Import Goat.Completeness.Fragment.AnyRenaming.
Require Import Goat.Completeness.Fragment.Any.
Require Import Goat.Completeness.Fragment.AnyConversion.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the class is a restriction of [typing] ---- *)

Theorem atyping_typing_mut :
  (forall D G e T, atyping D G e T -> typing D G e T) /\
  (forall D G e T, anc D G e T -> typing D G e T) /\
  (forall D G fs R, aftyping D G fs R -> field_typing D G fs R) /\
  (forall D G w Ts T ars, aarms D G w Ts T ars -> arms_typ (dom G `union` fv_arms ars) D G w Ts ars T).
Proof.
  apply (atyping_mutind (fun D G e T _ => typing D G e T)
           (fun D G e T _ => typing D G e T)
           (fun D G fs R _ => field_typing D G fs R)
           (fun D G w Ts T ars _ => arms_typ (dom G `union` fv_arms ars) D G w Ts ars T)).
  - intros D G e T _ IH. exact IH.
  - intros D G e T T' _ IH Ht. exact (T_ConvD D G e T T' IH (teq_teqD D T T' Ht)).
  - intros D G x s T Hu Hb Hi. exact (T_Var D G x s T Hu Hb (instA_inst _ _ _ Hi)).
  - intros D G n T Hu Hs _. exact (T_Num D G n T Hu Hs).
  - intros D G d Hu. exact (T_Dec D G d Hu).
  - intros D G Hu. exact (T_True D G Hu).
  - intros D G Hu. exact (T_False D G Hu).
  - intros D G Hu. exact (T_Unit D G Hu).
  - intros D G q Hu. exact (T_Str D G q Hu).
  - intros D G e T1 T2 _ _ IH. exact (T_Abs (dom G `union` fv_exp e) D G e T1 T2 IH).
  - intros D G e1 e2 T1 T2 _ _ IH1 _ IH2. exact (T_App D G e1 e2 T1 T2 IH1 IH2).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3. exact (T_If D G e1 e2 e3 T IH1 IH2 IH3).
  - intros D G e A Hs _ _ IH. exact (T_ToFloat D G e A IH Hs).
  - intros D G e1 o e2 A B R Hs _ _ IH1 _ IH2. exact (T_Bin D G e1 o e2 A B R IH1 IH2 Hs).
  - intros D G e1 e2 T1 T2 _ _ IH1 _ IH2. exact (T_LetMono (dom G `union` fv_exp e2) D G e1 e2 T1 T2 IH1 IH2).
  - intros D G e1 e2 T1 T2 k rk Tm Hg _ Hl _ IH1 _ IH2.
    exact (T_Let (dom G `union` fv_exp e2) D G e1 e2 T1 T2 k rk Tm Hg Hl IH1 IH2).
  - intros D G fs e2 R T k rk Hfg _ _ IHf _ IHb.
    exact (T_Letrec_unit (dom G `union` fv_fields fs `union` fv_exp e2) D G fs e2 R T k rk (is_fn_group_sound _ Hfg)
             (fun p Hp => IHf p ltac:(fsetdec)) (fun p Hp => IHb p ltac:(fsetdec))).
  - intros D G e l T R _ _ _ IH. exact (T_Proj D G e l T R IH).
  - intros D G e l T R _ _ _ _ IH.
    refine (T_Restrict D G e l (row_Ext l T R) T R IH _).
    unfold rm. simpl. rewrite Nat.eqb_refl. reflexivity.
  - intros D G fs R Hn Hd _ IH. exact (T_Record D G fs R IH Hn Hd).
  - intros D G w tg e Ts Htg Hlen _ _ IH. exact (T_Con D G w tg e Ts Htg IH).
  - intros D G w Ts e ars T _ _ _ Hwf _ IH _ IHA.
    destruct IHA as [Hf Hd].
    exact (T_Match (dom G `union` fv_arms ars) D G w Ts e ars T IH Hwf Hf Hd).
  - intros D G Hu. exact (FT_nil D G Hu).
  - intros D G l e T fs R _ IH1 _ IH2. exact (FT_cons D G l e T fs R IH1 IH2).
  - intros D G w Ts T. exact (arms_typ_nil _ D G w Ts T).
  - intros D G w Ts T e _ IH. exact (arms_typ_else _ D G w Ts e T IH).
  - intros D G w Ts T tg e rest Hb IHb _ IHr.
    apply arms_typ_cons.
    + intros y Hy. apply IHb. simpl in Hy. fsetdec.
    + eapply arms_typ_L; [ | exact IHr ]. simpl. fsetdec.
Qed.

Theorem atyping_typing : forall D G e T, atyping D G e T -> typing D G e T.
Proof. exact (proj1 atyping_typing_mut). Qed.

Lemma rkres_any_rx : forall gr, rkres d_any d_any (rr gr).
Proof.
  intros gr r. unfold rkok. simpl. split; [ apply finer_refl | intros l Hl; discriminate Hl ].
Qed.

(* A closed derivation of [atyping], at any type: the closed run succeeds from
   some fuel on, erases to the program, and its type has an instance, under a
   substitution that respects the environment's sorts and row kinds,
   convertible to the derivation's type. *)
Theorem infer_complete_typing_records_any : forall e T, atyping d_any nil e T ->
  exists D T' e' S, Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') T /\ pf T'.
Proof.
  intros e T H.
  destruct (swap_node nil {} typ_Unit T GEv_nil (proj2 (proj2 Dsupp2_any)) EvT_Unit) as (gt & gr & Ht & Hr & Hfix & _ & HE).
  pose proof (move_node d_any nil e T gt gr {} H Ht Hr Dsupp2_any Hfix) as H'.
  destruct (infer_complete_records_poly e (rxp gt gr T) (atyping_ctypingQ_ev e _ H' HE))
    as (D & T' & e' & S & Hs & He & Hk & Hr' & Ht' & Hp).
  pose proof (dperm_eqG gt gr d_any nil {} Dsupp2_any Ht Hr Hfix) as Hde.
  exists D, T', e', (Sub (fun a => rxp gt gr (sT S a)) (fun r => rxpr gt gr (sR S r))).
  refine (conj Hs (conj He (conj _ (conj _ (conj _ Hp))))).
  - intros a. exact (sat_rxp gt gr d_any d_any _ _ Ht Hr Hde (Hk a)).
  - intros r. cbn [sR].
    exact (rkok_pw _ _ _ _ Hde (rkok_ap d_any (dperm gt gr d_any) (rt gt) (rr gr) _ _
             (kres_ren gt gr d_any Ht) (rkres_ren gt gr d_any Hr) (Hr' r))).
  - assert (HS : apT (Sub (fun a => rxp gt gr (sT S a)) (fun r => rxpr gt gr (sR S r))) T' = rxp gt gr (apT S T')).
    { unfold apT, rxp, ren_typ. cbn [sT sR]. rewrite ap_typ_comp. reflexivity. }
    rewrite HS.
    assert (Hq : teqD d_any (rxp gt gr (apT S T')) (rxp gt gr (rxp gt gr T)))
      by exact (teqD_ap d_any d_any (rt gt) (rr gr) _ _ (rkres_any_rx gr) Ht').
    rewrite (rxp_invol gt gr T Ht Hr) in Hq. exact Hq.
Qed.

(* ---- a [qtyping] derivation is a derivation of [atyping] ---- *)

Theorem qtyping_atyping_mut :
  (forall D G e T, qtyping D G e T -> atyping D G e T) /\
  (forall D G fs R, qftyping D G fs R -> aftyping D G fs R) /\
  (forall D G w Ts T ars, qarms D G w Ts T ars -> aarms D G w Ts T ars).
Proof.
  apply (qtyping_mutind (fun D G e T _ => atyping D G e T)
           (fun D G fs R _ => aftyping D G fs R)
           (fun D G w Ts T ars _ => aarms D G w Ts T ars)).
  - intros D G x s T Hu Hb Hi. exact (AT_Nc _ _ _ _ (AT_Var D G x s T Hu Hb (instQ_instA _ _ _ Hi))).
  - intros D G n T Hu Hs HP. exact (AT_Nc _ _ _ _ (AT_Num D G n T Hu Hs (proj2 HP))).
  - intros D G d Hu. exact (AT_Nc _ _ _ _ (AT_Dec D G d Hu)).
  - intros D G Hu. exact (AT_Nc _ _ _ _ (AT_True D G Hu)).
  - intros D G Hu. exact (AT_Nc _ _ _ _ (AT_False D G Hu)).
  - intros D G Hu. exact (AT_Nc _ _ _ _ (AT_Unit D G Hu)).
  - intros D G q Hu. exact (AT_Nc _ _ _ _ (AT_Str D G q Hu)).
  - intros D G e T1 T2 HP _ IH. exact (AT_Nc _ _ _ _ (AT_Abs D G e T1 T2 (proj2 HP) IH)).
  - intros D G e1 e2 T1 T2 HP _ IH1 _ IH2. exact (AT_Nc _ _ _ _ (AT_App D G e1 e2 T1 T2 (proj2 HP) IH1 IH2)).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3. exact (AT_Nc _ _ _ _ (AT_If D G e1 e2 e3 T IH1 IH2 IH3)).
  - intros D G e A Hs HP _ IH. exact (AT_Nc _ _ _ _ (AT_ToFloat D G e A Hs (proj2 HP) IH)).
  - intros D G e1 o e2 A B R Hs HP _ IH1 _ IH2.
    exact (AT_Nc _ _ _ _ (AT_Bin D G e1 o e2 A B R Hs (proj2 HP) IH1 IH2)).
  - intros D G e1 e2 T1 T2 Hv _ IH1 _ IH2.
    refine (AT_Nc _ _ _ _ (AT_Let D G e1 e2 T1 T2 _ IH1 IH2)).
    intros Ht. rewrite Hv in Ht. discriminate Ht.
  - intros D G e1 e2 T1 T2 k rk Tm Hg HP Hl _ IH1 _ IH2.
    exact (AT_Nc _ _ _ _ (AT_LetG D G e1 e2 T1 T2 k rk Tm Hg (proj2 HP) Hl IH1 IH2)).
  - intros D G fs e2 R T k rk Hfg HP _ IHf _ IHb.
    exact (AT_Nc _ _ _ _ (AT_Letrec D G fs e2 R T k rk Hfg (proj2 HP) IHf IHb)).
  - intros D G e l T R HP Hp HE _ IH. exact (AT_Nc _ _ _ _ (AT_Proj D G e l T R (proj2 HP) Hp IH)).
  - intros D G e l T R HP Hp HE Hl _ IH.
    exact (AT_Nc _ _ _ _ (AT_Restrict D G e l T R (proj2 HP) Hp Hl IH)).
  - intros D G fs R Hn Hd _ IH. exact (AT_Nc _ _ _ _ (AT_Rec D G fs R Hn Hd IH)).
  - intros D G fs R Rt Hm Hd _ IH.
    pose proof (meths_flat_no_meth R Rt fs Hm) as Hn. rewrite (no_meth_plain_object_literal fs Hn) in IH.
    exact (AT_Nc _ _ _ _ (AT_Rec D G fs R Hn Hd IH)).
  - intros D G w tg e Ts Htg Hlen HP _ IH.
    exact (AT_Nc _ _ _ _ (AT_Con D G w tg e Ts Htg Hlen (proj2 HP) IH)).
  - intros D G w Ts e ars T Hlen HP HPT Hwf _ IH _ IHA.
    exact (AT_Nc _ _ _ _ (AT_Match D G w Ts e ars T Hlen (proj2 HP) (proj2 HPT) Hwf IH IHA)).
  - intros D G e T T' _ IH Ht. exact (AT_Conv D G e T T' IH Ht).
  - intros D G Hu. exact (AF_nil D G Hu).
  - intros D G l e T fs R _ IH1 _ IH2. exact (AF_cons D G l e T fs R IH1 IH2).
  - intros D G w Ts T. exact (AA_nil D G w Ts T).
  - intros D G w Ts T e _ IH. exact (AA_else D G w Ts T e IH).
  - intros D G w Ts T tg e rest Hb IHb _ IHr. exact (AA_cons D G w Ts T tg e rest IHb IHr).
Qed.

Theorem qtyping_atyping : forall D G e T, qtyping D G e T -> atyping D G e T.
Proof. exact (proj1 qtyping_atyping_mut). Qed.

(* A closed derivation of the fragment of [typing]: the closed entry point
   succeeds from some fuel on, the result erases to the program, and its type has
   an instance, under a substitution that respects the environment's sorts and
   row kinds, convertible to the derivation's type.  It is the special case of
   the [atyping] headline. *)
Corollary infer_complete_typing_records : forall e T, qtyping d_any nil e T ->
  exists D T' e' S, Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') T /\ pf T'.
Proof. intros e T H. exact (infer_complete_typing_records_any e T (qtyping_atyping d_any nil e T H)). Qed.

(* A record literal with one field, typed by [typing]'s own rules. *)
Example typing_record_literal : exists D T' e' S,
  Stable (fun f => infer_closed_elab f (e_rec (fs_cons 0 e_true fs_nil)) = Some (D, T', e')) /\
  erase e' = e_rec (fs_cons 0 e_true fs_nil) /\
  kres D d_any (sT S) /\ rkres D d_any (sR S) /\
  teqD d_any (apT S T') (typ_Record (row_Ext 0 typ_Bool row_Empty)) /\ pf T'.
Proof.
  apply infer_complete_typing_records. apply QT_Rec; [ reflexivity | repeat constructor; simpl; tauto | ].
  apply QF_cons; [ apply QT_True; constructor | apply QF_nil; constructor ].
Qed.

(* A recursive group of one function, typed by [typing]'s own rules, reaches the headline. *)
Example typing_letrec_group : exists D T' e' S,
  Stable (fun f => infer_closed_elab f (e_letrec (fs_cons 0 (e_abs (e_fvar_b 0)) fs_nil) e_true) = Some (D, T', e')) /\
  erase e' = e_letrec (fs_cons 0 (e_abs (e_fvar_b 0)) fs_nil) e_true /\
  kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') typ_Bool /\ pf T'.
Proof.
  apply infer_complete_typing_records.
  apply (QT_Letrec d_any nil (fs_cons 0 (e_abs (e_fvar_b 0)) fs_nil) e_true
           (row_Ext 0 (typ_Arrow typ_Unit typ_Unit) row_Empty) typ_Bool (fun _ => k_Any) (fun _ => rk_any)).
  - reflexivity.
  - split; [ split; intros a Ha; simpl in Ha; revert Ha; fsetdec | exact (conj (conj I I) I) ].
  - intros p Hp. apply QF_cons; [ | apply QF_nil; solve_uniq ].
    apply QT_Abs; [ split; [ split; intros a Ha; simpl in Ha; revert Ha; fsetdec | exact I ] | ].
    intros x Hx. unfold open_exp_wrt_exp. simpl. apply (QT_Var _ _ x (sch_mono typ_Unit)).
    + solve_uniq.
    + unfold binds. simpl. left. reflexivity.
    + apply instQ_mono.
  - intros x Hx. apply QT_True. solve_uniq.
Qed.
