(* Completeness of algorithm W, stage 7.9j: the headline over [atyping]
   (docs/design/phase7-proof-plan.md).

   [infer_complete_typing_records_any] is [infer_complete_typing_records]
   (GoatCompleteQTyping.v) with the premises that fixed a derivation's atoms
   removed: the types a derivation invents need not be even, and a [let] may be
   a [T_LetMono] at a value.  [atyping_typing] shows each derivation of the
   class is one of [typing]; [qtyping_atyping] shows each closed [qtyping]
   derivation is one of [atyping], so the earlier headline is a corollary.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatMu.
Require Import Goat.GoatSound.
Require Import Goat.GoatTags.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferW.
Require Import Goat.GoatElab.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteNf.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteLetH.
Require Import Goat.GoatCompleteQ.
Require Import Goat.GoatCompleteConv.
Require Import Goat.GoatCompletePoly.
Require Import Goat.GoatCompleteQPoly.
Require Import Goat.GoatCompleteQTyping.
Require Import Goat.GoatCompleteQAnyRen.
Require Import Goat.GoatCompleteQAny.
Require Import Goat.GoatCompleteQAnyConv.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the class is a restriction of [typing] ---- *)

Theorem atyping_typing_mut :
  (forall D G e T, atyping D G e T -> forall Gd, CtxOf G Gd -> typing D Gd e T) /\
  (forall D G e T, anc D G e T -> forall Gd, CtxOf G Gd -> typing D Gd e T) /\
  (forall D G fs R, aftyping D G fs R -> forall Gd, CtxOf G Gd -> field_typing D Gd fs R) /\
  (forall D G w Ts T ars, aarms D G w Ts T ars -> forall Gd, CtxOf G Gd ->
     arms_typ (dom Gd `union` fv_arms ars) D Gd w Ts ars T).
Proof.
  apply (atyping_mutind (fun D G e T _ => forall Gd, CtxOf G Gd -> typing D Gd e T)
           (fun D G e T _ => forall Gd, CtxOf G Gd -> typing D Gd e T)
           (fun D G fs R _ => forall Gd, CtxOf G Gd -> field_typing D Gd fs R)
           (fun D G w Ts T ars _ => forall Gd, CtxOf G Gd ->
              arms_typ (dom Gd `union` fv_arms ars) D Gd w Ts ars T)).
  - intros D G e T _ IH Gd Hc. exact (IH Gd Hc).
  - intros D G e T T' _ IH Ht Gd Hc. exact (T_ConvD D Gd e T T' (IH Gd Hc) (teq_teqD D T T' Ht)).
  - intros D G x T Hu Hb Gd Hc. destruct (CtxOf_binds _ _ _ _ Hc Hb) as (s & Hb' & Hm & Hbody).
    refine (T_Var D Gd x s T (CtxOf_uniq _ _ Hc Hu) Hb' _). rewrite <- Hbody.
    exact (instQ_inst PQ _ _ _ (instQ_monosch PQ D s Hm)).
  - intros D G n T Hu Hs _ Gd Hc. exact (T_Num D Gd n T (CtxOf_uniq _ _ Hc Hu) Hs).
  - intros D G d Hu Gd Hc. exact (T_Dec D Gd d (CtxOf_uniq _ _ Hc Hu)).
  - intros D G Hu Gd Hc. exact (T_True D Gd (CtxOf_uniq _ _ Hc Hu)).
  - intros D G Hu Gd Hc. exact (T_False D Gd (CtxOf_uniq _ _ Hc Hu)).
  - intros D G Hu Gd Hc. exact (T_Unit D Gd (CtxOf_uniq _ _ Hc Hu)).
  - intros D G q Hu Gd Hc. exact (T_Str D Gd q (CtxOf_uniq _ _ Hc Hu)).
  - intros D G e T1 T2 _ _ IH Gd Hc. refine (T_Abs (dom Gd `union` fv_exp e) D Gd e T1 T2 _).
    intros x Hx. rewrite (CtxOf_dom _ _ Hc) in Hx.
    exact (IH x Hx _ (CtxOf_cons _ _ x (sch_mono T1) _ (MonoSch_mono _) eq_refl Hc)).
  - intros D G e1 e2 T1 T2 _ _ IH1 _ IH2 Gd Hc. exact (T_App D Gd e1 e2 T1 T2 (IH1 Gd Hc) (IH2 Gd Hc)).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3 Gd Hc. exact (T_If D Gd e1 e2 e3 T (IH1 Gd Hc) (IH2 Gd Hc) (IH3 Gd Hc)).
  - intros D G e A Hs _ _ IH Gd Hc. exact (T_ToFloat D Gd e A (IH Gd Hc) Hs).
  - intros D G e1 o e2 A B R Hs _ _ _ IH1 _ IH2 Gd Hc. exact (T_Bin D Gd e1 o e2 A B R (IH1 Gd Hc) (IH2 Gd Hc) Hs).
  - intros D G e1 e2 T1 T2 _ _ IH1 _ IH2 Gd Hc.
    refine (T_LetMono (dom Gd `union` fv_exp e2) D Gd e1 e2 T1 T2 (IH1 Gd Hc) _).
    intros x Hx. rewrite (CtxOf_dom _ _ Hc) in Hx.
    exact (IH2 x Hx _ (CtxOf_cons _ _ x (sch_mono T1) _ (MonoSch_mono _) eq_refl Hc)).
  - intros D G e l T R _ _ _ IH Gd Hc. exact (T_Proj D Gd e l T R (IH Gd Hc)).
  - intros D G e l T R _ _ _ _ IH Gd Hc.
    refine (T_Restrict D Gd e l (row_Ext l T R) T R (IH Gd Hc) _).
    unfold rm. simpl. rewrite Nat.eqb_refl. reflexivity.
  - intros D G fs R Hn _ IH Gd Hc. exact (T_Record D Gd fs R (IH Gd Hc) Hn).
  - intros D G w tg e Ts Htg Hlen _ _ IH Gd Hc. exact (T_Con D Gd w tg e Ts Htg (IH Gd Hc)).
  - intros D G w Ts e ars T _ _ _ Hwf _ IH _ IHA Gd Hc.
    destruct (IHA Gd Hc) as [Hf Hd].
    exact (T_Match (dom Gd `union` fv_arms ars) D Gd w Ts e ars T (IH Gd Hc) Hwf Hf Hd).
  - intros D G Hu Gd Hc. exact (FT_nil D Gd (CtxOf_uniq _ _ Hc Hu)).
  - intros D G l e T fs R _ IH1 _ IH2 Gd Hc. exact (FT_cons D Gd l e T fs R (IH1 Gd Hc) (IH2 Gd Hc)).
  - intros D G w Ts T Gd Hc. exact (arms_typ_nil _ D Gd w Ts T).
  - intros D G w Ts T e _ IH Gd Hc. exact (arms_typ_else _ D Gd w Ts e T (IH Gd Hc)).
  - intros D G w Ts T tg e rest Hb IHb _ IHr Gd Hc.
    apply arms_typ_cons.
    + intros y Hy. simpl in Hy. rewrite (CtxOf_dom _ _ Hc) in *.
      exact (IHb y ltac:(fsetdec) _ (CtxOf_cons _ _ y (sch_mono (tag_payload w Ts tg)) _ (MonoSch_mono _) eq_refl Hc)).
    + eapply arms_typ_L; [ | exact (IHr Gd Hc) ]. simpl. fsetdec.
Qed.

Theorem atyping_typing : forall D e T, atyping D nil e T -> typing D nil e T.
Proof. intros D e T H. exact (proj1 atyping_typing_mut D nil e T H nil (Forall2_nil _)). Qed.

Lemma rkres_any_rx : forall g, rkres d_any d_any (rr g).
Proof.
  intros g r. unfold rkok. simpl. split; [ apply finer_refl | intros l Hl; discriminate Hl ].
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
  destruct (swap_node nil typ_Unit T GEv_nil EvT_Unit) as (g & Hg & Hfix & _ & HE).
  pose proof (move_node d_any nil e T g H Hg Hfix (denv_eq_refl _)) as H'.
  destruct (infer_complete_records_poly e (rx g T) (atyping_ctypingQ_ev e _ H' HE))
    as (D & T' & e' & S & Hs & He & Hk & Hr & Ht & Hp).
  pose proof (dperm_eq g d_any (denv_eq_refl _)) as Hde.
  exists D, T', e', (Sub (fun a => rx g (sT S a)) (fun r => rxr g (sR S r))).
  refine (conj Hs (conj He (conj _ (conj _ (conj _ Hp))))).
  - intros a. exact (sat_rx g d_any d_any _ _ Hg Hde (Hk a)).
  - intros r. cbn [sR].
    exact (rkok_pw _ _ _ _ Hde (rkok_ap d_any (dperm g g d_any) (rt g) (rr g) _ _
             (kres_ren g g d_any Hg) (rkres_ren g g d_any Hg) (Hr r))).
  - assert (HS : apT (Sub (fun a => rx g (sT S a)) (fun r => rxr g (sR S r))) T' = rx g (apT S T')).
    { unfold apT, rx, ren_typ. cbn [sT sR]. rewrite ap_typ_comp. reflexivity. }
    rewrite HS.
    assert (Hq : teqD d_any (rx g (apT S T')) (rx g (rx g T))) by exact (teqD_ap d_any d_any (rt g) (rr g) _ _ (rkres_any_rx g) Ht).
    rewrite (rx_invol g T Hg) in Hq. exact Hq.
Qed.

(* ---- a closed [qtyping] derivation is a derivation of [atyping] ---- *)

Lemma CtxOf_binds' : forall G Gd x s, CtxOf G Gd -> binds x s Gd ->
  exists t, binds x t G /\ MonoSch s /\ s_body s = t.
Proof.
  intros G Gd x s H. induction H as [|[y t] [z s0] G Gd (Hk & Hm & Hb) _ IH]; intros Hbd.
  - inversion Hbd.
  - simpl in Hk. subst z. destruct Hbd as [Heq|Hbd].
    + injection Heq as <- <-. exists t. refine (conj (or_introl eq_refl) (conj Hm Hb)).
    + destruct (IH Hbd) as (t' & H1 & H2 & H3). exists t'. exact (conj (or_intror H1) (conj H2 H3)).
Qed.

Lemma CtxOf_uniq' : forall G Gd, CtxOf G Gd -> uniq Gd -> uniq G.
Proof.
  intros G Gd H Hu. induction H as [|[x t] [y s] G Gd (Hk & _) HF IH]; simpl in *; [ constructor | ].
  cbn in Hk. inversion Hu; subst. constructor; [ apply IH; assumption | ].
  rewrite <- (CtxOf_dom _ _ HF). assumption.
Qed.

Lemma instQ_monosch_eq : forall Pt D T s, MonoSch s -> instQ Pt D T s -> T = s_body s.
Proof.
  intros Pt D T s (Htq & Hrq) (st & sr & (t1 & t2 & t3 & _) & _).
  rewrite t3. apply ap_typ_pointwise_id.
  - intros a. apply t1. intro Ha. apply Htq in Ha. revert Ha. fsetdec.
  - intros r. apply t2. intro Hr. apply Hrq in Hr. revert Hr. fsetdec.
Qed.

Theorem qtyping_atyping_mut :
  (forall D Gd e T, qtyping D Gd e T -> forall G, CtxOf G Gd -> atyping D G e T) /\
  (forall D Gd fs R, qftyping D Gd fs R -> forall G, CtxOf G Gd -> aftyping D G fs R) /\
  (forall D Gd w Ts T ars, qarms D Gd w Ts T ars -> forall G, CtxOf G Gd -> aarms D G w Ts T ars).
Proof.
  apply (qtyping_mutind (fun D Gd e T _ => forall G, CtxOf G Gd -> atyping D G e T)
           (fun D Gd fs R _ => forall G, CtxOf G Gd -> aftyping D G fs R)
           (fun D Gd w Ts T ars _ => forall G, CtxOf G Gd -> aarms D G w Ts T ars)).
  - intros D Gd x s T Hu Hb Hi G Hc. destruct (CtxOf_binds' _ _ _ _ Hc Hb) as (t & Hb' & Hm & Hbody).
    rewrite (instQ_monosch_eq _ _ _ _ Hm Hi), Hbody.
    exact (AT_Nc _ _ _ _ (AT_Var D G x t (CtxOf_uniq' _ _ Hc Hu) Hb')).
  - intros D Gd n T Hu Hs HP G Hc. exact (AT_Nc _ _ _ _ (AT_Num D G n T (CtxOf_uniq' _ _ Hc Hu) Hs (proj2 HP))).
  - intros D Gd d Hu G Hc. exact (AT_Nc _ _ _ _ (AT_Dec D G d (CtxOf_uniq' _ _ Hc Hu))).
  - intros D Gd Hu G Hc. exact (AT_Nc _ _ _ _ (AT_True D G (CtxOf_uniq' _ _ Hc Hu))).
  - intros D Gd Hu G Hc. exact (AT_Nc _ _ _ _ (AT_False D G (CtxOf_uniq' _ _ Hc Hu))).
  - intros D Gd Hu G Hc. exact (AT_Nc _ _ _ _ (AT_Unit D G (CtxOf_uniq' _ _ Hc Hu))).
  - intros D Gd q Hu G Hc. exact (AT_Nc _ _ _ _ (AT_Str D G q (CtxOf_uniq' _ _ Hc Hu))).
  - intros D Gd e T1 T2 HP _ IH G Hc. apply AT_Nc. apply AT_Abs; [ exact (proj2 HP) | ].
    intros x Hx. rewrite <- (CtxOf_dom _ _ Hc) in Hx.
    exact (IH x Hx _ (CtxOf_cons _ _ x (sch_mono T1) _ (MonoSch_mono _) eq_refl Hc)).
  - intros D Gd e1 e2 T1 T2 HP _ IH1 _ IH2 G Hc.
    exact (AT_Nc _ _ _ _ (AT_App D G e1 e2 T1 T2 (proj2 HP) (IH1 G Hc) (IH2 G Hc))).
  - intros D Gd e1 e2 e3 T _ IH1 _ IH2 _ IH3 G Hc.
    exact (AT_Nc _ _ _ _ (AT_If D G e1 e2 e3 T (IH1 G Hc) (IH2 G Hc) (IH3 G Hc))).
  - intros D Gd e A Hs HP _ IH G Hc. exact (AT_Nc _ _ _ _ (AT_ToFloat D G e A Hs (proj2 HP) (IH G Hc))).
  - intros D Gd e1 o e2 A B R Hs HP HN _ IH1 _ IH2 G Hc.
    exact (AT_Nc _ _ _ _ (AT_Bin D G e1 o e2 A B R Hs (proj2 HP) HN (IH1 G Hc) (IH2 G Hc))).
  - intros D Gd e1 e2 T1 T2 Hv _ IH1 _ IH2 G Hc.
    refine (AT_Nc _ _ _ _ (AT_Let D G e1 e2 T1 T2 _ (IH1 G Hc) _)).
    + intros Ht. rewrite Hv in Ht. discriminate Ht.
    + intros x Hx. rewrite <- (CtxOf_dom _ _ Hc) in Hx.
      exact (IH2 x Hx _ (CtxOf_cons _ _ x (sch_mono T1) _ (MonoSch_mono _) eq_refl Hc)).
  - intros D Gd e1 e2 T1 T2 k rk Tm Hg HP Hng Hl _ IH1 _ IH2 G Hc. destruct Hng as [Hn1 Hn2].
    assert (Hde : denv_eq D (LEnv D Gd Tm T1 k rk)).
    { apply denv_eq_extr_empty.
      - intros a Ha. apply (Hn1 a) in Ha. revert Ha. fsetdec.
      - intros r Hr. apply (Hn2 r) in Hr. revert Hr. fsetdec. }
    refine (AT_Nc _ _ _ _ (AT_Let D G e1 e2 T1 T2 (fun _ => proj2 HP)
              (atyping_pw _ _ _ _ (IH1 G Hc) _ (denv_eq_sym _ _ Hde)) _)).
    intros x Hx. rewrite <- (CtxOf_dom _ _ Hc) in Hx.
    exact (IH2 x Hx _ (CtxOf_cons _ _ x (gen (pin_ctx Tm Gd) T1 k rk) T1 (conj Hn1 Hn2) eq_refl Hc)).
  - intros D Gd e l T R HP Hp HE _ IH G Hc. exact (AT_Nc _ _ _ _ (AT_Proj D G e l T R (proj2 HP) Hp (IH G Hc))).
  - intros D Gd e l T R HP Hp HE Hl _ IH G Hc.
    exact (AT_Nc _ _ _ _ (AT_Restrict D G e l T R (proj2 HP) Hp Hl (IH G Hc))).
  - intros D Gd fs R Hn _ IH G Hc. exact (AT_Nc _ _ _ _ (AT_Rec D G fs R Hn (IH G Hc))).
  - intros D Gd w tg e Ts Htg Hlen HP _ IH G Hc.
    exact (AT_Nc _ _ _ _ (AT_Con D G w tg e Ts Htg Hlen (proj2 HP) (IH G Hc))).
  - intros D Gd w Ts e ars T Hlen HP HPT Hwf _ IH _ IHA G Hc.
    exact (AT_Nc _ _ _ _ (AT_Match D G w Ts e ars T Hlen (proj2 HP) (proj2 HPT) Hwf (IH G Hc) (IHA G Hc))).
  - intros D Gd e T T' _ IH Ht G Hc. exact (AT_Conv D G e T T' (IH G Hc) Ht).
  - intros D Gd Hu G Hc. exact (AF_nil D G (CtxOf_uniq' _ _ Hc Hu)).
  - intros D Gd l e T fs R _ IH1 _ IH2 G Hc. exact (AF_cons D G l e T fs R (IH1 G Hc) (IH2 G Hc)).
  - intros D Gd w Ts T G Hc. exact (AA_nil D G w Ts T).
  - intros D Gd w Ts T e _ IH G Hc. exact (AA_else D G w Ts T e (IH G Hc)).
  - intros D Gd w Ts T tg e rest Hb IHb _ IHr G Hc.
    refine (AA_cons D G w Ts T tg e rest _ (IHr G Hc)).
    intros x Hx. rewrite <- (CtxOf_dom _ _ Hc) in Hx.
    exact (IHb x Hx _ (CtxOf_cons _ _ x (sch_mono (tag_payload w Ts tg)) _ (MonoSch_mono _) eq_refl Hc)).
Qed.

Theorem qtyping_atyping : forall D e T, qtyping D nil e T -> atyping D nil e T.
Proof. intros D e T H. exact (proj1 qtyping_atyping_mut D nil e T H nil (Forall2_nil _)). Qed.

(* The earlier headline is the special case of the new one. *)
Corollary infer_complete_typing_records_of_any : forall e T, qtyping d_any nil e T ->
  exists D T' e' S, Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') T /\ pf T'.
Proof. intros e T H. exact (infer_complete_typing_records_any e T (qtyping_atyping d_any e T H)). Qed.
