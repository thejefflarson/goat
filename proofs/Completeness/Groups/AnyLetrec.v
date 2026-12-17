(* Completeness of algorithm W, stage 7.10a: a recursive group in the conversion
   of [atyping] to [ctypingQ] (docs/archive/phase7-proof-plan.md).

   [ctypingQ]'s [CQ_Letrec] reads the group at every avoid-set [B], as [CQ_Let]
   does (Completeness/Fragment/AnyLet.v): its row, sort functions and environment are
   functions of [B] and the atoms it generalizes avoid [B] and are even.  The
   conversion renames a derivation of [AT_Letrec] twice, as for a [let].
   [letrec_norm] moves the atoms of the group's row that the context leaves free
   to even atoms by one swap; the members' derivation and the body move with it.
   Then for each [B] a swap of the generalized atoms alone sends them to even
   atoms outside [B].  The members' derivation sits in a context that binds the
   group's name at the row's monotype, so it moves as a derivation of fields
   ([move_rec_fields]) and the binding follows the renaming.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Freshening.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Core.Freshen.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.Induction.
Require Import Goat.Completeness.Fragment.PolyLet.
Require Import Goat.Completeness.Fragment.PolyCore.
Require Import Goat.Completeness.Fragment.FromTyping.
Require Import Goat.Completeness.Fragment.AnySchemes.
Require Import Goat.Completeness.Fragment.AnyRenaming.
Require Import Goat.Completeness.Fragment.Any.
Require Import Goat.Completeness.Fragment.AnyLet.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* The members of a group move to the renamed [LEnv] along a swap, the name's binding with them. *)
Lemma move_rec_fields : forall gt gr D G Tm T1 k rk fs R p, inv gt -> inv gr ->
  (forall a, a `in` ftv_ctx G -> gt a = a) -> (forall r, r `in` frv_ctx G -> gr r = r) ->
  (forall a, gt a `notin` LVt G Tm T1 -> dsort D a = dsort D (gt a) \/ dsort D (gt a) = k_Any) ->
  (forall r, gr r `notin` LVr G Tm T1 -> drk D r = drk D (gr r) \/ drk D (gr r) = rk_any) ->
  aftyping (LEnv D G Tm T1 k rk) ((p ~ sch_mono T1) ++ G) fs R ->
  aftyping (LEnv D G (rxp gt gr Tm) (rxp gt gr T1) (fun a => k (gt a)) (fun r => rk (gr r)))
           ((p ~ sch_mono (rxp gt gr T1)) ++ G) fs (rxpr gt gr R).
Proof.
  intros gt gr D G Tm T1 k rk fs R p Ht Hr Hfx Hfr Hd Hdr H.
  pose proof (proj1 (proj2 (proj2 (atyping_ren_mut gt gr Ht Hr))) _ _ fs R H _
                (denv_eq_refl (dperm gt gr (LEnv D G Tm T1 k rk)))) as H1.
  pose proof (proj1 (proj2 (proj2 atyping_al_mut)) _ _ _ _ H1 ((p ~ sch_mono (rxp gt gr T1)) ++ G)
                (ctx_alA_cons p _ _ _ _ (sch_alA_rsch_mono gt gr T1) (ctx_alA_rctx gt gr G Ht Hr Hfx Hfr))) as H2.
  refine (proj1 (proj2 (proj2 atyping_mono_mut)) _ _ _ _ H2 _ _).
  split; intro a; unfold dperm, LEnv, ext, extr; cbn [dsort drk].
  - rewrite (mem_congr a (gt a) _ _ (LVt_rx gt gr G Tm T1 a Ht Hfx)).
    destruct (AtomSetImpl.mem (gt a) (LVt G Tm T1)) eqn:E; [ left; reflexivity | ].
    apply AtomSetFacts.not_mem_iff in E. destruct (Hd a E) as [H3|H3]; [ left; exact H3 | right; exact H3 ].
  - rewrite (mem_congr a (gr a) _ _ (LVr_rx gt gr G Tm T1 a Hr Hfr)).
    destruct (AtomSetImpl.mem (gr a) (LVr G Tm T1)) eqn:E; [ left; reflexivity | ].
    apply AtomSetFacts.not_mem_iff in E. destruct (Hdr a E) as [H3|H3]; [ left; exact H3 | right; exact H3 ].
Qed.

(* ---- first swap: the atoms the group's row leaves free become even ---- *)

Lemma letrec_norm : forall D0 G0 fs e2 R T2 k rk N,
  pf (typ_Record R) ->
  (forall p, p `notin` dom G0 `union` fv_fields fs ->
     aftyping (LEnv D0 G0 typ_Unit (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G0)
              (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
  (forall x, x `notin` dom G0 `union` fv_exp e2 ->
     atyping D0 ((x ~ gen (pin_ctx typ_Unit G0) (typ_Record R) k rk) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  GEv_any G0 -> EvT T2 -> Dsupp2 D0 N ->
  exists R', pf (typ_Record R') /\
    (forall p, p `notin` dom G0 `union` fv_fields fs ->
       aftyping (LEnv D0 G0 typ_Unit (typ_Record R') k rk) ((p ~ sch_mono (typ_Record R')) ++ G0)
                (open_fields_wrt_exp fs (e_fvar_f p)) R') /\
    (forall x, x `notin` dom G0 `union` fv_exp e2 ->
       atyping D0 ((x ~ gen (pin_ctx typ_Unit G0) (typ_Record R') k rk) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) /\
    (forall a, a `in` ftv_typ (typ_Record R') -> a `in` LVt G0 typ_Unit (typ_Record R') \/ ev a) /\
    (forall r, r `in` frv_typ (typ_Record R') -> r `in` LVr G0 typ_Unit (typ_Record R') \/ ev r).
Proof.
  intros D0 G0 fs e2 R T2 k rk N Hp HF Hb HG HT HD.
  set (T1 := typ_Record R) in *. set (Tm := typ_Unit) in *.
  assert (HFx : EvS (Fxs G0 N T2)) by exact (Fxs_ev G0 N T2 HG (proj2 (proj2 HD)) HT).
  destruct (mk_rename_even_sig2 (AtomSetImpl.diff (ftv_typ T1) (LVt G0 Tm T1 `union` Fxs G0 N T2))
              (Bhs (Fxs G0 N T2) (LVt G0 Tm T1) (LVr G0 Tm T1) T1 Tm)) as [ht Hht].
  destruct (mk_rename_even_sig2 (AtomSetImpl.diff (frv_typ T1) (LVr G0 Tm T1 `union` Fxs G0 N T2))
              (Bhs (Fxs G0 N T2) (LVt G0 Tm T1) (LVr G0 Tm T1) T1 Tm)) as [hr Hhr].
  assert (HBt : (LVt G0 Tm T1 `union` Fxs G0 N T2) [<=] Bhs (Fxs G0 N T2) (LVt G0 Tm T1) (LVr G0 Tm T1) T1 Tm)
    by (unfold Bhs; fsetdec).
  assert (HBr : (LVr G0 Tm T1 `union` Fxs G0 N T2) [<=] Bhs (Fxs G0 N T2) (LVt G0 Tm T1) (LVr G0 Tm T1) T1 Tm)
    by (unfold Bhs; fsetdec).
  pose proof (Rn_fixes ht _ _ _ _ Hht HBt) as Ft. pose proof (Rn_fixes hr _ _ _ _ Hhr HBr) as Fr.
  pose proof (proj1 Hht) as Hit. pose proof (proj1 Hhr) as Hir.
  assert (HFt : forall a, a `in` Fxs G0 N T2 -> ht a = a) by (intros a Ha; apply Ft; fsetdec).
  assert (HFr : forall a, a `in` Fxs G0 N T2 -> hr a = a) by (intros a Ha; apply Fr; fsetdec).
  assert (HVt : forall a, a `in` LVt G0 Tm T1 -> ht a = a) by (intros a Ha; apply Ft; fsetdec).
  assert (HVr : forall a, a `in` LVr G0 Tm T1 -> hr a = a) by (intros a Ha; apply Fr; fsetdec).
  assert (Hfx : forall a, a `in` ftv_ctx G0 -> ht a = a)
    by (intros a Ha; apply HFt; unfold Fxs, gats; fsetdec).
  assert (Hfr : forall a, a `in` frv_ctx G0 -> hr a = a)
    by (intros a Ha; apply HFr; unfold Fxs, gats; fsetdec).
  assert (HDe : denv_eq (dperm ht hr D0) D0).
  { apply (dperm_eq ht hr D0 N HD Hit Hir). split; intros a Ha; [ apply HFt | apply HFr ]; unfold Fxs; fsetdec. }
  assert (HT2 : rxp ht hr T2 = T2).
  { apply rxp_fix; intros a Ha; [ apply HFt | apply HFr ]; unfold Fxs, ats; fsetdec. }
  assert (HV : forall a, a `in` LVt G0 (rxp ht hr Tm) (rxp ht hr T1) <-> a `in` LVt G0 Tm T1).
  { intro a. rewrite (LVt_rx ht hr G0 Tm T1 a Hit Hfx). exact (fix_in_iffA ht _ a Hit HVt). }
  assert (HVR : forall a, a `in` LVr G0 (rxp ht hr Tm) (rxp ht hr T1) <-> a `in` LVr G0 Tm T1).
  { intro a. rewrite (LVr_rx ht hr G0 Tm T1 a Hir Hfr). exact (fix_in_iffA hr _ a Hir HVr). }
  exists (rxpr ht hr R).
  refine (conj (pf_rxp ht hr _ Hp) (conj _ (conj _ (conj _ _)))).
  - intros p Hp0.
    pose proof (move_rec_fields ht hr D0 G0 Tm T1 k rk _ R p Hit Hir Hfx Hfr
                  (fun a _ => or_introl (symmetry (proj1 HDe a))) (fun r _ => or_introl (symmetry (proj2 HDe r))) (HF p Hp0)) as H2.
    refine (proj1 (proj2 (proj2 atyping_mono_mut)) _ _ _ _ H2 _ _).
    apply env_mono_of_eq. apply LEnv_k.
    + intros a Ha. rewrite (HVt a (proj1 (HV a) Ha)). reflexivity.
    + intros r Hr0. rewrite (HVr r (proj1 (HVR r) Hr0)). reflexivity.
  - refine (move_let_body ht hr D0 G0 Tm T1 k rk k rk T2 e2 Hit Hir Hfx Hfr HDe HT2 _ _ Hb).
    + intros a Ha. rewrite (HVt a (proj1 (HV a) Ha)). reflexivity.
    + intros r Hr0. rewrite (HVr r (proj1 (HVR r) Hr0)). reflexivity.
  - intros a Ha. apply (in_ftv_rxp ht hr T1 a Hit) in Ha.
    destruct (Rn_atoms ht _ _ _ _ Hht HBt HFx a Ha) as [Hv|He]; [ left; exact (proj2 (HV a) Hv) | right; exact He ].
  - intros a Ha. apply (in_frv_rxp ht hr T1 a Hir) in Ha.
    destruct (Rn_atoms hr _ _ _ _ Hhr HBr HFx a Ha) as [Hv|He]; [ left; exact (proj2 (HVR a) Hv) | right; exact He ].
Qed.

(* ---- second swap: the generalized atoms, for each avoid-set ---- *)

Lemma cv_letrec : forall D0 G0 fs e2 R T2 k rk N,
  is_fn_group fs = true -> pf (typ_Record R) ->
  (forall p, p `notin` dom G0 `union` fv_fields fs ->
     aftyping (LEnv D0 G0 typ_Unit (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G0)
              (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
  (forall x, x `notin` dom G0 `union` fv_exp e2 ->
     atyping D0 ((x ~ gen (pin_ctx typ_Unit G0) (typ_Record R) k rk) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  GEv_any G0 -> EvT T2 -> Dsupp2 D0 N ->
  (forall p D' R' N', p `notin` dom G0 `union` fv_fields fs ->
     aftyping D' ((p ~ sch_mono (typ_Record R')) ++ G0) (open_fields_wrt_exp fs (e_fvar_f p)) R' ->
     EvT (typ_Record R') -> Dsupp2 D' N' ->
     ftypingQ D' ((p ~ sch_mono (typ_Record R')) ++ G0) (open_fields_wrt_exp fs (e_fvar_f p)) R') ->
  (forall x s, x `notin` dom G0 `union` fv_exp e2 -> GEv_any ((x ~ s) ++ G0) ->
     atyping D0 ((x ~ s) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2 ->
     ctypingQ D0 ((x ~ s) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  ctypingQ D0 G0 (e_letrec fs e2) T2.
Proof.
  intros D0 G0 fs e2 R T2 k rk N Hfg Hp HF Hb HG HT HD IHf IHb.
  destruct (letrec_norm D0 G0 fs e2 R T2 k rk N Hp HF Hb HG HT HD)
    as (R' & Hp' & HF' & Hb' & Ev1 & Ev2). clear Hp HF Hb.
  set (T1' := typ_Record R') in *. set (Tm' := typ_Unit) in *.
  set (gt := gtB G0 N T1' Tm'). set (gr := grB G0 N T1' Tm').
  assert (Hrt : forall B, Rn (gt B) (LVt G0 Tm' T1') (B `union` Fzs G0 N T1' Tm')) by (intro B; exact (gtB_Rn G0 N T1' Tm' B)).
  assert (Hrr : forall B, Rn (gr B) (LVr G0 Tm' T1') (B `union` Fzs G0 N T1' Tm')) by (intro B; exact (grB_Rn G0 N T1' Tm' B)).
  assert (Ft : forall B a, a `in` ftv_ctx (pin_ctx Tm' G0) -> gt B a = a).
  { intros B a Ha. apply (Rn_fix _ _ _ _ (Hrt B)).
    - unfold LVt. intro H. apply AtomSetFacts.diff_iff in H. exact (proj2 H Ha).
    - rewrite ftv_pin_ctx in Ha. unfold Fzs, Bhs, gats, ats. revert Ha. fsetdec. }
  assert (Fr : forall B a, a `in` frv_ctx (pin_ctx Tm' G0) -> gr B a = a).
  { intros B a Ha. apply (Rn_fix _ _ _ _ (Hrr B)).
    - unfold LVr. intro H. apply AtomSetFacts.diff_iff in H. exact (proj2 H Ha).
    - rewrite frv_pin_ctx in Ha. unfold Fzs, Bhs, gats, ats. revert Ha. fsetdec. }
  assert (Hfx : forall B a, a `in` ftv_ctx G0 -> gt B a = a)
    by (intros B a Ha; apply Ft; rewrite ftv_pin_ctx; revert Ha; fsetdec).
  assert (Hfr : forall B a, a `in` frv_ctx G0 -> gr B a = a)
    by (intros B a Ha; apply Fr; rewrite frv_pin_ctx; revert Ha; fsetdec).
  assert (HTm : forall B, rxp (gt B) (gr B) Tm' = Tm').
  { intros B. apply rxp_fix; intros a Ha; [ apply Ft | apply Fr ]; rewrite ?ftv_pin_ctx, ?frv_pin_ctx; revert Ha; fsetdec. }
  assert (HLt : forall B a, a `in` LVt G0 Tm' (rxp (gt B) (gr B) T1') <-> gt B a `in` LVt G0 Tm' T1').
  { intros B a. pose proof (LVt_rx (gt B) (gr B) G0 Tm' T1' a (proj1 (Hrt B)) (Hfx B)) as H. rewrite (HTm B) in H. exact H. }
  assert (HLr : forall B a, a `in` LVr G0 Tm' (rxp (gt B) (gr B) T1') <-> gr B a `in` LVr G0 Tm' T1').
  { intros B a. pose proof (LVr_rx (gt B) (gr B) G0 Tm' T1' a (proj1 (Hrr B)) (Hfr B)) as H. rewrite (HTm B) in H. exact H. }
  assert (HEt : forall B, EvS (LVt G0 Tm' (rxp (gt B) (gr B) T1'))).
  { intros B a Ha. apply (HLt B) in Ha. exact (proj1 (proj2 (Rn_back _ _ _ a (Hrt B) Ha))). }
  assert (HEr : forall B, EvS (LVr G0 Tm' (rxp (gt B) (gr B) T1'))).
  { intros B a Ha. apply (HLr B) in Ha. exact (proj1 (proj2 (Rn_back _ _ _ a (Hrr B) Ha))). }
  assert (HEv : forall B, EvT (rxp (gt B) (gr B) T1')).
  { intros B. split.
    - intros a Ha. apply (in_ftv_rxp (gt B) (gr B) T1' a (proj1 (Hrt B))) in Ha.
      refine (Rn_ev _ _ _ (ftv_typ T1') (Hrt B) _ Ev1 a Ha). unfold Fzs, Bhs, ats. fsetdec.
    - intros a Ha. apply (in_frv_rxp (gt B) (gr B) T1' a (proj1 (Hrr B))) in Ha.
      refine (Rn_ev _ _ _ (frv_typ T1') (Hrr B) _ Ev2 a Ha). unfold Fzs, Bhs, ats. fsetdec. }
  refine (CQ_Letrec D0 G0 fs e2 T2 (fun B => rxpr (gt B) (gr B) R') (fun B a => k (gt B a)) (fun B r => rk (gr B r))
            Hfg _ _ _ _ _).
  - intros B. cbv beta. exact (conj (HEv B) (pf_rxp _ _ _ Hp')).
  - intros B a Ha. cbv beta in Ha. apply (HLt B) in Ha.
    pose proof (proj2 (proj2 (Rn_back _ _ _ _ (Hrt B) Ha))) as H. revert H. fsetdec.
  - intros B r Hr0. cbv beta in Hr0. apply (HLr B) in Hr0.
    pose proof (proj2 (proj2 (Rn_back _ _ _ _ (Hrr B) Hr0))) as H. revert H. fsetdec.
  - intros B p Hp0. cbv beta.
    assert (Hd : forall a, gt B a `notin` LVt G0 Tm' T1' -> dsort D0 a = dsort D0 (gt B a) \/ dsort D0 (gt B a) = k_Any).
    { intros a Hn. destruct (gt B a == a) as [E|Ne]; [ left; rewrite E; reflexivity | ].
      destruct (mem_cases a (LVt G0 Tm' T1')) as [Hv|Hv].
      - right. destruct (Hrt B) as (_ & H2 & _). destruct (H2 a Hv) as (_ & Hnb & _).
        apply (proj1 HD). intro Hin. apply Hnb. unfold Fzs, Bhs. revert Hin. fsetdec.
      - exfalso. destruct (Hrt B) as (_ & _ & H3). exact (Hn (proj2 (proj2 (H3 a Hv Ne)))). }
    assert (Hdr : forall r, gr B r `notin` LVr G0 Tm' T1' -> drk D0 r = drk D0 (gr B r) \/ drk D0 (gr B r) = rk_any).
    { intros r Hn. destruct (gr B r == r) as [E|Ne]; [ left; rewrite E; reflexivity | ].
      destruct (mem_cases r (LVr G0 Tm' T1')) as [Hv|Hv].
      - right. destruct (Hrr B) as (_ & H2 & _). destruct (H2 r Hv) as (_ & Hnb & _).
        apply (proj1 (proj2 HD)). intro Hin. apply Hnb. unfold Fzs, Bhs. revert Hin. fsetdec.
      - exfalso. destruct (Hrr B) as (_ & _ & H3). exact (Hn (proj2 (proj2 (H3 r Hv Ne)))). }
    pose proof (move_rec_fields (gt B) (gr B) D0 G0 Tm' T1' k rk _ R' p (proj1 (Hrt B)) (proj1 (Hrr B)) (Hfx B) (Hfr B)
                  Hd Hdr (HF' p Hp0)) as H2.
    rewrite (HTm B) in H2.
    exact (IHf p _ (rxpr (gt B) (gr B) R') _ Hp0 H2 (HEv B) (Dsupp2_LEnv D0 N G0 Tm' _ _ _ HD (HEt B) (HEr B))).
  - intros B x Hx. cbv beta.
    pose proof (Hb' x Hx) as H3.
    pose proof (atyping_al _ _ _ _ H3 ((x ~ gen (pin_ctx Tm' G0) (rxp (gt B) (gr B) T1') (fun a => k (gt B a)) (fun r => rk (gr B r))) ++ G0)
                  (ctx_alA_cons x _ _ _ _ (gen_al_swap (gt B) (gr B) Tm' G0 T1' k rk (proj1 (Hrt B)) (proj1 (Hrr B)) (Ft B) (Fr B))
                     (ctx_alA_refl G0))) as H4.
    refine (IHb x (gen (pin_ctx Tm' G0) (rxp (gt B) (gr B) T1') (fun a => k (gt B a)) (fun r => rk (gr B r))) Hx _ H4).
    exact (GEv_cons_any x (gen (pin_ctx Tm' G0) (rxp (gt B) (gr B) T1') (fun a => k (gt B a)) (fun r => rk (gr B r))) G0 (HEv B) HG).
Qed.
