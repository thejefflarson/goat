(* Completeness of algorithm W, stage 7.9k (part C): the generalizing [let]
   (docs/archive/phase7-proof-plan.md).

   [ctypingQ]'s [CQ_Let] reads the binding at every avoid-set [B] (Completeness/Fragment/Induction.v):
   its type, sort functions and environment are functions of [B], and the atoms
   it generalizes avoid [B] and are even.  A derivation of [atyping]'s [AT_LetG]
   names whatever atoms it likes, so the conversion renames it twice.

   First, [let_norm] moves the atoms of the binding's type that the scheme leaves
   free (the ones a context or the pinning type [Tm] mentions) to even atoms, by
   one swap that fixes the context, the support [N] and the let's own type
   [T2]; the derivation and the body move with it, so the generalized atoms are
   the only non-even atoms left.  Second, for each [B] a swap of the generalized
   atoms alone, to fresh even atoms outside [B], sends the bound term's
   derivation to one under the renamed [LEnv].  The environment of the bound
   term differs from the renamed one only at atoms that the swap sends out of
   the support, so the derivation moves by [atyping_mono] (a refinement of
   sorts), not by an equality of environments.  The body keeps its derivation:
   the scheme it reads has the same instances as the renamed scheme, so
   [atyping_al] moves it.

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
Require Import Stdlib.Logic.ConstructiveEpsilon.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- a renaming of a finite set to even atoms, as a function ---- *)

(* [f] is an involution that sends [V] to even atoms outside [B] and [V], and
   moves no other atom except to [V] from an even atom outside [B]. *)
Definition Rn (f : atom -> atom) (V B : atoms) : Prop :=
  inv f /\
  (forall x, x `in` V -> ev (f x) /\ f x `notin` B /\ f x `notin` V) /\
  (forall x, x `notin` V -> f x <> x -> ev x /\ x `notin` B /\ f x `in` V).

Lemma perm_combine_pre : forall vl nl, length vl = length nl -> NoDup vl -> NoDup nl ->
  (forall x, In x vl -> ~ In x nl) -> forall a, In a nl -> In (perm (combine vl nl) a) vl.
Proof.
  induction vl as [|v vl IH]; intros nl Hlen Hv Hn Hdisj a Ha; destruct nl as [|n nl]; simpl in *; try discriminate.
  - inversion Ha.
  - inversion Hlen as [Hlen']. inversion Hv as [|? ? Hvv Hv']; subst.
    inversion Hn as [|? ? Hnn Hn']; subst.
    assert (Hd' : forall x, In x vl -> ~ In x nl) by (intros x Hx HC; apply (Hdisj x); simpl; auto).
    destruct Ha as [E|Ha].
    + subst a. rewrite perm_fix.
      * assert (Hq : transp v n n = v) by (pose proof (transp_invol v n v) as H0; rewrite transp_l in H0; exact H0).
        rewrite Hq. left. reflexivity.
      * rewrite In_supp_combine by auto. intros [HC|HC]; [ apply (Hdisj n); simpl; auto | contradiction ].
    + assert (Hin := IH nl Hlen' Hv' Hn' Hd' a Ha).
      assert (Hmv : perm (combine vl nl) a <> v) by (intro HC; apply Hvv; rewrite <- HC; exact Hin).
      assert (Hmn : perm (combine vl nl) a <> n).
      { intro HC. rewrite HC in Hin. apply (Hdisj n); simpl; auto. }
      rewrite (transp_fix v n (perm (combine vl nl) a) Hmv Hmn).
      right; exact Hin.
Qed.

Lemma mk_rename_even_sig2 : forall V B : atoms, {f : atom -> atom | Rn f V B}.
Proof.
  intros V B.
  set (vl := AtomSetImpl.elements V).
  destruct (fresh_even_list_sig (length vl) (B `union` V)) as (nt & Hlen' & Hnn & Hnt).
  assert (Hlen : length vl = length nt) by (symmetry; exact Hlen').
  assert (Hnv : NoDup vl) by apply NoDup_elements.
  assert (Hdisj : forall x, In x vl -> ~ In x nt).
  { intros x Hx HC. destruct (Hnt x HC) as [_ Hn]. apply Hn. apply In_elements_freshening in Hx. fsetdec. }
  exists (perm (combine vl nt)).
  refine (conj _ (conj _ _)).
  - intro x. apply perm_invol. apply nodup_supp_combine; auto.
  - intros x Hx. assert (Hi : In (perm (combine vl nt) x) nt)
      by (apply perm_combine_img; auto; apply In_elements_freshening; auto).
    destruct (Hnt _ Hi) as [H1 H2]. refine (conj H1 (conj _ _)); fsetdec.
  - intros x HxV Hne.
    destruct (in_dec (fun a b : atom => a == b) x nt) as [Hn|Hn].
    + destruct (Hnt x Hn) as [H1 H2]. refine (conj H1 (conj _ _)); [ fsetdec | ].
      apply In_elements_freshening. apply perm_combine_pre; auto.
    + exfalso. apply Hne. apply perm_fix. rewrite In_supp_combine by auto. intros [HC|HC];
        [ apply HxV; apply In_elements_freshening; exact HC | exact (Hn HC) ].
Qed.

Lemma Rn_fix : forall f V B x, Rn f V B -> x `notin` V -> x `in` B -> f x = x.
Proof.
  intros f V B x (_ & _ & H3) HxV HxB. destruct (f x == x) as [E|Ne]; [ exact E | exfalso ].
  destruct (H3 x HxV Ne) as (_ & Hb & _). exact (Hb HxB).
Qed.

Lemma Rn_back : forall f V B x, Rn f V B -> f x `in` V -> x `notin` V /\ ev x /\ x `notin` B.
Proof.
  intros f V B x (Hi & H2 & H3) Hv.
  assert (HxV : x `notin` V) by (intro Hx; destruct (H2 x Hx) as (_ & _ & Hn); exact (Hn Hv)).
  refine (conj HxV _). destruct (f x == x) as [E|Ne].
  - exfalso. apply HxV. rewrite E in Hv. exact Hv.
  - destruct (H3 x HxV Ne) as (A & Bb & _). exact (conj A Bb).
Qed.

Lemma Rn_ev : forall f V B (S : atoms), Rn f V B -> S [<=] B ->
  (forall a, a `in` S -> a `in` V \/ ev a) -> forall a, f a `in` S -> ev a.
Proof.
  intros f V B S Hrn HS HSe a Ha. destruct (mem_cases (f a) V) as [Hv|Hv].
  - exact (proj1 (proj2 (Rn_back f V B a Hrn Hv))).
  - destruct (HSe _ Ha) as [H|He]; [ exfalso; exact (Hv H) | ].
    destruct (f a == a) as [E|Ne]; [ rewrite <- E; exact He | ].
    destruct Hrn as (Hi & H2 & H3). destruct (mem_cases a V) as [Hav|Hav].
    + exfalso. destruct (H2 a Hav) as (_ & Hb & _). exact (Hb (HS _ Ha)).
    + exact (proj1 (H3 a Hav Ne)).
Qed.

(* ---- schemes of a [let] under a swap ---- *)

Lemma gen_fn_equiv : forall G T k k' rk rk',
  (forall a, a `in` AtomSetImpl.diff (ftv_typ T) (ftv_ctx G) -> k a = k' a) ->
  (forall r, r `in` AtomSetImpl.diff (frv_typ T) (frv_ctx G) -> rk r = rk' r) ->
  sch_equiv (gen G T k rk) (gen G T k' rk').
Proof.
  intros G T k k' rk rk' Hk Hr. unfold sch_equiv, gen. cbn [s_tq s_rq s_body s_sk s_rk].
  exact (conj (reflexivity _) (conj (reflexivity _) (conj eq_refl (conj Hk Hr)))).
Qed.

Lemma ctx_rctx_sets : forall gt gr G, inv gt -> inv gr ->
  (forall a, a `in` ftv_ctx G -> gt a = a) -> (forall r, r `in` frv_ctx G -> gr r = r) ->
  ftv_ctx (rctx_any_schemes gt gr G) [=] ftv_ctx G /\ frv_ctx (rctx_any_schemes gt gr G) [=] frv_ctx G.
Proof.
  intros gt gr G Ht Hr Hft Hfr. pose proof (ctx_alA_rctx gt gr G Ht Hr Hft Hfr) as H.
  exact (conj (ctx_alA_ftv _ _ H) (ctx_alA_frv _ _ H)).
Qed.

(* A scheme that generalizes over the pinned context has the same instances as
   the renaming of its type, when the renaming fixes the pinned context. *)
Lemma gen_al_swap : forall gt gr Tm G T k rk, inv gt -> inv gr ->
  (forall a, a `in` ftv_ctx (pin_ctx Tm G) -> gt a = a) -> (forall r, r `in` frv_ctx (pin_ctx Tm G) -> gr r = r) ->
  sch_alA (gen (pin_ctx Tm G) T k rk)
          (gen (pin_ctx Tm G) (rxp gt gr T) (fun a => k (gt a)) (fun r => rk (gr r))).
Proof.
  intros gt gr Tm G T k rk Ht Hr Hft Hfr.
  assert (HTm : rxp gt gr Tm = Tm).
  { apply rxp_fix; intros a Ha; [ apply Hft | apply Hfr ]; rewrite ?ftv_pin_ctx, ?frv_pin_ctx; fsetdec. }
  destruct (ctx_rctx_sets gt gr G Ht Hr) as [HG1 HG2];
    [ intros a Ha; apply Hft; rewrite ftv_pin_ctx; fsetdec | intros a Ha; apply Hfr; rewrite frv_pin_ctx; fsetdec | ].
  refine (sch_alA_trans _ _ _ (sch_alA_rsch_sym gt gr _ Ht Hr _ _) (sch_alA_equiv _ _ _)).
  - intros a Ha. apply Hft. unfold ftv_sch, gen in Ha. cbn [s_body s_tq] in Ha. revert Ha. fsetdec.
  - intros a Ha. apply Hfr. unfold frv_sch, gen in Ha. cbn [s_body s_rq] in Ha. revert Ha. fsetdec.
  - pose proof (gen_rsch_equiv gt gr Tm G T k rk Ht Hr) as E1. rewrite HTm in E1.
    exact (sch_equiv_trans _ _ _ E1 (gen_ctx_equiv_any_schemes (rctx_any_schemes gt gr G) G Tm (rxp gt gr T) _ _ HG1 HG2)).
Qed.

Lemma LVt_rx : forall gt gr G Tm T a, inv gt -> (forall b, b `in` ftv_ctx G -> gt b = b) ->
  a `in` LVt G (rxp gt gr Tm) (rxp gt gr T) <-> gt a `in` LVt G Tm T.
Proof.
  intros gt gr G Tm T a Ht Hfx. unfold LVt.
  rewrite !AtomSetFacts.diff_iff, !ftv_pin_ctx, !AtomSetFacts.union_iff,
    (in_ftv_rxp gt gr T a Ht), (in_ftv_rxp gt gr Tm a Ht), (fix_in_iffA gt _ a Ht Hfx). tauto.
Qed.

Lemma LVr_rx : forall gt gr G Tm T a, inv gr -> (forall b, b `in` frv_ctx G -> gr b = b) ->
  a `in` LVr G (rxp gt gr Tm) (rxp gt gr T) <-> gr a `in` LVr G Tm T.
Proof.
  intros gt gr G Tm T a Hr Hfx. unfold LVr.
  rewrite !AtomSetFacts.diff_iff, !frv_pin_ctx, !AtomSetFacts.union_iff,
    (in_frv_rxp gt gr T a Hr), (in_frv_rxp gt gr Tm a Hr), (fix_in_iffA gr _ a Hr Hfx). tauto.
Qed.

(* ---- moving the pieces of a [let] along a swap ---- *)

(* The bound term moves to the renamed [LEnv].  Outside the generalized atoms
   the environment may only refine: an atom the swap moves out of the
   generalized set takes its sort from the support. *)
Lemma move_let_bound : forall gt gr D G Tm T1 k rk e1, inv gt -> inv gr ->
  (forall a, a `in` ftv_ctx G -> gt a = a) -> (forall r, r `in` frv_ctx G -> gr r = r) ->
  (forall a, gt a `notin` LVt G Tm T1 -> dsort D a = dsort D (gt a) \/ dsort D (gt a) = k_Any) ->
  (forall r, gr r `notin` LVr G Tm T1 -> drk D r = drk D (gr r) \/ drk D (gr r) = rk_any) ->
  atyping (LEnv D G Tm T1 k rk) G e1 T1 ->
  atyping (LEnv D G (rxp gt gr Tm) (rxp gt gr T1) (fun a => k (gt a)) (fun r => rk (gr r))) G e1 (rxp gt gr T1).
Proof.
  intros gt gr D G Tm T1 k rk e1 Ht Hr Hfx Hfr Hd Hdr H.
  pose proof (atyping_ren gt gr _ G e1 T1 Ht Hr H _ (denv_eq_refl (dperm gt gr (LEnv D G Tm T1 k rk)))) as H1.
  pose proof (atyping_al _ _ _ _ H1 G (ctx_alA_rctx gt gr G Ht Hr Hfx Hfr)) as H2.
  refine (atyping_mono _ _ _ _ H2 _ _).
  split; intro a; unfold dperm, LEnv, ext, extr; cbn [dsort drk].
  - rewrite (mem_congr a (gt a) _ _ (LVt_rx gt gr G Tm T1 a Ht Hfx)).
    destruct (AtomSetImpl.mem (gt a) (LVt G Tm T1)) eqn:E; [ left; reflexivity | ].
    apply AtomSetFacts.not_mem_iff in E. destruct (Hd a E) as [H3|H3]; [ left; exact H3 | right; exact H3 ].
  - rewrite (mem_congr a (gr a) _ _ (LVr_rx gt gr G Tm T1 a Hr Hfr)).
    destruct (AtomSetImpl.mem (gr a) (LVr G Tm T1)) eqn:E; [ left; reflexivity | ].
    apply AtomSetFacts.not_mem_iff in E. destruct (Hdr a E) as [H3|H3]; [ left; exact H3 | right; exact H3 ].
Qed.

(* The body moves with the renamed scheme, when the swap leaves the
   environment and the body's type alone. *)
Lemma move_let_body : forall gt gr D G Tm T1 k rk k' rk' T2 e2, inv gt -> inv gr ->
  (forall a, a `in` ftv_ctx G -> gt a = a) -> (forall r, r `in` frv_ctx G -> gr r = r) ->
  denv_eq (dperm gt gr D) D -> rxp gt gr T2 = T2 ->
  (forall a, a `in` LVt G (rxp gt gr Tm) (rxp gt gr T1) -> k' a = k (gt a)) ->
  (forall r, r `in` LVr G (rxp gt gr Tm) (rxp gt gr T1) -> rk' r = rk (gr r)) ->
  (forall x, x `notin` dom G `union` fv_exp e2 ->
     atyping D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  forall x, x `notin` dom G `union` fv_exp e2 ->
    atyping D ((x ~ gen (pin_ctx (rxp gt gr Tm) G) (rxp gt gr T1) k' rk') ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2.
Proof.
  intros gt gr D G Tm T1 k rk k' rk' T2 e2 Ht Hr Hfx Hfr HD HT2 Hk Hrk Hb x Hx.
  destruct (ctx_rctx_sets gt gr G Ht Hr Hfx Hfr) as [HG1 HG2].
  pose proof (atyping_ren gt gr D _ _ T2 Ht Hr (Hb x Hx) D HD) as H1. rewrite HT2 in H1.
  refine (atyping_al _ _ _ _ H1 _ (ctx_alA_cons x _ _ _ _ (sch_alA_equiv _ _ _) (ctx_alA_rctx gt gr G Ht Hr Hfx Hfr))).
  eapply sch_equiv_trans; [ exact (gen_rsch_equiv gt gr Tm G T1 k rk Ht Hr) | ].
  eapply sch_equiv_trans; [ exact (gen_ctx_equiv_any_schemes (rctx_any_schemes gt gr G) G (rxp gt gr Tm) (rxp gt gr T1) _ _ HG1 HG2) | ].
  apply gen_fn_equiv; [ intros a Ha; symmetry; apply Hk; exact Ha | intros r Hr0; symmetry; apply Hrk; exact Hr0 ].
Qed.

(* ---- first swap: the atoms the scheme leaves free become even ---- *)

Definition Fxs (G : ctx) (N : atoms) (T : typ) : atoms := gats G `union` N `union` ats T.

Definition Bhs (F V Vr : atoms) (T1 Tm : typ) : atoms := F `union` V `union` Vr `union` ats T1 `union` ats Tm.

Lemma Fxs_ev : forall G N T, GEv_any G -> EvS N -> EvT T -> EvS (Fxs G N T).
Proof.
  intros G N T HG HN HT a Ha. unfold Fxs in Ha.
  destruct (mem_cases a (gats G)) as [H1|H1]; [ exact (HG a H1) | ].
  destruct (mem_cases a N) as [H2|H2]; [ exact (HN a H2) | ].
  destruct (mem_cases a (ats T)) as [H3|H3]; [ exact (EvT_ats _ HT a H3) | exfalso; revert Ha H1 H2 H3; fsetdec ].
Qed.

Lemma Rn_fixes : forall f (S V F Bh : atoms), Rn f (AtomSetImpl.diff S (V `union` F)) Bh ->
  (V `union` F) [<=] Bh -> forall a, a `in` V `union` F -> f a = a.
Proof.
  intros f S V F Bh Hrn Hs a Ha. apply (Rn_fix f _ Bh a Hrn).
  - intro Hd. apply AtomSetFacts.diff_iff in Hd. exact (proj2 Hd Ha).
  - exact (Hs a Ha).
Qed.

Lemma Rn_atoms : forall f (S V F Bh : atoms), Rn f (AtomSetImpl.diff S (V `union` F)) Bh ->
  (V `union` F) [<=] Bh -> EvS F -> forall a, f a `in` S -> a `in` V \/ ev a.
Proof.
  intros f S V F Bh Hrn Hs HF a Ha. destruct (mem_cases (f a) (AtomSetImpl.diff S (V `union` F))) as [Hd|Hd].
  - right. destruct Hrn as (Hi & H2 & _). destruct (H2 _ Hd) as (He & _). rewrite Hi in He. exact He.
  - assert (Hvf : f a `in` V `union` F).
    { destruct (mem_cases (f a) (V `union` F)) as [H|H]; [ exact H | exfalso; apply Hd ].
      apply AtomSetFacts.diff_iff. exact (conj Ha H). }
    pose proof (Rn_fixes f S V F Bh Hrn Hs _ Hvf) as E. destruct Hrn as (Hi & _). rewrite Hi in E.
    rewrite <- E in Hvf. apply AtomSetFacts.union_iff in Hvf. destruct Hvf as [Hv|Hf]; [ left; exact Hv | right; exact (HF a Hf) ].
Qed.

Lemma let_norm : forall D0 G0 e1 e2 T1 T2 k rk Tm N,
  pf T1 -> lit_pinned e1 (LVt G0 Tm T1) k ->
  atyping (LEnv D0 G0 Tm T1 k rk) G0 e1 T1 ->
  (forall x, x `notin` dom G0 `union` fv_exp e2 ->
     atyping D0 ((x ~ gen (pin_ctx Tm G0) T1 k rk) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  GEv_any G0 -> EvT T2 -> Dsupp2 D0 N ->
  exists Tm' T1', pf T1' /\ lit_pinned e1 (LVt G0 Tm' T1') k /\
    atyping (LEnv D0 G0 Tm' T1' k rk) G0 e1 T1' /\
    (forall x, x `notin` dom G0 `union` fv_exp e2 ->
       atyping D0 ((x ~ gen (pin_ctx Tm' G0) T1' k rk) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) /\
    (forall a, a `in` ftv_typ T1' -> a `in` LVt G0 Tm' T1' \/ ev a) /\
    (forall r, r `in` frv_typ T1' -> r `in` LVr G0 Tm' T1' \/ ev r).
Proof.
  intros D0 G0 e1 e2 T1 T2 k rk Tm N Hp Hl H1 Hb HG HT HD.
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
  exists (rxp ht hr Tm), (rxp ht hr T1).
  refine (conj (pf_rxp ht hr _ Hp) (conj _ (conj _ (conj _ (conj _ _))))).
  - intros Hc a Ha. exact (Hl Hc a (proj1 (HV a) Ha)).
  - pose proof (move_let_bound ht hr D0 G0 Tm T1 k rk e1 Hit Hir Hfx Hfr
                  (fun a _ => or_introl (symmetry (proj1 HDe a))) (fun r _ => or_introl (symmetry (proj2 HDe r))) H1) as H2.
    refine (atyping_pw _ _ _ _ H2 _ (LEnv_k D0 G0 _ _ _ _ _ _ _ _)).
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

Definition Fzs (G : ctx) (N : atoms) (T1 Tm : typ) : atoms :=
  Bhs (gats G `union` N) (LVt G Tm T1) (LVr G Tm T1) T1 Tm.

Definition gtB (G : ctx) (N : atoms) (T1 Tm : typ) (B : atoms) : atom -> atom :=
  proj1_sig (mk_rename_even_sig2 (LVt G Tm T1) (B `union` Fzs G N T1 Tm)).

Definition grB (G : ctx) (N : atoms) (T1 Tm : typ) (B : atoms) : atom -> atom :=
  proj1_sig (mk_rename_even_sig2 (LVr G Tm T1) (B `union` Fzs G N T1 Tm)).

Lemma gtB_Rn : forall G N T1 Tm B, Rn (gtB G N T1 Tm B) (LVt G Tm T1) (B `union` Fzs G N T1 Tm).
Proof. intros G N T1 Tm B. exact (proj2_sig (mk_rename_even_sig2 (LVt G Tm T1) (B `union` Fzs G N T1 Tm))). Qed.

Lemma grB_Rn : forall G N T1 Tm B, Rn (grB G N T1 Tm B) (LVr G Tm T1) (B `union` Fzs G N T1 Tm).
Proof. intros G N T1 Tm B. exact (proj2_sig (mk_rename_even_sig2 (LVr G Tm T1) (B `union` Fzs G N T1 Tm))). Qed.

Lemma cv_letG : forall D0 G0 e1 e2 T1 T2 k rk Tm N,
  is_gen_value e1 = true -> pf T1 -> lit_pinned e1 (LVt G0 Tm T1) k ->
  atyping (LEnv D0 G0 Tm T1 k rk) G0 e1 T1 ->
  (forall x, x `notin` dom G0 `union` fv_exp e2 ->
     atyping D0 ((x ~ gen (pin_ctx Tm G0) T1 k rk) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  GEv_any G0 -> EvT T2 -> Dsupp2 D0 N ->
  (forall D' T N', atyping D' G0 e1 T -> EvT T -> Dsupp2 D' N' -> ctypingQ D' G0 e1 T) ->
  (forall x s, x `notin` dom G0 `union` fv_exp e2 -> GEv_any ((x ~ s) ++ G0) ->
     atyping D0 ((x ~ s) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2 ->
     ctypingQ D0 ((x ~ s) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  ctypingQ D0 G0 (e_let e1 e2) T2.
Proof.
  intros D0 G0 e1 e2 T1 T2 k rk Tm N Hg Hp Hl H1 Hb HG HT HD IHe IHb.
  destruct (let_norm D0 G0 e1 e2 T1 T2 k rk Tm N Hp Hl H1 Hb HG HT HD)
    as (Tm' & T1' & Hp' & Hl' & H1' & Hb' & Ev1 & Ev2). clear Hp Hl H1 Hb.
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
  refine (CQ_Let D0 G0 e1 e2 T2 (fun B => rxp (gt B) (gr B) T1') (fun B a => k (gt B a)) (fun B r => rk (gr B r))
            (fun _ => Tm') Hg _ _ _ _ _ _).
  - intros B. cbv beta. exact (conj (HEv B) (pf_rxp _ _ _ Hp')).
  - intros B. cbv beta. intros Hc a Ha. exact (Hl' Hc _ (proj1 (HLt B a) Ha)).
  - intros B a Ha. cbv beta in Ha. apply (HLt B) in Ha.
    pose proof (proj2 (proj2 (Rn_back _ _ _ _ (Hrt B) Ha))) as H. revert H. fsetdec.
  - intros B r Hr0. cbv beta in Hr0. apply (HLr B) in Hr0.
    pose proof (proj2 (proj2 (Rn_back _ _ _ _ (Hrr B) Hr0))) as H. revert H. fsetdec.
  - intros B. cbv beta.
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
    pose proof (move_let_bound (gt B) (gr B) D0 G0 Tm' T1' k rk e1 (proj1 (Hrt B)) (proj1 (Hrr B)) (Hfx B) (Hfr B) Hd Hdr H1') as H2.
    rewrite (HTm B) in H2.
    exact (IHe _ _ _ H2 (HEv B) (Dsupp2_LEnv D0 N G0 Tm' _ _ _ HD (HEt B) (HEr B))).
  - intros B x Hx. cbv beta.
    pose proof (Hb' x Hx) as H3.
    pose proof (atyping_al _ _ _ _ H3 ((x ~ gen (pin_ctx Tm' G0) (rxp (gt B) (gr B) T1') (fun a => k (gt B a)) (fun r => rk (gr B r))) ++ G0)
                  (ctx_alA_cons x _ _ _ _ (gen_al_swap (gt B) (gr B) Tm' G0 T1' k rk (proj1 (Hrt B)) (proj1 (Hrr B)) (Ft B) (Fr B))
                     (ctx_alA_refl G0))) as H4.
    refine (IHb x (gen (pin_ctx Tm' G0) (rxp (gt B) (gr B) T1') (fun a => k (gt B a)) (fun r => rk (gr B r))) Hx _ H4).
    exact (GEv_cons_any x (gen (pin_ctx Tm' G0) (rxp (gt B) (gr B) T1') (fun a => k (gt B a)) (fun r => rk (gr B r))) G0 (HEv B) HG).
Qed.
