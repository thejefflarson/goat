(* Completeness of algorithm W, stage 7.9j (contexts of schemes, stage 7.9k part A): every invented type moves to even
   atoms (docs/archive/phase7-proof-plan.md).

   [atyping] (Completeness/Fragment/AnyRenaming.v) asks nothing of the atoms its derivation
   names.  [atyping_ctypingQ] converts a derivation to one of [ctypingQ]
   (Completeness/Fragment/Induction.v), whose types are even.  At each node the type a rule
   invents is renamed, by an involution that fixes the context and the node's
   own type, to fresh even atoms; the sub-derivations move with it
   ([atyping_ren]) before the induction hypothesis applies.  A conversion step
   keeps a type's atoms ([teq_ats]), so it needs no renaming.

   The context binds schemes.  A swap fixes the context's free atoms ([gats])
   and renames the quantifiers of its schemes with the derivation ([rctx_any_schemes]); the
   renamed context is an alpha-variant of the original ([ctx_alA_swap]), so
   [atyping_al] brings the derivation back to the original context.

   The kinding environment satisfies [Dsupp2 D N]: sort [Any] and kind [Any]
   outside a finite even set [N], and every swap fixes [N].  A [let]'s bound
   term is typed under [LEnv], which adds the generalized atoms to [N]
   ([Dsupp2_LEnv]).  A swap is a pair of involutions, one per namespace.

   [infer_complete_typing_records_any] is the closed headline; it takes any
   derivation of [atyping], whose types need not be even.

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
Require Import Goat.Inference.UnifySound.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Core.Freshen.
Require Import Goat.Completeness.Core.MonoConversion.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.Induction.
Require Import Goat.Completeness.Fragment.CasesVariables.
Require Import Goat.Completeness.Fragment.PolyLet.
Require Import Goat.Completeness.Fragment.FromTyping.
Require Import Goat.Completeness.Fragment.AnySchemes.
Require Import Goat.Completeness.Fragment.AnyRenaming.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- the free atoms of a context ---- *)

Definition gats (G : ctx) : atoms := ftv_ctx G `union` frv_ctx G.

Definition GEv_any (G : ctx) : Prop := EvS (gats G).

Lemma GEv_cons_any : forall x s G, EvT (s_body s) -> GEv_any G -> GEv_any ((x ~ s) ++ G).
Proof.
  intros x s G [H1 H2] HG a Ha. unfold gats in Ha. simpl in Ha.
  apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
  - apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    + unfold ftv_sch in Ha. apply AtomSetFacts.diff_iff in Ha. exact (H1 a (proj1 Ha)).
    + apply HG. unfold gats. fsetdec.
  - apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    + unfold frv_sch in Ha. apply AtomSetFacts.diff_iff in Ha. exact (H2 a (proj1 Ha)).
    + apply HG. unfold gats. fsetdec.
Qed.

Lemma GEv_nil : GEv_any nil.
Proof. intros a Ha. exfalso. unfold gats in Ha. simpl in Ha. revert Ha. fsetdec. Qed.

Lemma EvT_ats : forall T, EvT T -> EvS (ats T).
Proof.
  intros T [H1 H2] a Ha. unfold ats in Ha. apply AtomSetFacts.union_iff in Ha.
  destruct Ha as [Ha|Ha]; [ exact (H1 a Ha) | exact (H2 a Ha) ].
Qed.

(* ---- inversions on even types ---- *)

Lemma EvT_spine_inv : forall Ts, EvT (spine Ts) -> Forall EvT Ts.
Proof.
  induction Ts as [|T Ts IH]; intros H; [ constructor | ].
  destruct (EvT_arrow_inv _ _ H) as [H1 H2]. constructor; [ exact H1 | exact (IH H2) ].
Qed.

Lemma EvT_ext_inv : forall l T R, EvT (typ_Record (row_Ext l T R)) -> EvT T /\ EvT (typ_Record R).
Proof.
  intros l T R H. apply EvT_Record in H. destruct (EvR_ext_inv _ _ _ H) as [H1 H2].
  split; [ exact H1 | apply EvT_Record; exact H2 ].
Qed.

Lemma EvT_ext : forall l T R, EvT T -> EvT (typ_Record R) -> EvT (typ_Record (row_Ext l T R)).
Proof. intros l T R H1 H2. apply EvT_Record. apply EvR_ext; [ exact H1 | apply EvT_Record; exact H2 ]. Qed.

(* ---- a chain of conversions is one ---- *)

Lemma atyping_anc : forall D G e T, atyping D G e T -> exists T0, anc D G e T0 /\ teq T0 T.
Proof.
  intros D G e T H. induction H as [ D G e T Ha | D G e T T' H IH Ht ].
  - exists T. split; [ exact Ha | apply teq_refl ].
  - destruct IH as (T0 & Ha & Ht0). exists T0. split; [ exact Ha | exact (teq_trans _ _ _ Ht0 Ht) ].
Qed.

(* ---- the kinding environment ---- *)

(* Outside the even set [N] every type variable has sort [Any] and every row
   variable the kind [Any]: a [let]'s bound term is typed under sorts and
   kinds on the atoms it generalizes, and [N] holds them. *)
Definition Dsupp2 (D : denv) (N : atoms) : Prop :=
  (forall a, a `notin` N -> dsort D a = k_Any) /\ (forall r, r `notin` N -> drk D r = rk_any) /\ EvS N.

Lemma Dsupp2_any : Dsupp2 d_any {}.
Proof.
  refine (conj _ (conj _ _)); [ intros a _; reflexivity | intros r _; reflexivity | intros a Ha; exfalso; revert Ha; fsetdec ].
Qed.

Lemma Dsupp2_eq : forall D D2 N, denv_eq D D2 -> Dsupp2 D N -> Dsupp2 D2 N.
Proof.
  intros D D2 N [H1 H2] (H3 & H4 & H5). refine (conj _ (conj _ H5)).
  - intros a Ha. rewrite <- (H1 a). exact (H3 a Ha).
  - intros r Hr. rewrite <- (H2 r). exact (H4 r Hr).
Qed.

Lemma Dsupp2_mono : forall D N N', Dsupp2 D N -> N [<=] N' -> EvS N' -> Dsupp2 D N'.
Proof.
  intros D N N' (H1 & H2 & H3) Hs Hev. refine (conj _ (conj _ Hev)).
  - intros a Ha. apply H1. intro Hn. apply Ha. exact (Hs a Hn).
  - intros r Hr. apply H2. intro Hn. apply Hr. exact (Hs r Hn).
Qed.

(* The environment of a [let]'s bound term adds the generalized atoms to the
   even set. *)
Lemma Dsupp2_LEnv : forall D N G Tm T1 k rk, Dsupp2 D N -> EvS (LVt G Tm T1) -> EvS (LVr G Tm T1) ->
  Dsupp2 (LEnv D G Tm T1 k rk) (N `union` LVt G Tm T1 `union` LVr G Tm T1).
Proof.
  intros D N G Tm T1 k rk (H1 & H2 & H3) Hv Hr. refine (conj _ (conj _ _)).
  - intros a Ha. unfold LEnv, ext, extr. cbn [dsort].
    destruct (AtomSetImpl.mem a (LVt G Tm T1)) eqn:E.
    + apply AtomSetFacts.mem_iff in E. exfalso. revert Ha E. fsetdec.
    + apply H1. revert Ha. fsetdec.
  - intros r Hr'. unfold LEnv, ext, extr. cbn [drk].
    destruct (AtomSetImpl.mem r (LVr G Tm T1)) eqn:E.
    + apply AtomSetFacts.mem_iff in E. exfalso. revert Hr' E. fsetdec.
    + apply H2. revert Hr'. fsetdec.
  - intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha]; [ exact (H3 a Ha) | ].
    apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha]; [ exact (Hv a Ha) | exact (Hr a Ha) ].
Qed.

(* ---- the swap at a node ---- *)

(* A pair of involutions, one on type atoms and one on row atoms, that fix the
   atoms of [F]. *)
Definition FixP (gt gr : atom -> atom) (F : atoms) : Prop :=
  (forall a, a `in` F -> gt a = a) /\ (forall a, a `in` F -> gr a = a).

Lemma FixP_sub : forall gt gr F F', FixP gt gr F -> F' [<=] F -> FixP gt gr F'.
Proof. intros gt gr F F' [H1 H2] Hs. split; intros a Ha; [ apply H1 | apply H2 ]; exact (Hs a Ha). Qed.

Lemma swap_set : forall (Sx Fx : atoms), EvS Fx ->
  exists f, inv f /\ (forall a, a `in` Fx -> f a = a) /\ (forall b, f b `in` Sx -> ev b).
Proof.
  intros Sx Fx HFx.
  destruct (mk_rename_even (AtomSetImpl.diff Sx Fx) (Fx `union` Sx))
    as (f & N & Hinv & HNB & HNV & HVN & Hfix & HNev).
  assert (HfFx : forall a, a `in` Fx -> f a = a).
  { intros a Ha. apply Hfix.
    - intro Hd. apply AtomSetFacts.diff_iff in Hd. exact (proj2 Hd Ha).
    - intro Hn. apply (HNB a Hn). fsetdec. }
  refine (ex_intro _ f (conj Hinv (conj HfFx _))).
  intros b Hb. destruct (mem_cases (f b) Fx) as [Hf|Hf].
  - pose proof (HfFx _ Hf) as E. rewrite Hinv in E.
    pose proof (HFx _ Hf) as Hv. rewrite <- E in Hv. exact Hv.
  - assert (Hd : f b `in` AtomSetImpl.diff Sx Fx) by (apply AtomSetFacts.diff_iff; split; assumption).
    pose proof (HVN _ Hd) as Hn. rewrite Hinv in Hn. exact (HNev _ Hn).
Qed.

(* One involution per namespace sends the atoms of [Tn] to even atoms and
   fixes [Fx]. *)
Lemma swap_ev : forall (Tn : typ) (Fx : atoms), EvS Fx ->
  exists gt gr, inv gt /\ inv gr /\ FixP gt gr Fx /\ EvT (rxp gt gr Tn).
Proof.
  intros Tn Fx HFx.
  destruct (swap_set (ftv_typ Tn) Fx HFx) as (gt & Ht & Hft & Het).
  destruct (swap_set (frv_typ Tn) Fx HFx) as (gr & Hr & Hfr & Her).
  exists gt, gr. refine (conj Ht (conj Hr (conj (conj Hft Hfr) (conj _ _)))).
  - intros a Ha. apply (in_ftv_rxp gt gr Tn a Ht) in Ha. exact (Het a Ha).
  - intros a Ha. apply (in_frv_rxp gt gr Tn a Hr) in Ha. exact (Her a Ha).
Qed.

(* A swap that fixes the context's atoms, the kinding support [N] and the
   node's own type [Tc], and makes [Tn] even. *)
Lemma swap_node : forall G N Tc Tn, GEv_any G -> EvS N -> EvT Tc ->
  exists gt gr, inv gt /\ inv gr /\ FixP gt gr (gats G `union` N) /\ rxp gt gr Tc = Tc /\ EvT (rxp gt gr Tn).
Proof.
  intros G N Tc Tn HG HN HTc.
  destruct (swap_ev Tn (gats G `union` N `union` ats Tc)) as (gt & gr & Ht & Hr & Hfix & HE).
  - intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha]; [ exact (HG a Ha) | ].
    apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha]; [ exact (HN a Ha) | exact (EvT_ats _ HTc a Ha) ].
  - exists gt, gr. refine (conj Ht (conj Hr (conj (FixP_sub _ _ _ _ Hfix _) (conj _ HE)))); [ fsetdec | ].
    destruct Hfix as [H1 H2]. apply rxp_fix; intros a Ha; [ apply H1 | apply H2 ]; unfold ats; fsetdec.
Qed.

(* ---- moving a derivation along a swap ---- *)

Lemma dperm_eq : forall gt gr D N, Dsupp2 D N -> inv gt -> inv gr -> FixP gt gr N -> denv_eq (dperm gt gr D) D.
Proof.
  intros gt gr D N (H1 & H2 & _) Ht Hr [Hft Hfr]. split; intros a; unfold dperm; simpl.
  - destruct (mem_cases a N) as [Ha|Ha]; [ rewrite (Hft a Ha); reflexivity | ].
    assert (Hga : gt a `notin` N).
    { intro Hn. apply Ha. pose proof (Hft _ Hn) as E. rewrite Ht in E. rewrite E. exact Hn. }
    rewrite (H1 _ Hga), (H1 _ Ha). reflexivity.
  - destruct (mem_cases a N) as [Ha|Ha]; [ rewrite (Hfr a Ha); reflexivity | ].
    assert (Hga : gr a `notin` N).
    { intro Hn. apply Ha. pose proof (Hfr _ Hn) as E. rewrite Hr in E. rewrite E. exact Hn. }
    rewrite (H2 _ Hga), (H2 _ Ha). reflexivity.
Qed.

Lemma ctx_alA_swap : forall gt gr G, inv gt -> inv gr -> FixP gt gr (gats G) -> ctx_alA (rctx_any_schemes gt gr G) G.
Proof.
  intros gt gr G Ht Hr [Hft Hfr]. apply ctx_alA_rctx; [ exact Ht | exact Hr | | ];
    intros a Ha; [ apply Hft | apply Hfr ]; unfold gats; fsetdec.
Qed.

Lemma FixP_G : forall gt gr G N, FixP gt gr (gats G `union` N) -> FixP gt gr (gats G).
Proof. intros gt gr G N H. refine (FixP_sub _ _ _ _ H _). intros a Ha. apply AtomSetFacts.union_iff. left. exact Ha. Qed.

Lemma FixP_N : forall gt gr G N, FixP gt gr (gats G `union` N) -> FixP gt gr N.
Proof. intros gt gr G N H. refine (FixP_sub _ _ _ _ H _). intros a Ha. apply AtomSetFacts.union_iff. right. exact Ha. Qed.

Lemma dperm_eqG : forall gt gr D G N, Dsupp2 D N -> inv gt -> inv gr -> FixP gt gr (gats G `union` N) ->
  denv_eq (dperm gt gr D) D.
Proof. intros gt gr D G N HD Ht Hr Hfix. exact (dperm_eq gt gr D N HD Ht Hr (FixP_N _ _ _ _ Hfix)). Qed.

Lemma move_node : forall D G e T gt gr N, atyping D G e T -> inv gt -> inv gr -> Dsupp2 D N ->
  FixP gt gr (gats G `union` N) -> atyping D G e (rxp gt gr T).
Proof.
  intros D G e T gt gr N H Ht Hr HD Hfix.
  exact (atyping_al _ _ _ _ (atyping_ren gt gr D G e T Ht Hr H D (dperm_eq gt gr D N HD Ht Hr (FixP_N _ _ _ _ Hfix)))
           G (ctx_alA_swap gt gr G Ht Hr (FixP_G _ _ _ _ Hfix))).
Qed.

Lemma move_bind : forall D G x T1 e T gt gr N, atyping D ((x ~ sch_mono T1) ++ G) e T -> inv gt -> inv gr ->
  FixP gt gr (gats G `union` N) -> rxp gt gr T = T -> Dsupp2 D N ->
  atyping D ((x ~ sch_mono (rxp gt gr T1)) ++ G) e T.
Proof.
  intros D G x T1 e T gt gr N H Ht Hr Hfix HT HD.
  pose proof (atyping_ren gt gr D _ e T Ht Hr H D (dperm_eq gt gr D N HD Ht Hr (FixP_N _ _ _ _ Hfix))) as H'.
  rewrite HT in H'.
  exact (atyping_al _ _ _ _ H' _ (ctx_alA_cons x _ _ _ _ (sch_alA_rsch_mono gt gr T1)
           (ctx_alA_swap gt gr G Ht Hr (FixP_G _ _ _ _ Hfix)))).
Qed.

Lemma move_arms : forall D G w Ts T ars gt gr N, aarms D G w Ts T ars -> inv gt -> inv gr ->
  FixP gt gr (gats G `union` N) -> rxp gt gr T = T -> Dsupp2 D N ->
  aarms D G w (map (rxp gt gr) Ts) T ars.
Proof.
  intros D G w Ts T ars gt gr N H Ht Hr Hfix HT HD.
  pose proof (proj2 (proj2 (proj2 (atyping_ren_mut gt gr Ht Hr))) D G w Ts T ars H D
                (dperm_eq gt gr D N HD Ht Hr (FixP_N _ _ _ _ Hfix))) as H'.
  rewrite HT in H'.
  exact (proj2 (proj2 (proj2 atyping_al_mut)) D _ w _ T ars H' G (ctx_alA_swap gt gr G Ht Hr (FixP_G _ _ _ _ Hfix))).
Qed.
