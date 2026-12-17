(* Completeness of algorithm W, stage 7.9b: the swap of the polymorphic [let]
   (docs/archive/phase7-proof-plan.md).

   A derivation of [ptyping] (Completeness/Fragment/PolyLet.v) is moved to fresh even atoms
   at each premise that introduces a type, with two additions to the
   monomorphic core's.

   - The kinding environment is arbitrary, so a swap must not change the sort of
     an atom: it fixes every atom the environment sorts above [Any] ([nonany])
     and moves only atoms the environment leaves [Any] ([swap_poly]).
   - A [let] of a value generalizes the atoms of its binding's type that the
     context lacks.  The swap that renames them to fresh even atoms touches only
     the binding's derivation; the body's derivation moves to the renamed
     scheme, an alpha-variant of the original, by [ptyping_al].

   Completeness/Fragment/PolyCore.v reads the swap at each avoid-set of a generalizing [let].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.RecordFree.
Require Import Goat.Completeness.Core.Freshen.
Require Import Goat.Completeness.Core.GenMono.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Conversion.VarScheme.
Require Import Goat.Completeness.Conversion.ContextEquiv.
Require Import Goat.Completeness.Core.MonoConversion.
Require Import Goat.Completeness.Fragment.Collapse.
Require Import Goat.Completeness.Fragment.PolyLet.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- schemes related by a renaming ---- *)

Definition sch_rel (g : atom -> atom) (s s' : scheme) : Prop :=
  (forall b, b `in` s_tq s' <-> g b `in` s_tq s) /\ s_body s' = rnT g (s_body s) /\
  (forall b, b `in` s_tq s' -> s_sk s' b = s_sk s (g b)).

Lemma pinst_rel : forall g D T s s', inv g -> rf (s_body s) ->
  (forall a, a `in` ftv_sch s -> g a = a) -> sch_rel g s s' -> pinst D T s -> pinst D T s'.
Proof.
  intros g D T s s' Hg Hrf Hfix (Htq & Hb & Hk) (st & H1 & H2 & H3).
  set (st' := fun b => if AtomSetImpl.mem b (s_tq s') then st (g b) else typ_Var b).
  exists st'.
  refine (conj _ (conj _ _)).
  - intros a Ha. unfold st'. destruct (AtomSetImpl.mem a (s_tq s')) eqn:E; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in E. contradiction.
  - rewrite Hb, H2. rewrite (rnT_rs g _ Hrf), rs_comp. apply rs_agree. intros a Ha. simpl.
    destruct (mem_cases a (s_tq s)) as [Hq|Hq].
    + assert (Hi : AtomSetImpl.mem (g a) (s_tq s') = true)
        by (apply AtomSetFacts.mem_iff; apply Htq; rewrite Hg; exact Hq).
      unfold st'. rewrite Hi, Hg. reflexivity.
    + assert (Hfa : g a = a) by (apply Hfix; unfold ftv_sch; apply AtomSetFacts.diff_iff; split; assumption).
      unfold st'. rewrite Hfa. destruct (AtomSetImpl.mem a (s_tq s')) eqn:E.
      * apply AtomSetFacts.mem_iff in E. apply Htq in E. rewrite Hfa in E. contradiction.
      * exact (H1 a Hq).
  - intros b Hbq. assert (Hm : AtomSetImpl.mem b (s_tq s') = true) by (apply AtomSetFacts.mem_iff; exact Hbq).
    unfold st'. rewrite Hm. rewrite (Hk b Hbq). exact (H3 _ (proj1 (Htq b) Hbq)).
Qed.

Lemma sch_al_rel : forall g s s', inv g -> rf (s_body s) ->
  (forall a, a `in` ftv_sch s -> g a = a) -> sch_rel g s s' -> rf (s_body s') -> s_rq s' [=] {} ->
  sch_al s s'.
Proof.
  intros g s s' Hg Hrf Hfix Hrel Hrf' Hrq. pose proof Hrel as (Htq & Hb & _).
  refine (conj _ (conj Hrf' (conj Hrq _))).
  - intro b. unfold ftv_sch. rewrite !AtomSetFacts.diff_iff, Hb, (in_ftv_rnT g _ Hg Hrf b), Htq.
    split.
    + intros [H1 H2]. assert (E : g b = b)
        by (apply Hfix; unfold ftv_sch; apply AtomSetFacts.diff_iff; split; assumption).
      rewrite E. split; assumption.
    + intros [H1 H2]. assert (Hin : g b `in` ftv_sch s)
        by (unfold ftv_sch; apply AtomSetFacts.diff_iff; split; assumption).
      pose proof (Hfix _ Hin) as E1. rewrite Hg in E1. rewrite <- E1 in H1, H2. split; assumption.
  - intros D T. exact (pinst_rel g D T s s' Hg Hrf Hfix Hrel).
Qed.

Lemma amap_self : forall g V b, inv g -> (g b `in` amap g V <-> b `in` V).
Proof.
  intros g V b Hg. pose proof (in_amap_inv g V (g b) Hg) as H. rewrite (Hg b) in H. exact H.
Qed.

Lemma sch_al_rens : forall g s, inv g -> rf (s_body s) -> s_rq s [=] {} ->
  (forall a, a `in` ftv_sch s -> g a = a) -> sch_al (rens g s) s.
Proof.
  intros g s Hg Hrf Hrq Hfix.
  assert (Hfix' : forall a, a `in` ftv_sch (rens g s) -> g a = a).
  { intros a Ha. apply (in_ftv_sch_rens g s Hg Hrf) in Ha. pose proof (Hfix _ Ha) as E.
    rewrite Hg in E. symmetry. exact E. }
  apply sch_al_rel with (g := g); [ exact Hg | apply rf_rnT; exact Hrf | exact Hfix' | | exact Hrf | exact Hrq ].
  unfold sch_rel, rens. cbn [s_tq s_body s_sk].
  refine (conj _ (conj _ _)).
  - intro b. symmetry. apply amap_self. exact Hg.
  - symmetry. apply rnT_invol; assumption.
  - intros b Hb. rewrite Hg. try reflexivity.
Qed.

Lemma ctx_al_rens : forall g G, inv g -> RfCtx G -> (forall a, a `in` ftv_ctx G -> g a = a) ->
  ctx_al (rensC g G) G.
Proof.
  intros g. induction G as [|[x s] G IH]; intros Hg HG Hfix; simpl; constructor.
  - split; [ reflexivity | ]. destruct (HG x s (or_introl eq_refl)) as [H1 H2].
    simpl. apply sch_al_rens; [ exact Hg | exact H1 | exact H2 | ].
    intros a Ha. apply Hfix. simpl. apply AtomSetFacts.union_iff. left. exact Ha.
  - apply IH; [ exact Hg | intros y t Hb; exact (HG y t (or_intror Hb)) | ].
    intros a Ha. apply Hfix. simpl. apply AtomSetFacts.union_iff. right. exact Ha.
Qed.

Lemma sch_al_rens_mono : forall g T, rf T -> sch_al (rens g (sch_mono T)) (sch_mono (rnT g T)).
Proof.
  intros g T H. apply sch_al_eqv; [ | apply rf_rnT; exact H | reflexivity ].
  unfold sch_eqv, rens, sch_mono. cbn [s_tq s_body s_sk].
  refine (conj _ (conj eq_refl (fun _ _ => eq_refl))). intro b. rewrite amap_in. split.
  - intros (a & Ha & _). exfalso. revert Ha. fsetdec.
  - intros Hb. exfalso. revert Hb. fsetdec.
Qed.

(* ---- a derivation moves along an involution that respects the environment ---- *)

Lemma ptyping_move : forall D Gs e T g, ptyping D Gs e T -> RfCtx Gs -> inv g ->
  (forall a, a `in` ftv_ctx Gs -> g a = a) -> (forall a, dsort D (g a) = dsort D a) ->
  ptyping D Gs e (rnT g T).
Proof.
  intros D Gs e T g H HG Hg Hfix HD.
  refine (ptyping_al _ _ _ _ (ptyping_pw _ _ _ _ (ptyping_ren _ _ _ _ H HG g Hg) D (dren_eq g D HD)) Gs _).
  apply ctx_al_rens; assumption.
Qed.

Lemma ptyping_move_bind : forall D Gs e T T1 x g, ptyping D ((x ~ sch_mono T1) ++ Gs) e T -> rf T1 ->
  RfCtx Gs -> inv g -> (forall a, a `in` ftv_ctx Gs -> g a = a) -> (forall a, dsort D (g a) = dsort D a) ->
  ptyping D ((x ~ sch_mono (rnT g T1)) ++ Gs) e (rnT g T).
Proof.
  intros D Gs e T T1 x g H Hrf HG Hg Hfix HD.
  pose proof (ptyping_ren _ _ _ _ H (RfCtx_cons x (sch_mono T1) Gs Hrf (rq_mono _) HG) g Hg) as H'.
  refine (ptyping_al _ _ _ _ (ptyping_pw _ _ _ _ H' D (dren_eq g D HD)) _ _).
  apply ctx_al_cons; [ apply sch_al_rens_mono; exact Hrf | apply ctx_al_rens; assumption ].
Qed.

Lemma sat_move : forall g D k T, inv g -> (forall a, dsort D (g a) = dsort D a) -> sat D k T -> sat D k (rnT g T).
Proof. intros g D k T Hg HD H. exact (sat_pw _ _ _ _ (dren_eq g D HD) (sat_dren g D k T Hg H)). Qed.

(* ---- the sorts an environment leaves unconstrained ---- *)

Definition nonany (D : denv) (S : atoms) : atoms :=
  AtomSetImpl.filter (fun a => match dsort D a with k_Any => false | _ => true end) S.

Lemma in_nonany : forall D S a, a `in` nonany D S <-> a `in` S /\ dsort D a <> k_Any.
Proof.
  intros D S a. unfold nonany.
  rewrite AtomSetFacts.filter_iff by (intros x y H; rewrite H; reflexivity).
  destruct (dsort D a) eqn:E; split; intros H; try (destruct H as [H1 H2]; split; [ exact H1 | discriminate ]);
    try (destruct H as [H1 H2]; exfalso; apply H2; reflexivity); try (destruct H as [H1 H2]; exact (conj H1 eq_refl));
    try (destruct H as [H1 H2]; discriminate H2).
Qed.

(* Outside [S] the environment is [Any]; the atoms of [S] are even. *)
Definition Dsupp (D : denv) (S : atoms) : Prop :=
  (forall a, a `notin` S -> dsort D a = k_Any) /\ (forall a, a `in` S -> ev a).

Lemma Dsupp_ext : forall D S V k, Dsupp D S -> (forall a, a `in` V -> ev a) -> Dsupp (ext D V k) (S `union` V).
Proof.
  intros D S V k [H1 H2] H3. split.
  - intros a Ha. unfold ext. simpl. destruct (AtomSetImpl.mem a V) eqn:E.
    + apply AtomSetFacts.mem_iff in E. exfalso. revert Ha E. fsetdec.
    + apply H1. revert Ha. fsetdec.
  - intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha]; [ exact (H2 a Ha) | exact (H3 a Ha) ].
Qed.

Definition swap_props (T : typ) (B Av S : atoms) (f : atom -> atom) : Prop :=
  exists N : list atom,
    (forall x, f (f x) = x) /\
    (forall x, In x N -> x `notin` (B `union` ftv_typ T `union` Av `union` S)) /\
    (forall x, In x N -> x `notin` AtomSetImpl.diff (ftv_typ T) B) /\
    (forall x, x `in` AtomSetImpl.diff (ftv_typ T) B -> In (f x) N) /\
    (forall x, x `notin` AtomSetImpl.diff (ftv_typ T) B -> ~ In x N -> f x = x) /\
    (forall x, In x N -> ev x).

Lemma swap_poly_f : forall (T : typ) (B Av : atoms) (D : denv) (S : atoms) (f : atom -> atom),
  rf T -> Dsupp D S -> nonany D S [<=] B ->
  (forall a, a `in` ftv_typ T -> a `in` B -> ev a) -> swap_props T B Av S f ->
  inv f /\ (forall a, a `in` B -> f a = a) /\ PEv (rnT f T) /\
    (forall a, a `in` ftv_typ T -> a `notin` B -> ev (f a) /\ f a `notin` Av) /\
    (forall a, dsort D (f a) = dsort D a).
Proof.
  intros T B Av D S f Hrf [HS HSev] HN Hev (N & Hinv & HNB & HNV & HVN & Hfix & HNev).
  assert (HfB : forall a, a `in` B -> f a = a).
  { intros a Ha. apply Hfix.
    - intros Hd. apply AtomSetFacts.diff_iff in Hd. exact (proj2 Hd Ha).
    - intros Hn. apply (HNB a Hn). fsetdec. }
  assert (HAny : forall x, x `in` AtomSetImpl.diff (ftv_typ T) B \/ List.In x N -> dsort D x = k_Any).
  { intros x [Hx|Hx].
    - apply AtomSetFacts.diff_iff in Hx. destruct Hx as [_ Hx'].
      destruct (mem_cases x S) as [Hs|Hs]; [ | exact (HS x Hs) ].
      destruct (dsort D x) eqn:E; try reflexivity;
        exfalso; apply Hx'; apply HN; apply in_nonany; split; try exact Hs; rewrite E; discriminate.
    - apply HS. intro Hs. apply (HNB x Hx). fsetdec. }
  assert (Hsame : forall a, f a = a \/ ((a `in` AtomSetImpl.diff (ftv_typ T) B \/ List.In a N) /\
                                        (f a `in` AtomSetImpl.diff (ftv_typ T) B \/ List.In (f a) N))).
  { intros a. destruct (mem_cases a (AtomSetImpl.diff (ftv_typ T) B)) as [Ha|Ha].
    - destruct (mem_cases (f a) (AtomSetImpl.diff (ftv_typ T) B)) as [Hb|Hb].
      + right. split; left; assumption.
      + destruct (in_dec Atom.eq_dec (f a) N) as [Hn|Hn]; [ right; split; [ left; assumption | right; exact Hn ] | ].
        left. pose proof (Hfix (f a) Hb Hn) as E. rewrite Hinv in E. symmetry. exact E.
    - destruct (in_dec Atom.eq_dec a N) as [Hn|Hn].
      + destruct (mem_cases (f a) (AtomSetImpl.diff (ftv_typ T) B)) as [Hb|Hb].
        * right. split; [ right; exact Hn | left; exact Hb ].
        * destruct (in_dec Atom.eq_dec (f a) N) as [Hn'|Hn']; [ right; split; right; assumption | ].
          left. pose proof (Hfix (f a) Hb Hn') as E. rewrite Hinv in E. symmetry. exact E.
      + left. exact (Hfix a Ha Hn). }
  refine (conj Hinv (conj HfB (conj _ (conj _ _)))).
  - split; [ | apply rf_rnT; exact Hrf ]. apply ev_rnT; [ exact Hrf | ].
    intros a Ha. destruct (mem_cases a B) as [Hb|Hb].
    + rewrite (HfB a Hb). exact (Hev a Ha Hb).
    + apply HNev. apply HVN. apply AtomSetFacts.diff_iff. split; assumption.
  - intros a Ha Hb.
    assert (Hd : a `in` AtomSetImpl.diff (ftv_typ T) B) by (apply AtomSetFacts.diff_iff; split; assumption).
    split.
    + apply HNev. apply HVN. exact Hd.
    + intro Hav. apply (HNB _ (HVN a Hd)). fsetdec.
  - intros a. destruct (Hsame a) as [E|[H1 H2]]; [ rewrite E; reflexivity | ].
    rewrite (HAny a H1), (HAny (f a) H2). reflexivity.
Qed.

Lemma swap_poly : forall (T : typ) (B Av : atoms) (D : denv) (S : atoms),
  rf T -> Dsupp D S -> nonany D S [<=] B ->
  (forall a, a `in` ftv_typ T -> a `in` B -> ev a) ->
  exists g, inv g /\ (forall a, a `in` B -> g a = a) /\ PEv (rnT g T) /\
    (forall a, a `in` ftv_typ T -> a `notin` B -> ev (g a) /\ g a `notin` Av) /\
    (forall a, dsort D (g a) = dsort D a).
Proof.
  intros T B Av D S Hrf HD HN Hev.
  destruct (mk_rename_even (AtomSetImpl.diff (ftv_typ T) B) (B `union` ftv_typ T `union` Av `union` S))
    as (f & N & H1 & H2 & H3 & H4 & H5 & H6).
  exists f. exact (swap_poly_f T B Av D S f Hrf HD HN Hev (ex_intro _ N (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))))).
Qed.

Definition GEvc (Gs : ctx) : Prop := forall a, a `in` ftv_ctx Gs -> ev a.

Lemma swap_node_poly_let_swap : forall D S Gs Tc T1, Dsupp D S -> GEvc Gs -> PEv Tc -> rf T1 ->
  exists g, inv g /\ (forall a, a `in` ftv_ctx Gs -> g a = a) /\ rnT g Tc = Tc /\ PEv (rnT g T1) /\
    (forall a, dsort D (g a) = dsort D a).
Proof.
  intros D S Gs Tc T1 HD HG HTc Hrf.
  destruct (swap_poly T1 (ftv_ctx Gs `union` ats Tc `union` nonany D S) {} D S Hrf HD ltac:(fsetdec))
    as (g & Hg & Hfix & HP & _ & HDg).
  - intros a _ Hb. apply AtomSetFacts.union_iff in Hb. destruct Hb as [Hb|Hb]; [ exact (HG a Hb) | ].
    apply AtomSetFacts.union_iff in Hb. destruct Hb as [Hb|Hb]; [ exact (PEv_ats Tc HTc a Hb) | ].
    apply in_nonany in Hb. exact (proj2 HD a (proj1 Hb)).
  - exists g. refine (conj Hg (conj _ (conj _ (conj HP HDg)))).
    + intros a Ha. apply Hfix. fsetdec.
    + apply fix_rnT; [ exact (proj2 HTc) | intros a Ha; apply Hfix; unfold ats; fsetdec ].
Qed.

Lemma GEvc_cons : forall x s Gs, (forall a, a `in` ftv_sch s -> ev a) -> GEvc Gs -> GEvc ((x ~ s) ++ Gs).
Proof.
  intros x s Gs H HG a Ha. simpl in Ha. apply AtomSetFacts.union_iff in Ha.
  destruct Ha as [Ha|Ha]; [ exact (H a Ha) | exact (HG a Ha) ].
Qed.

Lemma GEvc_cons_mono : forall x T Gs, PEv T -> GEvc Gs -> GEvc ((x ~ sch_mono T) ++ Gs).
Proof.
  intros x T Gs HP HG. apply GEvc_cons; [ | exact HG ].
  intros a Ha. apply (ftv_sch_mono T a) in Ha. exact (proj1 (proj1 HP) a Ha).
Qed.

Lemma fix_in_iff : forall g (S : atoms) b, inv g -> (forall a, a `in` S -> g a = a) -> (g b `in` S <-> b `in` S).
Proof.
  intros g S b Hg Hf. split.
  - intros H. pose proof (Hf _ H) as E. rewrite Hg in E. rewrite E. exact H.
  - intros H. rewrite (Hf _ H). exact H.
Qed.

Lemma ftv_rs_in : forall f T, rf T -> forall a, a `in` ftv_typ T -> forall b, b `in` ftv_typ (f a) -> b `in` ftv_typ (rs f T).
Proof.
  intros f T. induction T; simpl; intros Hrf a' Ha b Hb; try contradiction; try (exfalso; revert Ha; fsetdec).
  - destruct Hrf as [H1 H2]. apply AtomSetFacts.union_iff in Ha. apply AtomSetFacts.union_iff.
    destruct Ha as [Ha|Ha]; [ left; exact (IHT1 H1 a' Ha b Hb) | right; exact (IHT2 H2 a' Ha b Hb) ].
  - apply AtomSetFacts.singleton_iff in Ha. subst. exact Hb.
Qed.

(* A derivation's instance of a scheme is the algorithm's kind of instance:
   the images of the atoms the type holds are even, and the ones it does not
   are anything of the sort. *)
Lemma pinst_instP : forall D T s, pinst D T s -> rf (s_body s) -> s_rq s [=] {} -> PEv T -> instP D T s.
Proof.
  intros D T s (st & H1 & H2 & H3) Hrf Hrq HT. subst T.
  set (st' := fun a => if AtomSetImpl.mem a (ftv_typ (s_body s)) then st a
                       else if AtomSetImpl.mem a (s_tq s) then typ_Float else typ_Var a).
  assert (Hst : forall a, rf (st a)) by (intros a; exact (rf_pinst_img s st Hrf H1 (fun b Hb => proj2 (H3 b Hb)) a)).
  exists st', idr.
  refine (conj _ (conj (fun r _ => eq_refl) (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - intros a Ha. unfold st'. destruct (AtomSetImpl.mem a (ftv_typ (s_body s))) eqn:E1; [ exact (H1 a Ha) | ].
    destruct (AtomSetImpl.mem a (s_tq s)) eqn:E2; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in E2. contradiction.
  - rewrite (ap_rs st' idr _ Hrf). apply rs_agree. intros a Ha. unfold st'.
    assert (E : AtomSetImpl.mem a (ftv_typ (s_body s)) = true) by (apply AtomSetFacts.mem_iff; exact Ha).
    rewrite E. reflexivity.
  - intros a Ha. unfold st'. destruct (AtomSetImpl.mem a (ftv_typ (s_body s))) eqn:E1; [ exact (proj1 (H3 a Ha)) | ].
    assert (E2 : AtomSetImpl.mem a (s_tq s) = true) by (apply AtomSetFacts.mem_iff; exact Ha).
    rewrite E2. exact I.
  - intros r Hr. exfalso. rewrite Hrq in Hr. revert Hr. fsetdec.
  - split.
    + intros a. unfold st'. destruct (AtomSetImpl.mem a (ftv_typ (s_body s))) eqn:E1.
      * exact (lcb_lct _ 0 (proj1 (proj2 (rf_facts _ (Hst a))))).
      * destruct (AtomSetImpl.mem a (s_tq s)); exact I.
    + intros r. exact I.
  - intros a Ha. unfold st'. destruct (AtomSetImpl.mem a (ftv_typ (s_body s))) eqn:E1.
    + apply AtomSetFacts.mem_iff in E1. split.
      * split.
        -- intros c Hc. exact (proj1 (proj1 HT) c (ftv_rs_in st _ Hrf a E1 c Hc)).
        -- intros c Hc. exfalso. exact (proj1 (proj2 (proj2 (rf_facts _ (Hst a)))) c Hc).
      * exact (Hst a).
    + assert (E2 : AtomSetImpl.mem a (s_tq s) = true) by (apply AtomSetFacts.mem_iff; exact Ha).
      rewrite E2. exact PEv_float.
  - intros r Hr. exfalso. rewrite Hrq in Hr. revert Hr. fsetdec.
Qed.

(* ---- the conversion ---- *)

Lemma denv_eq_extr_nil : forall D Vr rk, (forall r, r `notin` Vr) -> denv_eq D (extr D Vr rk).
Proof.
  intros D Vr rk H. split; [ intros a; reflexivity | ]. intros r. unfold extr. simpl.
  destruct (AtomSetImpl.mem r Vr) eqn:E; [ | reflexivity ].
  apply AtomSetFacts.mem_iff in E. exfalso. exact (H r E).
Qed.

(* ---- the closed program ---- *)

Lemma RfCtx_nil : RfCtx nil.
Proof. intros x s Hb. inversion Hb. Qed.

Lemma GEvc_nil : GEvc nil.
Proof. intros a Ha. exfalso. simpl in Ha. revert Ha. fsetdec. Qed.

Lemma Dsupp_any : Dsupp d_any {}.
Proof. split; [ intros a _; reflexivity | intros a Ha; exfalso; revert Ha; fsetdec ]. Qed.
