(* Completeness of algorithm W, stage 7.9b: the polymorphic [let]
   (docs/archive/phase7-proof-plan.md).

   [ptyping] is the record-free core of Completeness/Core/MonoConversion.v over contexts of
   schemes and an arbitrary kinding environment [D]: the rules of [rtyping], and
   a [let] of a value that generalizes every atom its binding's type holds and
   the context does not, at sorts [k] the binding's own derivation is checked
   under ([P_Let]).  A binding used at several types, at sorts [Numeric] or
   [Eq] too, is the case.

   A [let] that generalizes is converted by renaming its generalized atoms to
   fresh even ones, so the derivation is renamed along an involution of atoms
   that also moves the bound atoms of the schemes the context holds
   ([rens]).  [ptyping_al] moves a derivation between contexts whose schemes
   have the same free atoms and the same instances (alpha-variants, or schemes
   equal up to their quantifier sets); [ptyping_ren] renames a whole derivation,
   the kinding environment with it ([dren]); [ptyping_typing_poly_let] shows the class is
   a restriction of [typing].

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
Require Import Goat.Completeness.Unifier.RecordFree.
Require Import Goat.Completeness.Core.GenMono.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Core.MonoConversion.
Require Import Goat.Completeness.Fragment.Collapse.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition rkfn : rkind_fn := fun _ => rk_any.

Definition inv (g : atom -> atom) : Prop := forall x, g (g x) = x.

Lemma mem_cases : forall a S, a `in` S \/ a `notin` S.
Proof.
  intros a S. destruct (AtomSetImpl.mem a S) eqn:E; [ left; apply AtomSetFacts.mem_iff; exact E
                                                  | right; apply AtomSetFacts.not_mem_iff; exact E ].
Qed.

(* ---- instances of a record-free scheme ---- *)

Definition pinst (D : denv) (T : typ) (s : scheme) : Prop :=
  exists st : tsub,
    (forall a, a `notin` s_tq s -> st a = typ_Var a) /\
    T = rs st (s_body s) /\
    (forall a, a `in` s_tq s -> sat D (s_sk s a) (st a) /\ rf (st a)).

Lemma rf_pinst_img : forall s st, rf (s_body s) ->
  (forall a, a `notin` s_tq s -> st a = typ_Var a) ->
  (forall a, a `in` s_tq s -> rf (st a)) -> forall a, rf (st a).
Proof.
  intros s st _ H1 H2 a. destruct (mem_cases a (s_tq s)) as [Ha|Ha];
    [ exact (H2 a Ha) | rewrite (H1 a Ha); exact I ].
Qed.

Lemma pinst_inst : forall D T s, pinst D T s -> rf (s_body s) -> s_rq s [=] {} -> inst D T s.
Proof.
  intros D T s (st & H1 & H2 & H3) Hrf Hrq. exists st, idr.
  refine (conj H1 (conj (fun r _ => eq_refl) (conj _ (conj _ (conj _ _))))).
  - rewrite H2. symmetry. apply ap_rs. exact Hrf.
  - intros a Ha. exact (proj1 (H3 a Ha)).
  - intros r Hr. exfalso. rewrite Hrq in Hr. revert Hr. fsetdec.
  - split.
    + intros a. destruct (mem_cases a (s_tq s)) as [Ha|Ha].
      * exact (lcb_lct _ 0 (proj1 (proj2 (rf_facts _ (proj2 (H3 a Ha)))))).
      * rewrite (H1 a Ha). exact I.
    + intros r. exact I.
Qed.

Definition sch_eqv (s s' : scheme) : Prop :=
  s_tq s [=] s_tq s' /\ s_body s = s_body s' /\ (forall a, a `in` s_tq s -> s_sk s a = s_sk s' a).

Lemma pinst_eqv : forall D T s s', sch_eqv s s' -> pinst D T s -> pinst D T s'.
Proof.
  intros D T s s' (Htq & Hb & Hk) (st & H1 & H2 & H3). exists st.
  refine (conj _ (conj _ _)).
  - intros a Ha. apply H1. rewrite Htq. exact Ha.
  - rewrite <- Hb. exact H2.
  - intros a Ha. assert (Hs : a `in` s_tq s) by (rewrite Htq; exact Ha).
    rewrite <- (Hk a Hs). exact (H3 a Hs).
Qed.

(* Two schemes have the same free atoms and the second is at least as general. *)
Definition sch_al (s s' : scheme) : Prop :=
  ftv_sch s [=] ftv_sch s' /\ rf (s_body s') /\ s_rq s' [=] {} /\
  forall D T, pinst D T s -> pinst D T s'.

Lemma sch_al_eqv : forall s s', sch_eqv s s' -> rf (s_body s') -> s_rq s' [=] {} -> sch_al s s'.
Proof.
  intros s s' H Hrf Hrq. pose proof H as (Htq & Hb & _).
  refine (conj _ (conj Hrf (conj Hrq _))).
  - unfold ftv_sch. rewrite Hb, Htq. reflexivity.
  - intros D T. apply pinst_eqv. exact H.
Qed.

Lemma sch_eqv_refl : forall s, sch_eqv s s.
Proof. intros s. refine (conj _ (conj eq_refl (fun _ _ => eq_refl))). reflexivity. Qed.

Lemma sch_al_refl : forall s, rf (s_body s) -> s_rq s [=] {} -> sch_al s s.
Proof. intros s Hrf Hrq. apply sch_al_eqv; [ apply sch_eqv_refl | exact Hrf | exact Hrq ]. Qed.

Lemma sch_al_trans : forall s1 s2 s3, sch_al s1 s2 -> sch_al s2 s3 -> sch_al s1 s3.
Proof.
  intros s1 s2 s3 (A1 & _ & _ & A4) (B1 & B2 & B3 & B4).
  refine (conj _ (conj B2 (conj B3 _))).
  - rewrite A1. exact B1.
  - intros D T H. exact (B4 D T (A4 D T H)).
Qed.

Definition ctx_al (G G' : ctx) : Prop :=
  Forall2 (fun b b' => fst b = fst b' /\ sch_al (snd b) (snd b')) G G'.

Lemma ctx_al_dom : forall G G', ctx_al G G' -> dom G [=] dom G'.
Proof.
  induction 1 as [|[x s] [y s'] G G' [Hk He] HF IH]; simpl in *.
  - reflexivity.
  - subst y. rewrite IH. reflexivity.
Qed.

Lemma ctx_al_uniq : forall G G', ctx_al G G' -> uniq G -> uniq G'.
Proof.
  induction 1 as [|[x s] [y s'] G G' [Hk He] HF IH]; intros Hu; auto.
  simpl in *. subst y. inversion Hu; subst.
  constructor; auto. rewrite <- (ctx_al_dom _ _ HF). auto.
Qed.

Lemma ctx_al_binds : forall G G' x s, ctx_al G G' -> binds x s G ->
  exists s', binds x s' G' /\ sch_al s s'.
Proof.
  induction 1 as [|[y sy] [z sz] G G' [Hk He] HF IH]; intros Hb.
  - inversion Hb.
  - simpl in *. subst z. apply binds_cons_1 in Hb. destruct Hb as [[Hx Hs]|Hb].
    + subst. exists sz. split; [ apply binds_cons_2; auto | auto ].
    + destruct (IH Hb) as [s' [Hb' Heq']]. exists s'. split; [ apply binds_cons_3; auto | auto ].
Qed.

Lemma ctx_al_ftv : forall G G', ctx_al G G' -> ftv_ctx G [=] ftv_ctx G'.
Proof.
  induction 1 as [|[x s] [y s'] G G' [Hk (He & _)] HF IH]; simpl.
  - reflexivity.
  - rewrite He, IH. reflexivity.
Qed.

Lemma ctx_al_cons : forall x s s' G G', sch_al s s' -> ctx_al G G' -> ctx_al ((x ~ s) ++ G) ((x ~ s') ++ G').
Proof. intros. constructor; simpl; auto. Qed.

Definition RfCtx (G : ctx) : Prop := forall x s, binds x s G -> rf (s_body s) /\ s_rq s [=] {}.

Lemma RfCtx_cons : forall x s G, rf (s_body s) -> s_rq s [=] {} -> RfCtx G -> RfCtx ((x ~ s) ++ G).
Proof.
  intros x s G H1 H2 HG y t Hb. apply binds_cons_1 in Hb. destruct Hb as [[Hx Ht]|Hb].
  - subst. split; assumption.
  - exact (HG y t Hb).
Qed.

Lemma ctx_al_refl : forall G, RfCtx G -> ctx_al G G.
Proof.
  induction G as [|[x s] G IH]; intros HG; constructor.
  - split; [ reflexivity | ]. destruct (HG x s (or_introl eq_refl)) as [H1 H2]. apply sch_al_refl; assumption.
  - apply IH. intros y t Hb. exact (HG y t (or_intror Hb)).
Qed.

Lemma rq_mono : forall T, s_rq (sch_mono T) [=] {}.
Proof. intros T. reflexivity. Qed.

Lemma rq_gen : forall G T k rk, rf T -> s_rq (gen G T k rk) [=] {}.
Proof.
  intros G T k rk H. unfold gen. simpl. pose proof (proj1 (proj2 (proj2 (rf_facts _ H)))) as Hq. intro r. split.
  - intros Hr. apply AtomSetFacts.diff_iff in Hr. exfalso. exact (Hq r (proj1 Hr)).
  - intros Hr. exfalso. revert Hr. fsetdec.
Qed.

(* ---- the derivations ---- *)

Inductive ptyping : denv -> ctx -> exp -> typ -> Prop :=
  | P_Var : forall D Gs x s T, uniq Gs -> binds x s Gs -> rf (s_body s) -> s_rq s [=] {} ->
      pinst D T s -> rf T -> ptyping D Gs (e_fvar_f x) T
  | P_Num : forall D Gs i T, uniq Gs -> sat D k_Literal T -> rf T -> ptyping D Gs (e_num i) T
  | P_Dec : forall D Gs d, uniq Gs -> ptyping D Gs (e_dec d) typ_Float
  | P_True : forall D Gs, uniq Gs -> ptyping D Gs e_true typ_Bool
  | P_False : forall D Gs, uniq Gs -> ptyping D Gs e_false typ_Bool
  | P_Unit : forall D Gs, uniq Gs -> ptyping D Gs e_unit typ_Unit
  | P_Str : forall D Gs q, uniq Gs -> ptyping D Gs (e_str q) typ_String
  | P_Abs : forall D Gs e T1 T2, rf T1 -> rf T2 ->
      (forall x, x `notin` dom Gs `union` fv_exp e ->
         ptyping D ((x ~ sch_mono T1) ++ Gs) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
      ptyping D Gs (e_abs e) (typ_Arrow T1 T2)
  | P_App : forall D Gs e1 e2 T1 T2, rf T1 -> rf T2 ->
      ptyping D Gs e1 (typ_Arrow T1 T2) -> ptyping D Gs e2 T1 -> ptyping D Gs (e_app e1 e2) T2
  | P_If : forall D Gs e1 e2 e3 T,
      ptyping D Gs e1 typ_Bool -> ptyping D Gs e2 T -> ptyping D Gs e3 T -> ptyping D Gs (e_ite e1 e2 e3) T
  | P_ToFloat : forall D Gs e A, rf A -> sat D k_Literal A ->
      ptyping D Gs e A -> ptyping D Gs (e_tofloat e) typ_Float
  | P_Arith : forall D Gs e1 o e2 A, kind o <> k_cmp -> sat D (generic_sort o) A -> rf A ->
      ptyping D Gs e1 A -> ptyping D Gs e2 A -> ptyping D Gs (e_bin e1 o e2) A
  | P_Cmp : forall D Gs e1 o e2 A, kind o = k_cmp -> sat D k_Eq A -> rf A ->
      ptyping D Gs e1 A -> ptyping D Gs e2 A -> ptyping D Gs (e_bin e1 o e2) typ_Bool
  | P_LetMono : forall D Gs e1 e2 T1 T2, rf T1 -> rf T2 ->
      ptyping D Gs e1 T1 ->
      (forall x, x `notin` dom Gs `union` fv_exp e2 ->
         ptyping D ((x ~ sch_mono T1) ++ Gs) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      ptyping D Gs (e_let e1 e2) T2
  | P_Let : forall D Gs e1 e2 T1 T2 (k : sort_fn), rf T1 -> rf T2 ->
      is_gen_value e1 = true ->
      (forall a, a `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx Gs) -> dsort D a = k_Any) ->
      lit_pinned e1 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx Gs)) k ->
      ptyping (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx Gs)) k) Gs e1 T1 ->
      (forall x, x `notin` dom Gs `union` fv_exp e2 ->
         ptyping D ((x ~ gen Gs T1 k rkfn) ++ Gs) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      ptyping D Gs (e_let e1 e2) T2.

Lemma ptyping_rf : forall D Gs e T, ptyping D Gs e T -> rf T.
Proof.
  intros D Gs e T H. induction H; simpl; try exact I; try assumption; try (split; assumption).
Qed.

(* ---- a restriction of [typing] ---- *)

Theorem ptyping_typing_poly_let : forall D Gs e T, ptyping D Gs e T -> typing D Gs e T.
Proof.
  intros D Gs e T H. induction H.
  - eapply T_Var; [ assumption | eassumption | apply pinst_inst; assumption ].
  - apply T_Num; assumption.
  - apply T_Dec; assumption.
  - apply T_True; assumption.
  - apply T_False; assumption.
  - apply T_Unit; assumption.
  - apply T_Str; assumption.
  - apply T_Abs with (L := dom Gs `union` fv_exp e). exact H2.
  - eapply T_App; eassumption.
  - apply T_If; assumption.
  - eapply T_ToFloat; eassumption.
  - eapply T_Bin; [ exact IHptyping1 | exact IHptyping2 | ].
    unfold generic_sort in H0. destruct (kind o) eqn:Ek; try contradiction.
    + apply sig_ring; assumption.
    + assert (Ho : o = bop_div) by (destruct o; first [ reflexivity | discriminate Ek ]).
      rewrite Ho. apply sig_quot. assumption.
    + apply sig_whole; assumption.
  - eapply T_Bin; [ exact IHptyping1 | exact IHptyping2 | ]. apply sig_cmp; assumption.
  - apply T_LetMono with (L := dom Gs `union` fv_exp e2) (T1 := T1); [ exact IHptyping | assumption ].
  - apply T_Let_nopin with (L := dom Gs `union` fv_exp e2) (T1 := T1) (k := k) (rk := rkfn); [ assumption | assumption | | ].
    + eapply typing_pw; [ exact IHptyping | ]. split; [ intros a; reflexivity | ].
      intros r. unfold extr. simpl. destruct (AtomSetImpl.mem r (AtomSetImpl.diff (frv_typ T1) (frv_ctx Gs))) eqn:E; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E. apply AtomSetFacts.diff_iff in E. exfalso.
      exact (proj1 (proj2 (proj2 (rf_facts _ H))) r (proj1 E)).
    + assumption.
Qed.

(* ---- the class is closed under an equal kinding environment ---- *)

Theorem ptyping_pw : forall D Gs e T, ptyping D Gs e T -> forall D2, denv_eq D D2 -> ptyping D2 Gs e T.
Proof.
  intros D Gs e T H. induction H; intros D2 HD.
  - eapply P_Var; try eassumption. destruct H3 as (st & Pa & Pb & Pc). exists st.
    refine (conj Pa (conj Pb _)). intros a Ha. destruct (Pc a Ha) as [A B]. split; [ | exact B ].
    exact (sat_pw _ _ _ _ HD A).
  - apply P_Num; [ assumption | exact (sat_pw _ _ _ _ HD H0) | assumption ].
  - apply P_Dec; assumption.
  - apply P_True; assumption.
  - apply P_False; assumption.
  - apply P_Unit; assumption.
  - apply P_Str; assumption.
  - apply P_Abs; [ assumption | assumption | ]. intros x Hx. exact (H2 x Hx D2 HD).
  - apply P_App with (T1 := T1); [ assumption | assumption | exact (IHptyping1 D2 HD) | exact (IHptyping2 D2 HD) ].
  - apply P_If; [ exact (IHptyping1 D2 HD) | exact (IHptyping2 D2 HD) | exact (IHptyping3 D2 HD) ].
  - apply P_ToFloat with (A := A); [ assumption | exact (sat_pw _ _ _ _ HD H0) | exact (IHptyping D2 HD) ].
  - apply P_Arith; [ assumption | exact (sat_pw _ _ _ _ HD H0) | assumption | exact (IHptyping1 D2 HD) | exact (IHptyping2 D2 HD) ].
  - apply P_Cmp with (A := A); [ assumption | exact (sat_pw _ _ _ _ HD H0) | assumption | exact (IHptyping1 D2 HD) | exact (IHptyping2 D2 HD) ].
  - apply P_LetMono with (T1 := T1); [ assumption | assumption | exact (IHptyping D2 HD) | ].
    intros x Hx. exact (H3 x Hx D2 HD).
  - apply P_Let with (T1 := T1) (k := k); [ assumption | assumption | assumption | | assumption | | ].
    + intros a Ha. rewrite <- (proj1 HD a). exact (H2 a Ha).
    + exact (IHptyping _ (ext_pw _ _ _ _ HD)).
    + intros x Hx. exact (H6 x Hx D2 HD).
Qed.

(* ---- renaming along an involution of atoms ---- *)

Definition dren (g : atom -> atom) (D : denv) : denv := dperm g (fun r => r) D.

Lemma sat_dren : forall g D k T, inv g -> sat D k T -> sat (dren g D) k (rnT g T).
Proof. intros g D k T Hg H. exact (sat_ren g (fun r => r) D k T Hg (fun _ => eq_refl) H). Qed.

Lemma dren_dsort : forall g D a, dsort (dren g D) a = dsort D (g a).
Proof. reflexivity. Qed.

Lemma dren_eq : forall g D, (forall a, dsort D (g a) = dsort D a) -> denv_eq (dren g D) D.
Proof. intros g D H. split; [ intros a; exact (H a) | intros r; reflexivity ]. Qed.

Lemma in_amap_inv : forall g V b, inv g -> (b `in` amap g V <-> g b `in` V).
Proof.
  intros g V b Hg. rewrite amap_in. split.
  - intros (a & Ha & Hga). subst b. rewrite Hg. exact Ha.
  - intros H. exists (g b). split; [ exact H | apply Hg ].
Qed.

Lemma in_ftv_rnT : forall g T, inv g -> rf T -> forall b, b `in` ftv_typ (rnT g T) <-> g b `in` ftv_typ T.
Proof.
  intros g T Hg. induction T; intros Hrf b; simpl in Hrf; try contradiction;
    try (unfold rnT; simpl; split; intro H; fsetdec).
  - destruct Hrf as [H1 H2]. rewrite rnT_arrow. simpl. rewrite !AtomSetFacts.union_iff, (IHT1 H1), (IHT2 H2). tauto.
  - change (rnT g (typ_Var a)) with (typ_Var (g a)). simpl. rewrite !AtomSetFacts.singleton_iff.
    split; intro H; [ subst; first [ apply Hg | symmetry; apply Hg ] | subst; first [ apply Hg | symmetry; apply Hg ] ].
Qed.

Definition rens (g : atom -> atom) (s : scheme) : scheme :=
  Sch (amap g (s_tq s)) {} (rnT g (s_body s)) (fun a => s_sk s (g a)) rkfn.

Definition rensC (g : atom -> atom) (G : ctx) : ctx := List.map (fun p => (fst p, rens g (snd p))) G.

Lemma dom_rensC : forall g G, dom (rensC g G) = dom G.
Proof. intros g. induction G as [|[x s] G IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

Lemma uniq_rensC : forall g G, uniq G -> uniq (rensC g G).
Proof.
  intros g. induction G as [|[x s] G IH]; intros Hu; simpl; auto.
  inversion Hu; subst. constructor; auto. rewrite dom_rensC. auto.
Qed.

Lemma binds_rensC : forall g x s G, binds x s G -> binds x (rens g s) (rensC g G).
Proof.
  intros g x s G H. unfold binds in *. change (x, rens g s) with ((fun p => (fst p, rens g (snd p))) (x, s)).
  apply in_map. exact H.
Qed.

Lemma RfCtx_rensC : forall g G, RfCtx G -> RfCtx (rensC g G).
Proof.
  intros g G HG x s Hb. unfold binds, rensC in Hb. apply in_map_iff in Hb. destruct Hb as ([y t] & Heq & Hin).
  simpl in Heq. injection Heq as E1 E2. destruct (HG y t Hin) as [H1 H2]. rewrite <- E2. split; [ apply rf_rnT; exact H1 | reflexivity ].
Qed.

Lemma in_ftv_sch_rens : forall g s, inv g -> rf (s_body s) -> forall b, b `in` ftv_sch (rens g s) <-> g b `in` ftv_sch s.
Proof.
  intros g s Hg Hrf b. unfold ftv_sch, rens. cbn [s_body s_tq]. rewrite !AtomSetFacts.diff_iff.
  rewrite (in_ftv_rnT g _ Hg Hrf b), (in_amap_inv g _ b Hg). tauto.
Qed.

Lemma in_ftv_ctx_rensC : forall g G, inv g -> RfCtx G -> forall b, b `in` ftv_ctx (rensC g G) <-> g b `in` ftv_ctx G.
Proof.
  intros g G Hg. induction G as [|[x s] G IH]; intros HG b; simpl.
  - split; intro H; fsetdec.
  - rewrite !AtomSetFacts.union_iff.
    rewrite (in_ftv_sch_rens g s Hg (proj1 (HG x s (or_introl eq_refl))) b).
    rewrite (IH (fun y t Hb => HG y t (or_intror Hb)) b). tauto.
Qed.

Lemma pinst_ren : forall g D T s, inv g -> rf (s_body s) -> pinst D T s ->
  pinst (dren g D) (rnT g T) (rens g s).
Proof.
  intros g D T s Hg Hrf (st & H1 & H2 & H3).
  assert (Hst : forall a, rf (st a)) by (intros a; exact (rf_pinst_img s st Hrf H1 (fun b Hb => proj2 (H3 b Hb)) a)).
  exists (fun a => rnT g (st (g a))).
  refine (conj _ (conj _ _)).
  - intros a Ha. cbn [rens s_tq] in Ha. assert (Hn : g a `notin` s_tq s).
    { intros Hin. apply Ha. apply in_amap_inv; assumption. }
    rewrite (H1 _ Hn). change (rnT g (typ_Var (g a))) with (typ_Var (g (g a))). rewrite Hg. reflexivity.
  - cbn [rens s_body]. rewrite H2.
    assert (HT : rf (rs st (s_body s))) by (apply rs_rf; [ exact Hrf | intros a _; apply Hst ]).
    rewrite (rnT_rs g _ HT), (rnT_rs g _ Hrf), rs_comp, rs_comp.
    apply rs_agree. intros a _. simpl. rewrite Hg. rewrite (rnT_rs g _ (Hst a)). reflexivity.
  - intros a Ha. cbn [rens s_tq s_sk] in *. assert (Hin : g a `in` s_tq s) by (apply in_amap_inv; assumption).
    destruct (H3 _ Hin) as [A B]. split; [ apply sat_dren; assumption | apply rf_rnT; exact B ].
Qed.

Lemma ext_dren : forall g D V V' k, (forall a, a `in` V' <-> g a `in` V) ->
  denv_eq (dren g (ext D V k)) (ext (dren g D) V' (fun a => k (g a))).
Proof.
  intros g D V V' k H. split; [ | intros r; reflexivity ]. intros a. unfold dren, ext, dperm. simpl.
  destruct (AtomSetImpl.mem (g a) V) eqn:E1, (AtomSetImpl.mem a V') eqn:E2; try reflexivity;
    exfalso;
    first [ apply AtomSetFacts.mem_iff in E1; apply AtomSetFacts.not_mem_iff in E2; apply E2; apply H; exact E1
          | apply AtomSetFacts.mem_iff in E2; apply AtomSetFacts.not_mem_iff in E1; apply E1; apply H; exact E2 ].
Qed.

(* ---- a derivation moves between contexts whose schemes are alike ---- *)

Theorem ptyping_al : forall D Gs e T, ptyping D Gs e T -> forall Gs', ctx_al Gs Gs' -> ptyping D Gs' e T.
Proof.
  intros D Gs e T H. induction H; intros G' HG;
    pose proof (ctx_al_dom _ _ HG) as Hdom; pose proof (ctx_al_uniq _ _ HG) as Hun;
    pose proof (ctx_al_ftv _ _ HG) as Hftv.
  - destruct (ctx_al_binds _ _ _ _ HG H0) as (s' & Hb & (_ & Hr1 & Hr2 & Hp)).
    eapply P_Var; [ exact (Hun H) | exact Hb | exact Hr1 | exact Hr2 | exact (Hp _ _ H3) | assumption ].
  - apply P_Num; [ exact (Hun H) | assumption | assumption ].
  - apply P_Dec. exact (Hun H).
  - apply P_True. exact (Hun H).
  - apply P_False. exact (Hun H).
  - apply P_Unit. exact (Hun H).
  - apply P_Str. exact (Hun H).
  - apply P_Abs; [ assumption | assumption | ]. intros x Hx. rewrite <- Hdom in Hx.
    exact (H2 x Hx _ (ctx_al_cons _ _ _ _ _ (sch_al_refl (sch_mono T1) H (rq_mono _)) HG)).
  - apply P_App with (T1 := T1); [ assumption | assumption | exact (IHptyping1 _ HG) | exact (IHptyping2 _ HG) ].
  - apply P_If; [ exact (IHptyping1 _ HG) | exact (IHptyping2 _ HG) | exact (IHptyping3 _ HG) ].
  - apply P_ToFloat with (A := A); [ assumption | assumption | exact (IHptyping _ HG) ].
  - apply P_Arith; [ assumption | assumption | assumption | exact (IHptyping1 _ HG) | exact (IHptyping2 _ HG) ].
  - apply P_Cmp with (A := A); [ assumption | assumption | assumption | exact (IHptyping1 _ HG) | exact (IHptyping2 _ HG) ].
  - apply P_LetMono with (T1 := T1); [ assumption | assumption | exact (IHptyping _ HG) | ].
    intros x Hx. rewrite <- Hdom in Hx.
    exact (H3 x Hx _ (ctx_al_cons _ _ _ _ _ (sch_al_refl (sch_mono T1) H (rq_mono _)) HG)).
  - assert (HV : AtomSetImpl.diff (ftv_typ T1) (ftv_ctx Gs) [=] AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G'))
      by (rewrite Hftv; reflexivity).
    apply P_Let with (T1 := T1) (k := k); [ assumption | assumption | assumption | | | | ].
    + intros a Ha. apply H2. apply HV. exact Ha.
    + intros Hc a Ha. apply H3; [ exact Hc | apply HV; exact Ha ].
    + refine (ptyping_pw _ _ _ _ (IHptyping _ HG) _ _). apply ext_set_eq_d. exact HV.
    + intros x Hx. rewrite <- Hdom in Hx.
      refine (H6 x Hx _ (ctx_al_cons _ _ _ _ _ _ HG)).
      apply sch_al_eqv; [ | | apply rq_gen; assumption ].
      * unfold sch_eqv, gen. cbn [s_tq s_body s_sk]. exact (conj HV (conj eq_refl (fun _ _ => eq_refl))).
      * cbn [gen s_body]. assumption.
Qed.

(* ---- renaming a derivation ---- *)

Lemma rens_gen : forall g G T k, inv g -> rf T -> RfCtx G ->
  sch_eqv (rens g (gen G T k rkfn)) (gen (rensC g G) (rnT g T) (fun a => k (g a)) rkfn).
Proof.
  intros g G T k Hg Hrf HG. unfold sch_eqv, rens, gen. cbn [s_tq s_body s_sk].
  refine (conj _ (conj eq_refl (fun _ _ => eq_refl))). intro b.
  rewrite in_amap_inv by exact Hg. rewrite !AtomSetFacts.diff_iff.
  rewrite (in_ftv_rnT g T Hg Hrf b), (in_ftv_ctx_rensC g G Hg HG b). tauto.
Qed.

Theorem ptyping_ren : forall D Gs e T, ptyping D Gs e T -> RfCtx Gs -> forall g, inv g ->
  ptyping (dren g D) (rensC g Gs) e (rnT g T).
Proof.
  intros D Gs e T H. induction H; intros HG g Hg.
  - eapply P_Var with (s := rens g s); [ apply uniq_rensC; assumption | apply binds_rensC; eassumption
                                       | apply rf_rnT; assumption | reflexivity
                                       | apply pinst_ren; assumption | apply rf_rnT; assumption ].
  - apply P_Num; [ apply uniq_rensC; assumption | apply sat_dren; assumption | apply rf_rnT; assumption ].
  - apply P_Dec. apply uniq_rensC; assumption.
  - apply P_True. apply uniq_rensC; assumption.
  - apply P_False. apply uniq_rensC; assumption.
  - apply P_Unit. apply uniq_rensC; assumption.
  - apply P_Str. apply uniq_rensC; assumption.
  - rewrite rnT_arrow. apply P_Abs; [ apply rf_rnT; assumption | apply rf_rnT; assumption | ].
    intros x Hx. rewrite dom_rensC in Hx.
    refine (ptyping_al _ _ _ _ (H2 x Hx (RfCtx_cons x (sch_mono T1) Gs H (rq_mono _) HG) g Hg) _ _).
    apply ctx_al_cons; [ | apply ctx_al_refl; apply RfCtx_rensC; exact HG ].
    apply sch_al_eqv; [ | apply rf_rnT; assumption | reflexivity ].
    unfold sch_eqv, rens, sch_mono. cbn [s_tq s_body s_sk].
    refine (conj _ (conj eq_refl (fun _ _ => eq_refl))). intro b. rewrite amap_in. split.
    + intros (a & Ha & _). exfalso. revert Ha. fsetdec.
    + intros Hb. exfalso. revert Hb. fsetdec.
  - eapply P_App; [ apply (rf_rnT g _ H) | apply (rf_rnT g _ H0) | | ].
    + exact (IHptyping1 HG g Hg).
    + exact (IHptyping2 HG g Hg).
  - apply P_If; [ exact (IHptyping1 HG g Hg) | exact (IHptyping2 HG g Hg) | exact (IHptyping3 HG g Hg) ].
  - apply P_ToFloat with (A := rnT g A); [ apply rf_rnT; assumption | apply sat_dren; assumption | exact (IHptyping HG g Hg) ].
  - apply P_Arith; [ assumption | apply sat_dren; assumption | apply rf_rnT; assumption
                   | exact (IHptyping1 HG g Hg) | exact (IHptyping2 HG g Hg) ].
  - apply P_Cmp with (A := rnT g A); [ assumption | apply sat_dren; assumption | apply rf_rnT; assumption
                   | exact (IHptyping1 HG g Hg) | exact (IHptyping2 HG g Hg) ].
  - apply P_LetMono with (T1 := rnT g T1); [ apply rf_rnT; assumption | apply rf_rnT; assumption
                   | exact (IHptyping HG g Hg) | ].
    intros x Hx. rewrite dom_rensC in Hx.
    refine (ptyping_al _ _ _ _ (H3 x Hx (RfCtx_cons x (sch_mono T1) Gs H (rq_mono _) HG) g Hg) _ _).
    apply ctx_al_cons; [ | apply ctx_al_refl; apply RfCtx_rensC; exact HG ].
    apply sch_al_eqv; [ | apply rf_rnT; assumption | reflexivity ].
    unfold sch_eqv, rens, sch_mono. cbn [s_tq s_body s_sk].
    refine (conj _ (conj eq_refl (fun _ _ => eq_refl))). intro b. rewrite amap_in. split.
    + intros (a & Ha & _). exfalso. revert Ha. fsetdec.
    + intros Hb. exfalso. revert Hb. fsetdec.
  - assert (HVg : forall a, a `in` AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx (rensC g Gs))
                  <-> g a `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx Gs)).
    { intro a. rewrite !AtomSetFacts.diff_iff. rewrite (in_ftv_rnT g T1 Hg H a), (in_ftv_ctx_rensC g Gs Hg HG a). tauto. }
    apply P_Let with (T1 := rnT g T1) (k := fun a => k (g a)); [ apply rf_rnT; assumption | apply rf_rnT; assumption | assumption | | | | ].
    + intros a Ha. rewrite dren_dsort. apply H2. apply HVg. exact Ha.
    + intros Hc a Ha. apply H3; [ exact Hc | apply HVg; exact Ha ].
    + refine (ptyping_pw _ _ _ _ (IHptyping HG g Hg) _ _). apply ext_dren. exact HVg.
    + intros x Hx. rewrite dom_rensC in Hx.
      pose proof (H6 x Hx (RfCtx_cons x (gen Gs T1 k rkfn) Gs H (rq_gen _ _ _ _ H) HG) g Hg) as Hb.
      refine (ptyping_al _ _ _ _ Hb _ _).
      apply ctx_al_cons; [ | apply ctx_al_refl; apply RfCtx_rensC; exact HG ].
      apply sch_al_eqv; [ apply rens_gen; assumption | | apply rq_gen; apply rf_rnT; assumption ].
      cbn [gen s_body]. apply rf_rnT. exact H.
Qed.
