(* Completeness of algorithm W, stage 7.9b: the conversion of the polymorphic
   [let] and the headline (docs/design/phase7-proof-plan.md).

   A derivation of [ptyping] (GoatCompletePoly.v) becomes a [ctyping]
   (GoatCompleteCore.v) by renaming at each premise that introduces a type, as
   GoatCompleteConv.v does for the monomorphic core, with two additions.

   - The kinding environment is arbitrary, so a swap must not change the sort of
     an atom: it fixes every atom the environment sorts above [Any] ([nonany])
     and moves only atoms the environment leaves [Any] ([swap_poly]).
   - A [let] of a value generalizes the atoms of its binding's type that the
     context lacks.  The swap that renames them to fresh even atoms touches only
     the binding's derivation; the body's derivation moves to the renamed
     scheme, an alpha-variant of the original, by [ptyping_al].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatSubst.
Require Import Goat.GoatMu.
Require Import Goat.GoatMeta.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferW.
Require Import Goat.GoatElab.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteFresh.
Require Import Goat.GoatCompleteMono.
Require Import Goat.GoatCompleteNf.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteCore.
Require Import Goat.GoatCompleteCoreW.
Require Import Goat.GoatCompleteCEq.
Require Import Goat.GoatCompleteConv.
Require Import Goat.GoatCompletePlain.
Require Import Goat.GoatCompletePoly.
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

Lemma swap_poly : forall (T : typ) (B Av : atoms) (D : denv) (S : atoms),
  rf T -> Dsupp D S -> nonany D S [<=] B ->
  (forall a, a `in` ftv_typ T -> a `in` B -> ev a) ->
  exists g, inv g /\ (forall a, a `in` B -> g a = a) /\ PEv (rnT g T) /\
    (forall a, a `in` ftv_typ T -> a `notin` B -> ev (g a) /\ g a `notin` Av) /\
    (forall a, dsort D (g a) = dsort D a).
Proof.
  intros T B Av D S Hrf [HS HSev] HN Hev.
  destruct (mk_rename_even (AtomSetImpl.diff (ftv_typ T) B) (B `union` ftv_typ T `union` Av `union` S))
    as (f & N & Hinv & HNB & HNV & HVN & Hfix & HNev).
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
  exists f. refine (conj Hinv (conj HfB (conj _ (conj _ _)))).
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

Definition GEvc (Gs : ctx) : Prop := forall a, a `in` ftv_ctx Gs -> ev a.

Lemma swap_node : forall D S Gs Tc T1, Dsupp D S -> GEvc Gs -> PEv Tc -> rf T1 ->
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

Lemma ptyping_ctyping_n : forall n e, esz e < n -> forall D Gs T, ptyping D Gs e T ->
  RfCtx Gs -> GEvc Gs -> PEv T -> forall S, Dsupp D S -> forall Av, ctyping Av D Gs e T.
Proof.
  induction n as [|n IH]; [ intros e Hs; lia | ].
  intros e Hs D Gs T Hp HR HG HT S HS.
  destruct Hp as [ D0 G0 x s T0 Hu Hb Hrfs Hrq Hi Hrf | D0 G0 i T0 Hu Hs0 Hrf | D0 G0 d Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 q Hu
                 | D0 G0 e0 T1 T2 Hf1 Hf2 Hb | D0 G0 e1 e2 T1 T2 Hf1 Hf2 Hp1 Hp2 | D0 G0 e1 e2 e3 T0 Hp1 Hp2 Hp3
                 | D0 G0 e0 A Hf Hs0 Hp1 | D0 G0 e1 o e2 A Hk Hs0 Hf Hp1 Hp2 | D0 G0 e1 o e2 A Hk Hs0 Hf Hp1 Hp2
                 | D0 G0 e1 e2 T1 T2 Hf1 Hf2 Hp1 Hb | D0 G0 e1 e2 T1 T2 k Hf1 Hf2 Hgv Hdk Hlp Hp1 Hb ]; simpl in Hs; intros Av.
  - eapply C_Var; [ exact Hu | exact Hb | exact Hrq | exact (pinst_instP _ _ _ Hi Hrfs Hrq HT) ].
  - apply C_Num; assumption.
  - apply C_Dec; assumption.
  - apply C_True; assumption.
  - apply C_False; assumption.
  - apply C_Unit; assumption.
  - apply C_Str; assumption.
  - destruct (PEv_arrow_inv _ _ HT) as [HP1 HP2].
    apply C_Abs; [ exact HP1 | ]. intros x Hx.
    refine (IH _ _ _ _ _ (Hb x Hx) (RfCtx_cons x (sch_mono T1) G0 Hf1 (rq_mono _) HR)
              (GEvc_cons_mono x T1 G0 HP1 HG) HP2 S HS _).
    rewrite esz_open. lia.
  - destruct (swap_node D0 S G0 T2 T1 HS HG HT Hf1) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'. rewrite rnT_arrow, hT in H1'.
    pose proof (ptyping_move _ _ _ _ g Hp2 HR Hg Hfix HDg) as H2'.
    eapply C_App with (T1 := rnT g T1); [ exact HT | | ].
    + exact (IH e1 ltac:(lia) _ _ _ H1' HR HG (PEv_arrow _ _ HP1 HT) _ HS _).
    + exact (IH e2 ltac:(lia) _ _ _ H2' HR HG HP1 _ HS _).
  - assert (HB : PEv typ_Bool) by (apply PEv_scalar; tauto).
    apply C_If.
    + exact (IH e1 ltac:(lia) _ _ _ Hp1 HR HG HB _ HS _).
    + exact (IH e2 ltac:(lia) _ _ _ Hp2 HR HG HT _ HS _).
    + exact (IH e3 ltac:(lia) _ _ _ Hp3 HR HG HT _ HS _).
  - destruct (swap_node D0 S G0 typ_Float A HS HG PEv_float Hf) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'.
    eapply C_ToFloat with (A := rnT g A); [ | apply sat_move; assumption | exact HP1 ].
    exact (IH e0 ltac:(lia) _ _ _ H1' HR HG HP1 _ HS _).
  - apply C_Arith; [ assumption | assumption | exact HT | | ].
    + exact (IH e1 ltac:(lia) _ _ _ Hp1 HR HG HT _ HS _).
    + exact (IH e2 ltac:(lia) _ _ _ Hp2 HR HG HT _ HS _).
  - assert (HB : PEv typ_Bool) by (apply PEv_scalar; tauto).
    destruct (swap_node D0 S G0 typ_Bool A HS HG HB Hf) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'.
    pose proof (ptyping_move _ _ _ _ g Hp2 HR Hg Hfix HDg) as H2'.
    eapply C_Cmp with (A := rnT g A); [ assumption | apply sat_move; assumption | exact HP1 | | ].
    + exact (IH e1 ltac:(lia) _ _ _ H1' HR HG HP1 _ HS _).
    + exact (IH e2 ltac:(lia) _ _ _ H2' HR HG HP1 _ HS _).
  - destruct (swap_node D0 S G0 T2 T1 HS HG HT Hf1) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'.
    assert (Hbody : forall x, x `notin` dom G0 `union` fv_exp e2 -> forall Av',
      ctyping Av' D0 ((x ~ sch_mono (rnT g T1)) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2).
    { intros x Hx Av'.
      pose proof (ptyping_move_bind _ _ _ _ _ _ g (Hb x Hx) Hf1 HR Hg Hfix HDg) as H2'. rewrite hT in H2'.
      refine (IH _ _ _ _ _ H2' (RfCtx_cons x (sch_mono (rnT g T1)) G0 (rf_rnT g _ Hf1) (rq_mono _) HR)
                (GEvc_cons_mono x _ G0 HP1 HG) HT S HS _).
      rewrite esz_open. lia. }
    destruct (is_gen_value e1) eqn:Eg.
    + eapply C_Let with (Tm := rnT g T1) (k := fun _ => k_Any) (rk := fun _ => rk_any);
        [ exact Eg | exact (proj2 HP1) | | | | ].
      * intros _ a Ha. exfalso. exact (gen_empty _ _ _ Ha).
      * intros a Ha. exfalso. exact (gen_empty _ _ _ Ha).
      * refine (ctyping_equiv _ _ _ _ _
                  (IH e1 ltac:(lia) _ _ _ H1' HR HG HP1 _ HS (bg Av G0 T2)) _ _ _ _ _ (ctx_equiv_refl _)); [ fsetdec | ].
        apply denv_eq_extr_empty; [ intros a Ha; exact (gen_empty _ _ _ Ha) | intros r Hr; exact (gen_empty_r _ _ _ (proj2 HP1) Hr) ].
      * intros x Hx.
        refine (ctyping_equiv _ _ _ _ _ (Hbody x Hx (bg Av G0 T2)) _ _ _ _ _ _); [ fsetdec | apply denv_eq_refl | ].
        apply ctx_equiv_cons; [ | apply ctx_equiv_refl ].
        apply sch_mono_gen. exact (proj2 HP1).
    + eapply C_LetMono with (T1 := rnT g T1); [ exact Eg | | ].
      * exact (IH e1 ltac:(lia) _ _ _ H1' HR HG HP1 _ HS _).
      * intros x Hx. exact (Hbody x Hx _).
  - (* a let that generalizes *)
    assert (HVny : forall a, a `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G0) -> a `notin` nonany D0 S).
    { intros a Ha Hn. apply in_nonany in Hn. exact (proj2 Hn (Hdk a Ha)). }
    destruct (swap_poly T1 (ftv_ctx G0 `union` nonany D0 S) (bg Av G0 T2) D0 S Hf1 HS ltac:(fsetdec)) as (g & Hg & Hfix & HP1 & Hmov & HDg).
    { intros a _ Hm. apply AtomSetFacts.union_iff in Hm. destruct Hm as [Hm|Hm]; [ exact (HG a Hm) | ].
      apply in_nonany in Hm. exact (proj2 HS a (proj1 Hm)). }
    assert (HfixG : forall a, a `in` ftv_ctx G0 -> g a = a) by (intros a Ha; apply Hfix; fsetdec).
    assert (HVg : forall b, b `in` AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)
                  <-> g b `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G0)).
    { intro b. rewrite !AtomSetFacts.diff_iff. rewrite (in_ftv_rnT g T1 Hg Hf1 b), (fix_in_iff g _ b Hg HfixG). tauto. }
    assert (HVev : forall b, b `in` AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0) ->
                    ev b /\ b `notin` bg Av G0 T2).
    { intros b Hv. apply HVg in Hv. pose proof Hv as Hv'. apply AtomSetFacts.diff_iff in Hv'. destruct Hv' as [Hb1 Hb2].
      destruct (Hmov (g b) Hb1 ltac:(intro Hc; apply AtomSetFacts.union_iff in Hc; destruct Hc as [Hc|Hc]; [ exact (Hb2 Hc) | exact (HVny _ Hv Hc) ]))
        as [H1 H2]. rewrite Hg in H1, H2. exact (conj H1 H2). }
    assert (HW : AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)
                 [=] AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx (pin_ctx typ_Unit G0)))
      by (rewrite ftv_pin_ctx; simpl; fsetdec).
    assert (HVr : forall r, r `notin` AtomSetImpl.diff (frv_typ (rnT g T1)) (frv_ctx (pin_ctx typ_Unit G0))).
    { intros r Hr. apply AtomSetFacts.diff_iff in Hr. exact (proj1 (proj2 (proj2 (rf_facts _ (rf_rnT g _ Hf1)))) r (proj1 Hr)). }
    pose proof (ptyping_ren _ _ _ _ Hp1 HR g Hg) as Hren.
    assert (He1 : ptyping (ext D0 (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)) (fun a => k (g a))) G0 e1 (rnT g T1)).
    { refine (ptyping_al _ _ _ _ (ptyping_pw _ _ _ _ Hren _ _) G0 (ctx_al_rens g G0 Hg HR HfixG)).
      apply denv_eq_trans with (D2 := ext (dren g D0) (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)) (fun a => k (g a))).
      - apply ext_dren. exact HVg.
      - apply ext_pw. apply dren_eq. exact HDg. }
    assert (HDs : Dsupp (ext D0 (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)) (fun a => k (g a)))
                        (S `union` AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)))
      by (apply Dsupp_ext; [ exact HS | intros b Hv; exact (proj1 (HVev b Hv)) ]).
    eapply C_Let with (Tm := typ_Unit) (k := fun a => k (g a)) (rk := rkfn);
      [ exact Hgv | exact (rf_rnT g _ Hf1) | | | | ].
    + intros Hc a Ha. apply HW in Ha. apply HVg in Ha. exact (Hlp Hc _ Ha).
    + intros a Ha. apply HW in Ha. exact (HVev a Ha).
    + refine (ctyping_equiv _ _ _ _ _
                (IH e1 ltac:(lia) _ _ _ He1 HR HG HP1 _ HDs (bg Av G0 T2)) _ _ _ _ _ (ctx_equiv_refl _)); [ fsetdec | ].
      apply denv_eq_trans with (D2 := ext D0 (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx (pin_ctx typ_Unit G0)))
                                          (fun a => k (g a))).
      * apply ext_set_eq_d. exact HW.
      * apply denv_eq_extr_nil. exact HVr.
    + intros x Hx.
      assert (Hrel : sch_rel g (gen G0 T1 k rkfn) (gen (pin_ctx typ_Unit G0) (rnT g T1) (fun a => k (g a)) rkfn)).
      { unfold sch_rel, gen. cbn [s_tq s_body s_sk].
        refine (conj _ (conj eq_refl (fun _ _ => eq_refl))). intro b. rewrite <- HW. apply HVg. }
      assert (Hal : sch_al (gen G0 T1 k rkfn) (gen (pin_ctx typ_Unit G0) (rnT g T1) (fun a => k (g a)) rkfn)).
      { apply sch_al_rel with (g := g); [ exact Hg | exact Hf1 | | exact Hrel | cbn [gen s_body]; apply rf_rnT; exact Hf1
                                         | apply rq_gen; apply rf_rnT; exact Hf1 ].
        intros a Ha. unfold ftv_sch, gen in Ha. cbn [s_body s_tq] in Ha. apply HfixG. revert Ha. fsetdec. }
      pose proof (ptyping_al _ _ _ _ (Hb x Hx) _ (ctx_al_cons x _ _ G0 G0 Hal (ctx_al_refl G0 HR))) as Hb'.
      refine (IH _ _ _ _ _ Hb' (RfCtx_cons x (gen (pin_ctx typ_Unit G0) (rnT g T1) (fun a => k (g a)) rkfn) G0 (rf_rnT g _ Hf1) (rq_gen _ _ _ _ (rf_rnT g _ Hf1)) HR) _ HT S HS _).
      * rewrite esz_open. lia.
      * apply GEvc_cons; [ | exact HG ]. intros a Ha. unfold ftv_sch, gen in Ha. cbn [s_body] in Ha.
        apply AtomSetFacts.diff_iff in Ha. exact (proj1 (proj1 HP1) a (proj1 Ha)).
Qed.

Theorem ptyping_ctyping : forall D Gs e T, ptyping D Gs e T -> RfCtx Gs -> GEvc Gs -> PEv T ->
  forall S, Dsupp D S -> forall Av, ctyping Av D Gs e T.
Proof.
  intros D Gs e T H HR HG HT S HS Av.
  exact (ptyping_ctyping_n (Datatypes.S (esz e)) e (Nat.lt_succ_diag_r _) D Gs T H HR HG HT S HS Av).
Qed.

(* ---- the closed program ---- *)

Lemma RfCtx_nil : RfCtx nil.
Proof. intros x s Hb. inversion Hb. Qed.

Lemma GEvc_nil : GEvc nil.
Proof. intros a Ha. exfalso. simpl in Ha. revert Ha. fsetdec. Qed.

Lemma Dsupp_any : Dsupp d_any {}.
Proof. split; [ intros a _; reflexivity | intros a Ha; exfalso; revert Ha; fsetdec ]. Qed.

(* A derivation of a core program with polymorphic [let], over record-free types,
   gives a run of the closed entry point, from some fuel on, whose result's
   instance under a sort-respecting substitution is the derivation's own type. *)
Theorem infer_complete_core_poly : forall e T, ptyping d_any nil e T ->
  exists D T' e' S,
    Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') T /\ rf T'.
Proof.
  intros e T H.
  assert (HrfT : rf T) by (exact (ptyping_rf _ _ _ _ H)).
  destruct (even_swap_inv T HrfT) as (g & Hg & HP).
  pose proof (ptyping_ren _ _ _ _ H RfCtx_nil g Hg) as H'.
  change (rensC g nil) with (@nil (atom * scheme)) in H'.
  pose proof (ptyping_pw _ _ _ _ H' d_any (dren_eq g d_any (fun _ => eq_refl))) as H''.
  pose proof (ptyping_ctyping _ _ _ _ H'' RfCtx_nil GEvc_nil HP {} Dsupp_any {}) as Hc.
  destruct (infer_complete_core_closed e (rnT g T) Hc)
    as (D & T' & e' & S2 & Hs & He & Hl & Hr & Ht & Hf).
  assert (Hlf : forall a, a `in` ftv_typ T' -> rf (sT S2 a)) by (intros a Ha; exact (proj2 (proj2 (Hl a Ha)))).
  set (S := Sub (fun a => if AtomSetImpl.mem a (ftv_typ T') then rnT g (sT S2 a) else typ_Float) (sR S2)).
  exists D, T', e', S.
  assert (HS : apT S T' = rnT g (apT S2 T')).
  { unfold apT. cbn [sT sR S]. rewrite (ap_rs _ _ _ Hf), (ap_rs _ _ _ Hf).
    rewrite (rnT_rs g _ (rs_rf _ _ Hf Hlf)), rs_comp. apply rs_agree. intros a Ha. simpl.
    pose proof (Hlf a Ha) as Hfa. apply AtomSetFacts.mem_iff in Ha. rewrite Ha. rewrite (rnT_rs g _ Hfa).
    reflexivity. }
  refine (conj Hs (conj He (conj _ (conj Hr (conj _ Hf))))).
  - intros a. cbn [sT S]. destruct (AtomSetImpl.mem a (ftv_typ T')) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em. exact (sat_rnT g _ _ (proj1 (Hl a Em))).
    + exact I.
  - rewrite HS.
    pose proof (teqD_rf_eq d_any (apT S2 T') (rnT g T) (rf_ap S2 T' Hf Hlf) Ht) as Eq.
    rewrite <- Eq. rewrite (rnT_invol g _ Hg HrfT). apply teq_teqD. apply teq_refl.
Qed.
