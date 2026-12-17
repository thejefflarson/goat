(* Completeness of algorithm W, stage 7.9h: the polymorphic core embeds in the
   fragment (docs/archive/phase7-proof-plan.md).

   A derivation of [ptyping] (Completeness/Fragment/PolyLet.v), the record-free core with
   polymorphic [let], is a derivation of [ctypingQ] (Completeness/Fragment/Induction.v), so the
   run of the closed entry point is a [DoneQ] (Completeness/Conversion/Done.v).  The
   conversion is the one of Completeness/Fragment/PolyLetSwap.v with two changes.

   - [CQ_Let] takes its premises as functions of the finite set [B] that the
     generalized atoms avoid, so the swap that renames them to fresh even atoms
     depends on [B].  [swap_g] makes that dependence a function: the renamer of
     Completeness/Core/Freshen.v is rebuilt with a witness in [Type] ([fresh_even_sig]
     picks the least even atom outside a set by [constructive_indefinite_ground_description_nat]),
     which is a definition by an opaque proof and needs no axiom.
   - A variable is read at [instQ]: for a record-free scheme the row sorts, the
     numeric-record clause and the presence clause are vacuous ([pinst_instQ]).

   The environment of a premise is moved by [ptyping_pw] and [Dsupp_eq] before
   the induction hypothesis is applied, so [ctypingQ] needs no invariance under
   an equal environment.

   [infer_complete_core_poly] is the statement Assumptions.v prints; it is
   now a corollary of [infer_complete_Q_closed].  [infer_complete_records_poly]
   is the closed headline over the fragment itself: each limit of the fragment
   is a premise of a [ctypingQ] rule, so a derivation that uses a spread, a
   [Bool] presence, arithmetic on a record, or [letrec] is not one.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Freshening.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.HeldSound.
Require Import Goat.Inference.Held.Discharge.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.RecordFree.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Core.Freshen.
Require Import Goat.Completeness.Core.GenMono.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Core.MonoConversion.
Require Import Goat.Completeness.Fragment.Collapse.
Require Import Goat.Completeness.Fragment.PolyLet.
Require Import Goat.Completeness.Fragment.PolyLetSwap.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.LiveRecordFree.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.Induction.
Require Import Stdlib.Logic.ConstructiveEpsilon.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- the renamer as a function of the avoid-set ---- *)

Lemma fresh_even_sig : forall S : atoms, {a : atom | ev a /\ a `notin` S}.
Proof.
  intros S.
  assert (Hex : exists m, AtomSetImpl.mem (ea m) S = false).
  { destruct (fresh_even S) as (a & (n & Hn) & Ha). exists n. subst a.
    apply AtomSetFacts.not_mem_iff. exact Ha. }
  destruct (constructive_indefinite_ground_description_nat (fun m => AtomSetImpl.mem (ea m) S = false)
              (fun m => Bool.bool_dec (AtomSetImpl.mem (ea m) S) false) Hex) as [m Hm].
  exists (ea m). split; [ apply ev_ea | apply AtomSetFacts.not_mem_iff; exact Hm ].
Qed.

Lemma fresh_even_list_sig : forall (n : nat) (S : atoms),
  {l : list atom | length l = n /\ NoDup l /\ (forall x, In x l -> ev x /\ x `notin` S)}.
Proof.
  induction n as [|n IH]; intros S.
  - exists nil. split; [ reflexivity | split; [ constructor | intros x Hx; inversion Hx ] ].
  - destruct (fresh_even_sig S) as (a & Hev & Ha).
    destruct (IH (S `union` {{a}})) as (l & Hl & Hnd & Hx).
    exists (a :: l). split; [ simpl; lia | split ].
    + constructor; [ | exact Hnd ]. intros Hin. destruct (Hx a Hin) as [_ Hn]. fsetdec.
    + intros x [Hxa|Hin]; [ subst x; exact (conj Hev Ha) | ].
      destruct (Hx x Hin) as [H1 H2]. split; [ exact H1 | fsetdec ].
Qed.

Lemma mk_rename_even_sig : forall V B : atoms, {f : atom -> atom | exists N : list atom,
  (forall x, f (f x) = x) /\
  (forall x, In x N -> x `notin` B) /\
  (forall x, In x N -> x `notin` V) /\
  (forall x, x `in` V -> In (f x) N) /\
  (forall x, x `notin` V -> ~ In x N -> f x = x) /\
  (forall x, In x N -> ev x)}.
Proof.
  intros V B.
  set (vl := AtomSetImpl.elements V).
  destruct (fresh_even_list_sig (length vl) (B `union` V)) as (nt & Hlen' & Hnn & Hnt).
  assert (Hlen : length vl = length nt) by (symmetry; exact Hlen').
  assert (Hnv : NoDup vl) by apply NoDup_elements.
  assert (Hdisj : forall x, In x vl -> ~ In x nt).
  { intros x Hx HC. destruct (Hnt x HC) as [_ Hn]. apply Hn. apply In_elements_freshening in Hx. fsetdec. }
  exists (perm (combine vl nt)). exists nt.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply perm_invol. apply nodup_supp_combine; auto.
  - intros x Hx. destruct (Hnt x Hx) as [_ H]. fsetdec.
  - intros x Hx. destruct (Hnt x Hx) as [_ H]. fsetdec.
  - intros x Hx. apply perm_combine_img; auto. apply In_elements_freshening; auto.
  - intros x HxV HxN. apply perm_fix.
    rewrite In_supp_combine by auto. intros [HC|HC].
    + apply HxV. apply In_elements_freshening; auto.
    + contradiction.
  - intros x Hx. exact (proj1 (Hnt x Hx)).
Qed.

Definition swap_g (T : typ) (Bx Av S : atoms) : atom -> atom :=
  proj1_sig (mk_rename_even_sig (AtomSetImpl.diff (ftv_typ T) Bx) (Bx `union` ftv_typ T `union` Av `union` S)).

Lemma swap_g_props : forall T Bx Av S, swap_props T Bx Av S (swap_g T Bx Av S).
Proof. intros T Bx Av S. exact (proj2_sig (mk_rename_even_sig _ _)). Qed.

(* The swap [ptyping_ctyping_n] makes at a [let] that generalizes, for the
   avoid-set [B]. *)
Definition let_g (D0 : denv) (S : atoms) (G0 : ctx) (T1 : typ) (B : atoms) : atom -> atom :=
  swap_g T1 (ftv_ctx G0 `union` nonany D0 S) B S.

Lemma let_swap : forall D0 S G0 T1 B, rf T1 -> Dsupp D0 S -> GEvc G0 ->
  (forall a, a `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G0) -> dsort D0 a = k_Any) ->
  inv (let_g D0 S G0 T1 B) /\ (forall a, a `in` ftv_ctx G0 -> let_g D0 S G0 T1 B a = a) /\
  PEv (rnT (let_g D0 S G0 T1 B) T1) /\ (forall a, dsort D0 (let_g D0 S G0 T1 B a) = dsort D0 a) /\
  (forall b, b `in` AtomSetImpl.diff (ftv_typ (rnT (let_g D0 S G0 T1 B) T1)) (ftv_ctx G0)
             <-> let_g D0 S G0 T1 B b `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G0)) /\
  (forall b, b `in` AtomSetImpl.diff (ftv_typ (rnT (let_g D0 S G0 T1 B) T1)) (ftv_ctx G0) -> ev b /\ b `notin` B).
Proof.
  intros D0 S G0 T1 B Hf1 HS HG Hdk. set (g := let_g D0 S G0 T1 B).
  assert (HVny : forall a, a `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G0) -> a `notin` nonany D0 S).
  { intros a Ha Hn. apply in_nonany in Hn. exact (proj2 Hn (Hdk a Ha)). }
  destruct (swap_poly_f T1 (ftv_ctx G0 `union` nonany D0 S) B D0 S g Hf1 HS ltac:(fsetdec) ltac:(
      intros a _ Hm; apply AtomSetFacts.union_iff in Hm; destruct Hm as [Hm|Hm]; [ exact (HG a Hm) | ];
      apply in_nonany in Hm; exact (proj2 HS a (proj1 Hm))) (swap_g_props _ _ _ _))
    as (Hg & Hfix & HP1 & Hmov & HDg).
  assert (HfixG : forall a, a `in` ftv_ctx G0 -> g a = a) by (intros a Ha; apply Hfix; fsetdec).
  assert (HVg : forall b, b `in` AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)
                <-> g b `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G0)).
  { intro b. rewrite !AtomSetFacts.diff_iff. rewrite (in_ftv_rnT g T1 Hg Hf1 b), (fix_in_iff g _ b Hg HfixG). tauto. }
  refine (conj Hg (conj HfixG (conj HP1 (conj HDg (conj HVg _))))).
  intros b Hv. apply HVg in Hv. pose proof Hv as Hv'. apply AtomSetFacts.diff_iff in Hv'. destruct Hv' as [Hb1 Hb2].
  destruct (Hmov (g b) Hb1 ltac:(intro Hc; apply AtomSetFacts.union_iff in Hc; destruct Hc as [Hc|Hc];
              [ exact (Hb2 Hc) | exact (HVny _ Hv Hc) ])) as [H1 H2].
  rewrite Hg in H1, H2. exact (conj H1 H2).
Qed.

(* ---- small bridges ---- *)

Lemma PEv_PQ : forall T, PEv T -> PQ T.
Proof. intros T [H1 H2]. exact (conj H1 (proj1 (rf_facts T H2))). Qed.

Lemma Dsupp_eq : forall D D2 S, denv_eq D D2 -> Dsupp D S -> Dsupp D2 S.
Proof.
  intros D D2 S [H1 _] [H2 H3]. split; [ | exact H3 ].
  intros a Ha. rewrite <- (H1 a). exact (H2 a Ha).
Qed.

Lemma rf_no_qpr : forall T, rf T -> forall a, ~ qprT a T.
Proof.
  induction T; intros Hrf b Hq; simpl in Hrf; try contradiction; cbn [qprT] in Hq; try contradiction.
  destruct Hrf as [H1 H2]. destruct Hq as [Hq|Hq]; [ exact (IHT1 H1 b Hq) | exact (IHT2 H2 b Hq) ].
Qed.

(* An instance of a record-free scheme, with even images, is an instance of the fragment. *)
Lemma pinst_instQ : forall D T s, pinst D T s -> rf (s_body s) -> s_rq s [=] {} -> PEv T -> instQ PQ D T s.
Proof.
  intros D T s Hp Hrf Hrq HT.
  destruct (pinst_instP D T s Hp Hrf Hrq HT) as (st & sr & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  exists st, sr.
  refine (conj (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj _ _))))))) (conj _ _)).
  - intros a Ha. exact (PEv_PQ _ (H7 a Ha)).
  - intros r Hr. exfalso. rewrite Hrq in Hr. revert Hr. fsetdec.
  - intros r Hr. exfalso. rewrite Hrq in Hr. revert Hr. fsetdec.
  - intros a _ Hq. exfalso. exact (rf_no_qpr _ Hrf a Hq).
Qed.

Lemma sch_al_mono_gen : forall G T k rk, rf T -> sch_al (sch_mono T) (gen (pin_ctx T G) T k rk).
Proof.
  intros G T k rk Hrf. apply sch_al_eqv; [ | exact Hrf | apply rq_gen; exact Hrf ].
  unfold sch_eqv, sch_mono, gen. cbn [s_tq s_body s_sk].
  refine (conj _ (conj eq_refl (fun a Ha => _))).
  - split; [ intros Ha; exfalso; revert Ha; fsetdec | intros Ha; exfalso; exact (gen_empty _ _ _ Ha) ].
  - exfalso. revert Ha. fsetdec.
Qed.

(* ---- the embedding ---- *)

Lemma diff_pin_unit : forall T G, AtomSetImpl.diff (ftv_typ T) (ftv_ctx G)
  [=] AtomSetImpl.diff (ftv_typ T) (ftv_ctx (pin_ctx typ_Unit G)).
Proof. intros T G. rewrite ftv_pin_ctx. simpl. fsetdec. Qed.

Lemma ptyping_ctypingQ_n : forall n e, esz e < n -> forall D Gs T, ptyping D Gs e T ->
  RfCtx Gs -> GEvc Gs -> PEv T -> forall S, Dsupp D S -> ctypingQ D Gs e T.
Proof.
  induction n as [|n IH]; [ intros e Hs; lia | ].
  intros e Hs D Gs T Hp HR HG HT S HS.
  destruct Hp as [ D0 G0 x s T0 Hu Hb Hrfs Hrq Hi Hrf | D0 G0 i T0 Hu Hs0 Hrf | D0 G0 d Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 q Hu
                 | D0 G0 e0 T1 T2 Hf1 Hf2 Hb | D0 G0 e1 e2 T1 T2 Hf1 Hf2 Hp1 Hp2 | D0 G0 e1 e2 e3 T0 Hp1 Hp2 Hp3
                 | D0 G0 e0 A Hf Hs0 Hp1 | D0 G0 e1 o e2 A Hk Hs0 Hf Hp1 Hp2 | D0 G0 e1 o e2 A Hk Hs0 Hf Hp1 Hp2
                 | D0 G0 e1 e2 T1 T2 Hf1 Hf2 Hp1 Hb | D0 G0 e1 e2 T1 T2 k Hf1 Hf2 Hgv Hdk Hlp Hp1 Hb ]; simpl in Hs.
  - eapply CQ_Var; [ exact Hu | exact Hb | exact (pinst_instQ _ _ _ Hi Hrfs Hrq HT) ].
  - apply CQ_Num; [ assumption | exact (PEv_PQ _ HT) ].
  - apply CQ_Dec.
  - apply CQ_True.
  - apply CQ_False.
  - apply CQ_Unit.
  - apply CQ_Str.
  - destruct (PEv_arrow_inv _ _ HT) as [HP1 HP2].
    apply CQ_Abs; [ exact (PEv_PQ _ HP1) | ]. intros x Hx.
    refine (IH _ _ _ _ _ (Hb x Hx) (RfCtx_cons x (sch_mono T1) G0 Hf1 (rq_mono _) HR)
              (GEvc_cons_mono x T1 G0 HP1 HG) HP2 S HS).
    rewrite esz_open. lia.
  - destruct (swap_node_poly_let_swap D0 S G0 T2 T1 HS HG HT Hf1) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'. rewrite rnT_arrow, hT in H1'.
    pose proof (ptyping_move _ _ _ _ g Hp2 HR Hg Hfix HDg) as H2'.
    eapply CQ_App with (T1 := rnT g T1); [ exact (PEv_PQ _ HT) | | ].
    + exact (IH e1 ltac:(lia) _ _ _ H1' HR HG (PEv_arrow _ _ HP1 HT) _ HS).
    + exact (IH e2 ltac:(lia) _ _ _ H2' HR HG HP1 _ HS).
  - assert (HB : PEv typ_Bool) by (apply PEv_scalar; tauto).
    apply CQ_If.
    + exact (IH e1 ltac:(lia) _ _ _ Hp1 HR HG HB _ HS).
    + exact (IH e2 ltac:(lia) _ _ _ Hp2 HR HG HT _ HS).
    + exact (IH e3 ltac:(lia) _ _ _ Hp3 HR HG HT _ HS).
  - destruct (swap_node_poly_let_swap D0 S G0 typ_Float A HS HG PEv_float Hf) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'.
    eapply CQ_ToFloat with (A := rnT g A); [ | apply sat_move; assumption | exact (PEv_PQ _ HP1) ].
    exact (IH e0 ltac:(lia) _ _ _ H1' HR HG HP1 _ HS).
  - apply CQ_Arith; [ assumption | assumption | exact (PEv_PQ _ HT) | | ].
    + exact (IH e1 ltac:(lia) _ _ _ Hp1 HR HG HT _ HS).
    + exact (IH e2 ltac:(lia) _ _ _ Hp2 HR HG HT _ HS).
  - assert (HB : PEv typ_Bool) by (apply PEv_scalar; tauto).
    destruct (swap_node_poly_let_swap D0 S G0 typ_Bool A HS HG HB Hf) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'.
    pose proof (ptyping_move _ _ _ _ g Hp2 HR Hg Hfix HDg) as H2'.
    eapply CQ_Cmp with (A := rnT g A); [ assumption | apply sat_move; assumption | exact (PEv_PQ _ HP1) | | ].
    + exact (IH e1 ltac:(lia) _ _ _ H1' HR HG HP1 _ HS).
    + exact (IH e2 ltac:(lia) _ _ _ H2' HR HG HP1 _ HS).
  - destruct (swap_node_poly_let_swap D0 S G0 T2 T1 HS HG HT Hf1) as (g & Hg & Hfix & hT & HP1 & HDg).
    pose proof (ptyping_move _ _ _ _ g Hp1 HR Hg Hfix HDg) as H1'.
    assert (Hbody : forall x, x `notin` dom G0 `union` fv_exp e2 ->
      ctypingQ D0 ((x ~ sch_mono (rnT g T1)) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2).
    { intros x Hx.
      pose proof (ptyping_move_bind _ _ _ _ _ _ g (Hb x Hx) Hf1 HR Hg Hfix HDg) as H2'. rewrite hT in H2'.
      refine (IH _ _ _ _ _ H2' (RfCtx_cons x (sch_mono (rnT g T1)) G0 (rf_rnT g _ Hf1) (rq_mono _) HR)
                (GEvc_cons_mono x _ G0 HP1 HG) HT S HS).
      rewrite esz_open. lia. }
    destruct (is_gen_value e1) eqn:Eg.
    + refine (CQ_Let D0 G0 e1 e2 T2 (fun _ => rnT g T1) (fun _ _ => k_Any) (fun _ _ => rk_any) (fun _ => rnT g T1)
                Eg _ _ _ _ _ _).
      * intros _. exact (PEv_PQ _ HP1).
      * intros B _ a Ha. exfalso. exact (gen_empty _ _ _ Ha).
      * intros B a Ha. exfalso. exact (gen_empty _ _ _ Ha).
      * intros B r Hr. exfalso. exact (gen_empty_r _ _ _ (proj2 HP1) Hr).
      * intros B. cbv beta.
        assert (Hde : denv_eq D0 (LEnv D0 G0 (rnT g T1) (rnT g T1) (fun _ => k_Any) (fun _ => rk_any)))
          by (apply denv_eq_extr_empty; [ intros a Ha; exact (gen_empty _ _ _ Ha)
                                         | intros r Hr; exact (gen_empty_r _ _ _ (proj2 HP1) Hr) ]).
        refine (IH e1 ltac:(lia) _ _ _ (ptyping_pw _ _ _ _ H1' _ Hde) HR HG HP1 _ (Dsupp_eq _ _ _ Hde HS)).
      * intros B x Hx. cbv beta.
        pose proof (ptyping_move_bind _ _ _ _ _ _ g (Hb x Hx) Hf1 HR Hg Hfix HDg) as H2'. rewrite hT in H2'.
        pose proof (ptyping_al _ _ _ _ H2' _ (ctx_al_cons x _ _ G0 G0 (sch_al_mono_gen G0 (rnT g T1) (fun _ => k_Any) (fun _ => rk_any)
                                                                    (rf_rnT g _ Hf1)) (ctx_al_refl G0 HR))) as Hb'.
        refine (IH _ _ _ _ _ Hb' (RfCtx_cons x (gen (pin_ctx (rnT g T1) G0) (rnT g T1) (fun _ => k_Any) (fun _ => rk_any)) G0
                                    (rf_rnT g _ Hf1) (rq_gen _ _ _ _ (rf_rnT g _ Hf1)) HR) _ HT S HS).
        -- rewrite esz_open. lia.
        -- apply GEvc_cons; [ | exact HG ]. intros a Ha. unfold ftv_sch, gen in Ha. cbn [s_body] in Ha.
           apply AtomSetFacts.diff_iff in Ha. exact (proj1 (proj1 HP1) a (proj1 Ha)).
    + eapply CQ_LetMono with (T1 := rnT g T1); [ exact Eg | | ].
      * exact (IH e1 ltac:(lia) _ _ _ H1' HR HG HP1 _ HS).
      * intros x Hx. exact (Hbody x Hx).
  - (* a let that generalizes *)
    refine (CQ_Let D0 G0 e1 e2 T2 (fun B => rnT (let_g D0 S G0 T1 B) T1) (fun B a => k (let_g D0 S G0 T1 B a))
              (fun _ => rkfn) (fun _ => typ_Unit) Hgv _ _ _ _ _ _).
    + intros B. destruct (let_swap D0 S G0 T1 B Hf1 HS HG Hdk) as (Hg & HfixG & HP1 & HDg & HVg & HVev).
      exact (PEv_PQ _ HP1).
    + intros B. destruct (let_swap D0 S G0 T1 B Hf1 HS HG Hdk) as (Hg & HfixG & HP1 & HDg & HVg & HVev).
      cbv beta. unfold LVt.
      intros Hc a Ha. apply diff_pin_unit in Ha. apply HVg in Ha. exact (Hlp Hc _ Ha).
    + intros B a Ha. destruct (let_swap D0 S G0 T1 B Hf1 HS HG Hdk) as (Hg & HfixG & HP1 & HDg & HVg & HVev).
      cbv beta in Ha. unfold LVt in Ha. rewrite ftv_pin_ctx in Ha. simpl in Ha.
      assert (Hin : a `in` AtomSetImpl.diff (ftv_typ (rnT (let_g D0 S G0 T1 B) T1)) (ftv_ctx G0)) by fsetdec.
      exact (proj2 (HVev a Hin)).
    + intros B r Hr. exfalso. cbv beta in Hr. unfold LVr in Hr. apply AtomSetFacts.diff_iff in Hr.
      destruct (let_swap D0 S G0 T1 B Hf1 HS HG Hdk) as (Hg & HfixG & HP1 & HDg & HVg & HVev).
      exact (proj1 (proj2 (proj2 (rf_facts _ (proj2 HP1)))) r (proj1 Hr)).
    + intros B. destruct (let_swap D0 S G0 T1 B Hf1 HS HG Hdk) as (Hg & HfixG & HP1 & HDg & HVg & HVev).
      cbv beta. set (g := let_g D0 S G0 T1 B) in *.
      pose proof (diff_pin_unit (rnT g T1) G0) as HW.
      assert (HVr : forall r, r `notin` AtomSetImpl.diff (frv_typ (rnT g T1)) (frv_ctx (pin_ctx typ_Unit G0))).
      { intros r Hr. apply AtomSetFacts.diff_iff in Hr. exact (proj1 (proj2 (proj2 (rf_facts _ (proj2 HP1)))) r (proj1 Hr)). }
      pose proof (ptyping_ren _ _ _ _ Hp1 HR g Hg) as Hren.
      assert (He1 : ptyping (ext D0 (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)) (fun a => k (g a))) G0 e1 (rnT g T1)).
      { refine (ptyping_al _ _ _ _ (ptyping_pw _ _ _ _ Hren _ _) G0 (ctx_al_rens g G0 Hg HR HfixG)).
        apply denv_eq_trans with (D2 := ext (dren g D0) (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)) (fun a => k (g a))).
        - apply ext_dren. exact HVg.
        - apply ext_pw. apply dren_eq. exact HDg. }
      assert (HDs : Dsupp (ext D0 (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)) (fun a => k (g a)))
                          (S `union` AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)))
        by (apply Dsupp_ext; [ exact HS | intros b Hv; exact (proj1 (HVev b Hv)) ]).
      assert (Hde : denv_eq (ext D0 (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx G0)) (fun a => k (g a)))
                            (LEnv D0 G0 typ_Unit (rnT g T1) (fun a => k (g a)) rkfn)).
      { unfold LEnv, LVt, LVr.
        apply denv_eq_trans with (D2 := ext D0 (AtomSetImpl.diff (ftv_typ (rnT g T1)) (ftv_ctx (pin_ctx typ_Unit G0)))
                                            (fun a => k (g a))).
        - apply ext_set_eq_d. exact HW.
        - apply denv_eq_extr_nil. exact HVr. }
      exact (IH e1 ltac:(lia) _ _ _ (ptyping_pw _ _ _ _ He1 _ Hde) HR HG HP1 _ (Dsupp_eq _ _ _ Hde HDs)).
    + intros B x Hx. destruct (let_swap D0 S G0 T1 B Hf1 HS HG Hdk) as (Hg & HfixG & HP1 & HDg & HVg & HVev).
      cbv beta. set (g := let_g D0 S G0 T1 B) in *.
      pose proof (diff_pin_unit (rnT g T1) G0) as HW.
      assert (Hrel : sch_rel g (gen G0 T1 k rkfn) (gen (pin_ctx typ_Unit G0) (rnT g T1) (fun a => k (g a)) rkfn)).
      { unfold sch_rel, gen. cbn [s_tq s_body s_sk].
        refine (conj _ (conj eq_refl (fun _ _ => eq_refl))). intro b. rewrite <- HW. apply HVg. }
      assert (Hal : sch_al (gen G0 T1 k rkfn) (gen (pin_ctx typ_Unit G0) (rnT g T1) (fun a => k (g a)) rkfn)).
      { apply sch_al_rel with (g := g); [ exact Hg | exact Hf1 | | exact Hrel | cbn [gen s_body]; apply rf_rnT; exact Hf1
                                         | apply rq_gen; apply rf_rnT; exact Hf1 ].
        intros a Ha. unfold ftv_sch, gen in Ha. cbn [s_body s_tq] in Ha. apply HfixG. revert Ha. fsetdec. }
      pose proof (ptyping_al _ _ _ _ (Hb x Hx) _ (ctx_al_cons x _ _ G0 G0 Hal (ctx_al_refl G0 HR))) as Hb'.
      refine (IH _ _ _ _ _ Hb' (RfCtx_cons x (gen (pin_ctx typ_Unit G0) (rnT g T1) (fun a => k (g a)) rkfn) G0
                                  (rf_rnT g _ Hf1) (rq_gen _ _ _ _ (rf_rnT g _ Hf1)) HR) _ HT S HS).
      * rewrite esz_open. lia.
      * apply GEvc_cons; [ | exact HG ]. intros a Ha. unfold ftv_sch, gen in Ha. cbn [s_body] in Ha.
        apply AtomSetFacts.diff_iff in Ha. exact (proj1 (proj1 HP1) a (proj1 Ha)).
Qed.

Theorem ptyping_ctypingQ : forall D Gs e T, ptyping D Gs e T -> RfCtx Gs -> GEvc Gs -> PEv T ->
  forall S, Dsupp D S -> ctypingQ D Gs e T.
Proof.
  intros D Gs e T H HR HG HT S HS.
  exact (ptyping_ctypingQ_n (Datatypes.S (esz e)) e (Nat.lt_succ_diag_r _) D Gs T H HR HG HT S HS).
Qed.

(* ---- the closed run ---- *)

Lemma rf_of_pf_ap : forall S T, pf T -> rf (apT S T) -> rf T.
Proof.
  intros S. induction T; intros Hp Hr; try exact I; try contradiction.
  - rewrite apT_Arrow in Hr. destruct Hp as [H1 H2]. destruct Hr as [R1 R2]. exact (conj (IHT1 H1 R1) (IHT2 H2 R2)).
Qed.

Lemma rf_ap_atoms : forall S T, rf T -> rf (apT S T) -> forall a, a `in` ftv_typ T -> rf (sT S a).
Proof.
  intros S. induction T; simpl; intros Hr Hap a' Ha; try contradiction; try (exfalso; revert Ha; fsetdec).
  - destruct Hr as [R1 R2]. destruct Hap as [A1 A2].
    apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha]; [ exact (IHT1 R1 A1 a' Ha) | exact (IHT2 R2 A2 a' Ha) ].
  - apply AtomSetFacts.singleton_iff in Ha. subst a. exact Hap.
Qed.

(* The run of a closed derivation of the fragment, read as the closed entry point reads it. *)
Lemma closed_unpack : forall e T, DoneQ {} {} d_any nil e d_any 0 sid T ->
  exists D T' e' S2, Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    pf T' /\ (forall a, a `in` ftv_typ T' -> sat d_any (D a) (sT S2 a)) /\
    (forall r, r `in` frv_typ T' -> rkok d_any (drk D r) (sR S2 r)) /\ teq (apT S2 T') T.
Proof.
  intros e T (s & D' & n' & S2 & T' & e' & St & _ & _ & _ & Fr & Ht & _ & _).
  assert (St' : Stable (fun f => infer_closed_elab f e = Some (D', T', e'))).
  { eapply Stable_mono; [ | exact St ]. intros f Hf. unfold infer_closed_elab. rewrite Hf.
    rewrite dis_top_nil. cbv iota. rewrite apT_sid. reflexivity. }
  destruct Fr as (Hpf & _ & _ & _ & Hsat & Hrl & _).
  exists D', T', e', S2.
  refine (conj St' (conj _ (conj Hpf (conj Hsat (conj Hrl Ht))))).
  destruct St' as [f0 Hf0]. exact (proj2 (infer_closed_sound f0 e D' T' e' (Hf0 f0 (le_n f0)))).
Qed.

(* A derivation of the fragment: the closed run's type has an instance, at sorts
   and row kinds the environment accepts, that is convertible to the derivation's. *)
Theorem infer_complete_records_poly : forall e T, ctypingQ d_any nil e T ->
  exists D T' e' S, Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') T /\ pf T'.
Proof.
  intros e T H.
  destruct (closed_unpack e T (infer_complete_Q_closed e T H)) as (D & T' & e' & S2 & Hs & He & Hp & Hsat & Hrk & Ht).
  set (S := Sub (fun a => if AtomSetImpl.mem a (ftv_typ T') then sT S2 a else typ_Float)
                (fun r => if AtomSetImpl.mem r (frv_typ T') then sR S2 r else row_Empty)).
  exists D, T', e', S. refine (conj Hs (conj He (conj _ (conj _ (conj _ Hp))))).
  - intros a. cbn [sT S]. destruct (AtomSetImpl.mem a (ftv_typ T')) eqn:Em; [ | exact I ].
    apply AtomSetFacts.mem_iff in Em. exact (Hsat a Em).
  - intros r. cbn [sR S]. destruct (AtomSetImpl.mem r (frv_typ T')) eqn:Em; [ | exact (rkok_empty _ _) ].
    apply AtomSetFacts.mem_iff in Em. exact (Hrk r Em).
  - assert (HS : apT S T' = apT S2 T').
    { unfold apT. apply ap_typ_ext.
      - intros a Ha. cbn [sT S]. apply AtomSetFacts.mem_iff in Ha. rewrite Ha. reflexivity.
      - intros r Hr. cbn [sR S]. apply AtomSetFacts.mem_iff in Hr. rewrite Hr. reflexivity. }
    rewrite HS. apply teq_teqD. exact Ht.
Qed.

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
  pose proof (ptyping_ctypingQ _ _ _ _ H'' RfCtx_nil GEvc_nil HP {} Dsupp_any) as Hc.
  destruct (closed_unpack e (rnT g T) (infer_complete_Q_closed e _ Hc))
    as (D & T' & e' & S2 & Hs & He & Hp & Hsat & Hrk & Ht).
  assert (Hrg : rf (rnT g T)) by (apply rf_rnT; exact HrfT).
  assert (Heq : apT S2 T' = rnT g T)
    by exact (teq_rf_eq _ _ Hrg (teq_sym _ _ Ht)).
  assert (Hf : rf T') by (apply (rf_of_pf_ap S2 T' Hp); rewrite Heq; exact Hrg).
  assert (Hlf : forall a, a `in` ftv_typ T' -> rf (sT S2 a))
    by (intros a Ha; apply (rf_ap_atoms S2 T' Hf ltac:(rewrite Heq; exact Hrg) a Ha)).
  set (S := Sub (fun a => if AtomSetImpl.mem a (ftv_typ T') then rnT g (sT S2 a) else typ_Float)
                (fun _ => row_Empty)).
  exists D, T', e', S.
  assert (HS : apT S T' = rnT g (apT S2 T')).
  { unfold apT. cbn [sT sR S]. rewrite (ap_rs _ _ _ Hf), (ap_rs _ _ _ Hf).
    rewrite (rnT_rs g _ (rs_rf _ _ Hf Hlf)), rs_comp. apply rs_agree. intros a Ha. simpl.
    pose proof (Hlf a Ha) as Hfa. apply AtomSetFacts.mem_iff in Ha. rewrite Ha. rewrite (rnT_rs g _ Hfa).
    reflexivity. }
  refine (conj Hs (conj He (conj _ (conj _ (conj _ Hf))))).
  - intros a. cbn [sT S]. destruct (AtomSetImpl.mem a (ftv_typ T')) eqn:Em; [ | exact I ].
    apply AtomSetFacts.mem_iff in Em. exact (sat_rnT g _ _ (Hsat a Em)).
  - intros r. cbn [sR S]. exact (rkok_empty _ _).
  - rewrite HS, Heq. rewrite (rnT_invol g _ Hg HrfT). apply teq_teqD. apply teq_refl.
Qed.
