(* Completeness of algorithm W, stage 7.9k (part A): schemes and renaming by a
   pair of involutions (docs/design/phase7-proof-plan.md).

   A renaming that moves the type atoms and the row atoms of a derivation
   cannot use one function for both.  A [typing] derivation keeps the two
   namespaces apart nowhere: an atom can be a free row variable of the context
   and a generalized type variable of a binding.  So the renaming is a pair
   [(gt, gr)] of involutions, [gt] on type atoms and [gr] on row atoms, and
   every lemma below is stated for the pair.  [rx g] is the diagonal [(g, g)].

   A variable of a context of schemes is read at an instance of its scheme
   ([instA]): [instQ] (GoatCompleteSchQ.v) with the images in the fragment
   ([pf], [prf]) but asked nothing of their atoms.  [rsch] renames a scheme,
   its quantifiers, body and the sort and kind functions with them; [sch_alA]
   relates schemes with the same free atoms and the same instances (an alpha
   variant); [ctx_alA] lifts it to contexts.  [instA_instQ] moves an instance
   of an even type to the even instance [instQ] reads.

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
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteNf.
Require Import Goat.GoatCompleteFresh.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteLetH.
Require Import Goat.GoatCompletePoly.
Require Import Goat.GoatCompleteQTyping.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- renaming of types and rows along a pair of involutions ---- *)

Definition rxp (gt gr : atom -> atom) (T : typ) : typ := ren_typ gt gr T.
Definition rxpr (gt gr : atom -> atom) (R : row) : row := ren_row gt gr R.

Definition rx (g : atom -> atom) (T : typ) : typ := rxp g g T.
Definition rxr (g : atom -> atom) (R : row) : row := rxpr g g R.

Lemma rxp_var : forall gt gr a, rxp gt gr (typ_Var a) = typ_Var (gt a).
Proof. reflexivity. Qed.

Lemma rxpr_var : forall gt gr r, rxpr gt gr (row_Var r) = row_Var (gr r).
Proof. reflexivity. Qed.

Lemma rxp_invol_mut : forall gt gr, inv gt -> inv gr ->
  (forall T, rxp gt gr (rxp gt gr T) = T) /\ (forall R, rxpr gt gr (rxpr gt gr R) = R).
Proof.
  intros gt gr Ht Hr. unfold rxp, rxpr, ren_typ, ren_row, rt, rr.
  apply typ_row_mutind; intros; simpl; try reflexivity; try (rewrite ?H, ?H0, ?H1; reflexivity).
  - rewrite Ht. reflexivity.
  - rewrite Hr. reflexivity.
Qed.

Lemma rxp_invol : forall gt gr T, inv gt -> inv gr -> rxp gt gr (rxp gt gr T) = T.
Proof. intros gt gr T Ht Hr. exact (proj1 (rxp_invol_mut gt gr Ht Hr) T). Qed.

Lemma rxp_fix : forall gt gr T, (forall a, a `in` ftv_typ T -> gt a = a) ->
  (forall r, r `in` frv_typ T -> gr r = r) -> rxp gt gr T = T.
Proof.
  intros gt gr T H1 H2. unfold rxp, ren_typ. rewrite <- (ap_typ_id T) at 2.
  apply ap_typ_ext.
  - intros a Ha. unfold rt, idt. rewrite (H1 a Ha). reflexivity.
  - intros r Hr. unfold rr, idr. rewrite (H2 r Hr). reflexivity.
Qed.

Lemma in_ftv_rxp : forall gt gr T a, inv gt -> a `in` ftv_typ (rxp gt gr T) <-> gt a `in` ftv_typ T.
Proof.
  intros gt gr T a Ht. exact (proj1 (Ftv_ren_mut gt gt gr Ht Ht) T a).
Qed.

Lemma in_frv_rxp : forall gt gr T a, inv gr -> a `in` frv_typ (rxp gt gr T) <-> gr a `in` frv_typ T.
Proof.
  intros gt gr T a Hr. exact (proj1 (Frv_ren_mut gt gr gr Hr Hr) T a).
Qed.

Lemma pf_rxp_mut : forall gt gr,
  (forall T, pf T -> pf (rxp gt gr T)) /\ (forall R, prf R -> prf (rxpr gt gr R)).
Proof.
  intros gt gr. unfold rxp, rxpr, ren_typ, ren_row, rt, rr.
  apply typ_row_mutind; intros; simpl in *; try exact I; try contradiction.
  - destruct H1 as [H1 H2]. exact (conj (H H1) (H0 H2)).
  - apply H. exact H0.
  - destruct H0 as [H1 H2]. exact (conj (H H1) (spn_ap _ _ _ _ _ H2)).
  - destruct H1 as [H1 H2]. exact (conj (H H1) (H0 H2)).
  - destruct H2 as [H2 [H3 H4]]. exact (conj (H H2) (conj (H0 H3) (H1 H4))).
Qed.

Lemma pf_rxp : forall gt gr T, pf T -> pf (rxp gt gr T).
Proof. intros gt gr T. exact (proj1 (pf_rxp_mut gt gr) T). Qed.

Lemma prf_rxpr : forall gt gr R, prf R -> prf (rxpr gt gr R).
Proof. intros gt gr R. exact (proj2 (pf_rxp_mut gt gr) R). Qed.

Lemma rxp_arrow : forall gt gr A B, rxp gt gr (typ_Arrow A B) = typ_Arrow (rxp gt gr A) (rxp gt gr B).
Proof. reflexivity. Qed.

Lemma rxp_record : forall gt gr R, rxp gt gr (typ_Record R) = typ_Record (rxpr gt gr R).
Proof. reflexivity. Qed.

Lemma rxp_ext : forall gt gr l T R, rxpr gt gr (row_Ext l T R) = row_Ext l (rxp gt gr T) (rxpr gt gr R).
Proof. reflexivity. Qed.

Lemma rxp_grp : forall gt gr w Ts,
  rxp gt gr (typ_Grp w (spine Ts)) = typ_Grp w (spine (map (rxp gt gr) Ts)).
Proof. intros gt gr w Ts. unfold rxp, ren_typ. simpl. rewrite ap_spine. reflexivity. Qed.

Lemma rxp_tag_payload : forall gt gr w Ts tg,
  rxp gt gr (tag_payload w Ts tg) = tag_payload w (map (rxp gt gr) Ts) tg.
Proof. intros gt gr w Ts tg. unfold rxp, ren_typ. apply ap_tag_payload. Qed.

Lemma rxp_record_inv : forall gt gr T R, rxp gt gr T = typ_Record R -> exists R', T = typ_Record R'.
Proof.
  intros gt gr T R H. destruct T; try (unfold rxp, ren_typ in H; simpl in H; discriminate H).
  eexists. reflexivity.
Qed.

Lemma sat_rxp : forall gt gr D D' k T, inv gt -> inv gr -> denv_eq (dperm gt gr D) D' ->
  sat D k T -> sat D' k (rxp gt gr T).
Proof. intros gt gr D D' k T Ht Hr HD H. exact (sat_pw _ _ _ _ HD (sat_ren gt gr D k T Ht Hr H)). Qed.

Lemma rlacks_rxp : forall gt gr D D' l R, inv gr -> denv_eq (dperm gt gr D) D' ->
  rlacksD D l R = true -> rlacksD D' l (rxpr gt gr R) = true.
Proof.
  intros gt gr D D' l R Hr HD H. rewrite <- (rlacksD_pw _ _ _ _ HD).
  exact (rlacksD_ap D (dperm gt gr D) (rt gt) (rr gr) l R (rkres_ren gt gr D Hr) H).
Qed.

Lemma rkok_rxpr : forall gt gr D D' K R, inv gt -> inv gr -> denv_eq (dperm gt gr D) D' ->
  rkok D K R -> rkok D' K (rxpr gt gr R).
Proof.
  intros gt gr D D' K R Ht Hr HD H.
  exact (rkok_pw _ _ _ _ HD (rkok_ap D (dperm gt gr D) (rt gt) (rr gr) K R (kres_ren gt gr D Ht)
                               (rkres_ren gt gr D Hr) H)).
Qed.

Lemma teq_rxp : forall gt gr T T', teq T T' -> teq (rxp gt gr T) (rxp gt gr T').
Proof. intros gt gr T T' H. exact (teq_ap T T' _ _ H). Qed.

Lemma bin_sig_rxp : forall gt gr D D' o A B R, inv gt -> inv gr -> denv_eq (dperm gt gr D) D' ->
  bin_sig D o A B R -> bin_sig D' o (rxp gt gr A) (rxp gt gr B) (rxp gt gr R).
Proof.
  intros gt gr D D' o A B R Ht Hr HD H. inversion H; subst.
  - apply sig_ring; [ assumption | exact (sat_rxp gt gr D D' _ _ Ht Hr HD H1) ].
  - apply sig_quot. exact (sat_rxp gt gr D D' _ _ Ht Hr HD H0).
  - apply sig_whole; [ assumption | exact (sat_rxp gt gr D D' _ _ Ht Hr HD H1) ].
  - apply sig_cmp; [ assumption | exact (sat_rxp gt gr D D' _ _ Ht Hr HD H1) ].
Qed.

Lemma norec_rxp : forall gt gr o A, inv gt -> inv gr -> NoRecordArith o A -> NoRecordArith o (rxp gt gr A).
Proof.
  intros gt gr o A Ht Hr H Hq R Heq. apply (H Hq (rxpr gt gr R)).
  rewrite <- (rxp_invol gt gr A Ht Hr), Heq. reflexivity.
Qed.

(* The diagonal: one involution for both namespaces. *)

Lemma rx_invol : forall g T, inv g -> rx g (rx g T) = T.
Proof. intros g T Hg. exact (rxp_invol g g T Hg Hg). Qed.

Lemma rx_fix : forall g T, (forall a, a `in` ats T -> g a = a) -> rx g T = T.
Proof.
  intros g T H. apply rxp_fix; intros a Ha; apply H; unfold ats; fsetdec.
Qed.

Lemma in_ftv_rx : forall g T a, inv g -> a `in` ftv_typ (rx g T) <-> g a `in` ftv_typ T.
Proof. intros g T a Hg. exact (in_ftv_rxp g g T a Hg). Qed.

Lemma in_frv_rx : forall g T a, inv g -> a `in` frv_typ (rx g T) <-> g a `in` frv_typ T.
Proof. intros g T a Hg. exact (in_frv_rxp g g T a Hg). Qed.

Lemma pf_rx : forall g T, pf T -> pf (rx g T).
Proof. intros g T. exact (pf_rxp g g T). Qed.

Lemma prf_rxr : forall g R, prf R -> prf (rxr g R).
Proof. intros g R. exact (prf_rxpr g g R). Qed.

Lemma rx_arrow : forall g A B, rx g (typ_Arrow A B) = typ_Arrow (rx g A) (rx g B).
Proof. reflexivity. Qed.

Lemma rx_record : forall g R, rx g (typ_Record R) = typ_Record (rxr g R).
Proof. reflexivity. Qed.

Lemma rx_ext : forall g l T R, rxr g (row_Ext l T R) = row_Ext l (rx g T) (rxr g R).
Proof. reflexivity. Qed.

Lemma rx_grp : forall g w Ts, rx g (typ_Grp w (spine Ts)) = typ_Grp w (spine (map (rx g) Ts)).
Proof. intros g w Ts. exact (rxp_grp g g w Ts). Qed.

Lemma rx_tag_payload : forall g w Ts tg, rx g (tag_payload w Ts tg) = tag_payload w (map (rx g) Ts) tg.
Proof. intros g w Ts tg. exact (rxp_tag_payload g g w Ts tg). Qed.

Lemma sat_rx : forall g D D' k T, inv g -> denv_eq (dperm g g D) D' -> sat D k T -> sat D' k (rx g T).
Proof. intros g D D' k T Hg. exact (sat_rxp g g D D' k T Hg Hg). Qed.

Lemma teq_rx : forall g T T', teq T T' -> teq (rx g T) (rx g T').
Proof. intros g T T' H. exact (teq_rxp g g T T' H). Qed.

Lemma rx_id : forall T, rx (fun a => a) T = T.
Proof. intros T. apply rx_fix. intros a _. reflexivity. Qed.

(* ---- an instance of a scheme in the fragment ---- *)

Definition MonoSch (s : scheme) : Prop := s_tq s [=] {} /\ s_rq s [=] {}.

Lemma MonoSch_mono : forall T, MonoSch (sch_mono T).
Proof. intros T. split; simpl; reflexivity. Qed.

(* [instQ] with the images in the fragment but no condition on their atoms. *)
Definition instA (D : denv) (T : typ) (s : scheme) : Prop :=
  exists (st : tsub) (sr : rsub),
    (forall a, a `notin` s_tq s -> st a = typ_Var a) /\
    (forall r, r `notin` s_rq s -> sr r = row_Var r) /\
    T = ap_typ st sr (s_body s) /\
    (forall a, a `in` s_tq s -> sat D (s_sk s a) (st a) /\ pf (st a)) /\
    (forall r, r `in` s_rq s -> rkok D (s_rk s r) (sr r) /\ prf (sr r)) /\
    lc_sub st sr /\ RowSorts s /\ NNI s st /\ PresI s st.

Lemma instA_inst : forall D T s, instA D T s -> inst D T s.
Proof.
  intros D T s (st & sr & H1 & H2 & H3 & H4 & H5 & H6 & _). exists st, sr.
  exact (conj H1 (conj H2 (conj H3 (conj (fun a Ha => proj1 (H4 a Ha))
           (conj (fun r Hr => proj1 (H5 r Hr)) H6))))).
Qed.

Lemma instQ_instA : forall D T s, instQ PQ D T s -> instA D T s.
Proof.
  intros D T s (st & sr & (t1 & t2 & t3 & t4 & t5 & t6 & t7 & t8) & Hrs & Hnn & Hpi).
  exists st, sr. refine (conj t1 (conj t2 (conj t3 (conj _ (conj _ (conj t6 (conj Hrs (conj Hnn Hpi)))))))).
  - intros a Ha. exact (conj (t4 a Ha) (proj2 (t7 a Ha))).
  - intros r Hr. exact (conj (t5 r Hr) (proj2 (t8 r Hr))).
Qed.

(* A scheme that quantifies nothing is read at its body. *)
Lemma instA_monosch : forall D s, MonoSch s -> instA D (s_body s) s.
Proof.
  intros D s (Htq & Hrq). exists idt, idr.
  assert (Hq : forall a, a `in` s_tq s -> False) by (intros a Ha; apply Htq in Ha; revert Ha; fsetdec).
  assert (Hqr : forall r, r `in` s_rq s -> False) by (intros r Hr; apply Hrq in Hr; revert Hr; fsetdec).
  refine (conj (fun _ _ => eq_refl) (conj (fun _ _ => eq_refl) (conj _ (conj _ (conj _ (conj lc_sub_id (conj _ (conj _ _)))))))).
  - symmetry. apply ap_typ_pointwise_id; reflexivity.
  - intros a Ha. exfalso. exact (Hq a Ha).
  - intros r Hr. exfalso. exact (Hqr r Hr).
  - intros r Hr. exfalso. exact (Hqr r Hr).
  - intros a Ha. exfalso. exact (Hq a Ha).
  - intros a Ha. exfalso. exact (Hq a Ha).
Qed.

Lemma instA_monosch_eq : forall D T s, MonoSch s -> instA D T s -> T = s_body s.
Proof.
  intros D T s (Htq & Hrq) (st & sr & H1 & H2 & H3 & _).
  rewrite H3. apply ap_typ_pointwise_id.
  - intros a. apply H1. intro Ha. apply Htq in Ha. revert Ha. fsetdec.
  - intros r. apply H2. intro Hr. apply Hrq in Hr. revert Hr. fsetdec.
Qed.

(* An instance of an even type is read by [instQ] at even images: the images of
   the atoms the body holds are inside the type, and the others are replaced
   by [Float] and the empty row, which satisfy every sort. *)
Lemma instA_instQ : forall D T s, instA D T s -> EvT T -> instQ PQ D T s.
Proof.
  intros D T s (st & sr & H1 & H2 & H3 & H4 & H5 & H6 & Hrs & Hnn & Hpi) HT.
  set (st' := fun a => if AtomSetImpl.mem a (ftv_typ (s_body s)) then st a
                       else if AtomSetImpl.mem a (s_tq s) then typ_Float else typ_Var a).
  set (sr' := fun r => if AtomSetImpl.mem r (frv_typ (s_body s)) then sr r
                       else if AtomSetImpl.mem r (s_rq s) then row_Empty else row_Var r).
  assert (Hmt : forall (a : atom) S, a `in` S -> AtomSetImpl.mem a S = true)
    by (intros a S H; apply AtomSetFacts.mem_iff; exact H).
  assert (Hmf : forall (a : atom) S, a `notin` S -> AtomSetImpl.mem a S = false)
    by (intros a S H; apply AtomSetFacts.not_mem_iff; exact H).
  assert (Ht : forall a, a `in` ftv_typ (s_body s) -> st' a = st a)
    by (intros a Ha; unfold st'; rewrite (Hmt _ _ Ha); reflexivity).
  assert (Hr : forall r, r `in` frv_typ (s_body s) -> sr' r = sr r)
    by (intros r Hr; unfold sr'; rewrite (Hmt _ _ Hr); reflexivity).
  assert (Ht' : forall a, a `notin` ftv_typ (s_body s) -> a `in` s_tq s -> st' a = typ_Float)
    by (intros a Ha Hq; unfold st'; rewrite (Hmf _ _ Ha), (Hmt _ _ Hq); reflexivity).
  assert (Hr' : forall r, r `notin` frv_typ (s_body s) -> r `in` s_rq s -> sr' r = row_Empty)
    by (intros r Hn Hq; unfold sr'; rewrite (Hmf _ _ Hn), (Hmt _ _ Hq); reflexivity).
  assert (EvA : forall a, a `in` ftv_typ (s_body s) -> EvT (st a)).
  { intros a Ha. split.
    - intros x Hx. apply (proj1 HT). rewrite H3. exact (ftv_ap_in1 st sr _ x a Ha Hx).
    - intros x Hx. apply (proj2 HT). rewrite H3. exact (frv_ap_in1 st sr _ x a Ha Hx). }
  assert (EvB : forall r, r `in` frv_typ (s_body s) -> EvR (sr r)).
  { intros r Hr0. split.
    - intros x Hx. apply (proj1 HT). rewrite H3. exact (ftv_ap_in2 st sr _ x r Hr0 Hx).
    - intros x Hx. apply (proj2 HT). rewrite H3. exact (frv_ap_in2 st sr _ x r Hr0 Hx). }
  exists st', sr'.
  refine (conj (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))) (conj Hrs (conj _ _))).
  - intros a Ha. destruct (mem_cases a (ftv_typ (s_body s))) as [Hb|Hb].
    + rewrite (Ht a Hb). exact (H1 a Ha).
    + unfold st'. rewrite (Hmf _ _ Hb), (Hmf _ _ Ha). reflexivity.
  - intros r Hr0. destruct (mem_cases r (frv_typ (s_body s))) as [Hb|Hb].
    + rewrite (Hr r Hb). exact (H2 r Hr0).
    + unfold sr'. rewrite (Hmf _ _ Hb), (Hmf _ _ Hr0). reflexivity.
  - rewrite H3. apply ap_typ_ext.
    + intros a Ha. symmetry. exact (Ht a Ha).
    + intros r Hr0. symmetry. exact (Hr r Hr0).
  - intros a Ha. destruct (mem_cases a (ftv_typ (s_body s))) as [Hb|Hb].
    + rewrite (Ht a Hb). exact (proj1 (H4 a Ha)).
    + rewrite (Ht' a Hb Ha). exact I.
  - intros r Hr0. destruct (mem_cases r (frv_typ (s_body s))) as [Hb|Hb].
    + rewrite (Hr r Hb). exact (proj1 (H5 r Hr0)).
    + rewrite (Hr' r Hb Hr0). exact (conj I (fun _ _ => eq_refl)).
  - split.
    + intros a. unfold st'. destruct (AtomSetImpl.mem a (ftv_typ (s_body s)));
        [ exact (proj1 H6 a) | destruct (AtomSetImpl.mem a (s_tq s)); exact I ].
    + intros r. unfold sr'. destruct (AtomSetImpl.mem r (frv_typ (s_body s)));
        [ exact (proj2 H6 r) | destruct (AtomSetImpl.mem r (s_rq s)); exact I ].
  - intros a Ha. destruct (mem_cases a (ftv_typ (s_body s))) as [Hb|Hb].
    + rewrite (Ht a Hb). exact (conj (EvA a Hb) (proj2 (H4 a Ha))).
    + rewrite (Ht' a Hb Ha). exact (conj EvT_Float I).
  - intros r Hr0. destruct (mem_cases r (frv_typ (s_body s))) as [Hb|Hb].
    + rewrite (Hr r Hb). exact (conj (EvB r Hb) (proj2 (H5 r Hr0))).
    + rewrite (Hr' r Hb Hr0). refine (conj _ I). split; intros x Hx; exfalso; simpl in Hx; revert Hx; fsetdec.
  - intros a Ha Hq R Heq. destruct (mem_cases a (ftv_typ (s_body s))) as [Hb|Hb].
    + rewrite (Ht a Hb) in Heq. exact (Hnn a Ha Hq R Heq).
    + rewrite (Ht' a Hb Ha) in Heq. discriminate Heq.
  - intros a Ha Hq. pose proof (proj1 qpr_ftv _ _ Hq) as Hb.
    rewrite (Ht a Hb). exact (Hpi a Ha Hq).
Qed.

Lemma memt : forall (a : atom) S, a `in` S -> AtomSetImpl.mem a S = true.
Proof. intros a S H. apply AtomSetFacts.mem_iff. exact H. Qed.

Lemma memf : forall (a : atom) S, a `notin` S -> AtomSetImpl.mem a S = false.
Proof. intros a S H. apply AtomSetFacts.not_mem_iff. exact H. Qed.

Lemma fix_in_iffA : forall g (S : atoms) b, inv g -> (forall a, a `in` S -> g a = a) -> (g b `in` S <-> b `in` S).
Proof.
  intros g S b Hg Hf. split.
  - intros H. pose proof (Hf _ H) as E. rewrite Hg in E. rewrite E. exact H.
  - intros H. rewrite (Hf _ H). exact H.
Qed.

(* ---- presence atoms under a renaming ---- *)

Lemma ren_eq_var : forall gt gr P a, inv gt ->
  ap_typ (rt gt) (rr gr) P = typ_Var a <-> P = typ_Var (gt a).
Proof.
  intros gt gr P a Ht. unfold rt, rr. destruct P; simpl; try (split; intro H; discriminate H).
  split; intro H; injection H as H.
  - rewrite <- H, Ht. reflexivity.
  - rewrite H, Ht. reflexivity.
Qed.

Ltac rw_ih a := repeat match goal with H : forall b, _ <-> _ |- _ => rewrite (H a); clear H end.

Lemma qpr_rxp_mut : forall gt gr, inv gt ->
  (forall T a, qprT a (rxp gt gr T) <-> qprT (gt a) T) /\
  (forall R a, qprR a (rxpr gt gr R) <-> qprR (gt a) R).
Proof.
  intros gt gr Ht. unfold rxp, rxpr, ren_typ, ren_row.
  apply typ_row_mutind; intros; simpl; try (rw_ih a; try rewrite (ren_eq_var gt gr _ a Ht); tauto).
Qed.

Lemma qpr_rxp : forall gt gr T a, inv gt -> qprT a (rxp gt gr T) <-> qprT (gt a) T.
Proof. intros gt gr T a Ht. exact (proj1 (qpr_rxp_mut gt gr Ht) T a). Qed.

(* ---- renaming a scheme ---- *)

Definition rsch (gt gr : atom -> atom) (s : scheme) : scheme :=
  Sch (amap gt (s_tq s)) (amap gr (s_rq s)) (rxp gt gr (s_body s))
      (fun a => s_sk s (gt a)) (fun r => s_rk s (gr r)).

Definition rctx (gt gr : atom -> atom) (G : ctx) : ctx :=
  List.map (fun p => (fst p, rsch gt gr (snd p))) G.

Lemma dom_rctx : forall gt gr G, dom (rctx gt gr G) = dom G.
Proof. intros gt gr. induction G as [|[x s] G IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

Lemma uniq_rctx : forall gt gr G, uniq G -> uniq (rctx gt gr G).
Proof.
  intros gt gr. induction G as [|[x s] G IH]; intros Hu; simpl; auto.
  inversion Hu; subst. constructor; auto. rewrite dom_rctx. auto.
Qed.

Lemma binds_rctx : forall gt gr x s G, binds x s G -> binds x (rsch gt gr s) (rctx gt gr G).
Proof.
  intros gt gr x s G H. unfold binds in *.
  change (x, rsch gt gr s) with ((fun p : atom * scheme => (fst p, rsch gt gr (snd p))) (x, s)).
  apply in_map. exact H.
Qed.

Lemma ftv_sch_rsch : forall gt gr s b, inv gt -> b `in` ftv_sch (rsch gt gr s) <-> gt b `in` ftv_sch s.
Proof.
  intros gt gr s b Ht. unfold ftv_sch, rsch. cbn [s_body s_tq]. rewrite !AtomSetFacts.diff_iff.
  rewrite (in_ftv_rxp gt gr _ b Ht), (in_amap_inv gt _ b Ht). tauto.
Qed.

Lemma frv_sch_rsch : forall gt gr s b, inv gr -> b `in` frv_sch (rsch gt gr s) <-> gr b `in` frv_sch s.
Proof.
  intros gt gr s b Hr. unfold frv_sch, rsch. cbn [s_body s_rq]. rewrite !AtomSetFacts.diff_iff.
  rewrite (in_frv_rxp gt gr _ b Hr), (in_amap_inv gr _ b Hr). tauto.
Qed.

Lemma ftv_ctx_rctx : forall gt gr G b, inv gt -> b `in` ftv_ctx (rctx gt gr G) <-> gt b `in` ftv_ctx G.
Proof.
  intros gt gr G b Ht. induction G as [|[x s] G IH]; simpl.
  - split; intro H; fsetdec.
  - rewrite !AtomSetFacts.union_iff, (ftv_sch_rsch gt gr s b Ht), IH. tauto.
Qed.

Lemma frv_ctx_rctx : forall gt gr G b, inv gr -> b `in` frv_ctx (rctx gt gr G) <-> gr b `in` frv_ctx G.
Proof.
  intros gt gr G b Hr. induction G as [|[x s] G IH]; simpl.
  - split; intro H; fsetdec.
  - rewrite !AtomSetFacts.union_iff, (frv_sch_rsch gt gr s b Hr), IH. tauto.
Qed.

(* ---- the instances of a renamed scheme ---- *)

Lemma instA_rsch : forall gt gr D D' T s, inv gt -> inv gr -> denv_eq (dperm gt gr D) D' ->
  instA D T s -> instA D' (rxp gt gr T) (rsch gt gr s).
Proof.
  intros gt gr D D' T s Ht Hr HD (st & sr & H1 & H2 & H3 & H4 & H5 & H6 & Hrs & Hnn & Hpi).
  assert (HI : forall a, a `in` s_tq (rsch gt gr s) -> gt a `in` s_tq s)
    by (intros a Ha; exact (proj1 (in_amap_inv gt _ a Ht) Ha)).
  assert (HIr : forall r, r `in` s_rq (rsch gt gr s) -> gr r `in` s_rq s)
    by (intros r Ha; exact (proj1 (in_amap_inv gr _ r Hr) Ha)).
  exists (fun a => rxp gt gr (st (gt a))), (fun r => rxpr gt gr (sr (gr r))).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
  - intros a Ha. assert (Hn : gt a `notin` s_tq s) by (intro Hin; apply Ha; apply in_amap_inv; assumption).
    cbv beta. rewrite (H1 _ Hn), rxp_var, Ht. reflexivity.
  - intros r Hr0. assert (Hn : gr r `notin` s_rq s) by (intro Hin; apply Hr0; apply in_amap_inv; assumption).
    cbv beta. rewrite (H2 _ Hn), rxpr_var, Hr. reflexivity.
  - cbn [rsch s_body]. rewrite H3. unfold rxp, ren_typ. rewrite !ap_typ_comp. apply ap_typ_ext.
    + intros a _. unfold tcomp. simpl. rewrite Ht. reflexivity.
    + intros r _. unfold rcomp. simpl. rewrite Hr. reflexivity.
  - intros a Ha. destruct (H4 _ (HI a Ha)) as [A B]. cbv beta.
    exact (conj (sat_rxp gt gr D D' _ _ Ht Hr HD A) (pf_rxp gt gr _ B)).
  - intros r Hr0. destruct (H5 _ (HIr r Hr0)) as [A B]. cbv beta.
    exact (conj (rkok_rxpr gt gr D D' _ _ Ht Hr HD A) (prf_rxpr gt gr _ B)).
  - split; intros x; cbv beta;
      [ exact (ren_lc gt gr _ 0 (proj1 H6 _)) | exact (ren_lcr gt gr _ 0 (proj2 H6 _)) ].
  - intros r Hr0. exact (Hrs (gr r) (HIr r Hr0)).
  - intros a Ha Hq R Heq. cbv beta in Heq. destruct (rxp_record_inv _ _ _ _ Heq) as [R' E].
    exact (Hnn (gt a) (HI a Ha) Hq R' E).
  - intros a Ha Hq. cbv beta. rewrite (Hpi (gt a) (HI a Ha) (proj1 (qpr_rxp gt gr _ a Ht) Hq)). reflexivity.
Qed.

Lemma instA_rsch_back : forall gt gr D T s, inv gt -> inv gr ->
  (forall a, a `in` ftv_sch s -> gt a = a) -> (forall r, r `in` frv_sch s -> gr r = r) ->
  instA D T (rsch gt gr s) -> instA D T s.
Proof.
  intros gt gr D T s Ht Hr Hft Hfr (st & sr & H1 & H2 & H3 & H4 & H5 & H6 & Hrs & Hnn & Hpi).
  set (st' := fun a => if AtomSetImpl.mem a (s_tq s) then st (gt a) else typ_Var a).
  set (sr' := fun r => if AtomSetImpl.mem r (s_rq s) then sr (gr r) else row_Var r).
  assert (HI : forall a, a `in` s_tq s -> gt a `in` s_tq (rsch gt gr s)).
  { intros a Ha. cbn [rsch s_tq]. apply in_amap_inv; [ exact Ht | ]. rewrite Ht. exact Ha. }
  assert (HIr : forall r, r `in` s_rq s -> gr r `in` s_rq (rsch gt gr s)).
  { intros r Ha. cbn [rsch s_rq]. apply in_amap_inv; [ exact Hr | ]. rewrite Hr. exact Ha. }
  exists st', sr'.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
  - intros a Ha. unfold st'. rewrite (memf _ _ Ha). reflexivity.
  - intros r Hr0. unfold sr'. rewrite (memf _ _ Hr0). reflexivity.
  - rewrite H3. cbn [rsch s_body]. unfold rxp, ren_typ. rewrite ap_typ_comp. apply ap_typ_ext.
    + intros a Ha. unfold tcomp. simpl. destruct (mem_cases a (s_tq s)) as [Hq|Hq].
      * unfold st'. rewrite (memt _ _ Hq). reflexivity.
      * assert (Hfa : gt a = a) by (apply Hft; unfold ftv_sch; apply AtomSetFacts.diff_iff; split; assumption).
        unfold st'. rewrite (memf _ _ Hq), Hfa. apply H1. intro Hin.
        apply (in_amap_inv gt _ a Ht) in Hin. rewrite Hfa in Hin. exact (Hq Hin).
    + intros r Hr0. unfold rcomp. simpl. destruct (mem_cases r (s_rq s)) as [Hq|Hq].
      * unfold sr'. rewrite (memt _ _ Hq). reflexivity.
      * assert (Hfr0 : gr r = r) by (apply Hfr; unfold frv_sch; apply AtomSetFacts.diff_iff; split; assumption).
        unfold sr'. rewrite (memf _ _ Hq), Hfr0. apply H2. intro Hin.
        apply (in_amap_inv gr _ r Hr) in Hin. rewrite Hfr0 in Hin. exact (Hq Hin).
  - intros a Ha. destruct (H4 _ (HI a Ha)) as [A B]. cbn [rsch s_sk] in A. rewrite Ht in A.
    unfold st'. rewrite (memt _ _ Ha). exact (conj A B).
  - intros r Hr0. destruct (H5 _ (HIr r Hr0)) as [A B]. cbn [rsch s_rk] in A. rewrite Hr in A.
    unfold sr'. rewrite (memt _ _ Hr0). exact (conj A B).
  - split.
    + intros a. unfold st'. destruct (AtomSetImpl.mem a (s_tq s)); [ exact (proj1 H6 _) | exact I ].
    + intros r. unfold sr'. destruct (AtomSetImpl.mem r (s_rq s)); [ exact (proj2 H6 _) | exact I ].
  - intros r Hr0. pose proof (Hrs (gr r) (HIr r Hr0)) as H. cbn [rsch s_rk] in H. rewrite Hr in H. exact H.
  - intros a Ha Hq R Heq. unfold st' in Heq. rewrite (memt _ _ Ha) in Heq.
    assert (Hq' : NQ (s_sk (rsch gt gr s) (gt a))) by (cbn [rsch s_sk]; rewrite Ht; exact Hq).
    exact (Hnn (gt a) (HI a Ha) Hq' R Heq).
  - intros a Ha Hq. unfold st'. rewrite (memt _ _ Ha).
    assert (Hq' : qprT (gt a) (s_body (rsch gt gr s))).
    { cbn [rsch s_body]. apply (proj2 (qpr_rxp gt gr _ (gt a) Ht)). rewrite Ht. exact Hq. }
    exact (Hpi (gt a) (HI a Ha) Hq').
Qed.

(* ---- schemes with the same instances ---- *)

Definition sch_alA (s s' : scheme) : Prop :=
  ftv_sch s [=] ftv_sch s' /\ frv_sch s [=] frv_sch s' /\ forall D T, instA D T s -> instA D T s'.

Lemma sch_alA_refl : forall s, sch_alA s s.
Proof. intros s. split; [ reflexivity | split; [ reflexivity | intros D T H; exact H ] ]. Qed.

Lemma instA_equiv : forall D T s s', sch_equiv s s' -> instA D T s -> instA D T s'.
Proof.
  intros D T s s' (Htq & Hrq & Hbody & Hsk & Hrk) (st & sr & H1 & H2 & H3 & H4 & H5 & H6 & Hrs & Hnn & Hpi).
  exists st, sr.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj H6 (conj _ (conj _ _)))))))).
  - intros a Ha. apply H1. intro Hin. apply Ha. apply Htq. exact Hin.
  - intros r Hr. apply H2. intro Hin. apply Hr. apply Hrq. exact Hin.
  - rewrite <- Hbody. exact H3.
  - intros a Ha. assert (Hs : a `in` s_tq s) by (apply Htq; exact Ha). rewrite <- (Hsk a Hs). exact (H4 a Hs).
  - intros r Hr. assert (Hs : r `in` s_rq s) by (apply Hrq; exact Hr). rewrite <- (Hrk r Hs). exact (H5 r Hs).
  - intros r Hr. assert (Hs : r `in` s_rq s) by (apply Hrq; exact Hr). rewrite <- (Hrk r Hs). exact (Hrs r Hs).
  - intros a Ha Hq R Heq. assert (Hs : a `in` s_tq s) by (apply Htq; exact Ha).
    rewrite <- (Hsk a Hs) in Hq. exact (Hnn a Hs Hq R Heq).
  - intros a Ha Hq. assert (Hs : a `in` s_tq s) by (apply Htq; exact Ha).
    rewrite <- Hbody in Hq. exact (Hpi a Hs Hq).
Qed.

Lemma sch_alA_equiv : forall s s', sch_equiv s s' -> sch_alA s s'.
Proof.
  intros s s' H. pose proof H as (Htq & Hrq & Hbody & _).
  refine (conj _ (conj _ (fun D T => instA_equiv D T s s' H))).
  - unfold ftv_sch. rewrite Hbody, Htq. reflexivity.
  - unfold frv_sch. rewrite Hbody, Hrq. reflexivity.
Qed.

Lemma sch_equiv_mono : forall s s', MonoSch s -> MonoSch s' -> s_body s = s_body s' -> sch_equiv s s'.
Proof.
  intros s s' (H1 & H2) (H3 & H4) Hb.
  refine (conj _ (conj _ (conj Hb (conj _ _)))).
  - rewrite H1, H3. reflexivity.
  - rewrite H2, H4. reflexivity.
  - intros a Ha. exfalso. apply H1 in Ha. revert Ha. fsetdec.
  - intros r Hr. exfalso. apply H2 in Hr. revert Hr. fsetdec.
Qed.

Lemma sch_alA_rsch : forall gt gr s, inv gt -> inv gr ->
  (forall a, a `in` ftv_sch s -> gt a = a) -> (forall r, r `in` frv_sch s -> gr r = r) ->
  sch_alA (rsch gt gr s) s.
Proof.
  intros gt gr s Ht Hr Hft Hfr. refine (conj _ (conj _ _)).
  - intro b. rewrite (ftv_sch_rsch gt gr s b Ht). exact (fix_in_iffA gt _ b Ht Hft).
  - intro b. rewrite (frv_sch_rsch gt gr s b Hr). exact (fix_in_iffA gr _ b Hr Hfr).
  - intros D T H. exact (instA_rsch_back gt gr D T s Ht Hr Hft Hfr H).
Qed.

Lemma sch_alA_rsch_mono : forall gt gr T, sch_alA (rsch gt gr (sch_mono T)) (sch_mono (rxp gt gr T)).
Proof.
  intros gt gr T. apply sch_alA_equiv. unfold sch_equiv, rsch, sch_mono. cbn [s_tq s_rq s_body s_sk s_rk].
  refine (conj _ (conj _ (conj eq_refl (conj _ _)))).
  - intro b. rewrite amap_in. split.
    + intros (a & Ha & _). exfalso. revert Ha. fsetdec.
    + intros Hb. exfalso. revert Hb. fsetdec.
  - intro b. rewrite amap_in. split.
    + intros (a & Ha & _). exfalso. revert Ha. fsetdec.
    + intros Hb. exfalso. revert Hb. fsetdec.
  - intros a Ha. exfalso. rewrite amap_in in Ha. destruct Ha as (x & Hx & _). revert Hx. fsetdec.
  - intros r Hr. exfalso. rewrite amap_in in Hr. destruct Hr as (x & Hx & _). revert Hx. fsetdec.
Qed.

(* ---- contexts of schemes with the same instances ---- *)

Definition ctx_alA (G G' : ctx) : Prop :=
  Forall2 (fun b b' => fst b = fst b' /\ sch_alA (snd b) (snd b')) G G'.

Lemma ctx_alA_dom : forall G G', ctx_alA G G' -> dom G [=] dom G'.
Proof.
  induction 1 as [|[x s] [y s'] G G' [Hk He] HF IH]; simpl in *.
  - reflexivity.
  - subst y. rewrite IH. reflexivity.
Qed.

Lemma ctx_alA_uniq : forall G G', ctx_alA G G' -> uniq G -> uniq G'.
Proof.
  induction 1 as [|[x s] [y s'] G G' [Hk He] HF IH]; intros Hu; auto.
  simpl in *. subst y. inversion Hu; subst.
  constructor; auto. rewrite <- (ctx_alA_dom _ _ HF). auto.
Qed.

Lemma ctx_alA_binds : forall G G' x s, ctx_alA G G' -> binds x s G ->
  exists s', binds x s' G' /\ sch_alA s s'.
Proof.
  induction 1 as [|[y sy] [z sz] G G' [Hk He] HF IH]; intros Hb.
  - inversion Hb.
  - simpl in *. subst z. apply binds_cons_1 in Hb. destruct Hb as [[Hx Hs]|Hb].
    + subst. exists sz. split; [ apply binds_cons_2; auto | auto ].
    + destruct (IH Hb) as [s' [Hb' Heq']]. exists s'. split; [ apply binds_cons_3; auto | auto ].
Qed.

Lemma ctx_alA_cons : forall x s s' G G', sch_alA s s' -> ctx_alA G G' -> ctx_alA ((x ~ s) ++ G) ((x ~ s') ++ G').
Proof. intros. constructor; simpl; auto. Qed.

Lemma ctx_alA_refl : forall G, ctx_alA G G.
Proof.
  induction G as [|[x s] G IH]; constructor.
  - split; [ reflexivity | apply sch_alA_refl ].
  - exact IH.
Qed.

Lemma ctx_alA_rctx : forall gt gr G, inv gt -> inv gr ->
  (forall a, a `in` ftv_ctx G -> gt a = a) -> (forall r, r `in` frv_ctx G -> gr r = r) ->
  ctx_alA (rctx gt gr G) G.
Proof.
  intros gt gr. induction G as [|[x s] G IH]; intros Ht Hr Hft Hfr; simpl; constructor.
  - split; [ reflexivity | ]. simpl. apply sch_alA_rsch; [ exact Ht | exact Hr | | ].
    + intros a Ha. apply Hft. simpl. apply AtomSetFacts.union_iff. left. exact Ha.
    + intros r Ha. apply Hfr. simpl. apply AtomSetFacts.union_iff. left. exact Ha.
  - apply IH; [ exact Ht | exact Hr | | ].
    + intros a Ha. apply Hft. simpl. apply AtomSetFacts.union_iff. right. exact Ha.
    + intros r Ha. apply Hfr. simpl. apply AtomSetFacts.union_iff. right. exact Ha.
Qed.

(* ---- schemes with the same instances, continued ---- *)

Lemma sch_alA_trans : forall s1 s2 s3, sch_alA s1 s2 -> sch_alA s2 s3 -> sch_alA s1 s3.
Proof.
  intros s1 s2 s3 (A1 & B1 & C1) (A2 & B2 & C2). refine (conj _ (conj _ _)).
  - rewrite A1. exact A2.
  - rewrite B1. exact B2.
  - intros D T H. exact (C2 D T (C1 D T H)).
Qed.

Lemma rsch_invol_equiv : forall gt gr s, inv gt -> inv gr -> sch_equiv (rsch gt gr (rsch gt gr s)) s.
Proof.
  intros gt gr s Ht Hr. unfold sch_equiv, rsch. cbn [s_tq s_rq s_body s_sk s_rk].
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - intro b. rewrite (in_amap_inv gt _ b Ht), (in_amap_inv gt _ (gt b) Ht), Ht. tauto.
  - intro b. rewrite (in_amap_inv gr _ b Hr), (in_amap_inv gr _ (gr b) Hr), Hr. tauto.
  - exact (rxp_invol gt gr _ Ht Hr).
  - intros a _. rewrite Ht. reflexivity.
  - intros r _. rewrite Hr. reflexivity.
Qed.

(* A scheme whose free atoms the renaming fixes has the same instances as its renaming. *)
Lemma sch_alA_rsch_sym : forall gt gr s, inv gt -> inv gr ->
  (forall a, a `in` ftv_sch s -> gt a = a) -> (forall r, r `in` frv_sch s -> gr r = r) ->
  sch_alA s (rsch gt gr s).
Proof.
  intros gt gr s Ht Hr Hft Hfr.
  destruct (sch_alA_rsch gt gr s Ht Hr Hft Hfr) as (A & B & _).
  refine (conj (symmetry A) (conj (symmetry B) _)).
  intros D T H.
  assert (Hq : sch_equiv s (rsch gt gr (rsch gt gr s)))
    by exact (sch_equiv_sym _ _ (rsch_invol_equiv gt gr s Ht Hr)).
  apply (instA_rsch_back gt gr D T (rsch gt gr s) Ht Hr).
  - intros a Ha. apply Hft. apply A. exact Ha.
  - intros r Hr0. apply Hfr. apply B. exact Hr0.
  - exact (instA_equiv D T s _ Hq H).
Qed.

(* ---- the free atoms of alpha-variant contexts ---- *)

Lemma ctx_alA_ftv : forall G G', ctx_alA G G' -> ftv_ctx G [=] ftv_ctx G'.
Proof.
  induction 1 as [|[x s] [y s'] G G' [Hk (Hf & _)] HF IH]; simpl in *.
  - reflexivity.
  - rewrite Hf, IH. reflexivity.
Qed.

Lemma ctx_alA_frv : forall G G', ctx_alA G G' -> frv_ctx G [=] frv_ctx G'.
Proof.
  induction 1 as [|[x s] [y s'] G G' [Hk (_ & Hf & _)] HF IH]; simpl in *.
  - reflexivity.
  - rewrite Hf, IH. reflexivity.
Qed.

(* ---- the environment and the scheme of a generalizing [let] ---- *)

Lemma mem_congr : forall (a b : atom) (S S' : atoms), (a `in` S <-> b `in` S') ->
  AtomSetImpl.mem a S = AtomSetImpl.mem b S'.
Proof.
  intros a b S S' H. destruct (AtomSetImpl.mem a S) eqn:E1, (AtomSetImpl.mem b S') eqn:E2; try reflexivity; exfalso.
  - apply AtomSetFacts.mem_iff in E1. apply AtomSetFacts.not_mem_iff in E2. exact (E2 (proj1 H E1)).
  - apply AtomSetFacts.mem_iff in E2. apply AtomSetFacts.not_mem_iff in E1. exact (E1 (proj2 H E2)).
Qed.

Lemma LVt_ctx_eq : forall G G' Tm T, ftv_ctx G [=] ftv_ctx G' -> LVt G Tm T [=] LVt G' Tm T.
Proof.
  intros G G' Tm T H a. unfold LVt. rewrite !AtomSetFacts.diff_iff, !ftv_pin_ctx, !AtomSetFacts.union_iff, (H a). tauto.
Qed.

Lemma LVr_ctx_eq : forall G G' Tm T, frv_ctx G [=] frv_ctx G' -> LVr G Tm T [=] LVr G' Tm T.
Proof.
  intros G G' Tm T H a. unfold LVr. rewrite !AtomSetFacts.diff_iff, !frv_pin_ctx, !AtomSetFacts.union_iff, (H a). tauto.
Qed.

Lemma LEnv_ctx_eq : forall D G G' Tm T k rk, ftv_ctx G [=] ftv_ctx G' -> frv_ctx G [=] frv_ctx G' ->
  denv_eq (LEnv D G Tm T k rk) (LEnv D G' Tm T k rk).
Proof.
  intros D G G' Tm T k rk Hf Hr. split; intro a; unfold LEnv, ext, extr; cbn [dsort drk].
  - rewrite (mem_congr a a _ _ (LVt_ctx_eq G G' Tm T Hf a)). reflexivity.
  - rewrite (mem_congr a a _ _ (LVr_ctx_eq G G' Tm T Hr a)). reflexivity.
Qed.

Lemma LEnv_k : forall D G Tm T k k' rk rk', (forall a, a `in` LVt G Tm T -> k a = k' a) ->
  (forall r, r `in` LVr G Tm T -> rk r = rk' r) -> denv_eq (LEnv D G Tm T k rk) (LEnv D G Tm T k' rk').
Proof.
  intros D G Tm T k k' rk rk' Hk Hr. split; intro a; unfold LEnv, ext, extr; cbn [dsort drk].
  - destruct (AtomSetImpl.mem a (LVt G Tm T)) eqn:E; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in E. exact (Hk a E).
  - destruct (AtomSetImpl.mem a (LVr G Tm T)) eqn:E; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in E. exact (Hr a E).
Qed.

Lemma LEnv_mono : forall D D' G Tm T k rk, env_mono D D' -> env_mono (LEnv D G Tm T k rk) (LEnv D' G Tm T k rk).
Proof.
  intros D D' G Tm T k rk [H1 H2]. split; intro a; unfold LEnv, ext, extr; cbn [dsort drk].
  - destruct (AtomSetImpl.mem a (LVt G Tm T)); [ left; reflexivity | exact (H1 a) ].
  - destruct (AtomSetImpl.mem a (LVr G Tm T)); [ left; reflexivity | exact (H2 a) ].
Qed.

Lemma LVt_rctx : forall gt gr G Tm T a, inv gt ->
  a `in` LVt (rctx gt gr G) (rxp gt gr Tm) (rxp gt gr T) <-> gt a `in` LVt G Tm T.
Proof.
  intros gt gr G Tm T a Ht. unfold LVt. rewrite !AtomSetFacts.diff_iff, !ftv_pin_ctx, !AtomSetFacts.union_iff,
    (in_ftv_rxp gt gr T a Ht), (in_ftv_rxp gt gr Tm a Ht), (ftv_ctx_rctx gt gr G a Ht). tauto.
Qed.

Lemma LVr_rctx : forall gt gr G Tm T a, inv gr ->
  a `in` LVr (rctx gt gr G) (rxp gt gr Tm) (rxp gt gr T) <-> gr a `in` LVr G Tm T.
Proof.
  intros gt gr G Tm T a Hr. unfold LVr. rewrite !AtomSetFacts.diff_iff, !frv_pin_ctx, !AtomSetFacts.union_iff,
    (in_frv_rxp gt gr T a Hr), (in_frv_rxp gt gr Tm a Hr), (frv_ctx_rctx gt gr G a Hr). tauto.
Qed.

Lemma LEnv_dperm : forall gt gr D D' G Tm T k rk, inv gt -> inv gr -> denv_eq (dperm gt gr D) D' ->
  denv_eq (dperm gt gr (LEnv D G Tm T k rk))
          (LEnv D' (rctx gt gr G) (rxp gt gr Tm) (rxp gt gr T) (fun a => k (gt a)) (fun r => rk (gr r))).
Proof.
  intros gt gr D D' G Tm T k rk Ht Hr [H1 H2]. split; intro a; unfold dperm, LEnv, ext, extr; cbn [dsort drk].
  - rewrite (mem_congr a (gt a) _ _ (LVt_rctx gt gr G Tm T a Ht)).
    destruct (AtomSetImpl.mem (gt a) (LVt G Tm T)); [ reflexivity | exact (H1 a) ].
  - rewrite (mem_congr a (gr a) _ _ (LVr_rctx gt gr G Tm T a Hr)).
    destruct (AtomSetImpl.mem (gr a) (LVr G Tm T)); [ reflexivity | exact (H2 a) ].
Qed.

Lemma gen_rsch_equiv : forall gt gr Tm G T k rk, inv gt -> inv gr ->
  sch_equiv (rsch gt gr (gen (pin_ctx Tm G) T k rk))
            (gen (pin_ctx (rxp gt gr Tm) (rctx gt gr G)) (rxp gt gr T) (fun a => k (gt a)) (fun r => rk (gr r))).
Proof.
  intros gt gr Tm G T k rk Ht Hr. unfold sch_equiv, rsch, gen. cbn [s_tq s_rq s_body s_sk s_rk].
  refine (conj _ (conj _ (conj eq_refl (conj _ _)))).
  - intro b. rewrite (in_amap_inv gt _ b Ht). pose proof (LVt_rctx gt gr G Tm T b Ht) as H. unfold LVt in H.
    symmetry. exact H.
  - intro b. rewrite (in_amap_inv gr _ b Hr). pose proof (LVr_rctx gt gr G Tm T b Hr) as H. unfold LVr in H.
    symmetry. exact H.
  - intros a _. reflexivity.
  - intros r _. reflexivity.
Qed.

Lemma gen_ctx_equiv : forall G G' Tm T k rk, ftv_ctx G [=] ftv_ctx G' -> frv_ctx G [=] frv_ctx G' ->
  sch_equiv (gen (pin_ctx Tm G) T k rk) (gen (pin_ctx Tm G') T k rk).
Proof.
  intros G G' Tm T k rk Hf Hr. unfold sch_equiv, gen. cbn [s_tq s_rq s_body s_sk s_rk].
  refine (conj _ (conj _ (conj eq_refl (conj _ _)))).
  - exact (LVt_ctx_eq G G' Tm T Hf).
  - exact (LVr_ctx_eq G G' Tm T Hr).
  - intros a _. reflexivity.
  - intros r _. reflexivity.
Qed.
