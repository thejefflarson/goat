(* Completeness of algorithm W, stage 7.9e: runs of fresh atoms, and the payload
   of a tag (docs/archive/phase7-proof-plan.md).

   [con] and [match] unify a premise's type with a template over as many
   fresh atoms as the group has parameters.  [supds] sets those atoms to the
   derivation's types and [Lx] adds them to a live set; [QS_fresh_list] is
   [QS_fresh] along the run, and [QS_unify_fresh_list] is [QS_unify_fresh]
   against a template over the run.  The remaining lemmas say that a tag's
   payload is in the fragment, present, and live when the group's spine is.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Inference.Held.Discharge.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.Held.Instance.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Inference.Elaboration.Close.
Require Import Goat.Soundness.Meta.
Require Import Goat.Inference.Elaboration.Coerce.
Require Import Goat.Completeness.Conversion.Discharge.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordFree.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.LiveRecordFree.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.ContextW.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.RecordFreeCore.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Fragment.CasesSequence.
Require Import Goat.Completeness.Fragment.RecordLiteral.
Require Import Goat.Calculus.TagGroups.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- a run of fresh atoms ---- *)

Fixpoint supds (Sg : sub) (n : nat) (Us : list typ) {struct Us} : sub :=
  match Us with
  | nil => Sg
  | U :: Us' => supds (supd Sg (ea n) U) (Datatypes.S n) Us'
  end.

Fixpoint Lx (n : nat) (Us : list typ) (L : atoms) {struct Us} : atoms :=
  match Us with
  | nil => L
  | _ :: Us' => Lx (Datatypes.S n) Us' (L `union` {{ ea n }})
  end.

Lemma Lx_sub : forall Us n L, L [<=] Lx n Us L.
Proof.
  induction Us as [|U Us IH]; intros n L; simpl; [ fsetdec | ].
  intros y Hy. apply IH. apply AtomSetFacts.union_iff. left. exact Hy.
Qed.

Lemma ftv_spine_fresh : forall Us n L, ftv_typ (spine (fresh_tys n (length Us))) [<=] Lx n Us L.
Proof.
  induction Us as [|U Us IH]; intros n L; simpl; [ fsetdec | ].
  intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
  - apply AtomSetFacts.singleton_iff in Hy. subst y. apply Lx_sub. apply in_fresh.
  - exact (IH (Datatypes.S n) (L `union` {{ ea n }}) y Hy).
Qed.

Lemma frv_spine_fresh : forall k n, frv_typ (spine (fresh_tys n k)) [<=] {}.
Proof.
  induction k as [|k IH]; intros n; simpl; [ fsetdec | ].
  intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ revert Hy; fsetdec | exact (IH _ y Hy) ].
Qed.

Lemma pf_spine_fresh : forall k n, pf (spine (fresh_tys n k)).
Proof. induction k as [|k IH]; intros n; simpl; [ exact I | exact (conj I (IH _)) ]. Qed.

Lemma ps_spine_fresh : forall Sg k n, ps Sg (spine (fresh_tys n k)).
Proof. intros Sg k. induction k as [|k IH]; intros n; simpl; [ exact I | exact (conj I (IH _)) ]. Qed.

Lemma LOld_Lx : forall Us n L, LOld n L -> LOld (n + length Us) (Lx n Us L).
Proof.
  induction Us as [|U Us IH]; intros n L Ho; simpl.
  - rewrite Nat.add_0_r. exact Ho.
  - replace (n + Datatypes.S (length Us)) with (Datatypes.S n + length Us) by lia.
    exact (IH (Datatypes.S n) _ (LOld_fresh n L Ho)).
Qed.

Lemma LEv_Lx : forall Us n L, LEv L -> LEv (Lx n Us L).
Proof.
  induction Us as [|U Us IH]; intros n L H; simpl; [ exact H | exact (IH _ _ (LEv_fresh n L H)) ].
Qed.

Lemma QS_fresh_list : forall Dd Gd LR D G Us n L Sg,
  QS Dd Gd L LR D n Sg G -> Forall PQ Us ->
  QS Dd Gd (Lx n Us L) LR D (n + length Us) (supds Sg n Us) G.
Proof.
  intros Dd Gd LR D G Us. induction Us as [|U Us IH]; intros n L Sg HQ HF.
  - simpl. rewrite Nat.add_0_r. exact HQ.
  - inversion HF as [|U' Us' HU HF']; subst.
    pose proof HQ as (Hd & Hrow & _).
    pose proof (QS_fresh Dd Gd L LR D D n Sg G k_Any U HQ (DOk_mono D n (Datatypes.S n) Hd (Nat.le_succ_diag_r n)) Hrow
                  (DOk_ea D n n Hd (le_n n)) (fun _ _ => eq_refl) (fun _ => eq_refl) (sat_any _ _) HU) as HQ1.
    pose proof (IH (Datatypes.S n) _ _ HQ1 HF') as H2.
    simpl. replace (n + Datatypes.S (length Us)) with (Datatypes.S n + length Us) by lia. exact H2.
Qed.

Lemma SemW_unfresh_list : forall Us LR Dd n L Sg s D' n' S2, LOld n L ->
  SemW evA evA (Lx n Us L) LR Dd (supds Sg n Us) (n + length Us) s D' n' S2 ->
  SemW evA evA L LR Dd Sg n s D' n' S2.
Proof.
  induction Us as [|U Us IH]; intros LR Dd n L Sg s D' n' S2 Ho H.
  - simpl in H. rewrite Nat.add_0_r in H. exact H.
  - simpl in H. replace (n + Datatypes.S (length Us)) with (Datatypes.S n + length Us) in H by lia.
    apply (SemW_unfresh evA evA L LR Dd Sg n U s D' n' S2 Ho).
    exact (IH LR Dd (Datatypes.S n) _ _ s D' n' S2 (LOld_fresh n L Ho) H).
Qed.

Lemma supds_below : forall Us m n Sg, n < m -> sT (supds Sg m Us) (ea n) = sT Sg (ea n).
Proof.
  induction Us as [|U Us IH]; intros m n Sg Hlt; simpl; [ reflexivity | ].
  rewrite (IH (Datatypes.S m) n _ ltac:(lia)). apply supd_other. intro E. apply ea_inj in E. lia.
Qed.

Lemma supds_fresh_tys : forall Us n Sg, map (apT (supds Sg n Us)) (fresh_tys n (length Us)) = Us.
Proof.
  induction Us as [|U Us IH]; intros n Sg; simpl; [ reflexivity | ].
  f_equal.
  - rewrite apT_Var. rewrite (supds_below Us (Datatypes.S n) n _ ltac:(lia)). apply supd_same.
  - exact (IH (Datatypes.S n) _).
Qed.

Lemma apT_supds : forall Us n L Sg V, LOld n L -> ftv_typ V [<=] L -> apT (supds Sg n Us) V = apT Sg V.
Proof.
  induction Us as [|U Us IH]; intros n L Sg V Ho Hv; simpl; [ reflexivity | ].
  rewrite (IH (Datatypes.S n) (L `union` {{ ea n }}) _ V (LOld_fresh n L Ho)
             (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl (Hv y Hy)))).
  exact (apT_fresh Sg n U L V Ho Hv).
Qed.

Lemma ps_supds : forall Us n L Sg V, LOld n L -> pf V -> ftv_typ V [<=] L -> ps Sg V -> ps (supds Sg n Us) V.
Proof.
  induction Us as [|U Us IH]; intros n L Sg V Ho Hp Hv Hs; simpl; [ exact Hs | ].
  exact (IH (Datatypes.S n) (L `union` {{ ea n }}) _ V (LOld_fresh n L Ho) Hp
           (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl (Hv y Hy)))
           (ps_fresh Sg n U L V Ho Hp Hv Hs)).
Qed.

(* The unifier against a template over a run of fresh atoms standing for the
   derivation's types [Us]. *)
Lemma QS_unify_fresh_list : forall Dd Gd L LR D n Sx G Us X1 X2,
  QS Dd Gd L LR D n Sx G -> Forall PQ Us ->
  pf X1 -> pf X2 -> ftv_typ X1 [<=] L -> frv_typ X1 [<=] LR ->
  ftv_typ X2 [<=] Lx n Us L -> frv_typ X2 [<=] LR ->
  ps Sx X1 -> ps (supds Sx n Us) X2 -> teq (apT Sx X1) (apT (supds Sx n Us) X2) -> nv_no_presence_unifier X1 -> nv_no_presence_unifier X2 ->
  exists s D3 n3 S3,
    Stable (fun f => unify_coD f D X1 X2 (n + length Us) = Some (s, D3, nil, n3)) /\
    SemW evA evA L LR Dd Sx n s D3 n3 S3 /\
    SemW evA evA (Lx n Us L) LR Dd (supds Sx n Us) (n + length Us) s D3 n3 S3 /\ NvS s.
Proof.
  intros Dd Gd L LR D n Sx G Us X1 X2 HQ HF P1 P2 A1 B1 A2 B2 S1 S2 Heq N1 N2.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & _).
  pose proof (QS_fresh_list Dd Gd LR D G Us n L Sx HQ HF) as HQ1.
  pose proof HQ1 as (_ & _ & _ & _ & _ & _ & HLv1 & _).
  destruct (unify_stepQ Dd D (supds Sx n Us) (Lx n Us L) LR X1 X2 (n + length Us)
              (DOk_mono D n _ Hd (Nat.le_add_r n _)) Hrow (LOld_Lx Us n L Hlo)
              (LOld_mono n _ LR (Nat.le_add_r n _) Hlro) (LEv_Lx Us n L HLE) HRE HLv1 P1 P2
              (fun y Hy => Lx_sub Us n L y (A1 y Hy)) B1 A2 B2
              (ps_supds Us n L Sx X1 Hlo P1 A1 S1) S2
              (eq_ind_r (fun Z => teq Z _) Heq (apT_supds Us n L Sx X1 Hlo A1)) N1 N2)
    as (s & D3 & n3 & S3 & St & Sem & HN).
  exists s, D3, n3, S3. exact (conj St (conj (SemW_unfresh_list Us LR Dd n L Sx s D3 n3 S3 Hlo Sem) (conj Sem HN))).
Qed.

(* ---- the payload of a tag ---- *)

Lemma nth_P : forall (P : typ -> Prop) Ts i, Forall P Ts -> P typ_Unit -> P (nth i Ts typ_Unit).
Proof.
  intros P Ts. induction Ts as [|T Ts IH]; intros i HF Hu; [ destruct i; exact Hu | ].
  inversion HF as [|T' Ts' HT HF']; subst. destruct i as [|i]; [ exact HT | exact (IH i HF' Hu) ].
Qed.

Lemma ftv_nth_spine : forall Ts i, ftv_typ (nth i Ts typ_Unit) [<=] ftv_typ (spine Ts).
Proof.
  induction Ts as [|T Ts IH]; intros i; simpl; [ destruct i; simpl; fsetdec | ].
  destruct i as [|i]; [ fsetdec | ]. specialize (IH i). fsetdec.
Qed.

Lemma frv_nth_spine : forall Ts i, frv_typ (nth i Ts typ_Unit) [<=] frv_typ (spine Ts).
Proof.
  induction Ts as [|T Ts IH]; intros i; simpl; [ destruct i; simpl; fsetdec | ].
  destruct i as [|i]; [ fsetdec | ]. specialize (IH i). fsetdec.
Qed.

Lemma slot_ty_cases : forall w Ts c, slot_ty w Ts c = typ_Grp w (spine Ts) \/
  slot_ty w Ts c = typ_Int \/ slot_ty w Ts c = typ_Float \/ slot_ty w Ts c = typ_Bool \/
  slot_ty w Ts c = typ_Unit \/ slot_ty w Ts c = typ_String \/ slot_ty w Ts c = nth (c - 6) Ts typ_Unit.
Proof.
  intros w Ts c. unfold slot_ty. destruct c as [|[|[|[|[|[|c]]]]]]; auto 10.
Qed.

Lemma ftv_slots_row : forall w Ts cs i, ftv_row (slots_row w Ts i cs) [<=] ftv_typ (spine Ts).
Proof.
  intros w Ts cs. induction cs as [|c cs IH]; intros i; simpl; [ fsetdec | ].
  specialize (IH (Datatypes.S i)). assert (Hs : ftv_typ (slot_ty w Ts c) [<=] ftv_typ (spine Ts)).
  { destruct (slot_ty_cases w Ts c) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E; simpl; try fsetdec.
    exact (ftv_nth_spine Ts (c - 6)). }
  fsetdec.
Qed.

Lemma frv_slots_row : forall w Ts cs i, frv_row (slots_row w Ts i cs) [<=] frv_typ (spine Ts).
Proof.
  intros w Ts cs. induction cs as [|c cs IH]; intros i; simpl; [ fsetdec | ].
  specialize (IH (Datatypes.S i)). assert (Hs : frv_typ (slot_ty w Ts c) [<=] frv_typ (spine Ts)).
  { destruct (slot_ty_cases w Ts c) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E; simpl; try fsetdec.
    exact (frv_nth_spine Ts (c - 6)). }
  fsetdec.
Qed.

Lemma ftv_tag_payload : forall w Ts tg, ftv_typ (tag_payload w Ts tg) [<=] ftv_typ (spine Ts).
Proof.
  intros w Ts tg. unfold tag_payload. destruct (nth_error (gtags w) tg) as [cs|]; [ | simpl; fsetdec ].
  unfold payload_ty. destruct cs as [|c cs]; [ simpl; fsetdec | ]. exact (ftv_slots_row w Ts (c :: cs) 0).
Qed.

Lemma frv_tag_payload : forall w Ts tg, frv_typ (tag_payload w Ts tg) [<=] frv_typ (spine Ts).
Proof.
  intros w Ts tg. unfold tag_payload. destruct (nth_error (gtags w) tg) as [cs|]; [ | simpl; fsetdec ].
  unfold payload_ty. destruct cs as [|c cs]; [ simpl; fsetdec | ]. exact (frv_slots_row w Ts (c :: cs) 0).
Qed.

Lemma pf_spine : forall Ts, Forall pf Ts -> pf (spine Ts).
Proof.
  induction Ts as [|T Ts IH]; intros HF; simpl; [ exact I | ].
  inversion HF as [|T' Ts' HT HF']; subst. exact (conj HT (IH HF')).
Qed.

Lemma ps_spine : forall Sg Ts, Forall (fun T => ps Sg T) Ts -> ps Sg (spine Ts).
Proof.
  intros Sg. induction Ts as [|T Ts IH]; intros HF; simpl; [ exact I | ].
  inversion HF as [|T' Ts' HT HF']; subst. exact (conj HT (IH HF')).
Qed.

Lemma pf_slots_row : forall w Ts cs i, Forall pf Ts -> spn w 0 (spine Ts) -> prf (slots_row w Ts i cs).
Proof.
  intros w Ts cs. induction cs as [|c cs IH]; intros i HF Hspn; simpl; [ exact I | ].
  refine (conj _ (IH _ HF Hspn)).
  destruct (slot_ty_cases w Ts c) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E; simpl; try exact I.
  - exact (conj (pf_spine Ts HF) Hspn).
  - exact (nth_P pf Ts (c - 6) HF I).
Qed.

Lemma pf_tag_payload : forall w Ts tg, Forall pf Ts -> spn w 0 (spine Ts) -> pf (tag_payload w Ts tg).
Proof.
  intros w Ts tg HF Hspn. unfold tag_payload. destruct (nth_error (gtags w) tg) as [cs|]; [ | exact I ].
  unfold payload_ty. destruct cs as [|c cs]; [ exact I | ]. simpl. exact (pf_slots_row w Ts (c :: cs) 0 HF Hspn).
Qed.

Lemma ps_slots_row : forall Sg w Ts cs i, Forall (fun T => ps Sg T) Ts -> psr Sg (slots_row w Ts i cs).
Proof.
  intros Sg w Ts cs. induction cs as [|c cs IH]; intros i HF; simpl; [ exact I | ].
  refine (conj _ (IH _ HF)).
  destruct (slot_ty_cases w Ts c) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E; simpl; try exact I.
  - exact (ps_spine Sg Ts HF).
  - exact (nth_P (fun T => ps Sg T) Ts (c - 6) HF I).
Qed.

Lemma ps_tag_payload : forall Sg w Ts tg, Forall (fun T => ps Sg T) Ts -> ps Sg (tag_payload w Ts tg).
Proof.
  intros Sg w Ts tg HF. unfold tag_payload. destruct (nth_error (gtags w) tg) as [cs|]; [ | exact I ].
  unfold payload_ty. destruct cs as [|c cs]; [ exact I | ]. simpl. exact (ps_slots_row Sg w Ts (c :: cs) 0 HF).
Qed.

(* The parameters of a group in the fragment spell its spine however many types stand for them. *)
Lemma spn_len : forall w Ts Ts' j, length Ts = length Ts' -> spn w j (spine Ts) -> spn w j (spine Ts').
Proof.
  intros w Ts. induction Ts as [|T Ts IH]; intros Ts' j Hl Hs; destruct Ts' as [|T' Ts']; simpl in Hl |- *;
    try discriminate Hl; try exact I.
  destruct Hs as [H1 H2]. exact (conj H1 (IH Ts' (Datatypes.S j) (Nat.succ_inj _ _ Hl) H2)).
Qed.

Lemma PQ_spine_ev : forall Ts, EvT (spine Ts) -> pf (spine Ts) -> Forall PQ Ts.
Proof.
  induction Ts as [|T Ts IH]; intros (Hv & Hr) Hp; constructor.
  - split.
    + split; [ intros y Hy; apply Hv; simpl; fsetdec | intros y Hy; apply Hr; simpl; fsetdec ].
    + exact (proj1 Hp).
  - apply IH.
    + split; [ intros y Hy; apply Hv; simpl; fsetdec | intros y Hy; apply Hr; simpl; fsetdec ].
    + exact (proj2 Hp).
Qed.

Lemma PQ_spine : forall w Ts, PQ (typ_Grp w (spine Ts)) -> Forall PQ Ts.
Proof. intros w Ts [Hv (Hp & _)]. exact (PQ_spine_ev Ts Hv Hp). Qed.

(* ---- the payload of a tag has no presence variable ---- *)

Lemma nv_spine : forall Ts, Forall nv_no_presence_unifier Ts -> nv_no_presence_unifier (spine Ts).
Proof.
  induction Ts as [|T Ts IH]; intros HF; simpl; [ exact I | ].
  inversion HF as [|T' Ts' HT HF']; subst. exact (conj HT (IH HF')).
Qed.

Lemma nv_slots_row : forall w Ts cs i, Forall nv_no_presence_unifier Ts -> nvr (slots_row w Ts i cs).
Proof.
  intros w Ts cs. induction cs as [|c cs IH]; intros i HF; simpl; [ exact I | ].
  refine (conj _ (IH _ HF)).
  destruct (slot_ty_cases w Ts c) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E; simpl; try exact I.
  - exact (nv_spine Ts HF).
  - exact (nth_P nv_no_presence_unifier Ts (c - 6) HF I).
Qed.

Lemma nv_tag_payload : forall w Ts tg, Forall nv_no_presence_unifier Ts -> nv_no_presence_unifier (tag_payload w Ts tg).
Proof.
  intros w Ts tg HF. unfold tag_payload. destruct (nth_error (gtags w) tg) as [cs|]; [ | exact I ].
  unfold payload_ty. destruct cs as [|c cs]; [ exact I | ]. simpl. exact (nv_slots_row w Ts (c :: cs) 0 HF).
Qed.
