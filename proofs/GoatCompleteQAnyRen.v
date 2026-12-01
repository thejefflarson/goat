(* Completeness of algorithm W, stage 7.9j: renaming a derivation over rows,
   tags and [match] (docs/design/phase7-proof-plan.md).

   [atyping] is the fragment of [typing] that [qtyping] (GoatCompleteQTyping.v)
   covers, minus the premises that fix which atoms a derivation names: it asks
   its invented types to be [pf] (no recursive type, no absent entry) and says
   nothing of their atoms, which [qtyping]'s [PQ] asks to be even.  Its
   contexts bind monotypes.  A [let] reads its bound variable at the binding's
   own type, so it covers a [T_LetMono] at a value as well as at a non-value.

   [atyping_ren_mut] renames a derivation along an involution of atoms, type
   variables and row variables alike, and moves it to a pointwise equal kinding
   environment.  GoatCompleteQAny.v uses it to bring every invented type to
   even atoms.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatTags.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteNf.
Require Import Goat.GoatCompleteFresh.
Require Import Goat.GoatCompletePoly.
Require Import Goat.GoatCompleteQTyping.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the class ---- *)

Inductive atyping : denv -> list (atom * typ) -> exp -> typ -> Prop :=
  | AT_Nc : forall D G e T, anc D G e T -> atyping D G e T
  | AT_Conv : forall D G e T T', atyping D G e T -> teq T T' -> atyping D G e T'
with anc : denv -> list (atom * typ) -> exp -> typ -> Prop :=
  | AT_Var : forall D G x T, uniq G -> binds x T G -> anc D G (e_fvar_f x) T
  | AT_Num : forall D G n T, uniq G -> sat D k_Literal T -> pf T -> anc D G (e_num n) T
  | AT_Dec : forall D G d, uniq G -> anc D G (e_dec d) typ_Float
  | AT_True : forall D G, uniq G -> anc D G e_true typ_Bool
  | AT_False : forall D G, uniq G -> anc D G e_false typ_Bool
  | AT_Unit : forall D G, uniq G -> anc D G e_unit typ_Unit
  | AT_Str : forall D G q, uniq G -> anc D G (e_str q) typ_String
  | AT_Abs : forall D G e T1 T2, pf T1 ->
      (forall x, x `notin` dom G `union` fv_exp e ->
         atyping D ((x, T1) :: G) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
      anc D G (e_abs e) (typ_Arrow T1 T2)
  | AT_App : forall D G e1 e2 T1 T2, pf T2 ->
      atyping D G e1 (typ_Arrow T1 T2) -> atyping D G e2 T1 -> anc D G (e_app e1 e2) T2
  | AT_If : forall D G e1 e2 e3 T,
      atyping D G e1 typ_Bool -> atyping D G e2 T -> atyping D G e3 T -> anc D G (e_ite e1 e2 e3) T
  | AT_ToFloat : forall D G e A, sat D k_Literal A -> pf A ->
      atyping D G e A -> anc D G (e_tofloat e) typ_Float
  | AT_Bin : forall D G e1 o e2 A B R, bin_sig D o A B R -> pf A -> NoRecordArith o A ->
      atyping D G e1 A -> atyping D G e2 B -> anc D G (e_bin e1 o e2) R
  | AT_Let : forall D G e1 e2 T1 T2, (is_gen_value e1 = true -> pf T1) ->
      atyping D G e1 T1 ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         atyping D ((x, T1) :: G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      anc D G (e_let e1 e2) T2
  | AT_Proj : forall D G e l T R, pf T -> prf R ->
      atyping D G e (typ_Record (row_Ext l T R)) -> anc D G (e_proj e l) T
  | AT_Restrict : forall D G e l T R, pf T -> prf R -> rlacksD D l R = true ->
      atyping D G e (typ_Record (row_Ext l T R)) -> anc D G (e_restrict e l) (typ_Record R)
  | AT_Rec : forall D G fs R, no_meth fs = true -> aftyping D G fs R -> anc D G (e_rec fs) (typ_Record R)
  | AT_Con : forall D G w tg e Ts, tg < length (gtags w) -> length Ts = nparams w ->
      pf (typ_Grp w (spine Ts)) -> atyping D G e (tag_payload w Ts tg) ->
      anc D G (e_con w tg e) (typ_Grp w (spine Ts))
  | AT_Match : forall D G w Ts e ars T, length Ts = nparams w -> pf (typ_Grp w (spine Ts)) -> pf T ->
      arms_wf w ars -> atyping D G e (typ_Grp w (spine Ts)) -> aarms D G w Ts T ars ->
      anc D G (e_match w e ars) T
with aftyping : denv -> list (atom * typ) -> fields -> row -> Prop :=
  | AF_nil : forall D G, uniq G -> aftyping D G fs_nil row_Empty
  | AF_cons : forall D G l e T fs R,
      atyping D G e T -> aftyping D G fs R -> aftyping D G (fs_cons l e fs) (row_Ext l T R)
with aarms : denv -> list (atom * typ) -> gdecl -> list typ -> typ -> arms -> Prop :=
  | AA_nil : forall D G w Ts T, aarms D G w Ts T arms_nil
  | AA_else : forall D G w Ts T e, atyping D G e T -> aarms D G w Ts T (arms_else e)
  | AA_cons : forall D G w Ts T tg e rest,
      (forall x, x `notin` dom G `union` fv_exp e ->
         atyping D ((x, tag_payload w Ts tg) :: G) (open_exp_wrt_exp e (e_fvar_f x)) T) ->
      aarms D G w Ts T rest -> aarms D G w Ts T (arms_cons tg e rest).

Scheme atyping_ind' := Induction for atyping Sort Prop
  with anc_ind' := Induction for anc Sort Prop
  with aftyping_ind' := Induction for aftyping Sort Prop
  with aarms_ind' := Induction for aarms Sort Prop.
Combined Scheme atyping_mutind from atyping_ind', anc_ind', aftyping_ind', aarms_ind'.

(* ---- renaming of types and rows along an involution ---- *)

Definition rx (g : atom -> atom) (T : typ) : typ := ren_typ g g T.
Definition rxr (g : atom -> atom) (R : row) : row := ren_row g g R.

Lemma rx_invol_mut : forall g, inv g ->
  (forall T, rx g (rx g T) = T) /\ (forall R, rxr g (rxr g R) = R).
Proof.
  intros g Hg. unfold rx, rxr, ren_typ, ren_row, rt, rr.
  apply typ_row_mutind; intros; simpl; try reflexivity; try (rewrite ?H, ?H0, ?H1; reflexivity).
  - rewrite Hg. reflexivity.
  - rewrite Hg. reflexivity.
Qed.

Lemma rx_invol : forall g T, inv g -> rx g (rx g T) = T.
Proof. intros g T Hg. exact (proj1 (rx_invol_mut g Hg) T). Qed.

Lemma rx_fix : forall g T, (forall a, a `in` ats T -> g a = a) -> rx g T = T.
Proof.
  intros g T H. unfold rx, ren_typ. rewrite <- (ap_typ_id T) at 2.
  apply ap_typ_ext.
  - intros a Ha. unfold rt, idt. rewrite (H a); [ reflexivity | unfold ats; fsetdec ].
  - intros r Hr. unfold rr, idr. rewrite (H r); [ reflexivity | unfold ats; fsetdec ].
Qed.

Lemma in_ftv_rx : forall g T a, inv g -> a `in` ftv_typ (rx g T) <-> g a `in` ftv_typ T.
Proof.
  intros g T a Hg. exact (proj1 (Ftv_ren_mut g g g Hg Hg) T a).
Qed.

Lemma in_frv_rx : forall g T a, inv g -> a `in` frv_typ (rx g T) <-> g a `in` frv_typ T.
Proof.
  intros g T a Hg. exact (proj1 (Frv_ren_mut g g g Hg Hg) T a).
Qed.

Lemma pf_rx_mut : forall g,
  (forall T, pf T -> pf (rx g T)) /\ (forall R, prf R -> prf (rxr g R)).
Proof.
  intros g. unfold rx, rxr, ren_typ, ren_row, rt, rr.
  apply typ_row_mutind; intros; simpl in *; try exact I; try contradiction.
  - destruct H1 as [H1 H2]. exact (conj (H H1) (H0 H2)).
  - apply H. exact H0.
  - destruct H0 as [H1 H2]. exact (conj (H H1) (spn_ap _ _ _ _ _ H2)).
  - destruct H1 as [H1 H2]. exact (conj (H H1) (H0 H2)).
  - destruct H2 as [H2 [H3 H4]]. exact (conj (H H2) (conj (H0 H3) (H1 H4))).
Qed.

Lemma pf_rx : forall g T, pf T -> pf (rx g T).
Proof. intros g T. exact (proj1 (pf_rx_mut g) T). Qed.

Lemma prf_rxr : forall g R, prf R -> prf (rxr g R).
Proof. intros g R. exact (proj2 (pf_rx_mut g) R). Qed.

Lemma rx_arrow : forall g A B, rx g (typ_Arrow A B) = typ_Arrow (rx g A) (rx g B).
Proof. reflexivity. Qed.

Lemma rx_record : forall g R, rx g (typ_Record R) = typ_Record (rxr g R).
Proof. reflexivity. Qed.

Lemma rx_ext : forall g l T R, rxr g (row_Ext l T R) = row_Ext l (rx g T) (rxr g R).
Proof. reflexivity. Qed.

Lemma rx_grp : forall g w Ts, rx g (typ_Grp w (spine Ts)) = typ_Grp w (spine (map (rx g) Ts)).
Proof. intros g w Ts. unfold rx, ren_typ. simpl. rewrite ap_spine. reflexivity. Qed.

Lemma rx_tag_payload : forall g w Ts tg,
  rx g (tag_payload w Ts tg) = tag_payload w (map (rx g) Ts) tg.
Proof. intros g w Ts tg. unfold rx, ren_typ. apply ap_tag_payload. Qed.

Lemma sat_rx : forall g D D' k T, inv g -> denv_eq (dperm g g D) D' -> sat D k T -> sat D' k (rx g T).
Proof. intros g D D' k T Hg HD H. exact (sat_pw _ _ _ _ HD (sat_ren g g D k T Hg Hg H)). Qed.

Lemma rlacks_rx : forall g D D' l R, inv g -> denv_eq (dperm g g D) D' ->
  rlacksD D l R = true -> rlacksD D' l (rxr g R) = true.
Proof.
  intros g D D' l R Hg HD H. rewrite <- (rlacksD_pw _ _ _ _ HD).
  exact (rlacksD_ap D (dperm g g D) (rt g) (rr g) l R (rkres_ren g g D Hg) H).
Qed.

Lemma teq_rx : forall g T T', teq T T' -> teq (rx g T) (rx g T').
Proof. intros g T T' H. exact (teq_ap T T' _ _ H). Qed.

(* ---- contexts of monotypes ---- *)

Definition rmap (g : atom -> atom) (G : list (atom * typ)) : list (atom * typ) :=
  List.map (fun p => (fst p, rx g (snd p))) G.

Lemma dom_rmap : forall g G, dom (rmap g G) = dom G.
Proof. intros g. induction G as [|[x t] G IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

Lemma uniq_rmap : forall g G, uniq G -> uniq (rmap g G).
Proof.
  intros g. induction G as [|[x t] G IH]; intros Hu; simpl; auto.
  inversion Hu; subst. constructor; auto. rewrite dom_rmap. auto.
Qed.

Lemma binds_rmap : forall g x T G, binds x T G -> binds x (rx g T) (rmap g G).
Proof.
  intros g x T G H. unfold binds in *.
  change (x, rx g T) with ((fun p : atom * typ => (fst p, rx g (snd p))) (x, T)).
  apply in_map. exact H.
Qed.

Lemma bin_sig_rx : forall g D D' o A B R, inv g -> denv_eq (dperm g g D) D' -> bin_sig D o A B R ->
  bin_sig D' o (rx g A) (rx g B) (rx g R).
Proof.
  intros g D D' o A B R Hg HD H. inversion H; subst.
  - apply sig_ring; [ assumption | exact (sat_rx g D D' _ _ Hg HD H1) ].
  - apply sig_quot. exact (sat_rx g D D' _ _ Hg HD H0).
  - apply sig_whole; [ assumption | exact (sat_rx g D D' _ _ Hg HD H1) ].
  - apply sig_cmp; [ assumption | exact (sat_rx g D D' _ _ Hg HD H1) ].
Qed.

Lemma norec_rx : forall g o A, inv g -> NoRecordArith o A -> NoRecordArith o (rx g A).
Proof.
  intros g o A Hg H Hq R Heq. apply (H Hq (rxr g R)).
  rewrite <- (rx_invol g A Hg), Heq. reflexivity.
Qed.

(* ---- renaming a derivation ---- *)

Theorem atyping_ren_mut : forall g, inv g ->
  (forall D G e T, atyping D G e T -> forall D', denv_eq (dperm g g D) D' ->
     atyping D' (rmap g G) e (rx g T)) /\
  (forall D G e T, anc D G e T -> forall D', denv_eq (dperm g g D) D' ->
     anc D' (rmap g G) e (rx g T)) /\
  (forall D G fs R, aftyping D G fs R -> forall D', denv_eq (dperm g g D) D' ->
     aftyping D' (rmap g G) fs (rxr g R)) /\
  (forall D G w Ts T ars, aarms D G w Ts T ars -> forall D', denv_eq (dperm g g D) D' ->
     aarms D' (rmap g G) w (map (rx g) Ts) (rx g T) ars).
Proof.
  intros g Hg.
  apply (atyping_mutind (fun D G e T _ => forall D', denv_eq (dperm g g D) D' -> atyping D' (rmap g G) e (rx g T))
           (fun D G e T _ => forall D', denv_eq (dperm g g D) D' -> anc D' (rmap g G) e (rx g T))
           (fun D G fs R _ => forall D', denv_eq (dperm g g D) D' -> aftyping D' (rmap g G) fs (rxr g R))
           (fun D G w Ts T ars _ => forall D', denv_eq (dperm g g D) D' -> aarms D' (rmap g G) w (map (rx g) Ts) (rx g T) ars)).
  - intros D G e T _ IH D' HD. exact (AT_Nc D' _ e _ (IH D' HD)).
  - intros D G e T T' _ IH Ht D' HD. exact (AT_Conv D' _ e (rx g T) (rx g T') (IH D' HD) (teq_rx g _ _ Ht)).
  - intros D G x T Hu Hb D' HD. exact (AT_Var D' _ x _ (uniq_rmap g _ Hu) (binds_rmap g x T G Hb)).
  - intros D G n T Hu Hs Hp D' HD. exact (AT_Num D' _ n _ (uniq_rmap g _ Hu) (sat_rx g D D' _ _ Hg HD Hs) (pf_rx g _ Hp)).
  - intros D G d Hu D' HD. exact (AT_Dec D' _ d (uniq_rmap g _ Hu)).
  - intros D G Hu D' HD. exact (AT_True D' _ (uniq_rmap g _ Hu)).
  - intros D G Hu D' HD. exact (AT_False D' _ (uniq_rmap g _ Hu)).
  - intros D G Hu D' HD. exact (AT_Unit D' _ (uniq_rmap g _ Hu)).
  - intros D G q Hu D' HD. exact (AT_Str D' _ q (uniq_rmap g _ Hu)).
  - intros D G e T1 T2 Hp _ IH D' HD. rewrite rx_arrow. apply AT_Abs; [ exact (pf_rx g _ Hp) | ].
    intros x Hx. rewrite dom_rmap in Hx. exact (IH x Hx D' HD).
  - intros D G e1 e2 T1 T2 Hp _ IH1 _ IH2 D' HD.
    exact (AT_App D' _ e1 e2 (rx g T1) (rx g T2) (pf_rx g _ Hp) (IH1 D' HD) (IH2 D' HD)).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3 D' HD.
    exact (AT_If D' _ e1 e2 e3 _ (IH1 D' HD) (IH2 D' HD) (IH3 D' HD)).
  - intros D G e A Hs Hp _ IH D' HD.
    exact (AT_ToFloat D' _ e (rx g A) (sat_rx g D D' _ _ Hg HD Hs) (pf_rx g _ Hp) (IH D' HD)).
  - intros D G e1 o e2 A B R Hs Hp Hn _ IH1 _ IH2 D' HD.
    exact (AT_Bin D' _ e1 o e2 (rx g A) (rx g B) (rx g R) (bin_sig_rx g D D' o A B R Hg HD Hs)
             (pf_rx g _ Hp) (norec_rx g o A Hg Hn) (IH1 D' HD) (IH2 D' HD)).
  - intros D G e1 e2 T1 T2 Hv _ IH1 _ IH2 D' HD.
    refine (AT_Let D' _ e1 e2 (rx g T1) (rx g T2) (fun Hg1 => pf_rx g _ (Hv Hg1)) (IH1 D' HD) _).
    intros x Hx. rewrite dom_rmap in Hx. exact (IH2 x Hx D' HD).
  - intros D G e l T R Hp Hr _ IH D' HD.
    exact (AT_Proj D' _ e l (rx g T) (rxr g R) (pf_rx g _ Hp) (prf_rxr g _ Hr) (IH D' HD)).
  - intros D G e l T R Hp Hr Hl _ IH D' HD. rewrite rx_record.
    exact (AT_Restrict D' _ e l (rx g T) (rxr g R) (pf_rx g _ Hp) (prf_rxr g _ Hr)
             (rlacks_rx g D D' l R Hg HD Hl) (IH D' HD)).
  - intros D G fs R Hn _ IH D' HD. rewrite rx_record. exact (AT_Rec D' _ fs _ Hn (IH D' HD)).
  - intros D G w tg e Ts Htg Hlen Hp _ IH D' HD. rewrite rx_grp.
    refine (AT_Con D' _ w tg e (map (rx g) Ts) Htg _ _ _).
    + rewrite length_map. exact Hlen.
    + rewrite <- rx_grp. exact (pf_rx g _ Hp).
    + rewrite <- rx_tag_payload. exact (IH D' HD).
  - intros D G w Ts e ars T Hlen Hp HpT Hwf _ IH _ IHA D' HD.
    refine (AT_Match D' _ w (map (rx g) Ts) e ars (rx g T) _ _ (pf_rx g _ HpT) Hwf _ (IHA D' HD)).
    + rewrite length_map. exact Hlen.
    + rewrite <- rx_grp. exact (pf_rx g _ Hp).
    + rewrite <- rx_grp. exact (IH D' HD).
  - intros D G Hu D' HD. exact (AF_nil D' _ (uniq_rmap g _ Hu)).
  - intros D G l e T fs R _ IH1 _ IH2 D' HD. exact (AF_cons D' _ l e (rx g T) fs (rxr g R) (IH1 D' HD) (IH2 D' HD)).
  - intros D G w Ts T D' HD. exact (AA_nil D' _ w _ _).
  - intros D G w Ts T e _ IH D' HD. exact (AA_else D' _ w _ _ e (IH D' HD)).
  - intros D G w Ts T tg e rest Hb IHb _ IHr D' HD.
    refine (AA_cons D' _ w _ _ tg e rest _ (IHr D' HD)).
    intros x Hx. rewrite dom_rmap in Hx. rewrite <- rx_tag_payload. exact (IHb x Hx D' HD).
Qed.

Theorem atyping_ren : forall g D G e T, inv g -> atyping D G e T -> forall D', denv_eq (dperm g g D) D' ->
  atyping D' (rmap g G) e (rx g T).
Proof. intros g D G e T Hg H. exact (proj1 (atyping_ren_mut g Hg) D G e T H). Qed.

Lemma rmap_fix : forall g G, (forall x t, binds x t G -> forall a, a `in` ats t -> g a = a) -> rmap g G = G.
Proof.
  intros g. induction G as [|[x t] G IH]; intros H; simpl; [ reflexivity | ].
  rewrite (rx_fix g t (H x t (or_introl eq_refl))). rewrite IH; [ reflexivity | ].
  intros y s Hb. exact (H y s (or_intror Hb)).
Qed.

Lemma rx_id : forall T, rx (fun a => a) T = T.
Proof. intros T. apply rx_fix. intros a _. reflexivity. Qed.

Lemma rmap_id : forall G, rmap (fun a => a) G = G.
Proof. intros G. apply rmap_fix. intros x t _ a _. reflexivity. Qed.

(* A derivation moves to a pointwise equal environment. *)
Theorem atyping_pw : forall D G e T, atyping D G e T -> forall D2, denv_eq D D2 -> atyping D2 G e T.
Proof.
  intros D G e T H D2 HD.
  pose proof (atyping_ren (fun a => a) D G e T (fun _ => eq_refl) H D2) as H'.
  rewrite rmap_id, rx_id in H'. apply H'.
  eapply denv_eq_trans; [ | exact HD ]. split; intros; reflexivity.
Qed.
