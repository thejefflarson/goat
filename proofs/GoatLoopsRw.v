(* The rewrite of the second row and the presence call after it, as one step for the
   simulation (docs/design/phase7-proof-plan.md, 7.8bl, 7.8bo, slice S4).

   [rw_pre]: before the step, the rewrite either finds the label in the row (the
   substitution is the identity) or binds the tail [r] to a fresh entry, and then the
   generator row reads like [hr r] at the label.  [hsim_rm]: after any substitution
   [sp], a row the rewrite started from gives up its entry at the label, and the rest
   the rewrite returns is simulated by [grest X l]; [rok_rm] is the same for [Pos].
   [pres_call_shape]: the presence call between two presences that are [Unit] or
   variables binds presence variables only, to [Unit] or to each other.  [Ptw_pres]
   assembles a [Ptw] step from those facts and the row atoms' clause.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.

Lemma apR_sbR_self : forall r Y, apR (sbR r Y) (row_Var r) = Y.
Proof. intros r Y. unfold apR. cbn. destruct (Atom.eq_dec r r) as [_|C]; [ reflexivity | contradiction ]. Qed.

Lemma rok_rm : forall (A B C : atom -> Prop) l av R Dw n P' T' R' s0 Dw' n1 sp,
  rewrite_row l av Dw R n = Some (P', T', R', s0, Dw', n1) -> is_abs P' = false ->
  rok A B C (apR sp (apR s0 R)) ->
  presok C (apT sp P') /\ tok A B C (apT sp T') /\ rok A B C (apR sp R').
Proof.
  intros A B C l av R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros Dw n P' T' R' s0 Dw' n1 sp E Ha H; cbn [rewrite_row] in E.
  - injection E as <- _ _ _ _ _. discriminate Ha.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk Dw r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk Dw r) l); injection E as <- <- <- <- _ _; [ discriminate Ha | ].
    rewrite apR_sbR_self, apR_Maybe in H; exact H.
  - destruct (Nat.eqb l l').
    + injection E as <- <- <- <- _ _. rewrite apR_id, apR_Ext in H. destruct H as [HT HR].
      exact (conj I (conj HT HR)).
    + destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- _ _. rewrite !apR_Ext in H. destruct H as [HT HR].
      destruct (IH _ _ _ _ _ _ _ _ sp E1 Ha HR) as (A1 & A2 & A3).
      refine (conj A1 (conj A2 _)). rewrite apR_Ext. exact (conj HT A3).
  - destruct (Nat.eqb l l').
    + injection E as <- <- <- <- _ _. rewrite apR_id, apR_Maybe in H. exact H.
    + destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- _ _. rewrite !apR_Maybe in H. destruct H as (HP & HT & HR).
      destruct (IH _ _ _ _ _ _ _ _ sp E1 Ha HR) as (A1 & A2 & A3).
      refine (conj A1 (conj A2 _)). rewrite apR_Maybe. exact (conj HP (conj HT A3)).
Qed.

Lemma front_pos : forall (A B C : atom -> Prop) R l P T R', row_head R = Some (l, P, T, R') ->
  rok A B C R -> presok C P.
Proof.
  intros A B C R l P T R' Hh H.
  destruct R as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; cbn [row_head] in Hh; try discriminate Hh;
    injection Hh as <- <- <- <-; [ exact I | exact (proj1 H) ].
Qed.

Section Rw.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.
Variable ht : atom -> gty.
Variable hr : atom -> grow.
Variable D : denv.
Variable Sg : sub.

Local Notation sim := (gsimT (ax_live E)).
Local Notation hs := (hsim E ht hr D DT Sd Sr Sg).
Local Notation hsR := (hsimR E ht hr D DT Sd Sr Sg).
Local Notation hp := (hpres E ht DT Sd Sr Sg).
Local Notation tr := (sT_trans (ax_live E)).
Local Notation sy := (sT_sym (ax_live E)).

Hypothesis Hub : ~ sim gt_Unit gt_Bool.

Lemma agree_swap : forall X a b m, a <> b -> agree E (grest (grest X a) b) (grest (grest X b) a) m.
Proof.
  intros X a b m Hab.
  assert (Bm : forall Y c d, c <> d -> sim (gpres (grest (grest Y c) d) c) gt_Bool).
  { intros Y c d Hcd. exact (tr _ _ _ (sT_pres_rest_o _ _ c d Hcd) (sT_pres_rest _ Y c)). }
  destruct (Nat.eq_dec m a) as [->|Ha].
  - pose proof (Bm X a b Hab) as B1. pose proof (sT_pres_rest (ax_live E) (grest X b) a) as B2.
    split; [ exact (tr _ _ _ B1 (sy _ _ B2)) | intros Hn; contradiction ].
  - destruct (Nat.eq_dec m b) as [->|Hb].
    + pose proof (sT_pres_rest (ax_live E) (grest X a) b) as B1.
      pose proof (Bm X b a (fun H => Hab (eq_sym H))) as B2.
      split; [ exact (tr _ _ _ B1 (sy _ _ B2)) | intros Hn; contradiction ].
    + split.
      * exact (tr _ _ _ (sT_pres_rest_o _ _ m b Hb) (tr _ _ _ (sT_pres_rest_o _ _ m a Ha)
          (sy _ _ (tr _ _ _ (sT_pres_rest_o _ _ m a Ha) (sT_pres_rest_o _ _ m b Hb))))).
      * intros _. exact (tr _ _ _ (sT_fld_rest_o _ _ m b Hb) (tr _ _ _ (sT_fld_rest_o _ _ m a Ha)
          (sy _ _ (tr _ _ _ (sT_fld_rest_o _ _ m a Ha) (sT_fld_rest_o _ _ m b Hb))))).
Qed.

Lemma hsR_swap : forall X a b R, a <> b -> hsR (grest (grest X a) b) R -> hsR (grest (grest X b) a) R.
Proof.
  intros X a b R Hab H. refine (hsimR_agree E ht hr D DT Sd Sr Sg Hub _ _ _ H _).
  intros m _. exact (agree_swap X a b m Hab).
Qed.

(* After any substitution [sp], the rewrite's entry and rest. *)
Lemma hsim_rm : forall l av R Dw n P' T' R' s0 Dw' n1 sp X,
  rewrite_row l av Dw R n = Some (P', T', R', s0, Dw', n1) ->
  is_abs (apT sp P') = false -> hsR X (apR sp (apR s0 R)) ->
  ~ sim (gpres X l) gt_Bool /\ hp (gpres X l) (gfld X l) (apT sp P') /\
  hs (gfld X l) (apT sp T') /\ hsR (grest X l) (apR sp R').
Proof.
  intros l av R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros Dw n P' T' R' s0 Dw' n1 sp X Er Ha H; cbn [rewrite_row] in Er.
  - injection Er as <- _ _ _ _ _. discriminate Ha.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk Dw r) l)); [ discriminate Er | ].
    destruct (rk_lacks (drk Dw r) l); injection Er as <- <- <- <- _ _; [ discriminate Ha | ].
    rewrite apR_sbR_self, apR_Maybe in H. cbn [hsimR] in H. destruct H as [Hi HR].
    destruct (Hi Ha) as (A1 & A2 & A3). exact (conj A1 (conj A2 (conj A3 HR))).
  - destruct (Nat.eqb l l') eqn:El.
    + apply Nat.eqb_eq in El. subst l'. injection Er as <- <- <- <- _ _.
      rewrite apR_id, apR_Ext in H. cbn [hsimR] in H. destruct H as (Hp & HT & HR).
      refine (conj _ (conj Hp (conj HT HR))). intros Hb. exact (Hub (tr _ _ _ (sy _ _ Hp) Hb)).
    + apply Nat.eqb_neq in El.
      destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- <- <- _ _. rewrite !apR_Ext in H. cbn [hsimR] in H. destruct H as (Hp & HT & HR).
      destruct (IH _ _ _ _ _ _ _ _ sp _ E1 Ha HR) as (A1 & A2 & A3 & A4).
      pose proof (sT_pres_rest_o (ax_live E) X l l' El) as Ep. pose proof (sT_fld_rest_o (ax_live E) X l l' El) as Ef.
      assert (Ne : l' <> l) by (intros C; exact (El (eq_sym C))).
      refine (conj _ (conj (hpres_sim E ht DT Sd Sr Sg _ _ _ _ _ A2 Ep Ef)
        (conj (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ A3 Ef) _))).
      * intros Hb. exact (A1 (tr _ _ _ Ep Hb)).
      * rewrite apR_Ext. cbn [hsimR].
        refine (conj (tr _ _ _ (sT_pres_rest_o _ X l' l Ne) Hp) (conj _ (hsR_swap X l' l _ Ne A4))).
        exact (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ HT (sy _ _ (sT_fld_rest_o _ X l' l Ne))).
  - destruct (Nat.eqb l l') eqn:El.
    + apply Nat.eqb_eq in El. subst l'. injection Er as <- <- <- <- _ _.
      rewrite apR_id, apR_Maybe in H. cbn [hsimR] in H. destruct H as (Hi & HR).
      destruct (Hi Ha) as (A1 & A2 & A3). exact (conj A1 (conj A2 (conj A3 HR))).
    + apply Nat.eqb_neq in El.
      destruct (rewrite_row l av Dw R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- <- <- _ _. rewrite !apR_Maybe in H. cbn [hsimR] in H. destruct H as (Hi & HR).
      destruct (IH _ _ _ _ _ _ _ _ sp _ E1 Ha HR) as (A1 & A2 & A3 & A4).
      pose proof (sT_pres_rest_o (ax_live E) X l l' El) as Ep. pose proof (sT_fld_rest_o (ax_live E) X l l' El) as Ef.
      assert (Ne : l' <> l) by (intros C; exact (El (eq_sym C))).
      pose proof (sT_pres_rest_o (ax_live E) X l' l Ne) as Ep'. pose proof (sT_fld_rest_o (ax_live E) X l' l Ne) as Ef'.
      refine (conj _ (conj (hpres_sim E ht DT Sd Sr Sg _ _ _ _ _ A2 Ep Ef)
        (conj (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ A3 Ef) _))).
      * intros Hb. exact (A1 (tr _ _ _ Ep Hb)).
      * rewrite apR_Maybe. cbn [hsimR]. refine (conj _ (hsR_swap X l' l _ Ne A4)).
        intros Ha'. destruct (Hi Ha') as (B1 & B2 & B3).
        refine (conj _ (conj (hpres_sim E ht DT Sd Sr Sg _ _ _ _ _ B2 (sy _ _ Ep') (sy _ _ Ef'))
                         (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ B3 (sy _ _ Ef')))).
        intros Hb. exact (B1 (tr _ _ _ (sy _ _ Ep') Hb)).
Qed.

Lemma agree_unrest : forall X Y l l', l <> l' -> agree E (grest X l') Y l -> agree E X Y l.
Proof.
  intros X Y l l' Hne [Hp Hf]. pose proof (sT_pres_rest_o (ax_live E) X l l' Hne) as Ep.
  split; [ exact (tr _ _ _ (sy _ _ Ep) Hp) | ].
  intros Hn. refine (tr _ _ _ (sy _ _ (sT_fld_rest_o _ X l l' Hne)) (Hf _)).
  intros Hb. exact (Hn (tr _ _ _ (sy _ _ Ep) Hb)).
Qed.

(* Before the step: the rewrite finds the label, or binds the tail [r] to a fresh entry
   and the generator row reads like [hr r] there. *)
Lemma rw_pre : forall l av R n P' T' R' s0 D0 n1 X,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> is_abs P' = false -> hsR X R ->
  s0 = sid \/
  exists r, s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) /\
    P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\ agree E X (hr r) l.
Proof.
  intros l av R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 X Er Ha H; cbn [rewrite_row] in Er.
  - injection Er as <- _ _ _ _ _. discriminate Ha.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate Er | ].
    destruct (rk_lacks (drk D r) l) eqn:Ek; injection Er as <- <- _ <- _ _; [ discriminate Ha | ].
    right. exists r. refine (conj eq_refl (conj eq_refl (conj eq_refl _))). exact (H l Ek).
  - destruct (Nat.eqb l l') eqn:El.
    + injection Er as _ _ _ <- _ _. left. reflexivity.
    + apply Nat.eqb_neq in El.
      destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- _ <- _ _. cbn [hsimR] in H. destruct H as (_ & _ & HR).
      destruct (IH _ _ _ _ _ _ _ _ E1 Ha HR) as [->|(r & -> & -> & -> & Ag)]; [ left; reflexivity | ].
      right. exists r. exact (conj eq_refl (conj eq_refl (conj eq_refl (agree_unrest _ _ _ _ El Ag)))).
  - destruct (Nat.eqb l l') eqn:El.
    + injection Er as _ _ _ <- _ _. left. reflexivity.
    + apply Nat.eqb_neq in El.
      destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as <- <- _ <- _ _. cbn [hsimR] in H. destruct H as (_ & HR).
      destruct (IH _ _ _ _ _ _ _ _ E1 Ha HR) as [->|(r & -> & -> & -> & Ag)]; [ left; reflexivity | ].
      right. exists r. exact (conj eq_refl (conj eq_refl (conj eq_refl (agree_unrest _ _ _ _ El Ag)))).
Qed.

Lemma front_pres : forall R l P T R' GR, row_head R = Some (l, P, T, R') -> is_abs P = false ->
  hsR GR R -> ~ sim (gpres GR l) gt_Bool /\ hp (gpres GR l) (gfld GR l) P.
Proof.
  intros R l P T R' GR Hh Ha H.
  destruct R as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; cbn [row_head] in Hh; try discriminate Hh;
    injection Hh as <- <- <- <-; cbn [hsimR] in H.
  - destruct H as (Hp & _ & _). refine (conj _ Hp). intros Hb. exact (Hub (tr _ _ _ (sy _ _ Hp) Hb)).
  - destruct H as (Hi & _). destruct (Hi Ha) as (A1 & A2 & _). exact (conj A1 A2).
Qed.

End Rw.

(* ---- the presence call ---- *)

Lemma bind_prop_unit_inv : forall D p n sp D' n',
  bind_prop D p typ_Unit n = Some (sp, D', n') ->
  (forall q, sR sp q = row_Var q) /\
  (forall y, sT sp y = if Atom.eq_dec y p then typ_Unit else typ_Var y).
Proof.
  intros D p n sp D' n' H. unfold bind_prop, bind_prop0 in H.
  rewrite occT_unit in H. cbn [ftv_live frv_live] in H. rewrite elements_empty in H.
  cbn [push_sort push_sort_r apT ap_typ] in H. rewrite occT_unit in H.
  destruct (sat_b D (D p) typ_Unit).
  - injection H as <- _ _. split; intros; reflexivity.
  - cbn [forced] in H. discriminate H.
Qed.

Definition InP (P P' : typ) (y : atom) : Prop := P = typ_Var y \/ P' = typ_Var y.

Definition PShape (P P' : typ) (sp : sub) : Prop :=
  (forall q, sR sp q = row_Var q) /\
  (forall y, sT sp y = typ_Var y \/
     (InP P P' y /\ ((exists z, InP P P' z /\ sT sp y = typ_Var z) \/
                     (sT sp y = typ_Unit /\ (P = typ_Unit \/ P' = typ_Unit))))) /\
  (forall y, InP P P' y -> (P = typ_Unit \/ P' = typ_Unit) -> sT sp y = typ_Unit).

Lemma pres_call_shape : forall f D0 P P' n1 sp D1 n2,
  unify_tD f D0 P P' n1 = Some (sp, D1, n2) ->
  (P = typ_Unit \/ exists p, P = typ_Var p) -> (P' = typ_Unit \/ exists q, P' = typ_Var q) ->
  (forall q, P' = typ_Var q -> sT sp q <> typ_Float) ->
  PShape P P' sp.
Proof.
  intros [|f] D0 P P' n1 sp D1 n2 H HP HP' Hnf; [ discriminate H | ].
  destruct HP as [-> | (p & ->)]; destruct HP' as [-> | (q & ->)]; cbn [unify_tD] in H.
  - injection H as <- _ _. refine (conj (fun _ => eq_refl) (conj (fun _ => or_introl eq_refl) _)).
    intros y [Hy|Hy] _; discriminate Hy.
  - rewrite bind_propD_unit_eq in H. destruct (bind_prop_unit_inv _ _ _ _ _ _ H) as [Hq Ht].
    refine (conj Hq (conj _ _)).
    + intros y. rewrite Ht. destruct (Atom.eq_dec y q) as [->|_]; [ | left; reflexivity ].
      right. split; [ right; reflexivity | right; split; [ reflexivity | left; reflexivity ] ].
    + intros y [Hy|Hy] _; [ discriminate Hy | injection Hy as Hy; subst ]. rewrite Ht.
      destruct (Atom.eq_dec _ _) as [_|C]; [ reflexivity | contradiction ].
  - rewrite bind_propD_unit_eq in H. destruct (bind_prop_unit_inv _ _ _ _ _ _ H) as [Hq Ht].
    refine (conj Hq (conj _ _)).
    + intros y. rewrite Ht. destruct (Atom.eq_dec y p) as [->|_]; [ | left; reflexivity ].
      right. split; [ left; reflexivity | right; split; [ reflexivity | right; reflexivity ] ].
    + intros y [Hy|Hy] _; [ injection Hy as Hy; subst | discriminate Hy ]. rewrite Ht.
      destruct (Atom.eq_dec _ _) as [_|C]; [ reflexivity | contradiction ].
  - assert (NU : forall y, InP (typ_Var p) (typ_Var q) y ->
                   (typ_Var p = typ_Unit \/ typ_Var q = typ_Unit) -> sT sp y = typ_Unit)
      by (intros y _ [Hu|Hu]; discriminate Hu).
    destruct (Atom.eq_dec p q) as [->|Hne].
    + injection H as <- _ _. exact (conj (fun _ => eq_refl) (conj (fun _ => or_introl eq_refl) NU)).
    + destruct (finer_b (D0 q) (D0 p)).
      * injection H as <- _ _. refine (conj (fun _ => eq_refl) (conj _ NU)). intros y. cbn [sT sbT].
        destruct (Atom.eq_dec y p) as [->|_]; [ | left; reflexivity ].
        right. split; [ left; reflexivity | left; exists q; split; [ right; reflexivity | reflexivity ] ].
      * destruct (finer_b (D0 p) (D0 q)).
        -- injection H as <- _ _. refine (conj (fun _ => eq_refl) (conj _ NU)). intros y. cbn [sT sbT].
           destruct (Atom.eq_dec y q) as [->|_]; [ | left; reflexivity ].
           right. split; [ right; reflexivity | left; exists p; split; [ left; reflexivity | reflexivity ] ].
        -- injection H as <- _ _. exfalso. apply (Hnf q eq_refl). unfold meet_float. cbn.
           repeat match goal with
                  | |- context [if ?d then _ else _] => destruct d; cbn
                  end; first [ reflexivity | contradiction ].
Qed.

Section Pres.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Local Notation sim := (gsimT (ax_live E)).

(* A step that, on old atoms, acts as a presence call of shape [PShape]: every atom of
   the two presences reads like [G], and [G] is [Unit] when one presence is. *)
Lemma Ptw_pres : forall D PA PA' ht ht' hr hr' n Sg s D' n' S2 sp P P' G,
  PkgF DT D Sg n s D' n' S2 ->
  (forall y, old n y -> sT s y = sT sp y) -> PShape P P' sp ->
  (forall y, old n y -> ht' y = ht y) ->
  (forall y, old n y -> (PA' y <-> PA y)) ->
  (forall x, old n x -> ~ PA x -> ~ InP P P' x) ->
  (forall y, InP P P' y -> sim G (ht' y) /\ PA' y) ->
  ((P = typ_Unit \/ P' = typ_Unit) -> sim G gt_Unit) ->
  (forall q, old n q -> hsimR E ht' hr' D' DT Sd Sr S2 (hr q) (sR s q) /\ PosR PA' (sR s q)) ->
  Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros D PA PA' ht ht' hr hr' n Sg s D' n' S2 sp P P' G Pk Hs (_ & Sh & _) Hht HPA HxP IG IU Hq.
  destruct Pk as (((_ & _ & _ & _ & Kx & _) & _) & _).
  assert (Teq : forall p p', old n p -> sT s p = typ_Var p' -> teqD DT (sT S2 p') (sT Sg p)).
  { intros p p' Hp Ev. destruct (Kx p Hp) as (_ & _ & _ & K). rewrite Ev in K. exact (teqD_sym _ _ _ K). }
  refine (conj _ (conj Hq _)).
  - intros x Hx Hn. rewrite (Hs x Hx). destruct (Sh x) as [Ev | [Hi _]]; [ | exfalso; exact (HxP x Hx Hn Hi) ].
    rewrite Ev. unfold Pos. cbn [hsim tok]. split; [ rewrite (Hht x Hx); apply sT_refl | ].
    intros HA. exact (Hn (proj1 (HPA x Hx) HA)).
  - intros p Hp Hpa. unfold PresImg. pose proof (Hs p Hp) as Ep. rewrite Ep.
    destruct (Sh p) as [Ev | [Hi [(z & Hz & Ev) | (Eu & Hu)]]].
    + rewrite Ev. split; [ | cbn [presok]; exact (proj2 (HPA p Hp) Hpa) ].
      right. right. exists p. refine (conj eq_refl (conj _ (Teq p p Hp (eq_trans Ep Ev)))).
      rewrite (Hht p Hp). apply sT_refl.
    + rewrite Ev. split; [ | cbn [presok]; exact (proj2 (IG z Hz)) ].
      right. right. exists z. refine (conj eq_refl (conj _ (Teq p z Hp (eq_trans Ep Ev)))).
      pose proof (proj1 (IG p Hi)) as G1. rewrite (Hht p Hp) in G1.
      exact (sT_trans _ _ _ _ (sT_sym _ _ _ G1) (proj1 (IG z Hz))).
    + rewrite Eu. split; [ | exact I ]. right. left. split; [ reflexivity | ].
      pose proof (proj1 (IG p Hi)) as G1. rewrite (Hht p Hp) in G1.
      exact (sT_trans _ _ _ _ (sT_sym _ _ _ G1) (IU Hu)).
Qed.

End Pres.
