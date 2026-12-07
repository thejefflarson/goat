(* What W's steps do to the simulation (docs/design/phase7-proof-plan.md,
   7.8bl, slice S4).

   [hsimR_agree]: a row's simulation moves to any generator row that reads
   the same at every label the row does not lack.  [hsim_ap]: a substitution
   keeps the simulation when each atom of the type is simulated, at the new
   map, environment and substitution, by its own generator term; an atom in
   a presence position asks less (an image [Bool] makes the entry absent and
   asks nothing).  [hsim_nf]: normalization keeps it (a dropped entry is
   absent and its rest lacks the label). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.

Section Agree.

Variable E : geqs.
Variable ht : atom -> gty.
Variable hr : atom -> grow.
Variable D DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.
Variable Sg : sub.

Local Notation sim := (gsimT (ax_live E)).
Local Notation hs := (hsim E ht hr D DT Sd Sr Sg).
Local Notation hsR := (hsimR E ht hr D DT Sd Sr Sg).

Local Notation tr := (sT_trans (ax_live E)).
Local Notation sy := (sT_sym (ax_live E)).

Hypothesis Hub : ~ sim gt_Unit gt_Bool.

(* [X] and [Y] read the same at label [m]. *)
Definition agree (X Y : grow) (m : label) : Prop :=
  sim (gpres X m) (gpres Y m) /\ (~ sim (gpres X m) gt_Bool -> sim (gfld X m) (gfld Y m)).

Lemma agree_rest : forall X Y l m, (m <> l -> agree X Y m) -> agree (grest X l) (grest Y l) m.
Proof.
  intros X Y l m H. destruct (Nat.eq_dec m l) as [<-|Hne].
  - split; [ exact (tr _ _ _ (sT_pres_rest (ax_live E) X m) (sy _ _ (sT_pres_rest (ax_live E) Y m))) | ].
    intros Hn. exfalso. exact (Hn (sT_pres_rest (ax_live E) X m)).
  - destruct (H Hne) as [Hp Hf].
    pose proof (sT_pres_rest_o (ax_live E) X m l Hne) as PX. pose proof (sT_pres_rest_o (ax_live E) Y m l Hne) as PY.
    split; [ exact (tr _ _ _ PX (tr _ _ _ Hp (sy _ _ PY))) | ].
    intros Hn. assert (Hn' : ~ sim (gpres X m) gt_Bool) by (intros Hb; exact (Hn (tr _ _ _ PX Hb))).
    exact (tr _ _ _ (sT_fld_rest_o (ax_live E) X m l Hne)
             (tr _ _ _ (Hf Hn') (sy _ _ (sT_fld_rest_o (ax_live E) Y m l Hne)))).
Qed.

Lemma hsimR_agree : forall R X Y, hsR X R ->
  (forall m, rlacksD D m R = false -> agree X Y m) -> hsR Y R.
Proof.
  induction R as [ | r | l T R IH | l P T R IH ]; intros X Y H Hag; cbn [hsimR] in *.
  - exact I.
  - intros m Hm. destruct (H m Hm) as [Hp Hf].
    assert (Ha : agree X Y m) by (apply Hag; cbn [rlacksD]; exact Hm). destruct Ha as [Ap Af].
    split; [ exact (tr _ _ _ (sy _ _ Ap) Hp) | ].
    intros Hn. assert (Hn' : ~ sim (gpres X m) gt_Bool) by (intros Hb; exact (Hn (tr _ _ _ (sy _ _ Ap) Hb))).
    exact (tr _ _ _ (sy _ _ (Af Hn')) (Hf Hn')).
  - destruct H as (Hp & HT & HR).
    assert (Ha : agree X Y l) by (apply Hag; cbn [rlacksD]; rewrite Nat.eqb_refl; reflexivity).
    destruct Ha as [Ap Af].
    assert (Hn : ~ sim (gpres X l) gt_Bool) by (intros Hb; exact (Hub (tr _ _ _ (sy _ _ Hp) Hb))).
    refine (conj (tr _ _ _ (sy _ _ Ap) Hp) (conj (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ HT (Af Hn)) _)).
    refine (IH _ _ HR _). intros m Hm. apply agree_rest. intros Hne. apply Hag. cbn [rlacksD].
    rewrite Hm. destruct (Nat.eqb m l); reflexivity.
  - destruct H as (Hi & HR). split.
    + intros Ha. destruct (Hi Ha) as (Hn & Hpp & HT).
      assert (Hag' : agree X Y l) by (apply Hag; cbn [rlacksD]; rewrite Nat.eqb_refl, Ha; reflexivity).
      destruct Hag' as [Ap Af].
      refine (conj _ (conj (hpres_sim E ht DT Sd Sr Sg _ _ _ _ P Hpp Ap (Af Hn))
                          (proj1 (hsim_sim E ht hr D DT Sd Sr Sg) _ _ _ HT (Af Hn)))).
      intros Hb. exact (Hn (tr _ _ _ Ap Hb)).
    + refine (IH _ _ HR _). intros m Hm. apply agree_rest. intros Hne. apply Hag. cbn [rlacksD].
      apply Nat.eqb_neq in Hne. rewrite Hne. exact Hm.
Qed.

Lemma agree_rest_l : forall X l m, m <> l -> agree (grest X l) X m.
Proof.
  intros X l m Hne. pose proof (sT_pres_rest_o (ax_live E) X m l Hne) as PX.
  split; [ exact PX | intros _; exact (sT_fld_rest_o (ax_live E) X m l Hne) ].
Qed.

Lemma hpres_nf : forall G GF P, hpres E ht DT Sd Sr Sg G GF P -> hpres E ht DT Sd Sr Sg G GF (nfT D P).
Proof. intros G GF P H. destruct P; cbn [hpres nfT] in *; first [ contradiction | exact H ]. Qed.

(* Normalization at [D]. *)
Lemma hsim_nf :
  (forall T G, hs G T -> hs G (nfT D T)) /\ (forall R X, hsR X R -> hsR X (nfR D R)).
Proof.
  apply typ_row_mutind; cbn [nfT nfR hsim hsimR]; try (intros; assumption).
  - intros A IHA B IHB G (GA & GB & Hg & HA & HB). exists GA, GB. exact (conj Hg (conj (IHA _ HA) (IHB _ HB))).
  - intros R IH G (GR & Hg & HR). exists GR. exact (conj Hg (IH _ HR)).
  - intros w A IH G (GA & Hg & HA). exists GA. exact (conj Hg (IH _ HA)).
  - intros r X H. exact H.
  - intros l T IHT R IHR X (Hp & HT & HR). exact (conj Hp (conj (IHT _ HT) (IHR _ HR))).
  - intros l P IHP T IHT R IHR X (Hi & HR).
    destruct (is_abs P && rlacksD D l (nfR D R)) eqn:Ed.
    + apply Bool.andb_true_iff in Ed as [_ Hl].
      refine (hsimR_agree _ _ _ (IHR _ HR) _). intros m Hm. apply agree_rest_l.
      intros ->. rewrite Hl in Hm. discriminate Hm.
    + cbn [hsimR]. rewrite nfT_is_abs. refine (conj _ (IHR _ HR)).
      intros Ha. destruct (Hi Ha) as (Hn & Hpp & HT). exact (conj Hn (conj (hpres_nf _ _ _ Hpp) (IHT _ HT))).
Qed.

End Agree.

(* The atoms of a type in a type position ([Ot]), at a row's tail ([Or]) and
   in a presence position ([Op]). *)
Fixpoint tok (Ot Or Op : atom -> Prop) (T : typ) : Prop :=
  match T with
  | typ_Var x => Ot x
  | typ_Arrow A B => tok Ot Or Op A /\ tok Ot Or Op B
  | typ_Record R => rok Ot Or Op R
  | typ_Grp _ A => tok Ot Or Op A
  | _ => True
  end
with rok (Ot Or Op : atom -> Prop) (R : row) : Prop :=
  match R with
  | row_Var r => Or r
  | row_Ext _ T R' => tok Ot Or Op T /\ rok Ot Or Op R'
  | row_Maybe _ P T R' => match P with typ_Var p => Op p | _ => True end /\ tok Ot Or Op T /\ rok Ot Or Op R'
  | row_Empty => True
  end.

Section Sub.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.
Variable ht ht' : atom -> gty.
Variable hr hr' : atom -> grow.
Variable D D' : denv.
Variable Sg S2 s : sub.
Variable Ot Or Op : atom -> Prop.

Local Notation sim := (gsimT (ax_live E)).
Local Notation tr := (sT_trans (ax_live E)).
Local Notation sy := (sT_sym (ax_live E)).
Local Notation hs0 := (hsim E ht hr D DT Sd Sr Sg).
Local Notation hsR0 := (hsimR E ht hr D DT Sd Sr Sg).
Local Notation hs1 := (hsim E ht' hr' D' DT Sd Sr S2).
Local Notation hsR1 := (hsimR E ht' hr' D' DT Sd Sr S2).

Hypothesis Hub : ~ sim gt_Unit gt_Bool.

(* What a presence atom's image asks: an absent image nothing, a present
   one that the atom's generator term is [Unit], and a variable that it is
   the variable's, with the same choice in the derivation. *)
Definition PresImg (p : atom) : Prop :=
  sT s p = typ_Bool \/ (sT s p = typ_Unit /\ sim (ht p) gt_Unit) \/
  exists p', sT s p = typ_Var p' /\ sim (ht p) (ht' p') /\ teqD DT (sT S2 p') (sT Sg p).

Hypothesis Hx : forall x, Ot x -> hs1 (ht x) (sT s x).
Hypothesis Hq : forall q, Or q -> hsR1 (hr q) (sR s q).
Hypothesis Hk : forall q m, Or q -> rk_lacks (drk D q) m = true -> rlacksD D' m (sR s q) = true.
Hypothesis Hp : forall p, Op p -> PresImg p.

Lemma hsim_ap :
  (forall T G, hs0 G T -> tok Ot Or Op T -> hs1 G (apT s T)) /\
  (forall R X, hsR0 X R -> rok Ot Or Op R -> hsR1 X (apR s R)).
Proof.
  apply typ_row_mutind; cbn [hsim hsimR tok rok]; try (intros; exact I);
    try (intros G H _; exact H).
  - intros A IHA B IHB G (GA & GB & Hg & HA & HB) [OA OB]. change (apT s (typ_Arrow A B)) with (typ_Arrow (apT s A) (apT s B)).
    cbn [hsim]. exists GA, GB. exact (conj Hg (conj (IHA _ HA OA) (IHB _ HB OB))).
  - intros R IH G (GR & Hg & HR) O. change (apT s (typ_Record R)) with (typ_Record (apR s R)).
    cbn [hsim]. exists GR. exact (conj Hg (IH _ HR O)).
  - intros x G H O. change (apT s (typ_Var x)) with (sT s x).
    exact (proj1 (hsim_sim E ht' hr' D' DT Sd Sr S2) _ _ _ (Hx x O) (sy _ _ H)).
  - intros w A IH G (GA & Hg & HA) O. change (apT s (typ_Grp w A)) with (typ_Grp w (apT s A)).
    cbn [hsim]. exists GA. exact (conj Hg (IH _ HA O)).
  - intros r X H O. change (apR s (row_Var r)) with (sR s r).
    refine (hsimR_agree E ht' hr' D' DT Sd Sr S2 Hub _ _ _ (Hq r O) _).
    intros m Hm. destruct (rk_lacks (drk D r) m) eqn:Ek; [ rewrite (Hk r m O Ek) in Hm; discriminate Hm | ].
    destruct (H m Ek) as [H1 H2]. split; [ exact (sy _ _ H1) | ].
    intros Hn. assert (Hn' : ~ sim (gpres X m) gt_Bool) by (intros Hb; exact (Hn (tr _ _ _ (sy _ _ H1) Hb))).
    exact (sy _ _ (H2 Hn')).
  - intros l T IHT R IHR X (H1 & HT & HR) [OT OR]. rewrite apR_Ext. cbn [hsimR].
    exact (conj H1 (conj (IHT _ HT OT) (IHR _ HR OR))).
  - intros l P _ T IHT R IHR X (Hi & HR) (OP & OT & OR). rewrite apR_Maybe. cbn [hsimR].
    refine (conj _ (IHR _ HR OR)). intros Ha.
    assert (HaP : is_abs P = false) by (destruct P; first [ reflexivity | discriminate Ha ]).
    destruct (Hi HaP) as (Hn & Hpp & HT). refine (conj Hn (conj _ (IHT _ HT OT))).
    destruct P as [ | | | | | A B | R0 | p | i | B | w A ]; cbn [hpres] in Hpp; try contradiction.
    + exact Hpp.
    + destruct Hpp as [Hg (pi & phi & nu & Hh & Hl & Hphi & Hd)].
      change (apT s (typ_Var p)) with (sT s p) in Ha |- *.
      destruct (Hp p OP) as [Eb|[[Eu Hu]|(p' & Ev & Hs & Hd')]].
      * rewrite Eb in Ha. discriminate Ha.
      * rewrite Eu. cbn [hpres]. exact (tr _ _ _ Hg Hu).
      * rewrite Ev. cbn [hpres]. refine (conj (tr _ _ _ Hg Hs) _).
        exists pi, phi, nu. exact (conj Hh (conj Hl (conj Hphi (teqD_trans _ _ _ _ Hd' Hd)))).
Qed.

End Sub.

Lemma tok_and : forall (A B C A' B' C' : atom -> Prop),
  (forall T, tok A B C T -> tok A' B' C' T ->
     tok (fun x => A x /\ A' x) (fun q => B q /\ B' q) (fun p => C p /\ C' p) T) /\
  (forall R, rok A B C R -> rok A' B' C' R ->
     rok (fun x => A x /\ A' x) (fun q => B q /\ B' q) (fun p => C p /\ C' p) R).
Proof.
  intros A B C A' B' C'. apply typ_row_mutind; cbn [tok rok]; try (intros; exact I).
  - intros X IHA Y IHB [H1 H2] [H1' H2']. exact (conj (IHA H1 H1') (IHB H2 H2')).
  - intros R IH H H'. exact (IH H H').
  - intros x H H'. exact (conj H H').
  - intros w X IH H H'. exact (IH H H').
  - intros r H H'. exact (conj H H').
  - intros l T IHT R IHR [H1 H2] [H1' H2']. exact (conj (IHT H1 H1') (IHR H2 H2')).
  - intros l P _ T IHT R IHR (H0 & H1 & H2) (H0' & H1' & H2'). refine (conj _ (conj (IHT H1 H1') (IHR H2 H2'))).
    destruct P; first [ exact I | exact (conj H0 H0') ].
Qed.

(* Every atom of the type satisfies the predicate of each position it is in. *)
Lemma tok_of_ftv : forall (A B C : atom -> Prop),
  (forall T, (forall x, x `in` ftv_typ T -> A x /\ C x) -> (forall q, q `in` frv_typ T -> B q) -> tok A B C T) /\
  (forall R, (forall x, x `in` ftv_row R -> A x /\ C x) -> (forall q, q `in` frv_row R -> B q) -> rok A B C R).
Proof.
  intros A B C. apply typ_row_mutind; cbn [tok rok ftv_typ frv_typ ftv_row frv_row]; try (intros; exact I).
  - intros X IHA Y IHB Hx Hq. split; [ apply IHA | apply IHB ]; intros; first [ apply Hx | apply Hq ]; fsetdec.
  - intros R IH Hx Hq. exact (IH Hx Hq).
  - intros x Hx _. exact (proj1 (Hx x ltac:(fsetdec))).
  - intros w X IH Hx Hq. exact (IH Hx Hq).
  - intros r _ Hq. exact (Hq r ltac:(fsetdec)).
  - intros l T IHT R IHR Hx Hq. split; [ apply IHT | apply IHR ]; intros; first [ apply Hx | apply Hq ]; fsetdec.
  - intros l P _ T IHT R IHR Hx Hq. refine (conj _ (conj _ _)).
    + destruct P; try exact I. cbn [ftv_typ] in Hx. exact (proj2 (Hx a ltac:(fsetdec))).
    + apply IHT; intros; first [ apply Hx | apply Hq ]; fsetdec.
    + apply IHR; intros; first [ apply Hx | apply Hq ]; fsetdec.
Qed.

Definition presok (C : atom -> Prop) (P : typ) : Prop :=
  match P with typ_Var p => C p | _ => True end.

(* What the image of a type satisfies, from what each atom's image does. *)
Lemma tok_ap : forall (A B C A' B' C' : atom -> Prop) s,
  (forall x, A x -> tok A' B' C' (sT s x)) -> (forall q, B q -> rok A' B' C' (sR s q)) ->
  (forall p, C p -> presok C' (sT s p)) ->
  (forall T, tok A B C T -> tok A' B' C' (apT s T)) /\ (forall R, rok A B C R -> rok A' B' C' (apR s R)).
Proof.
  intros A B C A' B' C' s Hx Hq Hp. apply typ_row_mutind; cbn [tok rok]; try (intros; exact I).
  - intros X IHA Y IHB [H1 H2]. exact (conj (IHA H1) (IHB H2)).
  - intros R IH H. exact (IH H).
  - intros x H. exact (Hx x H).
  - intros w X IH H. exact (IH H).
  - intros r H. exact (Hq r H).
  - intros l T IHT R IHR [H1 H2]. rewrite apR_Ext. exact (conj (IHT H1) (IHR H2)).
  - intros l P _ T IHT R IHR (H0 & H1 & H2). rewrite apR_Maybe. refine (conj _ (conj (IHT H1) (IHR H2))).
    destruct P; try exact I. exact (Hp a H0).
Qed.
