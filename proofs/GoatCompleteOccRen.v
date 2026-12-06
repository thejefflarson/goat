(* Completeness of algorithm W, stage 7.8ba: the presence variables of a renamed type.

   The bind steps' extensions are copies: every old atom's image is a variable or [Float]
   ([RenN]-shaped).  A cycle at the extension through a renamed type is then the image of
   a cycle at the old substitution, and what the cut hypothesis reads is [occ_pres].
   [occ_pres_ren] says each presence variable of [occ_pres b (apT s T)] is the image of a
   presence variable of [occ_pres z T] for an old [z] that [s] sends to [b].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBindE.
Require Import Stdlib.Lists.List.

Section Ren.

Variable s : sub.
Hypothesis Hs : RenShape s.

Lemma ren_var_shape : forall x, apT s (typ_Var x) = typ_Float \/ exists y, apT s (typ_Var x) = typ_Var y.
Proof.
  intros x. destruct (proj1 Hs x) as [[y E]|E]; [ right; exists y; exact E | left; exact E ].
Qed.

Lemma is_abs_ren : forall P, is_abs (apT s P) = is_abs P.
Proof.
  intros P. destruct P as [ | | | | | A B | R | x | i | B | w A ]; try reflexivity.
  destruct (ren_var_shape x) as [E|[y E]]; rewrite E; reflexivity.
Qed.

Lemma ftv_ren1 : forall T b, b `in` ftv_typ (apT s T) -> exists x, x `in` ftv_typ T /\ sT s x = typ_Var b.
Proof.
  intros T b H. unfold apT in H. destruct (ftv_ap_typ _ _ _ _ H) as [[x [Hx Hb]]|[q [_ Hb]]].
  - exists x. refine (conj Hx _). destruct (proj1 Hs x) as [[y E]|E].
    + rewrite E in Hb. simpl in Hb. apply AtomSetFacts.singleton_iff in Hb. rewrite E, Hb. reflexivity.
    + rewrite E in Hb. simpl in Hb. exfalso. fsetdec.
  - destruct (proj2 Hs q) as [q' E]. rewrite E in Hb. simpl in Hb. exfalso. fsetdec.
Qed.

Lemma occ_any_other : forall T b,
  (match T with typ_Arrow _ _ | typ_Record _ | typ_Grp _ _ => False | _ => True end) ->
  occ_any b T = AtomSetImpl.mem b (ftv_typ T).
Proof. intros T b H. destruct T; try reflexivity; contradiction. Qed.

Lemma ren_other : forall T,
  (match T with typ_Arrow _ _ | typ_Record _ | typ_Grp _ _ => False | _ => True end) ->
  match apT s T with typ_Arrow _ _ | typ_Record _ | typ_Grp _ _ => False | _ => True end.
Proof.
  intros T H. destruct T as [ | | | | | A B | R | x | i | B | w A ]; try exact I; try contradiction.
  destruct (ren_var_shape x) as [E|[y E]]; rewrite E; exact I.
Qed.

Lemma ren_other_r : forall T,
  (match T with typ_Arrow _ _ | typ_Record _ => False | _ => True end) ->
  match apT s T with typ_Arrow _ _ | typ_Record _ => False | _ => True end.
Proof.
  intros T H. destruct T as [ | | | | | A B | R | x | i | B | w A ]; try exact I; try contradiction.
  destruct (ren_var_shape x) as [E|[y E]]; rewrite E; exact I.
Qed.

Lemma occ_any_ren_mut :
  (forall T b, occ_any b (apT s T) = true -> exists z, sT s z = typ_Var b /\ occ_any z T = true) /\
  (forall R b, occ_any_row b (apR s R) = true -> exists z, sT s z = typ_Var b /\ occ_any_row z R = true).
Proof.
  apply typ_row_mutind.
  - intros b H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros b H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros b H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros b H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros b H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros A IHA B IHB b H.
    change (apT s (typ_Arrow A B)) with (typ_Arrow (apT s A) (apT s B)) in H.
    cbn [occ_any] in H. apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHA b H) as (z & Ez & Hz). exists z. refine (conj Ez _). cbn [occ_any]. rewrite Hz. reflexivity.
    + destruct (IHB b H) as (z & Ez & Hz). exists z. refine (conj Ez _). cbn [occ_any]. rewrite Hz. apply Bool.orb_true_r.
  - intros R IH b H.
    change (apT s (typ_Record R)) with (typ_Record (apR s R)) in H.
    cbn [occ_any] in H. destruct (IH b H) as (z & Ez & Hz). exists z. exact (conj Ez Hz).
  - intros x b H.
    destruct (ren_var_shape x) as [E|[y E]]; rewrite E in H; cbn in H.
    + exfalso. apply AtomSetFacts.mem_iff in H. cbn in H. fsetdec.
    + apply AtomSetFacts.mem_iff in H. apply AtomSetFacts.singleton_iff in H. subst y.
      exists x. refine (conj E _). cbn. apply AtomSetFacts.mem_iff. fsetdec.
  - intros i b H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros B IH b H.
    rewrite (occ_any_other (apT s (typ_Mu B)) b (ren_other (typ_Mu B) I)) in H.
    apply AtomSetFacts.mem_iff in H. destruct (ftv_ren1 _ _ H) as (x & Hx & E).
    exists x. refine (conj E _). rewrite occ_any_other; [ | exact I ]. apply AtomSetFacts.mem_iff. exact Hx.
  - intros w B IH b H.
    change (apT s (typ_Grp w B)) with (typ_Grp w (apT s B)) in H.
    cbn [occ_any] in H. destruct (IH b H) as (z & Ez & Hz). exists z. exact (conj Ez Hz).
  - intros b H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros r b H. destruct (proj2 Hs r) as [q E]. change (apR s (row_Var r)) with (sR s r) in H.
    rewrite E in H. cbn in H. discriminate H.
  - intros l T IHT R IHR b H. rewrite apR_Ext in H. cbn [occ_any_row] in H.
    apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHT b H) as (z & Ez & Hz). exists z. refine (conj Ez _). cbn [occ_any_row]. rewrite Hz. reflexivity.
    + destruct (IHR b H) as (z & Ez & Hz). exists z. refine (conj Ez _). cbn [occ_any_row]. rewrite Hz. apply Bool.orb_true_r.
  - intros l P IHP T IHT R IHR b H. rewrite apR_Maybe in H. cbn [occ_any_row] in H.
    rewrite is_abs_ren in H. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [Hn H]. destruct (IHT b H) as (z & Ez & Hz). exists z. refine (conj Ez _).
      cbn [occ_any_row]. rewrite Hn, Hz. reflexivity.
    + destruct (IHR b H) as (z & Ez & Hz). exists z. refine (conj Ez _). cbn [occ_any_row]. rewrite Hz. apply Bool.orb_true_r.
Qed.

Lemma var_dec : forall P : typ, (exists x, P = typ_Var x) \/ (forall y, P <> typ_Var y).
Proof.
  intros P. destruct P as [ | | | | | A B | R | x | i | B | w A ];
    first [ (right; intros y E; discriminate E) | (left; exists x; reflexivity) ].
Qed.

Lemma ren_nonvar : forall P, (forall y, P <> typ_Var y) -> forall y, apT s P <> typ_Var y.
Proof.
  intros P H y. destruct P as [ | | | | | A B | R | x | i | B | w A ];
    first [ (exfalso; exact (H x eq_refl)) | (unfold apT; simpl; discriminate) ].
Qed.

Lemma occ_pres_row_nonvar : forall P l T R b, (forall y, P <> typ_Var y) ->
  occ_pres_row b (row_Maybe l P T R) = (if is_abs P then nil else occ_pres b T) ++ occ_pres_row b R.
Proof.
  intros P l T R b H. destruct P as [ | | | | | A B | R0 | x | i | B | w A ];
    first [ reflexivity | (exfalso; exact (H x eq_refl)) ].
Qed.

Lemma occ_pres_ren_mut :
  (forall T b p, In p (occ_pres b (apT s T)) ->
     exists z x, sT s z = typ_Var b /\ sT s x = typ_Var p /\ In x (occ_pres z T)) /\
  (forall R b p, In p (occ_pres_row b (apR s R)) ->
     exists z x, sT s z = typ_Var b /\ sT s x = typ_Var p /\ In x (occ_pres_row z R)).
Proof.
  apply typ_row_mutind.
  - intros b p H. exfalso. change (apT s typ_Unit) with typ_Unit in H. exact H.
  - intros b p H. exfalso. change (apT s typ_Bool) with typ_Bool in H. exact H.
  - intros b p H. exfalso. change (apT s typ_Float) with typ_Float in H. exact H.
  - intros b p H. exfalso. exact H.
  - intros b p H. exfalso. exact H.
  - intros A IHA B IHB b p H.
    change (apT s (typ_Arrow A B)) with (typ_Arrow (apT s A) (apT s B)) in H.
    cbn [occ_pres] in H. apply in_app_or in H as [H|H].
    + destruct (IHA b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
      cbn [occ_pres]. apply in_or_app. left. exact Hx.
    + destruct (IHB b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
      cbn [occ_pres]. apply in_or_app. right. exact Hx.
  - intros R IH b p H.
    change (apT s (typ_Record R)) with (typ_Record (apR s R)) in H.
    cbn [occ_pres] in H. exact (IH b p H).
  - intros x b p H. exfalso. destruct (ren_var_shape x) as [E|[y E]]; rewrite E in H; exact H.
  - intros i b p H. exfalso. exact H.
  - intros B IH b p H. exfalso. exact H.
  - intros w B IH b p H.
    change (apT s (typ_Grp w B)) with (typ_Grp w (apT s B)) in H.
    cbn [occ_pres] in H. exact (IH b p H).
  - intros b p H. exfalso. exact H.
  - intros r b p H. exfalso. destruct (proj2 Hs r) as [q E]. change (apR s (row_Var r)) with (sR s r) in H.
    rewrite E in H. exact H.
  - intros l T IHT R IHR b p H. rewrite apR_Ext in H. cbn [occ_pres_row] in H.
    apply in_app_or in H as [H|H].
    + destruct (IHT b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
      cbn [occ_pres_row]. apply in_or_app. left. exact Hx.
    + destruct (IHR b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
      cbn [occ_pres_row]. apply in_or_app. right. exact Hx.
  - intros l P IHP T IHT R IHR b p H. rewrite apR_Maybe in H.
    destruct (var_dec P) as [[x0 ->]|Hnv].
    + destruct (ren_var_shape x0) as [E|[y E]]; rewrite E in H.
      * cbn [occ_pres_row is_abs] in H. apply in_app_or in H as [H|H].
        -- destruct (IHT b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
           cbn [occ_pres_row]. apply in_or_app. right. apply in_or_app. left. exact Hx.
        -- destruct (IHR b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
           cbn [occ_pres_row]. apply in_or_app. right. apply in_or_app. right. exact Hx.
      * cbn [occ_pres_row] in H. apply in_app_or in H as [H|H].
        -- destruct (occ_any b (apT s T)) eqn:Eo; [ | contradiction ].
           destruct H as [H|H]; [ | contradiction ]. subst y.
           destruct (proj1 occ_any_ren_mut T b Eo) as (z & Ez & Hz).
           exists z, x0. refine (conj Ez (conj E _)).
           cbn [occ_pres_row]. rewrite Hz. apply in_or_app. left. left. reflexivity.
        -- apply in_app_or in H as [H|H].
           ++ destruct (IHT b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
              cbn [occ_pres_row]. apply in_or_app. right. apply in_or_app. left. exact Hx.
           ++ destruct (IHR b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
              cbn [occ_pres_row]. apply in_or_app. right. apply in_or_app. right. exact Hx.
    + rewrite (occ_pres_row_nonvar _ _ _ _ _ (ren_nonvar P Hnv)), is_abs_ren in H.
      apply in_app_or in H as [H|H].
      * destruct (is_abs P) eqn:Ea; [ contradiction | ].
        destruct (IHT b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
        rewrite (occ_pres_row_nonvar _ _ _ _ _ Hnv), Ea. apply in_or_app. left. exact Hx.
      * destruct (IHR b p H) as (z & x & E1 & E2 & Hx). exists z, x. refine (conj E1 (conj E2 _)).
        rewrite (occ_pres_row_nonvar _ _ _ _ _ Hnv). apply in_or_app. right. exact Hx.
Qed.


Lemma frv_ren1 : forall T r, r `in` frv_typ (apT s T) -> exists q, q `in` frv_typ T /\ sR s q = row_Var r.
Proof.
  intros T r H. unfold apT in H. destruct (frv_ap_typ _ _ _ _ H) as [[x [_ Hb]]|[q [Hq Hb]]].
  - exfalso. destruct (proj1 Hs x) as [[y E]|E]; rewrite E in Hb; simpl in Hb; fsetdec.
  - exists q. refine (conj Hq _). destruct (proj2 Hs q) as [q' E]. rewrite E in Hb. simpl in Hb.
    apply AtomSetFacts.singleton_iff in Hb. rewrite E, Hb. reflexivity.
Qed.

Lemma rocc_any_other : forall T r,
  (match T with typ_Arrow _ _ | typ_Record _ => False | _ => True end) ->
  rocc_any r T = AtomSetImpl.mem r (frv_typ T).
Proof. intros T r H. destruct T; try reflexivity; contradiction. Qed.

Lemma rocc_any_ren_mut :
  (forall T r, rocc_any r (apT s T) = true -> exists q, sR s q = row_Var r /\ rocc_any q T = true) /\
  (forall R r, rocc_any_row r (apR s R) = true -> exists q, sR s q = row_Var r /\ rocc_any_row q R = true).
Proof.
  apply typ_row_mutind.
  - intros r H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros r H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros r H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros r H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros r H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros A IHA B IHB r H.
    change (apT s (typ_Arrow A B)) with (typ_Arrow (apT s A) (apT s B)) in H.
    cbn [rocc_any] in H. apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHA r H) as (q & Eq & Hq). exists q. refine (conj Eq _). cbn [rocc_any]. rewrite Hq. reflexivity.
    + destruct (IHB r H) as (q & Eq & Hq). exists q. refine (conj Eq _). cbn [rocc_any]. rewrite Hq. apply Bool.orb_true_r.
  - intros R IH r H.
    change (apT s (typ_Record R)) with (typ_Record (apR s R)) in H.
    cbn [rocc_any] in H. destruct (IH r H) as (q & Eq & Hq). exists q. exact (conj Eq Hq).
  - intros x r H.
    destruct (ren_var_shape x) as [E|[y E]]; rewrite E in H; cbn in H;
      exfalso; apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec.
  - intros i r H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros B IH r H.
    rewrite (rocc_any_other (apT s (typ_Mu B)) r (ren_other_r (typ_Mu B) I)) in H.
    apply AtomSetFacts.mem_iff in H. destruct (frv_ren1 _ _ H) as (q & Hq & E).
    exists q. refine (conj E _). rewrite rocc_any_other; [ | exact I ]. apply AtomSetFacts.mem_iff. exact Hq.
  - intros w B IH r H.
    rewrite (rocc_any_other (apT s (typ_Grp w B)) r (ren_other_r (typ_Grp w B) I)) in H.
    apply AtomSetFacts.mem_iff in H. destruct (frv_ren1 _ _ H) as (q & Hq & E).
    exists q. refine (conj E _). rewrite rocc_any_other; [ | exact I ]. apply AtomSetFacts.mem_iff. exact Hq.
  - intros r H. unfold apT in H. cbn in H. exfalso. first [ discriminate H | (apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec) ].
  - intros q r H. destruct (proj2 Hs q) as [q' E]. change (apR s (row_Var q)) with (sR s q) in H.
    rewrite E in H. cbn in H. apply AtomSetFacts.mem_iff in H. apply AtomSetFacts.singleton_iff in H. subst q'.
    exists q. refine (conj E _). cbn. apply AtomSetFacts.mem_iff. fsetdec.
  - intros l T IHT R IHR r H. rewrite apR_Ext in H. cbn [rocc_any_row] in H.
    apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHT r H) as (q & Eq & Hq). exists q. refine (conj Eq _). cbn [rocc_any_row]. rewrite Hq. reflexivity.
    + destruct (IHR r H) as (q & Eq & Hq). exists q. refine (conj Eq _). cbn [rocc_any_row]. rewrite Hq. apply Bool.orb_true_r.
  - intros l P IHP T IHT R IHR r H. rewrite apR_Maybe in H. cbn [rocc_any_row] in H.
    rewrite is_abs_ren in H. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [Hn H]. destruct (IHT r H) as (q & Eq & Hq). exists q. refine (conj Eq _).
      cbn [rocc_any_row]. rewrite Hn, Hq. reflexivity.
    + destruct (IHR r H) as (q & Eq & Hq). exists q. refine (conj Eq _). cbn [rocc_any_row]. rewrite Hq. apply Bool.orb_true_r.
Qed.

Lemma rocc_pres_row_nonvar : forall P l T R r, (forall y, P <> typ_Var y) ->
  rocc_pres_row r (row_Maybe l P T R) = (if is_abs P then nil else rocc_pres r T) ++ rocc_pres_row r R.
Proof.
  intros P l T R r H. destruct P as [ | | | | | A B | R0 | x | i | B | w A ];
    first [ reflexivity | (exfalso; exact (H x eq_refl)) ].
Qed.

Lemma rocc_pres_ren_mut :
  (forall T r p, In p (rocc_pres r (apT s T)) ->
     exists q x, sR s q = row_Var r /\ sT s x = typ_Var p /\ In x (rocc_pres q T)) /\
  (forall R r p, In p (rocc_pres_row r (apR s R)) ->
     exists q x, sR s q = row_Var r /\ sT s x = typ_Var p /\ In x (rocc_pres_row q R)).
Proof.
  apply typ_row_mutind.
  - intros r p H. exfalso. exact H.
  - intros r p H. exfalso. exact H.
  - intros r p H. exfalso. exact H.
  - intros r p H. exfalso. exact H.
  - intros r p H. exfalso. exact H.
  - intros A IHA B IHB r p H.
    change (apT s (typ_Arrow A B)) with (typ_Arrow (apT s A) (apT s B)) in H.
    cbn [rocc_pres] in H. apply in_app_or in H as [H|H].
    + destruct (IHA r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
      cbn [rocc_pres]. apply in_or_app. left. exact Hx.
    + destruct (IHB r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
      cbn [rocc_pres]. apply in_or_app. right. exact Hx.
  - intros R IH r p H.
    change (apT s (typ_Record R)) with (typ_Record (apR s R)) in H.
    cbn [rocc_pres] in H. exact (IH r p H).
  - intros x r p H. exfalso. destruct (ren_var_shape x) as [E|[y E]]; rewrite E in H; exact H.
  - intros i r p H. exfalso. exact H.
  - intros B IH r p H. exfalso. exact H.
  - intros w B IH r p H. exfalso. exact H.
  - intros r p H. exfalso. exact H.
  - intros q r p H. exfalso. destruct (proj2 Hs q) as [q' E]. change (apR s (row_Var q)) with (sR s q) in H.
    rewrite E in H. exact H.
  - intros l T IHT R IHR r p H. rewrite apR_Ext in H. cbn [rocc_pres_row] in H.
    apply in_app_or in H as [H|H].
    + destruct (IHT r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
      cbn [rocc_pres_row]. apply in_or_app. left. exact Hx.
    + destruct (IHR r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
      cbn [rocc_pres_row]. apply in_or_app. right. exact Hx.
  - intros l P IHP T IHT R IHR r p H. rewrite apR_Maybe in H.
    destruct (var_dec P) as [[x0 ->]|Hnv].
    + destruct (ren_var_shape x0) as [E|[y E]]; rewrite E in H.
      * cbn [rocc_pres_row is_abs] in H. apply in_app_or in H as [H|H].
        -- destruct (IHT r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
           cbn [rocc_pres_row]. apply in_or_app. right. apply in_or_app. left. exact Hx.
        -- destruct (IHR r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
           cbn [rocc_pres_row]. apply in_or_app. right. apply in_or_app. right. exact Hx.
      * cbn [rocc_pres_row] in H. apply in_app_or in H as [H|H].
        -- destruct (rocc_any r (apT s T)) eqn:Eo; [ | contradiction ].
           destruct H as [H|H]; [ | contradiction ]. subst y.
           destruct (proj1 rocc_any_ren_mut T r Eo) as (q & Eq & Hq).
           exists q, x0. refine (conj Eq (conj E _)).
           cbn [rocc_pres_row]. rewrite Hq. apply in_or_app. left. left. reflexivity.
        -- apply in_app_or in H as [H|H].
           ++ destruct (IHT r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
              cbn [rocc_pres_row]. apply in_or_app. right. apply in_or_app. left. exact Hx.
           ++ destruct (IHR r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
              cbn [rocc_pres_row]. apply in_or_app. right. apply in_or_app. right. exact Hx.
    + rewrite (rocc_pres_row_nonvar _ _ _ _ _ (ren_nonvar P Hnv)), is_abs_ren in H.
      apply in_app_or in H as [H|H].
      * destruct (is_abs P) eqn:Ea; [ contradiction | ].
        destruct (IHT r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
        rewrite (rocc_pres_row_nonvar _ _ _ _ _ Hnv), Ea. apply in_or_app. left. exact Hx.
      * destruct (IHR r p H) as (q & x & E1 & E2 & Hx). exists q, x. refine (conj E1 (conj E2 _)).
        rewrite (rocc_pres_row_nonvar _ _ _ _ _ Hnv). apply in_or_app. right. exact Hx.
Qed.

End Ren.
