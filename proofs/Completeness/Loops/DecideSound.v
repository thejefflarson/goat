(* The decision procedure of Completeness/Loops/Decide.v is sound: every union it makes is
   a [gsimT]/[gsimR] fact of the equations it was given (S2 of 7.8bf).

   A node denotes the term its trie key spells, read through the terms its
   child nodes denote ([ndT]/[ndR]).  The invariant [Inv] says every parent
   edge, every recorded shape and every queued pair is a [gsim] fact between
   denoted terms, so two nodes with one root denote [gsim]-equal terms. *)

Require Stdlib.FSets.FMapPositive.
Require Import Metalib.Metatheory.
Require Import Stdlib.Lists.List.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Completeness.Loops.Equations.
Require Import Goat.Completeness.Loops.Free.
Require Import Goat.Completeness.Loops.Decide.
Require Stdlib.PArith.Pnat.
Import ListNotations.

Ltac dex := repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end.
Ltac gex := repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end.

(* ------------------------------------------------------------------ *)
(* Tries                                                                *)
(* ------------------------------------------------------------------ *)

Lemma tfind_empty : forall k, tfind k tempty = None.
Proof. intros [|x k]; [ reflexivity | cbn; rewrite PM.gempty; reflexivity ]. Qed.

Lemma tfind_tadd : forall k' k v t,
  tfind k (tadd k' v t) = if list_eq_dec Pos.eq_dec k k' then Some v else tfind k t.
Proof.
  induction k' as [|x k' IH]; intros k v [w m].
  - destruct k as [|y k]; reflexivity.
  - destruct k as [|y k]; [ reflexivity | ]. cbn [tadd tfind].
    destruct (Pos.eq_dec y x) as [->|Hne].
    + rewrite PM.gss, IH.
      destruct (list_eq_dec Pos.eq_dec k k') as [->|Hk];
        destruct (list_eq_dec Pos.eq_dec (x :: k') (x :: k')) as [_|C]; try congruence;
        destruct (list_eq_dec Pos.eq_dec (x :: k) (x :: k')) as [C|_]; try congruence.
      destruct (PM.find x m); [ reflexivity | apply tfind_empty ].
    + rewrite PM.gso by exact Hne.
      destruct (list_eq_dec Pos.eq_dec (y :: k) (x :: k')) as [C|_]; [ congruence | reflexivity ].
Qed.

(* ------------------------------------------------------------------ *)
(* What a node denotes                                                  *)
(* ------------------------------------------------------------------ *)

Fixpoint ndT (t : trie) (i : positive) (A : gty) {struct A} : Prop :=
  match A with
  | gt_Int => tfind [pn 1] t = Some i
  | gt_Float => tfind [pn 2] t = Some i
  | gt_Bool => tfind [pn 3] t = Some i
  | gt_Unit => tfind [pn 4] t = Some i
  | gt_String => tfind [pn 5] t = Some i
  | gt_Arrow A B => exists a b, tfind [pn 6; a; b] t = Some i /\ ndT t a A /\ ndT t b B
  | gt_Record R => exists r, tfind [pn 7; r] t = Some i /\ ndR t r R
  | gt_Var p => tfind (pn 8 :: pos_key p) t = Some i
  | gt_Grp w A => exists a, tfind (pn 9 :: a :: gdecl_key w) t = Some i /\ ndT t a A
  | gfld R l => exists r, tfind [pn 10; r; pn l] t = Some i /\ ndR t r R
  | gpres R l => exists r, tfind [pn 11; r; pn l] t = Some i /\ ndR t r R
  end
with ndR (t : trie) (i : positive) (R : grow) {struct R} : Prop :=
  match R with
  | gw_Empty => tfind [pn 12] t = Some i
  | gw_Var p => tfind (pn 13 :: pos_key p) t = Some i
  | gw_Ext l T R => exists a r, tfind [pn 14; pn l; a; r] t = Some i /\ ndT t a T /\ ndR t r R
  | gw_Maybe l P T R => exists p a r,
      tfind [pn 15; pn l; p; a; r] t = Some i /\ ndT t p P /\ ndT t a T /\ ndR t r R
  | grest R l => exists r, tfind [pn 16; r; pn l] t = Some i /\ ndR t r R
  end.

Scheme gty_ind' := Induction for gty Sort Prop
  with grow_ind' := Induction for grow Sort Prop.
Combined Scheme gty_grow_mutind from gty_ind', grow_ind'.

(* A trie whose values are below [n] and name one key each. *)
Record TW (t : trie) (n : positive) : Prop := {
  tw_lt : forall k i, tfind k t = Some i -> Pos.lt i n;
  tw_inj : forall k1 k2 i, tfind k1 t = Some i -> tfind k2 t = Some i -> k1 = k2 }.

Lemma TW_empty : TW tempty BinNums.xH.
Proof. split; intros *; rewrite tfind_empty; discriminate. Qed.

Lemma TW_add : forall t n k, TW t n -> tfind k t = None -> TW (tadd k n t) (Pos.succ n).
Proof.
  intros t n k [Hlt Hinj] Hk. split.
  - intros k' i. rewrite tfind_tadd. destruct (list_eq_dec Pos.eq_dec k' k).
    + intros [= <-]. apply Pos.lt_succ_diag_r.
    + intros H. apply Hlt in H. eapply Pos.lt_trans; [ exact H | apply Pos.lt_succ_diag_r ].
  - intros k1 k2 i. rewrite !tfind_tadd.
    destruct (list_eq_dec Pos.eq_dec k1 k) as [->|H1];
      destruct (list_eq_dec Pos.eq_dec k2 k) as [->|H2]; auto.
    + intros [= <-] H. apply Hlt in H. exfalso. exact (Pos.lt_irrefl _ H).
    + intros H [= <-]. apply Hlt in H. exfalso. exact (Pos.lt_irrefl _ H).
    + apply Hinj.
Qed.

(* Adding a fresh key keeps every old denotation. *)
Definition sub_decide_sound (t t' : trie) : Prop := forall k i, tfind k t = Some i -> tfind k t' = Some i.

Lemma sub_refl : forall t, sub_decide_sound t t.
Proof. intros t k i H. exact H. Qed.

Lemma sub_trans : forall t1 t2 t3, sub_decide_sound t1 t2 -> sub_decide_sound t2 t3 -> sub_decide_sound t1 t3.
Proof. intros t1 t2 t3 H1 H2 k i H. auto. Qed.

Lemma sub_add : forall t k v, tfind k t = None -> sub_decide_sound t (tadd k v t).
Proof.
  intros t k v Hk k' i H. rewrite tfind_tadd.
  destruct (list_eq_dec Pos.eq_dec k' k) as [->|_]; congruence.
Qed.

Lemma nd_sub : forall t t', sub_decide_sound t t' ->
  (forall A i, ndT t i A -> ndT t' i A) /\ (forall R i, ndR t i R -> ndR t' i R).
Proof.
  intros t t' Hs.
  apply (gty_grow_mutind (fun A => forall i, ndT t i A -> ndT t' i A)
                         (fun R => forall i, ndR t i R -> ndR t' i R));
    cbn [ndT ndR]; intros;
    dex; gex; eauto.
Qed.

Lemma pn_inj : forall a b, pn a = pn b -> a = b.
Proof. exact Pnat.SuccNat2Pos.inj. Qed.

Lemma map_pn_inj : forall xs ys, map pn xs = map pn ys -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys]; cbn; try discriminate; auto.
  intros [= Hx Hr]. apply pn_inj in Hx. f_equal; auto.
Qed.

Lemma counted_inj : forall xs ys r1 r2,
  pn (length xs) :: map pn xs ++ r1 = pn (length ys) :: map pn ys ++ r2 -> xs = ys /\ r1 = r2.
Proof.
  intros xs ys r1 r2 [= Hl Hr]. apply pn_inj in Hl.
  revert ys Hl Hr. induction xs as [|x xs IH]; intros [|y ys]; cbn; try discriminate; auto.
  intros [= Hl] [= Hx Hr]. apply pn_inj in Hx. subst. destruct (IH ys Hl Hr). subst. auto.
Qed.

Lemma concat_counted_inj : forall xss yss,
  concat (map (fun cs => pn (length cs) :: map pn cs) xss)
  = concat (map (fun cs => pn (length cs) :: map pn cs) yss) -> xss = yss.
Proof.
  induction xss as [|xs xss IH]; intros [|ys yss]; cbn; try discriminate; auto.
  intros H. apply counted_inj in H as [-> H]. f_equal; auto.
Qed.

Lemma gdecl_key_inj : forall w w', gdecl_key w = gdecl_key w' -> w = w'.
Proof.
  intros [xs xss] [ys yss] H. unfold gdecl_key in H; cbn [fst snd] in H.
  rewrite <- (app_nil_r (map pn xs)), <- (app_nil_r (map pn ys)), <- !app_assoc in H.
  cbn [app] in H. apply counted_inj in H as [-> H]. apply concat_counted_inj in H. congruence.
Qed.

Lemma pos_key_inj : forall p q, pos_key p = pos_key q -> p = q.
Proof.
  intros [u r] [v r'] H. unfold pos_key in H; cbn [fst snd] in H.
  assert (Hr : r = r' /\ pn (length u) :: map pn u = pn (length v) :: map pn v).
  { destruct r, r'; cbn [role_key app] in H; injection H; intros;
      repeat match goal with Hp : pn _ = pn _ |- _ => apply pn_inj in Hp end;
      subst; try discriminate; auto.
    all: split; [ reflexivity | congruence ]. }
  destruct Hr as [-> Hr]. rewrite <- (app_nil_r (map pn u)), <- (app_nil_r (map pn v)) in Hr.
  apply counted_inj in Hr as [-> _]. reflexivity.
Qed.

Ltac key_clash HW :=
  match goal with
  | H1 : tfind ?k1 ?t = Some ?i, H2 : tfind ?k2 ?t = Some ?i |- _ =>
      let E := fresh "E" in
      pose proof (tw_inj _ _ HW _ _ _ H1 H2) as E; clear H1 H2;
      cbn [pn Pos.of_succ_nat Pos.succ] in E; try (injection E; clear E; intros);
      repeat match goal with
      | Hp : Pos.of_succ_nat _ = Pos.of_succ_nat _ |- _ => apply Pnat.SuccNat2Pos.inj in Hp
      | Hp : pn _ = pn _ |- _ => apply pn_inj in Hp
      | Hp : map pn (fst ?w) ++ _ = map pn (fst ?w') ++ _ |- _ =>
          let Hg := fresh in
          assert (Hg : gdecl_key w = gdecl_key w') by (unfold gdecl_key; congruence);
          clear Hp; apply gdecl_key_inj in Hg
      | Hp : pos_key _ = pos_key _ |- _ => apply pos_key_inj in Hp
      | Hp : gdecl_key _ = gdecl_key _ |- _ => apply gdecl_key_inj in Hp
      end; subst
  end.

Lemma nd_disj : forall t n i A R, TW t n -> ndT t i A -> ndR t i R -> False.
Proof.
  intros t n i A R HW HA HR. destruct A, R; cbn [ndT ndR] in *;
    repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
    key_clash HW; discriminate.
Qed.

Lemma nd_uniq : forall t n, TW t n ->
  (forall A i A', ndT t i A -> ndT t i A' -> A = A') /\
  (forall R i R', ndR t i R -> ndR t i R' -> R = R').
Proof.
  intros t n HW.
  apply (gty_grow_mutind (fun A => forall i A', ndT t i A -> ndT t i A' -> A = A')
                         (fun R => forall i R', ndR t i R -> ndR t i R' -> R = R'));
    intros; match goal with |- _ = ?y => destruct y end;
    cbn [ndT ndR] in *;
    repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
    key_clash HW; try discriminate; f_equal; eauto.
Qed.

Lemma nd_lt : forall t n, TW t n ->
  (forall A i, ndT t i A -> Pos.lt i n) /\ (forall R i, ndR t i R -> Pos.lt i n).
Proof.
  intros t n HW. split; [ intros A i H; destruct A | intros R i H; destruct R ]; cbn [ndT ndR] in H;
    repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
    eapply tw_lt; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* The invariant                                                        *)
(* ------------------------------------------------------------------ *)

Section Inv.

Variable ax : gty -> gty -> Prop.

Definition gs (t : trie) (a b : positive) : Prop :=
  (exists A B, ndT t a A /\ ndT t b B /\ gsimT ax A B) \/
  (exists R R', ndR t a R /\ ndR t b R' /\ gsimR ax R R').

Definition has_decide_sound (t : trie) (a : positive) : Prop := (exists A, ndT t a A) \/ (exists R, ndR t a R).

Definition shok (t : trie) (sh : shape) (A : gty) : Prop :=
  match sh with
  | SHArr a b => exists A1 B1, ndT t a A1 /\ ndT t b B1 /\ gsimT ax A (gt_Arrow A1 B1)
  | SHRec r => exists R, ndR t r R /\ gsimT ax A (gt_Record R)
  | SHGrp k a => exists w A1, k = gdecl_key w /\ ndT t a A1 /\ gsimT ax A (gt_Grp w A1)
  | SHC _ => True
  end.

Definition shsok (t : trie) (i : positive) (shs : list shape) : Prop :=
  forall sh, In sh shs -> exists A, ndT t i A /\ shok t sh A.

Definition dsok (t : trie) (i : positive) (d : desc) : Prop :=
  match d with
  | DTy own => shsok t i own
  | DRow => exists R, ndR t i R
  | DEmpty => ndR t i gw_Empty
  | DExt l a r => exists T R, ndT t a T /\ ndR t r R /\ ndR t i (gw_Ext l T R)
  | DMaybe l p a r => exists P T R, ndT t p P /\ ndT t a T /\ ndR t r R /\ ndR t i (gw_Maybe l P T R)
  end.

Record Inv (s : st) : Prop := {
  i_tw : TW (tr s) (nxt s);
  i_ds : forall i d, PM.find i (ds s) = Some d -> dsok (tr s) i d;
  i_par : forall i j, PM.find i (par s) = Some j -> gs (tr s) i j;
  i_shp : forall i, shsok (tr s) i (shapes_of s i) }.

Definition pairs_ok (t : trie) (ps : list (positive * positive)) : Prop :=
  forall a b, In (a, b) ps -> gs t a b.

Lemma gs_sym : forall t a b, gs t a b -> gs t b a.
Proof.
  intros t a b [(A & B & ? & ? & ?)|(A & B & ? & ? & ?)]; [ left | right ]; do 2 eexists;
    repeat split; eauto using sT_sym, sR_sym.
Qed.

Lemma gs_trans : forall t n a b c, TW t n -> gs t a b -> gs t b c -> gs t a c.
Proof.
  intros t n a b c HW H1 H2. destruct (nd_uniq t n HW) as [UT UR].
  destruct H1 as [(A & B & ? & ? & ?)|(A & B & ? & ? & ?)],
           H2 as [(B' & C & ? & ? & ?)|(B' & C & ? & ? & ?)];
    try solve [ exfalso; eapply (nd_disj t n b); eassumption ].
  - assert (B' = B) by eauto. subst. left. exists A, C. eauto using sT_trans.
  - assert (B' = B) by eauto. subst. right. exists A, C. eauto using sR_trans.
Qed.

Lemma gs_refl : forall t a, has_decide_sound t a -> gs t a a.
Proof.
  intros t a [[A ?]|[R ?]]; [ left | right ]; do 2 eexists; repeat split; eauto using sT_refl, sR_refl.
Qed.

Lemma gs_has : forall t a b, gs t a b -> has_decide_sound t a /\ has_decide_sound t b.
Proof.
  intros t a b [(A & B & ? & ? & ?)|(A & B & ? & ? & ?)]; split; unfold has_decide_sound; eauto.
Qed.

Lemma gs_sub : forall t t' a b, sub_decide_sound t t' -> gs t a b -> gs t' a b.
Proof.
  intros t t' a b Hs H. destruct (nd_sub t t' Hs) as [ST SR].
  destruct H as [(A & B & ? & ? & ?)|(A & B & ? & ? & ?)]; [ left | right ]; eauto 7.
Qed.

Lemma shok_sub : forall t t' sh A, sub_decide_sound t t' -> shok t sh A -> shok t' sh A.
Proof.
  intros t t' sh A Hs H. destruct (nd_sub t t' Hs) as [ST SR].
  destruct sh; cbn [shok] in *;
    dex; gex; eauto.
Qed.

Lemma shsok_sub : forall t t' i shs, sub_decide_sound t t' -> shsok t i shs -> shsok t' i shs.
Proof.
  intros t t' i shs Hs H sh Hin. destruct (H sh Hin) as [A [? ?]].
  destruct (nd_sub t t' Hs) as [ST _]. eauto using shok_sub.
Qed.

Lemma dsok_sub : forall t t' i d, sub_decide_sound t t' -> dsok t i d -> dsok t' i d.
Proof.
  intros t t' i d Hs H. destruct (nd_sub t t' Hs) as [ST SR].
  destruct d; cbn [dsok] in *; eauto using shsok_sub;
    dex; gex; eauto.
Qed.

Lemma pairs_ok_sub : forall t t' ps, sub_decide_sound t t' -> pairs_ok t ps -> pairs_ok t' ps.
Proof. intros t t' ps Hs H a b Hin. eauto using gs_sub. Qed.

End Inv.

(* ------------------------------------------------------------------ *)
(* Interning                                                            *)
(* ------------------------------------------------------------------ *)

Section Steps.

Variable ax : gty -> gty -> Prop.

Notation Inv := (Inv ax).
Notation gs := (gs ax).
Notation dsok := (dsok ax).
Notation pairs_ok := (pairs_ok ax).
Notation shok := (shok ax).

Ltac lift_decide_sound T :=
  repeat match goal with
  | H : ndT ?t1 ?i ?A |- _ =>
      lazymatch t1 with T => fail | _ =>
        let Hs := fresh in assert (Hs : sub_decide_sound t1 T) by (eauto 6 using sub_trans, sub_refl);
        apply (proj1 (nd_sub _ _ Hs)) in H; clear Hs end
  | H : ndR ?t1 ?i ?A |- _ =>
      lazymatch t1 with T => fail | _ =>
        let Hs := fresh in assert (Hs : sub_decide_sound t1 T) by (eauto 6 using sub_trans, sub_refl);
        apply (proj2 (nd_sub _ _ Hs)) in H; clear Hs end
  end.

Lemma intern_step : forall s k d s' i, Inv s -> intern k d s = (s', i) ->
  (forall t', sub_decide_sound (tr s) t' -> tfind k t' = Some (nxt s) -> dsok t' (nxt s) d) ->
  Inv s' /\ sub_decide_sound (tr s) (tr s') /\ tfind k (tr s') = Some i.
Proof.
  intros s k d s' i HI E Hd. unfold intern in E.
  destruct (tfind k (tr s)) as [j|] eqn:Ek.
  - injection E as <- <-. split; [ exact HI | split; [ apply sub_refl | exact Ek ] ].
  - injection E as <- <-. cbn [tr ds par shp nxt].
    assert (Hs : sub_decide_sound (tr s) (tadd k (nxt s) (tr s))) by (apply sub_add; exact Ek).
    assert (Hk : tfind k (tadd k (nxt s) (tr s)) = Some (nxt s))
      by (rewrite tfind_tadd; destruct (list_eq_dec Pos.eq_dec k k); congruence).
    split; [ | split; [ exact Hs | exact Hk ] ].
    destruct HI as [Htw Hds Hpar Hshp]. split; cbn [tr ds par shp nxt].
    + apply TW_add; assumption.
    + intros i d'. destruct (Pos.eq_dec i (nxt s)) as [->|Hne].
      * rewrite PM.gss. intros [= <-]. apply Hd; assumption.
      * rewrite PM.gso by exact Hne. intros H. eapply dsok_sub; eauto.
    + intros i j H. eapply gs_sub; eauto.
    + intros i. unfold shapes_of; cbn [shp]. destruct (Pos.eq_dec i (nxt s)) as [->|Hne].
      * rewrite PM.gss. destruct d; try (intros ? []).
        exact (Hd _ Hs Hk).
      * rewrite PM.gso by exact Hne. eapply shsok_sub; [ exact Hs | apply Hshp ].
Qed.

Lemma iT_ok :
  (forall A s s' i, Inv s -> iT A s = (s', i) -> Inv s' /\ sub_decide_sound (tr s) (tr s') /\ ndT (tr s') i A) /\
  (forall R s s' i, Inv s -> iR R s = (s', i) -> Inv s' /\ sub_decide_sound (tr s) (tr s') /\ ndR (tr s') i R).
Proof.
  apply (gty_grow_mutind
    (fun A => forall s s' i, Inv s -> iT A s = (s', i) -> Inv s' /\ sub_decide_sound (tr s) (tr s') /\ ndT (tr s') i A)
    (fun R => forall s s' i, Inv s -> iR R s = (s', i) -> Inv s' /\ sub_decide_sound (tr s) (tr s') /\ ndR (tr s') i R));
    intros; cbn [iT iR] in *; unfold const in *;
    repeat match goal with
    | H : ?lhs = (_, _) |- _ =>
        lazymatch lhs with
        | iT _ _ => fail
        | iR _ _ => fail
        | intern _ _ _ => fail
        | context [iT ?X ?s0] =>
            let s1 := fresh "s" in let a := fresh "a" in let E := fresh "E" in
            destruct (iT X s0) as [s1 a] eqn:E
        | context [iR ?X ?s0] =>
            let s1 := fresh "s" in let a := fresh "a" in let E := fresh "E" in
            destruct (iR X s0) as [s1 a] eqn:E
        end
    end;
    repeat match goal with
    | E : iT ?X ?s0 = (?s1, ?a), IH : forall s s' i, Inv s -> iT ?X s = (s', i) -> _, HI : Inv ?s0 |- _ =>
        let H1 := fresh "HI" in let H2 := fresh "Hs" in let H3 := fresh "Hn" in
        destruct (IH _ _ _ HI E) as (H1 & H2 & H3); clear E
    | E : iR ?X ?s0 = (?s1, ?a), IH : forall s s' i, Inv s -> iR ?X s = (s', i) -> _, HI : Inv ?s0 |- _ =>
        let H1 := fresh "HI" in let H2 := fresh "Hs" in let H3 := fresh "Hn" in
        destruct (IH _ _ _ HI E) as (H1 & H2 & H3); clear E
    end;
    match goal with
    | E : intern _ _ ?s0 = _, HI : Inv ?s0 |- _ =>
        let H1 := fresh "HI" in let H2 := fresh "Hs" in let H3 := fresh "Hk" in
        edestruct (intern_step _ _ _ _ _ HI E) as (H1 & H2 & H3); clear E
    end.
  all: lazymatch goal with
    | |- forall _ : trie, _ =>
      intros t' Hst Hkt; lift_decide_sound t'; cbn [dsok];
      first [ intros sh [Hsh|[]]; subst sh; cbn [shok];
              match goal with Hk : tfind [_] _ = _ |- _ =>
                first [ exists gt_Int; split; [ exact Hk | exact I ]
                      | exists gt_Float; split; [ exact Hk | exact I ]
                      | exists gt_Bool; split; [ exact Hk | exact I ]
                      | exists gt_Unit; split; [ exact Hk | exact I ]
                      | exists gt_String; split; [ exact Hk | exact I ] ] end
            | intros sh [<-|[]]; cbn [shok]; eexists; split; swap 1 2;
              [ gex; first [ exact I | eassumption | apply sT_refl | reflexivity ] .. | cbn [ndT]; gex; eassumption ]
            | cbn [ndT ndR]; gex; eassumption
            | intros sh []
            | match goal with
              | Hk : tfind (pn 13 :: pos_key ?p) _ = _ |- _ => exists (gw_Var p)
              | Hk : tfind [pn 16; ?a; pn ?l] _ = _, Ha : ndR _ ?a ?R |- _ => exists (grest R l)
              end; cbn [ndR]; gex; eassumption ]
    | |- _ =>
      split; [ assumption | split; [ eauto using sub_trans | lift_decide_sound (tr s'); cbn [ndT ndR]; gex; eassumption ] ]
    end.

Qed.

Definition entry_ok (t : trie) (R : grow) (l : label) (p j : positive) : Prop :=
  exists P J, ndT t p P /\ ndT t j J /\ gsimT ax P (gpres R l) /\ gsimT ax J (gfld R l).

Lemma intern_nil : forall s k s' i, Inv s -> intern k (DTy nil) s = (s', i) ->
  Inv s' /\ sub_decide_sound (tr s) (tr s') /\ tfind k (tr s') = Some i.
Proof. intros. eapply intern_step; eauto. intros t' _ _ sh []. Qed.

Lemma const_ok : forall s c s' i C, Inv s -> const c s = (s', i) ->
  (forall t n, tfind [c] t = Some n -> ndT t n C) ->
  Inv s' /\ sub_decide_sound (tr s) (tr s') /\ ndT (tr s') i C.
Proof.
  intros s c s' i C HI E HC. unfold const in E.
  edestruct (intern_step _ _ _ _ _ HI E) as (? & ? & ?); [ | eauto ].
  intros t' _ Hk sh [<-|[]]. exists C. split; [ eauto | exact I ].
Qed.

Lemma opaque_entry_ok : forall r l s s' p j R, Inv s -> ndR (tr s) r R ->
  opaque_entry r l s = (s', (p, j)) -> Inv s' /\ sub_decide_sound (tr s) (tr s') /\ entry_ok (tr s') R l p j.
Proof.
  intros r l s s' p j R HI HR E. unfold opaque_entry in E.
  destruct (intern _ _ s) as [s1 p1] eqn:E1. destruct (intern _ _ s1) as [s2 j2] eqn:E2.
  injection E as <- <- <-.
  destruct (intern_nil _ _ _ _ HI E1) as (HI1 & Hs1 & Hk1).
  destruct (intern_nil _ _ _ _ HI1 E2) as (HI2 & Hs2 & Hk2).
  split; [ exact HI2 | split; [ eauto using sub_trans | ] ].
  lift_decide_sound (tr s2). exists (gpres R l), (gfld R l). cbn [ndT].
  split; [ | split; [ | split; apply sT_refl ] ]; eexists; split; eauto.
Qed.

Lemma entry_sound : forall f r l s s' p j R, Inv s -> ndR (tr s) r R ->
  entry f r l s = (s', (p, j)) -> Inv s' /\ sub_decide_sound (tr s) (tr s') /\ entry_ok (tr s') R l p j.
Proof.
  induction f as [|f IH]; intros r l s s' p j R HI HR E; cbn [entry] in E;
    [ eapply opaque_entry_ok; eauto | ].
  pose proof (i_tw _ _ HI) as HW. destruct (nd_uniq _ _ HW) as [_ UR].
  destruct (PM.find r (ds s)) as [d|] eqn:Hd; [ | eapply opaque_entry_ok; eauto ].
  pose proof (i_ds _ _ HI _ _ Hd) as Hok.
  destruct d as [own| | |l' a r'|l' pp a r']; cbn [dsok] in Hok;
    try solve [ eapply opaque_entry_ok; eauto ].
  - assert (R = gw_Empty) by eauto. subst R.
    destruct (const _ s) as [s1 b] eqn:E1. destruct (intern _ _ s1) as [s2 j2] eqn:E2.
    injection E as <- <- <-.
    destruct (const_ok _ _ _ _ gt_Bool HI E1) as (HI1 & Hs1 & Hb); [ cbn; auto | ].
    destruct (intern_nil _ _ _ _ HI1 E2) as (HI2 & Hs2 & Hk2).
    split; [ exact HI2 | split; [ eauto using sub_trans | ] ].
    lift_decide_sound (tr s2). exists gt_Bool, (gfld gw_Empty l). cbn [ndT].
    split; [ exact Hb | split; [ eexists; split; eauto | ] ].
    split; [ apply sT_sym, sT_pres_empty | apply sT_refl ].
  - destruct Hok as (T & R' & Ha & Hr' & Hr). assert (R = gw_Ext l' T R') by eauto. subst R.
    destruct (Nat.eqb l l') eqn:El.
    + apply PeanoNat.Nat.eqb_eq in El. subst l'.
      destruct (const _ s) as [s1 u] eqn:E1. injection E as <- <- <-.
      destruct (const_ok _ _ _ _ gt_Unit HI E1) as (HI1 & Hs1 & Hu); [ cbn; auto | ].
      split; [ exact HI1 | split; [ exact Hs1 | ] ].
      lift_decide_sound (tr s1). exists gt_Unit, T. split; [ exact Hu | split; [ exact Ha | ] ].
      split; apply sT_sym; [ apply sT_pres_ext | apply sT_fld_ext ].
    + apply PeanoNat.Nat.eqb_neq in El.
      destruct (IH _ _ _ _ _ _ _ HI Hr' E) as (HI1 & Hs1 & P & J & HP & HJ & GP & GJ).
      split; [ exact HI1 | split; [ exact Hs1 | ] ].
      exists P, J. repeat split; auto; eapply sT_trans; eauto; apply sT_sym;
        [ apply sT_pres_ext_o | apply sT_fld_ext_o ]; exact El.
  - destruct Hok as (P0 & T & R' & Hp & Ha & Hr' & Hr). assert (R = gw_Maybe l' P0 T R') by eauto.
    subst R. destruct (Nat.eqb l l') eqn:El.
    + apply PeanoNat.Nat.eqb_eq in El. subst l'. injection E as <- <- <-.
      split; [ exact HI | split; [ apply sub_refl | ] ].
      exists P0, T. split; [ exact Hp | split; [ exact Ha | ] ].
      split; apply sT_sym; [ apply sT_pres_maybe | apply sT_fld_maybe ].
    + apply PeanoNat.Nat.eqb_neq in El.
      destruct (IH _ _ _ _ _ _ _ HI Hr' E) as (HI1 & Hs1 & P & J & HP & HJ & GP & GJ).
      split; [ exact HI1 | split; [ exact Hs1 | ] ].
      exists P, J. repeat split; auto; eapply sT_trans; eauto; apply sT_sym;
        [ apply sT_pres_maybe_o | apply sT_fld_maybe_o ]; exact El.
Qed.

Lemma find_sound : forall f s a, Inv s -> has_decide_sound (tr s) a -> gs (tr s) a (find f s a).
Proof.
  induction f as [|f IH]; intros s a HI Ha; cbn [find]; [ apply gs_refl; exact Ha | ].
  destruct (PM.find a (par s)) as [j|] eqn:Hj; [ | apply gs_refl; exact Ha ].
  pose proof (i_par _ _ HI _ _ Hj) as Haj.
  eapply gs_trans; [ apply (i_tw _ _ HI) | exact Haj | apply IH; [ exact HI | apply (gs_has _ _ _ _ Haj) ] ].
Qed.

Lemma same_root : forall f s a b, Inv s -> has_decide_sound (tr s) a -> has_decide_sound (tr s) b ->
  find f s a = find f s b -> gs (tr s) a b.
Proof.
  intros f s a b HI Ha Hb E. pose proof (i_tw _ _ HI) as HW.
  pose proof (find_sound f s a HI Ha) as H1. pose proof (find_sound f s b HI Hb) as H2.
  rewrite E in H1. eapply gs_trans; [ exact HW | exact H1 | apply gs_sym; exact H2 ].
Qed.

Lemma entries_sound : forall f a b R R' L s ps s' ps', Inv s ->
  ndR (tr s) a R -> ndR (tr s) b R' -> gsimR ax R R' -> pairs_ok (tr s) ps ->
  fold_left (fun '(s, ps) l =>
    let '(s1, (p1, f1)) := entry f a l s in
    let '(s2, (p2, f2)) := entry f b l s1 in (s2, (p1, p2) :: (f1, f2) :: ps)) L (s, ps) = (s', ps') ->
  Inv s' /\ sub_decide_sound (tr s) (tr s') /\ pairs_ok (tr s') ps'.
Proof.
  intros f a b R R'. induction L as [|l L IH]; intros s ps s' ps' HI Ha Hb HR Hps E; cbn [fold_left] in E.
  - injection E as <- <-. split; [ exact HI | split; [ apply sub_refl | exact Hps ] ].
  - destruct (entry f a l s) as [s1 [p1 f1]] eqn:E1.
    destruct (entry f b l s1) as [s2 [p2 f2]] eqn:E2.
    destruct (entry_sound _ _ _ _ _ _ _ _ HI Ha E1) as (HI1 & Hs1 & P1 & J1 & HP1 & HJ1 & GP1 & GJ1).
    assert (Hb1 : ndR (tr s1) b R') by (lift_decide_sound (tr s1); exact Hb).
    destruct (entry_sound _ _ _ _ _ _ _ _ HI1 Hb1 E2) as (HI2 & Hs2 & P2 & J2 & HP2 & HJ2 & GP2 & GJ2).
    assert (Hs12 : sub_decide_sound (tr s) (tr s2)) by eauto using sub_trans.
    edestruct (IH s2) as (HI3 & Hs3 & Hps3); [ exact HI2 | lift_decide_sound (tr s2); exact Ha | lift_decide_sound (tr s2); exact Hb
      | exact HR | | exact E | ].
    + lift_decide_sound (tr s2). intros x y [Hxy|[Hxy|Hxy]].
      * injection Hxy as <- <-. left. exists P1, P2. repeat split; auto.
        eapply sT_trans; [ exact GP1 | ]. eapply sT_trans; [ | apply sT_sym; exact GP2 ].
        apply sT_pres; exact HR.
      * injection Hxy as <- <-. left. exists J1, J2. repeat split; auto.
        eapply sT_trans; [ exact GJ1 | ]. eapply sT_trans; [ | apply sT_sym; exact GJ2 ].
        apply sT_fld; exact HR.
      * eapply gs_sub; [ exact Hs12 | apply Hps; exact Hxy ].
    + split; [ exact HI3 | split; [ eauto using sub_trans | exact Hps3 ] ].
Qed.

Lemma pos_list_eqb_eq : forall a b, pos_list_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b]; cbn; try discriminate; auto.
  intros H. apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. f_equal; auto.
Qed.

Lemma shok_trans : forall t sh U U', gsimT ax U U' -> shok t sh U -> shok t sh U'.
Proof.
  intros t sh U U' HU H. destruct sh; cbn [shok] in *; dex; gex; eauto using sT_trans, sT_sym.
Qed.


Lemma same_kind_sound : forall t n x y U ps, TW t n -> shok t x U -> shok t y U ->
  same_kind x y = Some ps -> pairs_ok t ps.
Proof.
  intros t n x y U ps HW Hx Hy E. destruct (nd_uniq _ _ HW) as [UT UR].
  destruct x, y; cbn [same_kind shok] in *; try discriminate; dex.
  - injection E as <-. intros u v [Huv|[Huv|[]]]; injection Huv as <- <-; left.
    + do 2 eexists. split; [ eassumption | split; [ eassumption | ] ].
      eapply sT_arrow_l. eapply sT_trans; [ apply sT_sym; eassumption | eassumption ].
    + do 2 eexists. split; [ eassumption | split; [ eassumption | ] ].
      eapply sT_arrow_r. eapply sT_trans; [ apply sT_sym; eassumption | eassumption ].
  - injection E as <-. intros u v [Huv|[]]; injection Huv as <- <-; right.
    do 2 eexists. split; [ eassumption | split; [ eassumption | ] ].
    eapply sR_record. eapply sT_trans; [ apply sT_sym; eassumption | eassumption ].
  - destruct (pos_list_eqb w w0) eqn:Hw; [ | discriminate ]. apply pos_list_eqb_eq in Hw.
    subst. repeat match goal with H : gdecl_key _ = gdecl_key _ |- _ => apply gdecl_key_inj in H end.
    subst.
    injection E as <-. intros u v [Huv|[]]; injection Huv as <- <-; left.
    do 2 eexists. split; [ eassumption | split; [ eassumption | ] ].
    eapply sT_grp_arg. eapply sT_trans; [ apply sT_sym; eassumption | eassumption ].
  - destruct (Pos.eqb c c0); [ | discriminate ]. injection E as <-. intros u v [].
Qed.

Lemma meet_sound : forall t n x U acc ps, TW t n -> shok t x U -> (forall y, In y acc -> shok t y U) ->
  meet x acc = Some ps -> pairs_ok t ps.
Proof.
  intros t n x U. induction acc as [|y acc IH]; intros ps HW Hx Hacc E; cbn [meet] in E; [ discriminate | ].
  destruct (same_kind x y) eqn:Hk.
  - injection E as <-. eapply (same_kind_sound t n x y U); eauto. apply Hacc; left; reflexivity.
  - eapply IH; eauto. intros z Hz; apply Hacc; right; exact Hz.
Qed.

Lemma merge_sound : forall t n U xs acc ps m ps', TW t n ->
  (forall x, In x xs -> shok t x U) -> (forall y, In y acc -> shok t y U) -> pairs_ok t ps ->
  fold_left (fun '(acc, ps) x =>
    match meet x acc with Some ps' => (acc, ps' ++ ps) | None => (x :: acc, ps) end) xs (acc, ps) = (m, ps') ->
  (forall y, In y m -> shok t y U) /\ pairs_ok t ps'.
Proof.
  intros t n U. induction xs as [|x xs IH]; intros acc ps m ps' HW Hxs Hacc Hps E; cbn [fold_left] in E.
  - injection E as <- <-. auto.
  - assert (Hxs' : forall z, In z xs -> shok t z U) by (intros z Hz; apply Hxs; right; exact Hz).
    destruct (meet x acc) as [ps1|] eqn:Em.
    + refine (IH _ _ _ _ HW Hxs' Hacc _ E).
      intros u v Huv. apply in_app_or in Huv as [Huv|Huv]; [ | eauto ].
      eapply (meet_sound t n x U acc); eauto. apply Hxs; left; reflexivity.
    + refine (IH _ _ _ _ HW Hxs' _ Hps E).
      intros z [<-|Hz]; [ apply Hxs; left; reflexivity | auto ].
Qed.

Lemma union_inv : forall s ra rb, Inv s -> gs (tr s) ra rb ->
  Inv (mkS (tr s) (ds s) (PM.add ra rb (par s)) (shp s) (nxt s)).
Proof.
  intros s ra rb [Htw Hds Hpar Hshp] H. split; cbn [tr ds par shp nxt]; auto.
  intros i j. destruct (Pos.eq_dec i ra) as [->|Hne].
  - rewrite PM.gss. intros [= <-]. exact H.
  - rewrite PM.gso by exact Hne. apply Hpar.
Qed.

Lemma is_row_nd : forall s a, Inv s -> is_row s a = true -> exists R, ndR (tr s) a R.
Proof.
  intros s a HI H. unfold is_row in H. destruct (PM.find a (ds s)) as [d|] eqn:Hd; [ | discriminate ].
  pose proof (i_ds _ _ HI _ _ Hd) as Hok. destruct d; cbn [dsok] in Hok; try discriminate; dex; eauto.
Qed.

Lemma shapes_common : forall s ra rb, Inv s -> gs (tr s) ra rb ->
  (shapes_of s ra = nil /\ shapes_of s rb = nil) \/
  exists U, ndT (tr s) rb U /\ (forall x, In x (shapes_of s ra) -> shok (tr s) x U) /\
            (forall y, In y (shapes_of s rb) -> shok (tr s) y U).
Proof.
  intros s ra rb HI H. pose proof (i_tw _ _ HI) as HW. destruct (nd_uniq _ _ HW) as [UT UR].
  destruct H as [(A & B & HA & HB & G)|(R & R' & HR & HR' & G)].
  - right. exists B. split; [ exact HB | split ].
    + intros x Hx. destruct (i_shp _ _ HI ra x Hx) as (A' & HA' & Hok).
      assert (A' = A) by eauto. subst. eapply shok_trans; eauto.
    + intros y Hy. destruct (i_shp _ _ HI rb y Hy) as (B' & HB' & Hok).
      assert (B' = B) by eauto. subst. exact Hok.
  - left. split.
    + destruct (shapes_of s ra) as [|x xs] eqn:E; [ reflexivity | exfalso ].
      destruct (i_shp _ _ HI ra x) as (A' & HA' & _); [ rewrite E; left; reflexivity | ].
      eapply (nd_disj _ _ ra); eauto.
    + destruct (shapes_of s rb) as [|x xs] eqn:E; [ reflexivity | exfalso ].
      destruct (i_shp _ _ HI rb x) as (A' & HA' & _); [ rewrite E; left; reflexivity | ].
      eapply (nd_disj _ _ rb); eauto.
Qed.

Lemma run_sound_decide_sound : forall f L q s, Inv s -> pairs_ok (tr s) q -> Inv (run_decide f L q s).
Proof.
  induction f as [|f IH]; intros L q s HI Hq; cbn [run_decide]; [ exact HI | ].
  destruct q as [|[a b] q']; [ exact HI | ].
  pose proof (i_tw _ _ HI) as HW.
  assert (Hab : gs (tr s) a b) by (apply Hq; left; reflexivity).
  assert (Hq' : pairs_ok (tr s) q') by (intros u v H; apply Hq; right; exact H).
  destruct (gs_has _ _ _ _ Hab) as [Ha Hb].
  assert (Hr : gs (tr s) (Goat.Completeness.Loops.Decide.find (S f) s a) (Goat.Completeness.Loops.Decide.find (S f) s b)).
  { eapply gs_trans; [ exact HW | apply gs_sym, find_sound; auto | ].
    eapply gs_trans; [ exact HW | exact Hab | apply find_sound; auto ]. }
  destruct (Pos.eqb _ _); [ apply IH; auto | ].
  pose proof (union_inv _ _ _ HI Hr) as HI1.
  destruct (is_row s a) eqn:Hrow.
  - destruct (entries _ _ _ _ _) as [s2 ps] eqn:E.
    destruct (is_row_nd _ _ HI Hrow) as [R HR].
    destruct Hab as [(A & B & HA & _ & _)|(R0 & R' & HR0 & HR' & G)];
      [ exfalso; eapply (nd_disj _ _ a); eauto | ].
    destruct (nd_uniq _ _ HW) as [_ UR]. assert (R0 = R) by eauto. subst R0.
    unfold entries in E.
    destruct (entries_sound _ _ _ _ _ _ _ _ _ _ HI1 HR HR' G (fun u v (H : In (u, v) nil) => match H with end) E)
      as (HI2 & Hs2 & Hps).
    apply IH; [ exact HI2 | ]. intros u v H. apply in_app_or in H as [H|H]; [ auto | ].
    eapply gs_sub; [ exact Hs2 | auto ].
  - destruct (merge _ _) as [m ps] eqn:E.
    assert (HM : shsok ax (tr s) (Goat.Completeness.Loops.Decide.find (S f) s b) m /\ pairs_ok (tr s) ps).
    { destruct (shapes_common _ _ _ HI Hr) as [[E1 E2]|(U & HUb & HU1 & HU2)].
      - rewrite E1, E2 in E. cbn in E. injection E as <- <-.
        split; [ intros ? [] | intros ? ? [] ].
      - unfold merge in E.
        destruct (merge_sound _ _ U _ _ _ _ _ HW HU1 HU2 (fun u v (H : In (u, v) nil) => match H with end) E)
          as [Hm Hps].
        split; [ | exact Hps ].
        intros y Hy. exists U. auto. }
    destruct HM as [Hm Hps].
    apply IH.
    + destruct HI1 as [Htw Hds Hpar Hshp]. split; cbn [tr ds par shp nxt]; auto.
      intros i. unfold shapes_of; cbn [shp].
      destruct (Pos.eq_dec i (Goat.Completeness.Loops.Decide.find (S f) s b)) as [->|Hne].
      * rewrite PM.gss. exact Hm.
      * rewrite PM.gso by exact Hne. apply Hshp.
    + intros u v H. apply in_app_or in H as [H|H]; auto.
Qed.

Lemma gsT : forall t n a b A B, TW t n -> gs t a b -> ndT t a A -> ndT t b B -> gsimT ax A B.
Proof.
  intros t n a b A B HW H HA HB. destruct (nd_uniq _ _ HW) as [UT UR].
  destruct H as [(A' & B' & HA' & HB' & G)|(R & R' & HR & HR' & G)].
  - assert (A' = A) by eauto. assert (B' = B) by eauto. subst. exact G.
  - exfalso. eapply (nd_disj _ _ a); eauto.
Qed.

Lemma gsR : forall t n a b R R', TW t n -> gs t a b -> ndR t a R -> ndR t b R' -> gsimR ax R R'.
Proof.
  intros t n a b R R' HW H HR HR'. destruct (nd_uniq _ _ HW) as [UT UR].
  destruct H as [(A & B & HA & HB & G)|(R0 & R0' & HR0 & HR0' & G)].
  - exfalso. eapply (nd_disj _ _ a); eauto.
  - assert (R0 = R) by eauto. assert (R0' = R') by eauto. subst. exact G.
Qed.

Lemma has_T : forall t i A, ndT t i A -> has_decide_sound t i.
Proof. intros. left. eauto. Qed.
Lemma has_R : forall t i R, ndR t i R -> has_decide_sound t i.
Proof. intros. right. eauto. Qed.

Lemma sig_sound : forall f s i j d d' k, Inv s ->
  dsok (tr s) i d -> dsok (tr s) j d' -> signature f s d = Some k -> signature f s d' = Some k ->
  gs (tr s) i j.
Proof.
  intros f s i j d d' k HI Hd Hd' E1 E2. pose proof (i_tw _ _ HI) as HW.
  assert (SR : forall a b, has_decide_sound (tr s) a -> has_decide_sound (tr s) b ->
    Goat.Completeness.Loops.Decide.find f s b = Goat.Completeness.Loops.Decide.find f s a -> gs (tr s) a b)
    by (intros; apply same_root with f; auto).
  destruct d as [[|[a b|r|w a|c] [|]]| | |l a r|l p a r]; cbn [signature] in E1; try discriminate;
  destruct d' as [[|[a' b'|r'|w' a'|c'] [|]]| | |l' a' r'|l' p' a' r']; cbn [signature] in E2; try discriminate;
  rewrite <- E1 in E2; clear E1; unfold pn in E2; cbn [Pos.of_succ_nat Pos.succ] in E2;
  injection E2; clear E2; intros;
  repeat match goal with Hp : Pos.of_succ_nat _ = Pos.of_succ_nat _ |- _ => apply Pnat.SuccNat2Pos.inj in Hp end;
  subst; try discriminate;
  cbn [dsok] in Hd, Hd'.
  - destruct (Hd _ (or_introl eq_refl)) as (A & HA & A1 & B1 & Ha & Hb & G).
    destruct (Hd' _ (or_introl eq_refl)) as (A' & HA' & A1' & B1' & Ha' & Hb' & G').
    left. exists A, A'. split; [ exact HA | split; [ exact HA' | ] ].
    eapply sT_trans; [ exact G | ]. eapply sT_trans; [ | apply sT_sym; exact G' ].
    apply sT_arrow; [ apply (gsT (tr s) (nxt s) a a') | apply (gsT (tr s) (nxt s) b b') ]; eauto using has_T.
  - destruct (Hd _ (or_introl eq_refl)) as (A & HA & R1 & Hr & G).
    destruct (Hd' _ (or_introl eq_refl)) as (A' & HA' & R1' & Hr' & G').
    left. exists A, A'. split; [ exact HA | split; [ exact HA' | ] ].
    eapply sT_trans; [ exact G | ]. eapply sT_trans; [ | apply sT_sym; exact G' ].
    apply sT_record; apply (gsR (tr s) (nxt s) r r'); eauto using has_R.
  - destruct (Hd _ (or_introl eq_refl)) as (A & HA & W & A1 & -> & Ha & G).
    destruct (Hd' _ (or_introl eq_refl)) as (A' & HA' & W' & A1' & Hw & Ha' & G').
    apply gdecl_key_inj in Hw. subst W'.
    left. exists A, A'. split; [ exact HA | split; [ exact HA' | ] ].
    eapply sT_trans; [ exact G | ]. eapply sT_trans; [ | apply sT_sym; exact G' ].
    apply sT_grp; apply (gsT (tr s) (nxt s) a a'); eauto using has_T.
  - destruct Hd as (T & R & Ha & Hr & Hi). destruct Hd' as (T' & R' & Ha' & Hr' & Hj).
    right. do 2 eexists. split; [ exact Hi | split; [ exact Hj | ] ].
    apply sR_ext; [ apply (gsT (tr s) (nxt s) a a') | apply (gsR (tr s) (nxt s) r r') ]; eauto using has_T, has_R.
  - destruct Hd as (P & T & R & Hp & Ha & Hr & Hi). destruct Hd' as (P' & T' & R' & Hp' & Ha' & Hr' & Hj).
    right. do 2 eexists. split; [ exact Hi | split; [ exact Hj | ] ].
    apply sR_maybe; [ apply (gsT (tr s) (nxt s) p p') | apply (gsT (tr s) (nxt s) a a') | apply (gsR (tr s) (nxt s) r r') ];
      eauto using has_T, has_R.
Qed.

Lemma congruent_pairs_sound : forall f s, Inv s -> pairs_ok (tr s) (congruent_pairs f s).
Proof.
  intros f s HI. unfold congruent_pairs.
  assert (Hel : forall i d, In (i, d) (PM.elements (ds s)) -> PM.find i (ds s) = Some d)
    by (intros; apply PM.elements_complete; assumption).
  generalize (PM.elements (ds s)) Hel. clear Hel.
  intros els Hel.
  assert (H : forall T ps, (forall k j, tfind k T = Some j ->
      exists d, PM.find j (ds s) = Some d /\ signature f s d = Some k) -> pairs_ok (tr s) ps ->
    pairs_ok (tr s) (snd (fold_left (fun '(t, ps) '(i, d) =>
      match signature f s d with
      | None => (t, ps)
      | Some k =>
          match tfind k t with
          | Some j => if Pos.eqb (Goat.Completeness.Loops.Decide.find f s i) (Goat.Completeness.Loops.Decide.find f s j) then (t, ps)
                      else (t, (i, j) :: ps)
          | None => (tadd k i t, ps)
          end
      end) els (T, ps)))).
  { induction els as [|[i d] els IH]; intros T ps HT Hps; cbn [fold_left]; [ exact Hps | ].
    assert (Hi : PM.find i (ds s) = Some d) by (apply Hel; left; reflexivity).
    assert (Hel' : forall i d, In (i, d) els -> PM.find i (ds s) = Some d)
      by (intros; apply Hel; right; assumption).
    destruct (signature f s d) as [k|] eqn:Hk; [ | apply IH; auto ].
    destruct (tfind k T) as [j|] eqn:Hj.
    - destruct (Pos.eqb _ _); apply IH; auto.
      intros u v [Huv|Huv]; [ | auto ]. injection Huv as <- <-.
      destruct (HT _ _ Hj) as (d' & Hd' & Hk').
      eapply sig_sound; [ exact HI | apply (i_ds _ _ HI _ _ Hi) | apply (i_ds _ _ HI _ _ Hd') | exact Hk | exact Hk' ].
    - apply IH; auto. intros k' j'. rewrite tfind_tadd.
      destruct (list_eq_dec Pos.eq_dec k' k) as [->|_]; [ intros [= <-]; eauto | apply HT ]. }
  apply H; [ intros k j; rewrite tfind_empty; discriminate | intros u v [] ].
Qed.

Lemma close_sound : forall f g L s, Inv s -> Inv (close f g L s).
Proof.
  intros f g. induction g as [|g IH]; intros L s HI; cbn [close]; [ exact HI | ].
  pose proof (congruent_pairs_sound f s HI) as Hp.
  destruct (congruent_pairs f s) as [|pr ps]; [ exact HI | ].
  apply IH. apply run_sound_decide_sound; assumption.
Qed.

Lemma entry_fold_sound : forall f i R L s, Inv s -> ndR (tr s) i R ->
  Inv (fold_left (fun s l => fst (entry f i l s)) L s) /\
  sub_decide_sound (tr s) (tr (fold_left (fun s l => fst (entry f i l s)) L s)).
Proof.
  intros f i R. induction L as [|l L IH]; intros s HI HR; cbn [fold_left]; [ split; auto using sub_refl | ].
  destruct (entry f i l s) as [s1 [p1 j1]] eqn:E; cbn [fst].
  destruct (entry_sound _ _ _ _ _ _ _ _ HI HR E) as (HI1 & Hs1 & _).
  destruct (IH s1) as [HI2 Hs2]; [ exact HI1 | lift_decide_sound (tr s1); exact HR | ].
  split; [ exact HI2 | eauto using sub_trans ].
Qed.

Lemma all_entries_sound : forall f L s, Inv s ->
  Inv (all_entries f L s) /\ sub_decide_sound (tr s) (tr (all_entries f L s)).
Proof.
  intros f L s0 HI0. unfold all_entries.
  assert (H : forall els s, Inv s -> sub_decide_sound (tr s0) (tr s) ->
    (forall i d, In (i, d) els -> dsok (tr s0) i d) ->
    Inv (fold_left (fun s '(i, d) =>
      match d with
      | DTy _ => s
      | _ => fold_left (fun s l => fst (entry f i l s)) L s
      end) els s) /\
    sub_decide_sound (tr s0) (tr (fold_left (fun s '(i, d) =>
      match d with
      | DTy _ => s
      | _ => fold_left (fun s l => fst (entry f i l s)) L s
      end) els s))).
  { induction els as [|[i d] els IH]; intros s HI Hs Hel; cbn [fold_left]; [ auto | ].
    apply IH; [ | | intros; apply Hel; right; assumption ].
    all: destruct d as [own| | |l a r|l p a r]; try exact HI; try exact Hs.
    all: assert (HR : exists R, ndR (tr s) i R)
          by (pose proof (Hel i _ (or_introl eq_refl)) as Hd; cbn [dsok] in Hd; dex; lift_decide_sound (tr s); eauto).
    all: destruct HR as [R HR]; destruct (entry_fold_sound f i R L s HI HR) as [HIf Hsf].
    all: first [ exact HIf | eauto using sub_trans ]. }
  apply H; [ exact HI0 | apply sub_refl | ].
  intros i d Hin. apply (i_ds _ _ HI0). apply PM.elements_complete. exact Hin.
Qed.

Lemma intern_pairs_sound : forall es s, Inv s -> (forall A B, In (A, B) es -> ax A B) ->
  Inv (fst (intern_pairs es s)) /\ sub_decide_sound (tr s) (tr (fst (intern_pairs es s))) /\
  pairs_ok (tr (fst (intern_pairs es s))) (snd (intern_pairs es s)).
Proof.
  intros es s0 HI0 Hax. unfold intern_pairs.
  assert (H : forall es s ps, Inv s -> sub_decide_sound (tr s0) (tr s) -> pairs_ok (tr s) ps ->
    (forall A B, In (A, B) es -> ax A B) ->
    let r := fold_left (fun '(s, ps) '(A, B) =>
      let (s1, a) := iT A s in let (s2, b) := iT B s1 in (s2, (a, b) :: ps)) es (s, ps) in
    Inv (fst r) /\ sub_decide_sound (tr s0) (tr (fst r)) /\ pairs_ok (tr (fst r)) (snd r)).
  { induction es0 as [|[A B] es0 IH]; intros s ps HI Hs Hps Hes; cbn [fold_left]; [ auto | ].
    destruct (iT A s) as [s1 a] eqn:E1. destruct (iT B s1) as [s2 b] eqn:E2.
    destruct (proj1 iT_ok _ _ _ _ HI E1) as (HI1 & Hs1 & Ha).
    destruct (proj1 iT_ok _ _ _ _ HI1 E2) as (HI2 & Hs2 & Hb).
    apply IH; [ exact HI2 | eauto using sub_trans | | intros; apply Hes; right; assumption ].
    intros u v [Huv|Huv].
    - injection Huv as <- <-. left. exists A, B. split; [ lift_decide_sound (tr s2); exact Ha | split; [ exact Hb | ] ].
      apply sT_ax, Hes. left. reflexivity.
    - apply (gs_sub ax (tr s)); [ eauto using sub_trans | apply Hps; exact Huv ]. }
  apply H; auto using sub_refl. intros u v [].
Qed.

Lemma Inv_st0 : Inv st0.
Proof.
  split; cbn [tr ds par shp nxt st0].
  - exact TW_empty.
  - intros i d. rewrite PM.gempty. discriminate.
  - intros i j. rewrite PM.gempty. discriminate.
  - intros i sh. unfold shapes_of. cbn [st0 shp]. rewrite PM.gempty. intros [].
Qed.

Lemma closure_inv : forall f L es, (forall A B, In (A, B) es -> ax A B) -> Inv (closure f L es).
Proof.
  intros f L es Hax. unfold closure.
  destruct (intern_pairs_sound es st0 Inv_st0 Hax) as (HI1 & _ & Hps).
  destruct (intern_pairs es st0) as [s1 ps]. cbn [fst snd] in *.
  destruct (all_entries_sound f L s1 HI1) as [HI2 Hs2].
  apply close_sound, run_sound_decide_sound; [ exact HI2 | eapply pairs_ok_sub; eauto ].
Qed.

Lemma iT_found :
  (forall A s i, Inv s -> ndT (tr s) i A -> iT A s = (s, i)) /\
  (forall R s i, Inv s -> ndR (tr s) i R -> iR R s = (s, i)).
Proof.
  apply (gty_grow_mutind
    (fun A => forall s i, Inv s -> ndT (tr s) i A -> iT A s = (s, i))
    (fun R => forall s i, Inv s -> ndR (tr s) i R -> iR R s = (s, i)));
    intros; cbn [iT iR ndT ndR] in *; unfold const, intern in *; dex;
    repeat match goal with
    | IH : forall s i, Inv s -> ?nd (tr s) i ?X -> ?g ?X s = (s, i), H : ?nd (tr ?s0) ?j ?X, HI : Inv ?s0 |- _ =>
        rewrite (IH _ _ HI H); clear H
    end;
    repeat match goal with H : tfind _ _ = Some _ |- _ => rewrite H; clear H end; reflexivity.
Qed.

End Steps.

(* Two interned terms the closure puts in one class are [gsim]-equal under
   the equations it was given. *)
Theorem closure_sound : forall f L es A B a b,
  let s := closure f L es in
  ndT (tr s) a A -> ndT (tr s) b B -> Goat.Completeness.Loops.Decide.find f s a = Goat.Completeness.Loops.Decide.find f s b ->
  gsimT (fun A B => In (A, B) es) A B.
Proof.
  intros f L es A B a b s Ha Hb E.
  pose proof (closure_inv _ f L es (fun A B H => H)) as HI.
  apply (gsT _ (tr s) (nxt s) a b); [ apply (i_tw _ _ HI) | | exact Ha | exact Hb ].
  apply (same_root _ f s a b HI); eauto using has_T.
Qed.
