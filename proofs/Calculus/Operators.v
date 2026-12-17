(* Base-type operators. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Compare_dec.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Types.
Require Import Goat.Calculus.Values.

(* ================================================================== *)
(* Base-type operators (ADR 0017, ADR 0036).                            *)
(* An [Int] is a signed 64-bit integer: an arithmetic result outside the *)
(* range is a trap, as in the compiler.  A [Float] is opaque: a decimal  *)
(* value [e_dec d] carries a payload no rule reads, and each Float       *)
(* operation relates its operands to every Float (a comparison, to every  *)
(* Bool).  A property of that relation holds for any function a compiler  *)
(* might compute, so IEEE rounding, infinities and NaN need no model.    *)
(* ================================================================== *)

(* What an operator does, by its row in ADR 0017. *)
Inductive bop_kind : Set := k_ring | k_quot | k_whole | k_cmp.

Definition kind (o : bop) : bop_kind :=
  match o with
  | bop_add | bop_sub | bop_mul => k_ring
  | bop_div => k_quot
  | bop_fdiv | bop_rem => k_whole
  | bop_lt | bop_lte | bop_gt | bop_gte | bop_eq | bop_ne => k_cmp
  end.

Lemma kind_cmp_dec : forall o, kind o = k_cmp \/ kind o <> k_cmp.
Proof. intros o. destruct (kind o); first [ left; reflexivity | right; discriminate ]. Qed.

(* [+ - *] over the integers; meaningful when [kind o = k_ring]. *)
Definition ring_Z (o : bop) (a b : znum) : znum :=
  match o with
  | bop_add => z_add a b
  | bop_sub => z_sub a b
  | _ => z_mul a b
  end.

(* [//] floors and [%] takes the sign of the divisor (Z.div and Z.modulo do
   both); meaningful when [kind o = k_whole] and the divisor is not zero. *)
Definition whole_Z (o : bop) (a b : znum) : znum :=
  match o with
  | bop_fdiv => z_div a b
  | _ => z_mod a b
  end.

(* Which comparison results satisfy a comparison operator. *)
Definition cmp_holds (o : bop) (c : comparison) : bool :=
  match o, c with
  | bop_lt, Lt => true
  | bop_lte, (Lt | Eq) => true
  | bop_gt, Gt => true
  | bop_gte, (Gt | Eq) => true
  | bop_eq, Eq => true
  | bop_ne, (Lt | Gt) => true
  | _, _ => false
  end.

(* Strings order bytewise, and a prefix comes first (ADR 0036). *)
Fixpoint str_compare (p q : list nat) {struct p} : comparison :=
  match p, q with
  | nil, nil => Eq
  | nil, _ :: _ => Lt
  | _ :: _, nil => Gt
  | a :: p', b :: q' =>
      match Nat.compare a b with
      | Eq => str_compare p' q'
      | c => c
      end
  end.

(* [false] orders before [true] (ADR 0036). *)
Definition bool_compare (a b : bool) : comparison :=
  match a, b with
  | false, true => Lt
  | true, false => Gt
  | _, _ => Eq
  end.

Definition of_bool (b : bool) : exp := if b then e_true else e_false.

Definition val_bool (v : exp) : option bool :=
  match v with
  | e_true => Some true
  | e_false => Some false
  | _ => None
  end.

(* A Float value may be a numeral: a whole-number literal is typed at any
   [Literal] type, [Float] included.  Two numerals step as [Int]s; a Float
   operation is the case where one operand is a decimal. *)
Inductive fl_pair : exp -> exp -> Prop :=
 | fp_dd : forall x y, fl_pair (e_dec x) (e_dec y)
 | fp_dn : forall x n, fl_pair (e_dec x) (e_num n)
 | fp_nd : forall n y, fl_pair (e_num n) (e_dec y).

#[export] Hint Constructors fl_pair : core.

Fixpoint ins_label (l : label) (ls : list label) : list label :=
  match ls with
  | nil => l :: nil
  | l' :: ls' =>
      if Nat.ltb l l' then l :: ls
      else if Nat.eqb l l' then ls
      else l' :: ins_label l ls'
  end.

Fixpoint sort_labels (ls : list label) : list label :=
  match ls with
  | nil => nil
  | l :: ls' => ins_label l (sort_labels ls')
  end.

(* The labels of a record, each once, in ascending order. *)
Definition rec_labels (fs : fields) : list label := sort_labels (fs_labels fs).

(* The three-way result of comparing two values (ADR 0036).  Two records
   compare field by field in label order, each label read as its first field
   in either record, so the order the fields are written in does not matter.
   Two tags of one group compare by position in the declaration, then by
   payload; a [fold] compares as what it folds.  A Float inside a value relates to every result: a NaN's place is not
   modelled. *)
Inductive cmp_rel : exp -> exp -> comparison -> Prop :=
 | cr_int : forall a b, cmp_rel (e_num a) (e_num b) (z_cmp a b)
 | cr_float : forall x y c, fl_pair x y -> cmp_rel x y c
 | cr_str : forall p q, cmp_rel (e_str p) (e_str q) (str_compare p q)
 | cr_bool : forall x y a b,
     val_bool x = Some a -> val_bool y = Some b -> cmp_rel x y (bool_compare a b)
 | cr_unit : cmp_rel e_unit e_unit Eq
 | cr_fold : forall v1 v2 c, cmp_rel v1 v2 c -> cmp_rel (e_fold v1) (e_fold v2) c
 | cr_con_eq : forall w tg v1 v2 c,
     cmp_rel v1 v2 c -> cmp_rel (e_con w tg v1) (e_con w tg v2) c
 | cr_con_lt : forall w tg1 tg2 v1 v2,
     tg1 < tg2 -> cmp_rel (e_con w tg1 v1) (e_con w tg2 v2) Lt
 | cr_con_gt : forall w tg1 tg2 v1 v2,
     tg2 < tg1 -> cmp_rel (e_con w tg1 v1) (e_con w tg2 v2) Gt
 | cr_rec : forall fs1 fs2 c,
     cr_fields (rec_labels fs1) fs1 fs2 c -> cmp_rel (e_rec fs1) (e_rec fs2) c
with cr_fields : list label -> fields -> fields -> comparison -> Prop :=
 | cf_nil : forall fs1 fs2, cr_fields nil fs1 fs2 Eq
 | cf_eq : forall l ls fs1 fs2 v1 v2 c,
     lookup_first l fs1 = Some v1 -> lookup_first l fs2 = Some v2 ->
     cmp_rel v1 v2 Eq -> cr_fields ls fs1 fs2 c -> cr_fields (l :: ls) fs1 fs2 c
 | cf_ne : forall l ls fs1 fs2 v1 v2 c,
     lookup_first l fs1 = Some v1 -> lookup_first l fs2 = Some v2 ->
     cmp_rel v1 v2 c -> c <> Eq -> cr_fields (l :: ls) fs1 fs2 c.

#[export] Hint Constructors cmp_rel cr_fields : core.

(* What an operator computes from two values.  A relation, because a Float
   operation is unspecified: any Float, or for a comparison any Bool.  Every
   Int case has one answer, and none when the divisor is zero or the result
   leaves the 64-bit range (those trap, see [bin_trap]). *)
Inductive bin_step : bop -> exp -> exp -> exp -> Prop :=
 | bs_ring_int : forall o a b,
     kind o = k_ring -> in_int (ring_Z o a b) = true ->
     bin_step o (e_num a) (e_num b) (e_num (ring_Z o a b))
 | bs_whole : forall o a b,
     kind o = k_whole -> z_is_zero b = false -> in_int (whole_Z o a b) = true ->
     bin_step o (e_num a) (e_num b) (e_num (whole_Z o a b))
 | bs_float : forall o x y d,
     (kind o = k_ring \/ kind o = k_quot) -> fl_pair x y ->
     bin_step o x y (e_dec d)
 | bs_whole_float : forall o x y d,
     kind o = k_whole -> fl_pair x y -> bin_step o x y (e_dec d)
 | bs_quot_num : forall o a b d,
     kind o = k_quot -> bin_step o (e_num a) (e_num b) (e_dec d)
 | bs_cmp_float : forall o x y c,
     kind o = k_cmp -> fl_pair x y -> bin_step o x y (of_bool c)
 | bs_cmp : forall o a b c,
     kind o = k_cmp -> cmp_rel a b c ->
     bin_step o a b (of_bool (cmp_holds o c)).

(* Why a program stops: the defined runtime errors of the fragment. *)
Inductive trap_kind : Set := trap_div_zero | trap_overflow | trap_host.

Inductive bin_trap : bop -> exp -> exp -> trap_kind -> Prop :=
 | bt_div_zero : forall o a b,
     kind o = k_whole -> z_is_zero b = true ->
     bin_trap o (e_num a) (e_num b) trap_div_zero
 | bt_ring_overflow : forall o a b,
     kind o = k_ring -> in_int (ring_Z o a b) = false ->
     bin_trap o (e_num a) (e_num b) trap_overflow
 | bt_whole_overflow : forall o a b,
     kind o = k_whole -> z_is_zero b = false -> in_int (whole_Z o a b) = false ->
     bin_trap o (e_num a) (e_num b) trap_overflow.

(* The types an operator accepts, and what it gives (ADR 0017, ADR 0036):
   [+ - * // %] are generic: they take two operands of one type that is
   [Numeric] in the kinding environment, a [Numeric] variable included; [/]
   takes two Floats and gives a Float; a comparison takes two of one type
   that is [Eq], and gives a Bool.  An [Int] [//] or [%] traps on a zero
   divisor; a [Float] one is unspecified like any Float operation, so IEEE's
   infinity and NaN fit.  The checker accepts an Int where a Float is wanted;
   elaboration inserts [e_tofloat] there, so the calculus has no mixed
   signature. *)
Inductive bin_sig : denv -> bop -> typ -> typ -> typ -> Prop :=
 | sig_ring : forall D o A,
     kind o = k_ring -> sat D k_Numeric A -> bin_sig D o A A A
 | sig_quot : forall D A, sat D k_Quot A -> bin_sig D bop_div A A A
 | sig_whole : forall D o A,
     kind o = k_whole -> sat D k_Numeric A -> bin_sig D o A A A
 | sig_cmp : forall D o B,
     kind o = k_cmp -> sat D k_Eq B -> bin_sig D o B B typ_Bool.

Lemma sig_quot_float : forall D, bin_sig D bop_div typ_Float typ_Float typ_Float.
Proof. intros D. apply sig_quot. exact I. Qed.

Lemma finer_trans : forall k1 k2 k3, finer k1 k2 -> finer k2 k3 -> finer k1 k3.
Proof.
  intros k1 k2 k3 H1 H2. destruct k1, k2, k3;
    first [ apply finer_refl | apply finer_any | (apply finer_lit; discriminate)
          | apply finer_numeric_eq | apply finer_quot_numeric | apply finer_quot_eq
          | (exfalso; inversion H1; subst; congruence)
          | (exfalso; inversion H2; subst; congruence) ].
Qed.

Lemma finer_eqany : forall k k', finer k' k ->
  (k' = k_Any \/ k' = k_Eq) -> (k = k_Any \/ k = k_Eq).
Proof.
  intros k k' Hf H. destruct k, k'; try (inversion Hf; fail);
    first [ (left; reflexivity) | (right; reflexivity) | (destruct H as [H|H]; discriminate) ].
Qed.

Lemma finer_anyonly : forall k k', finer k' k -> k' = k_Any -> k = k_Any.
Proof. intros k k' Hf H. subst. inversion Hf; reflexivity. Qed.

Lemma sat_finer_mut : forall D,
  (forall T k k', finer k' k -> sat D k' T -> sat D k T) /\
  (forall R k k', finer k' k -> rsat D k' R -> rsat D k R).
Proof.
  intros D. apply typ_row_mutind; simpl.
  - intros k k' Hf H. destruct k; try exact I; destruct k'; simpl in H;
      first [ contradiction | (exfalso; inversion Hf; subst; congruence) ].
  - intros k k' Hf _. exact I.
  - intros k k' Hf. apply finer_eqany. exact Hf.
  - intros k k' Hf. apply finer_eqany. exact Hf.
  - intros k k' Hf. apply finer_eqany. exact Hf.
  - intros T1 _ T2 _ k k' Hf. apply finer_anyonly. exact Hf.
  - intros R H k k' Hf. destruct k, k'; try (inversion Hf; fail);
      first [ (intros _; exact I) | (intros H0; contradiction) | exact (H _ _ Hf) ].
  - intros a k k' Hf H. eapply finer_trans; eassumption.
  - intros i k k' Hf. apply finer_eqany. exact Hf.
  - intros T IH k k' Hf. destruct k, k'; try (inversion Hf; fail);
      first [ (intros _; exact I) | (intros H0; contradiction) | exact (IH _ _ Hf) ].
  - intros w T _ k k' Hf. destruct k, k'; try (inversion Hf; fail);
      first [ (intros _; exact I) | (intros H0; contradiction) | (intros H0; exact H0) ].
  - intros k k' Hf _. exact I.
  - intros r k k' Hf H. eapply finer_trans; eassumption.
  - intros l T H R H0 k k' Hf [H1 H2]. split; [ eapply H; eassumption | eapply H0; eassumption ].
  - intros l P _ T IHT R IHR k k' Hf [HA HB]. split;
      [ destruct HA as [HA|HA]; [ left; exact HA | right; exact (IHT _ _ Hf HA) ]
      | exact (IHR _ _ Hf HB) ].
Qed.

Lemma sat_finer : forall D k k' T, finer k' k -> sat D k' T -> sat D k T.
Proof. intros D k k' T Hf H. exact (proj1 (sat_finer_mut D) T k k' Hf H). Qed.

(* A kind-respecting substitution keeps a type within its sort. *)
Lemma sat_ap_mut : forall D D' st sr,
  kres D D' st -> rkres D D' sr ->
  (forall T, (forall k, sat D k T -> sat D' k (ap_typ st sr T)) /\
             (forall w j, spine_sat D w j T -> spine_sat D' w j (ap_typ st sr T))) /\
  (forall R k, rsat D k R -> rsat D' k (ap_row st sr R)).
Proof.
  intros D D' st sr Hk Hr. apply typ_row_mutind; simpl; intros.
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - destruct H as [H1 _], H0 as [_ H0]. split; [ intros; assumption | ].
    intros w j [Hu Hs]. split; [ intros Hc; exact (H1 k_Eq (Hu Hc)) | exact (H0 w (S j) Hs) ].
  - split; [ | intros; contradiction ]. intros k. destruct k; simpl;
      first [ (intros _; exact I) | (intros HH; contradiction) | exact (H _) ].
  - split; [ intros k Hs; eapply sat_finer; [ exact Hs | apply Hk ] | intros; contradiction ].
  - split; intros; first [ assumption | contradiction ].
  - split; [ | intros; contradiction ]. intros k Hs. destruct k; try exact I; try contradiction.
    exact (proj1 H k_Eq Hs).
  - split; [ | intros; contradiction ]. intros k Hs. destruct k; try exact I; try contradiction.
    exact (proj2 H w 0 Hs).
  - exact I.
  - exact (proj2 (sat_finer_mut D') (sr r) k _ H (proj1 (Hr r))).
  - destruct H1 as [H1 H2]. split; [ exact (proj1 H k H1) | exact (H0 k H2) ].
  - destruct H2 as [[Hp|Hs] Hq]; split; [ left; rewrite Hp; reflexivity | exact (H1 k Hq)
                                         | right; exact (proj1 H0 k Hs) | exact (H1 k Hq) ].
Qed.

Lemma sat_ap : forall D D' k T st sr,
  kres D D' st -> rkres D D' sr -> sat D k T -> sat D' k (ap_typ st sr T).
Proof. intros. eapply (proj1 (proj1 (sat_ap_mut D D' st sr H H0) T)); eassumption. Qed.

Lemma sat_any : forall D T, sat D k_Any T.
Proof.
  intros D T. destruct T; simpl;
    first [ exact I | reflexivity | (left; reflexivity) | apply finer_any ].
Qed.

Lemma rsat_any : forall D R, rsat D k_Any R.
Proof.
  intros D R. induction R; simpl; auto using sat_any, finer_any.
Qed.

(* Every row variable of [R] has the kind the row-variable kind [rk_any]
   says, so an environment that gives every row variable that kind lets any
   row satisfy it. *)
Lemma rkok_any : forall D R, rkok D rk_any R.
Proof.
  intros D R. split; [ apply rsat_any | intros l H; discriminate H ].
Qed.

Lemma rkok_self : forall D r, rkok D (drk D r) (row_Var r).
Proof.
  intros D r. split; [ simpl; apply finer_refl | intros l H; simpl; exact H ].
Qed.

(* A row that lacks a label still lacks it after a substitution that respects
   the row variables' kinds. *)
Lemma rlacksD_ap_mut : forall (D D' : denv) (st : tsub) (sr : rsub) (l : label),
  rkres D D' sr ->
  (forall T : typ, True) /\
  (forall R, rlacksD D l R = true -> rlacksD D' l (ap_row st sr R) = true).
Proof.
  intros D D' st sr l Hr.
  apply typ_row_mutind; simpl; intros; try exact I; try discriminate; auto.
  - exact (proj2 (Hr r) l H).
  - apply Bool.andb_true_iff in H1 as [H1 H2]. rewrite H1. auto.
  - destruct (Nat.eqb l l0).
    + apply Bool.andb_true_iff in H2 as [H2 H3].
      match type of H2 with is_abs ?P = true => destruct P; try discriminate H2 end.
      simpl. auto.
    + auto.
Qed.

Lemma rlacksD_ap : forall D D' st sr l R,
  rkres D D' sr -> rlacksD D l R = true -> rlacksD D' l (ap_row st sr R) = true.
Proof. intros. apply (proj2 (rlacksD_ap_mut D D' st sr l H)); auto. Qed.

Lemma rkok_ap : forall (D D' : denv) (st : tsub) (sr : rsub) (K : rkind) (R : row),
  kres D D' st -> rkres D D' sr -> rkok D K R -> rkok D' K (ap_row st sr R).
Proof.
  intros D D' st sr K R Hk Hr [H1 H2]. split.
  - exact (proj2 (sat_ap_mut D D' st sr Hk Hr) R _ H1).
  - intros l Hl. eapply rlacksD_ap; [ exact Hr | apply H2; exact Hl ].
Qed.

(* A closed record of [Float]s has no variables to substitute. *)
Lemma fsat_ap_mut : forall st sr,
  (forall T, fsat T -> ap_typ st sr T = T) /\
  (forall R, rfsat R -> ap_row st sr R = R).
Proof.
  intros st sr. apply typ_row_mutind; simpl; intros; try contradiction; try reflexivity.
  - rewrite H by assumption. reflexivity.
  - destruct H1 as [H1 H2]. rewrite H by assumption. rewrite H0 by assumption. reflexivity.
Qed.

(* The signature of an operator at the substituted types. *)
Lemma bin_sig_ap : forall D D' o A B R st sr,
  kres D D' st -> rkres D D' sr -> bin_sig D o A B R ->
  bin_sig D' o (ap_typ st sr A) (ap_typ st sr B) (ap_typ st sr R).
Proof.
  intros D D' o A B R st sr Hk Hr H.
  destruct H; simpl.
  - apply sig_ring; [ assumption | eapply sat_ap; eassumption ].
  - apply sig_quot. eapply sat_ap; eassumption.
  - apply sig_whole; [ assumption | eapply sat_ap; eassumption ].
  - apply sig_cmp; [ assumption | eapply sat_ap; eassumption ].
Qed.
