(* Row-level fuzzer for the extracted W (unify_tD / unify_rD).

   For random small inputs it runs W, and independently decides unifiability by
   brute force over ground instantiations drawn from a small finite universe,
   comparing under the calculus's equality (teq of nfT normal forms, Ott req
   rules: per-label entry lists in order, Unit presence = present entry, Bool
   presence = absent entry whose field is irrelevant (req_absf), absent entries
   dropped only when the rest lacks the label (req_abs / nfR)).

   Categories:
     UNSOUND        W returns Some but apply(s) T1, apply(s) T2 are not teqD at D'
                    (or s breaks a recorded lack of an input row variable)
     INCOMPLETE     W returns None but a ground unifier exists that satisfies the
                    completeness premises on the input (KR lacks, psA, ld)
     INCOMPLETE_STRICT  as INCOMPLETE, and the unifier also matches the fields of
                    every absent entry that survives normalization (so the refusal
                    cannot be a HeadClashOnly case)
     NOLD           W returns None, a ground unifier exists, but every one breaks
                    ld on the input (outside the theorem's premises)
     NONPRINCIPAL   W returns Some, and some in-premise ground unifier is not an
                    instance of W's answer (observed on the inputs)
*)

open Goat_infer

(* ---------------- atoms and names ---------------- *)

let np_max = 4 and nt_max = 2 and nr_max = 6
let pres k = ea k
let tv k = ea (np_max + k)
let rv k = ea (np_max + nt_max + k)
let n_atoms = np_max + nt_max + nr_max
let atom_index a = (a - 1) / 2
let rv_index a = if a mod 2 = 1 then atom_index a - np_max - nt_max else -1

let name a =
  let i = atom_index a in
  if a mod 2 = 0 then Printf.sprintf "o%d" i
  else if i < np_max then [| "p"; "q"; "z"; "v" |].(i)
  else if i < np_max + nt_max then [| "x"; "y" |].(i - np_max)
  else if i < n_atoms then [| "r"; "s"; "t"; "u"; "w"; "c" |].(i - np_max - nt_max)
  else Printf.sprintf "a%d" i

let lname l = match l with 0 -> "l" | 1 -> "k" | 2 -> "m" | n -> Printf.sprintf "l%d" n

let rec pt = function
  | Typ_Int -> "Int" | Typ_Bool -> "Bool" | Typ_Unit -> "Unit" | Typ_Float -> "Float"
  | Typ_String -> "String" | Typ_Var a -> name a
  | Typ_Arrow (a, b) -> "(" ^ pt a ^ " -> " ^ pt b ^ ")"
  | Typ_Record r -> pr r
  | _ -> "?"
and pr r =
  let rec go acc = function
    | Row_Empty -> (List.rev acc, "")
    | Row_Var a -> (List.rev acc, name a)
    | Row_Ext (l, t, r') -> go ((lname l ^ ": " ^ pt t) :: acc) r'
    | Row_Maybe (l, p, t, r') -> go ((lname l ^ "^" ^ pt p ^ ": " ^ pt t) :: acc) r'
  in
  let ents, tail = go [] r in
  "{" ^ String.concat ", " ents ^ (if tail = "" then "" else "| " ^ tail) ^ "}"
  |> fun s -> if ents <> [] && tail <> "" then
      "{" ^ String.concat ", " ents ^ " | " ^ tail ^ "}" else s

(* ---------------- problems ---------------- *)

type kind = KR of row * row | KT of typ * typ
type prob = { lacks : int list array; (* per row var index *) kind : kind }

let mk_d lacks =
  { dsort = (fun _ -> K_Any);
    drk = (fun a ->
      let i = rv_index a in
      if i >= 0 && i < Array.length lacks then
        { rk_sort = K_Any; rk_lacks = (fun l -> List.mem l lacks.(i)) }
      else rk_any) }

let sides p = match p.kind with
  | KR (r1, r2) -> (Typ_Record r1, Typ_Record r2)
  | KT (t1, t2) -> (t1, t2)

let show p =
  let ls = ref [] in
  Array.iteri (fun i ls_ -> if ls_ <> [] then
    ls := Printf.sprintf "%s lacks %s" (name (rv i)) (String.concat "," (List.map lname ls_)) :: !ls) p.lacks;
  let d = if !ls = [] then "no lacks" else String.concat "; " (List.rev !ls) in
  match p.kind with
  | KR (r1, r2) -> Printf.sprintf "unify_rD  %s  ~  %s   [%s]" (pr r1) (pr r2) d
  | KT (t1, t2) -> Printf.sprintf "unify_tD  %s  ~  %s   [%s]" (pt t1) (pt t2) d

(* ---------------- running W ---------------- *)

let fuel = 4000

let run_w p =
  trace := [];
  let d = mk_d p.lacks in
  match p.kind with
  | KR (r1, r2) -> unify_rD fuel d r1 r2 n_atoms
  | KT (t1, t2) -> unify_tD fuel d t1 t2 n_atoms

(* ---------------- canonical forms ---------------- *)

type cty = CInt | CBool | CUnit | CFloat | CStr | CArr of cty * cty | CRec of crow | CVar of int | CMisc
and crow = { ents : (int * cent list) list; tail : ctail }
and cent = EP of cty | EA of cty option | EM of int * cty
and ctail = TE | TV of int

let rec canon strict t = match t with
  | Typ_Int -> CInt | Typ_Bool -> CBool | Typ_Unit -> CUnit | Typ_Float -> CFloat
  | Typ_String -> CStr | Typ_Var a -> CVar a
  | Typ_Arrow (a, b) -> CArr (canon strict a, canon strict b)
  | Typ_Record r -> CRec (canon_r strict r)
  | _ -> CMisc
and canon_r strict r =
  let tbl = Hashtbl.create 4 in
  let add l e = Hashtbl.replace tbl l (e :: (try Hashtbl.find tbl l with Not_found -> [])) in
  let rec go = function
    | Row_Empty -> TE
    | Row_Var a -> TV a
    | Row_Ext (l, t, r') -> add l (EP (canon strict t)); go r'
    | Row_Maybe (l, p, t, r') ->
      (match p with
       | Typ_Unit -> add l (EP (canon strict t))
       | Typ_Bool -> add l (EA (if strict then Some (canon strict t) else None))
       | Typ_Var a -> add l (EM (a, canon strict t))
       | _ -> add l (EM (-1, canon strict t)));
      go r'
  in
  let tail = go r in
  let ents = Hashtbl.fold (fun l es acc -> (l, List.rev es) :: acc) tbl [] in
  let strip es =
    if tail <> TE then es
    else
      let rec drop = function EA _ :: rest -> drop rest | x -> x in
      List.rev (drop (List.rev es))
  in
  let ents = List.filter_map (fun (l, es) -> match strip es with [] -> None | es -> Some (l, es)) ents in
  { ents = List.sort compare ents; tail }

let canon_at strict d t = canon strict (nfT d t)

(* false only when no ground completion can make the two equal *)
let rec poss a b = match a, b with
  | CVar _, _ | _, CVar _ -> true
  | CArr (a1, a2), CArr (b1, b2) -> poss a1 b1 && poss a2 b2
  | CRec r1, CRec r2 -> poss_r r1 r2
  | _ -> a = b
and poss_r r1 r2 =
  let has_m = List.exists (function EM _ -> true | _ -> false) in
  let ent_poss x y = match x, y with
    | EP x, EP y -> poss x y
    | EA (Some x), EA (Some y) -> poss x y
    | EA _, EA _ -> true
    | _ -> false in
  if r1.tail <> TE && r2.tail <> TE then true
  else if r1.tail <> TE || r2.tail <> TE then begin
    let (c, o) = if r1.tail = TE then (r1, r2) else (r2, r1) in
    List.for_all (fun (l, b) ->
      let a = try List.assoc l c.ents with Not_found -> [] in
      if has_m a || has_m b then true
      else
        let b' = List.rev (let rec drop = function EA _ :: r -> drop r | x -> x in drop (List.rev b)) in
        let rec pre x y = match x, y with
          | [], _ -> true
          | _, [] -> false
          | e :: x', f :: y' -> ent_poss e f && pre x' y' in
        pre b' a) o.ents
  end
  else
    let labels = List.sort_uniq compare (List.map fst r1.ents @ List.map fst r2.ents) in
    List.for_all (fun l ->
      let get r = try List.assoc l r.ents with Not_found -> [] in
      let a = get r1 and b = get r2 in
      let has_m = List.exists (function EM _ -> true | _ -> false) in
      if has_m a || has_m b then true
      else List.length a = List.length b
           && List.for_all2 (fun x y -> match x, y with
                | EP x, EP y -> poss x y
                | EA (Some x), EA (Some y) -> poss x y
                | EA _, EA _ -> true
                | _ -> false) a b) labels

(* ---------------- variables ---------------- *)

let rec vars_t (ps, ts, rs) = function
  | Typ_Var a -> (ps, a :: ts, rs)
  | Typ_Arrow (a, b) -> vars_t (vars_t (ps, ts, rs) a) b
  | Typ_Record r -> vars_r (ps, ts, rs) r
  | _ -> (ps, ts, rs)
and vars_r acc = function
  | Row_Empty -> acc
  | Row_Var a -> let (ps, ts, rs) = acc in (ps, ts, a :: rs)
  | Row_Ext (_, t, r) -> vars_r (vars_t acc t) r
  | Row_Maybe (_, p, t, r) ->
    let acc = match p with
      | Typ_Var a -> let (ps, ts, rs) = acc in (a :: ps, ts, rs)
      | _ -> vars_t acc p in
    vars_r (vars_t acc t) r

let uniq l = List.sort_uniq compare l

(* ---------------- universes ---------------- *)

let field_u = [ Typ_Int; Typ_Bool; Typ_Record Row_Empty ]

let rows_u nl =
  let rec go l =
    if l < 0 then [ Row_Empty ]
    else
      let rest = go (l - 1) in
      List.concat_map (fun r -> r :: List.map (fun f -> Row_Ext (l, f, r)) field_u) rest
  in
  go (nl - 1)

let row_lacks_ground lacks r = List.for_all (fun l -> rlacksD d_any l r) lacks

let typ_u nl = Typ_Int :: Typ_Bool :: List.map (fun r -> Typ_Record r) (rows_u nl)

(* ---------------- HeadClashOnly filter ---------------- *)

(* A ground unifier is HCO-clean when every pair of entries that line up (same label,
   same position in the label's list on the two sides) and of which one is absent has
   teq-equal fields or a scalar head clash.  Lining up is gsim's congruence: it reaches
   the entries nested in the fields of every pair that lines up, at any depth, whatever
   the outer presences, so the walk enters absent fields too (stage 7.8dh; np1, ic1).
   Pairs the calculus drops are not exempt, so the filter is conservative. *)
let scalar_head = function
  | Typ_Int -> Some 0 | Typ_Float -> Some 1 | Typ_Bool -> Some 2 | Typ_Unit -> Some 3
  | Typ_String -> Some 4 | _ -> None

let head_clash a b = match scalar_head a, scalar_head b with
  | Some x, Some y -> x <> y && not ((x = 0 && y = 1) || (x = 1 && y = 0))
  | _ -> false

let groups r =
  let tbl = Hashtbl.create 4 in
  let add l e = Hashtbl.replace tbl l (e :: (try Hashtbl.find tbl l with Not_found -> [])) in
  let rec go = function
    | Row_Ext (l, t, r') -> add l (`P t); go r'
    | Row_Maybe (l, Typ_Bool, t, r') -> add l (`A t); go r'
    | Row_Maybe (l, _, t, r') -> add l (`P t); go r'
    | _ -> () in
  go r;
  Hashtbl.fold (fun l es acc -> (l, List.rev es) :: acc) tbl []

(* -agree: the class of ADR 0044's RowsAgree, hco with no scalar-clash disjunct. *)
let agree_only = ref false

let rec hco a b = match a, b with
  | Typ_Arrow (a1, a2), Typ_Arrow (b1, b2) -> hco a1 b1 && hco a2 b2
  | Typ_Record r1, Typ_Record r2 ->
    let g2 = groups r2 in
    List.for_all (fun (l, xs) -> match List.assoc_opt l g2 with None -> true | Some ys -> hco_pairs xs ys) (groups r1)
  | _ -> true
and hco_pairs xs ys = match xs, ys with
  | `P a :: xs', `P b :: ys' -> hco a b && hco_pairs xs' ys'
  | (`A a | `P a) :: xs', (`A b | `P b) :: ys' ->
    (canon false (nfT d_any a) = canon false (nfT d_any b) || ((not !agree_only) && head_clash a b))
    && hco a b && hco_pairs xs' ys'
  | _ -> true

(* ---------------- search ---------------- *)

exception Budget
exception Stop

type assign = { ta : (int * typ) list; ra : (int * row) list }

let mk_sub asg =
  { sT = (fun a -> try List.assoc a asg.ta with Not_found -> Typ_Var a);
    sR = (fun a -> try List.assoc a asg.ra with Not_found -> Row_Var a) }

type var_dom = VT of int * typ list | VR of int * row list

(* pairs: (lhs, rhs) types, both under the substitution; d: env for nf *)
let search ~strict ~budget ~d ~(pairs : (typ * typ) list) ~(doms : var_dom list) ~on_found =
  let nodes = ref 0 in
  let tick () = incr nodes; if !nodes > budget then raise Budget in
  let ext asg = function
    | VT (v, _), `T x -> { asg with ta = (v, x) :: asg.ta }
    | VR (v, _), `R x -> { asg with ra = (v, x) :: asg.ra }
    | _ -> assert false in
  let values = function VT (_, l) -> List.map (fun x -> `T x) l | VR (_, l) -> List.map (fun x -> `R x) l in
  let with_values dv vs = match dv with
    | VT (v, _) -> VT (v, List.map (function `T x -> x | _ -> assert false) vs)
    | VR (v, _) -> VR (v, List.map (function `R x -> x | _ -> assert false) vs) in
  let consistent asg =
    tick ();
    let s = mk_sub asg in
    List.for_all (fun (a, b) -> poss (canon_at strict d (apT s a)) (canon_at strict d (apT s b))) pairs in
  let equal asg =
    let s = mk_sub asg in
    List.for_all (fun (a, b) -> canon_at strict d (apT s a) = canon_at strict d (apT s b)) pairs in
  (* forward checking with smallest-domain-first ordering *)
  let rec go asg doms =
    match doms with
    | [] -> if equal asg && on_found asg then raise Stop
    | _ ->
      let filtered =
        List.map (fun dv -> (dv, List.filter (fun x -> consistent (ext asg (dv, x))) (values dv))) doms in
      if List.exists (fun (_, vs) -> vs = []) filtered then ()
      else begin
        let sorted = List.stable_sort (fun (_, a) (_, b) -> compare (List.length a) (List.length b)) filtered in
        match sorted with
        | (dv, vs) :: rest ->
          let rest = List.map (fun (dv', vs') -> with_values dv' vs') rest in
          List.iter (fun x -> go (ext asg (dv, x)) rest) vs
        | [] -> ()
      end
  in
  try go { ta = []; ra = [] } doms; `Done with Stop -> `Stopped | Budget -> `Budget

(* ld on the input: for each Maybe entry whose rest does not lack its label at D,
   the entry may not be read absent *)
let ld_constraints d (t1, t2) =
  let bad = ref false and forced = ref [] in
  let rec gt = function
    | Typ_Arrow (a, b) -> gt a; gt b
    | Typ_Record r -> gr r
    | _ -> ()
  and gr = function
    | Row_Ext (_, t, r) -> gt t; gr r
    | Row_Maybe (l, p, t, r) ->
      if not (rlacksD d l r) then
        (match p with Typ_Bool -> bad := true | Typ_Var a -> forced := a :: !forced | _ -> ());
      gt t; gr r
    | _ -> ()
  in
  gt t1; gt t2;
  (!bad, uniq !forced)

let nl_of p =
  let m = ref 1 in
  let rec gt = function
    | Typ_Arrow (a, b) -> gt a; gt b | Typ_Record r -> gr r | _ -> ()
  and gr = function
    | Row_Ext (l, t, r) -> m := max !m (l + 1); gt t; gr r
    | Row_Maybe (l, pp, t, r) -> m := max !m (l + 1); gt pp; gt t; gr r
    | _ -> ()
  in
  let (a, b) = sides p in gt a; gt b;
  Array.iter (List.iter (fun l -> m := max !m (l + 1))) p.lacks;
  !m

let input_doms p ~ld =
  let (t1, t2) = sides p in
  let d = mk_d p.lacks in
  let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
  let ps = uniq ps and ts = uniq ts and rs = uniq rs in
  let (_, forced) = ld_constraints d (t1, t2) in
  let nl = nl_of p in
  let ru = rows_u nl and tu = typ_u nl in
  let pd a = if ld && List.mem a forced then [ Typ_Unit ] else [ Typ_Unit; Typ_Bool ] in
  let rd a =
    let k = d.drk a in
    let lk = List.filter k.rk_lacks (List.init nl (fun i -> i)) in
    List.filter (row_lacks_ground lk) ru in
  let ts = List.filter (fun a -> not (List.mem a ps)) ts in
  List.map (fun a -> VT (a, pd a)) ps @ List.map (fun a -> VR (a, rd a)) rs @ List.map (fun a -> VT (a, tu)) ts

let budget = ref 400_000

(* is there a ground unifier? *)
(* ---------------- the theorem's other premises, as witness filters ---------------- *)

let pres_val a pp = match pp with
  | Typ_Var v -> (try List.assoc v a.ta with Not_found -> pp)
  | _ -> pp

(* variables occurring outside the fields of entries the witness reads absent *)
let rec live_t a acc = function
  | Typ_Var v -> v :: acc
  | Typ_Arrow (x, y) -> live_t a (live_t a acc x) y
  | Typ_Record r -> live_r a acc r
  | _ -> acc
and live_r a acc = function
  | Row_Var v -> v :: acc
  | Row_Ext (_, t, r) -> live_r a (live_t a acc t) r
  | Row_Maybe (_, pp, t, r) ->
    let acc = match pp with Typ_Var v -> v :: acc | _ -> acc in
    if pres_val a pp = Typ_Bool then live_r a acc r else live_r a (live_t a acc t) r
  | Row_Empty -> acc

let all_vars t = let (ps, ts, rs) = vars_t ([], [], []) t in ps @ ts @ rs

(* every occurrence of a variable, with repetition *)
let rec all_vars_list = function
  | Typ_Var v -> [ v ]
  | Typ_Arrow (x, y) -> all_vars_list x @ all_vars_list y
  | Typ_Record r -> all_vars_row r
  | Typ_Grp (_, x) -> all_vars_list x
  | _ -> []
and all_vars_row = function
  | Row_Var v -> [ v ]
  | Row_Ext (_, t, r) -> all_vars_list t @ all_vars_row r
  | Row_Maybe (_, pp, t, r) -> all_vars_list pp @ all_vars_list t @ all_vars_row r
  | Row_Empty -> []

(* FsW's clash half: two explicit entries that line up, both read absent, whose fields
   disagree under the witness must have fields whose variables occur only in absent
   fields (AO). *)
let fsw_ok p a =
  let (t1, t2) = sides p in
  let live = live_t a (live_t a [] t1) t2 in
  let g = mk_sub a in
  let grp r =
    let tbl = Hashtbl.create 4 in
    let add l e = Hashtbl.replace tbl l (e :: (try Hashtbl.find tbl l with Not_found -> [])) in
    let rec go = function
      | Row_Ext (l, t, r') -> add l (`P t); go r'
      | Row_Maybe (l, pp, t, r') -> add l (if pres_val a pp = Typ_Bool then `A t else `P t); go r'
      | _ -> () in
    go r;
    Hashtbl.fold (fun l es acc -> (l, List.rev es) :: acc) tbl [] in
  let rec walk x y = match x, y with
    | Typ_Arrow (x1, x2), Typ_Arrow (y1, y2) -> walk x1 y1 && walk x2 y2
    | Typ_Record r1, Typ_Record r2 ->
      let g2 = grp r2 in
      List.for_all (fun (l, xs) -> match List.assoc_opt l g2 with
        | None -> true
        | Some ys ->
          let rec zip xs ys = match xs, ys with
            | `P f1 :: xs', `P f2 :: ys' -> walk f1 f2 && zip xs' ys'
            | `A f1 :: xs', `A f2 :: ys' ->
              (canon false (nfT d_any (apT g f1)) = canon false (nfT d_any (apT g f2))
               || List.for_all (fun v -> not (List.mem v live)) (all_vars f1 @ all_vars f2))
              && zip xs' ys'
            | _ :: xs', _ :: ys' -> zip xs' ys'
            | _ -> true in
          zip xs ys) (grp r1)
    | _ -> true in
  walk t1 t2

(* CutLoops proxy: every presence W met on a cut path (all entries whose field holds the
   occurring variable, nested ones included) is read absent *)
let cutloops_ok cuts a =
  List.for_all (fun c -> match List.assoc_opt c a.ta with Some Typ_Unit -> false | _ -> true) cuts

(* The D-lacks invariant on the input, read through the witness: every entry the witness
   reads absent, in any field, has a rest that lacks its label at W's D (ldR as built). *)
let ld_ok_at d (t1, t2) a =
  let absent pp = pres_val a pp = Typ_Bool in
  let rec gt = function
    | Typ_Arrow (x, y) -> gt x && gt y
    | Typ_Record r -> gr r
    | _ -> true
  and gr = function
    | Row_Ext (_, t, r) -> gt t && gr r
    | Row_Maybe (l, pp, t, r) -> ((not (absent pp)) || rlacksD d l r) && gt t && gr r
    | _ -> true in
  gt t1 && gt t2

let ld_ok p a = ld_ok_at (mk_d p.lacks) (sides p) a

(* -meets: MeetsAgree of Completeness/UnifierSpec.v.  The pairs the inputs meet are (T1, T2) closed under
   symmetry, the parts of two arrows, the k-th fields of one label in two rows, a row's variable
   against the other row less the first row's entries and those of labels the variable lacks (when
   the other row takes every entry of the first, [covered]), and meeting through a variable or a record
   of a row variable.  Every such pair must pass hco (with no scalar-clash disjunct) under some
   re-choice of the witness at the atoms it reads only in dead fields. *)
let meets_on = ref false

let rec rents_raw l = function
  | Row_Ext (l', t, r) -> if l = l' then t :: rents_raw l r else rents_raw l r
  | Row_Maybe (l', _, t, r) -> if l = l' then t :: rents_raw l r else rents_raw l r
  | _ -> []

let rec labels_r acc = function
  | Row_Ext (l, _, r) | Row_Maybe (l, _, _, r) -> labels_r (l :: acc) r
  | _ -> acc

let rec rtail = function Row_Ext (_, _, r) | Row_Maybe (_, _, _, r) -> rtail r | r -> r

let rec rless l = function
  | Row_Ext (l', t, r) -> if l = l' then r else Row_Ext (l', t, rless l r)
  | Row_Maybe (l', p, t, r) -> if l = l' then r else Row_Maybe (l', p, t, rless l r)
  | r -> r

let rec rdrop r1 r2 = match r1 with
  | Row_Ext (l, _, r) | Row_Maybe (l, _, _, r) -> rdrop r (rless l r2)
  | _ -> r2

(* [R] less the entries whose label [q] lacks at [d]: W settles such an entry absent and does not
   hand it to [q]. *)
let rec rkeep d q = function
  | Row_Ext (l, t, r) -> if (d.drk q).rk_lacks l then rkeep d q r else Row_Ext (l, t, rkeep d q r)
  | Row_Maybe (l, p, t, r) -> if (d.drk q).rk_lacks l then rkeep d q r else Row_Maybe (l, p, t, rkeep d q r)
  | r -> r

(* Every entry of [r1] has a partner in [r2], or [r2]'s end takes none of it: then [r1]'s row
   variable meets exactly [r2] less [r1]'s entries.  Otherwise both row variables meet rows that
   end in one fresh variable, which no pair of the inputs names. *)
let covered d r1 r2 =
  List.for_all (fun l ->
    List.length (rents_raw l r1) <= List.length (rents_raw l r2)
    || (match rtail r2 with Row_Empty -> true | Row_Var q -> (d.drk q).rk_lacks l | _ -> false))
    (labels_r [] r1)

let junction = function Typ_Var _ | Typ_Record (Row_Var _) -> true | _ -> false

let meets_pairs d t1 t2 =
  let tbl = Hashtbl.create 64 in
  let work = Queue.create () in
  let add a b = if not (Hashtbl.mem tbl (a, b)) then (Hashtbl.replace tbl (a, b) (); Queue.add (a, b) work) in
  add t1 t2;
  while not (Queue.is_empty work) do
    let (a, b) = Queue.pop work in
    add b a;
    (match a, b with
     | Typ_Arrow (a1, a2), Typ_Arrow (b1, b2) -> add a1 b1; add a2 b2
     | Typ_Record r1, Typ_Record r2 ->
       List.iter (fun l ->
         let rec zip xs ys = match xs, ys with x :: xs', y :: ys' -> add x y; zip xs' ys' | _ -> () in
         zip (rents_raw l r1) (rents_raw l r2)) (uniq (labels_r [] r1));
       (match rtail r1 with
        | Row_Var q when covered d r1 r2 -> add (Typ_Record (Row_Var q)) (Typ_Record (rkeep d q (rdrop r1 r2)))
        | _ -> ())
     | _ -> ());
    let now = Hashtbl.fold (fun k () acc -> k :: acc) tbl [] in
    if junction b then List.iter (fun (x, c) -> if x = b then add a c) now;
    if junction a then List.iter (fun (x, c) -> if c = a then add x b) now
  done;
  Hashtbl.fold (fun k () acc -> k :: acc) tbl []

(* Some re-choice of the witness at its dead-only atoms (ReChoice) makes every pair agree. *)
let meets_ok p a =
  let (t1, t2) = sides p in
  let d = mk_d p.lacks in
  let pairs = meets_pairs d t1 t2 in
  let live = live_t a (live_t a [] t1) t2 in
  let dead = uniq (List.filter (fun v -> not (List.mem v live)) (all_vars t1 @ all_vars t2)) in
  let doms = List.filter (function VT (v, _) | VR (v, _) -> List.mem v dead) (input_doms p ~ld:false) in
  let keep = { ta = List.filter (fun (v, _) -> not (List.mem v dead)) a.ta;
               ra = List.filter (fun (v, _) -> not (List.mem v dead)) a.ra } in
  let saved = !agree_only in
  agree_only := true;
  let agrees b =
    let g = mk_sub { ta = b.ta @ keep.ta; ra = b.ra @ keep.ra } in
    List.for_all (fun (x, y) -> hco (apT g x) (apT g y)) pairs in
  let ok = agrees { ta = List.filter (fun (v, _) -> List.mem v dead) a.ta;
                    ra = List.filter (fun (v, _) -> List.mem v dead) a.ra }
           || (match search ~strict:false ~budget:!budget ~d:d_any ~pairs:[] ~doms ~on_found:agrees with
               | `Stopped -> true
               | _ -> false) in
  agree_only := saved;
  ok

type filt = { f_ld : bool; f_hco : bool; f_cut : int list option }
let no_filt = { f_ld = false; f_hco = false; f_cut = None }

let admissible p f a =
  let (t1, t2) = sides p in
  let g = mk_sub a in
  (not f.f_ld || ld_ok p a)
  && (not f.f_hco || (hco (apT g t1) (apT g t2) && fsw_ok p a && ((not !meets_on) || meets_ok p a)))
  && (match f.f_cut with None -> true | Some cuts -> cutloops_ok cuts a)

let oracle ?(filt = no_filt) p ~strict ~ld =
  let (t1, t2) = sides p in
  let found = ref None in
  let r = search ~strict ~budget:!budget ~d:d_any ~pairs:[ (t1, t2) ] ~doms:(input_doms p ~ld)
      ~on_found:(fun a -> if admissible p filt a then (found := Some a; true) else false) in
  match r, !found with
  | _, Some a -> `Yes a
  | `Budget, None -> `Unknown
  | _, None -> `No

let cuts_of_trace tr =
  List.concat_map (fun s ->
    if String.length s > 4 && String.sub s 0 4 = "cut:" then
      String.split_on_char ',' (String.sub s 4 (String.length s - 4))
      |> List.filter (( <> ) "") |> List.map int_of_string
    else []) tr

(* ---------------- soundness of W's answer ---------------- *)

let sound p (s, d') =
  let (t1, t2) = sides p in
  let ok_eq = canon_at false d' (apT s t1) = canon_at false d' (apT s t2) in
  let d = mk_d p.lacks in
  let (_, _, rs) = vars_t (vars_t ([], [], []) t1) t2 in
  let nl = nl_of p in
  let ok_k = List.for_all (fun r ->
    List.for_all (fun l -> not ((d.drk r).rk_lacks l) || rlacksD d' l (s.sR r)) (List.init nl (fun i -> i)))
    (uniq rs) in
  ok_eq && ok_k

(* ---------------- principality ---------------- *)

(* does the ground witness asg factor through W's s?  search sigma' on the variables
   of s(T1), s(T2), respecting D' lacks, with sigma'(s Ti) = asg(Ti) on the inputs *)
let factors p (s, d') asg =
  let (t1, t2) = sides p in
  let g = mk_sub asg in
  let g1 = apT g t1 and g2 = apT g t2 in
  let w1 = apT s t1 and w2 = apT s t2 in
  let (ps, ts, rs) = vars_t (vars_t ([], [], []) w1) w2 in
  let ps = uniq ps and ts = uniq ts and rs = uniq rs in
  let nl = nl_of p in
  let ru = rows_u nl and tu = typ_u nl in
  let rd a =
    let k = d'.drk a in
    let lk = List.filter k.rk_lacks (List.init nl (fun i -> i)) in
    List.filter (row_lacks_ground lk) ru in
  let both = List.filter (fun a -> List.mem a ts) ps in
  let ps = List.filter (fun a -> not (List.mem a both)) ps in
  let ts = List.filter (fun a -> not (List.mem a both)) ts in
  let doms = List.map (fun a -> VT (a, [ Typ_Unit; Typ_Bool ])) ps @ List.map (fun a -> VR (a, rd a)) rs
             @ List.map (fun a -> VT (a, Typ_Unit :: tu)) both @ List.map (fun a -> VT (a, tu)) ts in
  let found = ref false in
  let r = search ~strict:false ~budget:!budget ~d:d_any ~pairs:[ (w1, g1); (w2, g2) ] ~doms
      ~on_found:(fun _ -> found := true; true) in
  if !found then `Yes else match r with `Budget -> `Unknown | _ -> `No

let max_witnesses = ref 30

let principal p sd filt =
  let (t1, t2) = sides p in
  let bad = ref None and unknown = ref false and count = ref 0 in
  let _ = search ~strict:false ~budget:!budget ~d:d_any ~pairs:[ (t1, t2) ] ~doms:(input_doms p ~ld:false)
      ~on_found:(fun a ->
        if not (admissible p filt a) then false else begin
        incr count;
        (match factors p sd a with
         | `No -> bad := Some a
         | `Unknown -> unknown := true
         | `Yes -> ());
        !bad <> None || !count >= !max_witnesses end) in
  match !bad with Some a -> `Bad a | None -> if !unknown then `Unknown else `Ok

let show_asg a =
  String.concat ", "
    (List.map (fun (v, t) -> name v ^ " = " ^ pt t) (List.rev a.ta)
     @ List.map (fun (v, r) -> name v ^ " = " ^ pr r) (List.rev a.ra))

(* ---------------- classification ---------------- *)

type verdict =
  | Ok_some | Ok_none | Unknown
  | Unsound
  | Incomplete of assign | Excl_hco of assign | Excl_cut of assign | Nold of assign
  | Nonprincipal of assign
  | Out_of_fragment

let tag = function
  | Ok_some -> "ok_some" | Ok_none -> "ok_none" | Unknown -> "unknown" | Unsound -> "UNSOUND"
  | Incomplete _ -> "INCOMPLETE" | Excl_hco _ -> "excluded_hco_fsw" | Excl_cut _ -> "excluded_cutloops"
  | Nold _ -> "nold" | Nonprincipal _ -> "NONPRINCIPAL" | Out_of_fragment -> "out_of_fragment"

let check_principal = ref true

(* SpineNoBool R2 at a top-level row call *)
let rec snb = function
  | Row_Ext (_, _, r) -> snb r
  | Row_Maybe (_, p, _, r) -> p <> Typ_Bool && snb r
  | _ -> true

(* SpineNoBool of the second row is a top-level premise beside the full ld and the forms
   that keep its spine condition. *)
let in_fragment p =
  match p.kind with KR (_, r2) -> snb r2 | KT _ -> true

let classify p =
  if not (in_fragment p) then Out_of_fragment
  else
    let res = run_w p in
    let saved = !trace in
    let cuts = cuts_of_trace saved in
    let full = { f_ld = true; f_hco = true; f_cut = Some cuts } in
    let v =
      match res with
      | Some ((s, d'), _) ->
        if not (sound p (s, d')) then Unsound
        else if !check_principal then
          (match principal p (s, d') full with `Bad a -> Nonprincipal a | `Unknown -> Ok_some | `Ok -> Ok_some)
        else Ok_some
      | None ->
        (match oracle p ~strict:false ~ld:false with
         | `No -> Ok_none
         | `Unknown -> Unknown
         | `Yes a0 ->
           (match oracle ~filt:{ no_filt with f_ld = true } p ~strict:false ~ld:false with
            | `No -> Nold a0
            | `Unknown -> Unknown
            | `Yes a1 ->
              (match oracle ~filt:full p ~strict:false ~ld:false with
               | `Yes a -> Incomplete a
               | `Unknown -> Unknown
               | `No ->
                 (match oracle ~filt:{ full with f_hco = false } p ~strict:false ~ld:false with
                  | `Yes a -> Excl_hco a
                  | _ -> Excl_cut a1))))
    in
    trace := saved; v

let same_cat a b = tag a = tag b

(* ---------------- generator ---------------- *)

type gcfg = { nl : int; np : int; nt : int; nr : int; depth : int; maxent : int }

(* -sharedpres: every entry that has a presence variable has the same one, so the entries of a call share it. *)
let shared_pres = ref false

let gen_cfg () =
  { nl = 2 + Random.int 2; np = (if !shared_pres then 1 else 1 + Random.int 2); nt = 1 + Random.int 2; nr = 1 + Random.int 3;
    depth = 1 + Random.int 2; maxent = 2 + Random.int 2 }

let gen_pres c = match Random.int 10 with
  | 0 | 1 -> Typ_Unit | 2 -> Typ_Bool | _ -> Typ_Var (pres (Random.int c.np))

let rec gen_typ c depth = match Random.int 10 with
  | 0 | 1 -> Typ_Int
  | 2 -> Typ_Bool
  | 3 | 4 -> Typ_Var (tv (Random.int c.nt))
  | _ -> if depth > 0 then Typ_Record (gen_row c (depth - 1)) else Typ_Int
and gen_row c depth =
  let k = Random.int (c.maxent + 1) in
  let tail = if Random.int 10 < 3 then Row_Empty else Row_Var (rv (Random.int c.nr)) in
  let rec build i = if i = 0 then tail else
      let l = Random.int c.nl in
      let r = build (i - 1) in
      if Random.int 10 < 4 then Row_Ext (l, gen_typ c depth, r)
      else Row_Maybe (l, gen_pres c, gen_typ c depth, r)
  in
  build k

let gen_std () =
  let c = gen_cfg () in
  let lacks = Array.init nr_max (fun i ->
    if i >= c.nr then [] else List.filter (fun _ -> Random.int 100 < 35) (List.init c.nl (fun l -> l))) in
  let kind =
    if Random.int 4 = 0 then
      let g () = if Random.int 5 = 0 then Typ_Var (tv (Random.int c.nt)) else Typ_Record (gen_row c c.depth) in
      KT (g (), g ())
    else KR (gen_row c c.depth, gen_row c c.depth)
  in
  { lacks; kind }

(* -olgen (stage 7.8df): {l^v: F1, k: F2 | t} ~ {l^q: F2, k: F2 | t}, or F1 and F2 swapped,
   where F1 is F2 with p renamed to z and its row variables to fresh ones, or an independent
   row over z.  With v and q read absent, z is in O and occurs only in the dead field F1, and
   W's field call binds it against F2's p, which is live under k.  The two l entries have
   different presences, so that FieldClass does not ask F1 and F2 to agree. *)

(* ---------------- shrinking ---------------- *)

let rec shr_t t = match t with
  | Typ_Record r ->
    Typ_Int :: List.map (fun r' -> Typ_Record r') (shr_r r)
  | Typ_Var _ -> [ Typ_Int ]
  | Typ_Bool -> [ Typ_Int ]
  | _ -> []
and shr_r r = match r with
  | Row_Empty -> []
  | Row_Var _ -> [ Row_Empty ]
  | Row_Ext (l, t, r') ->
    r' :: List.map (fun t' -> Row_Ext (l, t', r')) (shr_t t)
    @ List.map (fun r'' -> Row_Ext (l, t, r'')) (shr_r r')
    @ (if l > 0 then [ Row_Ext (l - 1, t, r') ] else [])
  | Row_Maybe (l, p, t, r') ->
    r' :: Row_Ext (l, t, r')
    :: (match p with Typ_Var _ -> [ Row_Maybe (l, Typ_Bool, t, r') ] | _ -> [])
    @ List.map (fun t' -> Row_Maybe (l, p, t', r')) (shr_t t)
    @ List.map (fun r'' -> Row_Maybe (l, p, t, r'')) (shr_r r')
    @ (if l > 0 then [ Row_Maybe (l - 1, p, t, r') ] else [])

(* rename variable a to b everywhere *)
let rename_all a b p =
  let s = { sT = (fun x -> if x = a then Typ_Var b else Typ_Var x);
            sR = (fun x -> if x = a then Row_Var b else Row_Var x) } in
  let kind = match p.kind with
    | KR (r1, r2) -> KR (apR s r1, apR s r2)
    | KT (t1, t2) -> KT (apT s t1, apT s t2) in
  { p with kind }

let shrinks p =
  let kinds = match p.kind with
    | KR (r1, r2) ->
      List.map (fun r -> KR (r, r2)) (shr_r r1) @ List.map (fun r -> KR (r1, r)) (shr_r r2)
    | KT (t1, t2) ->
      (match t1, t2 with Typ_Record r1, Typ_Record r2 -> [ KR (r1, r2) ] | _ -> [])
      @ List.map (fun t -> KT (t, t2)) (shr_t t1) @ List.map (fun t -> KT (t1, t)) (shr_t t2) in
  let from_kinds = List.map (fun kind -> { p with kind }) kinds in
  let from_lacks = List.concat (List.mapi (fun i ls ->
      List.map (fun l -> let a = Array.copy p.lacks in a.(i) <- List.filter (( <> ) l) ls; { p with lacks = a }) ls)
      (Array.to_list p.lacks)) in
  let renames =
    (List.concat_map (fun (n, f) -> List.concat (List.init n (fun i -> List.init i (fun j -> (f i, f j))))) [ (np_max, pres); (nt_max, tv); (nr_max, rv) ])
    |> List.filter_map (fun (a, b) ->
        let (t1, t2) = sides p in
        let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
        if List.mem a (ps @ ts @ rs) then
          let q = rename_all a b p in
          let ia = rv_index a and ib = rv_index b in
          let lacks = Array.copy q.lacks in
          if ia >= 0 && ib >= 0 then (lacks.(ib) <- uniq (lacks.(ib) @ lacks.(ia)); lacks.(ia) <- []);
          Some { q with lacks }
        else None) in
  from_kinds @ from_lacks @ renames

let size p =
  let rec st = function Typ_Record r -> 1 + sr r | Typ_Var _ -> 2 | Typ_Bool -> 2 | _ -> 1
  and sr = function Row_Empty -> 0 | Row_Var _ -> 1 | Row_Ext (l, t, r) -> 2 + l + st t + sr r
                  | Row_Maybe (l, pp, t, r) -> 3 + l + (if pp = Typ_Bool then 0 else 1) + st t + sr r in
  let (a, b) = sides p in
  st a + st b + Array.fold_left (fun acc l -> acc + List.length l) 0 p.lacks

let minimize p v =
  let cur = ref p and curv = ref v in
  let improved = ref true in
  while !improved do
    improved := false;
    (try
       List.iter (fun q ->
         if size q < size !cur then begin
           let vq = classify q in
           if same_cat vq !curv then (cur := q; curv := vq; improved := true; raise Exit)
         end) (shrinks !cur)
     with Exit -> ())
  done;
  (!cur, !curv)

(* ---------------- reporting ---------------- *)

let cause () =
  (* the trace is newest first *)
  match !trace with
  | [] -> "structural mismatch (no wrapped primitive refused)"
  | _ -> String.concat " <- " (List.filter (fun s -> not (String.ends_with ~suffix:":some" s)) !trace)

let describe p v =
  let _ = run_w p in
  let c = cause () in
  let w = match v with
    | Incomplete a | Excl_hco a | Excl_cut a | Nold a | Nonprincipal a -> "  witness: " ^ show_asg a
    | _ -> "" in
  Printf.sprintf "%s\n    %s\n    W trace: %s" (show p) w c

(* ---------------- pinned examples ---------------- *)

let pinned () =
  let lk ls = Array.init nr_max (fun i -> if List.mem i ls then [ 0 ] else []) in
  let l = 0 and k = 1 in
  (* driver ex 1: p, x, y, z presences; t, w lack l *)
  let p_ = pres 0 and x = pres 1 and y = pres 2 and z = pres 3 in
  let r = rv 0 and t = rv 2 and w = rv 4 in
  let ex1 =
    { lacks = lk [ 2; 4 ];
      kind = KR (Row_Maybe (l, Typ_Var p_, Typ_Int, Row_Maybe (k, Typ_Var x, Typ_Record (Row_Var r), Row_Var t)),
                 Row_Maybe (k, Typ_Var y, Typ_Record (Row_Maybe (l, Typ_Var z, Typ_Bool, Row_Var w)), Row_Var r)) } in
  (* driver ex 2: l = 0, n = 2, k = 3; t, t2, w2, w3 lack l *)
  let nl_ = 2 and kl = 3 in
  let z2 = pres 1 and z3 = pres 2 in
  let t2 = rv 1 and w2 = rv 3 and w3 = rv 4 in
  let rc rr = Typ_Record rr in
  let ex2 =
    { lacks = lk [ 1; 2; 3; 4 ];
      kind = KR (Row_Maybe (l, Typ_Var p_, Typ_Int,
                   Row_Ext (nl_, rc (Row_Maybe (l, Typ_Var p_, Typ_Bool, Row_Var t2)),
                     Row_Ext (kl, rc (Row_Maybe (l, Typ_Var z3, Typ_Bool, Row_Var w3)), Row_Var t))),
                 Row_Ext (nl_, rc (Row_Maybe (l, Typ_Var z2, Typ_Int, Row_Var w2)),
                   Row_Ext (kl, rc (Row_Var r), Row_Var r))) } in
  let ex3 f =
    { lacks = lk [ 2 ];
      kind = KR (Row_Maybe (l, Typ_Var p_, f, Row_Ext (k, Typ_Record (Row_Var r), Row_Var t)), Row_Ext (k, f, Row_Var r)) } in
  [ ("cc", "7.8cc absent clash after fresh-tail rewrite", ex1);
    ("cd", "7.8cd absent clash of an entry already read absent", ex2);
    ("ce-type", "7.8ce cut through a fresh tail (type)", ex3 (Typ_Var (tv 0)));
    ("ce-row", "7.8ce cut through a fresh tail (row)", ex3 (Typ_Record (Row_Var (rv 3))));
    (* l = 0, m = 2, s lacks m: the rewrite of s presents l on a fresh tail, which must
       record that it lacks l (the partner rest is closed) *)
    ("fl", "fresh tail of a rewrite against a rest lacking l",
     { lacks = Array.init nr_max (fun i -> if i = 1 then [ 2 ] else []);
       kind = KR (Row_Maybe (l, Typ_Var p_, Typ_Record (Row_Var (rv 1)), Row_Empty),
                  Row_Maybe (2, Typ_Var p_, Typ_Var (tv 0), Row_Var (rv 1))) });
    (* stage 7.8cl: the k call binds x to a type holding p, so the rest call's front
       l^p has p in its own field, the found entry has p too, and a unifier meeting the
       premises reads p absent (p = Bool, x = y = s = {}) *)
    ("fpo", "FsPresOut fails inside the unifier's premises",
     { lacks = Array.init nr_max (fun i -> if i = 1 then [ l ] else []);
       kind = KR (Row_Ext (k, Typ_Var (tv 0), Row_Maybe (l, Typ_Var p_, Typ_Var (tv 0), Row_Var (rv 1))),
                  Row_Ext (k, Typ_Record (Row_Maybe (l, Typ_Var p_, Typ_Int, Row_Var (rv 1))),
                           Row_Maybe (l, Typ_Var p_, Typ_Var (tv 1), Row_Var (rv 1)))) });
    (* the l entries are read absent and dropped, and so are the m entries inside their
       fields, so the witness leaves s free; W unifies the fields anyway and binds s := {}.
       RowsAgree compares the two l fields after normalization, which drops the m entries,
       so it does not exclude the witness *)
    ("np1", "a live row variable inside a nested dead field",
     let m = 2 and e = Typ_Record Row_Empty in
     let fld pr t = Typ_Record (Row_Ext (k, e, Row_Maybe (m, Typ_Var pr, t, Row_Empty))) in
     let rest = Row_Ext (k, Typ_Record (Row_Ext (k, e, Row_Empty)), Row_Var (rv 1)) in
     { lacks = Array.init nr_max (fun i -> if i = 1 then [ l ] else []);
       kind = KR (Row_Maybe (l, Typ_Var z, fld p_ (Typ_Record (Row_Var (rv 1))), rest),
                  Row_Maybe (l, Typ_Var x, fld y e, rest)) });
    (* W's occurs check on x ~ {l: x}, inside
       fields of entries the witness reads absent *)
    ("ic1", "an occurs check inside nested dead fields",
     let f pr t = Typ_Record (Row_Maybe (l, Typ_Var pr, t, Row_Empty)) in
     let xv = Typ_Var (tv 0) in
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (l, Typ_Var z, f p_ (Typ_Record (Row_Ext (l, xv, Row_Empty))), Row_Ext (k, Typ_Record Row_Empty, Row_Empty)),
                  Row_Maybe (l, Typ_Var x, f y xv, Row_Ext (k, Typ_Record Row_Empty, Row_Empty))) });
    (* one presence in two entries of a call: p sits in the k entries' fields and in the l
       entry.  A unifier that reads x and y absent and p present exists, and W refuses.  The
       witness is outside the class: the k fields disagree under it and p occurs in the live l
       entry, which FsW's AO clause rules out. *)
    ("sp1", "a presence shared by a dead field and a live entry",
     let fld pr = Typ_Record (Row_Maybe (2, pr, Typ_Int, Row_Empty)) in
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (k, Typ_Var x, fld (Typ_Var p_), Row_Maybe (l, Typ_Var p_, Typ_Int, Row_Empty)),
                  Row_Maybe (k, Typ_Var y, fld Typ_Bool, Row_Ext (l, Typ_Int, Row_Empty))) });
    (* a literal Bool entry without its lack inside a dead field: W's forced-absent rewrite
       unifies that field with a fresh variable *)
    ("fe1", "a dead field W unifies with a fresh variable",
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (k, Typ_Var x, Typ_Record (Row_Maybe (2, Typ_Bool, Typ_Int, Row_Var (rv 0))), Row_Empty),
                  Row_Empty) });
    (* #1021: x faces both l entries, so W binds x to the first and unifies the second with it,
       y := Int, and the c entries then clash.  The witness x = {}, p = q = Bool, y = Bool drops
       both l entries, so RowsAgree never pairs them; MeetsAgree pairs them through x. *)
    ("lc1", "two dead entries that meet only through a variable",
     let xv = Typ_Var (tv 0) and yv = Typ_Var (tv 1) in
     let mb pr t = Typ_Record (Row_Maybe (3, Typ_Var pr, t, Row_Empty)) in
     { lacks = Array.make nr_max [];
       kind = KT (Typ_Record (Row_Ext (0, xv, Row_Ext (1, xv, Row_Ext (2, yv, Row_Empty)))),
                  Typ_Record (Row_Ext (0, mb p_ yv, Row_Ext (1, mb x Typ_Int, Row_Ext (2, Typ_Bool, Row_Empty))))) }) ]

let show_result p =
  match run_w p with
  | None -> "W = None"
  | Some ((s, d'), n') ->
    let (t1, t2) = sides p in
    let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
    let ims = List.map (fun a -> name a ^ " := " ^ pt (s.sT a)) (uniq (ps @ ts))
              @ List.map (fun a -> name a ^ " := " ^ pr (s.sR a)) (uniq rs) in
    let (ps', ts', rs') = vars_t (vars_t ([], [], []) (apT s t1)) (apT s t2) in
    let lk = List.filter_map (fun a ->
        let ls = List.filter (d'.drk a).rk_lacks [ 0; 1; 2; 3 ] in
        if ls = [] then None else Some (name a ^ " lacks " ^ String.concat "," (List.map lname ls))) (uniq rs') in
    ignore ps'; ignore ts';
    Printf.sprintf "W = Some: %s\n      D' lacks: %s\n      s T1 = %s\n      s T2 = %s" (String.concat ", " ims)
      (String.concat "; " lk) (pt (apT s t1)) (pt (apT s t2))

(* ---------------- main ---------------- *)

let () =
  let seed = ref 1 and n = ref 2000 and mode = ref "fuzz" and quiet = ref false in
  let only = ref [] and expect = ref "ok_some" in
  Arg.parse
    [ ("-seed", Arg.Set_int seed, "seed"); ("-n", Arg.Set_int n, "inputs");
      ("-budget", Arg.Set_int budget, "search nodes per oracle call");
      ("-pinned", Arg.Unit (fun () -> mode := "pinned"), "check the pinned examples");
      ("-only", Arg.String (fun s -> only := String.split_on_char ',' s), "pinned ids to check (default all)");
      ("-expect", Arg.Set_string expect, "verdict every checked pinned example must get (default ok_some)");
      ("-sharedpres", Arg.Set shared_pres, "one presence variable for every entry that has a variable");
      ("-agree", Arg.Set agree_only, "hco without the scalar-clash disjunct (RowsAgree)");
      ("-meets", Arg.Set meets_on, "the class also asks MeetsAgree");
      ("-meetscount", Arg.Unit (fun () -> mode := "meetscount"),
       "count the class's witnesses that meet MeetsAgree");
      ("-noprincipal", Arg.Clear check_principal, "skip principality");
      ("-witnesses", Arg.Set_int max_witnesses, "witnesses per principality check");
      ("-q", Arg.Set quiet, "only the summary") ]
    (fun _ -> ()) "fuzz";
  if !mode = "pinned" then begin
    let chosen = List.filter (fun (id, _, _) -> !only = [] || List.mem id !only) (pinned ()) in
    if !only <> [] && List.length chosen <> List.length !only then failwith "-only: unknown pinned id";
    let bad = ref 0 in
    List.iter (fun (id, what, p) ->
      let v = classify p in
      let verdict = tag v in
      let ok = verdict = !expect in
      if not ok then incr bad;
      Printf.printf "%s %-8s %-50s verdict=%s\n    %s\n    %s\n" (if ok then "ok  " else "FAIL") id what
        verdict (describe p v) (show_result p)) chosen;
    if !bad > 0 then Printf.printf "%d pinned example(s) did not get the verdict %s\n" !bad !expect;
    exit (if !bad = 0 then 0 else 1)
  end;
  if !mode = "meetscount" then begin
    (* Per input in the fragment: up to -witnesses witnesses of the class without MeetsAgree, and
       how many of them meet it, split by whether W accepts the input. *)
    Random.init !seed;
    let wit = Array.make 2 0 and okw = Array.make 2 0 and inputs = Array.make 2 0
    and none = Array.make 2 0 and some_out = Array.make 2 0 in
    for _ = 1 to !n do
      let p = gen_std () in
      if in_fragment p then begin
        let res = run_w p in
        let cuts = cuts_of_trace !trace in
        let i = match res with Some _ -> 0 | None -> 1 in
        let filt = { f_ld = true; f_hco = true; f_cut = Some cuts } in
        let (t1, t2) = sides p in
        let tot = ref 0 and ok = ref 0 in
        meets_on := false;
        (try
           ignore (search ~strict:false ~budget:!budget ~d:d_any ~pairs:[ (t1, t2) ] ~doms:(input_doms p ~ld:false)
             ~on_found:(fun a ->
               if not (admissible p filt a) then false
               else (incr tot; if meets_ok p a then incr ok; !tot >= !max_witnesses)))
         with Budget -> ());
        if !tot > 0 then begin
          inputs.(i) <- inputs.(i) + 1;
          wit.(i) <- wit.(i) + !tot;
          okw.(i) <- okw.(i) + !ok;
          if !ok = 0 then none.(i) <- none.(i) + 1
          else if !ok < !tot then some_out.(i) <- some_out.(i) + 1
        end
      end
    done;
    Printf.printf "seed %d, %d inputs, budget %d, up to %d witnesses each\n" !seed !n !budget !max_witnesses;
    List.iter (fun (i, what) ->
      Printf.printf "  W %s: %d inputs with a witness in the class, %d witnesses, %d meet MeetsAgree; %d inputs lose every witness, %d lose some\n"
        what inputs.(i) wit.(i) okw.(i) none.(i) some_out.(i)) [ (0, "accepts"); (1, "refuses") ];
    exit 0
  end;
  Random.init !seed;
  let counts = Hashtbl.create 8 in
  let bump k = Hashtbl.replace counts k (1 + try Hashtbl.find counts k with Not_found -> 0) in
  let found = ref [] in
  for _ = 1 to !n do
    let p = gen_std () in
    let v = classify p in
    bump (tag v);
    (match v with
     | Unsound | Incomplete _ | Excl_hco _ | Excl_cut _ | Nold _ | Nonprincipal _ ->
       let (m, mv) = minimize p v in
       found := (m, mv) :: !found
     | _ -> ())
  done;
  Printf.printf "seed %d, %d inputs, budget %d\n" !seed !n !budget;
  Hashtbl.iter (fun k c -> Printf.printf "  %-20s %d\n" k c) counts;
  let seen = Hashtbl.create 16 in
  List.iter (fun (m, mv) ->
    let key = tag mv ^ "|" ^ show m in
    if not (Hashtbl.mem seen key) then begin
      Hashtbl.replace seen key ();
      if not !quiet then Printf.printf "\n[%s] %s\n" (tag mv) (describe m mv)
    end) (List.rev !found);
  let bad = List.exists (fun (_, v) -> match v with Unsound | Incomplete _ | Nonprincipal _ -> true | _ -> false) !found in
  exit (if bad then 1 else 0)
