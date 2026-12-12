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

(* The D-lacks invariant on the input, read through the witness.  Full is ldR as built
   (every entry the witness reads absent, in any field, has a rest that lacks its label
   at W's D).  Tail is 7.8cd's up-to-tail form (the rest's spine has no l entry but
   literal Bool ones, and the witness's image of the rest lacks l).  Chain drops the
   syntactic spine condition: the image of the rest lacks l, so spine entries of l
   whose presence is a variable read absent are allowed.  Live is Full that does not enter
   the field of an entry read absent (stage 7.8db).  Tail, Chain and Live do not enter
   the field of an entry read absent.  Live_b is Live that, inside such a field, still asks
   it of every entry whose presence is literally Bool (stage 7.8dd).  Full_oa is Full that
   skips an entry whose presence is a variable occurring only in fields of entries read
   absent, the atoms a re-choice may change (stage 7.8dd).  That set is fixed at the
   top-level input and its witness ([oa_fixed]) and kept at W's internal calls, where a
   field call can bring such a field to the top.  Il is the image-lacks form at every call
   (stage 7.8dh): Split_chain that enters the fields of entries read absent, so an entry
   whose presence is a variable read absent needs D's lack or the witness's image of its
   rest to lack its label, and a literal Bool entry needs D's lack. *)
type ldmode = Full | Tail | Chain | Split_tail | Split_chain | Live | Live_b | Full_oa | Il | Fx | Fx2 | Fx3 | Fx4 | Fe
let ld_mode = ref Full
let oa_fixed : int list option ref = ref None
(* -oa_all: take every presence atom as skipped, so full_oa reads BoolLacks alone (stage 7.8de).
   -oa_rand: take as skipped the presence atoms [pres k] whose bit k is set in [oa_mask], drawn
   per input, so the skipped set need not be the top-level re-choice set (stage 7.8df). *)
let oa_all = ref false
let oa_rand = ref false
let oa_mask = ref 0
let in_mask v = let i = atom_index v in i < np_max && !oa_mask land (1 lsl i) <> 0
let all_pres t1 t2 = let (ps, _, _) = vars_t (vars_t ([], [], []) t1) t2 in ps

(* The ld form the induction takes as its premise, at the top level and at W's internal
   calls; -ld sets it. *)
let prem = ref Full

(* The re-choice set of a top-level input under its witness [a]: the presence atoms that
   occur only in fields of entries [a] reads absent. *)
let oa_of (t1, t2) a =
  let live = live_t a (live_t a [] t1) t2 in
  List.filter (fun v -> not (List.mem v live)) (all_pres t1 t2)

let rec ld_ok_at d (t1, t2) a =
  let g = mk_sub a in
  let absent pp = pres_val a pp = Typ_Bool in
  let rec spine_bool l = function
    | Row_Ext (l', _, r) -> l <> l' && spine_bool l r
    | Row_Maybe (l', pp, _, r) -> (l <> l' || pp = Typ_Bool) && spine_bool l r
    | _ -> true in
  let image_lacks l r = rlacksD d_any l (apR g r) in
  let live =
    if !ld_mode <> Full_oa || !oa_fixed <> None || !oa_all then []
    else if !oa_rand then List.filter (fun v -> not (in_mask v)) (all_pres t1 t2)
    else live_t a (live_t a [] t1) t2 in
  let dead_only = function
    | Typ_Var v -> (match !oa_fixed with Some o -> List.mem v o | None -> not (List.mem v live))
    | _ -> false in
  (* Stage 7.8dj: [dead] holds inside the field of an entry the witness reads absent.  Fx
     exempts a literal Bool entry there from its lack when no atom of its field occurs in
     the call outside fields of entries read absent; Fx2 when no atom of its field occurs
     anywhere else in the call; Fx3 unless the call binds a variable that occurs in its
     field; Fx4 as Fx3, and also when an entry read absent around it is one the leaf's cut
     set (W's occ_pres or cut_vars) takes; Fe always (stage 7.8dj, under erasure). *)
  let dead = ref false and encl = ref [] in
  let all_occ = all_vars_list t1 @ all_vars_list t2 in
  let live_all = live_t a (live_t a [] t1) t2 in
  let free_field t =
    let vs = uniq (all_vars t) in
    if !ld_mode = Fe then true
    else if !ld_mode = Fx then List.for_all (fun v -> not (List.mem v live_all)) vs
    else if !ld_mode = Fx3 || !ld_mode = Fx4 then
      let (bound, cuts) = match t1, t2 with
        | Typ_Var b, t | t, Typ_Var b -> ([ b ], occ_pres b t)
        | Typ_Record (Row_Var b), Typ_Record rr | Typ_Record rr, Typ_Record (Row_Var b) -> ([ b ], cut_vars d b rr)
        | _ -> ([], []) in
      List.for_all (fun v -> not (List.mem v bound)) vs
      || (!ld_mode = Fx4 && List.exists (function Typ_Var c -> List.mem c cuts | _ -> false) !encl)
    else let inside = all_vars_list t in
      List.for_all (fun v -> List.length (List.filter (( = ) v) all_occ) = List.length (List.filter (( = ) v) inside)) vs in
  let rec gt = function
    | Typ_Arrow (x, y) -> gt x && gt y
    | Typ_Record r -> gr r
    | _ -> true
  and gr = function
    | Row_Ext (_, t, r) -> gt t && gr r
    | Row_Maybe (l, Typ_Bool, t, r) when !dead && (!ld_mode = Fx || !ld_mode = Fx2 || !ld_mode = Fx3 || !ld_mode = Fx4 || !ld_mode = Fe) ->
      (rlacksD d l r || free_field t) && gt t && gr r
    | Row_Maybe (l, pp, t, r) when !ld_mode = Live_b ->
      let abs = absent pp in
      ((not abs) || rlacksD d l r) && (if abs then gb t else gt t) && gr r
    | Row_Maybe (l, pp, t, r) ->
      let abs = absent pp in
      let here = (not abs) || (match !ld_mode with
        | Full -> rlacksD d l r
        | Tail -> spine_bool l r && image_lacks l r
        | Chain -> image_lacks l r
        | Split_tail -> if pp = Typ_Bool then rlacksD d l r else spine_bool l r && image_lacks l r
        | Split_chain -> if pp = Typ_Bool then rlacksD d l r else image_lacks l r
        | Live | Live_b -> rlacksD d l r
        | Full_oa -> dead_only pp || rlacksD d l r
        | Fx | Fx2 | Fx3 | Fx4 | Fe -> rlacksD d l r
        | Il -> rlacksD d l r || (pp <> Typ_Bool && image_lacks l r)) in
      here && (if abs && !ld_mode <> Full && !ld_mode <> Full_oa && !ld_mode <> Il && !ld_mode <> Fx && !ld_mode <> Fx2 && !ld_mode <> Fx3 && !ld_mode <> Fx4 && !ld_mode <> Fe then true
               else if abs then (let sv = !dead and se = !encl in dead := true; encl := pp :: se;
                                 let b = gt t in dead := sv; encl := se; b) else gt t) && gr r
    | _ -> true
  and gb = function
    | Typ_Arrow (x, y) -> gb x && gb y
    | Typ_Record r -> gbr r
    | _ -> true
  and gbr = function
    | Row_Ext (_, t, r) -> gb t && gbr r
    | Row_Maybe (l, pp, t, r) -> (pp <> Typ_Bool || rlacksD d l r) && gb t && gbr r
    | _ -> true in
  gt t1 && gt t2

and ld_ok p a = ld_ok_at (mk_d p.lacks) (sides p) a

(* The skipped set full_oa reads for the input (t1, t2) under the witness a. *)
let cur_o (t1, t2) a = match !oa_fixed with
  | Some o -> o
  | None ->
    if !oa_all then uniq (all_pres t1 t2)
    else if !oa_rand then List.filter in_mask (uniq (all_pres t1 t2))
    else oa_of (t1, t2) a

(* Candidate (a) of stage 7.8df, -rechoose: every re-choice of the atoms of O that occur in
   (t1, t2), each to Unit or to Bool, keeps the witness a unifier.  O has at most np_max
   atoms, so the re-choices are enumerated. *)
let rechoose_req = ref false
let rechoosable o (t1, t2) a =
  let ps = List.filter (fun v -> List.mem v o) (uniq (all_pres t1 t2)) in
  let rest = List.filter (fun (v, _) -> not (List.mem v ps)) a.ta in
  let check bits =
    let ta = List.mapi (fun i v -> (v, if bits land (1 lsl i) <> 0 then Typ_Bool else Typ_Unit)) ps @ rest in
    let g = mk_sub { a with ta } in
    canon_at false d_any (apT g t1) = canon_at false d_any (apT g t2) in
  List.for_all check (List.init (1 lsl List.length ps) (fun b -> b))

type filt = { f_ld : bool; f_hco : bool; f_cut : int list option }
let no_filt = { f_ld = false; f_hco = false; f_cut = None }

(* -loopcut replaces the CutLoops proxy [cutloops_ok] (every presence W cuts is read
   absent) by the loops [cut_sim] and [rcut_sim] close (stage 7.8db, [loop_cuts]): the
   proxy also reads absent the presences W cuts below an entry the bound row variable's
   kind lacks, where no generator loop closes.  [loop_filter] is set per input. *)
let loop_cut = ref false
let loop_filter : (assign -> bool) ref = ref (fun _ -> true)

let admissible p f a =
  let (t1, t2) = sides p in
  let g = mk_sub a in
  (not f.f_ld || (ld_ok p a && ((not !rechoose_req) || rechoosable (cur_o (t1, t2) a) (t1, t2) a)))
  && (not f.f_hco || (hco (apT g t1) (apT g t2) && fsw_ok p a))
  && (match f.f_cut with
      | None -> true
      | Some cuts -> if !loop_cut then !loop_filter a else cutloops_ok cuts a)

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
  (match !ld_mode with Full | Live | Live_b | Full_oa | Il | Fx | Fx2 | Fx3 | Fx4 | Fe -> false | _ -> true)
  || (match p.kind with KR (_, r2) -> snb r2 | KT _ -> true)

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

let gen_cfg () =
  { nl = 2 + Random.int 2; np = 1 + Random.int 2; nt = 1 + Random.int 2; nr = 1 + Random.int 3;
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
let ol_gen = ref false
let gen_ol () =
  let c = { (gen_cfg ()) with np = 1 } in
  let lacks = Array.init nr_max (fun _ -> List.filter (fun _ -> Random.int 100 < 35) (List.init c.nl (fun l -> l))) in
  let ren = { sT = (fun x -> if x = pres 0 then Typ_Var (pres 2) else Typ_Var x);
              sR = (fun x -> let i = rv_index x in if i >= 0 && i < 3 then Row_Var (rv (i + 3)) else Row_Var x) } in
  let f2 = gen_row c c.depth in
  let f1 = apR ren (if Random.int 3 = 0 then gen_row c c.depth else f2) in
  let tl = if Random.bool () then Row_Empty else Row_Var (rv (Random.int c.nr)) in
  let side pv a = Row_Maybe (0, Typ_Var (pres pv), Typ_Record a, Row_Ext (1, Typ_Record f2, tl)) in
  let (a, b) = if Random.bool () then (f1, f2) else (f2, f1) in
  { lacks; kind = KR (side 3 a, side 1 b) }

(* -hkdgen (stage 7.8dj): one cut atom under two absent entries, as in hkd4.  A leaf
   r ~ {m^v: F | t} (r, t lacking m) cuts v and the presences on the path to r inside F; F,
   or a variant sharing its presence atoms, also sits in another field under an entry m^q
   that the leaf does not cut.  Labels, the shape of F, the lacks and the field order vary. *)
let hkd_gen = ref false
let gen_hkd () =
  let c = { (gen_cfg ()) with nl = 3; np = 2; nr = 4 } in
  let perm = let a = [| 0; 1; 2 |] in
    for i = 2 downto 1 do let j = Random.int (i + 1) in let x = a.(i) in a.(i) <- a.(j); a.(j) <- x done; a in
  let l = perm.(0) and k = perm.(1) and m = perm.(2) in
  let r = rv 0 and s0 = rv 1 and t0 = rv 2 and u0 = rv 3 in
  let pv () = if Random.int 4 = 0 then Typ_Var (pres 1) else Typ_Var (pres 0) in
  let rest () = match Random.int 4 with 0 -> Row_Empty | 1 -> Row_Var s0 | 2 -> Row_Var (rv (Random.int 4)) | _ -> gen_row c 0 in
  let inner () = match Random.int 3 with
    | 0 -> Typ_Record (Row_Var r)
    | 1 -> Typ_Record (Row_Maybe (k, pv (), Typ_Record (Row_Var r), rest ()))
    | _ -> Typ_Record (Row_Ext (k, Typ_Record (Row_Var r), rest ())) in
  let f () = Typ_Record (Row_Maybe (l, pv (), inner (), rest ())) in
  let f1 = f () in
  let f2 = if Random.int 3 = 0 then f () else f1 in
  let lacks = Array.init nr_max (fun i ->
    let base = List.filter (fun _ -> Random.int 100 < 25) [ 0; 1; 2 ] in
    if (i = 0 || i = 2 || i = 3) && Random.int 5 > 0 then uniq (m :: base) else base) in
  let hide = match Random.int 4 with 0 -> Typ_Bool | 1 -> Typ_Var (pres 3) | _ -> Typ_Var (pres 2) in
  let a1 = Row_Ext (l, Typ_Record (Row_Var r), Row_Ext (k, Typ_Record (Row_Maybe (m, hide, f2, Row_Var u0)), Row_Empty)) in
  let a2 = Row_Ext (l, Typ_Record (Row_Maybe (m, Typ_Var (pres 3), f1, Row_Var t0)), Row_Ext (k, Typ_Record (Row_Var u0), Row_Empty)) in
  let (a1, a2) = if Random.bool () then (a1, a2) else (a2, a1) in
  { lacks; kind = KR (a1, a2) }

let gen () = if !hkd_gen then gen_hkd () else if !ol_gen then gen_ol () else gen_std ()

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
    (* m = 2: a cut entry's field is dead, so W must not record the lacks of the entries
       nested in it.  The full ld enters dead fields too and excludes the unifiers these
       two need, so they are checked under -ld tail. *)
    ("dv-inc", "no lack recorded inside a cut field (refusal)",
     { lacks = Array.make nr_max [];
       kind = KR (Row_Var r, Row_Maybe (l, Typ_Var p_, Typ_Record (Row_Maybe (2, Typ_Var x, Typ_Record (Row_Var r), Row_Var r)),
                                         Row_Ext (2, Typ_Int, Row_Empty))) });
    ("dv-np", "no lack recorded inside a cut field (lost unifier)",
     { lacks = Array.init nr_max (fun i -> if i = 0 then [ k ] else []);
       kind = KR (Row_Maybe (k, Typ_Var x, Typ_Record (Row_Maybe (l, Typ_Var p_,
                    Typ_Record (Row_Maybe (l, Typ_Var p_, Typ_Int, Row_Var r)), Row_Empty)), Row_Var r), Row_Var r) });
    (* stage 7.8cl: the k call binds x to a type holding p, so the rest call's front
       l^p has p in its own field, the found entry has p too, and a unifier meeting the
       premises reads p absent (p = Bool, x = y = s = {}) *)
    ("fpo", "FsPresOut fails inside the unifier's premises",
     { lacks = Array.init nr_max (fun i -> if i = 1 then [ l ] else []);
       kind = KR (Row_Ext (k, Typ_Var (tv 0), Row_Maybe (l, Typ_Var p_, Typ_Var (tv 0), Row_Var (rv 1))),
                  Row_Ext (k, Typ_Record (Row_Maybe (l, Typ_Var p_, Typ_Int, Row_Var (rv 1))),
                           Row_Maybe (l, Typ_Var p_, Typ_Var (tv 1), Row_Var (rv 1)))) });
    (* m = 2: FieldClass holds (the front's field normalizes to {} once its m^Bool entry is
       dropped, and so do the other two fields of p), yet p sits in the front's field, inside
       that dead entry, and a unifier reads the front absent *)
    ("fcd", "FieldClass holds and FsPresOut fails through a dead field",
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (l, Typ_Var p_,
                    Typ_Record (Row_Maybe (2, Typ_Bool, Typ_Record (Row_Maybe (l, Typ_Var p_, Typ_Record Row_Empty, Row_Empty)),
                                           Row_Empty)), Row_Empty),
                  Row_Maybe (l, Typ_Var p_, Typ_Record Row_Empty, Row_Empty)) });
    (* hkd2's row (the -steppinned example) in two fields: the first field call cuts p below
       the absent l entry, whose inner k entry's rest s does not lack k; W normalizes that
       entry away before the second field call, so the full ld holds there *)
    ("hkd3", "a cut below an absent entry, then a second call on its image",
     let x = Typ_Record (Row_Maybe (l, Typ_Var z, Typ_Record (Row_Maybe (k, Typ_Var p_, Typ_Record (Row_Var r), Row_Var (rv 1))),
                                    Row_Var t)) in
     { lacks = lk [ 0; 2 ];
       kind = KR (Row_Ext (2, Typ_Record (Row_Var r), Row_Ext (3, Typ_Record (Row_Var r), Row_Empty)),
                  Row_Ext (2, x, Row_Ext (3, x, Row_Empty))) });
    (* stage 7.8dd: a literal Bool entry inside the field of an entry read absent, whose rest
       does not lack its label, stops W's cut; Live does not look there and admits the
       unifier q = Bool, x = s = {}, so Live is too weak as a premise *)
    (* stage 7.8de: v read absent puts p in the re-choice set O, and W binds p := q, a
       presence of a live entry; the image of p's entry is held only because the rest s
       is unified with t, which lacks k *)
    ("ol", "an O atom bound to a live atom",
     let fk pr rr = Typ_Record (Row_Maybe (k, Typ_Var pr, Typ_Int, Row_Var rr)) in
     { lacks = Array.init nr_max (fun i -> if i = 2 then [ k ] else []);
       kind = KR (Row_Maybe (l, Typ_Var z, fk p_ (rv 1), Row_Ext (2, fk x (rv 2), Row_Empty)),
                  Row_Maybe (l, Typ_Var z, fk x (rv 2), Row_Ext (2, fk x (rv 2), Row_Empty))) });
    (* stage 7.8de: with p in O, full_oa is BoolLacks alone and admits p = Bool, r = {};
       W cannot cut p, since D does not say r lacks l, so O cannot be arbitrary *)
    ("oa", "a live presence in O",
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (l, Typ_Var p_, Typ_Int, Row_Var (rv 0)), Row_Var (rv 0)) });
    (* stage 7.8df: with v and q read absent, z is in O; W binds z := p, a live atom the
       witness reads absent, and then calls {m^p: Int | w} ~ s with w lacking nothing, so
       full_oa breaks at an internal call input at every agreeing witness *)
    (* stage 7.8di: the l leaf binds r to a row holding m^v whose field holds l^p over r,
       and cuts v and p; p is read present (s lacks nothing, so the full ld forces it).  p
       also sits in the k field under m^q, which the leaf does not cut, so the k call's
       input has l^Bool with rest s inside the field of an entry read absent, and the full
       ld breaks there at every witness *)
    ("hkd4", "a re-chosen cut also hidden by an absent entry the leaf does not cut",
     let m = 2 in
     let r0 = rv 0 and s0 = rv 1 and t0 = rv 2 and u0 = rv 3 in
     let f = Typ_Record (Row_Maybe (l, Typ_Var p_, Typ_Record (Row_Var r0), Row_Var s0)) in
     { lacks = Array.init nr_max (fun i -> if i = 0 || i = 2 || i = 3 then [ m ] else []);
       kind = KR (Row_Ext (l, Typ_Record (Row_Var r0), Row_Ext (k, Typ_Record (Row_Maybe (m, Typ_Var x, f, Row_Var u0)), Row_Empty)),
                  Row_Ext (l, Typ_Record (Row_Maybe (m, Typ_Var z, f, Row_Var t0)), Row_Ext (k, Typ_Record (Row_Var u0), Row_Empty))) });
    ("ol2", "an O entry whose atom W binds to a live absent atom",
     let m = 2 in
     let f2 = Typ_Record (Row_Maybe (k, Typ_Var p_, Typ_Int, Row_Var (rv 1))) in
     { lacks = Array.init nr_max (fun i -> if i = 0 then [ l; k; m ] else if i = 1 then [ k; m ] else []);
       kind = KR (Row_Maybe (l, Typ_Var y, Typ_Record (Row_Maybe (k, Typ_Var z, Typ_Int, Row_Maybe (m, Typ_Var z, Typ_Int, Row_Var (rv 4)))),
                             Row_Ext (k, f2, Row_Var (rv 0))),
                  Row_Maybe (l, Typ_Var x, f2, Row_Ext (k, f2, Row_Var (rv 0)))) });
    (* stage 7.8df, from -olgen: the l entries are read absent and dropped, and so are the
       m entries inside their fields, so the witness leaves s free; W unifies the fields
       anyway and binds s := {}.  HeadClashOnly compares the two l fields after
       normalization, which drops the m entries, so it does not exclude the witness *)
    ("np1", "a live row variable inside a nested dead field",
     let m = 2 and e = Typ_Record Row_Empty in
     let fld pr t = Typ_Record (Row_Ext (k, e, Row_Maybe (m, Typ_Var pr, t, Row_Empty))) in
     let rest = Row_Ext (k, Typ_Record (Row_Ext (k, e, Row_Empty)), Row_Var (rv 1)) in
     { lacks = Array.init nr_max (fun i -> if i = 1 then [ l ] else []);
       kind = KR (Row_Maybe (l, Typ_Var z, fld p_ (Typ_Record (Row_Var (rv 1))), rest),
                  Row_Maybe (l, Typ_Var x, fld y e, rest)) });
    (* stage 7.8df, from -olgen without FieldClass: W's occurs check on x ~ {l: x}, inside
       fields of entries the witness reads absent *)
    ("ic1", "an occurs check inside nested dead fields",
     let f pr t = Typ_Record (Row_Maybe (l, Typ_Var pr, t, Row_Empty)) in
     let xv = Typ_Var (tv 0) in
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (l, Typ_Var z, f p_ (Typ_Record (Row_Ext (l, xv, Row_Empty))), Row_Ext (k, Typ_Record Row_Empty, Row_Empty)),
                  Row_Maybe (l, Typ_Var x, f y xv, Row_Ext (k, Typ_Record Row_Empty, Row_Empty))) });
    (* stage 7.8dj: lv one field down, so the call that holds the dead literal Bool entry
       binds no variable; Fx3 and Fx4 exempt the entry there, and W reaches lv's leaf *)
    (* stage 7.8dj: fe admits a literal Bool entry without its lack inside a dead field,
       and W's forced-absent rewrite unifies that field with a fresh variable, so the
       entry reaches the top of a call where fe asks the lack (seed 1, -ld fe) *)
    ("fe1", "a dead field W unifies with a fresh variable",
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (k, Typ_Var x, Typ_Record (Row_Maybe (2, Typ_Bool, Typ_Int, Row_Var (rv 0))), Row_Empty),
                  Row_Empty) });
    ("lvr", "lv as the field of a record",
     { lacks = Array.make nr_max [];
       kind = KR (Row_Ext (k, Typ_Var (tv 0), Row_Empty),
                  Row_Ext (k, Typ_Record (Row_Maybe (l, Typ_Var x, Typ_Record (Row_Maybe (l, Typ_Bool, Typ_Var (tv 0), Row_Var (rv 1))),
                                                     Row_Empty)), Row_Empty)) });
    ("lv", "a literal Bool chain inside a dead field",
     { lacks = Array.make nr_max [];
       kind = KT (Typ_Var (tv 0),
                  Typ_Record (Row_Maybe (l, Typ_Var x, Typ_Record (Row_Maybe (l, Typ_Bool, Typ_Var (tv 0), Row_Var (rv 1))),
                                         Row_Empty))) }) ]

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

(* ---------------- preservation at W's internal calls ---------------- *)

let modes = [ ("full", Full); ("tail", Tail); ("chain", Chain); ("split_tail", Split_tail); ("split_chain", Split_chain); ("live", Live); ("live_b", Live_b); ("full_oa", Full_oa); ("il", Il); ("fx", Fx); ("fx2", Fx2); ("fx3", Fx3); ("fx4", Fx4); ("fe", Fe) ]

let prem_name () = fst (List.find (fun (_, m) -> m = !prem) modes)

(* -fieldclass also restricts -preserve and -steps to inputs that meet FieldClass, a premise
   TRISA carries; set once [field_class_ok] is defined. *)
let fc_req = ref false
let fc_input : (prob -> bool) ref = ref (fun _ -> true)

let call_budget = ref 60_000

(* Does the internal call (d, t1, t2) have a witness that agrees with the top-level
   witness on the input variables still free in it and satisfies the ld form? *)
let call_witness nl d (t1, t2) top mode =
  let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
  let ps = uniq ps and ts = uniq ts and rs = uniq rs in
  let ts = List.filter (fun a -> not (List.mem a ps)) ts in
  let ru = rows_u nl and tu = typ_u nl in
  let fixed_t a = List.assoc_opt a top.ta and fixed_r a = List.assoc_opt a top.ra in
  let rd a = match fixed_r a with
    | Some r -> [ r ]
    | None ->
      let k = d.drk a in
      List.filter (row_lacks_ground (List.filter k.rk_lacks (List.init nl (fun i -> i)))) ru in
  let doms =
    List.map (fun a -> VT (a, match fixed_t a with Some v -> [ v ] | None -> [ Typ_Unit; Typ_Bool ])) ps
    @ List.map (fun a -> VR (a, rd a)) rs
    @ List.map (fun a -> VT (a, match fixed_t a with Some v -> [ v ] | None -> Typ_Unit :: tu)) ts in
  let saved = !ld_mode in
  let found = ref false in
  let r = search ~strict:false ~budget:!call_budget ~d:d_any ~pairs:[ (t1, t2) ] ~doms
      ~on_found:(fun a ->
        let ok = match mode with
          | None -> true
          | Some m ->
            ld_mode := m;
            let b = ld_ok_at d (t1, t2) a
                    && (m <> Full_oa || (not !rechoose_req) || rechoosable (cur_o (t1, t2) a) (t1, t2) a) in
            ld_mode := saved; b in
        if ok then (found := true; true) else false) in
  ld_mode := saved;
  if !found then `Yes else match r with `Budget -> `Unknown | _ -> `No

(* For each internal call of W's run on [p] (the log [cs4]), which ld forms no witness
   agreeing with the top-level witness [top] meets. *)
let preserve_calls ?(examples = Hashtbl.create 1) p top cs4 nowit unknown calls_checked =
  let nl = nl_of p in
  let broke = Hashtbl.create 4 in
  List.iter (fun (d, t1, t2, _) ->
    incr calls_checked;
    match call_witness nl d (t1, t2) top None with
    | `No -> incr nowit;
      if !nowit <= 4 then Printf.printf "[no agreeing witness] %s\n      top witness: %s\n      call: %s  ~  %s\n" (show p) (show_asg top) (pt t1) (pt t2)
    | `Unknown -> incr unknown
    | `Yes ->
      List.iter (fun (mn, m) ->
        if not (Hashtbl.mem broke mn) then
          match call_witness nl d (t1, t2) top (Some m) with
          | `No ->
            Hashtbl.replace broke mn ();
            if not (Hashtbl.mem examples mn) || List.length (Hashtbl.find examples mn) < 3 then
              Hashtbl.replace examples mn
                ((Printf.sprintf "%s\n      top witness: %s\n      call: %s  ~  %s"
                    (show p) (show_asg top) (pt t1) (pt t2))
                 :: (try Hashtbl.find examples mn with Not_found -> []))
          | _ -> ()) modes) cs4;
  broke

let log_calls p =
  logging := true; calls := [];
  let _ = run_w p in
  logging := false;
  List.rev_map (fun o -> let (d, a, b, isr, _) = (Obj.obj o : denv * typ * typ * bool * int) in (d, a, b, isr)) !calls

(* The same log with each call's fresh-atom counter, so that a call can be rerun alone. *)
let log_calls_n p =
  logging := true; calls := [];
  let _ = run_w p in
  logging := false;
  List.rev_map (fun o -> (Obj.obj o : denv * typ * typ * bool * int)) !calls

(* Whether the full ld holds at every internal call of W's run on [p]. *)
let set_loop_filter : (prob -> unit) ref = ref (fun _ -> ())

(* BoolLacks (stage 7.8dd): every entry whose presence is literally Bool, at any depth and in
   the field of an entry read absent too, has a rest that lacks its label at the call's
   environment.  It reads no witness.  full_oa skips only entries whose presence is a
   variable, so it implies BoolLacks of the top-level input; W must keep it at every
   internal call, which is what lets the re-choice of full_oa's skipped atoms stand once W
   turns them into literal Bool. *)
let bool_lacks_ok d ts =
  let rec gt = function
    | Typ_Arrow (x, y) -> gt x && gt y
    | Typ_Record r -> gr r
    | _ -> true
  and gr = function
    | Row_Ext (_, t, r) -> gt t && gr r
    | Row_Maybe (l, pp, t, r) -> (pp <> Typ_Bool || rlacksD d l r) && gt t && gr r
    | _ -> true in
  List.for_all gt ts

let calls_verdict p =
  ld_mode := !prem;
  oa_fixed := None;
  match run_w p with
  | None -> "w_none"
  | Some _ ->
    let full = { f_ld = true; f_hco = true; f_cut = Some (cuts_of_trace !trace) } in
    if !loop_cut then !set_loop_filter p;
    (match oracle ~filt:full p ~strict:false ~ld:false with
     | `Yes top ->
       oa_fixed := Some (cur_o (sides p) top);
       let z = ref 0 in
       let cs = log_calls p in
       let broke = preserve_calls p top cs (ref 0) (ref 0) z in
       if Hashtbl.mem broke (prem_name ()) then "ld_broken"
       else if !prem <> Fx && !prem <> Fx2 && !prem <> Fx3 && !prem <> Fx4 && !prem <> Fe && List.exists (fun (d, a, b, _) -> not (bool_lacks_ok d [ a; b ])) cs then "boollacks_broken"
       else "ld_held"
     | `No -> "no_witness"
     | `Unknown -> "unknown")

let img_o = ref 0 and img_live = ref 0 and img_fresh = ref 0 and img_bool = ref 0 and img_other = ref 0
let preserve_run n =
  let bl_br = ref 0 in
  let breaks = Hashtbl.create 8 and examples = Hashtbl.create 8 in
  let checked = ref 0 and calls_checked = ref 0 and unknown = ref 0 and nowit = ref 0 in
  let rcalls = ref 0 and snb_broken = ref 0 and bool_case = ref 0 in
  for _ = 1 to n do
    let p = gen () in
    oa_fixed := None;
    oa_mask := Random.int (1 lsl np_max);
    ld_mode := !prem;
    if in_fragment p && ((not !fc_req) || !fc_input p) then begin
      match run_w p with
      | None -> ()
      | Some ((s, d'), _) ->
        let cuts = cuts_of_trace !trace in
        let full = { f_ld = true; f_hco = true; f_cut = Some cuts } in
        if !loop_cut then !set_loop_filter p;
        (match oracle ~filt:full p ~strict:false ~ld:false with
         | `Yes top ->
           incr checked;
           let o = cur_o (sides p) top in
           oa_fixed := Some o;
           let (t1_, t2_) = sides p in
           let olds = uniq (all_pres t1_ t2_) in
           List.iter (fun v -> match s.sT v with
             | Typ_Var w when w = v || List.mem w o -> incr img_o
             | Typ_Var w when List.mem w olds -> incr img_live;
               if !img_live <= 2 then Printf.printf "[O atom bound to a live atom] %s  %s := %s\n" (show p) (name v) (pt (s.sT v))
             | Typ_Var _ -> incr img_fresh
             | Typ_Bool -> incr img_bool
             | _ -> incr img_other) o;
           let cs4 = log_calls p in
           List.iter (fun (_, _, t2, isr) -> match t2 with
             | Typ_Record r2 when isr -> incr rcalls; if not (snb r2) then incr snb_broken
             | _ -> ()) cs4;
           if List.mem "absent_clash:bool_case" !trace then incr bool_case;
           (match List.find_opt (fun (d, a, b, _) -> not (bool_lacks_ok d [ a; b ])) cs4 with
            | Some (_, a, b, _) ->
              incr bl_br;
              if !bl_br <= 3 then
                Printf.printf "[BoolLacks broken] %s\n      top witness: %s\n      call: %s  ~  %s\n" (show p) (show_asg top) (pt a) (pt b)
            | None -> ());
           let broke = preserve_calls ~examples p top cs4 nowit unknown calls_checked in
           Hashtbl.iter (fun mn () -> Hashtbl.replace breaks mn (1 + try Hashtbl.find breaks mn with Not_found -> 0)) broke
         | _ -> ())
    end
  done;
  Printf.printf "inputs with a top-level witness: %d, internal calls checked: %d (no agreeing witness: %d, budget: %d)\n"
    !checked !calls_checked !nowit !unknown;
  Printf.printf "row calls: %d, with a Bool entry on the second row's spine: %d; runs through absent_clash's Bool case: %d\n"
    !rcalls !snb_broken !bool_case;
  Printf.printf "  BoolLacks broken at some internal call in %d inputs\n" !bl_br;
  Printf.printf "  atoms of O under W's answer: in O %d, a live atom %d, fresh %d, Bool %d, other %d\n"
    !img_o !img_live !img_fresh !img_bool !img_other;
  List.iter (fun (mn, _) ->
    Printf.printf "  ld %-12s broken at some internal call in %d inputs\n" mn
      (try Hashtbl.find breaks mn with Not_found -> 0)) modes;
  List.iter (fun (mn, _) ->
    match Hashtbl.find_opt examples mn with
    | Some l -> Printf.printf "\n[%s breaks]\n" mn; List.iter (fun e -> Printf.printf "  %s\n" e) (List.rev l)
    | None -> ()) modes;
  !checked > 0 && not (Hashtbl.mem breaks (prem_name ())) && (!prem <> Full_oa || !bl_br = 0)

(* ---------------- FsPresOut: a presence atom inside the fields of its entries ---------------- *)

(* Plan stage 7.8cl.  FsPresOut is the premise of the field-succeeds arm that, when the
   front entry l^p and the entry rewrite_row finds both have the presence atom p, p
   occurs in neither field.  -presnest runs W on inputs that meet PresNest (no entry's
   field holds the entry's own presence atom) and reports, at every internal call,
   whether PresNest and OneLabel (each presence atom governs entries of one label) still
   hold, and every internal row call where FsPresOut fails.  OneLabel alone does not
   give FsPresOut (pinned example fpo).  FieldClass (all entries one presence atom governs
   have fields equal up to teqD at the call's environment) keeps PresNest at W's internal
   calls, but alone it does not give FsPresOut: teqD drops a dead entry, so an entry of
   the atom may sit inside a dead entry of another's field (pinned example fcd, stage
   7.8cn). *)

let rec pocc a = function
  | Typ_Var b -> a = b
  | Typ_Arrow (x, y) -> pocc a x || pocc a y
  | Typ_Record r -> pocc_r a r
  | _ -> false
and pocc_r a = function
  | Row_Ext (_, t, r) -> pocc a t || pocc_r a r
  | Row_Maybe (_, pp, t, r) -> pocc a pp || pocc a t || pocc_r a r
  | _ -> false

let rec nest_ok_t = function
  | Typ_Arrow (x, y) -> nest_ok_t x && nest_ok_t y
  | Typ_Record r -> nest_ok_r r
  | _ -> true
and nest_ok_r = function
  | Row_Ext (_, t, r) -> nest_ok_t t && nest_ok_r r
  | Row_Maybe (_, Typ_Var a, t, r) -> not (pocc a t) && nest_ok_t t && nest_ok_r r
  | Row_Maybe (_, _, t, r) -> nest_ok_t t && nest_ok_r r
  | _ -> true

let pres_labels ts =
  let acc = ref [] in
  let rec gt = function Typ_Arrow (x, y) -> gt x; gt y | Typ_Record r -> gr r | _ -> ()
  and gr = function
    | Row_Ext (_, t, r) -> gt t; gr r
    | Row_Maybe (l, Typ_Var a, t, r) -> acc := (a, l) :: !acc; gt t; gr r
    | Row_Maybe (_, _, t, r) -> gt t; gr r
    | _ -> () in
  List.iter gt ts; uniq !acc

let one_label_ok ts =
  let rec go = function
    | (a, l) :: ((a', l') :: _ as rest) -> (a <> a' || l = l') && go rest
    | _ -> true in
  go (pres_labels ts)

let field_class_ok d ts =
  let acc = ref [] in
  let rec gt = function Typ_Arrow (x, y) -> gt x; gt y | Typ_Record r -> gr r | _ -> ()
  and gr = function
    | Row_Ext (_, t, r) -> gt t; gr r
    | Row_Maybe (_, Typ_Var a, t, r) -> acc := (a, canon_at false d t) :: !acc; gt t; gr r
    | Row_Maybe (_, _, t, r) -> gt t; gr r
    | _ -> () in
  List.iter gt ts;
  let rec go = function
    | (a, _) :: ((a', _) :: _ as rest) -> a <> a' && go rest
    | _ -> true in
  go (List.sort_uniq compare !acc)

let () = fc_input := fun p -> let (t1, t2) = sides p in field_class_ok (mk_d p.lacks) [ t1; t2 ]

let rec first_entry l = function
  | Row_Ext (l', t, r) -> if l = l' then Some (Typ_Unit, t) else first_entry l r
  | Row_Maybe (l', pp, t, r) -> if l = l' then Some (pp, t) else first_entry l r
  | _ -> None

(* The found case with one presence atom on both entries, and that atom in a field as W's
   field call receives it ([fs_field_view], defined by instr.py: nfT at the call's
   environment, or the field itself in the mutant that predates stage 7.8co). *)
let fs_site d r1 r2 = match r1 with
  | Row_Maybe (l, Typ_Var a, t, _) ->
    (match first_entry l r2 with
     | Some (Typ_Var b, t') when a = b && (pocc a (fs_field_view d t) || pocc a (fs_field_view d t')) -> Some a
     | _ -> None)
  | _ -> None

(* Can a ground unifier of the call read [a] absent and meet the full ld there? *)
let site_witness nl d (t1, t2) a =
  let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
  let ps = uniq ps and ts = uniq ts and rs = uniq rs in
  let ts = List.filter (fun x -> not (List.mem x ps)) ts in
  let ru = rows_u nl and tu = typ_u nl in
  let rd x = List.filter (row_lacks_ground (List.filter (d.drk x).rk_lacks (List.init nl (fun i -> i)))) ru in
  let doms =
    List.map (fun x -> VT (x, if x = a then [ Typ_Bool ] else [ Typ_Unit; Typ_Bool ])) ps
    @ List.map (fun x -> VR (x, rd x)) rs
    @ List.map (fun x -> VT (x, Typ_Unit :: tu)) ts in
  let saved = !ld_mode in
  ld_mode := !prem;
  let found = ref false in
  let r = search ~strict:false ~budget:!call_budget ~d:d_any ~pairs:[ (t1, t2) ] ~doms
      ~on_found:(fun w -> if ld_ok_at d (t1, t2) w then (found := true; true) else false) in
  ld_mode := saved;
  if !found then `Yes else match r with `Budget -> `Unknown | _ -> `No

let presnest_one p =
  let cs = log_calls p in
  let nl = nl_of p in
  let nest = ref false and one = ref false and fc = ref false and sites = ref [] in
  List.iter (fun (d, a, b, isr) ->
    if not (nest_ok_t a && nest_ok_t b) then nest := true;
    if not (one_label_ok [ a; b ]) then one := true;
    if not (field_class_ok d [ a; b ]) then fc := true;
    match a, b with
    | Typ_Record r1, Typ_Record r2 when isr ->
      (match fs_site d r1 r2 with
       | Some x -> sites := (d, a, b, x, site_witness nl d (a, b) x) :: !sites
       | None -> ())
    | _ -> ()) cs;
  (List.length cs, !nest, !one, !fc, List.rev !sites)

(* The verdict on a pinned example: fpo_absent when some internal row call breaks
   FsPresOut with a unifier of the call reading the front absent, with the suffix _fc when
   the input meets FieldClass. *)
let fpo_verdict p =
  let (_, _, _, _, sites) = presnest_one p in
  let (t1, t2) = sides p in
  let fc = if field_class_ok (mk_d p.lacks) [ t1; t2 ] then "_fc" else "" in
  (if List.exists (fun (_, _, _, _, w) -> w = `Yes) sites then "fpo_absent"
   else if sites <> [] then "fpo_present" else "fpo_held") ^ fc

let presnest_run n one_top fc_top =
  let tops = ref 0 and calls = ref 0 and nest_br = ref 0 and one_br = ref 0 and fc_br = ref 0 in
  let site_in = ref 0 and site_abs = ref 0 and shown = ref 0 in
  for _ = 1 to n do
    let p = gen () in
    let (t1, t2) = sides p in
    if nest_ok_t t1 && nest_ok_t t2 && ((not one_top) || one_label_ok [ t1; t2 ])
       && ((not fc_top) || field_class_ok (mk_d p.lacks) [ t1; t2 ]) then begin
      incr tops;
      let (k, nest, one, fc, sites) = presnest_one p in
      calls := !calls + k;
      if nest then incr nest_br;
      if one then incr one_br;
      if fc then incr fc_br;
      if sites <> [] then incr site_in;
      if List.exists (fun (_, _, _, _, w) -> w = `Yes) sites then incr site_abs;
      List.iter (fun (_, a, b, x, w) ->
        if !shown < 6 then begin
          incr shown;
          Printf.printf "[FsPresOut fails] %s\n      call: %s  ~  %s\n      atom %s; a unifier of the call reads it absent: %s\n"
            (show p) (pt a) (pt b) (name x)
            (match w with `Yes -> "yes" | `No -> "no" | `Unknown -> "unknown")
        end) sites
    end
  done;
  Printf.printf "inputs meeting PresNest%s%s: %d, internal calls: %d\n"
    (if one_top then ", OneLabel" else "") (if fc_top then ", FieldClass" else "") !tops !calls;
  Printf.printf "  inputs where PresNest breaks at an internal call: %d\n" !nest_br;
  Printf.printf "  inputs where OneLabel breaks at an internal call: %d\n" !one_br;
  Printf.printf "  inputs where FieldClass breaks at an internal call: %d\n" !fc_br;
  Printf.printf "  inputs with an internal row call where FsPresOut fails: %d (the front can be read absent there: %d)\n"
    !site_in !site_abs;
  !tops > 0 && !one_br = 0 && ((not fc_top) || (!fc_br = 0 && !site_in = 0))

(* ---------------- the step conditions of TRISA's carried premises (stage 7.8cw) ---------------- *)

(* -steps runs W on inputs that have a top-level witness meeting the full filter and checks,
   at every internal call, the three per-call premises of URFS in the forms the plan doc
   gives TRISA (stage 7.8cw):
   - FcStep: a call whose inputs meet FieldClass at its environment, rerun alone, returns
     [s, d'] under which the classes move to [d']: every presence atom of the inputs that [s]
     maps to a variable [b], with its class's image, and every entry of the images of the
     inputs and of their variables, agree on one field for [b] at [d'].
   - RowVarAt at a variable leaf: the kind's lacks before the cut (Hk, as row_var_bind takes
     it) and the spine premise.
   - FsWAt at a found rewrite: among the call's witnesses that agree with the top-level one
     and read the front absent, the two fields agree, or clash at a scalar head with their
     atoms dead (in no input outside a field read absent). *)

let entries_of ts =
  let acc = ref [] in
  let rec gt = function Typ_Arrow (x, y) -> gt x; gt y | Typ_Record r -> gr r | _ -> ()
  and gr = function
    | Row_Ext (_, t, r) -> gt t; gr r
    | Row_Maybe (_, Typ_Var a, t, r) -> acc := (a, t) :: !acc; gt t; gr r
    | Row_Maybe (_, _, t, r) -> gt t; gr r
    | _ -> () in
  List.iter gt ts; List.rev !acc

let rerun d t1 t2 isr n0 = match isr, t1, t2 with
  | true, Typ_Record r1, Typ_Record r2 -> unify_rD fuel d r1 r2 n0
  | _ -> unify_tD fuel d t1 t2 n0

let fc_step d t1 t2 isr n0 =
  if not (field_class_ok d [ t1; t2 ]) then `Skip
  else match rerun d t1 t2 isr n0 with
    | None -> `Skip
    | Some ((s, d'), _) ->
      let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
      let moved = List.filter_map (fun (a, c) -> match s.sT a with Typ_Var b -> Some (b, apT s c) | _ -> None)
          (entries_of [ t1; t2 ]) in
      let imgs = apT s t1 :: apT s t2 :: List.map s.sT (uniq (ps @ ts))
                 @ List.map (fun r -> Typ_Record (s.sR r)) (uniq rs) in
      let keyed = uniq (List.map (fun (b, x) -> (b, canon_at false d' x)) (moved @ entries_of imgs)) in
      let rec one = function (b, _) :: ((b', _) :: _ as rest) -> b <> b' && one rest | _ -> true in
      let srcs = List.map fst (moved @ entries_of imgs) in
      let joined = List.length (uniq srcs) < List.length srcs in
      if not (one keyed) then `Broken else if joined then `Held_joined else `Held

let rec rocc_ex r = function
  | Typ_Arrow (a, b) -> rocc_ex r a || rocc_ex r b
  | Typ_Record rr -> rocc_ex_row r rr
  | Typ_Grp (_, a) -> rocc_ex r a
  | _ -> false
and rocc_ex_row r = function
  | Row_Var q -> q = r
  | Row_Ext (_, t, r') -> rocc_ex r t || rocc_ex_row r r'
  | Row_Maybe (_, Typ_Var _, _, r') -> rocc_ex_row r r'
  | Row_Maybe (_, pp, t, r') -> (not (is_abs pp) && rocc_ex r t) || rocc_ex_row r r'
  | Row_Empty -> false

let rec spine_lacks d r = function
  | Row_Var q -> q = r
  | Row_Maybe (l, _, _, r') | Row_Ext (l, _, r') -> (d.drk r).rk_lacks l && spine_lacks d r r'
  | Row_Empty -> false

(* RowVarAt's variable and row at a call, if it is a variable leaf. *)
let rv_site r1 r2 = match r1, r2 with
  | Row_Var r, _ -> Some (r, r2)
  | _, Row_Var s -> Some (s, r1)
  | _ -> None

let rv_hk nl d r rr = List.for_all (fun l -> not ((d.drk r).rk_lacks l) || rlacksD d l rr) (List.init nl (fun i -> i))
let rv_spine d r rr = not (rocc_ex_row r rr) || spine_lacks d r rr

let fsw_site d r1 r2 n0 = match r1, r2 with
  | Row_Maybe (l, Typ_Var p, t, _), (Row_Ext _ | Row_Maybe _) when first_entry l r2 <> None ->
    (match rewrite_row l (side_av r1) d r2 n0 with
     | Some (((((Typ_Var q, t'), _), _), _), n1) when n1 = n0 -> Some (p, t, q, t')
     | _ -> None)
  | _ -> None

(* Up to [k] witnesses of the call that agree with [top] on the variables still free in it,
   meet the full ld, and pass [pre]. *)
let call_witnesses ?(free_pres = false) nl d (t1, t2) top pre k =
  let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
  let ps = uniq ps and ts = uniq ts and rs = uniq rs in
  let ts = List.filter (fun a -> not (List.mem a ps)) ts in
  let ru = rows_u nl and tu = typ_u nl in
  let fixed_t a = List.assoc_opt a top.ta and fixed_r a = List.assoc_opt a top.ra in
  let rd a = match fixed_r a with
    | Some r -> [ r ]
    | None -> List.filter (row_lacks_ground (List.filter (d.drk a).rk_lacks (List.init nl (fun i -> i)))) ru in
  let doms =
    List.map (fun a -> VT (a, match fixed_t a with Some v when not free_pres -> [ v ] | _ -> [ Typ_Unit; Typ_Bool ])) ps
    @ List.map (fun a -> VR (a, rd a)) rs
    @ List.map (fun a -> VT (a, match fixed_t a with Some v -> [ v ] | None -> Typ_Unit :: tu)) ts in
  let saved = !ld_mode in
  ld_mode := !prem;
  let found = ref [] in
  let r = search ~strict:false ~budget:!call_budget ~d:d_any ~pairs:[ (t1, t2) ] ~doms
      ~on_found:(fun w -> if ld_ok_at d (t1, t2) w && pre w then (found := w :: !found; List.length !found >= k) else false) in
  ld_mode := saved;
  (!found, r = `Budget)

let values_agree v1 v2 = canon false (nfT d_any v1) = canon false (nfT d_any v2)

(* FsWAt at one witness: [`Agree], [`Clash_dead], [`Clash_live] (a scalar clash with an atom
   of the fields live in the call), or [`Neither]. *)
let fsw_at (t1, t2) w (t, t') =
  let g = mk_sub w in
  let v1 = apT g t and v2 = apT g t' in
  if values_agree v1 v2 then `Agree
  else if head_clash v1 v2 then
    let live = live_t w (live_t w [] t1) t2 in
    let (ps, _, _) = vars_t (vars_t ([], [], []) t1) t2 in
    if List.for_all (fun v -> not (List.mem v live) && not (List.mem v ps)) (all_vars t @ all_vars t') then `Clash_dead
    else `Clash_live
  else `Neither

(* ScalAO, the AO half of FsWAt as a premise over the whole call: the atoms of every field of
   an entry read absent whose value is a scalar are dead (in no input outside a field read
   absent, and not presence atoms). *)
let scal_ao_at (t1, t2) w =
  let g = mk_sub w in
  let live = live_t w (live_t w [] t1) t2 in
  let (ps, _, _) = vars_t (vars_t ([], [], []) t1) t2 in
  let dead v = not (List.mem v live) && not (List.mem v ps) in
  let ok = ref true and atoms = ref false in
  let rec gt = function Typ_Arrow (x, y) -> gt x; gt y | Typ_Record r -> gr r | _ -> ()
  and gr = function
    | Row_Ext (_, t, r) -> gt t; gr r
    | Row_Maybe (_, pp, t, r) ->
      if pres_val w pp = Typ_Bool && scalar_head (apT g t) <> None then begin
        if all_vars t <> [] then atoms := true;
        if not (List.for_all dead (all_vars t)) then ok := false
      end;
      gt t; gr r
    | _ -> () in
  gt t1; gt t2; (!ok, !atoms)

let scal_ao ts w = fst (scal_ao_at ts w)

(* The class proxy for HeadClashOnly on the top-level witness: two entries of the inputs
   whose presences W's answer maps to one variable, both read absent, have fields that agree
   or clash at a scalar head. *)
let hco_joined (t1, t2) (s : sub0) a =
  let es = Array.of_list (entries_of [ t1; t2 ]) in
  let g = mk_sub a in
  let absent x = pres_val a (Typ_Var x) = Typ_Bool in
  (* an atom W cuts or makes present keeps its own class *)
  let key x = match s.sT x with Typ_Var b -> b | _ -> x in
  let ok = ref true in
  Array.iteri (fun i (x, f) -> Array.iteri (fun j (y, f') ->
    if i < j && absent x && absent y && key x = key y then begin
      let v1 = apT g f and v2 = apT g f' in
      if not (values_agree v1 v2 || head_clash v1 v2) then ok := false
    end) es) es;
  !ok

(* HkD's cuts (stage 7.8db, slice 3 of 7.8cw).  At a variable leaf, every presence atom W
   cuts must be read Bool by the derivation or sit only below entries it reads absent, where
   the leaf can re-choose it.  The witnesses leave presence atoms free and take CutLoops in
   the form the restated simulation can use: [loop_cuts] are the presences [rcut_sim] and
   [cut_sim] still read Bool, those of an entry whose field holds the bound variable,
   reached through entries the witness reads present, and for a row leaf at an outermost
   label the variable's kind does not lack.  Only calls that meet FieldClass, a premise of
   TRISA, are checked: without it a cut atom can govern a live entry whose field does not
   hold the variable. *)
let rec occ_var v = function
  | Typ_Var x -> x = v
  | Typ_Arrow (x, y) -> occ_var v x || occ_var v y
  | Typ_Record r -> occ_var_row v r
  | _ -> false
and occ_var_row v = function
  | Row_Var q -> q = v
  | Row_Ext (_, t, r) -> occ_var v t || occ_var_row v r
  | Row_Maybe (_, pp, t, r) -> (not (is_abs pp) && occ_var v t) || occ_var_row v r
  | Row_Empty -> false

let loop_cuts w d v t1 t2 =
  let acc = ref [] in
  let rec gt live = function
    | Typ_Arrow (x, y) -> gt live x; gt live y
    | Typ_Record r -> gr live r
    | _ -> ()
  and gr live = function
    | Row_Ext (_, t, r) -> gt live t; gr live r
    | Row_Maybe (l, pp, t, r) -> entry live pp t; gr live r
    | _ -> ()
  and entry live pp t =
    (match pp with Typ_Var c when live && occ_var v t -> acc := c :: !acc | _ -> ());
    if not (is_abs pp) then gt (live && pres_val w pp <> Typ_Bool) t in
  let rec outer = function
    | Row_Ext (_, t, r) -> gt true t; outer r
    | Row_Maybe (l, pp, t, r) -> if not ((d.drk v).rk_lacks l) then entry true pp t; outer r
    | _ -> () in
  (match t1, t2 with
   | Typ_Record (Row_Var _), Typ_Record rr | Typ_Record rr, Typ_Record (Row_Var _) -> outer rr
   | Typ_Var _, t | t, Typ_Var _ -> gt true t
   | _ -> ());
  !acc

(* The bound variable of a leaf, its row flag, and the presence atoms W's answer cuts. *)
let leaf_cuts d t1 t2 isr n0 =
  let site = match isr, t1, t2 with
    | true, Typ_Record r1, Typ_Record r2 -> (match rv_site r1 r2 with Some (r, _) -> Some r | None -> None)
    | false, Typ_Var a, t | false, t, Typ_Var a -> (match t with Typ_Var _ -> None | _ -> Some a)
    | _ -> None in
  match site with
  | None -> None
  | Some v ->
    (match rerun d t1 t2 isr n0 with
     | None -> None
     | Some ((s, _), _) ->
       let (ps, _, _) = vars_t (vars_t ([], [], []) t1) t2 in
       Some (v, List.filter (fun c -> s.sT c = Typ_Bool) (uniq ps)))

(* Options (ii) and (iii) of stage 7.8db (stage 7.8dh).  Both keep the full ld as the
   premise of every call and ask nothing of the re-chosen witness at the leaf's input; what
   they ask is the leaf's conclusion: PkgE's ldT D' S2 of the images of the call's atoms,
   at an extension S2 that factors the witness through W's answer.  (ii) factors the
   re-choice w' (the cuts read Bool) at every atom; (iii), form (B), lets PkgF skip the
   atoms that sit only below entries w reads absent, so S2 need not factor those.  The
   result: [`Held], [`Broken] (no such S2 meets the full ld at d') or [`Unknown]. *)
let img_ld_at nl d (t1, t2) isr n0 w ~skip =
  match rerun d t1 t2 isr n0 with
  | None -> `Unknown
  | Some ((s, d'), _) ->
    let (ps, ts, rs) = vars_t (vars_t ([], [], []) t1) t2 in
    let olds = uniq (ps @ ts) and rows = uniq rs in
    let g = mk_sub w in
    let keep x = not (List.mem x skip) in
    let pairs =
      List.filter_map (fun x -> if keep x then Some (s.sT x, apT g (Typ_Var x)) else None) olds
      @ List.filter_map (fun r -> if keep r then Some (Typ_Record (s.sR r), Typ_Record (apR g (Row_Var r))) else None) rows in
    let imgs = List.map s.sT olds @ List.map (fun r -> Typ_Record (s.sR r)) rows in
    let (ips, its, irs) = List.fold_left vars_t ([], [], []) imgs in
    let ips = uniq ips and its = uniq its and irs = uniq irs in
    let both = List.filter (fun a -> List.mem a its) ips in
    let ips = List.filter (fun a -> not (List.mem a both)) ips in
    let its = List.filter (fun a -> not (List.mem a both)) its in
    let ru = rows_u nl and tu = typ_u nl in
    let rd a = List.filter (row_lacks_ground (List.filter (d'.drk a).rk_lacks (List.init nl (fun i -> i)))) ru in
    let doms = List.map (fun a -> VT (a, [ Typ_Unit; Typ_Bool ])) ips @ List.map (fun a -> VR (a, rd a)) irs
               @ List.map (fun a -> VT (a, Typ_Unit :: tu)) both @ List.map (fun a -> VT (a, tu)) its in
    let saved = !ld_mode in
    ld_mode := Full;
    let found = ref false in
    let ld_imgs s2 = List.for_all (fun t -> ld_ok_at d' (t, Typ_Int) s2) imgs in
    let r = search ~strict:false ~budget:!call_budget ~d:d_any ~pairs ~doms
        ~on_found:(fun s2 -> if ld_imgs s2 then (found := true; true) else false) in
    ld_mode := saved;
    if !found then `Held else match r with `Budget -> `Unknown | _ -> `Broken

let img_n = ref 0 and img_br = [| ref 0; ref 0 |] and img_unk = [| ref 0; ref 0 |]
let img_shown = ref 0

(* Stage 7.8di: the bind leaves' cut premise as the proofs state it.  Every atom of the
   leaf's cut set [ps] (W's [occ_pres] or [cut_vars]) that a witness reads present must
   occur in the bound type only inside the field of an entry whose presence is literal
   [Bool] or a variable of [ps]: the entries [lack_pres] skips and [nfT] drops. *)
let rec vis_t ps acc = function
  | Typ_Var v -> v :: acc
  | Typ_Arrow (x, y) -> vis_t ps (vis_t ps acc x) y
  | Typ_Record r -> vis_r ps acc r
  | Typ_Grp (_, x) -> vis_t ps acc x
  | _ -> acc
and vis_r ps acc = function
  | Row_Var v -> v :: acc
  | Row_Ext (_, t, r) -> vis_r ps (vis_t ps acc t) r
  | Row_Maybe (_, pp, t, r) ->
    let acc = match pp with Typ_Var v -> v :: acc | _ -> acc in
    let cut = match pp with Typ_Bool -> true | Typ_Var v -> List.mem v ps | _ -> false in
    if cut then vis_r ps acc r else vis_r ps (vis_t ps acc t) r
  | Row_Empty -> acc

let leaf_ps d (t1, t2) v isr =
  if isr then match t1, t2 with
    | Typ_Record r1, Typ_Record r2 ->
      (match rv_site r1 r2 with Some (r, rr) -> Some (cut_vars d r rr, Typ_Record rr) | None -> None)
    | _ -> None
  else
    let t = if t1 = Typ_Var v then t2 else t1 in
    match t with Typ_Record _ | Typ_Arrow _ | Typ_Grp _ -> Some (occ_pres v t, t) | _ -> None

let hid_n = ref 0 and hid_br = ref 0 and hid_shown = ref 0

let hid_check d (t1, t2) v isr w =
  match leaf_ps d (t1, t2) v isr with
  | None -> ()
  | Some (ps, t) ->
    let vis = vis_t ps [] t in
    List.iter (fun c ->
      if pres_val w (Typ_Var c) <> Typ_Bool then begin
        incr hid_n;
        if List.mem c vis then begin
          incr hid_br;
          if !hid_shown < 4 then begin
            incr hid_shown;
            Printf.printf "[cut premise: a cut read present outside every cut or Bool entry] call: %s  ~  %s\n      witness: %s\n"
              (pt t1) (pt t2) (show_asg w)
          end
        end
      end) (uniq ps)

(* [`Held] when every cut is read Bool or sits only below entries read absent at every
   witness, [`Rechosen] when also some witness reads a cut present, [`Broken] otherwise.
   With [leaf], each re-chosen witness also gets the image check of (ii) and (iii). *)
let hkd_at ?leaf nl d (t1, t2) v cuts top =
  if not (field_class_ok d [ t1; t2 ]) then `None else
  let pre w = List.for_all (fun c -> pres_val w (Typ_Var c) = Typ_Bool) (loop_cuts w d v t1 t2) in
  match call_witnesses ~free_pres:true nl d (t1, t2) top pre 8 with
  | ([], _) -> `None
  | (ws, _) ->
    let res w =
      (match leaf with Some (isr, _) -> hid_check d (t1, t2) v isr w | None -> ());
      let live = live_t w (live_t w [] t1) t2 in
      let r = List.fold_left (fun acc c ->
        if acc = `Broken then acc
        else if pres_val w (Typ_Var c) = Typ_Bool then acc
        else if List.mem c live then `Broken
        else `Rechosen) `Held cuts in
      if r <> `Rechosen then r
      else
        (* the re-choice reads every cut absent; it must still meet ld and unify the call *)
        let w' = { w with ta = List.map (fun c -> (c, Typ_Bool)) cuts
                               @ List.filter (fun (a, _) -> not (List.mem a cuts)) w.ta } in
        let g = mk_sub w' in
        (match leaf with
         | None -> ()
         | Some (isr, n0) ->
           incr img_n;
           let below = oa_of (t1, t2) w in
           List.iteri (fun i (tgt, skip) ->
             match img_ld_at nl d (t1, t2) isr n0 tgt ~skip with
             | `Held -> ()
             | `Unknown -> incr img_unk.(i)
             | `Broken ->
               incr img_br.(i);
               if !img_shown < 4 then begin
                 incr img_shown;
                 Printf.printf "[%s: no extension meets ld at the leaf's images] call: %s  ~  %s\n      witness: %s\n"
                   (if i = 0 then "(ii)" else "(iii)") (pt t1) (pt t2) (show_asg w)
               end) [ (w', []); (w, below) ]);
        if not (ld_ok_at d (t1, t2) w') then `Broken_ld
        else if canon_at false d (apT g t1) <> canon_at false d (apT g t2) then `Broken_eq
        else `Rechosen in
    List.fold_left (fun acc w -> match acc, res w with
      | (`Broken | `Broken_ld | `Broken_eq), _ -> acc
      | _, ((`Broken | `Broken_ld | `Broken_eq) as b) -> b
      | `Rechosen, _ | _, `Rechosen -> `Rechosen
      | _ -> `Held) `Held ws

let steps_run n =
  let tops = ref 0 and calls_n = ref 0 in
  let fc_in = ref 0 and fc_br = ref 0 and fc_j = ref 0 in
  let rv_n = ref 0 and hk_br = ref 0 and sp_br = ref 0 in
  let hkd_n = [| ref 0; ref 0 |] and hkd_re = [| ref 0; ref 0 |] and hkd_br = [| ref 0; ref 0 |] in
  let hkd_ld = [| ref 0; ref 0 |] in
  let fs_n = ref 0 and fs_rel = ref 0 and fs_ok = ref 0 and fs_bud = ref 0 in
  let fs_live = ref 0 and fs_neither = ref 0 and sa_n = ref 0 and sa_br = ref 0 and sa_at = ref 0 in
  let shown = Hashtbl.create 8 in
  let show_once key msg =
    let c = try Hashtbl.find shown key with Not_found -> 0 in
    if c < 3 then (Hashtbl.replace shown key (c + 1); Printf.printf "[%s] %s\n" key msg) in
  for _ = 1 to n do
    let p = gen () in
    oa_fixed := None;
    oa_mask := Random.int (1 lsl np_max);
    ld_mode := !prem;
    if in_fragment p && ((not !fc_req) || !fc_input p) then
      match run_w p with
      | None -> ()
      | Some ((s, _), _) ->
        let cuts = cuts_of_trace !trace in
        let full = { f_ld = true; f_hco = true; f_cut = Some cuts } in
        if !loop_cut then !set_loop_filter p;
        let (t1, t2) = sides p in
        let top = ref None in
        let _ = search ~strict:false ~budget:!budget ~d:d_any ~pairs:[ (t1, t2) ] ~doms:(input_doms p ~ld:false)
            ~on_found:(fun a -> if admissible p full a && hco_joined (t1, t2) s a && scal_ao (t1, t2) a
                         then (top := Some a; true) else false) in
        (match !top with
         | None -> ()
         | Some top ->
           incr tops;
           oa_fixed := Some (oa_of (t1, t2) top);
           let nl = nl_of p in
           List.iter (fun (d, a, b, isr, n0) ->
             incr calls_n;
             let ctx () = Printf.sprintf "%s\n      top witness: %s\n      call: %s  ~  %s" (show p) (show_asg top) (pt a) (pt b) in
             (match fc_step d a b isr n0 with
              | `Skip -> ()
              | `Held -> incr fc_in
              | `Held_joined -> incr fc_in; incr fc_j
              | `Broken -> incr fc_in; incr fc_br; show_once "FcStep broken" (ctx ()));
             (match leaf_cuts d a b isr n0 with
              | Some (v, (_ :: _ as cuts)) ->
                let i = if isr then 0 else 1 in
                (match hkd_at ~leaf:(isr, n0) nl d (a, b) v cuts top with
                 | `None -> ()
                 | `Held -> incr hkd_n.(i)
                 | `Rechosen -> incr hkd_n.(i); incr hkd_re.(i)
                 | `Broken -> incr hkd_n.(i); incr hkd_br.(i); show_once "HkD: a cut read present at a live position" (ctx ())
                 | `Broken_ld -> incr hkd_n.(i); incr hkd_re.(i); incr hkd_ld.(i); show_once "HkD: the re-choice breaks the premise ld" (ctx ())
                 | `Broken_eq -> incr hkd_n.(i); incr hkd_br.(i); show_once "HkD: the re-choice does not unify the call" (ctx ()))
              | _ -> ());
             (match call_witnesses nl d (a, b) top (fun _ -> true) 8 with
              | ([], _) -> ()
              | (ws, _) ->
                incr sa_n;
                if List.exists (fun w -> snd (scal_ao_at (a, b) w)) ws then incr sa_at;
                if not (List.exists (scal_ao (a, b)) ws) then (incr sa_br; show_once "ScalAO broken" (ctx ())));
             match isr, a, b with
             | true, Typ_Record r1, Typ_Record r2 ->
               (match rv_site r1 r2 with
                | Some (r, rr) ->
                  incr rv_n;
                  if not (rv_hk nl d r rr) then (incr hk_br; show_once "Hk fails at a variable leaf" (ctx ()));
                  if not (rv_spine d r rr) then (incr sp_br; show_once "spine premise fails" (ctx ()))
                | None -> ());
               (match fsw_site d r1 r2 n0 with
                | Some (pa, t, _, t') ->
                  incr fs_n;
                  let (ws, bud) = call_witnesses nl d (a, b) top
                      (fun w -> pres_val w (Typ_Var pa) = Typ_Bool) 8 in
                  if bud then incr fs_bud;
                  if ws <> [] then begin
                    incr fs_rel;
                    let vs = List.map (fun w -> fsw_at (a, b) w (t, t')) ws in
                    if List.exists (fun v -> v = `Agree || v = `Clash_dead) vs then incr fs_ok
                    else if List.mem `Clash_live vs then (incr fs_live; show_once "FsWAt: clash with a live atom" (ctx ()))
                    else (incr fs_neither; show_once "FsWAt: fields neither agree nor clash" (ctx ()))
                  end
                | None -> ())
             | _ -> ()) (log_calls_n p))
  done;
  Printf.printf "inputs with a top-level witness (full filter, joined HeadClashOnly, ScalAO): %d, internal calls: %d\n" !tops !calls_n;
  Printf.printf "  FcStep: calls meeting FieldClass that W answers: %d (a class with two sources after the call: %d), broken: %d\n"
    !fc_in !fc_j !fc_br;
  Printf.printf "  ScalAO: calls with an agreeing witness: %d (an absent scalar field with an atom: %d), broken: %d\n"
    !sa_n !sa_at !sa_br;
  Printf.printf "  RowVarAt: variable leaves: %d, Hk fails: %d, spine premise fails: %d\n" !rv_n !hk_br !sp_br;
  Printf.printf "  FsWAt: found sites: %d, with a witness reading the front absent: %d, held: %d, clash with a live atom: %d, neither: %d (budget: %d)\n"
    !fs_n !fs_rel !fs_ok !fs_live !fs_neither !fs_bud;
  Array.iteri (fun i what ->
    Printf.printf "  HkD's cuts at %s leaves that cut and have a witness: %d, a cut only below absent entries and read present: %d (the re-choice breaks the premise ld: %d), broken: %d\n"
      what !(hkd_n.(i)) !(hkd_re.(i)) !(hkd_ld.(i)) !(hkd_br.(i))) [| "row"; "type" |];
  Printf.printf "  re-chosen leaf witnesses: %d; no extension meets the full ld at the leaf's images: (ii) %d, (iii) %d (budget: %d, %d)\n"
    !img_n !(img_br.(0)) !(img_br.(1)) !(img_unk.(0)) !(img_unk.(1));
  Printf.printf "  cut premise (7.8di): cuts read present: %d, outside every cut or Bool entry: %d\n" !hid_n !hid_br;
  !tops > 0 && !hid_br = 0 && !fc_br = 0 && !sa_br = 0 && !sp_br = 0 && !fs_live = 0 && !fs_neither = 0
  && !(hkd_br.(0)) = 0 && !(hkd_br.(1)) = 0
  && (if !prem = Full then !(img_br.(0)) = 0 else !(hkd_ld.(0)) = 0 && !(hkd_ld.(1)) = 0)

(* Pinned verdicts for -steps: [fcstep_held] or [fcstep_broken] over every internal call; for a
   top-level variable leaf, [hk_held] or [hk_fails], with [_cut_unit] when a witness meeting ld
   and HeadClashOnly (but not the CutLoops proxy) reads a presence W cuts as present. *)
let fcstep_verdict p =
  if List.exists (fun (d, a, b, isr, n0) -> fc_step d a b isr n0 = `Broken) (log_calls_n p) then "fcstep_broken"
  else "fcstep_held"

let rv_verdict p =
  let d = mk_d p.lacks in
  match p.kind with
  | KR (r1, r2) ->
    (match rv_site r1 r2, run_w p with
     | Some (r, rr), Some _ ->
       let cuts = cut_vars d r rr in
       let hk = if rv_hk (nl_of p) d r rr then "hk_held" else "hk_fails" in
       let unit_cut a = List.exists (fun c -> pres_val a (Typ_Var c) = Typ_Unit) cuts in
       (match oracle ~filt:{ no_filt with f_ld = true; f_hco = true } p ~strict:false ~ld:false with
        | `Yes _ ->
          let found = ref false in
          let _ = search ~strict:false ~budget:!budget ~d:d_any ~pairs:[ sides p ] ~doms:(input_doms p ~ld:false)
              ~on_found:(fun a -> if admissible p { no_filt with f_ld = true; f_hco = true } a && unit_cut a
                          then (found := true; true) else false) in
          hk ^ (if !found then "_cut_unit" else "")
        | _ -> hk)
     | _ -> "not_a_leaf")
  | KT _ -> "not_a_leaf"

(* Pinned verdict for HkD's cuts over every leaf of W's run: [hkd_held], [hkd_rechosen]
   (some witness reads a cut present, and it sits only below entries read absent) or
   [hkd_broken], with the suffix [_images_broken] when option (ii)'s image check fails at a
   re-chosen leaf. *)
let () = set_loop_filter := fun p ->
  let leaves = List.filter_map (fun (d, a, b, isr, n0) ->
    match leaf_cuts d a b isr n0 with Some (v, _) -> Some (d, v, a, b) | None -> None) (log_calls_n p) in
  loop_filter := fun w -> List.for_all (fun (d, v, a, b) ->
    List.for_all (fun c -> not (List.mem_assoc c w.ta) || pres_val w (Typ_Var c) = Typ_Bool) (loop_cuts w d v a b)) leaves

let hkd_verdict p =
  oa_fixed := None;
  match oracle ~filt:{ no_filt with f_ld = true; f_hco = true } p ~strict:false ~ld:false with
  | `Yes top ->
    oa_fixed := Some (oa_of (sides p) top);
    let nl = nl_of p in
    img_br.(0) := 0;
    let v = List.fold_left (fun acc (d, a, b, isr, n0) ->
      match leaf_cuts d a b isr n0 with
      | Some (v, (_ :: _ as cuts)) ->
        (match acc, hkd_at ~leaf:(isr, n0) nl d (a, b) v cuts top with
         | "hkd_broken", _ | _, `Broken -> "hkd_broken"
         | "hkd_broken_ld", _ | _, `Broken_ld -> "hkd_broken_ld"
         | "hkd_broken_eq", _ | _, `Broken_eq -> "hkd_broken_eq"
         | "hkd_rechosen", _ | _, `Rechosen -> "hkd_rechosen"
         | _ -> "hkd_held")
      | _ -> acc) "hkd_held" (log_calls_n p) in
    (* option (ii)'s image check at the re-chosen leaves *)
    if !(img_br.(0)) > 0 then v ^ "_images_broken" else v
  | _ -> "no_witness"

let step_pinned () =
  let l = 0 and k = 1 and m = 2 in
  let p_ = pres 0 and q_ = pres 1 and z = pres 2 in
  let r = rv 0 and s_ = rv 1 and t = rv 2 in
  let lk f = Array.init nr_max f in
  [ (* the presence call joins p and q, whose classes Int and x the field call makes equal *)
    ("fcs", "FcStep across the presence and field calls",
     { lacks = Array.make nr_max [];
       kind = KR (Row_Maybe (l, Typ_Var p_, Typ_Int, Row_Var r), Row_Maybe (l, Typ_Var q_, Typ_Var (tv 0), Row_Var s_)) });
    (* r lacks l, so the bind cuts p first: the kind's lacks before the cut fail *)
    ("hk", "Hk fails at a variable leaf W binds",
     { lacks = lk (fun i -> if i = 0 then [ l ] else []);
       kind = KR (Row_Maybe (l, Typ_Var p_, Typ_Record (Row_Ext (m, Typ_Int, Row_Empty)), Row_Var r), Row_Var r) });
    (* r lacks l: W cuts z (the entry r lacks) and p (on the path to r inside z's field);
       the derivation reads z absent and may read p present *)
    ("hkd", "a cut presence below an entry the bound variable lacks",
     { lacks = lk (fun i -> if i = 0 || i = 2 then [ l ] else []);
       kind = KR (Row_Var r, Row_Maybe (l, Typ_Var z, Typ_Record (Row_Maybe (k, Typ_Var p_, Typ_Record (Row_Var r), Row_Empty)),
                                        Row_Var t)) });
    (* hkd with the inner rest a row variable that does not lack k: ld forces p present *)
    ("hkd2", "a cut presence below an absent entry, whose rest does not lack its label",
     { lacks = lk (fun i -> if i = 0 || i = 2 then [ l ] else []);
       kind = KR (Row_Var r, Row_Maybe (l, Typ_Var z, Typ_Record (Row_Maybe (k, Typ_Var p_, Typ_Record (Row_Var r), Row_Var s_)),
                                        Row_Var t)) }) ]

(* ---------------- main ---------------- *)

let () =
  let seed = ref 1 and n = ref 2000 and mode = ref "fuzz" and quiet = ref false and step_kind = ref "" in
  let only = ref [] and expect = ref "ok_some" and at_calls = ref false and one_top = ref false and at_fpo = ref false and fc_top = ref false in
  Arg.parse
    [ ("-seed", Arg.Set_int seed, "seed"); ("-n", Arg.Set_int n, "inputs");
      ("-budget", Arg.Set_int budget, "search nodes per oracle call");
      ("-pinned", Arg.Unit (fun () -> mode := "pinned"), "check the pinned examples");
      ("-oa_all", Arg.Set oa_all, "full_oa: skip every presence atom (BoolLacks alone)");
      ("-oa_rand", Arg.Set oa_rand, "full_oa: skip a random set of presence atoms, drawn per input");
      ("-rechoose", Arg.Set rechoose_req, "full_oa: also ask that every re-choice of O keep the witness a unifier");
      ("-hkdgen", Arg.Set hkd_gen, "generate inputs with one cut atom under two absent entries (stage 7.8dj)");
      ("-olgen", Arg.Set ol_gen, "generate inputs whose dead field W binds against a live one");
      ("-only", Arg.String (fun s -> only := String.split_on_char ',' s), "pinned ids to check (default all)");
      ("-fpo", Arg.Set at_fpo, "pinned: check FsPresOut at W's internal calls (verdict fpo_held, fpo_present or fpo_absent)");
      ("-calls", Arg.Set at_calls, "pinned: check the full ld at W's internal calls (verdict ld_held or ld_broken)");
      ("-expect", Arg.Set_string expect, "verdict every checked pinned example must get (default ok_some)");
      ("-agree", Arg.Set agree_only, "hco without the scalar-clash disjunct (RowsAgree)");
      ("-noprincipal", Arg.Clear check_principal, "skip principality");
      ("-witnesses", Arg.Set_int max_witnesses, "witnesses per principality check");
      ("-q", Arg.Set quiet, "only the summary");
      ("-ld", Arg.String (fun m -> ld_mode := (match List.assoc_opt m modes with
                                                | Some f -> f
                                                | None -> failwith "ld: full|tail|chain|split_tail|split_chain|live|live_b|full_oa|il");
                                     prem := !ld_mode), "ld form taken as premise");
      ("-preserve", Arg.Unit (fun () -> mode := "preserve"), "check which ld forms hold at W's internal calls");
      ("-presnest", Arg.Unit (fun () -> mode := "presnest"), "check FsPresOut at W's internal calls (stage 7.8cl)");
      ("-steps", Arg.Unit (fun () -> mode := "steps"), "check the step conditions of TRISA's carried premises (stage 7.8cw)");
      ("-steppinned", Arg.String (fun v -> mode := "steppinned"; step_kind := v),
       "fc|rv|hkd: the pinned examples of stage 7.8cw, verdict from FcStep, RowVarAt or HkD's cuts");
      ("-loopcut", Arg.Set loop_cut, "preserve, steps: take CutLoops as the loops cut_sim and rcut_sim close (stage 7.8db)");
      ("-onelabel", Arg.Set one_top, "presnest and random inputs: also require OneLabel of the input");
      ("-fieldclass", Arg.Unit (fun () -> fc_top := true; fc_req := true), "presnest, preserve, steps and random inputs: also require FieldClass of the input") ]
    (fun _ -> ()) "fuzz";
  if !mode = "steppinned" then begin
    let chosen = List.filter (fun (id, _, _) -> !only = [] || List.mem id !only) (step_pinned ()) in
    if !only <> [] && List.length chosen <> List.length !only then failwith "-only: unknown pinned id";
    let bad = ref 0 in
    List.iter (fun (id, what, p) ->
      let verdict = match !step_kind with "fc" -> fcstep_verdict p | "hkd" -> hkd_verdict p | _ -> rv_verdict p in
      let ok = verdict = !expect in
      if not ok then incr bad;
      Printf.printf "%s %-8s %-50s verdict=%s\n    %s\n    %s\n" (if ok then "ok  " else "FAIL") id what verdict
        (show p) (show_result p)) chosen;
    exit (if !bad = 0 then 0 else 1)
  end;
  if !mode = "pinned" then begin
    let chosen = List.filter (fun (id, _, _) -> !only = [] || List.mem id !only) (pinned ()) in
    if !only <> [] && List.length chosen <> List.length !only then failwith "-only: unknown pinned id";
    let bad = ref 0 in
    List.iter (fun (id, what, p) ->
      let v = classify p in
      let verdict = if !at_calls then calls_verdict p else if !at_fpo then fpo_verdict p else tag v in
      let ok = verdict = !expect in
      if not ok then incr bad;
      Printf.printf "%s %-8s %-50s verdict=%s\n    %s\n    %s\n" (if ok then "ok  " else "FAIL") id what
        verdict (describe p v) (show_result p)) chosen;
    if !bad > 0 then Printf.printf "%d pinned example(s) did not get the verdict %s\n" !bad !expect;
    exit (if !bad = 0 then 0 else 1)
  end;
  Random.init !seed;
  if !mode = "preserve" then exit (if preserve_run !n then 0 else 1);
  if !mode = "presnest" then exit (if presnest_run !n !one_top !fc_top then 0 else 1);
  if !mode = "steps" then exit (if steps_run !n then 0 else 1);
  let counts = Hashtbl.create 8 in
  let bump k = Hashtbl.replace counts k (1 + try Hashtbl.find counts k with Not_found -> 0) in
  let found = ref [] in
  for _ = 1 to !n do
    let p = gen () in
    oa_mask := Random.int (1 lsl np_max);
    let (t1, t2) = sides p in
    if !fc_top && not (field_class_ok (mk_d p.lacks) [ t1; t2 ]) then bump "no_fieldclass" else
    if !one_top && not (one_label_ok [ t1; t2 ]) then bump "no_onelabel" else
    let v = classify p in
    bump (tag v);
    (match v with
     | Unsound | Incomplete _ | Excl_hco _ | Excl_cut _ | Nold _ | Nonprincipal _ ->
       let (m, mv) = minimize p v in
       found := (m, mv) :: !found
     | _ -> ())
  done;
  Printf.printf "seed %d, %d inputs, budget %d, ld %s\n" !seed !n !budget (prem_name ());
  Hashtbl.iter (fun k c -> Printf.printf "  %-20s %d\n" k c) counts;
  (* group minimized failures by category and printed form *)
  let seen = Hashtbl.create 16 in
  List.iter (fun (m, mv) ->
    let key = tag mv ^ "|" ^ show m in
    if not (Hashtbl.mem seen key) then begin
      Hashtbl.replace seen key ();
      let extra =
        if !ld_mode = Chain || !ld_mode = Split_chain then begin
          let saved = !ld_mode in
          ld_mode := (if saved = Chain then Tail else Split_tail);
          let v2 = classify m in
          ld_mode := saved;
          if tag v2 = tag mv then "" else " [needs a chain: " ^ tag v2 ^ " under the spine-Bool form]"
        end else "" in
      if not !quiet then Printf.printf "\n[%s]%s %s\n" (tag mv) extra (describe m mv)
    end) (List.rev !found);
  let bad = List.exists (fun (_, v) -> match v with Unsound | Incomplete _ | Nonprincipal _ -> true | _ -> false) !found in
  exit (if bad then 1 else 0)
