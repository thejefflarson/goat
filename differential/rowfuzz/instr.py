"""Make instrumented copies (and mutants) of the extracted W.

usage: python3 instr.py <goat_infer.ml> <outdir>
Writes <outdir>/<variant>/goat_infer.ml for each variant.
"""
import os, re, sys

src = open(sys.argv[1]).read()
out = sys.argv[2]

PRELUDE = """
let trace : string list ref = ref []
let note s = trace := s :: !trace
let logging = ref false
let calls : Obj.t list ref = ref []
"""

MAXCUT = """
let rec occ_pres_max a = function
  | Typ_Arrow (x, y) -> occ_pres_max a x @ occ_pres_max a y
  | Typ_Record r -> occ_pres_row_max a r
  | Typ_Grp (_, x) -> occ_pres_max a x
  | _ -> []
and occ_pres_row_max a = function
  | Row_Ext (_, t, r') -> occ_pres_max a t @ occ_pres_row_max a r'
  | Row_Maybe (_, Typ_Var p, t, r') -> (if occ_any a t then [p] else []) @ occ_pres_max a t @ occ_pres_row_max a r'
  | Row_Maybe (_, p, t, r') -> (if is_abs p then [] else occ_pres_max a t) @ occ_pres_row_max a r'
  | _ -> []
"""

MAXCUT_R = """
let rec rocc_pres_max r = function
  | Typ_Arrow (x, y) -> rocc_pres_max r x @ rocc_pres_max r y
  | Typ_Record r0 -> rocc_pres_row_max r r0
  | Typ_Grp (_, x) -> rocc_pres_max r x
  | _ -> []
and rocc_pres_row_max r = function
  | Row_Ext (_, t, r') -> rocc_pres_max r t @ rocc_pres_row_max r r'
  | Row_Maybe (_, Typ_Var p, t, r') -> (if rocc_any r t then [p] else []) @ rocc_pres_max r t @ rocc_pres_row_max r r'
  | Row_Maybe (_, p, t, r') -> (if is_abs p then [] else rocc_pres_max r t) @ rocc_pres_row_max r r'
  | _ -> []
"""

def must_replace(s, old, new, count=1):
    assert s.count(old) == count, (old[:60], s.count(old))
    return s.replace(old, new)

def wrap(s, header, rawheader, before_marker, wrapper):
    s = must_replace(s, header, rawheader)
    s = must_replace(s, before_marker, wrapper + "\n" + before_marker)
    return s

def instrument(s):
    # trace prelude right after the first type definitions: put it at the top.
    s = PRELUDE + s
    s = wrap(s,
        "let absent_clash d n0 l p t0 t' r1 r2 =",
        "let absent_clash_raw d n0 l p t0 t' r1 r2 =",
        "(** val absent_forced :",
        """let absent_clash d n0 l p t0 t' r1 r2 =
  let res = absent_clash_raw d n0 l p t0 t' r1 r2 in
  (match res with
   | None ->
     let d1 = lack_both d n0 l r1 r2 in
     note (Printf.sprintf "absent_clash:none pres=%s clash=%b lack1=%b lack2=%b"
       (match p with Typ_Var _ -> "var" | Typ_Bool -> "bool" | Typ_Unit -> "unit" | _ -> "other")
       (clash d t0 t') (rlacksD d1 l r1) (rlacksD d1 l r2))
   | Some _ -> note (match p with Typ_Bool -> "absent_clash:bool_case" | _ -> "absent_clash:some"));
  res
""")
    s = wrap(s,
        "let absent_forced d n0 p l r1' =",
        "let absent_forced_raw d n0 p l r1' =",
        "(** val unify_tD :",
        """let absent_forced d n0 p l r1' =
  let res = absent_forced_raw d n0 p l r1' in
  (match res with
   | None -> note (Printf.sprintf "absent_forced:none pres=%s"
       (match p with Typ_Var _ -> "var" | Typ_Bool -> "bool" | Typ_Unit -> "unit" | _ -> "other"))
   | Some _ -> note "absent_forced:some");
  res
""")
    s = wrap(s,
        "let rec rewrite_row l av d r n0 =",
        "let rec rewrite_row_raw l av d r n0 =",
        "(** val row_head :",
        """let rewrite_row l av d r n0 =
  let res = rewrite_row_raw l av d r n0 in
  (match res with None -> note "rewrite_row:none" | Some _ -> ());
  res
""")
    # internal recursion of rewrite_row_raw
    s = must_replace(s, "else (match rewrite_row l av d r'' n0 with",
                        "else (match rewrite_row_raw l av d r'' n0 with", count=2)
    s = wrap(s,
        "let bind_rowD d r r0 n0 =",
        "let bind_rowD_raw d r r0 n0 =",
        "(** val occ_any :",
        """let bind_rowD d r r0 n0 =
  let res = bind_rowD_raw d r r0 n0 in
  (match res with None -> note (Printf.sprintf "bind_rowD:none occ=%b" (occR r r0)) | Some _ -> ());
  res
""")
    s = wrap(s,
        "let bind_propD d a t0 n0 =",
        "let bind_propD_raw d a t0 n0 =",
        "(** val rewrite_row :",
        """let bind_propD d a t0 n0 =
  let res = bind_propD_raw d a t0 n0 in
  (match res with None -> note (Printf.sprintf "bind_propD:none occ=%b" (occT a t0)) | Some _ -> ());
  res
""")
    s = must_replace(s, "let rec unify_tD f d t1 t2 n0 =\n",
        "let rec unify_tD f d t1 t2 n0 =\n  if !logging then calls := Obj.repr (d, t1, t2, false, n0) :: !calls;\n")
    s = must_replace(s, "and unify_rD f d r1 r2 n0 =\n",
        "and unify_rD f d r1 r2 n0 =\n  if !logging then calls := Obj.repr (d, Typ_Record r1, Typ_Record r2, true, n0) :: !calls;\n")
    s = must_replace(s, "(** val bind_prop_nf :", MAXCUT + "\n(** val bind_prop_nf :")
    s = must_replace(s, "(** val bind_row_nf :", MAXCUT_R + "\n(** val bind_row_nf :")
    s = wrap(s, "let bind_prop_nf d a t0 n0 =", "let bind_prop_nf_raw d a t0 n0 =", "(** val bind_propD :",
        """let bind_prop_nf d a t0 n0 =
  note ("cut:" ^ String.concat "," (List.map string_of_int (occ_pres_max a t0)));
  bind_prop_nf_raw d a t0 n0
""")
    s = wrap(s, "let bind_row_nf d r r0 n0 =", "let bind_row_nf_raw d r r0 n0 =", "(** val bind_rowD :",
        """let bind_row_nf d r r0 n0 =
  note ("cut:" ^ String.concat "," (List.map string_of_int (abs_vars (d.drk r) r0 @ rocc_pres_row_max r r0)));
  bind_row_nf_raw d r r0 n0
""")
    return s

ABS_CLASH_BODY_START = "let absent_clash_raw d n0 l p t0 t' r1 r2 =\n"

def mutant_cc(s):
    # before 7.8cc: no recorded lack, and no Bool case (that came in 7.8cd)
    old = s[s.index(ABS_CLASH_BODY_START):s.index("let absent_clash d n0 l p t0 t' r1 r2 =")]
    new = ABS_CLASH_BODY_START + """  match p with
  | Typ_Var p0 ->
    if (&&) ((&&) ((&&) (clash d t0 t') (sat_b d (d.dsort p0) Typ_Bool)) (rlacksD d l r1)) (rlacksD d l r2)
    then Some ((p0 :: []), d)
    else None
  | _ -> None

"""
    return s.replace(old, new)

def mutant_cd(s):
    old = s[s.index(ABS_CLASH_BODY_START):s.index("let absent_clash d n0 l p t0 t' r1 r2 =")]
    new = old.replace("  | Typ_Bool ->\n", "  | Typ_Bool when false ->\n", 1)
    assert new != old
    return s.replace(old, new)

def mutant_ce(s):
    s = must_replace(s, "(** val bind_row_nf :",
        "let lack_pres d _ _ _ = d\nlet lack_pres_row d _ _ _ = d\n\n(** val bind_row_nf :")
    return s

def mutant_dv(s):
    # before 7.8ch: lack_pres enters the field of a cut entry and of one already Bool
    return must_replace(s, "(** val bind_row_nf :", """let rec lack_pres d n0 ps = function
| Typ_Arrow (a, b) -> lack_pres (lack_pres d n0 ps a) n0 ps b
| Typ_Record r -> lack_pres_row d n0 ps r
| Typ_Grp (_, a) -> lack_pres d n0 ps a
| _ -> d
and lack_pres_row d n0 ps = function
| Row_Ext (_, t0, r') -> lack_pres_row (lack_pres d n0 ps t0) n0 ps r'
| Row_Maybe (l, Typ_Var p, t0, r') when in_dec Atom.eq_dec p ps ->
  lack_pres_row (lack_pres (if tail_lacks d l r' then d else lack_tail d n0 l r') n0 ps t0) n0 ps r'
| Row_Maybe (_, _, t0, r') -> lack_pres_row (lack_pres d n0 ps t0) n0 ps r'
| _ -> d

(** val bind_row_nf :""")

def undo_fresh_lack(s):
    # before the partner rest's lack: rewrite_rowD returns rewrite_row's environment
    return must_replace(s, "(** val rewrite_rowD :", "let lack_rest d _ _ _ _ = d\n\n(** val rewrite_rowD :")

# the extraction may break the line between the two arguments
FIELD_NF = re.compile(r"unify_tD f' d1 \(nfT d1 \(apT sp \(apT s0 t0\)\)\)\s+\(nfT d1 \(apT sp t'\)\) n2")
FIELD_RAW = "unify_tD f' d1 (apT sp (apT s0 t0)) (apT sp t') n2"

def field_view(s, nf):
    # what the fuzzer's FsPresOut check reads as the field call's inputs
    return s + "\nlet fs_field_view d t = " + ("nfT d t" if nf else "ignore d; t") + "\n"

def mutant_fcd(s):
    # before 7.8co: the field call of unify_rD gets the fields as they stand
    s, k = FIELD_NF.subn(FIELD_RAW, s)
    assert k == 2, ("field call", k)
    return field_view(s, False)

def mutant_fcs(s):
    # the field call skipped: the presence call joins two classes the field call never makes equal
    s, k = FIELD_NF.subn("(Some ((sid, d1), n2))", s)
    assert k == 2, ("field call", k)
    return s

ERASE = """
let rec eraseT t = match t with
| Typ_Arrow (a, b) -> Typ_Arrow (eraseT a, eraseT b)
| Typ_Record r -> Typ_Record (eraseR r)
| Typ_Grp (w, a) -> Typ_Grp (w, eraseT a)
| _ -> t
and eraseR r = match r with
| Row_Ext (l, t, r') -> Row_Ext (l, eraseT t, eraseR r')
| Row_Maybe (l, p, t, r') -> Row_Maybe (l, p, (if is_abs p then Typ_Unit else eraseT t), eraseR r')
| _ -> r
"""

def erased(s):
    # stage 7.8dj: the bindings read their type with the field of every entry whose presence
    # is literally Bool erased, so W's occurs check skips what its cut walks skip.  The
    # conversion needs no change: req_absf already ignores such a field.
    s = must_replace(s, "(** val bind_prop0 :", ERASE + "\n(** val bind_prop0 :")
    for head, v, f in [("let bind_prop0 d a t0 n0 =\n", "t0", "eraseT"), ("let bind_row0 d r r0 n0 =\n", "r0", "eraseR"),
                       ("let bind_prop d a t0 n0 =\n", "t0", "eraseT"), ("let bind_row d r r0 n0 =\n", "r0", "eraseR")]:
        s = must_replace(s, head, head + "  let %s = %s %s in\n" % (v, f, v))
    return s

# The older fixes are undone on a W that also lacks the newer one, as it was then: with
# the partner rest's lack recorded, their pinned examples unify without them.
inst = instrument(src)
base = field_view(inst, True)
variants = {"cur": base, "m_cc": undo_fresh_lack(mutant_cc(base)), "m_cd": undo_fresh_lack(mutant_cd(base)),
            "m_ce": undo_fresh_lack(mutant_ce(base)), "m_fl": undo_fresh_lack(base), "m_dv": mutant_dv(base),
            "m_fcd": mutant_fcd(inst), "m_fcs": mutant_fcs(base)}
variants["er"] = erased(base)
for name, text in variants.items():
    os.makedirs(os.path.join(out, name), exist_ok=True)
    open(os.path.join(out, name, "goat_infer.ml"), "w").write(text)
