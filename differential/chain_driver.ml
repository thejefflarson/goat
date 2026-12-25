(* Builds the extracted [chain_form] for each list destructuring the checker
   lowered as a chain, and compares it with the term lowering made. *)

open Goat_terms
open Terms

(* The label of the one function a trap declares is free, and the checker's
   differs from the model's [diverge]. *)
let rec traps_as_diverge = function
  | E_letrec
      ( Fs_cons (l, E_abs (E_app (E_proj (E_fvar_b 1, a), E_fvar_b 0)), Fs_nil),
        E_app (E_proj (E_fvar_b 0, b), E_unit) )
    when a = l && b = l ->
      diverge
  | E_let (v, b) -> E_let (traps_as_diverge v, traps_as_diverge b)
  | E_match (g, s, ars) -> E_match (g, traps_as_diverge s, arms_of ars)
  | e -> e

and arms_of = function
  | Arms_nil -> Arms_nil
  | Arms_else e -> Arms_else (traps_as_diverge e)
  | Arms_cons (tag, body, rest) -> Arms_cons (tag, traps_as_diverge body, arms_of rest)

let list_tags s =
  match parse s with
  | L [A "list"; g; empty; link] -> (group g, num empty, num link)
  | _ -> failwith "not the list tags"

let rec atoms avoiding count =
  if count = 0 then []
  else
    let a = Atom.fresh avoiding in
    a :: atoms (a :: avoiding) (count - 1)

(* The model's chain for a pattern of [leading] names, and a rest name when
   [rest], in a program that ends in the [result]th of them. *)
let model (w, tge, tgl) leading rest result source =
  let count = leading + if rest then 1 else 0 in
  match atoms [] (count + 2 + leading) with
  | s :: d :: others ->
      let names = List.filteri (fun i _ -> i < count) others in
      let cs = List.filteri (fun i _ -> i >= count) others in
      let spelled i = [ Char.chr (Char.code 'a' + i) ] in
      let var_of x = List.nth names (Char.code (List.hd x) - Char.code 'a') in
      let body = if count = 0 then E_num 0 else E_fvar_f (List.nth names result) in
      let xs = List.init leading spelled in
      let ro = if rest then Some (spelled leading) else None in
      chain_form w tge tgl var_of xs ro body s cs d source
  | _ -> failwith "too few atoms"

let agrees line =
  match String.split_on_char '\t' line with
  | [ leading; rest; result; tags; program; source ] -> (
      match term (parse program) with
      | E_letrec (_, (E_let (value, _) as chain)) ->
          let modelled =
            model (list_tags tags) (int_of_string leading) (rest = "1") (int_of_string result) value
          in
          if traps_as_diverge chain = modelled then None else Some source
      | _ -> Some source)
  | _ -> failwith ("bad line: " ^ line)

let () =
  match read_lines Sys.argv.(1) with
  | [] ->
      prerr_endline "chain: nothing to compare";
      exit 1
  | programs ->
      let differ = List.filter_map agrees programs in
      Printf.printf "chain: %d programs, %d differ\n" (List.length programs) (List.length differ);
      List.iter (Printf.printf "  differs: %s\n") differ;
      if differ <> [] then exit 1
