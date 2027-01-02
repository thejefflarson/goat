(* Runs the extracted [untry] on each program as the checker reads it before its
   [?] rewrite, and compares the result with what the rewrite made of it. *)

open Goat_terms
open Terms

let wrapper s =
  match parse s with
  | L [A "wrap"; g; failure; success] -> (group g, (num failure, num success))
  | _ -> failwith "not a wrapper"

let () =
  let lines = read_lines Sys.argv.(1) in
  match lines with
  | header :: programs when programs <> [] ->
      let w =
        match String.split_on_char '\t' header with
        | ["W"; option; result] ->
            let option = wrapper option and result = wrapper result in
            fun is_result -> if is_result then result else option
        | _ -> failwith "no wrapper line"
      in
      let differ =
        List.filter_map
          (fun line ->
            match String.split_on_char '\t' line with
            | [pre; post; source] ->
                if untry w (term (parse pre)) = term (parse post) then None else Some source
            | _ -> failwith ("bad line: " ^ line))
          programs
      in
      Printf.printf "tries: %d programs, %d differ\n" (List.length programs) (List.length differ);
      List.iter (Printf.printf "  differs: %s\n") differ;
      if differ <> [] then exit 1
  | _ ->
      prerr_endline "tries: nothing to compare";
      exit 1
