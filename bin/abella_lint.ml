(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

let long_path = Abella_lib.Extensions.Filename.long_path

let read_file path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
      let n = in_channel_length ic in
      if n = 0 then ""
      else really_input_string ic n)

let ignore_list = [ "node_modules" ; "build" ; "dist" ; "css" ; "js" ]

let is_source_file path =
  Filename.check_suffix path ".thm" || Filename.check_suffix path ".thmod"

(* Expands directory arguments recursively when [recursive]. Only
   .thm/.thmod regular files are collected below a directory, in
   sorted depth-first order; symlinks are not followed, so a link
   cycle cannot make traversal diverge. Explicit file arguments are
   kept as-is, and a missing argument is kept too so that linting it
   reports the read error. *)
let expand_inputs ~recursive ~report_error inputs =
  let rec expand_directory dir =
    let entries =
      try Sys.readdir (long_path dir)
      with Sys_error msg ->
        report_error dir msg ;
        [||]
    in
    Array.fast_sort String.compare entries ;
    Array.to_list entries
    |> List.concat_map (fun entry ->
           expand_discovered (Filename.concat dir entry))
  and expand_discovered path =
    if List.mem (Filename.basename path) ignore_list then []
    else begin
      try
        match (Unix.lstat (long_path path)).st_kind with
        | Unix.S_DIR -> expand_directory path
        | Unix.S_REG when is_source_file path -> [ path ]
        | _ -> []
      with Unix.Unix_error (error, _, _) ->
        report_error path (Unix.error_message error) ;
        []
    end
  in
  if not recursive then inputs
  else
    List.concat_map
      (fun path ->
        try
          match (Unix.stat (long_path path)).st_kind with
          | Unix.S_DIR -> expand_directory path
          | _ -> [ path ]
        with Unix.Unix_error _ -> [ path ])
      inputs

let run recursive files =
  let saw_violation = ref false in
  let saw_error = ref false in
  let report_error path message =
    saw_error := true ;
    Printf.eprintf "%s: %s\n%!" path message
  in
  let files = expand_inputs ~recursive ~report_error files in
  List.iter
    (fun path ->
      try
        let content = read_file path in
        let violations = Abella_lint_lib.lint_string ~file:path content in
        if violations <> [] then saw_violation := true ;
        List.iter
          (fun v ->
            print_endline (Abella_lint_lib.format_line ~file:path v))
          violations
      with
      | Sys_error msg -> report_error path msg
      | exn -> report_error path (Printexc.to_string exn))
    files ;
  flush stdout ;
  if !saw_error then 2 else if !saw_violation then 1 else 0

let () =
  let open Cmdliner in
  let recursive =
    let doc = "Recursively lint .thm and .thmod files under \
               directories." in
    Arg.(value @@ flag @@ info [ "r" ] ~doc)
  in
  let files =
    let doc = "Abella source file to lint, or a directory \
               (with $(b,-r))." in
    Arg.(value @@ pos_all string [] @@ info [] ~docv:"FILE" ~doc)
  in
  let doc = "Lint Abella .thm and .thmod files" in
  let info = Cmd.info "abella_lint" ~doc ~exits:[] in
  let cmd =
    Cmd.v info
      Term.(const (fun recursive fs -> exit (run recursive fs))
              $ recursive $ files)
  in
  Cmd.eval cmd |> ignore
