(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

let read_file path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
      let n = in_channel_length ic in
      if n = 0 then ""
      else really_input_string ic n)

let is_source_file path =
  Filename.check_suffix path ".thm" || Filename.check_suffix path ".thmod"

let run recursive files =
  let saw_violation = ref false in
  let saw_error = ref false in
  let report_error path message =
    saw_error := true ;
    Printf.eprintf "%s: %s\n%!" path message
  in
  let files =
    Abella_inputs.expand ~recursive
      ~accept:is_source_file
      ~ignore_names:Abella_inputs.default_ignore_names
      ~on_error:report_error files
  in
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
      | Sys_error msg ->
          report_error path (Abella_inputs.without_path_prefix path msg)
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
