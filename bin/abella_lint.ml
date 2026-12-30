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

let run files =
  let saw_violation = ref false in
  let saw_error = ref false in
  List.iter
    (fun path ->
      try
        let content = read_file path in
        let violations = Abella_lint_lib.lint_string content in
        if violations <> [] then saw_violation := true ;
        List.iter
          (fun v ->
            print_endline (Abella_lint_lib.format_line ~file:path v))
          violations
      with
      | Sys_error msg ->
          saw_error := true ;
          Printf.eprintf "%s: %s\n%!" path msg
      | exn ->
          saw_error := true ;
          Printf.eprintf "%s: %s\n%!" path (Printexc.to_string exn))
    files ;
  flush stdout ;
  if !saw_error then 2 else if !saw_violation then 1 else 0

let () =
  let open Cmdliner in
  let files =
    let doc = "Abella source file to lint." in
    Arg.(value @@ pos_all string [] @@ info [] ~docv:"FILE" ~doc)
  in
  let doc =
    "Lint Abella files: require a blank line before every toplevel \
     command and after a Module header."
  in
  let info = Cmd.info "abella_lint" ~doc ~exits:[] in
  let cmd = Cmd.v info Term.(const (fun fs -> exit (run fs)) $ files) in
  Cmd.eval cmd |> ignore
