(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Alcotest

let lint_exe () =
  let candidates =
    [
      Filename.concat (Sys.getcwd ()) "../bin/abella_lint.exe";
      Filename.concat (Sys.getcwd ()) "_build/default/bin/abella_lint.exe";
      Filename.concat (Sys.getcwd ()) "bin/abella_lint.exe";
    ]
  in
  match List.find_opt Sys.file_exists candidates with
  | Some p -> p
  | None -> failf "Cannot find abella_lint.exe in %s" (Sys.getcwd ())

let contains_sub ~needle haystack =
  let nl = String.length needle and hl = String.length haystack in
  let rec spin i =
    i + nl <= hl && (String.sub haystack i nl = needle || spin (i + 1))
  in
  nl = 0 || spin 0

let make_temp ?(suffix = ".thm") content =
  let path, oc = Filename.open_temp_file "abella_lint_test_" suffix in
  output_string oc content ;
  close_out oc ;
  path

let with_temp ?suffix content f =
  let path = make_temp ?suffix content in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () -> f path)

let read_all ic =
  let buf = Buffer.create 256 in
  (try
     while true do
       Buffer.add_channel buf ic 4096
     done
   with End_of_file -> ()) ;
  Buffer.contents buf

(* Run the linter, capturing stdout, stderr and the exit code. *)
let run_lint args =
  let exe = lint_exe () in
  let out_r, out_w = Unix.pipe () in
  let err_r, err_w = Unix.pipe () in
  Unix.set_close_on_exec out_w ;
  Unix.set_close_on_exec err_w ;
  let argv = Array.of_list (exe :: args) in
  let pid =
    Unix.create_process exe argv Unix.stdin out_w err_w
  in
  Unix.close out_w ;
  Unix.close err_w ;
  let stdout = read_all (Unix.in_channel_of_descr out_r) in
  let stderr = read_all (Unix.in_channel_of_descr err_r) in
  let _, status = Unix.waitpid [] pid in
  let code =
    match status with
    | Unix.WEXITED c -> c
    | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> -1
  in
  (code, stdout, stderr)

let test_clean () =
  with_temp "Theorem a : true.\n\nTheorem b : true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 0 code ;
      check string "stdout" "" stdout)

let test_bad () =
  with_temp "Theorem a : true.\nTheorem b : true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" path)
        stdout)

let test_multiple_files () =
  with_temp "Theorem a : true.\n\nTheorem b : true.\n" (fun clean ->
      with_temp "Theorem a : true.\nTheorem b : true.\n" (fun bad ->
          let code, stdout, _ = run_lint [ clean; bad ] in
          check int "exit code" 1 code ;
          check string "stdout"
            (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" bad)
            stdout ;
          let code2, stdout2, _ = run_lint [ bad; clean ] in
          check int "exit code reversed" 1 code2 ;
          check string "stdout reversed"
            (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" bad)
            stdout2))

let test_missing_file () =
  let dir = Filename.temp_dir "" "abella_lint" in
  let missing = Filename.concat dir "abella_lint_missing_zzz.thm" in
  let code, stdout, stderr = run_lint [ missing ] in
  check int "exit code" 2 code ;
  check string "stdout" "" stdout ;
  check bool "stderr mentions path" true
    (contains_sub ~needle:missing stderr) ;
  with_temp "Theorem a : true.\nTheorem b : true.\n" (fun bad ->
      let code2, _stdout2, stderr2 = run_lint [ bad; missing ] in
      check int "exit code with bad and missing" 2 code2 ;
      check bool "stderr mentions missing path" true
        (contains_sub ~needle:missing stderr2))

let test_module_rule () =
  with_temp "Module Foo.\nTheorem t : true.\nEnd Foo.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf
           "%s:1: missing blank line after 'Module'\n\
            %s:2: missing blank line before 'Theorem'\n"
           path path)
        stdout)

let test_thmod_first_module () =
  with_temp ~suffix:".thmod"
    "Kind a type.\nModule Foo.\n\nEnd Foo.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 0 code ;
      check string "stdout" "" stdout)

let test_thm_first_module () =
  with_temp "Kind a type.\nModule Foo.\n\nEnd Foo.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:2: missing blank line before 'Module'\n" path)
        stdout)

let test_second_module () =
  with_temp ~suffix:".thmod" "Module A.\n\nEnd A.\nModule B.\n\nEnd B.\n"
    (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf
           "%s:3: missing blank line after 'End'\n\
            %s:4: missing blank line before 'Module'\n"
           path path)
        stdout)

let test_end_rule () =
  with_temp "End Foo.\nTheorem t : true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf
           "%s:1: missing blank line after 'End'\n\
            %s:2: missing blank line before 'Theorem'\n"
           path path)
        stdout)

let test_parse_error () =
  with_temp "Theorem foo true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:1: syntax error at character 13\n" path)
        stdout)

let test_unclosed_comment () =
  with_temp "Theorem a : true.\n/* oops\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:2: unclosed comment\n" path)
        stdout)

let test_keyword_identifier () =
  with_temp "Kind split type.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:1: keyword 'split' used as an identifier\n" path)
        stdout)

let () =
  Alcotest.run "abella_lint_cli"
    [
      ( "cli",
        [
          test_case "clean file" `Quick test_clean;
          test_case "bad file" `Quick test_bad;
          test_case "multiple files" `Quick test_multiple_files;
          test_case "missing file" `Quick test_missing_file;
          test_case "module rule" `Quick test_module_rule;
          test_case "thmod first module" `Quick test_thmod_first_module;
          test_case "thm first module" `Quick test_thm_first_module;
          test_case "second module" `Quick test_second_module;
          test_case "end rule" `Quick test_end_rule;
          test_case "parse error" `Quick test_parse_error;
          test_case "unclosed comment" `Quick test_unclosed_comment;
          test_case "keyword identifier" `Quick test_keyword_identifier;
        ] );
    ]
