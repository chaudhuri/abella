(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(* Shared expansion of command-line input files for the tools that
   accept directories with [-r] ([abella_doc], [abella_dep], and
   [abella_lint]). *)

let long_path = Abella_lib.Extensions.Filename.long_path

let default_ignore_names =
  [ "_build" ; "node_modules" ; "build" ; "dist" ; "css" ; "js" ]

(* [Sys_error] messages already carry the path; callers reporting
   errors as [<path>: <message>] strip the duplicate prefix. *)
let without_path_prefix path message =
  let prefix = path ^ ": " in
  if String.starts_with ~prefix message then
    String.sub message (String.length prefix)
      (String.length message - String.length prefix)
  else message

let is_hidden_dir path =
  String.starts_with ~prefix:"." (Filename.basename path)

(* The set of files determined by the input paths, in first-seen
   order, deduplicated by canonical path. Directories are traversed
   in sorted depth-first order when [recursive]; a directory given
   without [recursive] is reported through [on_error]. Discovered
   entries whose basename is in [ignore_names], and discovered
   hidden directories, are skipped; an explicitly named directory
   is always traversed. [accept] filters discovered regular files
   (and file symlinks to them); directly named regular files are
   always included. Discovered directory symlinks are skipped so
   traversal cannot cycle, while symlinks named directly are
   followed. [on_error] receives a path and a message without a
   path prefix; it may raise to stop expansion. *)
let expand ~recursive ~accept ~ignore_names ~on_error inputs =
  let seen : (string, unit) Hashtbl.t = Hashtbl.create 19 in
  let collect path =
    let key = Abella_lib.Filepath.canonical_key path in
    if Hashtbl.mem seen key then []
    else begin
      Hashtbl.replace seen key () ;
      [ path ]
    end
  in
  let rec expand_directory dir =
    let entries =
      try Sys.readdir (long_path dir)
      with Sys_error msg ->
        on_error dir (without_path_prefix dir msg) ;
        [||]
    in
    Array.fast_sort String.compare entries ;
    Array.to_list entries
    |> List.concat_map (fun entry ->
           expand_discovered (Filename.concat dir entry))
  and expand_discovered path =
    if List.mem (Filename.basename path) ignore_names then []
    else begin
      try
        match (Unix.lstat (long_path path)).st_kind with
        | Unix.S_DIR when not (is_hidden_dir path) ->
            expand_directory path
        | Unix.S_REG when accept path -> collect path
        | Unix.S_LNK -> expand_link path
        | _ -> []
      with Unix.Unix_error (error, _, _) ->
        on_error path (Unix.error_message error) ;
        []
    end
  and expand_link path =
    (* Only file symlinks are followed; a dangling link is skipped. *)
    try
      match (Unix.stat (long_path path)).st_kind with
      | Unix.S_REG when accept path -> collect path
      | _ -> []
    with Unix.Unix_error _ -> []
  in
  List.concat_map
    (fun path ->
      try
        match (Unix.stat (long_path path)).st_kind with
        | Unix.S_DIR ->
            if recursive then expand_directory path
            else begin
              on_error path "is a directory (pass -r to recurse)" ;
              []
            end
        | Unix.S_REG -> collect path
        | _ ->
            on_error path "unsupported file type" ;
            []
      with Unix.Unix_error (error, _, _) ->
        on_error path (Unix.error_message error) ;
        [])
    inputs
