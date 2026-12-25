(* The outermost constructs of a unit: its statics and implanted constants, the bodies of its subroutines,
   and its top-level statements. *)
From M3 Require Export Reqs.

(* a root is named by the declaration, not by where it stands among the declarations *)
Definition root (tag : nat) (name : string) : path :=
  500 :: map Ascii.nat_of_ascii (list_ascii_of_string name) ++ [1000 + tag].

Section Roots.
Variable P : program.

Definition is_static (s : stmt) : bool := match s with SStatic _ _ _ => true | _ => false end.
Definition statics : list stmt := filter is_static (p_top P).
Definition tops : list stmt := filter (fun s => negb (is_static s)) (p_top P).

Definition static_path (s : stmt) : path := match s with SStatic x _ _ => root 0 x | _ => [] end.
Definition static_globs : list (string * bnd) :=
  flat_map (fun s => match s with
                     | SStatic x a _ => [(x, Bd (tyof (root 0 x)) (is_open a) (root 0 x) x)]
                     | _ => [] end) statics.
Definition const_path (im : idecl) (name : string) : path := root 2 (i_key im ++ "." ++ name).
Definition const_globs : list (string * bnd) :=
  flat_map (fun im => map (fun c => let '(name, a, _) := c in
                             (ckey im name, Bd (tyof (const_path im name)) (is_open a) (const_path im name) name))
                          (i_consts im)) (p_impls P).
Definition globals : list (string * bnd) := static_globs ++ const_globs.

(* the body of f at [r]: its receiver, parameters and result are declarations with written types *)
Definition body_sites_g (G : list (string * bnd)) (f : fdecl) (tp : list string) (bounds : list (string * string))
  (self : option (wty * option (option (tribe * mods)))) (brk : bool) (r : path) : list site :=
  match f_body f with
  | None => []
  | Some blk =>
      let g0 := Scp [] G (f_gen f ++ tp) (f_bounds f ++ bounds) None [] [] None (f_with f) in
      (* selftype: the type of the implantation, written once *)
      let st := match self with Some (w, _) => [XS (4 :: r) g0 (SLet "" (Some w) None)] | None => [] end in
      let me := match self with Some _ => Some (tyof (4 :: r)) | None => None end in
      let g1 := Scp [] G (stps g0) (sbounds g0) None [] [] me (swith g0) in
      let recv := match self with
                  | Some (w, Some k) =>
                      let t := match k with
                               | Some (tr, md) => if brk then TSlice tr md TSelf else TRef tr md TSelf
                               | None => TSelf
                               end in
                      [("self"%string, t)]
                  | _ => []
                  end in
      let params := recv ++ f_params f ++ f_deps f in
      let decls := numbered (fun j q => (j :: 1 :: r, SLet (fst q) (Some (snd q)) None)) 0 params in
      let g2 := fold_left (fun g d => after (fst d) g (snd d)) decls g1 in
      let rett := match f_ret f with Some t => [XS (2 :: r) g2 (SLet "" (Some t) None)] | None => [] end in
      let g3 := Scp (svars g2) (sglobs g2) (stps g2) (sbounds g2)
                   (match f_ret f with Some _ => Some (tyof (2 :: r)) | None => None end) [] [] me (swith g2) in
      st ++ snd (fold_left (fun acc d => (after (fst d) (fst acc) (snd d), snd acc ++ [XS (fst d) (fst acc) (snd d)]))
                           decls (g1, [])) ++ rett ++ [XE (0 :: r) g3 (EBlock None blk) None]
  end.

Definition body_sites := body_sites_g globals.

Definition roots : list site :=
  let g0 := scope0 globals in
  map (fun s => XS (static_path s) g0 s) statics
  ++ flat_map (fun im => map (fun c => let '(name, a, y) := c in
                                XS (const_path im name) (Sc [] globals (i_gen im) [] None [] [] None)
                                   (SStatic name a y)) (i_consts im)) (p_impls P)
  ++ flat_map (fun f => body_sites f [] [] None false (root 1 (f_name f))) (p_fns P)
  ++ flat_map (fun im => flat_map (fun md => body_sites (m_fn md) (i_gen im) (i_bounds im)
                                     (Some (i_self im, m_self md)) (m_bracket md) (root 3 (i_key im ++ "." ++ f_name (m_fn md))))
                                  (i_methods im)) (p_impls P)
  ++ flat_map (fun e => let '(n, a, y) := e in
                        [XS (root 4 n) g0 (match a with Some t => SLet ""%string (Some t) (Some y) | None => SExpr y end)])
              (p_outer P)
  ++ thread [1004] g0 0 tops.

End Roots.
