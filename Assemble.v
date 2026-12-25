(* The outermost constructs of a unit, what all constructs state, and the numbering of the names. *)
From M3 Require Export Translate Roots.

Section Unit_.
Variable P : program.
Notation roots := (roots P).
Notation statics := (statics P).
Definition all_sites : list site := sites P roots.
Definition outs : list out := map (local P) all_sites.

(* §5.12 (the values that flow to a construct; item 6): what no value reaches has none; a loop that no break leaves falls through *)
Definition pmem (p : path) (l : list path) : bool := existsb (path_eqb p) l.
Definition fall_rels (p : path) : list srel := shaped (At p [1]) void_ [] ++ [Fl (At p [1]) (tyof p)].
(* (the outputs are passed down, so that evaluation computes them once) *)
Definition falls_of (os : list out) (marked : list path) : list path :=
  flat_map ofall os.
Definition none_constructs (os : list out) (marked : list path) : list srel :=
  flat_map (fun p => if pmem p marked then [] else [NoVal (tyof p)]) (flat_map ocons os).
Definition none_bindings (os : list out) (marked : list path) : list srel :=
  flat_map (fun d => if pmem (bkey d) marked then [] else [NoVal (bnode d)]) (flat_map oopen os).
Definition rels_of (os : list out) : list srel :=
  let m := flat_map omarks os in
  let f := falls_of os m in
  let am := m ++ f in
  flat_map orels os ++ flat_map fall_rels f ++ none_constructs os am ++ none_bindings os am.
Definition text_rels : list srel := rels_of outs.
Definition text_reqs : list sreq := flat_map oreqs outs.
Definition text_binds : list (string * nm) := flat_map obinds outs.
(* const and static bindings whose type §5.12 determines *)
Definition item_nodes : list nm :=
  flat_map (fun s => match s with SStatic x a _ => if is_open a then [tyof (root 0 x)] else [] | _ => [] end) statics
  ++ flat_map (fun im => flat_map (fun c => let '(name, a, _) := c in
                                     if is_open a then [tyof (const_path im name)] else []) (i_consts im)) (p_impls P).
Definition text_bad : bool := existsb obad outs.
(* the protocols that a bound on [q] entails: [q] and what its bound list names *)
Fixpoint entailed (n : nat) (q : string) : list string :=
  match n with
  | 0 => []
  | S d => q :: match find_proto P q with Some pr => flat_map (entailed d) (pr_super pr) | None => [] end
  end.
(* within a declaration, a type parameter implements what its bound names *)
Definition param_table (bs : list (string * string)) : list (ient * string) :=
  flat_map (fun b => map (fun q => (Ient [([], FParam (fst b))] [] [], q))
                         (entailed (S (length (p_protos P))) (snd b))) bs.
(* within a subroutine declaration, the implantations that its subject bounds name (09.md §9.4.2) *)
Definition with_table (l : list (wty * string)) : list (ient * string) :=
  flat_map (fun w => map (fun q => (head_of [] [] (fst w), q)) (entailed (S (length (p_protos P))) (snd w))) l.
Definition all_withs : list (wty * string) :=
  flat_map f_with (p_fns P) ++ flat_map (fun im => flat_map (fun md => f_with (m_fn md)) (i_methods im)) (p_impls P).
Definition all_bounds : list (string * string) :=
  flat_map f_bounds (p_fns P)
  ++ flat_map (fun im => i_bounds im ++ flat_map (fun md => f_bounds (m_fn md)) (i_methods im)) (p_impls P).
Definition implant_table : list (ient * string) :=
  flat_map (fun im => match i_proto im, i_self im with
                      | Some p, t => [(head_of (i_gen im) (i_bounds im) t, p)]
                      | None, _ => []
                      end) (p_impls P)
  ++ map (fun e => (Ient [([], FApp (e_name e) (length (e_gen e)))] [] [], "#contract"%string))
         (filter e_contract (p_enums P))
  (* a bound that names no protocol is a built-in one, which is not modelled *)
  ++ flat_map (fun b => match find_proto P (snd b) with
                        | Some _ => [] | None => [(Ient [] [] [], snd b)] end) all_bounds.
End Unit_.

(* ---------------------------------------------------------------- numbering *)
Fixpoint index (l : list nm) (n : nm) : nat :=
  match l with [] => 0 | x :: r => if nm_eqb x n then 0 else S (index r n) end.
(* n, and the nodes it is a component of *)
Fixpoint up (n : nm) : list nm := n :: match n with Sub m _ => up m | At _ _ => [] end.

Definition rel_nodes (r : srel) : list nm :=
  match r with
  | Eq a b => [a; b]
  | Fl a b => [a; b; Sub a 0; Sub (Sub a 0) 0; Sub b 0; Sub (Sub b 0) 0]   (* M.3.4.2 speaks of these *)
  | Has a _ | Lit a _ | Def a _ | NoVal a | Cast a | Num a | Node a | Wr a | Br a | Chk a _ => [a]
  end.
Fixpoint tree_rels (t : stree) : list srel :=
  match t with
  | Gives l => l
  | Refuses => []
  | Wait _ _ y n => tree_rels y ++ tree_rels n
  | Choose l => flat_map (fun b => match snd b with Some x => x | None => [] end) l
  end.
Fixpoint tree_asks (t : stree) : list nm :=
  match t with
  | Gives _ | Refuses => []
  | Wait _ c y n => map fst c ++ tree_asks y ++ tree_asks n
  | Choose l => flat_map (fun b => map fst (snd (fst b))) l
  end.
Definition req_nodes (q : sreq) : list nm :=
  qsubj q :: tree_asks (qbody q) ++ flat_map rel_nodes (tree_rels (qbody q))
  ++ flat_map rel_nodes (match qno q with Some l => l | None => [] end).
(* each name once *)
Definition uniq (l : list nm) : list nm :=
  fold_right (fun x acc => if existsb (nm_eqb x) acc then acc else x :: acc) [] l.
Definition names_of (rs : list srel) (qs : list sreq) (more : list nm) : list nm :=
  uniq (flat_map up (flat_map rel_nodes rs ++ flat_map req_nodes qs ++ more)).

Section Num.
Variable f : nm -> nat.
Definition nrel (r : srel) : rel :=
  match r with
  | Eq a b => Req (f a) (f b) | Has a p => Rhas (f a) p | Fl a b => Rfl (f a) (f b) | Lit a l => Rlit (f a) l
  | Def a t => Rdef (f a) t | NoVal a => Rnone (f a) | Cast a => Rcast (f a) | Num a => Rnum (f a)
  | Node a => Rnode (f a)
  | Wr a => Rwr (f a) | Br a => Rbr (f a) | Chk a c => Rchk (f a) c
  end.
Definition nblock (b : sblock) : block_ :=
  (fst (fst b), map (fun c => (f (fst c), snd c)) (snd (fst b)), option_map (map nrel) (snd b)).
Fixpoint ntree (t : stree) : tree :=
  match t with
  | Gives l => Leaf (map nrel l)
  | Refuses => Fail
  | Wait lit c y n => Ask lit (map (fun q => (f (fst q), snd q)) c) (ntree y) (ntree n)
  | Choose l => Pick (map nblock l)
  end.
Definition nreq (i : nat) (q : sreq) : req := Rq i (f (qsubj q)) (ntree (qbody q)) (option_map (map nrel) (qno q)).
End Num.

(* the unit with the names L numbered by their places in L *)
Definition assemble (L : list nm) (rs : list srel) (qs : list sreq) (its : list nm) (bs : list (string * nm))
  (im : list (ient * string)) (bd : bool) : unit_ :=
  let f := index L in
  Unit (length L)
       (flat_map (fun n => match n with Sub m i => [(f m, i, f n)] | At _ _ => [] end) L)
       (map (nrel f) rs) (numbered (nreq f) 0 qs) im (map f its) (map (fun b => (fst b, f (snd b))) bs) bd.

Definition names (P : program) : list nm :=
  names_of (text_rels P) (text_reqs P) (item_nodes P ++ map snd (text_binds P)).
Definition unit_of (P : program) (os : list out) : unit_ :=
  let rs := rels_of os in let qs := flat_map oreqs os in let bs := flat_map obinds os in let its := item_nodes P in
  assemble (names_of rs qs (its ++ map snd bs)) rs qs its bs (implant_table P ++ param_table P (all_bounds P) ++ with_table P (all_withs P))
           (existsb obad os).
Definition translate (P : program) : unit_ := unit_of P (outs P).
Definition run (P : program) : res (list (string * ty)) := types (translate P).
