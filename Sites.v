(* Where the constructs of a unit are, and what is in scope at each. *)
From M3 Require Export Scope.

Definition tyof (p : path) : nm := At p [].

(* ---------------------------------------------------------------- uses of signatures: one instance each *)
Record use := Use { u_rels : list srel; u_ret : option nm; u_params : list nm }.
(* the signature of f, its generic arguments being targs, at [At p (r ++ ..)] *)
Fixpoint insts (l : list (string * wty)) (p : path) (r : list nat) (self : option nm) (m : gmap) (j : nat)
  : list nm * list srel :=
  match l with
  | [] => ([], [])
  | x :: l' => let y := inst (snd x) p (r ++ [j]) self m in
               let z := insts l' p r self m (S j) in (fst y :: fst z, snd y ++ snd z)
  end.
Definition signature (f : fdecl) (targs : option (list wty)) (p : path) (r : list nat) (self : option nm)
  (m0 : gmap) : use :=
  let g := gargs (f_gen f) targs p (r ++ [0]) None 0 in
  let m := fst g ++ m0 in
  let ps := insts (f_params f) p (r ++ [1]) self m 0 in
  let re := match f_ret f with
            | Some t => let y := inst t p (r ++ [2]) self m in (Some (fst y), snd y)
            | None => (None, [])
            end in
  Use (snd g ++ snd re ++ snd ps
       ++ map (fun x => Chk (snd x) CSized) (fst g)
       ++ flat_map (fun b => match assoc (fst b) (fst g) with Some n => [Chk n (CBound (snd b))] | None => [] end)
                   (f_bounds f)
       ++ (fix go (i : nat) (l : list (wty * string)) : list srel :=
             match l with
             | [] => []
             | w :: rest => let y := inst (fst w) p (r ++ [3; i]) self m in
                            snd y ++ Chk (fst y) (CBound (snd w)) :: go (S i) rest
             end) 0 (f_with f))
      (fst re) (fst ps).

(* the path of a struct or of a variant: its type, and the type of each field, under one instance *)
Record built := Built { c_rels : list srel; c_ty : nm; c_fields : list (string * nm) }.
Definition construction (P : program) (s : string) (v : option string) (targs : option (list wty)) (p : path)
  (self : option nm) : option built :=
  let mk (ps : list string) (fl : list (string * wty)) :=
    let g := gargs ps targs p [1; 0] self 0 in
    let t := At p [1] in
    let fs := insts fl p [1; 1] self (fst g) 0 in
    Some (Built (shaped t (FApp s (length ps)) (map (fun x => match assoc x (fst g) with Some n => n | None => t end) ps)
                 ++ snd g ++ snd fs ++ map (fun x => Chk (snd x) CSized) (fst g))
                t (combine (map fst fl) (fst fs))) in
  match v with
  | None => match find_struct P s with
            | Some d => if arity_ok (s_gen d) targs then mk (s_gen d) (s_fields d) else None
            | None => None
            end
  | Some v => match find_enum P s with
              | Some d => match assoc v (e_variants d) with
                          | Some f => if arity_ok (e_gen d) targs then mk (e_gen d) f else None
                          | None => None
                          end
              | None => None
              end
  end.

(* ---------------------------------------------------------------- sites *)
Inductive site :=
| XE (p : path) (g : scope) (x : expr) (o : option nm)   (* an expression; o: the written type expected *)
| XP (p : path) (g : scope) (q : pattern) (v : nm)       (* a pattern against a value of type v *)
| XS (p : path) (g : scope) (s : stmt).

Definition written_ann (a : option wty) : option wty :=
  match a with Some TQ => None | x => x end.
Definition is_open (a : option wty) : bool := match written_ann a with None => true | Some _ => false end.
Definition ann_of (a : option wty) (p : path) : option nm := if is_open a then None else Some (tyof p).

(* what a pattern at p binds *)
Fixpoint pbinds (p : path) (q : pattern) : list (string * bnd) :=
  let go := fix go (j : nat) (l : list pattern) := match l with [] => [] | x :: r => pbinds (j :: p) x ++ go (S j) r end in
  let gf := fix gf (j : nat) (l : list (string * pattern)) :=
              match l with [] => [] | x :: r => pbinds (j :: p) (snd x) ++ gf (S j) r end in
  match q with
  | PBind x => [(x, Bd (tyof p) false p x)]
  | PAt x q' => (x, Bd (tyof p) false p "") :: pbinds (0 :: p) q'
  | POr a _ => pbinds (0 :: p) a      (* the following pattern binds to the leading pattern's bindings *)
  | PWildV x => [(x, Bd (tyof p) false p x)]
  | PStruct _ fl | PVariant _ _ fl => gf 0 fl
  | PTuple l | PSliceP l => go 0 l
  | _ => []
  end.

(* the scope after a statement *)
Definition after (p : path) (g : scope) (s : stmt) : scope :=
  match s with
  | SLet x a _ => bindv [(x, Bd (tyof p) (is_open a) p x)] g
  | SStatic x a _ => bindv [(x, Bd (tyof p) (is_open a) p x)] g
  | SPat q _ _ => bindv (pbinds (1 :: p) q) g
  | SLetElse q _ _ _ _ => bindv (pbinds (1 :: p) q) g
  | SExpr _ => g
  end.
Fixpoint thread (p : path) (g : scope) (i : nat) (l : list stmt) : list site :=
  match l with
  | [] => []
  | s :: r => XS (i :: p) g s :: thread p (after (i :: p) g s) (S i) r
  end.
(* a static in a block is an item: its name is visible in the whole block (04.md, items) *)
Fixpoint items_of (p : path) (i : nat) (l : list stmt) : list (string * bnd) :=
  match l with
  | [] => []
  | SStatic x a _ :: r => (x, Bd (tyof (i :: p)) (is_open a) (i :: p) x) :: items_of p (S i) r
  | _ :: r => items_of p (S i) r
  end.
Fixpoint each {A} (f : nat -> A -> list site) (i : nat) (l : list A) : list site :=
  match l with [] => [] | x :: r => f i x ++ each f (S i) r end.

Section Kids.
Variable P : program.

(* the binding that a condition or an else part introduces: its type is [At p [k]] *)
Definition named (n : option string) (p : path) (k : nat) (g : scope) : scope :=
  match n with Some x => bindv [(x, Bd (At p [k]) false (k :: p) "")] g | None => g end.
(* a condition c (at p.0 and p.10) and the scope in which it holds *)
Definition cond_sites (p : path) (g : scope) (c : expr) (bn : option string) : list site * scope :=
  match c with
  | ECondLet q y => ([XE (0 :: p) g y None; XP (10 :: p) g q (tyof (0 :: p))], bindv (pbinds (10 :: p) q) g)
  | ECondName c' n => ([XE (0 :: p) g c' None], named (Some n) p 5 g)
  | _ => ([XE (0 :: p) g c None], named bn p 5 g)
  end.

(* the written parameter types of a subroutine that the invocation names *)
Definition call_params (g : scope) (p : path) (f : string) (targs : option (list wty)) : option use :=
  match lookup g f with
  | Some _ => None
  | None => match find_fn P f with Some d => Some (signature d targs p [2] None []) | None => None end
  end.
(* the arguments of an invocation resolved by a requirement: a construct is translated against its own type *)
Definition free_args (p : path) (g : scope) (l : list expr) : list site :=
  each (fun i a => [XE (i :: p) g a (if is_construct a && negb (jumps P a) then Some (tyof (i :: p)) else None)]) 1 l.
Definition plain (p : path) (g : scope) (l : list expr) : list site :=
  each (fun i a => [XE (i :: p) g a None]) 0 l.

Definition children (c : site) : list site :=
  match c with
  | XE p g x o =>
    let e i y o' := XE (i :: p) g y o' in
    match x with
    | EOperand _ y => [e 0 y None]
    | ERef _ _ y | EDeref y | ENeg y | ENot y | ECast y _ | EContract y | EField y _ | EIdx y _ | ERep y _ =>
        [e 0 y None]
    | ELogic a b | EAdd a b | ECmp a b | EArith a b | ECarry a b | ECompoundAdd a b | ECompound a b
    | ERepD a b _ => [e 0 a None; e 1 b None]
    | ECas r a b => [e 0 r None; e 1 a None; e 2 b None]
    | EAssign l r =>
        match (match l with EName n => lookup g n | _ => None end) with
        | Some d => [e 1 r (if bopen d then None else Some (bnode d))]
        | None => [e 0 l None; e 1 r None]
        end
    | ECall f targs args =>
        match call_params g p f targs with
        | Some s => each (fun i a => [e i a (nth_error (u_params s) i)]) 0 args
        | None => plain p g args
        end
    | ECallV f args => e 0 f None :: each (fun i a => [e i a None]) 1 args
    | EMcall r _ _ args => e 0 r None :: free_args p g args
    | EAssoc _ _ _ args | EQual _ _ _ args => free_args p g args
    | EBound _ _ _ args => free_args p g args
    | EElse y n els => [e 0 y None; XE (1 :: p) (named n p 4 g) els None]
    | ECtor s targs fl =>
        match construction P s None targs p (sself g) with
        | Some b => each (fun i f => [e i (snd f) (assoc (fst f) (c_fields b))]) 0 fl
        | None => []
        end
    | EVariant s v targs fl =>
        match construction P s (Some v) targs p (sself g) with
        | Some b => each (fun i f => [e i (snd f) (assoc (fst f) (c_fields b))]) 0 fl
        | None => []
        end
    | EAnon l | EArr l => plain p g l
    | EIf c bn a els =>
        let cs := cond_sites p g c bn in
        fst cs ++
        match els with
        | None => [XE (1 :: p) (snd cs) a None]
        | Some (n, b) => [XE (1 :: p) (snd cs) a o; XE (2 :: p) (named n p 6 g) b o]
        end
    | EMatch y arms =>
        e 0 y None ::
        each (fun k arm =>
                let q := fst arm in
                let g' := bindv (pbinds (k :: 2 :: p) q) g in
                XP (k :: 2 :: p) g q (tyof (0 :: p)) ::
                match snd arm with
                | EGuard gd b => [XE (k :: 3 :: p) g' gd None; XE (k :: 4 :: p) g' b o]
                | b => [XE (k :: 4 :: p) g' b o]
                end) 0 arms
    | EBlock lab l =>
        thread p (bindv (items_of p 0 l) (if block_expresses lab l then label (lab, (p, o)) g else g)) 0 l
    | ELoop lab c body els =>
        let gl := looped (lab, (p, o)) g in
        let cs := match c with Some c => cond_sites p gl c None | None => ([], gl) end in
        fst cs ++ XE (1 :: p) (snd cs) body None ::
        match els with Some (n, y) => [XE (2 :: p) (named n p 6 g) y o] | None => [] end
    | ERet (Some y) => [e 0 y (sret g)]
    | EBreak l (Some y) =>
        match find_target (sloops g) l with Some t => [e 0 y (snd t)] | None => [e 0 y None] end
    | EExpress l y =>
        match find_target (slabels g) l with Some t => [e 0 y (snd t)] | None => [e 0 y None] end
    | _ => []
    end
  | XP p g q v =>
    match q with
    | PLit y => [XE (0 :: p) g y None]
    | PRange a b => [XE (0 :: p) g a None; XE (1 :: p) g b None]
    | PAt _ q' => [XP (0 :: p) g q' (tyof p)]
    | POr a b => [XP (0 :: p) g a v; XP (1 :: p) g b v]
    | PStruct s fl =>
        match construction P s None None p (sself g) with
        | Some b => each (fun j f => match assoc (fst f) (c_fields b) with
                                      | Some t => [XP (j :: p) g (snd f) t] | None => [] end) 0 fl
        | None => []
        end
    | PVariant s vn fl =>
        match construction P s (Some vn) None p (sself g) with
        | Some b => each (fun j f => match assoc (fst f) (c_fields b) with
                                      | Some t => [XP (j :: p) g (snd f) t] | None => [] end) 0 fl
        | None => []
        end
    | PTuple l => each (fun i q' => [XP (i :: p) g q' (At p [1; i])]) 0 l
    | PSliceP l => each (fun i q' => [XP (i :: p) g q' (At p [2])]) 0 l
    | _ => []
    end
  | XS p g s =>
    match s with
    | SLet _ a (Some y) => [XE (0 :: p) g y (ann_of a p)]
    | SLet _ _ None => []
    | SStatic _ a y => [XE (0 :: p) g y (ann_of a p)]
    | SPat q a y => [XE (0 :: p) g y (match a with Some _ => Some (tyof p) | None => None end);
                     XP (1 :: p) g q (tyof p)]
    | SLetElse q a y n els =>
        [XE (0 :: p) g y (match a with Some _ => Some (tyof p) | None => None end);
         XE (2 :: p) (named n p 1 g) els None; XP (1 :: p) g q (tyof p)]
    | SExpr y => [XE (0 :: p) g y None]
    end
  end.
End Kids.
