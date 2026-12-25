(* comparison of the Rocq definitions with expected answers *)
From M3 Require Export Assemble.
From M3 Require Export Units Reorder Surface.

Fixpoint ty_eqb (a b : ty) : bool :=
  match a, b with
  | TU, TU => true
  | Ty f l, Ty g m =>
      form_eqb f g &&
      (fix go (l m : list ty) := match l, m with
                                 | [], [] => true
                                 | x :: l', y :: m' => ty_eqb x y && go l' m'
                                 | _, _ => false end) l m
  | _, _ => false
  end.
(* every expected (name, type) is there, as often as expected *)
Fixpoint take (p : string * ty) (l : list (string * ty)) : option (list (string * ty)) :=
  match l with
  | [] => None
  | x :: r => if String.eqb (fst x) (fst p) && ty_eqb (snd x) (snd p) then Some r
              else match take p r with Some r' => Some (x :: r') | None => None end
  end.
Fixpoint incl_b (e l : list (string * ty)) : bool :=
  match e with [] => true | p :: r => match take p l with Some l' => incl_b r l' | None => false end end.

(* 0 agree-accept, 1 agree-reject, 2 m3 accepts and Rocq rejects, 3 the reverse, 4 types differ, 5 no fuel *)
(* one unit at a time, the declarations listed by name *)
Definition unit_types (p : program) : res (list (string * ty)) :=
  bind (check_text p) (fun l => Done (flat_map (fun r => fst (snd r)) l)).
Definition verdict_of (p : program) (e : option (list (string * ty))) : nat :=
  match unit_types p, e with
  | Done l, Some x => if incl_b x l then 0 else 4
  | Done _, None => 3
  | Rej, None => 1
  | Rej, Some _ => 2
  | NoFuel, _ => 5
  end.
Definition report (cs : list (nat * program * option (list (string * ty)))) :=
  let r := map (fun c => (fst (fst c), verdict_of (snd (fst c)) (snd c))) cs in
  (map (fun k => length (filter (fun x => snd x =? k) r)) (seq 0 6),
   filter (fun x => 2 <=? snd x) r).
