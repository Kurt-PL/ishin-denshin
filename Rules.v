(* M.3.4 closure. *)
From M3 Require Export On.

(* the value of a requirement's tree in a state: None = not ready; Some None = it rejects *)
Definition litn (u : unit_) (s : state) (a : nat) : bool :=
  existsb (fun r => match r with Rlit b _ => same s a b | _ => false end) (text u).

Definition atom (u : unit_) (s : state) (lit : bool) (c : nat * pat) : option bool :=
  let (a, p) := c in
  match p with
  | PInv | PSlot _ => Some true
  | PHead h => if is_on (S (nn u)) u s a h then Some true
               else if off (S (nn u)) u s a h then Some false else None
  | _ =>
      match formT s a with
      | Some f => Some (pmatch p f)
      | None => if lit && litsafe p && litn u s a then Some false else None
      end
  end.

Definition conj3 (l : list (option bool)) : option bool :=
  if existsb (fun x => match x with Some false => true | _ => false end) l then Some false
  else if forallb (fun x => match x with Some true => true | _ => false end) l then Some true
  else None.

Definition says (u : unit_) (s : state) (b : block_) : option bool := conj3 (map (atom u s false) (snd (fst b))).
Definition decided (u : unit_) (s : state) (b : block_) : bool := match says u s b with Some _ => true | None => false end.
Definition agrees (u : unit_) (s : state) (b : block_) : bool := match says u s b with Some true => true | _ => false end.

Fixpoint eval (u : unit_) (s : state) (t : tree) : option (option (list rel)) :=
  match t with
  | Leaf l => Some (Some l)
  | Fail => Some None
  | Ask lit c y n =>
      match conj3 (map (atom u s lit) c) with
      | Some true => eval u s y
      | Some false => eval u s n
      | None => None
      end
  | Pick l => if forallb (decided u s) l then Some (gives (filter (agrees u s) l)) else None
  end.

(* M.3.2.1, M.3.2.2: the relations of a state are those of the text and those each fired pair adds *)
Definition added (u : unit_) (s : state) (q : req) : list rel :=
  (if yesb s (rid q) then match eval u s (body q) with Some (Some l) => l | _ => [] end else [])
  ++ (if nob s (rid q) then match nocase q with Some l => l | None => [] end else []).
Definition rels (u : unit_) (s : state) : list rel := text u ++ flat_map (added u s) (reqs u).

Definition kid (u : unit_) (a i : nat) : option nat :=
  match List.find (fun e => (fst (fst e) =? a) && (snd (fst e) =? i)) (kids u) with
  | Some e => Some (snd e) | None => None
  end.

(* component i of the class of a: a component of any member (they are congruent) *)
Definition ckid (u : unit_) (s : state) (a i : nat) : option nat :=
  match List.find (fun e => (rep s (fst (fst e)) =? rep s a) && (snd (fst e) =? i)) (kids u) with
  | Some e => Some (snd e) | None => None
  end.

(* a ≈ b  =>  a.i ≈ b.i *)
Definition cong (u : unit_) (s : state) : list upd :=
  flat_map (fun e => match ckid u s (fst (fst e)) (snd (fst e)) with Some y => [UMerge y (snd e)] | None => [] end)
           (kids u).

Definition refk (s : state) (a : nat) : option kind :=
  match formT s a with Some (FRef _ _ k) => Some k | _ => None end.
Definition nonref (s : state) (a : nat) : bool :=
  match formT s a with Some (FRef _ _ _) => false | Some _ => true | None => false end.
Definition is_dyn (o : option form) : bool := match o with Some (FDyn _ _) => true | _ => false end.

(* M.3.4.2 *)
Definition refrule (u : unit_) (s : state) (a b : nat) : list upd :=
  match refk s a, refk s b with
  | Some ka, Some kb =>
      match kid u a 0, kid u b 0 with
      | Some a0, Some b0 =>
          match ka, kb with
          | Slc, Slc => [UMerge a0 b0]
          | One, Slc =>
              match formT s a0 with
              | Some FArr => match kid u a0 0 with Some a00 => [UMerge a00 b0] | None => [UBad] end
              | _ => []
              end
          | One, One =>
              match formT s b0 with
              | Some g => if negb (is_dyn (Some g)) || is_dyn (formT s a0) then [UMerge a0 b0] else []
              | None => []
              end
          | Slc, One => []
          end
      | _, _ => [UBad]
      end
  | _, _ => []
  end.

Definition uaddr : form := FB (BInt 9).
Definition void_ : form := FB BVoid.

(* the conclusions of the clauses of pos that one relation gives *)
Definition rule (u : unit_) (s : state) (r : rel) : list upd :=
  match r with
  | Req a b => [UMerge a b]
  | Rhas a f => [UForm a f]
  | Rfl a b =>
      if litn u s a || litn u s b || nonref s a || nonref s b then [UMerge a b] else refrule u s a b
  | Rcast a => if litn u s a then [UForm a uaddr] else []
  | _ => []
  end.

(* ready(q, S)  =>  (q, yes) in F; also where q has been taken as no reference, so that a type taken as no
   reference that turns out to be one gets both sets of relations *)
Definition fire (u : unit_) (s : state) (q : req) : list upd :=
  match eval u s (body q) with Some (Some _) => [UYes (rid q)] | Some None => [UBad] | None => [] end.

Definition enabled (u : unit_) (s : state) : list upd :=
  flat_map (rule u s) (rels u s) ++ cong u s ++ flat_map (fire u s) (reqs u).

(* M.3.6.1: a literal's class has no form that is no numeric type for it *)
Definition consistent (u : unit_) (s : state) : bool :=
  forallb (fun r => match r with
                    | Rlit a flt => match formT s a with Some f => numok flt f | None => true end
                    | _ => true end) (text u).

Definition step_with (u : unit_) (us : list upd) (s : state) : res state :=
  match apply_all us s with
  | Some s' => if consistent u s' then Done s' else Rej
  | None => Rej
  end.

Definition pos (u : unit_) (s : state) : res state := step_with u (enabled u s) s.

(* M.3.4.3 *)
Definition is_br (u : unit_) (s : state) (a : nat) : bool :=
  existsb (fun r => match r with Rbr c => c =? a | _ => false end) (rels u s).
(* a written type is in the class of b *)
Definition in_written (u : unit_) (s : state) (b : nat) : bool :=
  existsb (fun r => match r with Rwr c => same s c b | _ => false end) (rels u s).
Definition bare_upds (u : unit_) (s : state) : list upd :=
  flat_map (fun r => match r with
     | Rfl a b =>
         match refk s a, refk s b, kid u a 0, kid u b 0 with
         | Some One, Some One, Some a0, Some b0 => if det s b0 then [] else [UMerge a0 b0]
         | _, _, _, _ => []
         end ++
         (if negb (det s a) && is_br u s a && in_written u s b then [UMerge a b] else [])
     | _ => [] end) (rels u s).
Definition bare (u : unit_) (s : state) : res state := step_with u (bare_upds u s) s.

Definition nq (u : unit_) : nat := S (list_max (map rid (reqs u))).
(* the number of effective steps a unit can take, plus room *)
Definition fuel (u : unit_) : nat := 2 * nn u + 2 * nq u + 2.

(* M.3.4.4 *)
Definition posfix (u : unit_) (s : state) : res state := iter (fuel u) (pos u) s.
Definition cl (u : unit_) (s : state) : res state :=
  iter (fuel u) (fun s => bind (posfix u s) (bare u)) s.
