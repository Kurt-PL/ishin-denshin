(* M.3.3 common types: descriptors and J. *)
From M3 Require Export Form.

Inductive len := Lclass (n : nat) | Lval (v : lenv).
Inductive rho := RUnk | RArr (l : len) | RProto (p : string) (n : nat) | ROther.
Record desc := Desc { dt : tribe; dm : mods; dk : kind; dr : rho }.

Definition len_eqb (a b : len) : bool :=
  match a, b with Lclass n, Lclass m => n =? m | Lval x, Lval y => lenv_eqb x y | _, _ => false end.
Definition rho_eqb (a b : rho) : bool :=
  match a, b with
  | RUnk, RUnk | ROther, ROther => true
  | RArr x, RArr y => len_eqb x y
  | RProto p n, RProto q m => String.eqb p q && (n =? m)
  | _, _ => false
  end.
Definition desc_eqb (a b : desc) : bool :=
  tribe_eqb (dt a) (dt b) && mods_eqb (dm a) (dm b) && kind_eqb (dk a) (dk b) && rho_eqb (dr a) (dr b).

Definition is_unm t := match t with Unm => true | _ => false end.
Definition is_slc k := match k with Slc => true | _ => false end.
Definition is_proto r := match r with RProto _ _ => true | _ => false end.
Definition is_arr r := match r with RArr _ => true | _ => false end.
Definition is_other r := match r with ROther => true | _ => false end.
Definition is_one k := match k with One => true | _ => false end.

Inductive joined := JEmpty | JUndef | JOk (d : desc).

Definition jtribe (d : desc) (K : list desc) : tribe :=
  if forallb (fun x => tribe_eqb (dt x) (dt d)) K then dt d
  else if existsb (fun x => is_unm (dt x)) K then Unm else Shared.

(* the lengths of the arrays among the members of kind one *)
Definition lens (K : list desc) : list len :=
  flat_map (fun x => match dk x, dr x with One, RArr l => [l] | _, _ => [] end) K.

Definition J (K : list desc) : joined :=
  match K with
  | [] => JEmpty
  | d :: _ =>
      let m := Mods (forallb (fun x => m_mut (dm x)) K) (existsb (fun x => m_atomic (dm x)) K)
                    (existsb (fun x => m_vol (dm x)) K) in
      let two := match lens K with
                 | l :: r => existsb (fun x => negb (len_eqb l x)) r
                 | [] => false end in
      let k := if existsb (fun x => is_slc (dk x)) K || two then Slc else One in
      if is_slc k && existsb (fun x => is_one (dk x) && (is_proto (dr x) || is_other (dr x))) K then JUndef else
      (* an array referent and another type: no common type (the annex leaves this open) *)
      if existsb (fun x => is_one (dk x) && is_other (dr x)) K
         && existsb (fun x => is_one (dk x) && is_arr (dr x)) K then JUndef else
      match List.find (fun x => is_proto (dr x)) K with
      | Some p =>
          if forallb (fun x => rho_eqb (dr x) (dr p)) K then JOk (Desc (jtribe d K) m k (dr p)) else JUndef
      | None =>
          let r := match k with
                   | Slc => RUnk
                   | One => match lens K with
                            | l :: _ => RArr l
                            | [] => if existsb (fun x => is_other (dr x)) K then ROther else RUnk
                            end
                   end in
          JOk (Desc (jtribe d K) m k r)
      end
  end.

(* decay, as far as descriptors tell *)
Definition tribe_le (a b : tribe) : bool :=
  tribe_eqb a b || match a with Excl => true | _ => false end || is_unm b.
Definition le (d e : desc) : bool :=
  tribe_le (dt d) (dt e)
  && implb (m_atomic (dm d)) (m_atomic (dm e)) && implb (m_vol (dm d)) (m_vol (dm e))
  && implb (m_mut (dm e)) (m_mut (dm d))
  && match dk d, dk e with
     | One, One => rho_eqb (dr d) (dr e) || rho_eqb (dr d) RUnk && negb (is_proto (dr e))
     | One, Slc => (rho_eqb (dr d) RUnk || is_arr (dr d)) && rho_eqb (dr e) RUnk
     | Slc, Slc => rho_eqb (dr d) (dr e)
     | Slc, One => false
     end.

(* a descriptor of a type: a slice says of its elements only their protocol *)
Definition dok (d : desc) : bool :=
  match dk d with Slc => rho_eqb (dr d) RUnk || is_proto (dr d) | One => true end.
