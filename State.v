(* M.3.1.3 states.  An equivalence is the list that gives each node the least member of its class,
   so that equal states are equal terms. *)
From M3 Require Export Form.

Record state := St {
  cls : list nat;                (* node -> least node of its class *)
  frm : list (option form);      (* at the least node of each class *)
  yes : list bool;               (* requirement fired, by rid *)
  no : list bool                 (* requirement taken as no reference, by rid *)
}.

Definition rep (s : state) (a : nat) : nat := nth a (cls s) a.
Definition same (s : state) (a b : nat) : bool := rep s a =? rep s b.
Definition formT (s : state) (a : nat) : option form := nth (rep s a) (frm s) None.
Definition det (s : state) (a : nat) : bool := match formT s a with Some _ => true | None => false end.
Definition yesb (s : state) (q : nat) : bool := nth q (yes s) false.
Definition nob (s : state) (q : nat) : bool := nth q (no s) false.

Fixpoint upd_nth {A} (n : nat) (x : A) (l : list A) : list A :=
  match l, n with
  | [], _ => []
  | _ :: r, 0 => x :: r
  | y :: r, S m => y :: upd_nth m x r
  end.

Definition init (n q : nat) : state := St (seq 0 n) (repeat None n) (repeat false q) (repeat false q).

(* the atomic conclusions *)
Inductive upd := UMerge (a b : nat) | UForm (a : nat) (f : form) | UYes (q : nat) | UNo (q : nat) | UBad.

Definition inr_ (s : state) (a : nat) : bool := a <? length (cls s).

Definition relabel (hi lo : nat) (l : list nat) : list nat := map (fun c => if c =? hi then lo else c) l.

Definition merge (s : state) (a b : nat) : option state :=
  if inr_ s a && inr_ s b then
    let x := rep s a in let y := rep s b in
    if x =? y then Some s else
    let lo := Nat.min x y in let hi := Nat.max x y in
    match nth x (frm s) None, nth y (frm s) None with
    | Some f, Some g =>
        if form_eqb f g then Some (St (relabel hi lo (cls s)) (upd_nth lo (Some f) (upd_nth hi None (frm s))) (yes s) (no s))
        else None
    | Some f, None => Some (St (relabel hi lo (cls s)) (upd_nth lo (Some f) (upd_nth hi None (frm s))) (yes s) (no s))
    | None, g => Some (St (relabel hi lo (cls s)) (upd_nth lo g (upd_nth hi None (frm s))) (yes s) (no s))
    end
  else None.

Definition setform (s : state) (a : nat) (f : form) : option state :=
  if inr_ s a then
    match formT s a with
    | Some g => if form_eqb g f then Some s else None
    | None => Some (St (cls s) (upd_nth (rep s a) (Some f) (frm s)) (yes s) (no s))
    end
  else None.

Definition apply (s : state) (u : upd) : option state :=
  match u with
  | UMerge a b => merge s a b
  | UForm a f => setform s a f
  | UYes q => if q <? length (yes s) then Some (St (cls s) (frm s) (upd_nth q true (yes s)) (no s)) else None
  | UNo q => if q <? length (no s) then Some (St (cls s) (frm s) (yes s) (upd_nth q true (no s))) else None
  | UBad => None
  end.

Fixpoint apply_all (us : list upd) (s : state) : option state :=
  match us with
  | [] => Some s
  | u :: r => match apply s u with Some s' => apply_all r s' | None => None end
  end.

Fixpoint list_eqb {A} (e : A -> A -> bool) (l m : list A) : bool :=
  match l, m with
  | [], [] => true
  | x :: l', y :: m' => e x y && list_eqb e l' m'
  | _, _ => false
  end.
Definition opt_eqb {A} (e : A -> A -> bool) (x y : option A) : bool :=
  match x, y with Some a, Some b => e a b | None, None => true | _, _ => false end.
Definition state_eqb (s t : state) : bool :=
  list_eqb Nat.eqb (cls s) (cls t) && list_eqb (opt_eqb form_eqb) (frm s) (frm t)
  && list_eqb Bool.eqb (yes s) (yes t) && list_eqb Bool.eqb (no s) (no t).

Inductive res (A : Type) := Done (x : A) | Rej | NoFuel.
Arguments Done {A}. Arguments Rej {A}. Arguments NoFuel {A}.
Definition bind {A B} (r : res A) (f : A -> res B) : res B :=
  match r with Done x => f x | Rej => Rej | NoFuel => NoFuel end.
Definition ofopt {A} (o : option A) : res A := match o with Some x => Done x | None => Rej end.

(* apply f until the state no longer changes *)
Fixpoint iter (n : nat) (f : state -> res state) (s : state) : res state :=
  match n with
  | 0 => NoFuel
  | S m => bind (f s) (fun s' => if state_eqb s s' then Done s else iter m f s')
  end.
