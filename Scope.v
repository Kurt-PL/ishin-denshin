(* What is in scope at a position, the instance of a written type (§5.12), and the other notions that
   the sentences of §5.12 and of the clauses use. *)
From M3 Require Export Names.

Fixpoint assoc {A} (x : string) (l : list (string * A)) : option A :=
  match l with [] => None | (y, a) :: r => if String.eqb x y then Some a else assoc x r end.

(* a binding: its type, whether it has no written type, the position that binds it, its name *)
Record bnd := Bd { bnode : nm; bopen : bool; bkey : path; bname : string }.
(* where a jump goes: the position of the construct, and the written type expected of it *)
Definition target := (option string * (path * option nm))%type.
Record scope := Scp {
  svars : list (string * bnd);
  sglobs : list (string * bnd);
  stps : list string;
  sbounds : list (string * string);
  sret : option nm;
  slabels : list target;
  sloops : list target;
  sself : option nm
;
  swith : list (wty * string)   (* the subject bounds of the subroutine declaration *) }.

Definition Sc a b c d e f g h := Scp a b c d e f g h [].
Definition scope0 g := Sc [] g [] [] None [] [] None.
Definition bindv (l : list (string * bnd)) (g : scope) :=
  Scp (l ++ svars g) (sglobs g) (stps g) (sbounds g) (sret g) (slabels g) (sloops g) (sself g) (swith g).
Definition label t (g : scope) :=
  Scp (svars g) (sglobs g) (stps g) (sbounds g) (sret g) (t :: slabels g) (sloops g) (sself g) (swith g).
Definition looped t (g : scope) :=
  Scp (svars g) (sglobs g) (stps g) (sbounds g) (sret g) (slabels g) (t :: sloops g) (sself g) (swith g).
Definition lookup (g : scope) (x : string) : option bnd :=
  match assoc x (svars g) with Some b => Some b | None => assoc x (sglobs g) end.
Fixpoint find_target (l : list target) (x : option string) : option (path * option nm) :=
  match l with
  | [] => None
  | (n, t) :: r => match x with
                   | None => Some t
                   | Some a => match n with
                               | Some b => if String.eqb a b then Some t else find_target r x
                               | None => find_target r x
                               end
                   end
  end.

(* ---------------------------------------------------------------- instances of written types (§5.12) *)
Definition gmap := list (string * nm).
(* the node a with form f whose parts are [ks] *)
Definition parts (a : nm) (ks : list nm) : list srel :=
  map (fun p => Eq (Sub a (fst p)) (snd p)) (combine (seq 0 (length ks)) ks).
Definition shaped (a : nm) (f : form) (ks : list nm) : list srel := Node a :: Has a f :: parts a ks.

(* a written type: its node is marked *)
Definition wshaped (a : nm) (f : form) (ks : list nm) : list srel := Wr a :: shaped a f ks.
(* wr(o) for the written type o at [At p r], with [m] for the generic parameters: its node and relations *)
Fixpoint inst (t : wty) (p : path) (r : list nat) (self : option nm) (m : gmap) : nm * list srel :=
  let a := At p r in
  let go := fix go (i : nat) (l : list wty) : list nm * list srel :=
              match l with
              | [] => ([], [])
              | x :: l' => let y := inst x p (r ++ [i]) self m in
                           let z := go (S i) l' in (fst y :: fst z, snd y ++ snd z)
              end in
  let mk (f : form) (l : list wty) := let z := go 0 l in (a, wshaped a f (fst z) ++ snd z) in
  match t with
  | TQ => (a, [Node a])
  | TB b => (a, wshaped a (FB b) [])
  | TVar v => match assoc v m with Some n => (n, []) | None => (a, wshaped a (FParam v) []) end
  | TDep v => match assoc v m with Some n => (n, []) | None => (a, wshaped a (FLen (LName v)) []) end
  | TSelf => match self with Some n => (n, []) | None => (a, wshaped a (FParam "selftype") []) end
  | TRef tr md x => let y := inst x p (r ++ [0]) self m in (a, wshaped a (FRef tr md One) [fst y] ++ snd y)
  | TSlice tr md x => let y := inst x p (r ++ [0]) self m in (a, wshaped a (FRef tr md Slc) [fst y] ++ snd y)
  | TArr x l => let y := inst x p (r ++ [0]) self m in
                let z := inst l p (r ++ [1]) self m in (a, wshaped a FArr [fst y; fst z] ++ snd y ++ snd z)
  | TLen v => (a, wshaped a (FLen v) [])
  | TConst _ v => (a, wshaped a (FLen (LNum v)) [])
  | TAnon l => mk (FAnon (length l)) l
  | TDyn d l => mk (FDyn d (length l)) l
  | TFnP x l res => let z := go 0 l in let y := inst res p (r ++ [length l]) self m in
                  (a, wshaped a (FFn (length l) x) (fst z ++ [fst y]) ++ snd z ++ snd y)
  | TApp s l => mk (FApp s (length l)) l
  end.

(* the arguments of a generic declaration: om(h) where omitted, wr(o) where written *)
Fixpoint gargs (ps : list string) (targs : option (list wty)) (p : path) (r : list nat) (self : option nm)
  (j : nat) : gmap * list srel :=
  match ps with
  | [] => ([], [])
  | x :: ps' =>
      let (a, rest) := match targs with Some (a :: l) => (a, Some l) | _ => (TQ, None) end in
      let y := inst a p (r ++ [j]) self [] in
      let z := gargs ps' rest p r self (S j) in ((x, fst y) :: fst z, snd y ++ snd z)
  end.
Definition arity_ok {A} (ps : list A) (targs : option (list wty)) : bool :=
  match targs with Some ((_ :: _) as l) => length l =? length ps | _ => true end.

(* ---------------------------------------------------------------- syntax *)
(* sizes: every walk of the syntax is bounded by the size of what it walks *)
Fixpoint esize (x : expr) : nat :=
  let l := fun l => list_sum (map esize l) in
  match x with
  | EOperand _ a => S (esize a)
  | ERef _ _ a | EDeref a | ENeg a | ENot a | ECast a _ | EContract a | EField a _ | EIdx a _ | ERep a _ => S (esize a)
  | ELogic a b | EAdd a b | ECmp a b | EArith a b | ECarry a b | ECompoundAdd a b | ECompound a b | ERepD a b _
  | EAssign a b => S (esize a + esize b)
  | ECas a b c => S (esize a + esize b + esize c)
  | ECall _ _ args | EAssoc _ _ _ args | EQual _ _ _ args | EBound _ _ _ args => S (l args)
  | ECallV f args => S (esize f + l args)
  | EMcall r _ _ args => S (esize r + l args)
  | EElse y _ els => S (esize y + esize els)
  | ECtor _ _ fl | EVariant _ _ _ fl => S (list_sum (map (fun f => esize (snd f)) fl))
  | EAnon a | EArr a => S (l a)
  | ECondName c _ => S (esize c)
  | ECondLet q y => S (psize q + esize y)
  | EGuard a b => S (esize a + esize b)
  | EIf c _ a els => S (esize c + esize a + match els with Some p => esize (snd p) | None => 0 end)
  | EMatch y arms => S (esize y + list_sum (map (fun a => psize (fst a) + esize (snd a)) arms))
  | EBlock _ st => S (list_sum (map ssize st))
  | ELoop _ c b els => S (match c with Some c => esize c | None => 0 end + esize b
                          + match els with Some p => esize (snd p) | None => 0 end)
  | ERet y => S (match y with Some y => esize y | None => 0 end)
  | EBreak _ y => S (match y with Some y => esize y | None => 0 end)
  | EExpress _ y => S (esize y)
  | _ => 1
  end
with psize (q : pattern) : nat :=
  match q with
  | PLit y => S (esize y)
  | PRange a b => S (esize a + esize b)
  | PAt _ q' => S (psize q')
  | POr a b => S (psize a + psize b)
  | PStruct _ fl | PVariant _ _ fl => S (list_sum (map (fun f => psize (snd f)) fl))
  | PTuple l | PSliceP l => S (list_sum (map psize l))
  | _ => 1
  end
with ssize (s : stmt) : nat :=
  match s with
  | SLet _ _ (Some y) | SStatic _ _ y | SExpr y => S (esize y)
  | SLet _ _ None => 1
  | SPat q _ y => S (psize q + esize y)
  | SLetElse q _ y _ els => S (psize q + esize y + esize els)
  end.

(* the expressions immediately within a pattern, a statement, an expression *)
Fixpoint psubs (p : pattern) : list expr :=
  match p with
  | PLit e => [e]
  | PStruct _ l | PVariant _ _ l => flat_map (fun q => psubs (snd q)) l
  | PTuple l | PSliceP l => flat_map psubs l
  | PRange a b => [a; b]
  | PAt _ q => psubs q
  | POr a b => psubs a ++ psubs b
  | _ => []
  end.
Definition ssubs (s : stmt) : list expr :=
  match s with
  | SLet _ _ (Some y) | SStatic _ _ y | SExpr y => [y]
  | SPat p _ y => y :: psubs p
  | SLetElse p _ y _ e => y :: e :: psubs p
  | _ => []
  end.
(* the types written in the path of an expression: the type before `::`, and the generic arguments *)
Definition path_types (x : expr) : list wty :=
  let l (t : option (list wty)) := match t with Some l => l | None => [] end in
  match x with
  | ECall _ t _ | ECtor _ t _ | EVariant _ _ t _ | EMcall _ _ t _ | EBound _ _ t _ => l t
  | EInst _ t => t
  | EAssoc h _ t _ => h :: l t
  | EAssocC h _ | EQualC h _ _ => [h]
  | EQual h _ _ _ => [h]
  | _ => []
  end.
Definition opt_ (o : option expr) : list expr := match o with Some y => [y] | None => [] end.
Definition esubs (x : expr) : list expr :=
  match x with
  | EOperand _ e => [e]
  | ERef _ _ e | EDeref e | ENeg e | ENot e | ECast e _ | EContract e | EField e _ | EIdx e _ | ERep e _
  | ECondName e _ | EExpress _ e => [e]
  | ELogic a b | EAdd a b | ECmp a b | EArith a b | EAssign a b | ECompoundAdd a b | ECompound a b
  | ECarry a b | EElse a _ b | ERepD a b _ | EGuard a b => [a; b]
  | ECas a b c => [a; b; c]
  | ECall _ _ l | EAssoc _ _ _ l | EQual _ _ _ l | EBound _ _ _ l | EAnon l | EArr l => l
  | ECallV f l => f :: l
  | EMcall r _ _ l => r :: l
  | ECtor _ _ fl | EVariant _ _ _ fl => map snd fl
  | ECondLet p e => e :: psubs p
  | EIf c _ a els => c :: a :: match els with Some p => [snd p] | None => [] end
  | EMatch e arms => e :: flat_map (fun p => snd p :: psubs (fst p)) arms
  | EBlock _ l => flat_map ssubs l
  | ELoop _ c b els => opt_ c ++ b :: match els with Some p => [snd p] | None => [] end
  | ERet e | EBreak _ e => opt_ e
  | _ => []
  end.
Section Decls.
Variable P : program.
Definition find_struct s := List.find (fun d => String.eqb (s_name d) s) (p_structs P).
Definition find_enum s := List.find (fun d => String.eqb (e_name d) s) (p_enums P).
Definition find_fn s := List.find (fun d => String.eqb (f_name d) s) (p_fns P).
Definition find_proto s := List.find (fun d => String.eqb (pr_name d) s) (p_protos P).
Definition never_fn (f : string) : bool :=
  match find_fn f with Some d => match f_ret d with None => true | Some _ => false end | None => false end.

(* a construct that can yield no value: a jump or a diverging expression *)
(* 07.md §7.11 with 02.md (reachable): whether the point after a construct is reachable, and the [break]s and
   [express]es reached within it that leave it.  [true]: a [break]. *)
Definition reach := (bool * list (bool * option string))%type.
Definition pass : reach := (true, []).
Definition then_ (a b : reach) : reach := if fst a then (fst b, snd a ++ snd b) else a.
Definition seq_ (l : list reach) : reach := fold_right then_ pass l.
(* [b] is evaluated only perhaps *)
Definition perhaps (a b : reach) : reach := (fst a, snd a ++ if fst a then snd b else []).
(* one of several *)
Definition either (l : list reach) : reach := (existsb fst l, flat_map snd l).
Definition same_label (lab l : option string) : bool :=
  match l with
  | None => true
  | Some k => match lab with Some m => String.eqb k m | None => false end
  end.
Fixpoint flow_ (fuel : nat) (x : expr) : reach :=
  match fuel with
  | 0 => pass
  | S d =>
    let h := flow_ d in
    let hs (s : stmt) : reach :=
      match s with
      | SLet _ _ (Some y) | SPat _ _ y | SExpr y => h y
      | SLetElse _ _ y _ e => perhaps (h y) (h e)
      | _ => pass
      end in
    match x with
    | EBreak l y =>
        let a := match y with Some y => h y | None => pass end in
        (false, snd a ++ if fst a then [(true, l)] else [])
    | EExpress l y => let a := h y in (false, snd a ++ if fst a then [(false, l)] else [])
    | ERet y => (false, match y with Some y => snd (h y) | None => [] end)
    | EContinue | ETrap => (false, [])
    | ECall f _ l => let a := seq_ (map h l) in if never_fn f then (false, snd a) else a
    | ELogic a b => perhaps (h a) (h b)
    | EElse a _ b => perhaps (h a) (h b)
    | EIf c _ a els =>
        then_ (h c) (either [h a; match els with Some p => h (snd p) | None => pass end])
    | EMatch y arms => then_ (h y) (either (map (fun p => h (snd p)) arms))
    | EBlock lab l =>
        let a := seq_ (map hs l) in
        (* what targets this block: an [express] without a label, or with its label *)
        let mine e := negb (fst e) && same_label lab (snd e) in
        (fst a || existsb mine (snd a), filter (fun e => negb (mine e)) (snd a))
    | ELoop lab c body els =>
        let ch := match c with Some c => h c | None => pass end in
        let b := h body in
        let mine e := fst e && same_label lab (snd e) in
        let broke := existsb mine (snd b) in
        let rest := filter (fun e => negb (mine e)) (snd b) in
        then_ ch
          match c, els with
          | None, _ => (broke, rest)
          | Some _, None => (true, rest)                       (* the condition ends the loop *)
          | Some _, Some p => let y := h (snd p) in (fst y || broke, rest ++ snd y)
          end
    | _ => seq_ (map h (esubs x))
    end
  end.
Definition jumps_ (fuel : nat) (x : expr) : bool := negb (fst (flow_ fuel x)).
Definition jumps (x : expr) : bool := jumps_ (esize x) x.
Definition is_construct (x : expr) : bool :=
  match x with EIf _ _ _ _ | EMatch _ _ | EBlock _ _ | ELoop _ _ _ _ => true | _ => false end.
Definition is_object (x : expr) : bool :=
  match x with EName _ | EField _ _ | EDeref _ | EVariant _ _ _ [] => true | _ => false end.
(* 07 §7.8: a block is targeted by an `express` that names its label, or by one without a label that lies in no
   block within it *)
Fixpoint targets (fuel : nat) (lbl : option string) (nested : bool) (x : expr) : bool :=
  match fuel with
  | 0 => false
  | S d =>
    match x with
    | EExpress None e => negb nested || targets d lbl nested e
    | EExpress (Some l) e =>
        match lbl with Some k => String.eqb k l | None => false end || targets d lbl nested e
    | EBlock _ l => existsb (fun s => existsb (targets d lbl true) (ssubs s)) l
    | _ => existsb (targets d lbl nested) (esubs x)
    end
  end.
Definition block_expresses (lbl : option string) (l : list stmt) : bool :=
  existsb (fun s => existsb (fun y => targets (esize y) lbl false y) (ssubs s)) l.

(* a method of a protocol or of one it extends *)
Fixpoint pmethod_ (n : nat) (seen : list string) (p name : string) : option mdecl :=
  match n with
  | 0 => None
  | S d =>
    if existsb (String.eqb p) seen then None else
    match find_proto p with
    | Some pr =>
        match List.find (fun md => String.eqb (f_name (m_fn md)) name) (pr_methods pr) with
        | Some md => Some md
        | None => (fix go (l : list string) :=
                     match l with [] => None
                     | q :: r => match pmethod_ d (p :: seen) q name with Some x => Some x | None => go r end end)
                  (pr_super pr)
        end
    | None => None
    end
  end.
Definition pmethod (p name : string) : option mdecl := pmethod_ (S (length (p_protos P))) [] p name.

(* ---------------------------------------------------------------- §9.2.1 match(B, t): what a block asks of a type that it is on *)
Fixpoint place (x : string) (l : list string) : nat :=
  match l with [] => 0 | y :: r => if String.eqb x y then 0 else S (place x r) end.
Fixpoint matchc (ty_ : wty) (v : nm) (ps : list string) (c : list (nm * pat)) (m : gmap)
  {struct ty_} : option (list (nm * pat) * gmap) :=
    match ty_ with
    | TVar x | TDep x =>
        if existsb (String.eqb x) ps
        then Some (c ++ [(v, PSlot (place x ps))], match assoc x m with Some _ => m | None => (x, v) :: m end)
        else Some (c ++ [(v, PForm (FParam x))], m)
    | TB b => Some (c ++ [(v, PForm (FB b))], m)
    | TApp s l =>
        (fix go (i : nat) (l : list wty) (acc : list (nm * pat) * gmap) :=
           match l with
           | [] => Some acc
           | x :: r => match matchc x (Sub v i) ps (fst acc) (snd acc) with
                       | Some a => go (S i) r a | None => None end
           end) 0 l (c ++ [(v, PForm (FApp s (length l)))], m)
    | TArr x l =>
        match matchc x (Sub v 0) ps (c ++ [(v, PForm FArr)]) m with
        | Some a => match l with
                    | TVar n | TDep n => if existsb (String.eqb n) ps
                                         then Some (fst a ++ [(Sub v 1, PSlot (place n ps))], (n, Sub v 1) :: snd a)
                                         else Some (fst a, snd a)
                    | TLen k => Some (fst a ++ [(Sub v 1, PForm (FLen k))], snd a)
                    | TConst _ k => Some (fst a ++ [(Sub v 1, PForm (FLen (LNum k)))], snd a)
                    | _ => Some a
                    end
        | None => None
        end
    | TRef tr md x => matchc x (Sub v 0) ps (c ++ [(v, PForm (FRef tr md One))]) m
    | TSlice tr md x => matchc x (Sub v 0) ps (c ++ [(v, PForm (FRef tr md Slc))]) m
    | TLen k => Some (c ++ [(v, PForm (FLen k))], m)
    | TConst _ k => Some (c ++ [(v, PForm (FLen (LNum k)))], m)
    | _ => None
    end.
(* the head of a block written [t]: the forms it asks, and where each parameter of the block stands *)
Fixpoint head_shape (ps : list string) (t : wty) (at_ : list nat) : ihead :=
  let go := fix go (i : nat) (l : list wty) : ihead :=
              match l with [] => [] | x :: r => head_shape ps x (at_ ++ [i]) ++ go (S i) r end in
  match t with
  | TB b => [(at_, FB b)]
  | TVar x | TDep x => if existsb (String.eqb x) ps then [] else [(at_, FParam x)]
  | TRef tr md x => (at_, FRef tr md One) :: head_shape ps x (at_ ++ [0])
  | TSlice tr md x => (at_, FRef tr md Slc) :: head_shape ps x (at_ ++ [0])
  | TArr x l => (at_, FArr) :: head_shape ps x (at_ ++ [0]) ++ head_shape ps l (at_ ++ [1])
  | TLen v => [(at_, FLen v)]
  | TConst _ v => [(at_, FLen (LNum v))]
  | TAnon l => (at_, FAnon (length l)) :: go 0 l
  | TDyn p l => (at_, FDyn p (length l)) :: go 0 l
  | TApp s l => (at_, FApp s (length l)) :: go 0 l
  | TFnP x l res => (at_, FFn (length l) x) :: go 0 l ++ head_shape ps res (at_ ++ [length l])
  | TQ | TSelf => []
  end.
Fixpoint occurs (ps : list string) (t : wty) (at_ : list nat) : list (string * list nat) :=
  let go := fix go (i : nat) (l : list wty) : list (string * list nat) :=
              match l with [] => [] | x :: r => occurs ps x (at_ ++ [i]) ++ go (S i) r end in
  match t with
  | TVar x | TDep x => if existsb (String.eqb x) ps then [(x, at_)] else []
  | TRef _ _ x | TSlice _ _ x => occurs ps x (at_ ++ [0])
  | TArr x l => occurs ps x (at_ ++ [0]) ++ occurs ps l (at_ ++ [1])
  | TAnon l | TDyn _ l | TApp _ l => go 0 l
  | TFnP _ l res => go 0 l ++ occurs ps res (at_ ++ [length l])
  | _ => []
  end.
Fixpoint repeats (seen l : list (string * list nat)) : list (list nat * list nat) :=
  match l with
  | [] => []
  | x :: r => match List.find (fun y => String.eqb (fst y) (fst x)) seen with
              | Some y => (snd y, snd x) :: repeats seen r
              | None => repeats (x :: seen) r
              end
  end.
Definition head_of (ps : list string) (bounds : list (string * string)) (t : wty) : ient :=
  let o := occurs ps t [] in
  Ient (head_shape ps t []) (repeats [] o)
       (flat_map (fun b => match List.find (fun y => String.eqb (fst y) (fst b)) o with
                           | Some y => [(snd y, snd b)] | None => [] end) bounds).
(* the end of a block is not reached where one of its statements is a jump or diverges *)
Definition stops (l : list stmt) : bool :=
  negb (fst (seq_ (map (fun s => match s with
                                 | SLet _ _ (Some y) | SPat _ _ y | SExpr y => flow_ (esize y) y
                                 | SLetElse _ _ y _ e => perhaps (flow_ (esize y) y) (flow_ (esize e) e)
                                 | _ => pass
                                 end) l))).
End Decls.
