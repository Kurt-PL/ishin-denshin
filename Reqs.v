(* §5.12 ("A requirement that depends on the outermost form of a type ..."): the requirements, as data.  Both the annex relation and the translator use these. *)
From M3 Require Export Walk.

Definition ask1 (a : nm) (p : pat) (y n : stree) : stree := Wait false [(a, p)] y n.
(* thr(a) = a.0 where a is a reference of kind one, and a otherwise; [o] stands for it *)
Definition thr_req (name a o : nm) (pattern : bool) : sreq :=
  Sq name a (ask1 a PRefOne (Gives [Eq o (Sub a 0)]) (Gives [Eq o a])) (if pattern then Some [Eq o a] else None).
(* a requirement that waits for [o] *)
Definition on (name o : nm) (l : list sblock) : sreq := Sq name o (ask1 o PAny (Choose l) Refuses) None.

(* 04.md §4.11: [wild(x)] yields [&[ui1]], with [volatile] and [atomic] where the reference it was reached through
   carries them *)
Definition wild_type (t : nm) (p : path) (md : mods) : list srel :=
  Wr t :: shaped t (FRef Shared md Slc) [At p [1]] ++ shaped (At p [1]) (FB (BInt 4)) [].
Definition marked_refs : list (tribe * mods * kind) :=
  flat_map (fun tr => flat_map (fun md => map (fun k => (tr, md, k)) [One; Slc])
                                 [Mods false true false; Mods false false true; Mods false true true;
                                  Mods true true false; Mods true false true; Mods true true true])
           [Shared; Excl; Unm].
Definition wild_tree (t : nm) (p : path) (v : nm) : stree :=
  fold_right (fun e rest => let '(tr, md, k) := e in
                Wait false [(v, PForm (FRef tr md k))]
                  (Gives (wild_type t p (Mods false (m_atomic md) (m_vol md)))) rest)
             (Gives (wild_type t p (Mods false false false))) marked_refs.

(* 08.md: the referent type of a slice reference is the array type of its element type, of a length that the
   reference carries.  [*e] gives it; [&*e] is a reference of the kind of [e]. *)
Definition deref_tree (p : path) (a out : nm) : stree :=
  Wait false [(a, PRefOne)] (Gives [Eq out (Sub a 0)])
    (Wait false [(a, PRef)]
       (Gives (shaped out FArr [Sub a 0; At p [1]] ++ shaped (At p [1]) (FLen carried) [])) Refuses).
Definition reborrow_tree (p : path) (a out : nm) (tr : tribe) (md : mods) : stree :=
  Wait false [(a, PRefOne)] (Gives (shaped out (FRef tr md One) [Sub a 0]))
    (Wait false [(a, PRef)] (Gives (shaped out (FRef tr md Slc) [Sub a 0])) Refuses).

Definition holes (p : path) (n : nat) : list nm := map (fun i => At p [1; i]) (seq 0 n).
Section Req.
Variable P : program.

(* ---- blocks that offer a name *)
Definition cand := (bool * list (nm * pat) * (idecl * gmap))%type.
Definition inherent_ (im : idecl) : bool := match i_proto im with None => true | Some _ => false end.
(* ... and, where one parameter stands twice or is bounded, that the block is on the type (09.md §9.1) *)
Definition on_head (im : idecl) (t : nm) : list (nm * pat) :=
  let h := head_of (i_gen im) (i_bounds im) (i_self im) in
  match h_same h, h_bounds h with [], [] => [] | _, _ => [(t, PHead h)] end.
Definition cands (offers : idecl -> bool) (t : nm) : list cand :=
  flat_map (fun im => if offers im then
                        match matchc (i_self im) t (i_gen im) [] [] with
                        | Some (c, m) => [(inherent_ im, c ++ on_head im t, (im, m))]
                        | None => []
                        end else []) (p_impls P).
Definition offers (bracketed : bool) (name : string) (im : idecl) : bool :=
  existsb (fun md => String.eqb (f_name (m_fn md)) name && Bool.eqb (m_bracket md) bracketed) (i_methods im).
Definition has_method (name : string) (im : idecl) : bool := offers false name im.
Definition has_const (name : string) (im : idecl) : bool :=
  existsb (fun c => String.eqb (fst (fst c)) name) (i_consts im)
  || match i_proto im with
     | Some p => match find_proto P p with
                 | Some pr => existsb (fun c => String.eqb (fst c) name) (pr_consts pr)
                 | None => false end
     | None => false end.
Definition of_proto (p : string) (im : idecl) : bool :=
  match i_proto im with Some q => String.eqb p q | None => false end.

(* ---- the relations of a block's signature (§5.12: "A type that a signature or a field declaration states is equated ..."): one instance for the use.
   [args]: each argument's type and whether it is a construct, whose type is then the parameter's *)
Definition pass (a : nm * bool) (t : nm) : list srel := Fl (fst a) t :: (if snd a then [Eq (fst a) t] else []).
Definition passes (args : list (nm * bool)) (ts : list nm) : list srel :=
  flat_map (fun p => pass (fst p) (snd p)) (combine args ts).
(* the implantation's own parameters not bound by the type are omitted arguments *)
Fixpoint omitted (l : list string) (m : gmap) (p : path) (r : list nat) (j : nat) : gmap * list srel :=
  match l with
  | [] => (m, [])
  | x :: l' => match assoc x m with
               | Some _ => omitted l' m p r (S j)
               | None => let z := omitted l' ((x, At p (r ++ [j])) :: m) p r (S j) in
                         (fst z, Node (At p (r ++ [j])) :: snd z)
               end
  end.
Definition sig_gives (f : fdecl) (targs : option (list wty)) (p : path) (r : list nat) (self : nm) (m0 : gmap)
  (out : nm) (args : list (nm * bool)) : option (list srel) :=
  if length args =? length (f_params f) then
    let u := signature f targs p r (Some self) m0 in
    Some (u_rels u ++ match u_ret u with Some t => [Eq out t] | None => [] end ++ passes args (u_params u))
  else None.

(* 06.md §6.3.6: where the receiver is itself a reference, the reference that the adjustment makes of it must be
   one it can be made into *)
Definition autoref (auto : bool) (p : path) (md : mdecl) : list srel :=
  if auto then match m_self md with Some (Some (tr, m)) => [Chk (tyof (0 :: p)) (CRef tr m)] | _ => [] end else [].
(* 09.md §9.2: [X self] is [self: X selftype], [X[self]] is [self: X[selftype]] *)
Definition self_type (brk : bool) (k : option (tribe * mods)) : wty :=
  match k with
  | Some (tr, m) => if brk then TSlice tr m TSelf else TRef tr m TSelf
  | None => TSelf
  end.
Definition with_self (md : mdecl) : fdecl :=
  let f := m_fn md in
  match m_self md with
  | Some k => Fdecl (f_name f) (f_gen f) (("self"%string, self_type (m_bracket md) k) :: f_params f) (f_ret f)
                  (f_body f) (f_bounds f) (f_deps f) (f_with f)
  | None => f
  end.
Definition method_block (brk : bool) (auto : bool) (name : string) (targs : option (list wty)) (p : path) (t out : nm)
  (args : list (nm * bool)) (i : nat) (c : cand) : sblock :=
  let '(inh, cj, (im, m0)) := c in
  let gives :=
    match List.find (fun md => String.eqb (f_name (m_fn md)) name && Bool.eqb (m_bracket md) brk) (i_methods im) with
    | Some md =>
        let z := omitted (i_gen im) m0 p [3; i; 0] 0 in
        match sig_gives (if auto then m_fn md else with_self md) targs p [3; i; 1] t (fst z) out args with
        | Some l => Some (snd z ++ l ++ autoref auto p md ++ map (fun x => Chk (snd x) CSized) (fst z))
        | None => None
        end
    | None => None
    end in
  (inh, cj, gives).
Fixpoint numbered {A B} (f : nat -> A -> B) (i : nat) (l : list A) : list B :=
  match l with [] => [] | x :: r => f i x :: numbered f (S i) r end.
Definition method_blocks name targs p t out args (l : list cand) : list sblock :=
  numbered (method_block false false name targs p t out args) 0 l.
(* a method of a protocol: of a receiver of that protocol type, or of a parameter type bound by it *)
Definition proto_block (targs : option (list wty)) (p : path) (t out : nm) (args : list (nm * bool))
  (name : string) (i : nat) (q : pat * string) : list sblock :=
  match pmethod P (snd q) name with
  | Some md => if m_bracket md then [] else [(true, [(t, fst q)],
                 option_map (fun l => l ++ autoref true p md) (sig_gives (m_fn md) targs p [4; i] t [] out args))]
  | None => []
  end.
(* the protocol whose declaration of [name] a search of [p] reaches first *)
Fixpoint powner_ (n : nat) (seen : list string) (p name : string) : option string :=
  match n with
  | 0 => None
  | S d =>
    if existsb (String.eqb p) seen then None else
    match find_proto P p with
    | Some pr =>
        if existsb (fun md => String.eqb (f_name (m_fn md)) name) (pr_methods pr) then Some p
        else (fix go (l : list string) :=
                match l with [] => None
                | q :: r => match powner_ d (p :: seen) q name with Some x => Some x | None => go r end end)
             (pr_super pr)
    | None => None
    end
  end.
Definition powner (p name : string) : option string := powner_ (S (length (p_protos P))) [] p name.
(* of the bounds of one parameter that reach the same declaration, the first *)
Fixpoint once (name : string) (seen l : list (string * string)) : list (string * string) :=
  match l with
  | [] => []
  | b :: r =>
      match powner (snd b) name with
      | Some o => if existsb (fun e => (String.eqb (fst e) (fst b) && String.eqb (snd e) o)%bool) seen
                  then once name seen r else b :: once name ((fst b, o) :: seen) r
      | None => once name seen r
      end
  end.
Definition proto_blocks name targs p t out args (bounds : list (string * string)) : list sblock :=
  List.concat (numbered (proto_block targs p t out args name) 0
    (map (fun pr => (PDynN (pr_name pr), pr_name pr)) (p_protos P)
     ++ map (fun b => (PForm (FParam (fst b)), snd b)) (once name [] bounds))).
(* [a.at(i)] and [a.at_xcl(i)] of an array or slice *)
Definition at_blocks (name : string) (p : path) (t out : nm) (args : list (nm * bool)) : list sblock :=
  if (String.eqb name "at" || String.eqb name "at_xcl")%bool then
    let x := String.eqb name "at_xcl" in
    let u := At p [5; 0] in let r := At p [5; 1] in
    [(true, [(t, PIdx)],
      Some (shaped u uaddr [] ++ flat_map (fun a => pass a u) args ++
            shaped r (FRef (if x then Excl else Shared) (Mods x false false) One) [Sub t 0] ++ [Eq out r]))]
  else [].
(* 06.md §6.9.6: [e as ?].  Its default type is the discriminant type of the variant type that [e] is of: asked of
   the type of [e] as a method is, under the name "?", which no method has *)
Definition discrim_blocks (name : string) (t out : nm) : list sblock :=
  if String.eqb name "?" then
    flat_map (fun d => match e_discrim d with
                       | Some b => [(true, [(t, PApp (e_name d))],
                                     Some (Def out (Some b) :: match b with BVoid => [] | _ => [Chk out CInt] end))]
                       | None => []
                       end) (p_enums P)
  else [].
Definition invocation_blocks name targs p t out args (bounds : list (string * string)) : list sblock :=
  numbered (method_block false true name targs p t out args) 0 (cands (has_method name) t)
  ++ proto_blocks name targs p t out args bounds ++ at_blocks name p t out args ++ discrim_blocks name t out.
(* the cases of a method invocation, as item 5 of §5.12 reads them *)
Definition marked (t : nm) (l : list sblock) : list sblock :=
  map (fun b => (fst (fst b), snd (fst b) ++ [(t, PInv)], snd b)) l.
(* 09.md §9.2.1.  Where no block declares a bracketed method of the name, the blocks on the type decide.  Else,
   for an array: the blocks of the array that are on it decide, and where none is, or where the array is the
   referent of a slice reference, the bracketed methods of the blocks on its element type *)
Definition search_req (name : string) (auto : bool) (targs : option (list wty)) (p : path) (t out : nm)
  (args : list (nm * bool)) (direct0 : list sblock) : sreq :=
  let direct := if auto then marked t direct0 else direct0 in
  if negb (existsb (offers true name) (p_impls P)) then on (At p [92]) t direct
  else
    let e := Sub t 0 in
    let elem0 := numbered (method_block true auto name targs (6 :: p) e out args) 0 (cands (offers true name) e) in
    let elem := if auto then marked e elem0 else elem0 in
    let own := numbered (method_block false auto name targs p t out args) 0 (cands (has_method name) t) in
    let pick_elem := Wait false [(e, PAny)] (Choose elem) Refuses in
    let search := fold_right (fun b rest => Wait false (snd (fst b)) (Choose direct) rest) pick_elem own in
    Sq (At p [92]) t
       (Wait false [(t, PForm FArr)] (Wait false [(Sub t 1, PForm (FLen carried))] pick_elem search)
          (* a slice reference: its referent is an array, and only the bracketed methods of the element resolve *)
          (Wait false [(t, PRefOne)] (Choose direct) (Wait false [(t, PRef)] pick_elem (Choose direct))))
       None.
(* 09.md §9.2.1 step 2: a receiver that is on the subject of a subject bound whose protocol has the method.  The
   instantiations that the searches reach decide in place of the blocks: an inherent block first, then the
   protocols that the matching bounds witness, each once, and the blocks of the others *)
Definition proto_owner (name : string) (q : option string) : option string :=
  match q with Some p => powner p name | None => None end.
Definition witnessed (name : string) (targs : option (list wty)) (p : path) (t out : nm) (args : list (nm * bool))
  (bounds : list (string * string)) (ws : list (ient * string)) : list sblock :=
  let owners := flat_map (fun w => match proto_owner name (Some (snd w)) with Some o => [o] | None => [] end) ws in
  let once_ := fix go (seen : list string) (i : nat) (l : list (ient * string)) : list sblock :=
    match l with
    | [] => []
    | w :: r => match proto_owner name (Some (snd w)) with
                | Some o => if existsb (String.eqb o) seen then go seen i r
                            else map (fun b => (false, snd (fst b), snd b))
                                     (proto_block targs p t out args name (100 + i) (PHead (fst w), snd w))
                                 ++ go (o :: seen) (S i) r
                | None => go seen i r
                end
    end in
  let others := filter (fun c => match proto_owner name (i_proto (fst (snd c))) with
                                 | Some o => negb (existsb (String.eqb o) owners) | None => true end)
                       (cands (has_method name) t) in
  marked t (numbered (method_block false true name targs p t out args) 0 others)
  ++ once_ [] 0 ws ++ proto_blocks name targs p t out args bounds ++ at_blocks name p t out args.
Fixpoint by_bounds (t : nm) (usual : stree) (found : list (ient * string) -> list sblock)
  (matched rest : list (ient * string)) : stree :=
  match rest with
  | [] => match matched with [] => usual | _ => Choose (found matched) end
  | w :: r => Wait false [(t, PHead (fst w))] (by_bounds t usual found (matched ++ [w]) r)
                   (by_bounds t usual found matched r)
  end.
(* a method invocation on a receiver of type [t] *)
Definition invocation_req (name : string) (targs : option (list wty)) (p : path) (t out : nm)
  (args : list (nm * bool)) (bounds : list (string * string)) (ws : list (wty * string)) : sreq :=
  let q := search_req name true targs p t out args (invocation_blocks name targs p t out args bounds) in
  let w := flat_map (fun x => match proto_owner name (Some (snd x)) with
                              | Some _ => [(head_of [] [] (fst x), snd x)] | None => [] end) ws in
  Sq (qname q) (qsubj q)
     (by_bounds t (qbody q) (witnessed name targs p t out args bounds) [] w) (qno q).
(* a path [T::name] that names an implanted subroutine: resolved as an invocation upon a value of [T] *)
Definition path_req (name : string) (targs : option (list wty)) (p : path) (t out : nm)
  (args : list (nm * bool)) : sreq :=
  search_req name false targs p t out args (method_blocks name targs p t out args (cands (has_method name) t)).
(* an implanted constant, bound under its block's key *)
Definition ckey (im : idecl) (name : string) : string := String (Ascii.ascii_of_nat 39) (i_key im ++ name).
Definition const_block (g : scope) (name : string) (out : nm) (c : cand) : sblock :=
  let '(inh, cj, (im, _)) := c in
  (inh, cj, match lookup g (ckey im name) with Some b => Some [Eq out (bnode b)] | None => None end).

(* [s.ptr]: an unmanaged reference to the elements, with the modifiers of the slice *)
Definition every_mods : list mods :=
  flat_map (fun a => flat_map (fun b => map (fun c => Mods a b c) [false; true]) [false; true]) [false; true].
Definition ptr_block (shape : pat) (m : mods) (p : path) (t out : nm) : sblock :=
  (false, [(t, shape)], Some (shaped (At p [4]) (FRef Unm m One) [Sub t 0] ++ [Eq out (At p [4])])).

(* ---- fields: every structure that has the name; [len] and [ptr] of an array or slice *)
Definition field_block (name : string) (p : path) (t out : nm) (i : nat) (d : sdecl) : list sblock :=
  match assoc name (s_fields d) with
  | Some w =>
      let m := combine (s_gen d) (map (Sub t) (seq 0 (length (s_gen d)))) in
      let y := inst w p [3; i] None m in
      [(false, [(t, PApp (s_name d))], Some (snd y ++ [Eq out (fst y)]))]
  | None => []
  end.
Definition field_blocks (name : string) (p : path) (t out : nm) : list sblock :=
  List.concat (numbered (field_block name p t out) 0 (p_structs P))
  ++ (if String.eqb name "len" then
        [(false, [(t, PIdx)], Some (shaped (At p [4]) uaddr [] ++ [Eq out (At p [4])]))]
      else if String.eqb name "ptr" then
        ptr_block (PForm FArr) (Mods false false false) p t out
        :: flat_map (fun tr => map (fun m => ptr_block (PForm (FRef tr m Slc)) m p t out) every_mods) [Shared; Excl; Unm]
      else []).

(* ---- the payload (which = 0) or failure (1) of every contract type *)
Definition contract_block (which : nat) (p : path) (role : nat) (t out : nm) (i : nat) (d : edecl) : list sblock :=
  if e_contract d then
    let m := combine (e_gen d) (map (Sub t) (seq 0 (length (e_gen d)))) in
    let fl := match nth_error (e_variants d) which with Some x => snd x | None => [] end in
    let y := insts fl p [role; i] None m 0 in
    let rest := match fst y with
                | [a] => [Eq out a]
                | [] => shaped (At p [role; i; 99]) void_ [] ++ [Eq out (At p [role; i; 99])]
                | l => shaped (At p [role; i; 98]) (FAnon (length l)) l ++ [Eq out (At p [role; i; 98])]
                end in
    [(false, [(t, PApp (e_name d))], Some (snd y ++ rest))]
  else [].
Definition contract_blocks (which : nat) (p : path) (role : nat) (t out : nm) : list sblock :=
  List.concat (numbered (contract_block which p role t out) 0 (p_enums P)).

(* ---- `!`: the inverse of a where a has one, and a otherwise *)
Definition not_tree (p : path) (a out : nm) : stree :=
  let k0 := Sub a 0 in let k1 := Sub a 1 in
  let q s y n := Wait true [(a, PApp s)] y n in
  q "verdict"%string (Gives (shaped (At p [1]) (FApp "verdict" 2) [k1; k0] ++ [Eq out (At p [1])]))
  (q "switch"%string (Gives (shaped (At p [2]) (FApp "switch_inv" 1) [k0] ++ [Eq out (At p [2])]))
  (q "switch_inv"%string (Gives (shaped (At p [3]) (FApp "switch" 1) [k0] ++ [Eq out (At p [3])]))
     (Gives [Eq out a]))).
Definition wr_ (t : wty) (p : path) (r : list nat) (self : option nm) : nm := fst (inst t p r self []).
Definition argl (p : path) (i : nat) (l : list expr) : list (nm * bool) :=
  numbered (fun j a => (tyof (j :: p), is_construct a && negb (jumps P a))) i l.
(* the names that written array lengths use *)
Fixpoint lengths (t : wty) : list string :=
  match t with
  | TRef _ _ x | TSlice _ _ x => lengths x
  | TArr x l => lengths x ++ match l with TConst ns _ => ns | TLen (LName n) | TDep n => [n] | _ => [] end
  | TAnon l | TDyn _ l | TApp _ l => flat_map lengths l
  | TFnP _ l r => flat_map lengths l ++ lengths r
  | _ => []
  end.
Definition length_rels (g : scope) (p : path) (n : string) : list srel :=
  match lookup g n with
  | Some d => Fl (bnode d) (At p [60]) :: wshaped (At p [60]) uaddr []
  | None => []
  end.
End Req.
