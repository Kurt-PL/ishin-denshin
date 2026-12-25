(* The translator: what each construct states ([local]), over all constructs, with the names numbered at
   the end.  Annex.v is the reading of §5.12; Equal.v proves the two equal. *)
From M3 Require Export Reqs.

Record out := Out {
  orels : list srel;
  oreqs : list sreq;
  omarks : list path;              (* constructs and bindings that receive a value here *)
  obinds : list (string * nm);     (* named bindings, for reading the types off *)
  oopen : list bnd;                (* bindings without written type introduced here *)
  ocons : list path;               (* a construct that yields a value here *)
  ofall : list path;               (* a loop with a condition and no else part *)
  obad : bool                      (* the text is refused before any relation *)
}.
Definition o0 := Out [] [] [] [] [] [] [] false.
Definition oapp (a b : out) := Out (orels a ++ orels b) (oreqs a ++ oreqs b) (omarks a ++ omarks b)
  (obinds a ++ obinds b) (oopen a ++ oopen b) (ocons a ++ ocons b) (ofall a ++ ofall b) (obad a || obad b).
Notation "a +++ b" := (oapp a b) (at level 60, right associativity).
Definition R (l : list srel) := Out l [] [] [] [] [] [] false.
Definition Q (l : list sreq) := Out [] l [] [] [] [] [] false.
Definition mark (p : path) := Out [] [] [p] [] [] [] [] false.
Definition named_ (x : string) (n : nm) := Out [] [] [] (if String.eqb x "" then [] else [(x, n)]) [] [] [] false.
Definition opened (d : bnd) := Out [] [] [] [] [d] [] [] false.
Definition construct (p : path) := Out [] [] [] [] [] [p] [] false.
Definition falls (p : path) := Out [] [] [] [] [] [] [p] false.
Definition bad := Out [] [] [] [] [] [] [] true.

Section Local.
Variable P : program.
Notation jmp := (jumps P).

Definition lit_ (p : path) (flt : bool) (d : option base) := R [Node (tyof p); Lit (tyof p) flt; Def (tyof p) d].
Definition form_ (a : nm) (f : form) (ks : list nm) := R (shaped a f ks).
Definition verdict_ (p : path) :=
  form_ (tyof p) (FApp "verdict" 2) [At p [1]; At p [2]] +++ form_ (At p [1]) void_ [] +++ form_ (At p [2]) void_ [].
Definition eq_ a b := R [Eq a b].
(* the value v is given where type a is required, unless it can yield none *)
Definition flow (y : expr) (v a : nm) : out := if jmp y then o0 else R [Fl v a].
Definition value_to (y : expr) (v : nm) (h : path) : out := if jmp y then o0 else R [Fl v (tyof h)] +++ mark h.
Definition void_to (n : nm) (h : path) : out := form_ n void_ [] +++ R [Fl n (tyof h)] +++ mark h.
Definition jump_ (p : path) := R [Node (tyof p); NoVal (tyof p)].
Definition instance_ (t : wty) (p : path) (r : list nat) (self : option nm) := R (snd (inst t p r self [])).
Definition lengths_ (g : scope) (p : path) (t : wty) := R (flat_map (length_rels g p) (lengths t)).

(* the requirements on the payloads of a contract value of type a *)
Definition payload_ (p : path) (a : nm) (success failure : option nm) : out :=
  let o := At p [91] in
  R [Node o] +++ Q (thr_req (At p [90]) a o false
     :: match success with Some s => [on (At p [92]) o (contract_blocks P 0 p 10 o s)] | None => [] end
     ++ match failure with Some f => [on (At p [93]) o (contract_blocks P 1 p 11 o f)] | None => [] end).
(* a condition: its payload, or the pattern it matches *)
Definition condition_ (p : path) (c : expr) (bn else_ : option string) : out :=
  let fail_ := match else_ with Some _ => R [Node (At p [6])] | None => o0 end in
  match c with
  | ECondLet _ _ =>
      match else_ with Some _ => R [Node (At p [6]); Eq (At p [6]) (tyof (0 :: p))] | None => o0 end
  | ECondName _ x => R [Node (At p [5])] +++ fail_ +++ named_ x (At p [5]) +++
                     payload_ p (tyof (0 :: p)) (Some (At p [5])) (match else_ with Some _ => Some (At p [6]) | None => None end)
  | _ => R [Node (At p [5])] +++ fail_ +++ (match bn with Some x => named_ x (At p [5]) | None => o0 end) +++
         payload_ p (tyof (0 :: p)) (Some (At p [5])) (match else_ with Some _ => Some (At p [6]) | None => None end)
  end.

Fixpoint mapi {A} (f : nat -> A -> out) (i : nat) (l : list A) : out :=
  match l with [] => o0 | x :: r => f i x +++ mapi f (S i) r end.
(* a subroutine pointer value of type d, invoked *)
Definition pointer_ (p : path) (d : nm) (i0 : nat) (args : list expr) : out :=
  let n := length args in
  R (Node (tyof p) :: map Node (holes p n)) +++
  mapi (fun i a => flow a (tyof (i + i0 :: p)) (At p [1; i])) 0 args +++
  Q [Sq (At p [90]) d (ask1 d (PFn n)
        (Gives (map (fun i => Eq (At p [1; i]) (Sub d i)) (seq 0 n) ++ [Eq (tyof p) (Sub d n)])) Refuses) None].

(* item 7: a loop, and a diverging expression, may be left without a value *)
Definition item6 (p : path) (x : expr) : out :=
  if jmp x then construct p else o0.

(* ---- expressions *)
Definition local_e (p : path) (g : scope) (x : expr) (o : option nm) : out :=
  let k i := tyof (i :: p) in
  lengths_ g p (TAnon (path_types x)) +++
  (if is_construct x then R [Node (tyof p)] else o0) +++
  (match x with
   | EIf _ _ _ _ | EMatch _ _ | ELoop _ _ _ _ => R [Br (tyof p)]
   | EBlock lbl l => if block_expresses lbl l then R [Br (tyof p)] else o0
   | _ => o0
   end) +++
  (* item 7: a loop, and a diverging expression *)
  item6 p x +++
  match x with
  | EInt (Some b) | EFlt (Some b) => form_ (tyof p) (FB b) []
  | EInt None => lit_ p false None
  | EFlt None => lit_ p true (Some (BFlt 0))
  | ECellbits => lit_ p false (Some (BInt 9))
  | EStr n => form_ (tyof p) (FRef Shared (Mods false false false) One) [At p [1]] +++
              form_ (At p [1]) FArr [At p [2]; At p [3]] +++ form_ (At p [2]) (FB (BInt 4)) [] +++
              form_ (At p [3]) (FLen (LNum n)) []
  | EChr => form_ (tyof p) (FB (BInt 4)) []
  | EBool => verdict_ p
  | EName n =>
      match lookup g n with
      | Some d => R [Node (tyof p); Eq (tyof p) (bnode d)]
      | None =>
          if String.eqb n "void" then form_ (tyof p) void_ [] else
          match find_fn P n with
          | Some f =>
              let u := signature f None p [2] None [] in
              let re := match u_ret u with Some t => t | None => At p [3] end in
              form_ (tyof p) (FFn (length (u_params u)) (sig_items f)) (u_params u ++ [re]) +++ R (u_rels u) +++
              match u_ret u with Some _ => o0 | None => R [Node re] end
          (* a path that denotes a type, written as an expression, is a composite construction; a name that denotes
             nothing of these, a protocol's among them, is refused (06.md §6.2) *)
          | None =>
              match construction P n None None p (sself g) with
              | Some b => R (Node (tyof p) :: c_rels b ++ [Eq (tyof p) (c_ty b)])
              | None => bad
              end
          end
      end
  | ERef tr md y =>
      match y with
      | EDeref _ =>
          R [Node (tyof p)] +++
          Q [Sq (At p [90]) (tyof (0 :: 0 :: p)) (reborrow_tree p (tyof (0 :: 0 :: p)) (tyof p) tr md) None]
      | _ =>
          form_ (tyof p) (FRef tr md One) [] +++
          (if is_object y then eq_ (Sub (tyof p) 0) (k 0) else R [Fl (k 0) (Sub (tyof p) 0)])
      end
  | EDeref _ =>
      R [Node (tyof p)] +++
      Q [Sq (At p [90]) (k 0) (deref_tree p (k 0) (tyof p)) None]
  | EOperand c y =>
      R [Node (tyof p); Eq (tyof p) (k 0)] +++
      match c with ONum => R [Num (k 0)] | OInt => R [Chk (k 0) CInt] | OContract => R [Chk (k 0) CContract] end
  | EInst f targs =>
      match find_fn P f with
      | Some fd =>
          if arity_ok (f_gen fd) (Some targs) then
            let u := signature fd (Some targs) p [2] None [] in
            let re := match u_ret u with Some t => t | None => At p [3] end in
            match u_ret u with Some _ => o0 | None => R [Node (At p [3])] end +++
            form_ (tyof p) (FFn (length (u_params u)) (sig_items fd)) (u_params u ++ [re]) +++ R (u_rels u)
          else bad
      | None => bad
      end
  | ETyped t => instance_ t p [2] (sself g) +++ eq_ (tyof p) (wr_ t p [2] (sself g)) +++ lengths_ g p t
  | ENeg _ => R [Node (tyof p); Eq (tyof p) (k 0); Num (tyof p)]
  | ENot _ => R [Node (tyof p)] +++ Q [Sq (At p [90]) (k 0) (not_tree p (k 0) (tyof p)) None]
  | ELogic _ _ => verdict_ p
  | EAdd _ _ =>
      let plain := [Eq (k 0) (k 1); Eq (tyof p) (k 0); Num (k 0)] in
      R (Node (tyof p) :: shaped (At p [1]) uaddr []) +++
      Q [Sq (At p [90]) (k 0) (Wait true [(k 0, PRefUnm)] (Gives [Eq (k 1) (At p [1]); Eq (tyof p) (k 0)]) (Gives plain))
            (Some plain)]
  | ECmp _ _ => R [Eq (k 0) (k 1); Num (k 0)] +++ verdict_ p
  | EArith _ _ => R [Node (tyof p); Eq (k 0) (k 1); Num (k 0); Eq (tyof p) (k 0)]
  | ECas _ _ _ =>
      R [Eq (k 1) (k 2)] +++ form_ (tyof p) (FApp "verdict" 2) [k 1; k 2] +++
      Q [Sq (At p [90]) (k 0) (ask1 (k 0) PRef (Gives [Eq (Sub (k 0) 0) (k 1)]) Refuses) None]
  | EAssign l r =>
      form_ (tyof p) void_ [] +++
      match (match l with EName n => lookup g n | _ => None end) with
      | Some d => flow r (k 1) (bnode d) +++ (if bopen d && negb (jmp r) then mark (bkey d) else o0)
      | None => flow r (k 1) (k 0)
      end
  | ECompoundAdd _ _ =>
      let plain := [Eq (k 0) (k 1); Eq (At p [2]) (k 0); Num (k 0)] in
      form_ (tyof p) void_ [] +++ R (Node (At p [2]) :: shaped (At p [1]) uaddr []) +++
      Q [Sq (At p [90]) (k 0) (Wait true [(k 0, PRefUnm)] (Gives [Eq (k 1) (At p [1]); Eq (At p [2]) (k 0)]) (Gives plain))
            (Some plain)]
  | ECompound _ _ => R [Eq (k 0) (k 1); Num (k 0)] +++ form_ (tyof p) void_ []
  | ECast _ t =>
      R [Node (tyof p); Eq (tyof p) (wr_ t p [2] (sself g))] +++ instance_ t p [2] (sself g) +++ lengths_ g p t +++
      match t with TRef _ _ _ | TSlice _ _ _ => R [Cast (k 0)] | _ => o0 end
  | ECall f targs args =>
      match lookup g f with
      | Some d => pointer_ p (bnode d) 0 args
      | None =>
          match find_fn P f with
          | Some fd =>
              if arity_ok (f_gen fd) targs && (length args =? length (f_params fd)) then
                let u := signature fd targs p [2] None [] in
                R (Node (tyof p) :: u_rels u) +++
                match u_ret u with Some t => eq_ (tyof p) t | None => R [NoVal (tyof p); Def (tyof p) (Some BVoid)] end +++
                mapi (fun i a => match nth_error (u_params u) i with Some t => flow a (k i) t | None => o0 end) 0 args
              else bad
          | None => bad
          end
      end
  | ECallV _ args => pointer_ p (k 0) 1 args
  | EMcall _ name targs args =>
      let t := At p [91] in
      R [Node (tyof p); Node t] +++
      Q [thr_req (At p [90]) (k 0) t false;
         invocation_req P name targs p t (tyof p) (argl P p 1 args) (sbounds g) (swith g)]
  | EAssoc ht name targs args =>
      let h := wr_ ht p [2] (sself g) in
      R [Node (tyof p)] +++ instance_ ht p [2] (sself g) +++
      Q [path_req P name targs p h (tyof p) (argl P p 1 args)]
  | EAssocC ht name =>
      let h := wr_ ht p [2] (sself g) in
      R [Node (tyof p)] +++ instance_ ht p [2] (sself g) +++
      Q [on (At p [92]) h (map (const_block g name (tyof p)) (cands P (has_const P name) h))]
  | EQual ht pr name args =>
      let h := wr_ ht p [2] (sself g) in
      R [Node (tyof p)] +++ instance_ ht p [2] (sself g) +++
      Q [on (At p [92]) h (method_blocks name None p h (tyof p) (argl P p 1 args)
                             (filter (fun c => of_proto pr (fst (snd c))) (cands P (has_method name) h)))]
  | EQualC ht pr name =>
      let h := wr_ ht p [2] (sself g) in
      R [Node (tyof p)] +++ instance_ ht p [2] (sself g) +++
      Q [on (At p [92]) h (map (const_block g name (tyof p))
                             (filter (fun c => of_proto pr (fst (snd c))) (cands P (has_const P name) h)))]
  | EBound tp name targs args =>
      let t := At p [1] in
      R (Node (tyof p) :: shaped t (FParam tp) []) +++
      match List.find (fun b => String.eqb (fst b) tp &&
                        match pmethod P (snd b) name with Some _ => true | None => false end) (sbounds g) with
      | Some b =>
          match pmethod P (snd b) name with
          | Some md =>
              let u := signature (m_fn md) targs p [2] (Some t) [] in
              if length args =? length (u_params u) then
                R (u_rels u) +++
                match u_ret u with Some r => eq_ (tyof p) r | None => R [NoVal (tyof p)] end +++
                mapi (fun i a => match nth_error (u_params u) i with Some w => flow a (k (S i)) w | None => o0 end) 0 args
              else bad
          | None => bad
          end
      | None =>
          match List.find (fun b => String.eqb (fst b) tp &&
                            match find_proto P (snd b) with
                            | Some pr => match assoc name (pr_consts pr) with Some _ => true | None => false end
                            | None => false end) (sbounds g) with
          | Some b =>
              match find_proto P (snd b) with
              | Some pr => match assoc name (pr_consts pr) with
                           | Some w => instance_ w p [2] (Some t) +++ eq_ (tyof p) (wr_ w p [2] (Some t))
                           | None => bad
                           end
              | None => bad
              end
          | None => bad
          end
      end
  | ECondName _ _ | ECondLet _ _ | EGuard _ _ => R [Node (tyof p)]
  | EContract _ =>
      (* 06.md §6.3.4: the failure payload is that of the enclosing result *)
      R [Node (tyof p)] +++ payload_ p (k 0) (Some (tyof p)) (Some (At p [4])) +++
      match sret g with
      | Some t => payload_ (7 :: p) t None (Some (At (7 :: p) [6])) +++ R [Eq (At p [4]) (At (7 :: p) [6])]
      | None => bad
      end
  | EElse _ name els =>
      R [Node (tyof p)] +++
      match name with Some x => R [Node (At p [4])] | None => o0 end +++
      payload_ p (k 0) (Some (tyof p)) (match name with Some _ => Some (At p [4]) | None => None end) +++
      flow els (k 1) (tyof p)
  | EField _ f =>
      let t := At p [91] in
      R [Node (tyof p); Node t] +++
      Q [thr_req (At p [90]) (k 0) t false; on (At p [92]) t (field_blocks P f p t (tyof p))]
  | EIdx _ i =>
      let t := At p [91] in
      R [Node (tyof p); Node t] +++
      Q [thr_req (At p [90]) (k 0) t false; Sq (At p [92]) t (ask1 t (PAnonGt i) (Gives [Eq (tyof p) (Sub t i)]) Refuses) None]
  | ECtor s targs fl =>
      match construction P s None targs p (sself g) with
      | Some b => R (Node (tyof p) :: c_rels b ++ [Eq (tyof p) (c_ty b)]) +++
                  mapi (fun i f => match assoc (fst f) (c_fields b) with
                                   | Some t => flow (snd f) (k i) t | None => bad end) 0 fl
      | None => bad
      end
  | EVariant s v targs fl =>
      match construction P s (Some v) targs p (sself g) with
      | Some b => R (Node (tyof p) :: c_rels b ++ [Eq (tyof p) (c_ty b)]) +++
                  mapi (fun i f => match assoc (fst f) (c_fields b) with
                                   | Some t => flow (snd f) (k i) t | None => bad end) 0 fl
      | None => bad
      end
  | EAnon l => form_ (tyof p) (FAnon (length l)) [] +++ mapi (fun i a => flow a (k i) (Sub (tyof p) i)) 0 l
  | EArr l =>
      form_ (tyof p) FArr [] +++ eq_ (Sub (tyof p) 1) (At p [1]) +++ form_ (At p [1]) (FLen (LNum (length l))) [] +++
      mapi (fun i a => flow a (k i) (Sub (tyof p) 0)) 0 l
  | ERep y n =>
      form_ (tyof p) FArr [] +++ eq_ (Sub (tyof p) 1) (At p [1]) +++ form_ (At p [1]) (FLen (LNum n)) [] +++
      flow y (k 0) (Sub (tyof p) 0)
  | ERepD y _ name =>
      form_ (tyof p) FArr [] +++ eq_ (Sub (tyof p) 1) (At p [1]) +++ form_ (At p [1]) (FLen name) [] +++
      flow y (k 0) (Sub (tyof p) 0) +++ form_ (At p [2]) uaddr [] +++ eq_ (k 1) (At p [2])
  | EUnwritten => R [Node (tyof p)]
  | ECarry _ _ => R [Eq (k 0) (k 1); Num (k 0)] +++ form_ (tyof p) (FAnon 2) [k 0; k 0]
  | EIf c bn a els =>
      match els with
      | None => condition_ p c bn None +++ void_to (At p [1]) p
      | Some (name, b) =>
          condition_ p c bn name +++ value_to a (k 1) p +++
          match name with Some x => o0 | None => o0 end +++ value_to b (k 2) p
      end
  | EMatch _ arms =>
      mapi (fun i arm =>
              match snd arm with
              | EGuard gd b =>
                  R [Node (At (i :: 3 :: p) [5])] +++
                  payload_ (i :: 3 :: p) (tyof (i :: 3 :: p)) (Some (At (i :: 3 :: p) [5])) None +++
                  value_to b (tyof (i :: 4 :: p)) p
              | b => value_to b (tyof (i :: 4 :: p)) p
              end) 0 arms
  | EBlock lbl l => if (if block_expresses lbl l then stops P l else jmp x) then o0 else void_to (At p [1]) p
  | ELoop _ c _ els =>
      match c with
      | Some c => condition_ p c None (match els with Some (n, _) => n | None => None end)
      | None => o0
      end +++
      match els with
      | Some (_, y) => value_to y (k 2) p
      | None => match c with Some _ => falls p | None => o0 end
      end
  | ERet y =>
      jump_ p +++
      match y with
      | Some y => match sret g with Some t => flow y (k 0) t | None => o0 end
      | None => match sret g with Some t => form_ (At p [1]) void_ [] +++ R [Fl (At p [1]) t] | None => o0 end
      end
  | EBreak l y =>
      jump_ p +++
      match find_target (sloops g) l with
      | Some t =>
          match y with
          | None => void_to (At p [1]) (fst t)
          | Some y => value_to y (k 0) (fst t)
          end
      | None => bad
      end
  | EContinue | ETrap => jump_ p
  | EExpress l y =>
      jump_ p +++
      match find_target (slabels g) l with
      | Some t => value_to y (k 0) (fst t)
      | None => bad
      end
  end.

(* ---- patterns: [v] is the matched value's type *)
Definition through (p : path) (r1 r2 : nat) (a : nm) : out * nm :=
  (R [Node (At p [r2])] +++ Q [thr_req (At p [r1]) a (At p [r2]) true], At p [r2]).
Definition idx_ (name t : nm) (l : list srel) : out := Q [Sq name t (ask1 t PIdx (Gives l) Refuses) None].
Definition local_p (p : path) (g : scope) (q : pattern) (v : nm) : out :=
  match q with
  | PWild => o0
  | PBind x => R [Node (tyof p); Eq (tyof p) v] +++ named_ x (tyof p)
  | PAt _ _ => R [Node (tyof p); Eq (tyof p) v]
  | POr a b =>
      R (Node (tyof p) :: Eq (tyof p) v ::
         flat_map (fun e => match assoc (fst e) (pbinds (1 :: p) b) with
                            | Some d => [Eq (bnode (snd e)) (bnode d)]
                            | None => []
                            end) (pbinds (0 :: p) a)) +++
      (if forallb (fun e => match assoc (fst e) (pbinds (1 :: p) b) with Some _ => true | None => false end)
                  (pbinds (0 :: p) a)
          && forallb (fun e => match assoc (fst e) (pbinds (0 :: p) a) with Some _ => true | None => false end)
                     (pbinds (1 :: p) b)
       then o0 else bad)
  | PWildV x => R [Node (tyof p)] +++ named_ x (tyof p) +++ Q [Sq (At p [90]) v (wild_tree (tyof p) p v) None]
  | PLit _ =>
      let a := through p 90 91 (tyof (0 :: p)) in let b := through p 92 93 v in
      fst a +++ fst b +++ eq_ (snd a) (snd b)
  | PRange _ _ =>
      let a := through p 90 91 v in let b := through p 92 93 v in
      fst a +++ eq_ (tyof (0 :: p)) (snd a) +++ fst b +++ eq_ (tyof (1 :: p)) (snd b)
  | PStr =>
      let a := through p 90 91 v in
      fst a +++ form_ (At p [2]) (FB (BInt 4)) [] +++ idx_ (At p [92]) (snd a) [Eq (Sub (snd a) 0) (At p [2])]
  | PStruct s fl =>
      match construction P s None None p (sself g) with
      | Some b => let a := through p 90 91 v in
                  R (c_rels b) +++ fst a +++ eq_ (c_ty b) (snd a) +++
                  mapi (fun _ f => match assoc (fst f) (c_fields b) with Some _ => o0 | None => bad end) 0 fl
      | None => bad
      end
  | PVariant s vn fl =>
      match construction P s (Some vn) None p (sself g) with
      | Some b => let a := through p 90 91 v in
                  R (c_rels b) +++ fst a +++ eq_ (c_ty b) (snd a) +++
                  mapi (fun _ f => match assoc (fst f) (c_fields b) with Some _ => o0 | None => bad end) 0 fl
      | None => bad
      end
  | PTuple l =>
      let hs := holes p (length l) in
      let a := through p 90 91 v in
      R (map Node hs) +++ form_ (At p [2]) (FAnon (length l)) hs +++ fst a +++ eq_ (snd a) (At p [2])
  | PSliceP _ =>
      let a := through p 90 91 v in
      R [Node (At p [2])] +++ fst a +++ idx_ (At p [92]) (snd a) [Eq (Sub (snd a) 0) (At p [2])]
  end.

(* ---- statements *)
Definition bind_ (p : path) (x : string) (a : option wty) (y : option expr) (self : option nm) : out :=
  R [Node (tyof p)] +++ named_ x (tyof p) +++
  match written_ann a with
  | Some t => instance_ t p [2] self +++ eq_ (tyof p) (wr_ t p [2] self)
  | None => opened (Bd (tyof p) true p x)
  end +++
  match y with
  | Some y => flow y (tyof (0 :: p)) (tyof p) +++ (if is_open a && negb (jmp y) then mark p else o0)
  | None => o0
  end.
Definition matched_ (p : path) (a : option wty) (y : expr) (self : option nm) : out :=
  R [Node (tyof p)] +++
  match a with
  | Some t => instance_ t p [2] self +++ eq_ (tyof p) (wr_ t p [2] self) +++ flow y (tyof (0 :: p)) (tyof p)
  | None => eq_ (tyof p) (tyof (0 :: p))
  end.
Definition local_s (p : path) (g : scope) (s : stmt) : out :=
  match s with
  | SLet x a y => bind_ p x a y (sself g) +++ match written_ann a with Some t => lengths_ g p t | None => o0 end
  | SStatic x a y => bind_ p x a (Some y) (sself g) +++ match written_ann a with Some t => lengths_ g p t | None => o0 end
  | SPat _ a y => matched_ p a y (sself g) +++ match a with Some t => lengths_ g p t | None => o0 end
  | SLetElse _ a y name els =>
      matched_ p a y (sself g) +++ match a with Some t => lengths_ g p t | None => o0 end +++
      match name with
      | Some _ => R [Node (At p [1]); Eq (At p [1]) (tyof p)]
      | None => o0
      end
  | SExpr _ => o0
  end.

Definition local (c : site) : out :=
  match c with
  | XE p g x o => local_e p g x o
  | XP p g q v => local_p p g q v
  | XS p g s => local_s p g s
  end.
End Local.
