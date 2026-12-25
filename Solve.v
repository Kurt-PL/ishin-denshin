(* M.3.5 determination and M.3.6 constraints. *)
From M3 Require Export Rules Common.

Definition nodes (u : unit_) : list nat := seq 0 (nn u).
Definition isrep (s : state) (a : nat) : bool := rep s a =? a.
Definition reps (u : unit_) (s : state) : list nat := filter (isrep s) (nodes u).
Definition mem (a : nat) (l : list nat) : bool := existsb (Nat.eqb a) l.

(* the flows between two classes, by least members *)
Definition flows (u : unit_) (s : state) : list (nat * nat) :=
  flat_map (fun r => match r with
                     | Rfl a b => if same s a b then [] else [(rep s a, rep s b)]
                     | _ => [] end) (rels u s).
Definition sources (F : list (nat * nat)) (a : nat) : list nat :=
  map fst (filter (fun p => snd p =? a) F).

(* M.3.5.1 *)
Definition cnd_step (u : unit_) (s : state) (F : list (nat * nat)) (c : list nat) : list nat :=
  filter (fun a => negb (det s a) && negb (litn u s a)
                   && existsb (fun b => det s b || mem b c) (sources F a)) (reps u s).
Definition cnd (u : unit_) (s : state) (F : list (nat * nat)) : list nat :=
  Nat.iter (S (length (reps u s))) (cnd_step u s F) [].
(* M.3.5.2: a waits iff a is in cnd and is the subject of a requirement not in F; wt is the least set with
   (a waits => a in wt) and (a in wt, fl(b, a), b in cnd => b in wt).  rdy are those of cnd to which only
   determined types flow.  take is rdy, else wt, else cnd. *)
Definition unfired (s : state) (q : req) : bool := negb (yesb s (rid q)) && negb (nob s (rid q)).
Definition waited (u : unit_) (s : state) : list nat := map (fun q => rep s (subj q)) (filter (unfired s) (reqs u)).
Definition wt_step (u : unit_) (s : state) (F : list (nat * nat)) (c w : list nat) : list nat :=
  filter (fun b => mem b (waited u s) || existsb (fun p => (fst p =? b) && mem (snd p) w) F) c.
Definition wt (u : unit_) (s : state) (F : list (nat * nat)) (c : list nat) : list nat :=
  Nat.iter (S (length (reps u s))) (wt_step u s F c) [].
Definition taken (u : unit_) (s : state) (F : list (nat * nat)) : list nat :=
  let c := cnd u s F in
  match filter (fun a => forallb (det s) (sources F a)) c with
  | [] => match wt u s F c with [] => c | w => w end
  | r => r
  end.

(* what the state knows of the referent of a reference *)
Definition status (u : unit_) (s : state) (a0 : option nat) : rho :=
  match a0 with
  | None => RUnk
  | Some r =>
      match formT s r with
      | None => RUnk
      | Some FArr =>
          RArr (match ckid u s r 1 with
                | Some l => match formT s l with Some (FLen v) => Lval v | _ => Lclass (rep s l) end
                | None => Lclass (nn u)
                end)
      | Some (FDyn p n) => RProto p n
      | Some _ => ROther
      end
  end.

Definition descof (u : unit_) (s : state) (b : nat) : list desc :=
  match formT s b with
  | Some (FRef t m k) =>
      let r := status u s (ckid u s b 0) in
      [Desc t m k (match k with One => r | Slc => if is_proto r then r else RUnk end)]
  | _ => []
  end.

Definition sigma := list (nat * option desc).
Definition look (x : sigma) (a : nat) : list desc :=
  match List.find (fun p => fst p =? a) x with Some (_, Some d) => [d] | _ => [] end.

(* M.3.5.2 *)
Definition members (u : unit_) (s : state) (F : list (nat * nat)) (x : sigma) (a : nat) : list desc :=
  flat_map (fun b => descof u s b ++ look x b) (sources F a).
Fixpoint sol_step (u : unit_) (s : state) (F : list (nat * nat)) (x : sigma) (c : list nat) : option sigma :=
  match c with
  | [] => Some []
  | a :: r =>
      match sol_step u s F x r with
      | None => None
      | Some y =>
          match J (members u s F x a) with
          | JUndef => None
          | JEmpty => Some ((a, None) :: y)
          | JOk d => Some ((a, Some d) :: y)
          end
      end
  end.
Definition sigma_eqb : sigma -> sigma -> bool :=
  list_eqb (fun p q => (fst p =? fst q) && opt_eqb desc_eqb (snd p) (snd q)).
Fixpoint sol_iter (n : nat) (u : unit_) (s : state) (F : list (nat * nat)) (c : list nat) (x : sigma) : res sigma :=
  match n with
  | 0 => NoFuel
  | S m =>
      match sol_step u s F x c with
      | None => Rej
      | Some y => if sigma_eqb x y then Done x else sol_iter m u s F c y
      end
  end.
Definition bot (c : list nat) : sigma := map (fun a => (a, None)) c.
Definition sol (u : unit_) (s : state) : res sigma :=
  let F := flows u s in
  let c := taken u s F in
  sol_iter (8 * length c + 2) u s F c (bot c).

Definition sol_upds (u : unit_) (s : state) (x : sigma) : list upd :=
  flat_map (fun p => match snd p with
     | Some d =>
         UForm (fst p) (FRef (dt d) (dm d) (dk d)) ::
         match dr d with
         | RProto q n => match kid u (fst p) 0 with Some a0 => [UForm a0 (FDyn q n)] | None =>
                           match ckid u s (fst p) 0 with Some a0 => [UForm a0 (FDyn q n)] | None => [UBad] end end
         | _ => []
         end
     | None => []
     end) x.

Definition then_cl (u : unit_) (us : list upd) (s : state) : res state :=
  bind (step_with u us s) (cl u).

Definition I2 (u : unit_) (s : state) : res state :=
  bind (sol u s) (fun x => then_cl u (sol_upds u s x) s).

(* M.3.5.4 *)
Definition I3_upds (u : unit_) (s : state) : list upd :=
  flat_map (fun r => match r with
     | Rfl a b => if negb (det s a) || negb (det s b) then [UMerge a b] else []
     | _ => [] end) (rels u s).
Definition I3 u s := then_cl u (I3_upds u s) s.

(* M.3.5.5 *)
Definition I4_upds (u : unit_) (s : state) : list upd :=
  flat_map (fun q => match nocase q with
     | Some _ => if unfired s q && negb (det s (subj q)) then [UNo (rid q)] else []
     | None => [] end) (reqs u).
Definition I4 u s := then_cl u (I4_upds u s) s.

(* M.3.5.7, 05.md §5.12 item 6.  A default is one that an integer literal gives ([None]; it is [saddr], 03.md
   §3.5) or one that something else gives, [saddr] by name among them: the latter are the strong defaults of a class,
   and every one of them goes before the former. *)
Definition saddr : base := BInt 8.
Definition defaults (u : unit_) (s : state) (a : nat) : list (option base) :=
  flat_map (fun r => match r with Rdef b t => if same s a b then [t] else [] | _ => [] end) (rels u s).
Definition strong (l : list (option base)) : list base :=
  flat_map (fun x => match x with Some t => [t] | None => [] end) l.
Definition nonempty {A} (l : list A) : bool := match l with [] => false | _ => true end.
(* M.3.5.6, 05.md §5.12 item 5: a method invocation that waits.  The blocks that offer the method are the cases of
   its requirement; what a block asks of the receiver is the head of the type it is on. *)
(* the cases that the procedure of §9.2.1 reaches: of a test not yet decided upon a determined type, the case that
   looks at the blocks on that type *)
Fixpoint pending (u : unit_) (s : state) (t : tree) : list block_ :=
  match t with
  | Pick l => l
  | Ask lit c y n =>
      match conj3 (map (atom u s lit) c) with
      | Some true => pending u s y
      | Some false => pending u s n
      | None => match c with (a, _) :: _ => if det s a then pending u s y else [] | [] => [] end
      end
  | _ => []
  end.
(* a type parameter or a protocol type: searched by its bounds, not by blocks *)
Definition searched (s : state) (a : nat) : bool :=
  match formT s a with Some (FParam _) | Some (FDyn _ _) | None => true | _ => false end.
Definition root_of (b : block_) : option nat := match snd (fst b) with c :: _ => Some (fst c) | [] => None end.
(* the class of a is that of a literal that no [g] can be: a floating literal no integer, and so on *)
Definition litbad (u : unit_) (s : state) (a : nat) (g : form) : bool :=
  existsb (fun r => match r with Rlit x flt => same s a x && negb (numok flt g) | _ => false end) (text u).
(* the determined type can be made one with no type that the block is on *)
Definition refuted (u : unit_) (s : state) (b : block_) : bool :=
  existsb (fun c => match atom u s true c with
                    | Some false => true
                    | _ => match snd c with PForm g => negb (det s (fst c)) && litbad u s (fst c) g | _ => false end
                    end) (snd (fst b)).
Definition invoked (b : block_) : bool := existsb (fun c => match snd c with PInv => true | _ => false end) (snd (fst b)).
Definition left_ (u : unit_) (s : state) (q : req) : list block_ :=
  filter (fun b => invoked b && match root_of b with
                                | Some a => negb (searched s a) && negb (refuted u s b) | None => false end)
         (pending u s (body q)).
(* the head of a block: the forms it states, and the pairs of components at which one parameter stands *)
Definition head_forms (b : block_) : list (nat * form) :=
  flat_map (fun c => match snd c with PForm f => [(fst c, f)] | _ => [] end) (snd (fst b)).
Definition slots (b : block_) : list (nat * nat) :=
  flat_map (fun c => match snd c with PSlot i => [(i, fst c)] | _ => [] end) (snd (fst b)).
Fixpoint paired (seen l : list (nat * nat)) : list (nat * nat) :=
  match l with
  | [] => []
  | x :: r => match List.find (fun y => fst y =? fst x) seen with
              | Some y => (snd y, snd x) :: paired seen r
              | None => paired (x :: seen) r
              end
  end.
Definition head_sames (b : block_) : list (nat * nat) := paired [] (slots b).
Definition bounded (b : block_) : bool :=
  existsb (fun c => match snd c with PHead h => nonempty (h_bounds h) | _ => false end) (snd (fst b)).
Definition nf_eqb (x y : nat * form) : bool := (fst x =? fst y) && form_eqb (snd x) (snd y).
Definition nn_eqb (x y : nat * nat) : bool := (fst x =? fst y) && (snd x =? snd y).
(* every type that block c is on, block i is on *)
Definition includes (i c : block_) : bool :=
  negb (bounded i)
  && forallb (fun x => existsb (nf_eqb x) (head_forms c)) (head_forms i)
  && forallb (fun x => existsb (nn_eqb x) (head_sames c)) (head_sames i).
(* an inherent block hides the protocol blocks on types it includes *)
Definition offering (u : unit_) (s : state) (q : req) : list block_ :=
  let l := left_ u s q in
  filter (fun c => fst (fst c) || negb (existsb (fun i => fst (fst i) && includes i c) l)) l.
Definition one_type (b c : block_) : bool :=
  list_eqb nf_eqb (head_forms b) (head_forms c) && list_eqb nn_eqb (head_sames b) (head_sames c).
Definition make_one (b : block_) : list upd :=
  map (fun x => UForm (fst x) (snd x)) (head_forms b) ++ map (fun x => UMerge (fst x) (snd x)) (head_sames b).
Definition IW_of (u : unit_) (s : state) (q : req) : list upd :=
  if unfired s q then
    match offering u s q with
    | b :: r => if forallb (one_type b) r then make_one b else []
    | [] => []
    end
  else [].
Definition IW_upds (u : unit_) (s : state) : list upd := flat_map (IW_of u s) (reqs u).
Definition IW u s := then_cl u (IW_upds u s) s.
(* the types to which blocks on several types offer the method: no component of one takes a default *)
Definition contested_of (u : unit_) (s : state) (q : req) : list nat :=
  if unfired s q then
    match offering u s q with
    | b :: r => if forallb (one_type b) r then [] else match root_of b with Some a => [a] | None => [] end
    | [] => []
    end
  else [].
Definition contested (u : unit_) (s : state) : list nat := flat_map (contested_of u s) (reqs u).

(* the item reads of a unit only what a requirement's tests answer and the components of its nodes *)
Section Reads.
Variables (u v : unit_) (s : state).
Hypothesis A : forall lit c, atom v s lit c = atom u s lit c.
Hypothesis L : forall a g, litbad v s a g = litbad u s a g.
Lemma pending_reads t : pending v s t = pending u s t.
Proof.
  induction t as [l| |lit c y IHy n IHn|bl]; try reflexivity. cbn [pending].
  rewrite (map_ext (atom v s lit) (atom u s lit) (A lit)), IHy, IHn. reflexivity.
Qed.
Lemma refuted_reads b : refuted v s b = refuted u s b.
Proof.
  unfold refuted. induction (snd (fst b)) as [|c l IH]; cbn [existsb]; auto. rewrite A, IH.
  destruct (atom u s true c) as [[]|]; auto; destruct (snd c); auto; rewrite L; reflexivity.
Qed.
Lemma offering_reads q : offering v s q = offering u s q.
Proof.
  unfold offering. assert (X : left_ v s q = left_ u s q).
  { unfold left_. rewrite pending_reads. apply filter_ext. intros b. rewrite refuted_reads. reflexivity. }
  rewrite X. reflexivity.
Qed.
Lemma IW_of_reads q : IW_of v s q = IW_of u s q.
Proof. unfold IW_of. rewrite offering_reads. reflexivity. Qed.
Lemma contested_reads q : contested_of v s q = contested_of u s q.
Proof. unfold contested_of. rewrite offering_reads. reflexivity. Qed.
End Reads.

(* M.3.5.7: no default for the type of a const, a static, or an implanted constant, nor within it.  [inside]:
   the classes of [items] and of what is a component of one of them. *)
Definition in_step (u : unit_) (s : state) (w : list nat) : list nat :=
  filter (fun b => existsb (fun e => (rep s (snd e) =? b) && mem (rep s (fst (fst e))) w) (kids u)) (reps u s).
(* layer by layer, from the classes of [items], until a layer is empty *)
Fixpoint spread (n : nat) (u : unit_) (s : state) (w : list nat) : list nat :=
  match n, w with
  | S m, _ :: _ => w ++ spread m u s (in_step u s w)
  | _, _ => []
  end.
Definition inside (u : unit_) (s : state) : list nat :=
  let it := map (rep s) (items u) in
  let ct := map (rep s) (contested u s) in   (* once, not for each class *)
  spread (S (length (reps u s))) u s (filter (fun b => mem b it || mem b ct) (reps u s)).
(* what a class of [U] is given: its strong default, or else that of an integer literal *)
Definition given (u : unit_) (s : state) (a : nat) : list base :=
  match strong (defaults u s a) with
  | [] => if nonempty (defaults u s a) then [saddr] else []
  | l => l
  end.
Definition I5_upds (u : unit_) (s : state) : list upd :=
  let ins := inside u s in
  let H := filter (fun a => negb (det s a) && nonempty (defaults u s a) && negb (mem a ins)) (reps u s) in
  let waited := map (fun q => rep s (subj q)) (filter (unfired s) (reqs u)) in
  let P := filter (fun a => mem a waited) H in
  let P := if nonempty P then P else H in
  let U := filter (fun a => nonempty (strong (defaults u s a))) P in
  let U := if nonempty U then U else P in
  flat_map (fun a =>
    match given u s a with
    | t :: r => if forallb (base_eqb t) r then [UForm a (FB t)] else [UBad]
    | [] => []
    end) U.
Definition I5 u s := then_cl u (I5_upds u s) s.

(* M.3.5.8 *)
Definition I6_upds (u : unit_) (s : state) : list upd :=
  flat_map (fun r => match r with Rnone a => if det s a then [] else [UForm a void_] | _ => [] end) (rels u s).
Definition I6 u s := then_cl u (I6_upds u s) s.

(* M.3.5.9 *)
Definition orelse (u : unit_) (s : state) (r : res state) (k : res state) : res state :=
  bind r (fun t => if state_eqb s t then k else Done t).
Definition next (u : unit_) (s : state) : res state :=
  orelse u s (I2 u s) (orelse u s (I3 u s) (orelse u s (I4 u s) (orelse u s (IW u s) (orelse u s (I5 u s) (I6 u s))))).

Definition start (u : unit_) : state := init (nn u) (nq u).
Definition solve (u : unit_) : res state :=
  if ubad u then Rej else
  bind (cl u (start u)) (iter (fuel u) (next u)).

(* M.3.6 *)
Fixpoint ground (d : nat) (u : unit_) (s : state) (a : nat) : bool :=
  match d with
  | 0 => false
  | S e =>
      match formT s a with
      | None => false
      | Some f => forallb (fun i => match ckid u s a i with Some b => ground e u s b | None => false end)
                          (seq 0 (arity f))
      end
  end.

Fixpoint same_ty (d : nat) (u : unit_) (s : state) (a b : nat) : bool :=
  same s a b ||
  match d with
  | 0 => false
  | S e =>
      match formT s a, formT s b with
      | Some f, Some g =>
          form_eqb f g &&
          forallb (fun i => match ckid u s a i, ckid u s b i with
                            | Some x, Some y => same_ty e u s x y | _, _ => false end) (seq 0 (arity f))
      | _, _ => false
      end
  end.

Definition tribe_decays (s t : tribe) : bool :=
  match s, t with Excl, _ => true | Shared, Shared | Shared, Unm | Unm, Unm => true | _, _ => false end.
(* §8.2: a modifier conversion that requires no airside adds atomic or volatile, or drops mut *)
Definition mods_decay (s t : mods) : bool :=
  implb (m_atomic s) (m_atomic t) && implb (m_vol s) (m_vol t) && implb (m_mut t) (m_mut s).

(* assignability between the types of two nodes (§6.8, as far as the model has it) *)
Definition assignable (u : unit_) (s : state) (a b : nat) : bool :=
  same s a b ||
  match formT s a, formT s b, ckid u s a 0, ckid u s b 0 with
  | Some (FRef t m k), Some (FRef t' m' k'), Some a0, Some b0 =>
      tribe_decays t t' && mods_decay m m' &&
      match k' with
      | Slc =>
          match k with
          | Slc => same_ty (S (nn u)) u s a0 b0
          | One => match formT s a0, ckid u s a0 0 with
                   | Some FArr, Some e => same_ty (S (nn u)) u s e b0
                   | _, _ => false
                   end
          end
      | One =>
          match k with
          | Slc => false
          | One => same_ty (S (nn u)) u s a0 b0 ||
                   match formT s a0, formT s b0 with
                   | Some f, Some (FDyn p _) =>   (* an unmanaged reference does not decay to dyn *)
                       negb (is_unm t) && negb (is_dyn (Some f)) && implements u s a0 p
                   | _, _ => false
                   end
          end
      end
  | _, _, _, _ => false
  end.

Fixpoint noparam (d : nat) (u : unit_) (s : state) (a : nat) : bool :=
  match d with
  | 0 => false
  | S e =>
      match formT s a with
      | Some (FParam _) => false
      | Some f => forallb (fun i => match ckid u s a i with Some b => noparam e u s b | None => true end)
                          (seq 0 (arity f))
      | None => true
      end
  end.

(* neither a protocol type nor the referent type of a slice reference *)
Definition sized (u : unit_) (s : state) (a : nat) : bool :=
  match formT s a with
  | Some (FDyn _ _) => false
  | Some FArr => match ckid u s a 1 with
                 | Some l => match formT s l with Some (FLen v) => negb (lenv_eqb v carried) | _ => true end
                 | None => true
                 end
  | _ => true
  end.

Definition check_rel (u : unit_) (s : state) (r : rel) : bool :=
  match r with
  | Rnode a => ground (S (nn u)) u s a
  | Rfl a b => assignable u s a b
  | Rchk a CInt => match formT s a with Some (FParam _) | Some (FB (BInt _)) => true | _ => false end
  | Rchk a (CBound p) => implements u s a p
  | Rchk a CSized => sized u s a
  | Rhas _ (FLen LOpen) => false
  | Rchk a CContract => match formT s a with Some (FParam _) => true | Some f => implements u s a "#contract" | None => false end
  | Rchk a (CRef t m) => match formT s a with
                         | Some (FRef t' m' _) => tribe_decays t' t && mods_decay m' m
                         | _ => true
                         end
  | Rnum a => match formT s a with Some (FParam _) | Some (FB (BInt _)) | Some (FB (BFlt _)) => true | _ => false end
  | _ => true
  end.
Definition check (u : unit_) (s : state) : bool :=
  forallb (fun q => yesb s (rid q) || nob s (rid q)) (reqs u)
  && forallb (check_rel u s) (rels u s)
  && forallb (noparam (S (nn u)) u s) (items u).

(* the verdict: the solution where the unit is accepted *)
Definition infer (u : unit_) : res state :=
  bind (solve u) (fun s => if check u s then Done s else Rej).

(* the type at a node, as a tree *)
Inductive ty := Ty (f : form) (l : list ty) | TU.
Fixpoint typ (d : nat) (u : unit_) (s : state) (a : nat) : ty :=
  match d with
  | 0 => TU
  | S e =>
      match formT s a with
      | None => TU
      | Some f => Ty f (map (fun i => match ckid u s a i with Some b => typ e u s b | None => TU end)
                           (seq 0 (arity f)))
      end
  end.
Definition types (u : unit_) : res (list (string * ty)) :=
  bind (infer u) (fun s => Done (map (fun p => (fst p, typ (S (nn u)) u s (snd p))) (binds u))).
