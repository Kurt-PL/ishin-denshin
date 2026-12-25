(* M.3.1.2 forms, M.3.2 relations and requirements, as data. *)
From Stdlib Require Export String.
From Stdlib Require Export List Arith Bool Lia.
Export ListNotations.

Inductive tribe := Shared | Excl | Unm.                       (* & $ % *)
Record mods := Mods { m_mut : bool; m_atomic : bool; m_vol : bool }.
Inductive kind := One | Slc.
Inductive base := BInt (n : nat) | BFlt (n : nat) | BVoid.
(* [LOpen]: a dependence argument in which a generic parameter occurs free and that is no name of a dependence
   parameter (04.md §4.10): no programme has one *)
Inductive lenv := LNum (n : nat) | LName (s : string) | LOpen.
Inductive form :=
| FB (b : base) | FParam (p : string) | FDyn (p : string) (n : nat)
| FRef (t : tribe) (m : mods) (k : kind) | FArr | FAnon (n : nat)
| FFn (n : nat) (items : string)   (* [items]: what §5.10 compares, the types apart, as the programme states it *)
| FApp (s : string) (n : nat) | FLen (l : lenv).

Definition arity (f : form) : nat :=
  match f with
  | FRef _ _ _ => 1 | FArr => 2 | FAnon n => n | FFn n _ => S n | FApp _ n => n | FDyn _ n => n
  | _ => 0
  end.

Definition tribe_eqb (a b : tribe) : bool :=
  match a, b with Shared, Shared | Excl, Excl | Unm, Unm => true | _, _ => false end.
Definition mods_eqb (a b : mods) : bool :=
  Bool.eqb (m_mut a) (m_mut b) && Bool.eqb (m_atomic a) (m_atomic b) && Bool.eqb (m_vol a) (m_vol b).
Definition kind_eqb (a b : kind) : bool :=
  match a, b with One, One | Slc, Slc => true | _, _ => false end.
Definition base_eqb (a b : base) : bool :=
  match a, b with
  | BInt n, BInt m | BFlt n, BFlt m => n =? m | BVoid, BVoid => true | _, _ => false
  end.
Definition lenv_eqb (a b : lenv) : bool :=
  match a, b with LNum n, LNum m => n =? m | LName s, LName t => String.eqb s t | LOpen, LOpen => true | _, _ => false end.
Definition form_eqb (a b : form) : bool :=
  match a, b with
  | FB x, FB y => base_eqb x y
  | FParam p, FParam q => String.eqb p q
  | FDyn p n, FDyn q m => String.eqb p q && (n =? m)
  | FRef t m k, FRef t' m' k' => tribe_eqb t t' && mods_eqb m m' && kind_eqb k k'
  | FArr, FArr => true
  | FAnon n, FAnon m => n =? m
  | FFn n x, FFn m y => (n =? m) && String.eqb x y
  | FApp s n, FApp t m => String.eqb s t && (n =? m)
  | FLen x, FLen y => lenv_eqb x y
  | _, _ => false
  end.

Lemma tribe_eqb_eq a b : tribe_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; congruence. Qed.
Lemma mods_eqb_eq a b : mods_eqb a b = true <-> a = b.
Proof.
  destruct a as [x y z], b as [x' y' z']; unfold mods_eqb; simpl.
  rewrite !andb_true_iff, !eqb_true_iff. split; [intros [[] ]; congruence | intros H; inversion H; auto].
Qed.
Lemma kind_eqb_eq a b : kind_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; congruence. Qed.
Lemma base_eqb_eq a b : base_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; rewrite ?Nat.eqb_eq; split; congruence. Qed.
Lemma lenv_eqb_eq a b : lenv_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; rewrite ?Nat.eqb_eq, ?String.eqb_eq; split; congruence. Qed.
Lemma form_eqb_eq a b : form_eqb a b = true <-> a = b.
Proof.
  destruct a, b; simpl;
    rewrite ?andb_true_iff, ?tribe_eqb_eq, ?mods_eqb_eq, ?kind_eqb_eq, ?base_eqb_eq,
      ?lenv_eqb_eq, ?Nat.eqb_eq, ?String.eqb_eq;
    split; try congruence; intros H; try (inversion H; auto; fail);
    repeat match goal with H : _ /\ _ |- _ => destruct H end; congruence.
Qed.

(* the carried length (M.3.1.2): component 1 of the referent type of a slice reference, a dependence argument that no
   source text writes *)
Definition carried : lenv := LName "[]".

(* the head of an implantation: the forms that a type has at the component paths of the head's written type, the
   pairs of paths at which one parameter stands, and the protocols that the bounds ask at the path of a parameter *)
Definition ihead := list (list nat * form).
Record ient := Ient { h_shape : ihead; h_same : list (list nat * list nat); h_bounds : list (list nat * string) }.

(* what a constraint of clause 6 or 7 asks of a form: an integer (06.md §6.5, §6.6), a contract (07.md §7.2.2),
   or, of a receiver that is a reference, that a reference of this tribe and these modifiers can be made of it
   (06.md §6.3.6) *)
Inductive chk := CInt | CContract | CRef (t : tribe) (m : mods)
| CBound (p : string)
| CSized.              (* a generic parameter that a source unit declares resolves to no protocol type and to no
                          referent type of a slice reference (09.md) *)   (* the type satisfies a bound upon the parameter that resolves to it (04.md §4.10) *)

(* The relations of M.3.2.1.  [Rnode a]: a is a node of the text (M.3.6.2);
   [Rnum a]: a is an arithmetic operand; [Rcast a]: a is the operand of a cast to a reference type. *)
Inductive rel :=
| Req (a b : nat) | Rhas (a : nat) (f : form) | Rfl (a b : nat) | Rlit (a : nat) (flt : bool)
| Rdef (a : nat) (t : option base) | Rnone (a : nat) | Rcast (a : nat) | Rnum (a : nat) | Rnode (a : nat)
| Rwr (a : nat)     (* a is the node of a written type *)
| Rbr (a : nat)     (* a is the node of a construct that values flow to (§5.12) *)
| Rchk (a : nat) (c : chk).   (* a constraint of clause 6 or 7 on the form of a *)

(* What a requirement asks of the form of a node. *)
Inductive pat :=
| PHead (h : ient) | PFn (n : nat)
| PInv               (* marks a case of a method invocation *)
| PSlot (i : nat)    (* marks the component at which the parameter i of the block stands *)
| PForm (f : form) | PApp (s : string) | PDynN (p : string) | PAny | PRefOne | PRef | PRefUnm | PIdx | PAnonGt (i : nat).

Definition pmatch (p : pat) (f : form) : bool :=
  match p, f with
  | PForm g, _ => form_eqb g f
  | PApp s, FApp t _ => String.eqb s t
  | PAny, _ => true
  | PDynN p, FDyn q _ => String.eqb p q
  | PRefOne, FRef _ _ One => true
  | PRef, FRef _ _ _ => true
  | PRefUnm, FRef Unm _ _ => true
  | PIdx, FArr => true
  | PIdx, FRef _ _ Slc => true
  | PAnonGt i, FAnon n => i <? n
  | PFn n, FFn m _ => n =? m
  | PInv, _ => true
  | PSlot _, _ => true
  | _, _ => false
  end.

(* numeric forms: those a literal's class may have *)
Definition numok (flt : bool) (f : form) : bool :=
  match f with
  | FB (BInt _) => negb flt | FB (BFlt _) => true | FParam _ => true | _ => false
  end.

(* a pattern that no numeric form matches *)
Definition litsafe (p : pat) : bool :=
  match p with
  | PForm g => negb (numok false g || numok true g)
  | PAny => false
  | PHead _ => false
  | PInv => false
  | PSlot _ => false
  | _ => true
  end.

(* What a requirement adds: a decision tree over forms.  [Ask lit conj yes no] waits until the
   conjunction is decided (Kleene: false as soon as one atom is false).  With [lit], an undetermined
   node whose class is a literal answers "no" (ready <-> det(a) \/ lit(a)). *)
Inductive tree :=
| Leaf (l : list rel)
| Fail
| Ask (lit : bool) (conj : list (nat * pat)) (yes no : tree)
(* the blocks that offer a name: (inherent, what it asks, what it gives).  Waits until every block is
   decided; exactly one that agrees, an inherent one preferred, gives the relations. *)
| Pick (l : list (bool * list (nat * pat) * option (list rel))).

Definition block_ := (bool * list (nat * pat) * option (list rel))%type.
(* the one chosen among those that agree *)
Definition one_of (l : list block_) : option block_ :=
  let inh := filter (fun b => fst (fst b)) l in
  match (match inh with [] => l | _ => inh end) with [b] => Some b | _ => None end.
Definition gives (l : list block_) : option (list rel) :=
  match one_of l with Some b => snd b | None => None end.

Record req := Rq { rid : nat; subj : nat; body : tree; nocase : option (list rel) }.

(* A translation unit: nn nodes, the components n.i, the relations of the text, the requirements. *)
Record unit_ := Unit {
  nn : nat;
  kids : list (nat * nat * nat);          (* (n, i, n.i) *)
  text : list rel;
  reqs : list req;
  impls : list (ient * string);           (* implantations of protocols: the head, and the protocol *)
  items : list nat;                        (* const, static, implanted constants without written type *)
  binds : list (string * nat);
  ubad : bool                              (* the translation itself rejects *)
}.
