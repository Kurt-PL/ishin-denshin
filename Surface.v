(* Forms that the clauses define by another form: they are expanded into the syntax of [Lang.v] before anything
   is read off a programme. *)
From M3 Require Export Lang.
From Stdlib Require Import List String Bool.
Import ListNotations.

(* 04.md §4.9: at every use a type alias is replaced by its aliased type, with the generic arguments supplied there
   substituted for its parameters *)
Record alias := Alias { al_name : string; al_gen : list string; al_type : wty }.

Fixpoint assoc_ty (s : string) (m : list (string * wty)) : option wty :=
  match m with [] => None | (k, v) :: r => if String.eqb k s then Some v else assoc_ty s r end.
Fixpoint subst (m : list (string * wty)) (t : wty) : wty :=
  match t with
  | TVar p => match assoc_ty p m with Some x => x | None => t end
  | TDep p => match assoc_ty p m with Some x => x | None => t end
  | TRef tr md x => TRef tr md (subst m x)
  | TSlice tr md x => TSlice tr md (subst m x)
  | TArr x l => TArr (subst m x) (subst m l)
  | TAnon l => TAnon (map (subst m) l)
  | TDyn p l => TDyn p (map (subst m) l)
  | TFnP x l r => TFnP x (map (subst m) l) (subst m r)
  | TApp s l => TApp s (map (subst m) l)
  | _ => t
  end.
Definition find_alias (al : list alias) (s : string) := find (fun a => String.eqb (al_name a) s) al.
(* [n] counts only how many aliases are unfolded one within another; the type itself is walked by its structure *)
Fixpoint expand (n : nat) (al : list alias) : wty -> wty :=
  fix go (t : wty) : wty :=
    match t with
    | TApp s l =>
        let l' := map go l in
        match find_alias al s with
        | Some a =>
            (* omitted arguments stay to be determined *)
            let args := match l' with [] => map (fun _ => TQ) (al_gen a) | _ => l' end in
            match n with 0 => TApp s l' | S d => expand d al (subst (combine (al_gen a) args) (al_type a)) end
        | None => TApp s l'
        end
    | TRef tr md x => TRef tr md (go x)
    | TSlice tr md x => TSlice tr md (go x)
    | TArr x l => TArr (go x) (go l)
    | TAnon l => TAnon (map go l)
    | TDyn p l => TDyn p (map go l)
    | TFnP x l r => TFnP x (map go l) (go r)
    | _ => t
    end.
(* the names that stand in a type *)
Fixpoint uses_of (t : wty) : list string :=
  match t with
  | TRef _ _ x | TSlice _ _ x => uses_of x
  | TArr x l => uses_of x ++ uses_of l
  | TAnon l | TDyn _ l => flat_map uses_of l
  | TFnP _ l r => flat_map uses_of l ++ uses_of r
  | TApp s l => s :: flat_map uses_of l
  | _ => []
  end.
(* the aliases whose expansion ends within [n] unfoldings *)
Fixpoint resolved (n : nat) (al : list alias) : list string :=
  match n with
  | 0 => []
  | S k =>
      filter (fun s => match find_alias al s with
                       | Some a => forallb (fun u => match find_alias al u with
                                                     | Some _ => existsb (String.eqb u) (resolved k al)
                                                     | None => true end) (uses_of (al_type a))
                       | None => false
                       end) (map al_name al)
  end.
(* no alias unfolds into itself: else it has no expansion (04.md §4.9) *)
Definition acyclic (al : list alias) : bool :=
  forallb (fun a => existsb (String.eqb (al_name a)) (resolved (List.length al) al)) al.

Section Programme.
Variable al : list alias.
Definition xt (t : wty) : wty := expand (List.length al) al t.
Definition xo (t : option wty) : option wty := option_map xt t.
Definition xl (t : option (list wty)) : option (list wty) := option_map (map xt) t.

Fixpoint xe (x : expr) : expr :=
  let es := map xe in
  let oe := fun o => match o with Some y => Some (xe y) | None => None end in
  let fl := map (fun f => (fst f, xe (snd f))) in
  match x with
  | EInt _ | EFlt _ | ECellbits | EStr _ | EChr | EBool | EName _ | EUnwritten | EContinue | ETrap => x
  | EOperand c e => EOperand c (xe e)
  | EInst f t => EInst f (map xt t)
  | ETyped t => ETyped (xt t)
  | ERef t m e => ERef t m (xe e)
  | EDeref e => EDeref (xe e)
  | ENeg e => ENeg (xe e)
  | ENot e => ENot (xe e)
  | ELogic a b => ELogic (xe a) (xe b)
  | EAdd a b => EAdd (xe a) (xe b)
  | ECmp a b => ECmp (xe a) (xe b)
  | EArith a b => EArith (xe a) (xe b)
  | ECas a b c => ECas (xe a) (xe b) (xe c)
  | EAssign a b => EAssign (xe a) (xe b)
  | ECompoundAdd a b => ECompoundAdd (xe a) (xe b)
  | ECompound a b => ECompound (xe a) (xe b)
  | ECast e t => ECast (xe e) (xt t)
  | ECall f t l => ECall f (xl t) (es l)
  | ECallV f l => ECallV (xe f) (es l)
  | EMcall r m t l => EMcall (xe r) m (xl t) (es l)
  | EAssoc h f t l => EAssoc (xt h) f (xl t) (es l)
  | EContract e => EContract (xe e)
  | EElse a n b => EElse (xe a) n (xe b)
  | EField e f => EField (xe e) f
  | EIdx e i => EIdx (xe e) i
  | ECtor s t f => ECtor s (xl t) (fl f)
  | EVariant s v t f => EVariant s v (xl t) (fl f)
  | EAnon l => EAnon (es l)
  | EArr l => EArr (es l)
  | ERep e n => ERep (xe e) n
  | ECarry a b => ECarry (xe a) (xe b)
  | ERepD a b n => ERepD (xe a) (xe b) n
  | EAssocC t c => EAssocC (xt t) c
  | EQual t p f l => EQual (xt t) p f (es l)
  | EQualC t p c => EQualC (xt t) p c
  | EBound p f t l => EBound p f (xl t) (es l)
  | ECondName e n => ECondName (xe e) n
  | ECondLet p e => ECondLet (xp p) (xe e)
  | EGuard a b => EGuard (xe a) (xe b)
  | EIf c n a els => EIf (xe c) n (xe a) (match els with Some p => Some (fst p, xe (snd p)) | None => None end)
  | EMatch e arms => EMatch (xe e) (map (fun a => (xp (fst a), xe (snd a))) arms)
  | EBlock l st => EBlock l (map xs st)
  | ELoop l c b els => ELoop l (oe c) (xe b) (match els with Some p => Some (fst p, xe (snd p)) | None => None end)
  | ERet e => ERet (oe e)
  | EBreak l e => EBreak l (oe e)
  | EExpress l e => EExpress l (xe e)
  end
with xp (q : pattern) : pattern :=
  match q with
  | PWild | PBind _ | PStr | PWildV _ => q
  | PLit e => PLit (xe e)
  | PStruct s f => PStruct s (map (fun f => (fst f, xp (snd f))) f)
  | PVariant s v f => PVariant s v (map (fun f => (fst f, xp (snd f))) f)
  | PTuple l => PTuple (map xp l)
  | PSliceP l => PSliceP (map xp l)
  | PRange a b => PRange (xe a) (xe b)
  | PAt x p => PAt x (xp p)
  | POr a b => POr (xp a) (xp b)
  end
with xs (s : stmt) : stmt :=
  match s with
  | SLet x a y => SLet x (xo a) (match y with Some y => Some (xe y) | None => None end)
  | SPat p a y => SPat (xp p) (xo a) (xe y)
  | SStatic x a y => SStatic x (xo a) (xe y)
  | SLetElse p a y n e => SLetElse (xp p) (xo a) (xe y) n (xe e)
  | SExpr e => SExpr (xe e)
  end.

Definition xfields (l : list (string * wty)) := map (fun f => (fst f, xt (snd f))) l.
Definition xfn (f : fdecl) : fdecl :=
  Fdecl (f_name f) (f_gen f) (xfields (f_params f)) (xo (f_ret f)) (option_map (map xs) (f_body f)) (f_bounds f)
        (xfields (f_deps f)) (map (fun w => (xt (fst w), snd w)) (f_with f)).
Definition xmeth (m : mdecl) : mdecl := Meth (m_self m) (xfn (m_fn m)) (m_bracket m).
Definition with_aliases (P : program) : program :=
  Prog (map (fun d => Struct_ (s_name d) (s_gen d) (xfields (s_fields d))) (p_structs P))
       (map (fun d => Edecl (e_name d) (e_gen d) (map (fun v => (fst v, xfields (snd v))) (e_variants d))
                            (e_contract d) (e_discrim d)) (p_enums P))
       (map xfn (p_fns P))
       (map (fun i => Impl_ (i_gen i) (xt (i_self i)) (i_proto i) (map xmeth (i_methods i))
                            (map (fun c => (fst (fst c), xo (snd (fst c)), xe (snd c))) (i_consts i))
                            (i_bounds i) (i_key i)) (p_impls P))
       (map (fun p => Proto_ (pr_name p) (pr_super p) (map xmeth (pr_methods p)) (xfields (pr_consts p))) (p_protos P))
       (map xs (p_top P))
       (map (fun e => (fst (fst e), xo (snd (fst e)), xe (snd e))) (p_outer P)).
End Programme.

(* 07.md §7.9: [l: if ...] and [l: match ...].  [express.l] supplies its value to the labelled construct; a block
   of that label around the expression takes the same values and the value of the construct itself.  (An
   [express] without a label that lies in the construct and in no block within it would be taken too.) *)
Definition labelled (l : string) (e : expr) : expr := EBlock (Some l) [SExpr (EExpress (Some l) e)].
(* 06.md §6.13: the layout intrinsics have type [uaddr]; [T'bound(X)] has type [verdict[%void, void]] *)
Definition type_layout : expr := ETyped (TB (BInt 9)).
Definition type_bound : expr :=
  ETyped (TApp "verdict" [TRef Unm (Mods false false false) (TB BVoid); TB BVoid]).

(* 05.md §5.12 (Constraints): an inferred type stands only in the positions that clause lists; the body of a
   type alias is none of them *)
Fixpoint has_q (t : wty) : bool :=
  match t with
  | TQ => true
  | TRef _ _ x | TSlice _ _ x => has_q x
  | TArr x l => has_q x || has_q l
  | TAnon l | TDyn _ l | TApp _ l => existsb has_q l
  | TFnP _ l r => existsb has_q l || has_q r
  | _ => false
  end.
Definition aliases_written (al : list alias) : bool := forallb (fun a => negb (has_q (al_type a))) al.
