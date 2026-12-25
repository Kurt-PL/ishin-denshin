(* §5.12 as a relation: "the text states r".  One constructor for each relation that §5.12 and the clauses it cites state, and
   small tables that say of which constructs a sentence speaks.  Nothing here mentions the translator.
   [p] is the position of a construct, [tyof p] its ty(e), [tyof (i :: p)] that of its i-th part;
   [At p [k]] are the further nodes of the construct at p. *)
From M3 Require Import Reqs Roots.

(* the path type of a struct or variant construction or pattern, under one instance *)
Definition composed (P : program) (s : string) (v : option string) (targs : option (list wty)) (p : path)
  (g : scope) (b : built) : Prop := construction P s v targs p (sself g) = Some b.

(* ================================================================ §5.12 *)
(* the parts of a written type: the o_i of o *)
Definition wparts (t : wty) : list wty :=
  match t with
  | TRef _ _ x | TSlice _ _ x => [x]
  | TArr x l => [x; l]
  | TAnon l | TDyn _ l | TApp _ l => l
  | TFnP _ l r => l ++ [r]
  | _ => []
  end.
(* the outermost form of o, where o has a node of its own (it is no generic parameter with a stand-in) *)
Definition outer (self : option nm) (m : gmap) (t : wty) : option (option form) :=
  match t with
  | TQ => Some None
  | TB b => Some (Some (FB b))
  | TVar v => match assoc v m with Some _ => None | None => Some (Some (FParam v)) end
  | TDep v => match assoc v m with Some _ => None | None => Some (Some (FLen (LName v))) end
  | TSelf => match self with Some _ => None | None => Some (Some (FParam "selftype")) end
  | TRef tr md _ => Some (Some (FRef tr md One))
  | TSlice tr md _ => Some (Some (FRef tr md Slc))
  | TArr _ _ => Some (Some FArr)
  | TLen v => Some (Some (FLen v))
  | TConst _ v => Some (Some (FLen (LNum v)))
  | TAnon l => Some (Some (FAnon (length l)))
  | TDyn d l => Some (Some (FDyn d (length l)))
  | TFnP x l _ => Some (Some (FFn (length l) x))
  | TApp s l => Some (Some (FApp s (length l)))
  end.
(* wr(o): the node of the written type, or of what stands for the parameter it names *)
Definition wr_node (self : option nm) (m : gmap) (t : wty) (p : path) (r : list nat) : nm :=
  match t with
  | TVar v | TDep v => match assoc v m with Some n => n | None => At p r end
  | TSelf => match self with Some n => n | None => At p r end
  | _ => At p r
  end.
(* what writing o at [At p r] states *)
Inductive written (self : option nm) (m : gmap) : wty -> path -> list nat -> srel -> Prop :=
| wt_node t p r f : outer self m t = Some f -> written self m t p r (Node (At p r))
| wt_has t p r f : outer self m t = Some (Some f) -> written self m t p r (Has (At p r) f)
| wt_mark t p r f : outer self m t = Some (Some f) -> written self m t p r (Wr (At p r))
| wt_part t p r f i x : outer self m t = Some (Some f) -> nth_error (wparts t) i = Some x ->
    written self m t p r (Eq (Sub (At p r) i) (wr_node self m x p (r ++ [i])))
| wt_within t p r f i x y : outer self m t = Some (Some f) -> nth_error (wparts t) i = Some x ->
    written self m x p (r ++ [i]) y -> written self m t p r y.

(* ================================================================ which constructs a sentence speaks of *)
Section Tables.
Variable P : program.
Notation jmp := (jumps P).

(* written types of a construct: the annotation of a declaration, the target of a cast, the type at the
   head of a path, the type of an implanted constant taken through a bound *)
Inductive writes : site -> wty -> path -> option nm -> Prop :=
| w_let p g x a y t : written_ann a = Some t -> writes (XS p g (SLet x a y)) t p (sself g)
| w_static p g x a y t : written_ann a = Some t -> writes (XS p g (SStatic x a y)) t p (sself g)
| w_pat p g q y t : writes (XS p g (SPat q (Some t) y)) t p (sself g)
| w_letelse p g q y n els t : writes (XS p g (SLetElse q (Some t) y n els)) t p (sself g)
| w_cast p g y t o : writes (XE p g (ECast y t) o) t p (sself g)
| w_typed p g t o : writes (XE p g (ETyped t) o) t p (sself g)
| w_assoc p g t f targs args o : writes (XE p g (EAssoc t f targs args) o) t p (sself g)
| w_assocc p g t c o : writes (XE p g (EAssocC t c) o) t p (sself g)
| w_qual p g t pr f args o : writes (XE p g (EQual t pr f args) o) t p (sself g)
| w_qualc p g t pr c o : writes (XE p g (EQualC t pr c) o) t p (sself g)
| w_bound p g tp name targs args o w :
    bound_const g tp name w -> writes (XE p g (EBound tp name targs args) o) w p (Some (At p [1]))
(* T::f of a parameter T: the method, or else the constant, of the first bound that has it *)
with bound_const : scope -> string -> string -> wty -> Prop :=
| b_const g tp name w b pr :
    List.find (fun b => String.eqb (fst b) tp &&
                 match pmethod P (snd b) name with Some _ => true | None => false end) (sbounds g) = None ->
    List.find (fun b => String.eqb (fst b) tp &&
                 match find_proto P (snd b) with
                 | Some pr => match assoc name (pr_consts pr) with Some _ => true | None => false end
                 | None => false end) (sbounds g) = Some b ->
    find_proto P (snd b) = Some pr -> assoc name (pr_consts pr) = Some w -> bound_const g tp name w.
Definition bound_method (g : scope) (tp name : string) (md : mdecl) : Prop :=
  exists b, List.find (fun b => String.eqb (fst b) tp &&
                 match pmethod P (snd b) name with Some _ => true | None => false end) (sbounds g) = Some b
            /\ pmethod P (snd b) name = Some md.

(* uses of a signature that the text names: its instance and the position it is used at *)
Inductive uses : site -> use -> Prop :=
| u_name p g n o f : lookup g n = None -> n <> "void"%string -> find_fn P n = Some f ->
    uses (XE p g (EName n) o) (signature f None p [2] None [])
| u_call p g f targs args o fd : lookup g f = None -> find_fn P f = Some fd ->
    arity_ok (f_gen fd) targs && (length args =? length (f_params fd)) = true ->
    uses (XE p g (ECall f targs args) o) (signature fd targs p [2] None [])
| u_inst p g f targs o fd : find_fn P f = Some fd -> arity_ok (f_gen fd) (Some targs) = true ->
    uses (XE p g (EInst f targs) o) (signature fd (Some targs) p [2] None [])
| u_bound p g tp name targs args o md : bound_method g tp name md ->
    length args = length (u_params (signature (m_fn md) targs p [2] (Some (At p [1])) [])) ->
    uses (XE p g (EBound tp name targs args) o) (signature (m_fn md) targs p [2] (Some (At p [1])) []).

(* composite constructions and patterns *)
Inductive composite : site -> built -> Prop :=
| c_name p g n o b : lookup g n = None -> n <> "void"%string -> find_fn P n = None ->
    composed P n None None p g b -> composite (XE p g (EName n) o) b
| c_ctor p g s targs fl o b : composed P s None targs p g b -> composite (XE p g (ECtor s targs fl) o) b
| c_variant p g s v targs fl o b : composed P s (Some v) targs p g b ->
    composite (XE p g (EVariant s v targs fl) o) b
| c_pstruct p g s fl v b : composed P s None None p g b -> composite (XP p g (PStruct s fl) v) b
| c_pvariant p g s vn fl v b : composed P s (Some vn) None p g b -> composite (XP p g (PVariant s vn fl) v) b.

(* §5.12: the clause of the construct gives_at the node a the form f with parts ks *)
Inductive has_form : site -> nm -> form -> list nm -> Prop :=
| f_int p g b o : has_form (XE p g (EInt (Some b)) o) (tyof p) (FB b) []
| f_flt p g b o : has_form (XE p g (EFlt (Some b)) o) (tyof p) (FB b) []
| f_str p g n o : has_form (XE p g (EStr n) o) (tyof p) (FRef Shared (Mods false false false) One) [At p [1]]
| f_str1 p g n o : has_form (XE p g (EStr n) o) (At p [1]) FArr [At p [2]; At p [3]]
| f_str2 p g n o : has_form (XE p g (EStr n) o) (At p [2]) (FB (BInt 4)) []
| f_str3 p g n o : has_form (XE p g (EStr n) o) (At p [3]) (FLen (LNum n)) []
| f_chr p g o : has_form (XE p g EChr o) (tyof p) (FB (BInt 4)) []
(* bool is verdict[void, void]: literals of it, logical and comparison operators *)
| f_bool p g x o : boolean x -> has_form (XE p g x o) (tyof p) (FApp "verdict" 2) [At p [1]; At p [2]]
| f_bool1 p g x o : boolean x -> has_form (XE p g x o) (At p [1]) void_ []
| f_bool2 p g x o : boolean x -> has_form (XE p g x o) (At p [2]) void_ []
| f_void p g o : lookup g "void" = None -> has_form (XE p g (EName "void") o) (tyof p) void_ []
| f_fn p g n o f : lookup g n = None -> n <> "void"%string -> find_fn P n = Some f ->
    let u := signature f None p [2] None [] in
    has_form (XE p g (EName n) o) (tyof p) (FFn (length (u_params u)) (sig_items f))
             (u_params u ++ [match u_ret u with Some t => t | None => At p [3] end])
| f_inst p g f targs o fd : find_fn P f = Some fd -> arity_ok (f_gen fd) (Some targs) = true ->
    let u := signature fd (Some targs) p [2] None [] in
    has_form (XE p g (EInst f targs) o) (tyof p) (FFn (length (u_params u)) (sig_items fd))
             (u_params u ++ [match u_ret u with Some t => t | None => At p [3] end])
| f_ref p g t m y o : (forall z, y <> EDeref z) -> has_form (XE p g (ERef t m y) o) (tyof p) (FRef t m One) []
| f_assign p g l r o : has_form (XE p g (EAssign l r) o) (tyof p) void_ []
| f_compound_add p g l r o : has_form (XE p g (ECompoundAdd l r) o) (tyof p) void_ []
| f_compound_add1 p g l r o : has_form (XE p g (ECompoundAdd l r) o) (At p [1]) uaddr []
| f_compound p g l r o : has_form (XE p g (ECompound l r) o) (tyof p) void_ []
| f_add p g a b o : has_form (XE p g (EAdd a b) o) (At p [1]) uaddr []
| f_cas p g r a b o : has_form (XE p g (ECas r a b) o) (tyof p) (FApp "verdict" 2) [tyof (1 :: p); tyof (2 :: p)]
| f_anon p g l o : has_form (XE p g (EAnon l) o) (tyof p) (FAnon (length l)) []
| f_arr p g l o : has_form (XE p g (EArr l) o) (tyof p) FArr []
| f_arr1 p g l o : has_form (XE p g (EArr l) o) (At p [1]) (FLen (LNum (length l))) []
| f_rep p g y n o : has_form (XE p g (ERep y n) o) (tyof p) FArr []
| f_rep1 p g y n o : has_form (XE p g (ERep y n) o) (At p [1]) (FLen (LNum n)) []
| f_repd p g y n x o : has_form (XE p g (ERepD y n x) o) (tyof p) FArr []
| f_repd1 p g y n x o : has_form (XE p g (ERepD y n x) o) (At p [1]) (FLen x) []
| f_repd2 p g y n x o : has_form (XE p g (ERepD y n x) o) (At p [2]) uaddr []
| f_carry p g a b o : has_form (XE p g (ECarry a b) o) (tyof p) (FAnon 2) [tyof (0 :: p); tyof (0 :: p)]
| f_bound p g t n targs args o : has_form (XE p g (EBound t n targs args) o) (At p [1]) (FParam t) []
| f_pstr p g v : has_form (XP p g PStr v) (At p [2]) (FB (BInt 4)) []
| f_ptuple p g l v : has_form (XP p g (PTuple l) v) (At p [2]) (FAnon (length l)) (holes p (length l))
with boolean : expr -> Prop :=
| bo_lit : boolean EBool | bo_logic a b : boolean (ELogic a b) | bo_cmp a b : boolean (ECmp a b).

(* §5.12: the pairs that a sentence equates *)
Inductive equates : site -> nm -> nm -> Prop :=
(* §5.12: e names d; d has the written type o *)
| e_name p g n o d : lookup g n = Some d -> equates (XE p g (EName n) o) (tyof p) (bnode d)
| e_annot c t p self : writes c t p self -> annotation c -> equates c (tyof p) (wr_ t p [2] self)
(* §5.12: a cast has its written target; the operands, and the result, of an operator *)
| e_cast p g y t o : equates (XE p g (ECast y t) o) (tyof p) (wr_ t p [2] (sself g))
| e_cmp p g a b o : equates (XE p g (ECmp a b) o) (tyof (0 :: p)) (tyof (1 :: p))
| e_arith p g a b o : equates (XE p g (EArith a b) o) (tyof (0 :: p)) (tyof (1 :: p))
| e_arith_res p g a b o : equates (XE p g (EArith a b) o) (tyof p) (tyof (0 :: p))
| e_neg p g a o : equates (XE p g (ENeg a) o) (tyof p) (tyof (0 :: p))
| e_compound p g a b o : equates (XE p g (ECompound a b) o) (tyof (0 :: p)) (tyof (1 :: p))
| e_cas p g r a b o : equates (XE p g (ECas r a b) o) (tyof (1 :: p)) (tyof (2 :: p))
| e_carry p g a b o : equates (XE p g (ECarry a b) o) (tyof (0 :: p)) (tyof (1 :: p))
| e_repd p g y n x o : equates (XE p g (ERepD y n x) o) (tyof (1 :: p)) (At p [2])
| e_len_arr p g l o : equates (XE p g (EArr l) o) (Sub (tyof p) 1) (At p [1])
| e_len_rep p g y n o : equates (XE p g (ERep y n) o) (Sub (tyof p) 1) (At p [1])
| e_len_repd p g y n x o : equates (XE p g (ERepD y n x) o) (Sub (tyof p) 1) (At p [1])
(* §5.12: a composite construction or pattern has its path type *)
| e_composite p g x o b : composite (XE p g x o) b -> equates (XE p g x o) (tyof p) (c_ty b)
| e_cpattern p g q v b : composite (XP p g q v) b -> equates (XP p g q v) (c_ty b) (At p [91])
| e_bind p g x v : equates (XP p g (PBind x) v) (tyof p) v
| e_at p g x q v : equates (XP p g (PAt x q) v) (tyof p) v
| e_or p g a b v : equates (XP p g (POr a b) v) (tyof p) v
| e_or_binds p g a b v e d : In e (pbinds (0 :: p) a) -> assoc (fst e) (pbinds (1 :: p) b) = Some d ->
    equates (XP p g (POr a b) v) (bnode (snd e)) (bnode d)
| e_operand p g c y o : equates (XE p g (EOperand c y) o) (tyof p) (tyof (0 :: p))
| e_typed p g t o : equates (XE p g (ETyped t) o) (tyof p) (wr_ t p [2] (sself g))
| e_try p g y o t : sret g = Some t -> equates (XE p g (EContract y) o) (At p [4]) (At (7 :: p) [6])
| e_tuple p g l v : equates (XP p g (PTuple l) v) (At p [91]) (At p [2])
| e_lit p g y v : equates (XP p g (PLit y) v) (At p [91]) (At p [93])
| e_range0 p g a b v : equates (XP p g (PRange a b) v) (tyof (0 :: p)) (At p [91])
| e_range1 p g a b v : equates (XP p g (PRange a b) v) (tyof (1 :: p)) (At p [93])
| e_spat p g q y : equates (XS p g (SPat q None y)) (tyof p) (tyof (0 :: p))
| e_letelse p g q y n els : equates (XS p g (SLetElse q None y n els)) (tyof p) (tyof (0 :: p))
(* 04.md §4.2 etc.: the name after `else` in a `let`, `if let` or `while let` receives the value that the
   pattern did not match *)
| e_else_let p g q a y x els : equates (XS p g (SLetElse q a y (Some x) els)) (At p [1]) (tyof p)
| e_else_iflet p g q y bn a x b o :
    equates (XE p g (EIf (ECondLet q y) bn a (Some (Some x, b))) o) (At p [6]) (tyof (0 :: p))
| e_else_whilelet p g l q y body x b o :
    equates (XE p g (ELoop l (Some (ECondLet q y)) body (Some (Some x, b))) o) (At p [6]) (tyof (0 :: p))
(* §5.12: a constant of a parameter, taken through its bound, has its written type *)
| e_bound_const p g tp name targs args o w : bound_const g tp name w ->
    equates (XE p g (EBound tp name targs args) o) (tyof p) (wr_ w p [2] (Some (At p [1])))
(* §5.12: the operand of a reference expression that is an object expression *)
| e_object p g t m y o : is_object y = true -> (forall z, y <> EDeref z) -> equates (XE p g (ERef t m y) o) (Sub (tyof p) 0) (tyof (0 :: p))
with annotation : site -> Prop :=
| an_let p g x a y : annotation (XS p g (SLet x a y))
| an_static p g x a y : annotation (XS p g (SStatic x a y))
| an_pat p g q a y : annotation (XS p g (SPat q a y))
| an_letelse p g q a y n els : annotation (XS p g (SLetElse q a y n els)).

(* §5.12: §5.12 requires the value y, of type v, to be assignable to the type at a *)
Inductive required : site -> expr -> nm -> nm -> Prop :=
| r_pointer p g f targs args o d i y : lookup g f = Some d -> nth_error args i = Some y ->
    required (XE p g (ECall f targs args) o) y (tyof (i :: p)) (At p [1; i])
| r_pointer_v p g f args o i y : nth_error args i = Some y ->
    required (XE p g (ECallV f args) o) y (tyof (S i :: p)) (At p [1; i])
| r_argument p g f targs args o u i y t : uses (XE p g (ECall f targs args) o) u ->
    nth_error args i = Some y -> nth_error (u_params u) i = Some t ->
    required (XE p g (ECall f targs args) o) y (tyof (i :: p)) t
| r_bound_arg p g tp n targs args o u i y t : uses (XE p g (EBound tp n targs args) o) u ->
    nth_error args i = Some y -> nth_error (u_params u) i = Some t ->
    required (XE p g (EBound tp n targs args) o) y (tyof (S i :: p)) t
| r_field p g s targs fl o b i f t : composite (XE p g (ECtor s targs fl) o) b ->
    nth_error fl i = Some f -> assoc (fst f) (c_fields b) = Some t ->
    required (XE p g (ECtor s targs fl) o) (snd f) (tyof (i :: p)) t
| r_vfield p g s v targs fl o b i f t : composite (XE p g (EVariant s v targs fl) o) b ->
    nth_error fl i = Some f -> assoc (fst f) (c_fields b) = Some t ->
    required (XE p g (EVariant s v targs fl) o) (snd f) (tyof (i :: p)) t
| r_init p g x a y t : written_ann a = Some t -> required (XS p g (SLet x a (Some y))) y (tyof (0 :: p)) (tyof p)
| r_init_static p g x a y t : written_ann a = Some t -> required (XS p g (SStatic x a y)) y (tyof (0 :: p)) (tyof p)
| r_init_pat p g q y t : required (XS p g (SPat q (Some t) y)) y (tyof (0 :: p)) (tyof p)
| r_init_letelse p g q y n els t : required (XS p g (SLetElse q (Some t) y n els)) y (tyof (0 :: p)) (tyof p)
| r_assigned p g x r o d : lookup g x = Some d ->
    required (XE p g (EAssign (EName x) r) o) r (tyof (1 :: p)) (bnode d)
| r_place p g l r o : (forall x, l = EName x -> lookup g x = None) ->
    required (XE p g (EAssign l r) o) r (tyof (1 :: p)) (tyof (0 :: p))
| r_returned p g y o t : sret g = Some t -> required (XE p g (ERet (Some y)) o) y (tyof (0 :: p)) t
| r_else p g y n els o : required (XE p g (EElse y n els) o) els (tyof (1 :: p)) (tyof p).

(* §5.12: the construct at h can yield the value y, of type v *)
Inductive yields : site -> expr -> nm -> path -> Prop :=
| y_then p g c bn a n b o : yields (XE p g (EIf c bn a (Some (n, b))) o) a (tyof (1 :: p)) p
| y_else p g c bn a n b o : yields (XE p g (EIf c bn a (Some (n, b))) o) b (tyof (2 :: p)) p
| y_arm p g y arms o i arm : nth_error arms i = Some arm ->
    yields (XE p g (EMatch y arms) o) (match snd arm with EGuard _ b => b | b => b end) (tyof (i :: 4 :: p)) p
| y_loop p g l c body n y o : yields (XE p g (ELoop l c body (Some (n, y))) o) y (tyof (2 :: p)) p
| y_express p g l y o t : find_target (slabels g) l = Some t ->
    yields (XE p g (EExpress l y) o) y (tyof (0 :: p)) (fst t)
| y_break p g l y o t : find_target (sloops g) l = Some t ->
    yields (XE p g (EBreak l (Some y)) o) y (tyof (0 :: p)) (fst t).
(* ... and a void value, at the node n *)
Inductive yields_void : site -> nm -> path -> Prop :=
| v_if p g c bn a o : yields_void (XE p g (EIf c bn a None) o) (At p [1]) p
| v_block p g l st o : (if block_expresses l st then stops P st else jmp (EBlock l st)) = false ->
    yields_void (XE p g (EBlock l st) o) (At p [1]) p
| v_break p g l o t : find_target (sloops g) l = Some t ->
    yields_void (XE p g (EBreak l None) o) (At p [1]) (fst t).
(* a loop with a condition and no else part can yield void (07.md §7.7) *)
Inductive may_fall : site -> path -> Prop :=
| mf p g l c body o : may_fall (XE p g (ELoop l (Some c) body None) o) p.
(* what item 7 makes void where no value reaches it: a loop, and a diverging expression *)
Inductive is_value_construct : site -> path -> Prop :=
| ivc_diverging p g x o : jmp x = true -> is_value_construct (XE p g x o) p.

(* the constructs of §5.12 *)
Inductive branching : site -> path -> Prop :=
| br_if p g c bn a els o : branching (XE p g (EIf c bn a els) o) p
| br_match p g y arms o : branching (XE p g (EMatch y arms) o) p
| br_loop p g l c b els o : branching (XE p g (ELoop l c b els) o) p
| br_express p g l st o : block_expresses l st = true -> branching (XE p g (EBlock l st) o) p.

(* §5.12: v is an element of e, and the node its type flows to *)
Inductive element : site -> expr -> nm -> nm -> Prop :=
| el_arr p g l o i y : nth_error l i = Some y -> element (XE p g (EArr l) o) y (tyof (i :: p)) (Sub (tyof p) 0)
| el_rep p g y n o : element (XE p g (ERep y n) o) y (tyof (0 :: p)) (Sub (tyof p) 0)
| el_repd p g y n x o : element (XE p g (ERepD y n x) o) y (tyof (0 :: p)) (Sub (tyof p) 0)
| el_anon p g l o i y : nth_error l i = Some y -> element (XE p g (EAnon l) o) y (tyof (i :: p)) (Sub (tyof p) i).
Inductive operand : site -> nm -> nm -> Prop :=
| op_ref p g t m y o : is_object y = false -> (forall z, y <> EDeref z) -> operand (XE p g (ERef t m y) o) (tyof (0 :: p)) (Sub (tyof p) 0).

(* §5.12: the value y, of type v, is the initializer of d or is stored into it *)
Inductive initializes : site -> expr -> nm -> bnd -> Prop :=
| s_let p g x a y : is_open a = true -> initializes (XS p g (SLet x a (Some y))) y (tyof (0 :: p)) (Bd (tyof p) true p x)
| s_static p g x a y : is_open a = true -> initializes (XS p g (SStatic x a y)) y (tyof (0 :: p)) (Bd (tyof p) true p x).
(* ... or is stored into d by an assignment: then d receives a value *)
Inductive stores : site -> expr -> nm -> bnd -> Prop :=
| s_init c y v d : initializes c y v d -> stores c y v d
| s_assign p g x r o d : lookup g x = Some d -> bopen d = true ->
    stores (XE p g (EAssign (EName x) r) o) r (tyof (1 :: p)) d.
Inductive introduces : site -> bnd -> Prop :=
| i_let p g x a y : is_open a = true -> introduces (XS p g (SLet x a y)) (Bd (tyof p) true p x)
| i_static p g x a y : is_open a = true -> introduces (XS p g (SStatic x a y)) (Bd (tyof p) true p x).

(* §5.12 *)
Inductive literal : site -> nm -> bool -> option base -> Prop :=
| l_int p g o : literal (XE p g (EInt None) o) (tyof p) false None
| l_flt p g o : literal (XE p g (EFlt None) o) (tyof p) true (Some (BFlt 0))
| l_cellbits p g o : literal (XE p g ECellbits o) (tyof p) false (Some (BInt 9)).
Inductive cast_operand : site -> nm -> Prop :=
| cast_ref p g y t m w o : cast_operand (XE p g (ECast y (TRef t m w)) o) (tyof (0 :: p))
| cast_slice p g y t m w o : cast_operand (XE p g (ECast y (TSlice t m w)) o) (tyof (0 :: p)).

(* the payload of a contract value of type a is asked for at p: its success and failure payload *)
Definition failure_ (p : path) (e : option string) : option nm := match e with Some _ => Some (At p [6]) | None => None end.
Inductive condition : path -> expr -> option string -> option string -> nm -> option nm -> option nm -> Prop :=
| co_plain p c bn e : (forall q y, c <> ECondLet q y) -> (forall c' x, c <> ECondName c' x) ->
    condition p c bn e (tyof (0 :: p)) (Some (At p [5])) (failure_ p e)
| co_name p c' x bn e : condition p (ECondName c' x) bn e (tyof (0 :: p)) (Some (At p [5])) (failure_ p e).
Inductive payload : site -> path -> nm -> option nm -> option nm -> Prop :=
| pl_if p g c bn a o a0 s0 : condition p c bn None a0 s0 None -> payload (XE p g (EIf c bn a None) o) p a0 s0 None
| pl_ifelse p g c bn a n b o a0 s0 f0 : condition p c bn n a0 s0 f0 ->
    payload (XE p g (EIf c bn a (Some (n, b))) o) p a0 s0 f0
| pl_loop p g l c body o a0 s0 : condition p c None None a0 s0 None ->
    payload (XE p g (ELoop l (Some c) body None) o) p a0 s0 None
| pl_loop_else p g l c body n y o a0 s0 f0 : condition p c None n a0 s0 f0 ->
    payload (XE p g (ELoop l (Some c) body (Some (n, y))) o) p a0 s0 f0
| pl_guard p g y arms o i q gd b : nth_error arms i = Some (q, EGuard gd b) ->
    payload (XE p g (EMatch y arms) o) (i :: 3 :: p) (tyof (i :: 3 :: p)) (Some (At (i :: 3 :: p) [5])) None
| pl_contract p g y o :
    payload (XE p g (EContract y) o) p (tyof (0 :: p)) (Some (tyof p)) (Some (At p [4]))
| pl_try_result p g y o t : sret g = Some t ->
    payload (XE p g (EContract y) o) (7 :: p) t None (Some (At (7 :: p) [6]))
| pl_else p g y n els o :
    payload (XE p g (EElse y n els) o) p (tyof (0 :: p)) (Some (tyof p))
            (match n with Some _ => Some (At p [4]) | None => None end).

(* nodes of the text that no relation above need mention (M.3.6.2) *)
Inductive node_of : site -> nm -> Prop :=
| n_expr p g x o : own_node g x -> node_of (XE p g x o) (tyof p)
| n_construct p g x o : is_construct x = true -> node_of (XE p g x o) (tyof p)
| n_hole p g f targs args o d i : lookup g f = Some d -> i < length args ->
    node_of (XE p g (ECall f targs args) o) (At p [1; i])
| n_hole_v p g f args o i : i < length args -> node_of (XE p g (ECallV f args) o) (At p [1; i])
| n_ret p g n o f : lookup g n = None -> n <> "void"%string -> find_fn P n = Some f ->
    u_ret (signature f None p [2] None []) = None -> node_of (XE p g (EName n) o) (At p [3])
| n_thr p g x o : has_receiver x -> node_of (XE p g x o) (At p [91])
| n_slot p g a b o : node_of (XE p g (ECompoundAdd a b) o) (At p [2])
| n_composite p g x o b : composite (XE p g x o) b -> node_of (XE p g x o) (tyof p)
| n_pcomposite p g q v b : composite (XP p g q v) b -> node_of (XP p g q v) (At p [91])
| n_call_pointer p g f targs args o d : lookup g f = Some d -> node_of (XE p g (ECall f targs args) o) (tyof p)
| n_call_decl p g f targs args o u : uses (XE p g (ECall f targs args) o) u -> node_of (XE p g (ECall f targs args) o) (tyof p)
| n_inst_ret p g f targs o fd : find_fn P f = Some fd -> arity_ok (f_gen fd) (Some targs) = true ->
    u_ret (signature fd (Some targs) p [2] None []) = None -> node_of (XE p g (EInst f targs) o) (At p [3])
| n_or p g a b v : node_of (XP p g (POr a b) v) (tyof p)
| n_wild p g x v : node_of (XP p g (PWildV x) v) (tyof p)
| n_reborrow p g t m z o : node_of (XE p g (ERef t m (EDeref z)) o) (tyof p)
| n_elsebind p g y n els o : node_of (XE p g (EElse y (Some n) els) o) (At p [4])
| n_bind p g x a y : node_of (XS p g (SLet x a y)) (tyof p)
| n_static p g x a y : node_of (XS p g (SStatic x a y)) (tyof p)
| n_spat p g q a y : node_of (XS p g (SPat q a y)) (tyof p)
| n_sle p g q a y n els : node_of (XS p g (SLetElse q a y n els)) (tyof p)
| n_slefail p g q a y x els : node_of (XS p g (SLetElse q a y (Some x) els)) (At p [1])
| n_payload c p a s0 f0 : payload c p a s0 f0 -> node_of c (At p [91])
| n_cond_ok p g c bn a els o : (forall q y, c <> ECondLet q y) -> node_of (XE p g (EIf c bn a els) o) (At p [5])
| n_cond_no p g c bn a n x b o : n = Some x -> (forall q y, c <> ECondLet q y) ->
    node_of (XE p g (EIf c bn a (Some (n, b))) o) (At p [6])
| n_loop_ok p g l c body els o : (forall q y, c <> ECondLet q y) ->
    node_of (XE p g (ELoop l (Some c) body els) o) (At p [5])
| n_else_iflet p g q y bn a x b o : node_of (XE p g (EIf (ECondLet q y) bn a (Some (Some x, b))) o) (At p [6])
| n_else_whilelet p g l q y body x b o :
    node_of (XE p g (ELoop l (Some (ECondLet q y)) body (Some (Some x, b))) o) (At p [6])
| n_loop_no p g l c body x b o : (forall q y, c <> ECondLet q y) ->
    node_of (XE p g (ELoop l (Some c) body (Some (Some x, b))) o) (At p [6])
| n_guard p g y arms o i q gd b : nth_error arms i = Some (q, EGuard gd b) ->
    node_of (XE p g (EMatch y arms) o) (At (i :: 3 :: p) [5])
| n_pbind p g x v : node_of (XP p g (PBind x) v) (tyof p)
| n_pat p g x q v : node_of (XP p g (PAt x q) v) (tyof p)
| n_through p g q v k : through_nodes q k -> node_of (XP p g q v) (At p [k])
| n_holes p g l v i : i < length l -> node_of (XP p g (PTuple l) v) (At p [1; i])
| n_slice p g l v : node_of (XP p g (PSliceP l) v) (At p [2])
with own_node : scope -> expr -> Prop :=
| o_int g : own_node g (EInt None) | o_flt g : own_node g (EFlt None) | o_cellbits g : own_node g ECellbits
| o_name g n d : lookup g n = Some d -> own_node g (EName n)
| o_deref g a : own_node g (EDeref a) | o_neg g a : own_node g (ENeg a) | o_not g a : own_node g (ENot a)
| o_add g a b : own_node g (EAdd a b) | o_arith g a b : own_node g (EArith a b)
| o_cast g y t : own_node g (ECast y t)
| o_callv g f args : own_node g (ECallV f args)
| o_mcall g r n targs args : own_node g (EMcall r n targs args)
| o_assoc g t f targs args : own_node g (EAssoc t f targs args) | o_assocc g t c : own_node g (EAssocC t c)
| o_qual g t pr f args : own_node g (EQual t pr f args) | o_qualc g t pr c : own_node g (EQualC t pr c)
| o_bound g t n targs args : own_node g (EBound t n targs args)
| o_condname g c x : own_node g (ECondName c x) | o_condlet g q y : own_node g (ECondLet q y)
| o_guard g a b : own_node g (EGuard a b)
| o_contract g y : own_node g (EContract y) | o_else g y n els : own_node g (EElse y n els)
| o_field g y f : own_node g (EField y f) | o_idx g y i : own_node g (EIdx y i)
| o_unwritten g : own_node g EUnwritten
| o_ret g y : own_node g (ERet y) | o_break g l y : own_node g (EBreak l y) | o_continue g : own_node g EContinue
| o_operand g c y : own_node g (EOperand c y)
| o_trap g : own_node g ETrap | o_express g l y : own_node g (EExpress l y)
with has_receiver : expr -> Prop :=
| hr_mcall r n targs args : has_receiver (EMcall r n targs args)
| hr_field y f : has_receiver (EField y f) | hr_idx y i : has_receiver (EIdx y i)
with through_nodes : pattern -> nat -> Prop :=
| tn_lit0 y : through_nodes (PLit y) 91 | tn_lit1 y : through_nodes (PLit y) 93
| tn_range0 a b : through_nodes (PRange a b) 91 | tn_range1 a b : through_nodes (PRange a b) 93
| tn_tuple l : through_nodes (PTuple l) 91
| tn_str : through_nodes PStr 91 | tn_slice l : through_nodes (PSliceP l) 91.

(* ================================================================ further sentences, one line each *)
(* §5.12: a construct that yields no value: a jump; a subroutine or method that does not return *)
Inductive jumps_at : site -> path -> Prop :=
| j_ret p g y o : jumps_at (XE p g (ERet y) o) p
| j_break p g l y o : jumps_at (XE p g (EBreak l y) o) p
| j_continue p g o : jumps_at (XE p g EContinue o) p
| j_trap p g o : jumps_at (XE p g ETrap o) p
| j_express p g l y o : jumps_at (XE p g (EExpress l y) o) p
| j_never p g f targs args o u : uses (XE p g (ECall f targs args) o) u -> u_ret u = None ->
    jumps_at (XE p g (ECall f targs args) o) p
| j_bound p g tp n targs args o u : uses (XE p g (EBound tp n targs args) o) u -> u_ret u = None ->
    jumps_at (XE p g (EBound tp n targs args) o) p.
(* §5.12: the position of a use that has the result type of the signature *)
Inductive result : site -> nm -> nm -> Prop :=
| res_call p g f targs args o u t : uses (XE p g (ECall f targs args) o) u -> u_ret u = Some t ->
    result (XE p g (ECall f targs args) o) (tyof p) t
| res_bound p g tp n targs args o u t : uses (XE p g (EBound tp n targs args) o) u -> u_ret u = Some t ->
    result (XE p g (EBound tp n targs args) o) (tyof p) t.
(* the operands that must be numeric (§6.5 to §6.7, not a sentence of M.3) *)
Inductive numeric : site -> nm -> Prop :=
| nu_neg p g a o : numeric (XE p g (ENeg a) o) (tyof p)
| nu_cmp p g a b o : numeric (XE p g (ECmp a b) o) (tyof (0 :: p))
| nu_arith p g a b o : numeric (XE p g (EArith a b) o) (tyof (0 :: p))
| nu_compound p g a b o : numeric (XE p g (ECompound a b) o) (tyof (0 :: p))
| nu_carry p g a b o : numeric (XE p g (ECarry a b) o) (tyof (0 :: p)).

(* ================================================================ §5.12: the text states r, at the construct c *)
(* Not of §5.12: that the operands of the arithmetic, bitwise and ordering operators are numeric is a
   constraint of clause 6 (06.md §6.5 to §6.7). *)
Inductive clause6_numeric : site -> srel -> Prop :=
| C6_numeric c a : numeric c a -> clause6_numeric c (Num a)
(* the integer operands of 06.md §6.5 and §6.6, the contract operands of 07.md §7.2.2, and a numeric operand
   of 06.md §6.4.1 *)
| C_num p g y o : clause6_numeric (XE p g (EOperand ONum y) o) (Num (tyof (0 :: p)))
| C_int p g y o : clause6_numeric (XE p g (EOperand OInt y) o) (Chk (tyof (0 :: p)) CInt)
| C_contract p g y o : clause6_numeric (XE p g (EOperand OContract y) o) (Chk (tyof (0 :: p)) CContract).
Inductive length_written : site -> wty -> path -> scope -> Prop :=
| lw_let p g x a y t : written_ann a = Some t -> length_written (XS p g (SLet x a y)) t p g
| lw_static p g x a y t : written_ann a = Some t -> length_written (XS p g (SStatic x a y)) t p g
| lw_cast p g y t o : length_written (XE p g (ECast y t) o) t p g
| lw_typed p g t o : length_written (XE p g (ETyped t) o) t p g
| lw_pat p g q y t : length_written (XS p g (SPat q (Some t) y)) t p g
| lw_letelse p g q y n els t : length_written (XS p g (SLetElse q (Some t) y n els)) t p g
| lw_path p g x o : length_written (XE p g x o) (TAnon (path_types x)) p g.
Inductive stated : site -> srel -> Prop :=
| M322 c t p self r : writes c t p self -> written self [] t p [2] r -> stated c r
(* §5.12: a length that is an expression is assignable to uaddr *)
| st_length c t p g n r : length_written c t p g -> In n (lengths t) -> In r (length_rels g p n) -> stated c r
| st_equated c a b : equates c a b -> stated c (Eq a b)          (* §5.12 *)
| st_form c a f ks r : has_form c a f ks -> In r (shaped a f ks) -> stated c r
| st_signature c u r : uses c u -> In r (u_rels u) -> stated c r
| st_result c a t : result c a t -> stated c (Eq a t)
| st_composite c b r : composite c b -> In r (c_rels b) -> stated c r
| st_assignable c y v a : required c y v a -> jmp y = false -> stated c (Fl v a)
| st_value c y v h : yields c y v h -> jmp y = false -> stated c (Fl v (tyof h))
| st_void c n h r : yields_void c n h -> In r (shaped n void_ [] ++ [Fl n (tyof h)]) -> stated c r
| st_construct c p : branching c p -> stated c (Br (tyof p))
(* §5.12 with 07.md §7.6: [return;] returns a [void] value *)
| st_return_void p g o t r : sret g = Some t -> In r (shaped (At p [1]) void_ [] ++ [Fl (At p [1]) t]) ->
    stated (XE p g (ERet None) o) r
| st_jump c p : jumps_at c p -> stated c (NoVal (tyof p))
| st_diverges p g f targs args o u : uses (XE p g (ECall f targs args) o) u -> u_ret u = None ->
    stated (XE p g (ECall f targs args) o) (Def (tyof p) (Some BVoid))
| st_element c y v a : element c y v a -> jmp y = false -> stated c (Fl v a)
| st_operand c v a : operand c v a -> stated c (Fl v a)
| st_initializer c y v d : initializes c y v d -> jmp y = false -> stated c (Fl v (bnode d))
| st_lit c a flt d : literal c a flt d -> stated c (Lit a flt)
| st_default c a flt d : literal c a flt d -> stated c (Def a d)
| st_cast c a : cast_operand c a -> stated c (Cast a)
| st_node c n : node_of c n -> stated c (Node n).

(* §5.12, §5.12: what receives a value at c, what may fall through, what is a construct, what c introduces *)
Inductive gives_at : site -> path -> Prop :=
| g_value c y v h : yields c y v h -> jmp y = false -> gives_at c h
| g_break p g l y o t : find_target (sloops g) l = Some t -> jmp y = false -> gives_at (XE p g (EBreak l (Some y)) o) (fst t)
| g_void c n h : yields_void c n h -> gives_at c h
| g_stored c y v d : stores c y v d -> jmp y = false -> gives_at c (bkey d).

(* ================================================================ §5.12 *)
(* a matched type is read through a reference: the requirement at [At p [r1]], its result [At p [r2]] *)
Inductive through_at : site -> nat -> nm -> nat -> Prop :=
| t_lit0 p g y v : through_at (XP p g (PLit y) v) 90 (tyof (0 :: p)) 91
| t_lit1 p g y v : through_at (XP p g (PLit y) v) 92 v 93
| t_range0 p g a b v : through_at (XP p g (PRange a b) v) 90 v 91
| t_range1 p g a b v : through_at (XP p g (PRange a b) v) 92 v 93
| t_str p g v : through_at (XP p g PStr v) 90 v 91
| t_slice p g l v : through_at (XP p g (PSliceP l) v) 90 v 91
| t_tuple p g l v : through_at (XP p g (PTuple l) v) 90 v 91
| t_composite p g q v b : composite (XP p g q v) b -> through_at (XP p g q v) 90 v 91.
Definition path_of (c : site) : path := match c with XE p _ _ _ => p | XP p _ _ _ => p | XS p _ _ => p end.
Definition head_type (p : path) (g : scope) (t : wty) : nm := wr_ t p [2] (sself g).
Definition additive (p : path) (out : nm) : sreq :=
  let k i := tyof (i :: p) in
  let plain := [Eq (k 0) (k 1); Eq out (k 0); Num (k 0)] in
  Sq (At p [90]) (k 0) (Wait true [(k 0, PRefUnm)] (Gives [Eq (k 1) (At p [1]); Eq out (k 0)]) (Gives plain)) (Some plain).
Definition pointer_call (p : path) (d : nm) (n : nat) : sreq :=
  Sq (At p [90]) d (ask1 d (PFn n)
    (Gives (map (fun i => Eq (At p [1; i]) (Sub d i)) (seq 0 n) ++ [Eq (tyof p) (Sub d n)])) Refuses) None.

Inductive asks : site -> sreq -> Prop :=
(* a composite, string, or slice pattern (and a literal or range pattern) on the matched type *)
| rq_pattern c r1 a r2 : through_at c r1 a r2 ->
    asks c (thr_req (At (path_of c) [r1]) a (At (path_of c) [r2]) true)
| rq_str p g v : asks (XP p g PStr v)
    (Sq (At p [92]) (At p [91]) (ask1 (At p [91]) PIdx (Gives [Eq (Sub (At p [91]) 0) (At p [2])]) Refuses) None)
| rq_slice p g l v : asks (XP p g (PSliceP l) v)
    (Sq (At p [92]) (At p [91]) (ask1 (At p [91]) PIdx (Gives [Eq (Sub (At p [91]) 0) (At p [2])]) Refuses) None)
(* a field, method, `?`, `contract`, or condition waits on a; its subject is then thr(a) *)
| rq_receiver p g x o : has_receiver x ->
    asks (XE p g x o) (thr_req (At p [90]) (tyof (0 :: p)) (At p [91]) false)
| rq_payload_receiver c p a s0 f0 : payload c p a s0 f0 -> asks c (thr_req (At p [90]) a (At p [91]) false)
| rq_field p g y f o : asks (XE p g (EField y f) o)
    (on (At p [92]) (At p [91]) (field_blocks P f p (At p [91]) (tyof p)))
| rq_anon_element p g y i o : asks (XE p g (EIdx y i) o)
    (Sq (At p [92]) (At p [91]) (ask1 (At p [91]) (PAnonGt i) (Gives [Eq (tyof p) (Sub (At p [91]) i)]) Refuses) None)
| rq_method p g r name targs args o : asks (XE p g (EMcall r name targs args) o)
    (invocation_req P name targs p (At p [91]) (tyof p) (argl P p 1 args) (sbounds g) (swith g))
| rq_implanted p g t name targs args o : let h := head_type p g t in
    asks (XE p g (EAssoc t name targs args) o)
         (path_req P name targs p h (tyof p) (argl P p 1 args))
| rq_implanted_const p g t name o : let h := head_type p g t in
    asks (XE p g (EAssocC t name) o)
         (on (At p [92]) h (map (const_block g name (tyof p)) (cands P (has_const P name) h)))
| rq_qualified p g t pr name args o : let h := head_type p g t in
    asks (XE p g (EQual t pr name args) o)
         (on (At p [92]) h (method_blocks name None p h (tyof p) (argl P p 1 args)
              (filter (fun c => of_proto pr (fst (snd c))) (cands P (has_method name) h))))
| rq_qualified_const p g t pr name o : let h := head_type p g t in
    asks (XE p g (EQualC t pr name) o)
         (on (At p [92]) h (map (const_block g name (tyof p))
              (filter (fun c => of_proto pr (fst (snd c))) (cands P (has_const P name) h))))
| rq_success c p a o0 f0 : payload c p a (Some o0) f0 ->
    asks c (on (At p [92]) (At p [91]) (contract_blocks P 0 p 10 (At p [91]) o0))
| rq_failure c p a s0 o1 : payload c p a s0 (Some o1) ->
    asks c (on (At p [93]) (At p [91]) (contract_blocks P 1 p 11 (At p [91]) o1))
| rq_not p g a o : asks (XE p g (ENot a) o)
    (Sq (At p [90]) (tyof (0 :: p)) (not_tree p (tyof (0 :: p)) (tyof p)) None)
| rq_star p g a o : asks (XE p g (EDeref a) o) (Sq (At p [90]) (tyof (0 :: p)) (deref_tree p (tyof (0 :: p)) (tyof p)) None)
| rq_reborrow p g t m z o : asks (XE p g (ERef t m (EDeref z)) o)
    (Sq (At p [90]) (tyof (0 :: 0 :: p)) (reborrow_tree p (tyof (0 :: 0 :: p)) (tyof p) t m) None)
| rq_additive p g a b o : asks (XE p g (EAdd a b) o) (additive p (tyof p))
| rq_compound_additive p g a b o : asks (XE p g (ECompoundAdd a b) o) (additive p (At p [2]))
| rq_pointer p g f targs args o d : lookup g f = Some d ->
    asks (XE p g (ECall f targs args) o) (pointer_call p (bnode d) (length args))
| rq_pointer_value p g f args o :
    asks (XE p g (ECallV f args) o) (pointer_call p (tyof (0 :: p)) (length args))
(* [wild(x)] waits on the matched type for the modifiers of the reference it yields *)
| rq_wild p g x v : asks (XP p g (PWildV x) v) (Sq (At p [90]) v (wild_tree (tyof p) p v) None)
| rq_cas p g r a b o : asks (XE p g (ECas r a b) o)
    (Sq (At p [90]) (tyof (0 :: p))
        (ask1 (tyof (0 :: p)) PRef (Gives [Eq (Sub (tyof (0 :: p)) 0) (tyof (1 :: p))]) Refuses) None).
End Tables.

(* ================================================================ the text of a unit *)
Section Text.
Variable P : program.
Definition construct_of (c : site) : Prop := occurs P (roots P) c.
(* a value reaches h from somewhere in the text *)
Definition reached (h : path) : Prop := exists c, construct_of c /\ gives_at P c h.
Definition falls (p : path) : Prop := exists c, construct_of c /\ may_fall c p.
Definition receives (h : path) : Prop := reached h \/ falls h.
Inductive states : srel -> Prop :=
| S_at c r : construct_of c -> stated P c r -> states r
(* §5.12: a loop that can fall through yields a void value *)
| S_falls p r : falls p -> In r (shaped (At p [1]) void_ [] ++ [Fl (At p [1]) (tyof p)]) -> states r
(* §5.12: e can yield no value => none(ty(e)) *)
| S_none_value c p : construct_of c -> is_value_construct P c p -> ~ receives p -> states (NoVal (tyof p))
(* §5.12: there is no such v => none(ty(b)) *)
| S_none_binding c d : construct_of c -> introduces c d -> ~ receives (bkey d) -> states (NoVal (bnode d)).
(* what the constraint of clause 6 adds, at some construct of the text *)
Definition states_clause6 (r : srel) : Prop := exists c, construct_of c /\ clause6_numeric c r.
Definition states_req (q : sreq) : Prop := exists c, construct_of c /\ asks P c q.
End Text.
