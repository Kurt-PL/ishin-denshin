(* A small language of Kurt constructs, enough to write programmes that exercise §5.12 and M.3. *)
From M3 Require Export Form.

(* written types *)
Inductive wty :=
| TQ                                  (* ? *)
| TB (b : base)
| TVar (p : string)                   (* a type parameter in scope *)
| TDep (p : string)                   (* a dependence parameter used as a dependence argument *)
| TSelf
| TRef (t : tribe) (m : mods) (x : wty)
| TSlice (t : tribe) (m : mods) (x : wty)
| TArr (x : wty) (l : wty)
| TLen (l : lenv)                     (* a length: a literal, or [LName] a dependence parameter *)
| TConst (uses : list string) (v : nat)
    (* a length that is no dependence parameter, a constant's name or a closed expression: the names it
       uses, and the value that semantic analysis gives it here (§10.2) *)
| TAnon (l : list wty)
| TDyn (p : string) (l : list wty)
| TFnP (items : string) (l : list wty) (r : wty)
| TApp (s : string) (l : list wty).   (* struct or contract with its arguments; [] = all omitted *)

(* the class that a constraint of clause 6 or 7 asks of an operand *)
Inductive opclass := ONum | OInt | OContract.

Inductive expr :=
| EOperand (c : opclass) (e : expr)     (* an operand whose operator asks a class of it *)
| EInst (f : string) (targs : list wty) (* f[T] where the subroutine is named and not invoked *)
| ETyped (t : wty)                      (* an expression of a stated type: T'size, T'bound(X), E::wild *)
| EInt (b : option base)              (* 1, 1si4 *)
| EFlt (b : option base)
| ECellbits                           (* cellbits::prog *)
| EStr (n : nat)
| EChr
| EBool
| EName (x : string)
| ERef (t : tribe) (m : mods) (e : expr)
| EDeref (e : expr)
| ENeg (e : expr)
| ENot (e : expr)
| ELogic (a b : expr)                 (* and or xor *)
| EAdd (a b : expr)                   (* + - *)
| ECmp (a b : expr)                   (* == != < ... *)
| EArith (a b : expr)                 (* * / % and the bitwise ones *)
| ECas (r old new_ : expr)
| EAssign (l r : expr)
| ECompoundAdd (l r : expr)
| ECompound (l r : expr)
| ECast (e : expr) (t : wty)
| ECall (f : string) (targs : option (list wty)) (args : list expr)
| ECallV (f : expr) (args : list expr)
| EMcall (r : expr) (m : string) (targs : option (list wty)) (args : list expr)
| EAssoc (t : wty) (f : string) (targs : option (list wty)) (args : list expr)
| EContract (e : expr)                (* contract / ? / the success value *)
| EElse (e : expr) (name : option string) (els : expr)   (* e contract else |name| els *)
| EField (e : expr) (f : string)
| EIdx (e : expr) (i : nat)           (* e.0 on an anonymous struct *)
| ECtor (s : string) (targs : option (list wty)) (fields : list (string * expr))
| EVariant (s v : string) (targs : option (list wty)) (fields : list (string * expr))
| EAnon (l : list expr)
| EArr (l : list expr)
| ERep (e : expr) (n : nat)
| EUnwritten
| ECarry (a b : expr)                 (* +@ and *@ *)
| ERepD (e : expr) (n : expr) (len : lenv)
    (* [e; n] with n not a literal: [len] is its value, or the dependence parameter that it names *)
| EAssocC (t : wty) (c : string)        (* an implanted constant *)
| EQual (t : wty) (p f : string) (args : list expr)     (* (T impl P)::f(..) *)
| EQualC (t : wty) (p c : string)                       (* (T impl P)::c *)
| EBound (p : string) (f : string) (targs : option (list wty)) (args : list expr)  (* T::f, T a parameter *)
| ECondName (c : expr) (x : string)   (* a condition that binds its payload: c -> x *)
| ECondLet (p : pattern) (e : expr)   (* a condition that matches: let p = e *)
| EGuard (g body : expr)              (* a match arm with a guard *)
| EIf (c : expr) (bnd : option string) (a : expr) (els : option (option string * expr))
| EMatch (e : expr) (arms : list (pattern * expr))
| EBlock (label : option string) (l : list stmt)
| ELoop (label : option string) (c : option expr) (body : expr) (els : option (option string * expr))
| ERet (e : option expr)
| EBreak (label : option string) (e : option expr)
| EContinue
| EExpress (label : option string) (e : expr)
| ETrap

with pattern :=
| PWild
| POr (a b : pattern)                   (* p | q *)
| PWildV (x : string)                   (* wild(x) *)
| PBind (x : string)
| PLit (e : expr)
| PStr
| PStruct (s : string) (fields : list (string * pattern))
| PVariant (s v : string) (fields : list (string * pattern))
| PTuple (l : list pattern)
| PSliceP (l : list pattern)
| PRange (a b : expr)
| PAt (x : string) (p : pattern)

with stmt :=
| SLet (x : string) (ann : option wty) (e : option expr)
| SPat (p : pattern) (ann : option wty) (e : expr)
| SStatic (x : string) (ann : option wty) (e : expr)
| SLetElse (p : pattern) (ann : option wty) (e : expr) (name : option string) (els : expr)
| SExpr (e : expr).

Record sdecl := Struct_ { s_name : string; s_gen : list string; s_fields : list (string * wty) }.
Record edecl := Edecl { e_name : string; e_gen : list string; e_variants : list (string * list (string * wty));
                        e_contract : bool ;
                        (* its discriminant type on the programme machine (05.md §5.11.2), where the programme
                           states it *)
                        e_discrim : option base }.
Definition Enum_ n g v c := Edecl n g v c None.
Record fdecl := Fdecl { f_name : string; f_gen : list string;
                      f_params : list (string * wty); f_ret : option wty;  (* None: -> ! *)
                      f_body : option (list stmt); f_bounds : list (string * string);
                      (* the dependence parameters that stand in the body, with their written types *)
                      f_deps : list (string * wty);
                      (* the subject bounds (09.md §9.4.2), [with impl S as p]: the subject and the protocol *)
                      f_with : list (wty * string) }.
(* a declaration without subject bounds *)
Definition Fn_ n g p r b bo d := Fdecl n g p r b bo d [].
(* What §5.10 compares of a subroutine pointer type, the types apart (the routes, the invocation interface, the
   variadic and airside status, the generic parameters with their bounds, [!] against a return type, the subject
   bounds), as one datum that the programme states: of a written type in [TFnP], of a subroutine among its bounds
   under the name "#sig", which no generic parameter has. *)
Definition sig_items (f : fdecl) : string :=
  fold_right String.append EmptyString
             (map snd (filter (fun b => String.eqb (fst b) "#sig") (f_bounds f))).
(* m_self: None = no receiver; Some None = by value; Some (Some (t, m)) = by reference *)
Record mdecl := Meth { m_self : option (option (tribe * mods)); m_fn : fdecl;
                      m_bracket : bool (* the self parameter is bracketed (09.md §9.1) *) }.
Record idecl := Impl_ { i_gen : list string; i_self : wty; i_proto : option string; i_methods : list mdecl;
                        i_consts : list (string * option wty * expr); i_bounds : list (string * string); i_key : string }.

Record pdecl := Proto_ { pr_name : string; pr_super : list string; pr_methods : list mdecl;
                         pr_consts : list (string * wty) }.

Record program := Prog {
  p_structs : list sdecl; p_enums : list edecl; p_fns : list fdecl; p_impls : list idecl; p_protos : list pdecl;
  p_top : list stmt;                (* statics; other statements are read as the body of one subroutine *)
  (* the outermost expressions that lie in no declaration with a unit of its own: lengths in
     signatures and field types, operands of a global [instruct]; each with a name and the type expected *)
  p_outer : list (string * option wty * expr)
}.
