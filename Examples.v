(* Programmes of the texts, run by vm_compute: verdict and the types of the named bindings.
   The expected answers are those of a reference implementation of §5.12. *)
From M3 Require Import Compare.
Open Scope string_scope.
(* declarations that the examples share *)

Definition the_structs := [(Struct_ "vec"%string ["T"%string] [("n"%string, (TB (BInt 9)))]); (Struct_ "user"%string [] [("name"%string, (TSlice Shared (Mods false false false) (TB (BInt 4)))); ("age"%string, (TB (BInt 4)))]); (Struct_ "V"%string ["T"%string] [("x"%string, (TVar "T"%string))])].
Definition the_enums := [(Enum_ "verdict"%string ["T"%string; "F"%string] [("Pass"%string, [("0"%string, (TVar "T"%string))]); ("Fail"%string, [("0"%string, (TVar "F"%string))])] true); (Enum_ "switch"%string ["T"%string] [("on"%string, [("0"%string, (TVar "T"%string))]); ("off"%string, [("0"%string, (TB BVoid))])] true); (Enum_ "switch_inv"%string ["T"%string] [("off"%string, [("0"%string, (TB BVoid))]); ("on"%string, [("0"%string, (TVar "T"%string))])] true)].
Definition the_fns := [(Fn_ "trap"%string [] [] None None [] []); (Fn_ "identity"%string ["T"%string] [("x"%string, (TVar "T"%string))] (Some (TVar "T"%string)) None [] []); (Fn_ "default_value"%string ["T"%string] [] (Some (TVar "T"%string)) None [] []); (Fn_ "take_si4"%string [] [("x"%string, (TB (BInt 2)))] (Some (TB BVoid)) None [] []); (Fn_ "take_ui1"%string [] [("x"%string, (TB (BInt 4)))] (Some (TB BVoid)) None [] []); (Fn_ "look"%string [] [("x"%string, (TRef Shared (Mods false false false) (TB (BInt 2))))] (Some (TB BVoid)) None [] []); (Fn_ "look_slice"%string [] [("x"%string, (TSlice Shared (Mods false false false) (TB (BInt 2))))] (Some (TB BVoid)) None [] [])].
Definition the_impls := [(Impl_ ["T"%string] (TApp "vec"%string [(TVar "T"%string)]) None [(Meth None (Fn_ "new"%string [] [] (Some TSelf) None [] []) false); (Meth (Some (Some (Shared, (Mods true false false)))) (Fn_ "push"%string [] [("x"%string, (TVar "T"%string))] (Some (TB BVoid)) None [] []) false); (Meth (Some (Some (Shared, (Mods false false false)))) (Fn_ "get"%string [] [] (Some (TVar "T"%string)) None [] []) false); (Meth (Some (Some (Shared, (Mods false false false)))) (Fn_ "len"%string [] [] (Some (TB (BInt 9))) None [] []) false)] [] [] "i0"%string)].
Definition the_top := [(SStatic "c"%string (Some (TApp "verdict"%string [(TB BVoid); (TB BVoid)])) (ECall "default_value"%string (Some [(TApp "verdict"%string [(TB BVoid); (TB BVoid)])]) [])); (SStatic "two"%string (Some (TArr (TB (BInt 2)) (TLen (LNum 2)))) (EArr [(EInt None); (EInt None)]))].

(* let n = 42;   -- n: saddr *)
Definition p_default_int : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "n"%string None (Some (EInt None)))]) []).
Example default_int : verdict_of p_default_int (Some [("n"%string, (Ty (FB (BInt 8)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let m: si4 = 42;   -- m: si4 *)
Definition p_written : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "m"%string (Some (TB (BInt 2))) (Some (EInt None)))]) []).
Example written : verdict_of p_written (Some [("m"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let m: si4 = 42; let r = identity(m);   -- r: si4 *)
Definition p_generic_result : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "m"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "r"%string None (Some (ECall "identity"%string None [(EName "m"%string)])))]) []).
Example generic_result : verdict_of p_generic_result (Some [("r"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let d: si4 = default_value();   -- d: si4 *)
Definition p_from_annotation : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "d"%string (Some (TB (BInt 2))) (Some (ECall "default_value"%string None [])))]) []).
Example from_annotation : verdict_of p_from_annotation (Some [("d"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let y = default_value(); take_si4(y);   -- y: si4 *)
Definition p_from_use : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "y"%string None (Some (ECall "default_value"%string None []))); (SExpr (ECall "take_si4"%string None [(EName "y"%string)]))]) []).
Example from_use : verdict_of p_from_use (Some [("y"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let mut w = vec::new(); let m: si4 = 1; w.push(m);   -- w: vec[si4] *)
Definition p_collection : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "w"%string None (Some (EAssoc (TApp "vec"%string [TQ]) "new"%string None []))); (SLet "m"%string (Some (TB (BInt 2))) (Some (EInt None))); (SExpr (EMcall (EName "w"%string) "push"%string None [(EName "m"%string)]))]) []).
Example collection : verdict_of p_collection (Some [("w"%string, (Ty (FApp "vec"%string 1) [(Ty (FB (BInt 2)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let m: si4 = 1; let mut b = 0; b = m;   -- b: si4 *)
Definition p_assigned : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "m"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "b"%string None (Some (EInt None))); (SExpr (EAssign (EName "b"%string) (EName "m"%string)))]) []).
Example assigned : verdict_of p_assigned (Some [("b"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let msg = if c then "yes" else "no";   -- msg: &[ui1] *)
Definition p_common_strings : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "msg"%string None (Some (EIf (EName "c"%string) None (EStr 3) (Some (None, (EStr 2))))))]) []).
Example common_strings : verdict_of p_common_strings (Some [("msg"%string, (Ty (FRef Shared (Mods false false false) Slc) [(Ty (FB (BInt 4)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let mut s = "abc"; s = "de";   -- s: &[ui1] *)
Definition p_string_reassigned : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "s"%string None (Some (EStr 3))); (SExpr (EAssign (EName "s"%string) (EStr 2)))]) []).
Example string_reassigned : verdict_of p_string_reassigned (Some [("s"%string, (Ty (FRef Shared (Mods false false false) Slc) [(Ty (FB (BInt 4)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let h = identity(&two); look_slice(h);   -- h: &[si4; 2] *)
Definition p_keeps_array : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "h"%string None (Some (ECall "identity"%string None [(ERef Shared (Mods false false false) (EName "two"%string))]))); (SExpr (ECall "look_slice"%string None [(EName "h"%string)]))]) []).
Example keeps_array : verdict_of p_keeps_array (Some [("h"%string, (Ty (FRef Shared (Mods false false false) One) [(Ty FArr [(Ty (FB (BInt 2)) []); (Ty (FLen (LNum 2)) [])])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let mut b: si4 = 0; let q = $mut b; look(q);   -- q: $mut si4 *)
Definition p_use_changes_nothing : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "b"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "q"%string None (Some (ERef Excl (Mods true false false) (EName "b"%string)))); (SExpr (ECall "look"%string None [(EName "q"%string)]))]) []).
Example use_changes_nothing : verdict_of p_use_changes_nothing (Some [("q"%string, (Ty (FRef Excl (Mods true false false) One) [(Ty (FB (BInt 2)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let mut b: si4 = 0; let t: &si4 = identity($mut b);   -- t: &si4 *)
Definition p_result_decays : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "b"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "t"%string (Some (TRef Shared (Mods false false false) (TB (BInt 2)))) (Some (ECall "identity"%string None [(ERef Excl (Mods true false false) (EName "b"%string))])))]) []).
Example result_decays : verdict_of p_result_decays (Some [("t"%string, (Ty (FRef Shared (Mods false false false) One) [(Ty (FB (BInt 2)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let list: [&[ui1]; 2] = ["a", "bc"];   -- list: [&[ui1]; 2] *)
Definition p_each_element_decays : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "list"%string (Some (TArr (TSlice Shared (Mods false false false) (TB (BInt 4))) (TLen (LNum 2)))) (Some (EArr [(EStr 1); (EStr 2)])))]) []).
Example each_element_decays : verdict_of p_each_element_decays (Some [("list"%string, (Ty FArr [(Ty (FRef Shared (Mods false false false) Slc) [(Ty (FB (BInt 4)) [])]); (Ty (FLen (LNum 2)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let words = ["a", "bc"];   -- words: [&[ui1]; 2] *)
Definition p_words : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "words"%string None (Some (EArr [(EStr 1); (EStr 2)])))]) []).
Example words : verdict_of p_words (Some [("words"%string, (Ty FArr [(Ty (FRef Shared (Mods false false false) Slc) [(Ty (FB (BInt 4)) [])]); (Ty (FLen (LNum 2)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let bits = cellbits::prog * 4;   -- bits: uaddr *)
Definition p_cellbits : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "bits"%string None (Some (EArith ECellbits (EInt None))))]) []).
Example cellbits : verdict_of p_cellbits (Some [("bits"%string, (Ty (FB (BInt 9)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let half = 2 * 1.5;   -- half: fe8s23 *)
Definition p_float_wins : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "half"%string None (Some (EArith (EInt None) (EFlt None))))]) []).
Example float_wins : verdict_of p_float_wins (Some [("half"%string, (Ty (FB (BFlt 0)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* static count = 0; fn f() { take_ui1(count); }   -- rejected *)
Definition p_static_from_use : program := (Prog the_structs the_enums (the_fns ++ [(Fn_ "f"%string [] [] (Some (TB BVoid)) (Some [(SExpr (ECall "take_ui1"%string None [(EName "count"%string)]))]) [] [])]) the_impls [] (the_top ++ [(SStatic "count"%string None (EInt None))]) []).
Example static_from_use : verdict_of p_static_from_use None = 1.
Proof. vm_compute. reflexivity. Qed.

(* let e = default_value();   -- rejected *)
Definition p_nothing_determines : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "e"%string None (Some (ECall "default_value"%string None [])))]) []).
Example nothing_determines : verdict_of p_nothing_determines None = 1.
Proof. vm_compute. reflexivity. Qed.

(* let v;   -- v: void *)
Definition p_no_value : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "v"%string None None)]) []).
Example no_value : verdict_of p_no_value (Some [("v"%string, (Ty (FB BVoid) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let x = if c then 1~si4 else return;   -- x: si4 *)
Definition p_jump_arm : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "x"%string None (Some (EIf (EName "c"%string) None (EInt (Some (BInt 2))) (Some (None, (ERet None))))))]) []).
Example jump_arm : verdict_of p_jump_arm (Some [("x"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let x = trap();   -- x: void *)
Definition p_diverges : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "x"%string None (Some (ECall "trap"%string None [])))]) []).
Example diverges : verdict_of p_diverges (Some [("x"%string, (Ty (FB BVoid) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let x = if c then 1 else 2; take_ui1(x);   -- x: ui1 *)
Definition p_both_branches_literal : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "x"%string None (Some (EIf (EName "c"%string) None (EInt None) (Some (None, (EInt None)))))); (SExpr (ECall "take_ui1"%string None [(EName "x"%string)]))]) []).
Example both_branches_literal : verdict_of p_both_branches_literal (Some [("x"%string, (Ty (FB (BInt 4)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let x = if c { take_si4(1); };   -- x: void *)
Definition p_no_else : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "x"%string None (Some (EIf (EName "c"%string) None (EBlock None [(SExpr (ECall "take_si4"%string None [(EInt None)]))]) None)))]) []).
Example no_else : verdict_of p_no_else (Some [("x"%string, (Ty (FB BVoid) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let p: %ui1 = default_value(); let q = p + 1;   -- q: %ui1 *)
Definition p_add_address : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "p"%string (Some (TRef Unm (Mods false false false) (TB (BInt 4)))) (Some (ECall "default_value"%string None []))); (SLet "q"%string None (Some (EAdd (EName "p"%string) (EInt None))))]) []).
Example add_address : verdict_of p_add_address (Some [("q"%string, (Ty (FRef Unm (Mods false false false) One) [(Ty (FB (BInt 4)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let a: si4 = 1; let b = a - 2;   -- b: si4 *)
Definition p_subtract_numbers : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "a"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "b"%string None (Some (EAdd (EName "a"%string) (EInt None))))]) []).
Example subtract_numbers : verdict_of p_subtract_numbers (Some [("b"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let a: si4 = 1; let b: ui1 = 2; let c2 = a + b;   -- rejected *)
Definition p_two_types : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "a"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "b"%string (Some (TB (BInt 4))) (Some (EInt None))); (SLet "c2"%string None (Some (EAdd (EName "a"%string) (EName "b"%string))))]) []).
Example two_types : verdict_of p_two_types None = 1.
Proof. vm_compute. reflexivity. Qed.

(* let mut a = default_value(); a = &a;   -- rejected *)
Definition p_contains_itself : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "a"%string None (Some (ECall "default_value"%string None []))); (SExpr (EAssign (EName "a"%string) (ERef Shared (Mods false false false) (EName "a"%string))))]) []).
Example contains_itself : verdict_of p_contains_itself None = 1.
Proof. vm_compute. reflexivity. Qed.

(* let a: bool = 1;   -- rejected *)
Definition p_literal_not_bool : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "a"%string (Some (TApp "verdict"%string [(TB BVoid); (TB BVoid)])) (Some (EInt None)))]) []).
Example literal_not_bool : verdict_of p_literal_not_bool None = 1.
Proof. vm_compute. reflexivity. Qed.

(* let u = user.{ .name = "a", .age = 1 }; let n = u.name; let g = u.age;   -- n: &[ui1], g: ui1, u: user *)
Definition p_field : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "u"%string None (Some (ECtor "user"%string None [("name"%string, (EStr 1)); ("age"%string, (EInt None))]))); (SLet "n"%string None (Some (EField (EName "u"%string) "name"%string))); (SLet "g"%string None (Some (EField (EName "u"%string) "age"%string)))]) []).
Example field : verdict_of p_field (Some [("u"%string, (Ty (FApp "user"%string 0) [])); ("n"%string, (Ty (FRef Shared (Mods false false false) Slc) [(Ty (FB (BInt 4)) [])])); ("g"%string, (Ty (FB (BInt 4)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let u = user.{ .name = "a", .age = 1 }; let r = &u; let g = r.age;   -- r: &user, g: ui1 *)
Definition p_field_through_reference : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "u"%string None (Some (ECtor "user"%string None [("name"%string, (EStr 1)); ("age"%string, (EInt None))]))); (SLet "r"%string None (Some (ERef Shared (Mods false false false) (EName "u"%string)))); (SLet "g"%string None (Some (EField (EName "r"%string) "age"%string)))]) []).
Example field_through_reference : verdict_of p_field_through_reference (Some [("r"%string, (Ty (FRef Shared (Mods false false false) One) [(Ty (FApp "user"%string 0) [])])); ("g"%string, (Ty (FB (BInt 4)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let m: si4 = 1; let p = &m; let v = *p;   -- p: &si4, v: si4 *)
Definition p_deref : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "m"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "p"%string None (Some (ERef Shared (Mods false false false) (EName "m"%string)))); (SLet "v"%string None (Some (EDeref (EName "p"%string))))]) []).
Example deref : verdict_of p_deref (Some [("p"%string, (Ty (FRef Shared (Mods false false false) One) [(Ty (FB (BInt 2)) [])])); ("v"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let s: &[si4] = &two; let n = s.len;   -- n: uaddr *)
Definition p_slice_length : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "s"%string (Some (TSlice Shared (Mods false false false) (TB (BInt 2)))) (Some (ERef Shared (Mods false false false) (EName "two"%string)))); (SLet "n"%string None (Some (EField (EName "s"%string) "len"%string)))]) []).
Example slice_length : verdict_of p_slice_length (Some [("n"%string, (Ty (FB (BInt 9)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let a: si4 = 1; let b = a.neg(); let c2 = 5; let d = c2.neg(); impl si4 { fn neg(self) -> si4; } impl saddr { fn neg(self) -> uaddr; }   -- b: si4, d: uaddr *)
Definition p_method_of_the_right_block : program := (Prog the_structs the_enums the_fns (the_impls ++ [(Impl_ [] (TB (BInt 2)) None [(Meth (Some None) (Fn_ "neg"%string [] [] (Some (TB (BInt 2))) None [] []) false)] [] [] "i1"%string); (Impl_ [] (TB (BInt 8)) None [(Meth (Some None) (Fn_ "neg"%string [] [] (Some (TB (BInt 9))) None [] []) false)] [] [] "i2"%string)]) [] (the_top ++ [(SLet "a"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "b"%string None (Some (EMcall (EName "a"%string) "neg"%string None []))); (SLet "c2"%string None (Some (EInt None))); (SLet "d"%string None (Some (EMcall (EName "c2"%string) "neg"%string None [])))]) []).
Example method_of_the_right_block : verdict_of p_method_of_the_right_block (Some [("b"%string, (Ty (FB (BInt 2)) [])); ("d"%string, (Ty (FB (BInt 9)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let mut w = vec::new(); w.push(2~si4); let x = w.get();   -- x: si4 *)
Definition p_generic_method : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "w"%string None (Some (EAssoc (TApp "vec"%string [TQ]) "new"%string None []))); (SExpr (EMcall (EName "w"%string) "push"%string None [(EInt (Some (BInt 2)))])); (SLet "x"%string None (Some (EMcall (EName "w"%string) "get"%string None [])))]) []).
Example generic_method : verdict_of p_generic_method (Some [("x"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let b = V.{ .x = 1 }; take_ui1(b.x);   -- b: V[ui1] *)
Definition p_struct_argument : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "b"%string None (Some (ECtor "V"%string None [("x"%string, (EInt None))]))); (SExpr (ECall "take_ui1"%string None [(EField (EName "b"%string) "x"%string)]))]) []).
Example struct_argument : verdict_of p_struct_argument (Some [("b"%string, (Ty (FApp "V"%string 1) [(Ty (FB (BInt 4)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let t = .{1~si4, "ab"}; let .{a, b} = t;   -- a: si4, b: &[ui1; 2] *)
Definition p_pattern : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "t"%string None (Some (EAnon [(EInt (Some (BInt 2))); (EStr 2)]))); (SPat (PTuple [(PBind "a"%string); (PBind "b"%string)]) None (EName "t"%string))]) []).
Example pattern : verdict_of p_pattern (Some [("a"%string, (Ty (FB (BInt 2)) [])); ("b"%string, (Ty (FRef Shared (Mods false false false) One) [(Ty FArr [(Ty (FB (BInt 4)) []); (Ty (FLen (LNum 2)) [])])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let k: ui1 = 1; let w = match k { 0 -> "nobody"; ? -> "x"; };   -- w: &[ui1] *)
Definition p_match_arms : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "k"%string (Some (TB (BInt 4))) (Some (EInt None))); (SLet "w"%string None (Some (EMatch (EName "k"%string) [((PLit (EInt None)), (EStr 6)); (PWild, (EStr 1))])))]) []).
Example match_arms : verdict_of p_match_arms (Some [("w"%string, (Ty (FRef Shared (Mods false false false) Slc) [(Ty (FB (BInt 4)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let r = out: loop { break.out 3~si4; };   -- r: si4 *)
Definition p_loop_value : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "r"%string None (Some (ELoop (Some "out"%string) None (EBlock None [(SExpr (EBreak (Some "out"%string) (Some (EInt (Some (BInt 2))))))]) None)))]) []).
Example loop_value : verdict_of p_loop_value (Some [("r"%string, (Ty (FB (BInt 2)) []))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let p = 4096 as %ui1;   -- p: %ui1 *)
Definition p_cast_operand : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "p"%string None (Some (ECast (EInt None) (TRef Unm (Mods false false false) (TB (BInt 4))))))]) []).
Example cast_operand : verdict_of p_cast_operand (Some [("p"%string, (Ty (FRef Unm (Mods false false false) One) [(Ty (FB (BInt 4)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let a = c; let b = !a;   -- b: verdict[void, void] *)
Definition p_not_in_two_places : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "a"%string None (Some (EName "c"%string))); (SLet "b"%string None (Some (ENot (EName "a"%string))))]) []).
Example not_in_two_places : verdict_of p_not_in_two_places (Some [("b"%string, (Ty (FApp "verdict"%string 2) [(Ty (FB BVoid) []); (Ty (FB BVoid) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let mut x: si4 = 0; let mut y: si4 = 0; let r = if c then &x else $y;   -- r: &si4 *)
Definition p_shared_and_exclusive : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "x"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "y"%string (Some (TB (BInt 2))) (Some (EInt None))); (SLet "r"%string None (Some (EIf (EName "c"%string) None (ERef Shared (Mods false false false) (EName "x"%string)) (Some (None, (ERef Excl (Mods false false false) (EName "y"%string)))))))]) []).
Example shared_and_exclusive : verdict_of p_shared_and_exclusive (Some [("r"%string, (Ty (FRef Shared (Mods false false false) One) [(Ty (FB (BInt 2)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.

(* let a = if c then &two else &[1~si4, 2, 3];   -- a: &[si4] *)
Definition p_array_of_two_lengths : program := (Prog the_structs the_enums the_fns the_impls [] (the_top ++ [(SLet "a"%string None (Some (EIf (EName "c"%string) None (ERef Shared (Mods false false false) (EName "two"%string)) (Some (None, (ERef Shared (Mods false false false) (EArr [(EInt (Some (BInt 2))); (EInt None); (EInt None)])))))))]) []).
Example array_of_two_lengths : verdict_of p_array_of_two_lengths (Some [("a"%string, (Ty (FRef Shared (Mods false false false) Slc) [(Ty (FB (BInt 2)) [])]))]) = 0.
Proof. vm_compute. reflexivity. Qed.
