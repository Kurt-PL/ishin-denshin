(* The order of declarations, and of statements that the text does not order.  The annex speaks of sets ("each
   block that offers the name") and names are unique, so a programme's declarations are listed here in the
   order of their names before anything is read off them. *)
From M3 Require Import Assemble Units Surface.
From Stdlib Require Import List Bool Arith NArith Permutation String.
Import ListNotations.

Section Sort.
Context {A : Type} (key : A -> string).
Definition leb (a b : string) : bool := match String.compare a b with Gt => false | _ => true end.
Fixpoint ins (x : A) (l : list A) : list A :=
  match l with
  | [] => [x]
  | y :: r => if leb (key x) (key y) then x :: y :: r else y :: ins x r
  end.
Definition sort (l : list A) : list A := fold_right ins [] l.

Lemma compare_trans_lt a b c : String.compare a b = Lt -> String.compare b c = Lt -> String.compare a c = Lt.
Proof.
  revert b c. induction a as [|x a IH]; intros [|y b] [|z c]; simpl; try discriminate; auto.
  unfold Ascii.compare. destruct (N.compare_spec (Ascii.N_of_ascii x) (Ascii.N_of_ascii y)) as [E|L|G];
    destruct (N.compare_spec (Ascii.N_of_ascii y) (Ascii.N_of_ascii z)) as [E2|L2|G2]; try discriminate;
    intros H1 H2.
  - rewrite E, E2, N.compare_refl. eauto.
  - rewrite E. apply N.compare_lt_iff in L2. rewrite L2. auto.
  - rewrite <- E2. apply N.compare_lt_iff in L. rewrite L. auto.
  - assert (Q : N.compare (Ascii.N_of_ascii x) (Ascii.N_of_ascii z) = Lt)
      by (apply N.compare_lt_iff; eapply N.lt_trans; eauto).
    rewrite Q. auto.
Qed.
Lemma leb_total a b : leb a b = false -> leb b a = true.
Proof.
  unfold leb. rewrite (String.compare_antisym a b). destruct (String.compare b a); simpl; congruence.
Qed.
Lemma leb_trans a b c : leb a b = true -> leb b c = true -> leb a c = true.
Proof.
  unfold leb. destruct (String.compare a b) eqn:X; try discriminate;
    destruct (String.compare b c) eqn:Y; try discriminate; intros _ _.
  - apply String.compare_eq_iff in X. subst. rewrite Y. reflexivity.
  - apply String.compare_eq_iff in X. subst. rewrite Y. reflexivity.
  - apply String.compare_eq_iff in Y. subst. rewrite X. reflexivity.
  - rewrite (compare_trans_lt _ _ _ X Y). reflexivity.
Qed.
Lemma leb_antisym a b : leb a b = true -> leb b a = true -> a = b.
Proof.
  unfold leb. rewrite (String.compare_antisym b a). destruct (String.compare a b) eqn:X; simpl; try discriminate.
  intros _ _. apply String.compare_eq_iff, X.
Qed.

Lemma ins_comm x y l : key x <> key y -> ins x (ins y l) = ins y (ins x l).
Proof.
  intros N.
  assert (XY : leb (key x) (key y) = true -> leb (key y) (key x) = false).
  { intros H. destruct (leb (key y) (key x)) eqn:E; auto. destruct N. apply leb_antisym; auto. }
  induction l as [|z r IH]; simpl.
  - destruct (leb (key x) (key y)) eqn:E.
    + rewrite (XY eq_refl). reflexivity.
    + rewrite (leb_total _ _ E). reflexivity.
  - destruct (leb (key y) (key z)) eqn:Yz, (leb (key x) (key z)) eqn:Xz; simpl; rewrite ?Yz, ?Xz.
    + destruct (leb (key x) (key y)) eqn:E.
      * rewrite (XY eq_refl). reflexivity.
      * rewrite (leb_total _ _ E). reflexivity.
    + assert (E : leb (key x) (key y) = false).
      { destruct (leb (key x) (key y)) eqn:E; auto. rewrite (leb_trans _ _ _ E Yz) in Xz. discriminate. }
      rewrite E. reflexivity.
    + assert (E : leb (key y) (key x) = false).
      { destruct (leb (key y) (key x)) eqn:E; auto. rewrite (leb_trans _ _ _ E Xz) in Yz. discriminate. }
      rewrite E. reflexivity.
    + rewrite IH. reflexivity.
Qed.
(* the listing by name of a set of declarations with distinct names *)
Theorem sort_perm l l' : Permutation l l' -> NoDup (map key l) -> sort l = sort l'.
Proof.
  intros H. induction H as [|x l l' H IH|x y l|l m n H1 IH1 H2 IH2]; simpl; intros N; auto.
  - inversion N; subst. rewrite IH; auto.
  - inversion N as [|k ks I N']; subst. apply ins_comm. intros E. apply I. left. auto.
  - rewrite IH1 by auto. apply IH2. eapply Permutation_NoDup; [apply Permutation_map, H1|exact N].
Qed.
Lemma ins_perm x l : Permutation (x :: l) (ins x l).
Proof.
  induction l as [|y r IH]; simpl; auto. destruct (leb (key x) (key y)); auto.
  eapply Permutation_trans; [apply perm_swap|]. apply perm_skip, IH.
Qed.
Lemma sort_is_perm l : Permutation l (sort l).
Proof. induction l as [|x l IH]; simpl; auto. eapply Permutation_trans; [apply perm_skip, IH|apply ins_perm]. Qed.
End Sort.

Definition const_name (c : string * option wty * expr) : string := fst (fst c).
Definition method_name (m : mdecl) : string := f_name (m_fn m).
Definition static_name (s : stmt) : string := match s with SStatic x _ _ => x | _ => ""%string end.
(* a block: its methods and constants are sets too *)
Definition norm_impl (i : idecl) : idecl :=
  Impl_ (i_gen i) (i_self i) (i_proto i) (sort method_name (i_methods i)) (sort const_name (i_consts i))
        (i_bounds i) (i_key i).
Definition canon (P : program) : program :=
  Prog (sort s_name (p_structs P)) (sort e_name (p_enums P)) (sort f_name (p_fns P))
       (sort i_key (map norm_impl (p_impls P))) (sort pr_name (p_protos P))
       (sort static_name (statics P) ++ tops P) (sort const_name (p_outer P)).

(* no two declarations of one name *)
Definition unique_names (P : program) : Prop :=
  NoDup (map s_name (p_structs P)) /\ NoDup (map e_name (p_enums P)) /\ NoDup (map f_name (p_fns P))
  /\ NoDup (map i_key (p_impls P)) /\ NoDup (map pr_name (p_protos P)) /\ NoDup (map static_name (statics P))
  /\ NoDup (map const_name (p_outer P)).
(* Q lists the declarations of P in any order: of the declarations, of the methods and constants of a block, and
   of the statics among the top statements, whose other statements keep their order *)
Definition reordering (P Q : program) : Prop :=
  Permutation (p_structs P) (p_structs Q) /\ Permutation (p_enums P) (p_enums Q) /\ Permutation (p_fns P) (p_fns Q)
  /\ Permutation (map norm_impl (p_impls P)) (map norm_impl (p_impls Q))
  /\ Permutation (p_protos P) (p_protos Q) /\ Permutation (statics P) (statics Q) /\ tops P = tops Q
  /\ Permutation (p_outer P) (p_outer Q).

Theorem canon_reordering P Q : unique_names P -> reordering P Q -> canon P = canon Q.
Proof.
  intros (Ns & Ne & Nf & Ni & Np & Nst & No) (Ss & Se & Sf & Si & Sp & Sst & T & So). unfold canon. rewrite T.
  rewrite (sort_perm const_name _ _ So No).
  rewrite (sort_perm s_name _ _ Ss Ns), (sort_perm e_name _ _ Se Ne), (sort_perm f_name _ _ Sf Nf),
    (sort_perm pr_name _ _ Sp Np), (sort_perm static_name _ _ Sst Nst).
  rewrite (sort_perm i_key _ _ Si); [reflexivity|]. rewrite map_map. exact Ni.
Qed.

(* the verdict and types of a programme *)
Definition check_text (P : program) : res env :=
  if signatures_written (canon P) then check_programme (canon P) else Rej.
Theorem order_of_declarations P Q : unique_names P -> reordering P Q -> check_text P = check_text Q.
Proof. intros N R. unfold check_text. rewrite (canon_reordering P Q N R). reflexivity. Qed.

(* a programme with type aliases: refused at an alias whose body holds an inferred type or that unfolds into itself, else expanded *)
Definition check_source (al : list alias) (P : program) : res env :=
  if aliases_written al && forallb (fun a => negb (partly P (al_type a))) al && acyclic al then check_text (with_aliases al P) else Rej.
