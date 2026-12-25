(* What the translator takes from one construct is what §5.12 states of it, and the two relations of a
   whole text are the same. *)
From M3 Require Export Annex Assemble Instance.

Lemma mapi_in {A B} (pr : out -> list B) (H0 : pr o0 = []) (Ha : forall a b, pr (a +++ b) = pr a ++ pr b)
  (f : nat -> A -> out) x : forall l i,
  In x (pr (mapi f i l)) <-> exists j y, nth_error l j = Some y /\ In x (pr (f (i + j) y)).
Proof.
  induction l as [|a l IH]; intros i; simpl mapi.
  - rewrite H0. split; [intros []|]. intros (j & y & N & _). destruct j; discriminate N.
  - rewrite Ha, in_app_iff, IH. split.
    + intros [I|(j & y & N & I)].
      * exists 0, a. rewrite Nat.add_0_r. auto.
      * exists (S j), y. rewrite Nat.add_succ_r. auto.
    + intros (j & y & N & I). destruct j as [|j]; simpl in N.
      * inversion N; subst. rewrite Nat.add_0_r in I. auto.
      * right. exists j, y. rewrite Nat.add_succ_r in I. auto.
Qed.
Lemma mapi_rels {A} (f : nat -> A -> out) x l i :
  In x (orels (mapi f i l)) <-> exists j y, nth_error l j = Some y /\ In x (orels (f (i + j) y)).
Proof. apply mapi_in; reflexivity. Qed.
Lemma mapi_reqs {A} (f : nat -> A -> out) x l i :
  In x (oreqs (mapi f i l)) <-> exists j y, nth_error l j = Some y /\ In x (oreqs (f (i + j) y)).
Proof. apply mapi_in; reflexivity. Qed.
Lemma mapi_marks {A} (f : nat -> A -> out) x l i :
  In x (omarks (mapi f i l)) <-> exists j y, nth_error l j = Some y /\ In x (omarks (f (i + j) y)).
Proof. apply mapi_in; reflexivity. Qed.
Lemma mapi_cons {A} (f : nat -> A -> out) x l i :
  In x (ocons (mapi f i l)) <-> exists j y, nth_error l j = Some y /\ In x (ocons (f (i + j) y)).
Proof. apply mapi_in; reflexivity. Qed.
Lemma mapi_fall {A} (f : nat -> A -> out) x l i :
  In x (ofall (mapi f i l)) <-> exists j y, nth_error l j = Some y /\ In x (ofall (f (i + j) y)).
Proof. apply mapi_in; reflexivity. Qed.
Lemma mapi_open {A} (f : nat -> A -> out) x l i :
  In x (oopen (mapi f i l)) <-> exists j y, nth_error l j = Some y /\ In x (oopen (f (i + j) y)).
Proof. apply mapi_in; reflexivity. Qed.

Ltac unf := unfold local, lengths_, lit_, form_, verdict_, eq_, flow, value_to, void_to, jump_, instance_, bind_, matched_,
  payload_, condition_, pointer_, through, idx_, R, Q, mark, named_, opened, construct, falls, bad, o0 in *;
  cbn [local_e local_p local_s orels oreqs omarks ocons ofall oopen oapp fst snd] in *;
  rewrite ?inst_node in *.

Ltac split_in :=
  repeat (progress unf || match goal with
  | H : In _ [] |- _ => destruct H
  | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H|H]
  | H : In _ (snd (inst _ _ _ _ _)) |- _ => apply inst_written in H
  | H : In _ (flat_map _ (pbinds _ _)) |- _ => apply in_flat_map in H; destruct H as (? & ? & H)
  | H : In _ (flat_map (length_rels _ _) _) |- _ => apply in_flat_map in H; destruct H as (? & ? & H)
  | H : In _ (orels (mapi _ _ _)) |- _ => apply mapi_rels in H; destruct H as (? & ? & ? & H)
  | H : In _ (oreqs (mapi _ _ _)) |- _ => apply mapi_reqs in H; destruct H as (? & ? & ? & H)
  | H : In _ (omarks (mapi _ _ _)) |- _ => apply mapi_marks in H; destruct H as (? & ? & ? & H)
  | H : In _ (ocons (mapi _ _ _)) |- _ => apply mapi_cons in H; destruct H as (? & ? & ? & H)
  | H : In _ (ofall (mapi _ _ _)) |- _ => apply mapi_fall in H; destruct H as (? & ? & ? & H)
  | H : In _ (oopen (mapi _ _ _)) |- _ => apply mapi_open in H; destruct H as (? & ? & ? & H)
  | H : In _ (map Node _) |- _ => apply in_map_iff in H; destruct H as (? & <- & H)
  | H : In ?x (_ :: _) |- _ => destruct H as [H|H]; [subst x || (inversion H; subst; clear H)|]
  | H : context [match ?x with _ => _ end] |- _ => destruct x eqn:?
  | H : None = Some _ |- _ => discriminate H
  | |- context [0 + ?x] => change (0 + x) with x
  | H : context [0 + ?x] |- _ => change (0 + x) with x in H
  | H : context [?x + 0] |- _ => rewrite (Nat.add_0_r x) in H
  | |- context [?x + 0] => rewrite (Nat.add_0_r x)
  | |- context [?x + 1] => is_var x; rewrite (Nat.add_1_r x)
  | H : context [?x + 1] |- _ => is_var x; rewrite (Nat.add_1_r x) in H
  | H : is_construct _ = true |- _ => discriminate H
  | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst
  | H : In _ (holes _ _) |- _ => unfold holes in H; apply in_map_iff in H; destruct H as (? & <- & H)
  | H : (?a =? ?b) = true |- _ => apply Nat.eqb_eq in H
  | H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H
  | H : Some _ = None |- _ => discriminate H
  end).

Strategy opaque [jumps jumps_ targets flow_ inst signature construction matchc].
Section One.
Variable P : program.
Lemma item6_rels p x : orels (item6 P p x) = [] /\ oreqs (item6 P p x) = [] /\ omarks (item6 P p x) = [] /\
  oopen (item6 P p x) = [] /\ ofall (item6 P p x) = [].
Proof. unfold item6. destruct x; try destruct (jumps _ _); auto. Qed.

(* the matches that the tables' premises need *)
Ltac side := eauto; try reflexivity; try congruence; try eassumption.

(* ---------------------------------------------------------------- from the translator to the annex *)
Local Hint Constructors written writes bound_const uses composite has_form boolean equates annotation required
  yields yields_void may_fall is_value_construct element operand stores introduces literal cast_operand
  condition payload node_of own_node has_receiver through_nodes jumps_at result numeric stated gives_at
  through_at asks length_written : annex.
Local Hint Unfold composed bound_method failure_ : annex.
Local Hint Extern 2 => match goal with |- forall x, _ = EName x -> _ => intros ? E; (inversion E; subst; assumption) || discriminate E end : annex.
Local Hint Extern 3 (_ <> _) => congruence : annex.
Lemma in_seq_lt x n : In x (seq 0 n) -> x < n.
Proof. intros H. apply in_seq in H. lia. Qed.
(* a value stored into a binding: with or without written type *)
Ltac assigned := match goal with
  | H : lookup _ _ = Some ?b |- stated _ _ (Fl _ (bnode ?b)) =>
      destruct (bopen b) eqn:?;
      [eapply st_initializer; [eapply s_assign; eassumption | assumption]
      |eapply st_assignable; [eapply r_assigned; eassumption | assumption]]
  end.
Lemma arm_yields p g y (arms : list (pattern * expr)) o i a b : nth_error arms i = Some a ->
  b = match snd a with EGuard _ c => c | c => c end -> yields (XE p g (EMatch y arms) o) b (tyof (i :: 4 :: p)) p.
Proof. intros H ->. constructor; auto. Qed.
Lemma bound_use P0 p g tp name targs args o (b : string * string) md :
  List.find (fun b => String.eqb (fst b) tp &&
               match pmethod P0 (snd b) name with Some _ => true | None => false end) (sbounds g) = Some b ->
  pmethod P0 (snd b) name = Some md ->
  length args = length (u_params (signature (m_fn md) targs p [2] (Some (At p [1])) [])) ->
  uses P0 (XE p g (EBound tp name targs args) o) (signature (m_fn md) targs p [2] (Some (At p [1])) []).
Proof. intros A B C. constructor; auto. exists b. auto. Qed.
(* the initializer of a declaration, with or without written type *)
Ltac initial := match goal with
  | J : jumps _ ?y = false |- stated _ (XS ?p _ (SLet ?x ?a _)) (Fl ?v _) =>
      destruct (written_ann a) eqn:W;
      [eapply st_assignable; [eapply r_init; exact W | exact J]
      |change (Fl v (tyof p)) with (Fl v (bnode (Bd (tyof p) true p x)));
       eapply st_initializer; [eapply s_let; unfold is_open; rewrite W; reflexivity | exact J]]
  | J : jumps _ ?y = false |- stated _ (XS ?p _ (SStatic ?x ?a _)) (Fl ?v _) =>
      destruct (written_ann a) eqn:W;
      [eapply st_assignable; [eapply r_init_static; exact W | exact J]
      |change (Fl v (tyof p)) with (Fl v (bnode (Bd (tyof p) true p x)));
       eapply st_initializer; [eapply s_static; unfold is_open; rewrite W; reflexivity | exact J]]
  end.
Ltac arm := match goal with
  | H : nth_error ?arms ?i = Some ?a, E : snd ?a = _, J : jumps _ ?v = false
    |- stated _ _ (Fl (tyof (?i :: 4 :: ?p)) (tyof ?p)) =>
      eapply (st_value _ _ v); [eapply arm_yields; [exact H | rewrite E; reflexivity] | exact J]
  | H : nth_error ?arms ?i = Some ?a, E : snd ?a = EGuard _ _ |- stated _ _ (Node (At (?i :: 3 :: _) _)) =>
      destruct a; cbn in E; subst; apply st_node;
      first [eapply n_guard; eassumption | eapply n_payload; eapply pl_guard; eassumption]
  end.
(* the result, or the divergence, of a method that a bound of a parameter gives *)
(* one tactic for each shape of relation *)
Ltac prem := first [eassumption | reflexivity | (match goal with H : block_expresses _ _ = _ |- _ => rewrite H; assumption end) | (apply in_seq_lt; assumption) | congruence
  | (intros ? E; (inversion E; subst; assumption) || discriminate E) | solve [eauto 3 with annex]].
Ltac by_con := econstructor; repeat prem.
Ltac bound_ := match goal with
  | |- stated _ (XE _ _ (EBound _ _ _ _) _) (Eq _ _) =>
      solve [eapply st_result; eapply res_bound; [eapply bound_use; eassumption | eassumption]
            | apply st_equated; by_con]
  | |- stated _ (XE _ _ (EBound _ _ _ _) _) (NoVal _) =>
      solve [apply st_jump; eapply j_bound; [eapply bound_use; eassumption | eassumption]]
  | H : In ?r (u_rels _) |- stated _ (XE _ _ (EBound _ _ _ _) _) ?r =>
      solve [eapply st_signature; [eapply bound_use; eassumption | exact H]]
  | J : jumps _ _ = false |- stated _ (XE _ _ (EBound _ _ _ _) _) (Fl _ _) =>
      solve [eapply st_assignable; [eapply r_bound_arg; [eapply bound_use; eassumption | eassumption | eassumption] | exact J]]
  end.
Ltac close :=
  match goal with
  | H : In ?n (lengths ?t), K : In ?r (length_rels _ _ ?n) |- stated _ _ ?r =>
      solve [eapply st_length; [by_con | exact H | exact K]]
  | H : In ?r (shaped _ _ _) |- stated _ _ ?r =>
      solve [eapply st_form; [by_con | exact H]
            | eapply st_form; [eapply f_fn; repeat prem | first [exact H | match goal with E : u_ret _ = _ |- _ => rewrite E; exact H end]]
            | eapply st_void; [by_con | apply in_or_app; left; exact H]]
  | H : In ?r (snd (inst _ _ _ _ _)) |- _ => fail
  | H : written _ _ _ _ _ ?r |- stated _ _ ?r => solve [eapply M322; [by_con | exact H]]
  | H : In ?r (u_rels _) |- stated _ _ ?r =>
      solve [eapply st_signature; [by_con | exact H]]
  | H : In ?r (c_rels _) |- stated _ _ ?r => solve [eapply st_composite; [by_con | exact H]]
  | |- stated _ _ (Eq _ _) =>
      solve [apply st_equated; by_con
            | eapply st_result; by_con]
  | |- stated _ _ (Node _) => apply st_node;
      solve [by_con | eapply n_expr; by_con | eapply n_hole; repeat prem | apply n_hole_v; repeat prem
            | apply n_holes; repeat prem | eapply n_through; by_con | eapply n_payload; by_con
            | eapply n_composite; by_con | eapply n_pcomposite; by_con | eapply n_call_decl; by_con]
  | |- stated _ _ (Lit _ _) => solve [eapply st_lit; by_con]
  | |- stated _ _ (Def _ _) => solve [eapply st_default; by_con | eapply st_diverges; [by_con | assumption]]
  | |- stated _ _ (Cast _) => solve [apply st_cast; by_con]
  | |- stated _ (XE _ _ (ERet None) _) _ =>
      solve [eapply st_return_void; [eassumption | apply in_or_app; first [left; eassumption | right; left; reflexivity]]]
  | |- stated _ (XE _ _ (EInst _ _) _) ?r =>
      solve [eapply st_form; [eapply f_inst; repeat prem |
               first [eassumption | match goal with E : u_ret _ = _ |- _ => rewrite E; eassumption end]]
            | eapply st_signature; [eapply u_inst; repeat prem | eassumption]
            | apply st_node; eapply n_inst_ret; repeat prem]
  | |- stated _ _ (Br _) => solve [apply st_construct; by_con]
  | |- stated _ _ (NoVal _) =>
      solve [apply st_jump; first [by_con | eapply j_never; [by_con | assumption]]]
  | |- stated _ _ (Fl _ _) =>
      solve [eapply st_operand; by_con
            | eapply st_assignable; [by_con | eassumption]
            | eapply st_element; [by_con | eassumption]
            | eapply st_value; [by_con | eassumption]
            | eapply st_void; [by_con | apply in_or_app; right; left; reflexivity]]
  end.

(* a numeric operand is clause 6's; all else is §5.12's *)
Ltac side6 := match goal with
  | |- _ \/ clause6_numeric _ _ => first [solve [right; apply C6_numeric; by_con] | solve [right; constructor] | left]
  | |- _ \/ _ => left
  end.
Lemma sound_e p g x o r : In r (orels (local P (XE p g x o))) ->
  stated P (XE p g x o) r \/ clause6_numeric (XE p g x o) r.
Proof. unfold local, local_e; cbn [orels oapp]; rewrite (proj1 (item6_rels p _)); destruct x; intros H; try match goal with els : option (option string * expr) |- _ => destruct els as [[? ?]|] end; split_in; try side6; try assigned; try arm; try bound_; try (timeout 3 close). Qed.
Lemma sound_p p g q v r : In r (orels (local P (XP p g q v))) -> stated P (XP p g q v) r \/ clause6_numeric (XP p g q v) r.
Proof. destruct q; intros H; split_in; try side6; try (timeout 3 close). Qed.
Lemma sound_s p g s r : In r (orels (local P (XS p g s))) -> stated P (XS p g s) r \/ clause6_numeric (XS p g s) r.
Proof. destruct s; intros H; split_in; try side6; try initial; try (timeout 3 close). Qed.
Lemma sound_rels c r : In r (orels (local P c)) -> stated P c r \/ clause6_numeric c r.
Proof. destruct c; [apply sound_e | apply sound_p | apply sound_s]. Qed.

End One.
