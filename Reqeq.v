(* Requirements, and what receives a value: the translator against the requirements of §5.12 and its item 7. *)
From M3 Require Export Complete.
Strategy opaque [jumps jumps_ targets flow_ inst signature construction matchc].

Lemma oq a b : oreqs (a +++ b) = oreqs a ++ oreqs b.
Proof. reflexivity. Qed.
Section Three.
Variable P : program.
Ltac open_ := unfold local, local_e, local_p, local_s, item6, lengths_, lit_, form_, verdict_, eq_, flow, value_to,
  void_to, jump_, instance_, bind_, matched_, payload_, condition_, pointer_, through, idx_, R, Q, mark, named_,
  opened, construct, falls, bad, o0; rewrite ?oq; cbn [oreqs oapp is_construct]; rewrite ?oq.
(* make the premises decide the translator's tests *)
Ltac decide_ := repeat match goal with
  | H : lookup ?g ?n = _ |- context [lookup ?g ?n] => rewrite H
  | H : find_fn P ?n = _ |- context [find_fn P ?n] => rewrite H
  | H : composed P ?s ?v ?t ?p ?g ?b |- context [construction P ?s ?v ?t ?p _] =>
      unfold composed in H; rewrite H
  | H : jumps P ?y = _ |- context [jumps P ?y] => rewrite H
  | H : ?n <> "void"%string |- context [String.eqb ?n "void"] =>
      rewrite (proj2 (String.eqb_neq n "void") H)
  | H : (arity_ok ?a ?t && ?c)%bool = true |- context [(arity_ok ?a ?t && ?c)%bool] => rewrite H
  | H : bopen ?d = _ |- context [bopen ?d] => rewrite H
  | H : sret ?g = _ |- context [sret ?g] => rewrite H
  | H : find_target ?l ?x = _ |- context [find_target ?l ?x] => rewrite H
  | H : written_ann ?a = _ |- context [written_ann ?a] => rewrite H
  | H : is_object ?y = _ |- context [is_object ?y] => rewrite H
  | H : is_construct ?y = _ |- context [is_construct ?y] => rewrite H
  | H : ?f = Some _ |- context [match ?f with _ => _ end] => rewrite H
  | H : ?f = true |- context [match ?f with _ => _ end] => rewrite H
  | H : length ?a = length ?b |- context [length ?a =? length ?b] => rewrite (proj2 (Nat.eqb_eq _ _) H)
  end.
Ltac inv := repeat match goal with
  | H : writes _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : bound_const _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : uses _ _ _ |- _ => inversion H; clear H; subst
  | H : composite _ _ _ |- _ => inversion H; clear H; subst
  | H : has_form _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : equates _ _ _ _ |- _ => inversion H; clear H; subst
  | H : required _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : yields _ _ _ _ |- _ => inversion H; clear H; subst
  | H : yields_void _ _ _ _ |- _ => inversion H; clear H; subst
  | H : element _ _ _ _ |- _ => inversion H; clear H; subst
  | H : operand _ _ _ |- _ => inversion H; clear H; subst
  | H : stores _ _ _ _ |- _ => inversion H; clear H; subst
  | H : literal _ _ _ _ |- _ => inversion H; clear H; subst
  | H : cast_operand _ _ |- _ => inversion H; clear H; subst
  | H : length_written _ _ _ _ |- _ => inversion H; clear H; subst
  | H : jumps_at _ _ _ |- _ => inversion H; clear H; subst
  | H : result _ _ _ _ |- _ => inversion H; clear H; subst
  | H : numeric _ _ |- _ => inversion H; clear H; subst
  | H : node_of _ _ _ |- _ => inversion H; clear H; subst
  | H : own_node _ _ |- _ => inversion H; clear H; subst
  | H : has_receiver _ |- _ => inversion H; clear H; subst
  | H : through_nodes _ _ |- _ => inversion H; clear H; subst
  | H : payload _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : boolean _ |- _ => inversion H; clear H; subst
  | H : annotation _ |- _ => inversion H; clear H; subst
  | H : bound_method _ _ _ _ _ |- _ => destruct H as (? & ? & ?)
  | H : condition _ _ _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : through_at _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : annotation _ _ |- _ => inversion H; clear H; subst
  | H : boolean _ _ |- _ => inversion H; clear H; subst
  | H : own_node _ _ _ |- _ => inversion H; clear H; subst
  | H : has_receiver _ _ |- _ => inversion H; clear H; subst
  | H : through_nodes _ _ _ |- _ => inversion H; clear H; subst
  | H : bound_const _ _ _ _ _ |- _ => inversion H; clear H; subst
  end.


Ltac disjq := first
  [ eassumption | reflexivity
  | (apply in_or_app; first [left; solve [disjq] | right; solve [disjq]])
  | (match goal with |- _ \/ _ => idtac end; first [left; solve [disjq] | right; solve [disjq]])
  | (match goal with |- In _ (_ :: _) => cbn [In]; first [left; solve [disjq] | right; solve [disjq]] end)
  | match goal with
    | H : forall x, ?l = EName x -> lookup _ x = None |- context [match ?l with EName _ => _ | _ => _ end] =>
        destruct l; try rewrite (H _ eq_refl); open_; disjq
    | H : nth_error ?l ?i = Some ?y |- In _ (oreqs (mapi _ _ ?l)) =>
        apply mapi_reqs; exists i, y; split; [exact H | open_; decide_; open_; disjq]
    end
  | match goal with
    | H : forall q y, ?c <> ECondLet q y |- context [match ?c with EName _ => _ | _ => _ end] =>
        destruct c; try (exfalso; eapply H; reflexivity); open_; decide_; open_; disjq
    end
  | match goal with
    | |- In _ (oreqs (_ +++ _)) => rewrite oq; disjq
    | |- In _ (oreqs (if ?c then _ else _)) => destruct c eqn:?; open_; decide_; open_; disjq
    | |- In _ (oreqs match ?y with _ => _ end) => destruct y eqn:?; try congruence; open_; decide_; open_; disjq
    | |- In _ (oreqs (Out _ _ _ _ _ _ _ _)) => cbn [oreqs]; disjq
    end ].

Lemma complete_reqs c q : asks P c q -> In q (oreqs (local P c)).
Proof.
  intros H. destruct H; inv; open_; decide_; open_; try disjq.
  all: match goal with H : failure_ _ ?n = Some _ |- _ => destruct n; unfold failure_ in H; try discriminate H; injection H as <- end.
  1: destruct c0; try (exfalso; first [solve [eapply H1; reflexivity] | solve [eapply H8; reflexivity]]).
  all: open_; decide_; open_; disjq.
Qed.
End Three.
