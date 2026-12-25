(* ... and each thing §5.12 and the clauses say of these four the translator records. *)
From M3 Require Export Marks2.
Strategy opaque [jumps jumps_ targets flow_ inst signature construction matchc].
Section Seven.
Variable P : program.
Ltac open_ := unfold local, local_e, local_p, local_s, item6, lengths_, lit_, form_, verdict_, eq_, flow, value_to,
  void_to, jump_, instance_, bind_, matched_, payload_, condition_, pointer_, through, idx_, R, Q, mark, named_,
  opened, construct, falls, bad, o0; rewrite ?m_app, ?c_app, ?f_app, ?o_app; cbn [omarks ocons ofall oopen oapp is_construct]; rewrite ?m_app, ?c_app, ?f_app, ?o_app.

(* make the premises decide the translator's tests *)
Ltac decide_ := repeat match goal with
  | H : lookup ?g ?n = _ |- context [lookup ?g ?n] => rewrite H
  | H : find_fn P ?n = _ |- context [find_fn P ?n] => rewrite H
  | H : composed P ?s ?v ?t ?p ?g ?b |- context [construction P ?s ?v ?t ?p _] =>
      unfold composed in H; rewrite H
  | H : jumps P ?y = _ |- context [jumps P ?y] => rewrite H
  | H : (if ?b then ?u else ?v) = false |- context [if ?b then ?u else ?v] => rewrite H
  | H : block_expresses ?a ?l = _ |- context [block_expresses ?a ?l] => rewrite H
  | |- context [is_open ?a] => unfold is_open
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

Ltac d_f := first
  [ eassumption | reflexivity | congruence
  | (apply in_or_app; first [left; solve [d_f] | right; solve [d_f]])
  | (match goal with |- In _ (_ :: _) => cbn [In]; first [left; solve [d_f] | right; solve [d_f]] end)
  | match goal with
    | H : nth_error ?l ?i = Some ?y |- In _ (ofall (mapi _ _ ?l)) =>
        apply mapi_fall; exists i, y; split; [exact H | open_; decide_; open_; d_f]
    end
  | match goal with
    | |- In _ (ofall (_ +++ _)) => rewrite f_app; d_f
    | |- In _ (ofall (if ?c then _ else _)) => destruct c eqn:?; try congruence; try discriminate; cbn [andb negb]; open_; decide_; open_; d_f
    | |- In _ (ofall match ?y with _ => _ end) => destruct y eqn:?; try congruence; open_; decide_; open_; d_f
    | |- In _ (ofall (Out _ _ _ _ _ _ _ _)) => cbn [ofall]; d_f
    | |- In _ (ofall (value_to _ _ _ _)) => unfold value_to; d_f
    | |- In _ (ofall (void_to _ _)) => unfold void_to; d_f
    end ].
Ltac d_c := first
  [ eassumption | reflexivity | congruence
  | (apply in_or_app; first [left; solve [d_c] | right; solve [d_c]])
  | (match goal with |- In _ (_ :: _) => cbn [In]; first [left; solve [d_c] | right; solve [d_c]] end)
  | match goal with
    | H : nth_error ?l ?i = Some ?y |- In _ (ocons (mapi _ _ ?l)) =>
        apply mapi_cons; exists i, y; split; [exact H | open_; decide_; open_; d_c]
    end
  | match goal with
    | |- In _ (ocons (_ +++ _)) => rewrite c_app; d_c
    | |- In _ (ocons (if ?c then _ else _)) => destruct c eqn:?; try congruence; try discriminate; cbn [andb negb]; open_; decide_; open_; d_c
    | |- In _ (ocons match ?y with _ => _ end) => destruct y eqn:?; try congruence; open_; decide_; open_; d_c
    | |- In _ (ocons (Out _ _ _ _ _ _ _ _)) => cbn [ocons]; d_c
    | |- In _ (ocons (value_to _ _ _ _)) => unfold value_to; d_c
    | |- In _ (ocons (void_to _ _)) => unfold void_to; d_c
    end ].
Ltac d_o := first
  [ eassumption | reflexivity | congruence
  | (apply in_or_app; first [left; solve [d_o] | right; solve [d_o]])
  | (match goal with |- In _ (_ :: _) => cbn [In]; first [left; solve [d_o] | right; solve [d_o]] end)
  | match goal with
    | H : nth_error ?l ?i = Some ?y |- In _ (oopen (mapi _ _ ?l)) =>
        apply mapi_open; exists i, y; split; [exact H | open_; decide_; open_; d_o]
    end
  | match goal with
    | |- In _ (oopen (_ +++ _)) => rewrite o_app; d_o
    | |- In _ (oopen (if ?c then _ else _)) => destruct c eqn:?; try congruence; try discriminate; cbn [andb negb]; open_; decide_; open_; d_o
    | |- In _ (oopen match ?y with _ => _ end) => destruct y eqn:?; try congruence; open_; decide_; open_; d_o
    | |- In _ (oopen (Out _ _ _ _ _ _ _ _)) => cbn [oopen]; d_o
    | |- In _ (oopen (value_to _ _ _ _)) => unfold value_to; d_o
    | |- In _ (oopen (void_to _ _)) => unfold void_to; d_o
    end ].
Ltac d_m := first
  [ eassumption | reflexivity | congruence
  | (apply in_or_app; first [left; solve [d_m] | right; solve [d_m]])
  | (match goal with |- In _ (_ :: _) => cbn [In]; first [left; solve [d_m] | right; solve [d_m]] end)
  | match goal with
    | H : nth_error ?l ?i = Some ?y |- In _ (omarks (mapi _ _ ?l)) =>
        apply mapi_marks; exists i, y; split; [exact H | open_; decide_; open_; d_m]
    end
  | match goal with
    | |- In _ (omarks (_ +++ _)) => rewrite m_app; d_m
    | |- In _ (omarks (if ?c then _ else _)) => destruct c eqn:?; try congruence; try discriminate; cbn [andb negb]; open_; decide_; open_; d_m
    | |- In _ (omarks match ?y with _ => _ end) => destruct y eqn:?; try congruence; open_; decide_; open_; d_m
    | |- In _ (omarks (Out _ _ _ _ _ _ _ _)) => cbn [omarks]; d_m
    | |- In _ (omarks (value_to _ _ _ _)) => unfold value_to; d_m
    | |- In _ (omarks (void_to _ _)) => unfold void_to; d_m
    end ].
Lemma complete_fall c h : may_fall c h -> In h (ofall (local P c)).
Proof.
  intros H. inversion H; clear H; subst.
  all: repeat match goal with
    | H : yields _ _ _ _ |- _ => inversion H; clear H; subst
    | H : yields_void _ _ _ _ |- _ => inversion H; clear H; subst
    | H : stores _ _ _ _ |- _ => inversion H; clear H; subst
    | H : initializes _ _ _ _ |- _ => inversion H; clear H; subst
    end.
  all: repeat match goal with H : is_open ?a = true |- _ => unfold is_open in H; destruct (written_ann a) eqn:?; [discriminate H|clear H] end.
  all: repeat match goal with H : (?a || ?b)%bool = false |- _ => apply orb_false_iff in H; destruct H end.
  all: open_; decide_; open_; try d_f.
Qed.
Lemma complete_cons c h : is_value_construct P c h -> In h (ocons (local P c)).
Proof.
  intros H. inversion H; clear H; subst.
  all: repeat match goal with
    | H : yields _ _ _ _ |- _ => inversion H; clear H; subst
    | H : yields_void _ _ _ _ |- _ => inversion H; clear H; subst
    | H : stores _ _ _ _ |- _ => inversion H; clear H; subst
    | H : initializes _ _ _ _ |- _ => inversion H; clear H; subst
    end.
  all: repeat match goal with H : is_open ?a = true |- _ => unfold is_open in H; destruct (written_ann a) eqn:?; [discriminate H|clear H] end.
  all: repeat match goal with H : (?a || ?b)%bool = false |- _ => apply orb_false_iff in H; destruct H end.
  all: open_; decide_; open_; try d_c.
Qed.
Lemma complete_open c h : introduces c h -> In h (oopen (local P c)).
Proof.
  intros H. inversion H; clear H; subst.
  all: repeat match goal with
    | H : yields _ _ _ _ |- _ => inversion H; clear H; subst
    | H : yields_void _ _ _ _ |- _ => inversion H; clear H; subst
    | H : stores _ _ _ _ |- _ => inversion H; clear H; subst
    | H : initializes _ _ _ _ |- _ => inversion H; clear H; subst
    end.
  all: repeat match goal with H : is_open ?a = true |- _ => unfold is_open in H; destruct (written_ann a) eqn:?; [discriminate H|clear H] end.
  all: repeat match goal with H : (?a || ?b)%bool = false |- _ => apply orb_false_iff in H; destruct H end.
  all: open_; decide_; open_; try d_o.
Qed.
Lemma complete_marks c h : gives_at P c h -> In h (omarks (local P c)).
Proof.
  intros H. inversion H; clear H; subst.
  all: repeat match goal with
    | H : yields _ _ _ _ |- _ => inversion H; clear H; subst
    | H : yields_void _ _ _ _ |- _ => inversion H; clear H; subst
    | H : stores _ _ _ _ |- _ => inversion H; clear H; subst
    | H : initializes _ _ _ _ |- _ => inversion H; clear H; subst
    end.
  all: repeat match goal with H : is_open ?a = true |- _ => unfold is_open in H; destruct (written_ann a) eqn:?; [discriminate H|clear H] end.
  all: repeat match goal with H : (?a || ?b)%bool = false |- _ => apply orb_false_iff in H; destruct H end.
  all: open_; decide_; open_; try d_m.
Qed.
End Seven.
