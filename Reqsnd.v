(* The other direction for requirements: each one the translator takes is one §5.12 states. *)
From M3 Require Export Reqeq.
Strategy opaque [jumps jumps_ targets flow_ inst signature construction matchc].

Section Four.
Variable P : program.
Ltac open_q := unfold local, local_e, local_p, local_s, lengths_, lit_, form_, verdict_, eq_, flow, value_to,
  void_to, jump_, instance_, bind_, matched_, payload_, condition_, pointer_, through, idx_, R, Q, mark, named_,
  opened, construct, falls, bad, o0; rewrite ?oq; cbn [oreqs oapp is_construct]; rewrite ?oq.
(* the constructs that carry no requirement: rewritten away, never computed in a hypothesis *)
Lemma q_R l : oreqs (R l) = []. Proof. reflexivity. Qed.
Lemma q_flow y v a : oreqs (flow P y v a) = []. Proof. unfold flow. destruct (jumps P y); reflexivity. Qed.
Lemma q_form a f ks : oreqs (form_ a f ks) = []. Proof. reflexivity. Qed.
Lemma q_eq a b : oreqs (eq_ a b) = []. Proof. reflexivity. Qed.
Lemma q_inst t p r s : oreqs (instance_ t p r s) = []. Proof. reflexivity. Qed.
Lemma q_len g p t : oreqs (lengths_ g p t) = []. Proof. reflexivity. Qed.
Lemma q_vto y v h : oreqs (value_to P y v h) = []. Proof. unfold value_to. destruct (jumps P y); reflexivity. Qed.
Lemma q_void n h : oreqs (void_to n h) = []. Proof. reflexivity. Qed.
Lemma q_jump p : oreqs (jump_ p) = []. Proof. reflexivity. Qed.
Lemma q_lit p f d : oreqs (lit_ p f d) = []. Proof. reflexivity. Qed.
Lemma q_verdict p : oreqs (verdict_ p) = []. Proof. reflexivity. Qed.
Lemma q_named x n : oreqs (named_ x n) = []. Proof. reflexivity. Qed.
Lemma q_mark p : oreqs (mark p) = []. Proof. reflexivity. Qed.
Lemma q_construct p : oreqs (construct p) = []. Proof. reflexivity. Qed.
Lemma q_falls p : oreqs (falls p) = []. Proof. reflexivity. Qed.
Lemma q_opened d : oreqs (opened d) = []. Proof. reflexivity. Qed.
Lemma q_o0 : oreqs o0 = []. Proof. reflexivity. Qed.
Lemma q_bad : oreqs bad = []. Proof. reflexivity. Qed.
Lemma q_item6 p x : oreqs (item6 P p x) = []. Proof. apply item6_rels. Qed.
Lemma q_matched p a y s : oreqs (matched_ P p a y s) = [].
Proof. unfold matched_. destruct a; [|reflexivity]. rewrite !oq, q_R, q_inst, q_eq, q_flow. reflexivity. Qed.
Lemma q_bind p x a y s : oreqs (bind_ P p x a y s) = [].
Proof.
  unfold bind_. rewrite !oq, q_R, q_named. destruct (written_ann a); destruct y; rewrite ?oq, ?q_inst, ?q_eq, ?q_opened, ?q_flow, ?q_o0;
    try (destruct (is_open a && negb (jumps P e))%bool); rewrite ?q_mark, ?q_o0; reflexivity.
Qed.
Ltac qnil := rewrite ?oq, ?q_R, ?q_flow, ?q_form, ?q_eq, ?q_inst, ?q_len, ?q_matched, ?q_bind, ?q_vto, ?q_void,
  ?q_jump, ?q_lit, ?q_verdict, ?q_named, ?q_mark, ?q_construct, ?q_falls, ?q_opened, ?q_o0, ?q_bad, ?q_item6.
Ltac qin := repeat (progress (rewrite oq in * )); repeat (progress (rewrite q_R in * )); repeat (progress (rewrite q_flow in * )); repeat (progress (rewrite q_form in * )); repeat (progress (rewrite q_eq in * )); repeat (progress (rewrite q_inst in * )); repeat (progress (rewrite q_len in * )); repeat (progress (rewrite q_matched in * )); repeat (progress (rewrite q_bind in * )); repeat (progress (rewrite q_vto in * )); repeat (progress (rewrite q_void in * )); repeat (progress (rewrite q_jump in * )); repeat (progress (rewrite q_lit in * )); repeat (progress (rewrite q_verdict in * )); repeat (progress (rewrite q_named in * )); repeat (progress (rewrite q_mark in * )); repeat (progress (rewrite q_construct in * )); repeat (progress (rewrite q_falls in * )); repeat (progress (rewrite q_opened in * )); repeat (progress (rewrite q_o0 in * )); repeat (progress (rewrite q_bad in * )); repeat (progress (rewrite q_item6 in * )); repeat (progress (rewrite app_nil_l in * )); repeat (progress (rewrite app_nil_r in * )); idtac.
Ltac unfq := unfold pointer_, through, idx_, Q in *.
Ltac splitq := repeat (first [ progress qin | progress unfq
  | match goal with
  | H : In _ [] |- _ => destruct H
  | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H|H]
  | H : In _ (oreqs (_ +++ _)) |- _ => rewrite oq in H
  | H : In _ (oreqs (fst (_, _))) |- _ => cbn [fst snd] in H
  | H : In _ (oreqs (Out _ _ _ _ _ _ _ _)) |- _ => cbn [oreqs] in H
  | H : context [snd (_, _)] |- _ => cbn [snd] in H
  | H : In _ (oreqs (mapi _ _ _)) |- _ => apply mapi_reqs in H; destruct H as (? & ? & ? & H)
  | H : In ?x (_ :: _) |- _ => destruct H as [H|H]; [subst x || (inversion H; subst; clear H)|]
  | H : context [match ?x with _ => _ end] |- _ => destruct x eqn:?
  | H : None = Some _ |- _ => discriminate H
  end ]).

Lemma payload_reqs p a s f q : In q (oreqs (payload_ P p a s f)) ->
  q = thr_req (At p [90]) a (At p [91]) false \/
  (exists o0, s = Some o0 /\ q = on (At p [92]) (At p [91]) (contract_blocks P 0 p 10 (At p [91]) o0)) \/
  (exists o1, f = Some o1 /\ q = on (At p [93]) (At p [91]) (contract_blocks P 1 p 11 (At p [91]) o1)).
Proof.
  unfold payload_, R, Q. cbn [oreqs oapp app]. intros [H|H]; [left; congruence|].
  apply in_app_or in H. destruct H as [H|H].
  - destruct s; [|destruct H]. destruct H as [H|[]]. right; left; eauto.
  - destruct f; [|destruct H]. destruct H as [H|[]]. right; right; eauto.
Qed.
Lemma cond_reqs p c bn e q : In q (oreqs (condition_ P p c bn e)) ->
  exists a s f, condition p c bn e a s f /\ In q (oreqs (payload_ P p a s f)).
Proof.
  intros H.
  assert (G : (exists y, c = ECondName y (match c with ECondName _ x => x | _ => ""%string end)) \/
              (forall c' x, c <> ECondName c' x)).
  { destruct c; try (right; congruence). left. eauto. }
  assert (L : (forall q0 y, c <> ECondLet q0 y) \/ (exists q0 y, c = ECondLet q0 y)).
  { destruct c; try (left; congruence). right. eauto. }
  destruct L as [L|(q0 & y0 & ->)]; [|destruct e; destruct H].
  exists (match c with ECondName _ _ => tyof (0 :: p) | _ => tyof (0 :: p) end), (Some (At p [5])), (failure_ p e).
  replace (match c with ECondName _ _ => tyof (0 :: p) | _ => tyof (0 :: p) end) with (tyof (0 :: p)) by (destruct c; reflexivity).
  split.
  - destruct G as [(y & G)|G]; [rewrite G; apply co_name | apply co_plain; assumption].
  - unfold condition_ in H. unfold failure_.
    destruct c; try (exfalso; eapply L; reflexivity); destruct e; destruct bn; cbn [oreqs oapp R named_ o0 app] in H; exact H.
Qed.
Ltac splitc := repeat (progress splitq || match goal with
  | H : In _ (oreqs (condition_ _ _ _ _ _)) |- _ => apply cond_reqs in H; destruct H as (? & ? & ? & ? & H)
  | H : In _ (oreqs (item6 _ _ _)) |- _ => rewrite (proj1 (proj2 (item6_rels _ _ _))) in H; destruct H
  | H : Some _ = Some _ |- _ => injection H as H; subst
  | H : condition _ _ _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H : failure_ _ None = Some _ |- _ => discriminate H
  | H : failure_ _ ?e = Some _ |- _ => is_var e; destruct e; unfold failure_ in H
  | H : None = Some _ |- _ => discriminate H
  | H : In _ (oreqs (payload_ _ _ _ _ _)) |- _ =>
      apply payload_reqs in H; destruct H as [H|[(? & ? & H)|(? & ? & H)]]; subst
  end).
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
Ltac prem := first [eassumption | reflexivity | (apply in_seq_lt; assumption) | congruence
  | (intros ? E; (inversion E; subst; assumption) || discriminate E) | solve [eauto 3 with annex]].
Ltac closeq :=
  cbn [Nat.add] in *;
  repeat match goal with H : _ = ?q |- asks _ _ ?q => subst q | H : ?q = _ |- asks _ _ ?q => subst q end;
  first
  [ solve [econstructor; repeat prem]
  | solve [eapply rq_payload_receiver; [econstructor; repeat prem]]
  | solve [eapply rq_success; [econstructor; repeat prem]]
  | solve [eapply rq_failure; [econstructor; repeat prem]]
  | solve [apply rq_receiver; repeat prem]
  | solve [eapply (rq_pattern P (XP _ _ _ _)); solve [econstructor; repeat (prem || econstructor)]]
  | solve [eapply rq_payload_receiver; [first [eapply pl_if | eapply pl_ifelse | eapply pl_loop | eapply pl_guard]; repeat (prem || econstructor)]]
  | solve [eapply rq_success; [first [eapply pl_if | eapply pl_ifelse | eapply pl_loop | eapply pl_guard]; repeat (prem || econstructor)]]
  | solve [eapply rq_failure; [first [eapply pl_if | eapply pl_ifelse | eapply pl_loop | eapply pl_guard]; repeat (prem || econstructor)]] ].
Lemma sound_reqs c q : In q (oreqs (local P c)) -> asks P c q.
Proof.
  destruct c as [p g x o|p g pt v|p g s]; unfold local, local_e, local_p, local_s; rewrite ?oq, ?q_item6.
  - destruct x; cbv beta iota; qnil; intros H; splitc.
    all: try match goal with x : (pattern * expr)%type, H : snd ?x = _ |- _ => destruct x; cbn [snd] in H; subst end.
    all: try (timeout 3 closeq).
  - destruct pt; cbv beta iota; qnil; intros H; splitc.
    all: try (timeout 3 closeq).
  - destruct s; cbv beta iota; qnil; intros H; splitc.
    all: try (timeout 3 closeq).
Qed.
End Four.
