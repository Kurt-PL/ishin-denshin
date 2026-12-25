(* No walk is cut short: each bound in the definitions is enough, so that a larger one changes nothing. *)
From M3 Require Import Reqs Surface.
From Stdlib Require Import List Bool Arith String Lia.
Import ListNotations.
Open Scope list_scope.

(* ---------------------------------------------------------------- what lies immediately within is smaller *)
Lemma sum_le {A} (f : A -> nat) x l : In x l -> f x <= list_sum (map f l).
Proof.
  induction l as [|a l IH]; [intros []|]. intros [->|I]; unfold list_sum in *; simpl; [lia|]. specialize (IH I). lia.
Qed.
Lemma psubs_size p : forall y, In y (psubs p) -> esize y < psize p.
Proof.
  remember (psize p) as n eqn:E. revert p E. induction n as [n IH] using (well_founded_induction Nat.lt_wf_0).
  intros p -> y H.
  assert (SUB : forall q, psize q < psize p -> In y (psubs q) -> esize y < psize p).
  { intros q Lq Hq. pose proof (IH (psize q) Lq q eq_refl y Hq). lia. }
  destruct p; cbn [psubs psize] in *; try contradiction;
    repeat match goal with
    | H : In _ [] |- _ => destruct H
    | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
    | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H|H]
    | H : In _ (flat_map (fun q => psubs (snd q)) ?l) |- _ =>
        apply in_flat_map in H; destruct H as (f & I & H);
        pose proof (sum_le (fun f => psize (snd f)) f l I); apply (SUB (snd f)); [cbv beta in *; lia | assumption]
    | H : In _ (flat_map psubs ?l) |- _ =>
        apply in_flat_map in H; destruct H as (q & I & H); pose proof (sum_le psize q l I); apply (SUB q); [lia | assumption]
    end; try lia;
    match goal with H : In y (psubs ?q) |- _ => apply (SUB q); [lia | assumption] end.
Qed.
Lemma ssubs_size s y : In y (ssubs s) -> esize y < ssize s.
Proof.
  destruct s; cbn [ssubs ssize].
  - destruct e as [e|]; [|intros []]. intros [<-|[]]; lia.
  - intros [<-|H]; [lia|]. apply psubs_size in H. lia.
  - intros [<-|[]]; lia.
  - intros [<-|[<-|H]]; try lia. apply psubs_size in H. lia.
  - intros [<-|[]]; lia.
Qed.
Lemma esubs_size x y : In y (esubs x) -> esize y < esize x.
Proof.
  destruct x; cbn [esubs esize]; intros H;
    repeat match goal with
    | H : In _ [] |- _ => destruct H
    | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
    | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H|H]
    | H : In _ (opt_ ?o) |- _ => destruct o; cbn [opt_] in H
    | H : In _ (match ?o with Some _ => _ | None => _ end) |- _ => destruct o
    | H : In _ (map snd ?l) |- _ =>
        apply in_map_iff in H; destruct H as (f & <- & I); pose proof (sum_le (fun f => esize (snd f)) f l I)
    | H : In _ (flat_map ssubs ?l) |- _ =>
        apply in_flat_map in H; destruct H as (s & I & H); pose proof (sum_le ssize s l I); apply ssubs_size in H
    | H : In _ (flat_map (fun p => snd p :: psubs (fst p)) ?l) |- _ =>
        apply in_flat_map in H; destruct H as (a & I & H);
        pose proof (sum_le (fun a => psize (fst a) + esize (snd a)) a l I)
    | H : In _ (psubs _) |- _ => apply psubs_size in H
    | H : In ?y ?l |- context [list_sum (map esize ?l)] => pose proof (sum_le esize y l H); clear H
    end; cbv beta in *; lia.
Qed.
Lemma esize_pos x : 0 < esize x.
Proof. destruct x; cbn [esize]; lia. Qed.

(* ---------------------------------------------------------------- reachability (07.md §7.11) and targets *)
Section Walks.
Variable P : program.
Lemma flow_fuel : forall n m x, esize x <= n -> esize x <= m -> flow_ P n x = flow_ P m x.
Proof.
  induction n as [|n IH]; intros m x Ln Lm; [pose proof (esize_pos x); lia|].
  destruct m as [|m]; [pose proof (esize_pos x); lia|].
  assert (A : forall y, In y (esubs x) -> flow_ P n y = flow_ P m y).
  { intros y I. apply esubs_size in I. apply IH; lia. }
  assert (M : forall l, incl l (esubs x) -> map (flow_ P n) l = map (flow_ P m) l).
  { intros l I. apply map_ext_in. auto. }
  destruct x; cbn [flow_ esubs] in *; try reflexivity;
    repeat match goal with
    | o : option expr |- _ => destruct o; cbn [opt_] in *
    | o : option (option string * expr) |- _ => destruct o as [[? ?]|]; cbn [snd] in *
    end;
    try (match goal with |- context [map (fun p => flow_ P n (snd p)) ?l] =>
           rewrite (map_ext_in (fun p => flow_ P n (snd p)) (fun p => flow_ P m (snd p)) l)
             by (intros a I; apply A; right; apply in_flat_map; exists a; split; [assumption|left; reflexivity])
         end);
    try (match goal with |- context [EBlock] => idtac end);
    repeat match goal with
    | |- context [map (flow_ P n) ?l] =>
        rewrite (M l) by (first [apply incl_refl | apply incl_tl, incl_refl])
    end;
    repeat match goal with
    | |- context [flow_ P n ?y] =>
        rewrite (A y) by (repeat (first [apply in_eq | apply in_cons | (apply in_or_app; first [left; solve [repeat (first [apply in_eq | apply in_cons])] | right])]))
    end; try reflexivity.
  (* what is left: the statements of a block *)
  match goal with
  | |- context [map ?f ?l] =>
      match f with
      | context [flow_ P n] =>
          let g := eval pattern n in f in
          match g with ?h _ =>
            assert (S : map f l = map (h m) l); [|cbv beta in S; rewrite S; reflexivity]
          end
      end
  end.
  apply map_ext_in. intros s I. cbv beta.
  assert (B : forall y, In y (ssubs s) -> flow_ P n y = flow_ P m y).
  { intros y J. apply A. apply in_flat_map. eauto. }
  destruct s as [x a [y|]|q a y|x a y|q a y nm els|y]; cbn [ssubs] in B; try reflexivity;
    rewrite ?B by (repeat (first [apply in_eq | apply in_cons])); reflexivity.
Qed.
(* a jump or a diverging expression: a larger bound says the same *)
Theorem jumps_fuel n x : esize x <= n -> jumps_ P n x = jumps P x.
Proof. intros H. unfold jumps, jumps_. rewrite (flow_fuel n (esize x) x); auto. Qed.
End Walks.

Lemma targets_fuel : forall n m lbl nested x, esize x <= n -> esize x <= m ->
  targets n lbl nested x = targets m lbl nested x.
Proof.
  induction n as [|n IH]; intros m lbl nested x Ln Lm; [pose proof (esize_pos x); lia|].
  destruct m as [|m]; [pose proof (esize_pos x); lia|].
  assert (A : forall y, In y (esubs x) -> forall l b, targets n l b y = targets m l b y).
  { intros y I l b. apply esubs_size in I. apply IH; lia. }
  assert (E : forall b l, incl l (esubs x) -> existsb (targets n lbl b) l = existsb (targets m lbl b) l).
  { intros b l. induction l as [|y l IHl]; intros I; simpl; auto.
    rewrite (A y), IHl; auto. - intros z J. apply I. right; auto. - apply I. left; auto. }
  destruct x; cbn [targets esubs] in *.
  all: try (apply E; apply incl_refl).
  - match goal with |- existsb _ ?bl = _ => rename bl into bs end.
    assert (B : forall l', incl l' bs -> existsb (fun s => existsb (targets n lbl true) (ssubs s)) l'
                                    = existsb (fun s => existsb (targets m lbl true) (ssubs s)) l').
    { induction l' as [|s l' IHl]; intros I; simpl; auto. rewrite IHl by (intros z J; apply I; right; auto).
      f_equal. assert (J : incl (ssubs s) (flat_map ssubs bs)).
      { intros z K. apply in_flat_map. exists s. split; auto. apply I. left; auto. }
      clear - A J. induction (ssubs s) as [|y r IHr]; simpl; auto.
      rewrite (A y), IHr; auto. + intros z K. apply J. right; auto. + apply J. left; auto. }
    apply B, incl_refl.
  - repeat match goal with o : option string |- _ => destruct o end;
      (match goal with |- context [targets n _ _ ?y] => rewrite (A y (or_introl eq_refl)) end); reflexivity.
Qed.

(* ---------------------------------------------------------------- the protocols that bound lists name *)
Section Protocols.
Variable P : program.
Notation names := (map pr_name (p_protos P)).
Lemma found p pr : find_proto P p = Some pr -> In p names.
Proof.
  unfold find_proto. intros H. apply find_some in H. destruct H as [I E]. apply String.eqb_eq in E. subst.
  apply in_map, I.
Qed.
Lemma new_name seen p : existsb (String.eqb p) seen = false -> ~ In p seen.
Proof.
  intros H I. assert (existsb (String.eqb p) seen = true); [|congruence].
  apply existsb_exists. exists p. split; auto. apply String.eqb_refl.
Qed.
Lemma room seen p : NoDup seen -> incl seen names -> ~ In p seen -> In p names -> List.length seen < List.length names.
Proof.
  intros N I F J. assert (List.length (p :: seen) <= List.length names); [|simpl in *; lia].
  apply NoDup_incl_length; [constructor; auto|]. intros z [<-|K]; auto.
Qed.
Lemma pmethod_fuel : forall n m seen p name, NoDup seen -> incl seen names ->
  List.length (p_protos P) - List.length seen < n -> List.length (p_protos P) - List.length seen < m ->
  pmethod_ P n seen p name = pmethod_ P m seen p name.
Proof.
  induction n as [|n IH]; intros m seen p name N I Ln Lm; [lia|]. destruct m as [|m]; [lia|]. cbn [pmethod_].
  destruct (existsb (String.eqb p) seen) eqn:S; auto. destruct (find_proto P p) as [pr|] eqn:F; auto.
  destruct (List.find _ (pr_methods pr)); auto.
  pose proof (new_name _ _ S) as Np. pose proof (found _ _ F) as Ip.
  pose proof (room _ _ N I Np Ip) as R. rewrite length_map in R.
  induction (pr_super pr) as [|q r IHr]; auto. rewrite IHr.
  rewrite (IH m (p :: seen) q name); auto; try (cbn [List.length]; lia).
  - constructor; auto. - intros z [<-|K]; auto.
Qed.
Lemma powner_fuel : forall n m seen p name, NoDup seen -> incl seen names ->
  List.length (p_protos P) - List.length seen < n -> List.length (p_protos P) - List.length seen < m ->
  powner_ P n seen p name = powner_ P m seen p name.
Proof.
  induction n as [|n IH]; intros m seen p name N I Ln Lm; [lia|]. destruct m as [|m]; [lia|]. cbn [powner_].
  destruct (existsb (String.eqb p) seen) eqn:S; auto. destruct (find_proto P p) as [pr|] eqn:F; auto.
  destruct (existsb _ (pr_methods pr)); auto.
  pose proof (new_name _ _ S) as Np. pose proof (found _ _ F) as Ip.
  pose proof (room _ _ N I Np Ip) as R. rewrite length_map in R.
  induction (pr_super pr) as [|q r IHr]; auto. rewrite IHr.
  rewrite (IH m (p :: seen) q name); auto; try (cbn [List.length]; lia).
  - constructor; auto. - intros z [<-|K]; auto.
Qed.
(* a search of the protocols: a larger bound finds the same *)
Theorem pmethod_enough n p name : List.length (p_protos P) < n -> pmethod_ P n [] p name = pmethod P p name.
Proof.
  intros H. apply pmethod_fuel; try (simpl; lia). - constructor. - intros z [].
Qed.
Theorem powner_enough n p name : List.length (p_protos P) < n -> powner_ P n [] p name = powner P p name.
Proof.
  intros H. apply powner_fuel; try (simpl; lia). - constructor. - intros z [].
Qed.
End Protocols.

(* ---------------------------------------------------------------- type aliases *)
Section Aliases.
Variable al : list alias.
Definition free (t : wty) : Prop := forall u, In u (uses_of t) -> find_alias al u = None.
Definition within (k : nat) (t : wty) : Prop :=
  forall u, In u (uses_of t) -> find_alias al u <> None -> In u (resolved k al).

Fixpoint wty_rect' (Q : wty -> Prop)
  (leaf : forall t, uses_of t = [] -> (forall n, expand n al t = t) ->
                    ((forall m, subst m t = t) \/ exists p, t = TVar p \/ t = TDep p) -> Q t)
  (ref : forall tr md x, Q x -> Q (TRef tr md x)) (slc : forall tr md x, Q x -> Q (TSlice tr md x))
  (arr : forall x l, Q x -> Q l -> Q (TArr x l)) (anon : forall l, Forall Q l -> Q (TAnon l))
  (dyn : forall p l, Forall Q l -> Q (TDyn p l)) (fnp : forall it l r, Forall Q l -> Q r -> Q (TFnP it l r))
  (app : forall s l, Forall Q l -> Q (TApp s l)) (t : wty) : Q t.
Proof.
  pose (go := wty_rect' Q leaf ref slc arr anon dyn fnp app).
  assert (L : forall l, Forall Q l).
  { fix F 1. intros [|x r]; constructor; [apply go|apply F]. }
  destruct t; try (apply leaf; [reflexivity|intros [|?]; reflexivity|left; reflexivity]).
  all: try (apply leaf; [reflexivity|intros [|?]; reflexivity|right; eexists; auto; fail]).
  - apply ref, go. - apply slc, go. - apply arr; apply go. - apply anon, L. - apply dyn, L.
  - apply fnp; [apply L|apply go]. - apply app, L.
Defined.

(* substituting alias-free arguments brings in no alias *)
Lemma uses_subst m t : (forall p x, assoc_ty p m = Some x -> free x) ->
  forall u, In u (uses_of (subst m t)) -> find_alias al u <> None -> In u (uses_of t).
Proof.
  intros M. induction t using wty_rect'; intros u I N; cbn [subst uses_of] in *.
  - destruct H1 as [E|(p & [-> | ->])]; [rewrite E in I; exact I| |]; cbn [subst] in I;
      (destruct (assoc_ty p m) as [x|] eqn:A; [destruct N; apply (M _ _ A), I | exact I]).
  - auto.
  - auto.
  - apply in_app_or in I. apply in_or_app. destruct I; auto.
  - rewrite flat_map_concat_map, map_map, <- flat_map_concat_map in I. apply in_flat_map in I.
    destruct I as (x & Ix & J). apply in_flat_map. exists x. split; auto. rewrite Forall_forall in H. auto.
  - rewrite flat_map_concat_map, map_map, <- flat_map_concat_map in I. apply in_flat_map in I.
    destruct I as (x & Ix & J). apply in_flat_map. exists x. split; auto. rewrite Forall_forall in H. auto.
  - apply in_app_or in I. apply in_or_app. destruct I as [I|I]; [left|right; auto].
    rewrite flat_map_concat_map, map_map, <- flat_map_concat_map in I. apply in_flat_map in I.
    destruct I as (x & Ix & J). apply in_flat_map. exists x. split; auto. rewrite Forall_forall in H. auto.
  - destruct I as [I|I]; [left; auto|right].
    rewrite flat_map_concat_map, map_map, <- flat_map_concat_map in I. apply in_flat_map in I.
    destruct I as (x & Ix & J). apply in_flat_map. exists x. split; auto. rewrite Forall_forall in H. auto.
Qed.
Lemma assoc_combine p x : forall g args, assoc_ty p (combine g args) = Some x -> In x args.
Proof.
  induction g as [|a g IH]; intros [|b args]; cbn [combine assoc_ty]; try discriminate.
  destruct (String.eqb a p); [intros H; injection H as ->; left; reflexivity|]. intros H. right. auto.
Qed.
Lemma resolved_body k s a : In s (resolved (S k) al) -> find_alias al s = Some a -> within k (al_type a).
Proof.
  cbn [resolved]. rewrite filter_In. intros [_ H] F u I N. rewrite F in H. rewrite forallb_forall in H.
  specialize (H u I). destruct (find_alias al u); [|congruence]. apply existsb_exists in H.
  destruct H as (v & J & E). apply String.eqb_eq in E. subst. exact J.
Qed.

(* a type whose aliases are resolved within [k] unfoldings is expanded by [k]; a larger bound changes nothing *)
Theorem expand_enough k : forall t, within k t -> forall n, k <= n ->
  free (expand n al t) /\ expand n al t = expand k al t.
Proof.
  induction k as [k IHk] using (well_founded_induction Nat.lt_wf_0).
  intros t. induction t using wty_rect'; intros W n L.
  - rewrite !H0. split; [|reflexivity]. intros u I. rewrite H in I. destruct I.
  - destruct (IHt W n L) as [F E]. destruct n, k; cbn [expand] in *; (split; [exact F|f_equal; exact E]).
  - destruct (IHt W n L) as [F E]. destruct n, k; cbn [expand] in *; (split; [exact F|f_equal; exact E]).
  - assert (W1 : within k t1) by (intros u I; apply W; cbn [uses_of]; apply in_or_app; auto).
    assert (W2 : within k t2) by (intros u I; apply W; cbn [uses_of]; apply in_or_app; auto).
    destruct (IHt1 W1 n L) as [F1 E1], (IHt2 W2 n L) as [F2 E2].
    destruct n, k; cbn [expand] in *; (split; [intros u I; cbn [uses_of] in I; apply in_app_or in I; destruct I; auto
                                              |f_equal; assumption]).
  - assert (A : forall x, In x l -> free (expand n al x) /\ expand n al x = expand k al x).
    { intros x I. rewrite Forall_forall in H. apply H; auto. intros u J. apply W. cbn [uses_of].
      apply in_flat_map. eauto. }
    assert (E : map (expand n al) l = map (expand k al) l) by (apply map_ext_in; intros x I; apply A, I).
    assert (F : forall u, In u (flat_map uses_of (map (expand n al) l)) -> find_alias al u = None).
    { intros u I. apply in_flat_map in I. destruct I as (y & Iy & J). apply in_map_iff in Iy.
      destruct Iy as (x & <- & Ix). apply (proj1 (A x Ix)), J. }
    destruct n, k; cbn [expand] in *; (split; [exact F|f_equal; exact E]).
  - assert (A : forall x, In x l -> free (expand n al x) /\ expand n al x = expand k al x).
    { intros x I. rewrite Forall_forall in H. apply H; auto. intros u J. apply W. cbn [uses_of].
      apply in_flat_map. eauto. }
    assert (E : map (expand n al) l = map (expand k al) l) by (apply map_ext_in; intros x I; apply A, I).
    assert (F : forall u, In u (flat_map uses_of (map (expand n al) l)) -> find_alias al u = None).
    { intros u I. apply in_flat_map in I. destruct I as (y & Iy & J). apply in_map_iff in Iy.
      destruct Iy as (x & <- & Ix). apply (proj1 (A x Ix)), J. }
    destruct n, k; cbn [expand] in *; (split; [exact F|f_equal; exact E]).
  - assert (A : forall x, In x l -> free (expand n al x) /\ expand n al x = expand k al x).
    { intros x I. rewrite Forall_forall in H. apply H; auto. intros u J. apply W. cbn [uses_of].
      apply in_or_app. left. apply in_flat_map. eauto. }
    assert (W2 : within k t) by (intros u I; apply W; cbn [uses_of]; apply in_or_app; auto).
    destruct (IHt W2 n L) as [F2 E2].
    assert (E : map (expand n al) l = map (expand k al) l) by (apply map_ext_in; intros x I; apply A, I).
    assert (F : forall u, In u (flat_map uses_of (map (expand n al) l) ++ uses_of (expand n al t)) ->
                          find_alias al u = None).
    { intros u I. apply in_app_or in I. destruct I as [I|I]; auto. apply in_flat_map in I.
      destruct I as (y & Iy & J). apply in_map_iff in Iy. destruct Iy as (x & <- & Ix). apply (proj1 (A x Ix)), J. }
    destruct n, k; cbn [expand] in *; (split; [exact F|f_equal; assumption]).
  - assert (A : forall x, In x l -> free (expand n al x) /\ expand n al x = expand k al x).
    { intros x I. rewrite Forall_forall in H. apply H; auto. intros u J. apply W. cbn [uses_of]. right.
      apply in_flat_map. eauto. }
    assert (E : map (expand n al) l = map (expand k al) l) by (apply map_ext_in; intros x I; apply A, I).
    assert (F : forall u, In u (flat_map uses_of (map (expand n al) l)) -> find_alias al u = None).
    { intros u I. apply in_flat_map in I. destruct I as (y & Iy & J). apply in_map_iff in Iy.
      destruct Iy as (x & <- & Ix). apply (proj1 (A x Ix)), J. }
    destruct (find_alias al s) as [a|] eqn:Fa.
    + (* an alias: it is resolved within k, so k is not 0 *)
      assert (R : In s (resolved k al)) by (apply W; [left; reflexivity|congruence]).
      destruct k as [|k]; [destruct R|]. destruct n as [|n]; [lia|].
      pose proof (resolved_body _ _ _ R Fa) as Wb.
      assert (Q : forall m : nat, expand (S m) al (TApp s l) =
        expand m al (subst (combine (al_gen a)
          match map (expand (S m) al) l with [] => map (fun _ => TQ) (al_gen a) | _ => map (expand (S m) al) l end)
          (al_type a))).
      { intros m. change (expand (S m) al (TApp s l)) with
          (let l' := map (expand (S m) al) l in
           match find_alias al s with
           | Some a => let args := match l' with [] => map (fun _ => TQ) (al_gen a) | _ => l' end in
                       expand m al (subst (combine (al_gen a) args) (al_type a))
           | None => TApp s l'
           end). cbv zeta. rewrite Fa. reflexivity. }
      rewrite !Q, <- E.
      set (args := match map (expand (S n) al) l with [] => map (fun _ => TQ) (al_gen a) | _ => map (expand (S n) al) l end).
      assert (Fargs : forall y, In y args -> free y).
      { intros y I u J. unfold args in I. destruct (map (expand (S n) al) l) eqn:M.
        - apply in_map_iff in I. destruct I as (? & <- & _). destruct J.
        - apply F. apply in_flat_map. exists y. split; auto. }
      assert (W' : within k (subst (combine (al_gen a) args) (al_type a))).
      { intros u I N. apply Wb; auto. apply (uses_subst (combine (al_gen a) args)); auto.
        intros p x Hp. apply Fargs, (assoc_combine p x (al_gen a)), Hp. }
      destruct (IHk k (Nat.lt_succ_diag_r k) _ W' n) as [Fr Ev]; [lia|]. rewrite Ev.
      split; [rewrite <- Ev; exact Fr|reflexivity].
    + assert (Q : forall m : nat, expand m al (TApp s l) = TApp s (map (expand m al) l)).
      { intros [|m]; cbn [expand]; rewrite Fa; reflexivity. }
      rewrite !Q, E. split; [|reflexivity]. intros u I. cbn [uses_of] in I. destruct I as [<-|I]; auto.
      apply F. rewrite E. exact I.
Qed.
(* where no alias unfolds into itself, the number of aliases is bound enough, and none is left in the type *)
Theorem expansion_is_complete : acyclic al = true -> forall t n, List.length al <= n ->
  free (expand n al t) /\ expand n al t = expand (List.length al) al t.
Proof.
  intros A t n L. apply expand_enough; auto. intros u _ N.
  destruct (find_alias al u) as [a|] eqn:F; [|congruence]. apply find_some in F. destruct F as [I E].
  apply String.eqb_eq in E. subst. unfold acyclic in A. rewrite forallb_forall in A. specialize (A a I).
  apply existsb_exists in A. destruct A as (v & J & Q). apply String.eqb_eq in Q. subst. exact J.
Qed.
End Aliases.
