(* Which types a block is on (09.md §9.1), read off the forms: a type is on it, is not on it, or that is not yet
   shown (05.md §5.12: a method invocation waits until the determined parts of its receiver's type show which
   blocks are on it).  Components are looked for among those of every member of a class, so that nothing depends
   on which member is asked. *)
From M3 Require Export State.

(* component i of the class of a: those of every member *)
Definition children (u : unit_) (s : state) (a i : nat) : list nat :=
  map snd (filter (fun e => (rep s (fst (fst e)) =? rep s a) && (snd (fst e) =? i)) (kids u)).
Fixpoint nodes_at (u : unit_) (s : state) (a : nat) (l : list nat) : list nat :=
  match l with
  | [] => [a]
  | i :: r => flat_map (fun c => nodes_at u s c r) (children u s a i)
  end.

(* one type: one node, or determined and alike at every position down to the leaves *)
Fixpoint eqv (n : nat) (u : unit_) (s : state) (a b : nat) : bool :=
  same s a b ||
  match n with
  | 0 => false
  | S m =>
      match formT s a, formT s b with
      | Some f, Some g =>
          form_eqb f g &&
          forallb (fun i => existsb (fun x => existsb (fun y => eqv m u s x y) (children u s b i))
                                    (children u s a i)) (seq 0 (arity f))
      | _, _ => false
      end
  end.
(* two types: determined and different at some position *)
Fixpoint apart (n : nat) (u : unit_) (s : state) (a b : nat) : bool :=
  match n with
  | 0 => false
  | S m =>
      match formT s a, formT s b with
      | Some f, Some g =>
          negb (form_eqb f g) ||
          existsb (fun i => existsb (fun x => existsb (fun y => apart m u s x y) (children u s b i))
                                    (children u s a i)) (seq 0 (arity f))
      | _, _ => false
      end
  end.

Definition has_at (u : unit_) (s : state) (a : nat) (c : list nat * form) : bool :=
  existsb (fun x => match formT s x with Some g => form_eqb g (snd c) | None => false end) (nodes_at u s a (fst c)).
Definition other_at (u : unit_) (s : state) (a : nat) (c : list nat * form) : bool :=
  existsb (fun x => match formT s x with Some g => negb (form_eqb g (snd c)) | None => false end)
          (nodes_at u s a (fst c)).

(* the type of a is one that a block with head [h] is on: its forms, lengths included, are where the head has
   them; one parameter stands for one type; and each bound is satisfied, by a block that is on that type *)
Fixpoint is_on (n : nat) (u : unit_) (s : state) (a : nat) (h : ient) : bool :=
  match n with
  | 0 => false
  | S m =>
      forallb (has_at u s a) (h_shape h)
      && forallb (fun c => existsb (fun x => existsb (eqv (S (nn u)) u s x) (nodes_at u s a (snd c)))
                                   (nodes_at u s a (fst c))) (h_same h)
      && forallb (fun c => existsb (fun x => existsb (fun i => String.eqb (snd i) (snd c) && is_on m u s x (fst i))
                                                     (impls u))
                                   (nodes_at u s a (fst c))) (h_bounds h)
  end.
(* ... is one that it is not on *)
Fixpoint off (n : nat) (u : unit_) (s : state) (a : nat) (h : ient) : bool :=
  match n with
  | 0 => false
  | S m =>
      existsb (other_at u s a) (h_shape h)
      || existsb (fun c => existsb (fun x => existsb (apart (S (nn u)) u s x) (nodes_at u s a (snd c)))
                                   (nodes_at u s a (fst c))) (h_same h)
      || existsb (fun c => existsb (fun x => forallb (fun i => negb (String.eqb (snd i) (snd c)) || off m u s x (fst i))
                                                     (impls u))
                                   (nodes_at u s a (fst c))) (h_bounds h)
  end.
Definition implements (u : unit_) (s : state) (a : nat) (p : string) : bool :=
  existsb (fun i => String.eqb (snd i) p && is_on (S (nn u)) u s a (fst i)) (impls u).

(* ---------------------------------------------------------------- lists *)
Lemma existsb_iff {A} (p q : A -> bool) l m : (forall x, In x l <-> In x m) -> (forall x, p x = q x) ->
  existsb p l = existsb q m.
Proof.
  intros S E. apply eq_true_iff_eq. rewrite !existsb_exists.
  split; intros (x & I & H); exists x; split; try (apply S; assumption); try congruence.
Qed.
Lemma forallb_iff {A} (p q : A -> bool) l m : (forall x, In x l <-> In x m) -> (forall x, p x = q x) ->
  forallb p l = forallb q m.
Proof.
  intros S E. apply eq_true_iff_eq. rewrite !forallb_forall.
  split; intros H x I; [rewrite <- E|rewrite E]; apply H, S; assumption.
Qed.
Lemma existsb_in {A} (p q : A -> bool) l m : (forall x, In x l -> In x m) -> (forall x, p x = true -> q x = true) ->
  existsb p l = true -> existsb q m = true.
Proof.
  intros S E. rewrite !existsb_exists. intros (x & I & H). exists x. auto.
Qed.
Lemma forallb_imp {A} (p q : A -> bool) l : (forall x, p x = true -> q x = true) ->
  forallb p l = true -> forallb q l = true.
Proof. intros E. rewrite !forallb_forall. auto. Qed.

(* ---------------------------------------------------------------- the answers under another naming *)
Section Transfer.
Variables (u u' : unit_) (s s' : state) (f : nat -> nat).
Hypothesis Hn : nn u' = nn u.
Hypothesis Hc : forall a i y, In y (children u' s' (f a) i) <-> In y (map f (children u s a i)).
Hypothesis Hf : forall a, formT s' (f a) = formT s a.
Hypothesis Hs : forall a b, same s' (f a) (f b) = same s a b.
Hypothesis Hi : forall i, In i (impls u') <-> In i (impls u).

Lemma existsb_tr (p p' : nat -> bool) l l' : (forall y, In y l' <-> In y (map f l)) ->
  (forall x, p' (f x) = p x) -> existsb p' l' = existsb p l.
Proof.
  intros S E. apply eq_true_iff_eq. rewrite !existsb_exists. split.
  - intros (y & I & H). apply S, in_map_iff in I. destruct I as (x & <- & I). exists x. rewrite <- E. auto.
  - intros (x & I & H). exists (f x). split; [apply S, in_map, I|]. rewrite E. exact H.
Qed.
Lemma forallb_tr (p p' : nat -> bool) l l' : (forall y, In y l' <-> In y (map f l)) ->
  (forall x, p' (f x) = p x) -> forallb p' l' = forallb p l.
Proof.
  intros S E. apply eq_true_iff_eq. rewrite !forallb_forall. split.
  - intros H x I. rewrite <- E. apply H, S, in_map, I.
  - intros H y I. apply S, in_map_iff in I. destruct I as (x & <- & I). rewrite E. auto.
Qed.
Lemma nodes_tr : forall l a y, In y (nodes_at u' s' (f a) l) <-> In y (map f (nodes_at u s a l)).
Proof.
  induction l as [|i r IH]; intros a y; [simpl; tauto|]. cbn [nodes_at].
  rewrite in_map_iff, in_flat_map. split.
  - intros (c & Ic & H). apply Hc, in_map_iff in Ic. destruct Ic as (c0 & <- & Ic).
    apply IH, in_map_iff in H. destruct H as (x & <- & H). exists x. split; auto.
    apply in_flat_map. eauto.
  - intros (x & <- & H). apply in_flat_map in H. destruct H as (c & Ic & H). exists (f c).
    split; [apply Hc, in_map, Ic|]. apply IH, in_map, H.
Qed.
Lemma eqv_tr : forall n a b, eqv n u' s' (f a) (f b) = eqv n u s a b.
Proof.
  induction n as [|n IH]; intros a b; cbn [eqv]; rewrite Hs; auto. f_equal. rewrite !Hf.
  destruct (formT s a) as [g|]; auto. destruct (formT s b) as [h|]; auto. f_equal.
  apply forallb_iff; [tauto|]. intros i. apply existsb_tr; [apply Hc|]. intros x.
  apply existsb_tr; [apply Hc|]. intros y. apply IH.
Qed.
Lemma apart_tr : forall n a b, apart n u' s' (f a) (f b) = apart n u s a b.
Proof.
  induction n as [|n IH]; intros a b; cbn [apart]; auto. rewrite !Hf.
  destruct (formT s a) as [g|]; auto. destruct (formT s b) as [h|]; auto. f_equal.
  apply existsb_iff; [tauto|]. intros i. apply existsb_tr; [apply Hc|]. intros x.
  apply existsb_tr; [apply Hc|]. intros y. apply IH.
Qed.
Lemma has_tr a c : has_at u' s' (f a) c = has_at u s a c.
Proof. apply existsb_tr; [apply nodes_tr|]. intros x. rewrite Hf. reflexivity. Qed.
Lemma other_tr a c : other_at u' s' (f a) c = other_at u s a c.
Proof. apply existsb_tr; [apply nodes_tr|]. intros x. rewrite Hf. reflexivity. Qed.
Lemma is_on_tr : forall n a h, is_on n u' s' (f a) h = is_on n u s a h.
Proof.
  induction n as [|n IH]; intros a h; cbn [is_on]; auto. rewrite Hn. f_equal; [f_equal|].
  - apply forallb_iff; [tauto|]. intros c. apply has_tr.
  - apply forallb_iff; [tauto|]. intros c. apply existsb_tr; [apply nodes_tr|]. intros x.
    apply existsb_tr; [apply nodes_tr|]. intros y. apply eqv_tr.
  - apply forallb_iff; [tauto|]. intros c. apply existsb_tr; [apply nodes_tr|]. intros x.
    apply existsb_iff; [apply Hi|]. intros i. rewrite IH. reflexivity.
Qed.
Lemma off_tr : forall n a h, off n u' s' (f a) h = off n u s a h.
Proof.
  induction n as [|n IH]; intros a h; cbn [off]; auto. rewrite Hn. f_equal; [f_equal|].
  - apply existsb_iff; [tauto|]. intros c. apply other_tr.
  - apply existsb_iff; [tauto|]. intros c. apply existsb_tr; [apply nodes_tr|]. intros x.
    apply existsb_tr; [apply nodes_tr|]. intros y. apply apart_tr.
  - apply existsb_iff; [tauto|]. intros c. apply existsb_tr; [apply nodes_tr|]. intros x.
    apply forallb_iff; [apply Hi|]. intros i. rewrite IH. reflexivity.
Qed.
Lemma implements_tr a p : implements u' s' (f a) p = implements u s a p.
Proof. unfold implements. rewrite Hn. apply existsb_iff; [apply Hi|]. intros i. rewrite is_on_tr. reflexivity. Qed.
End Transfer.

(* one class, one answer *)
Lemma children_class u s a b i : rep s a = rep s b -> children u s a i = children u s b i.
Proof. intros E. unfold children. rewrite E. reflexivity. Qed.
Lemma formT_rep s a b : rep s a = rep s b -> formT s a = formT s b.
Proof. intros E. unfold formT. rewrite E. reflexivity. Qed.
Lemma eqv_class u s n a a2 b b2 : rep s a = rep s a2 -> rep s b = rep s b2 -> eqv n u s a b = eqv n u s a2 b2.
Proof.
  intros A B. destruct n; cbn [eqv]; unfold same; rewrite A, B; auto. f_equal.
  rewrite (formT_rep _ _ _ A), (formT_rep _ _ _ B). destruct (formT s a2) as [g|]; auto.
  destruct (formT s b2) as [h|]; auto. f_equal. apply forallb_iff; [tauto|]. intros i.
  rewrite (children_class u s a a2 i A), (children_class u s b b2 i B). reflexivity.
Qed.
Lemma is_on_class u s n a b h : rep s a = rep s b -> is_on n u s a h = is_on n u s b h.
Proof.
  revert a b h. induction n as [|n IH]; intros a b h E; auto. cbn [is_on].
  assert (N : forall l (p : nat -> bool), (forall x y, rep s x = rep s y -> p x = p y) ->
                existsb p (nodes_at u s a l) = existsb p (nodes_at u s b l)).
  { intros [|i r] p P; cbn [nodes_at]; [simpl; rewrite (P a b E); reflexivity|].
    rewrite (children_class u s a b i E). reflexivity. }
  f_equal; [f_equal|].
  - apply forallb_iff; [tauto|]. intros c. apply N. intros x y Q. rewrite (formT_rep _ _ _ Q). reflexivity.
  - apply forallb_iff; [tauto|]. intros c. transitivity
      (existsb (fun x => existsb (eqv (S (nn u)) u s x) (nodes_at u s b (snd c))) (nodes_at u s a (fst c))).
    + apply existsb_iff; [tauto|]. intros x. apply N. intros y z Q. apply eqv_class; auto.
    + apply N. intros x y Q. apply existsb_iff; [tauto|]. intros z. apply eqv_class; auto.
  - apply forallb_iff; [tauto|]. intros c. apply N. intros x y Q. apply existsb_iff; [tauto|]. intros i.
    f_equal. apply IH, Q.
Qed.
