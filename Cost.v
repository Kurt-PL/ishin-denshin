(* The cost of closure and determination, as far as the model states it: the number of steps that
   change a state, and the number of conclusions that one pass of pos examines. *)
From M3 Require Export Theorems.

(* n states, each strictly above the one before *)
Inductive rising (u : unit_) : state -> nat -> state -> Prop :=
| rise0 s : rising u s 0 s
| riseS s t r n : wf u t -> le_st s t -> s <> t -> rising u t n r -> rising u s (S n) r.

Lemma mu_le u s : mu u s <= 2 * nn u + 2 * nq u.
Proof.
  unfold mu. pose proof (count_bound (p_rep s) (nn u)). pose proof (count_bound (p_free s) (nn u)).
  pose proof (count_bound (p_yes s) (nq u)). pose proof (count_bound (p_no s) (nq u)). lia.
Qed.

(* however the work is ordered, the states change at most 2 nodes + 2 requirements times *)
Theorem steps_linear u s n r : wf u s -> rising u s n r -> n <= 2 * nn u + 2 * nq u.
Proof.
  intros W R. assert (H : mu u r + n <= mu u s).
  { induction R as [|s t r n Wt L N R IH]; [lia|]. specialize (IH Wt).
    destruct (progress u s t W Wt L) as [|P]; [contradiction|]. lia. }
  pose proof (mu_le u s). lia.
Qed.
(* every rule application, pass, closure and item that changes a state is such a step *)
Theorem changes_rise u (f : state -> res state) s t : good u f -> wf u s -> f s = Done t -> s <> t ->
  rising u s 1 t.
Proof. intros G W E N. destruct (G s W) as [_ H]. destruct (H t E). econstructor; eauto. constructor. Qed.

(* what one requirement can add *)
Fixpoint leaf_size (t : tree) : nat :=
  match t with
  | Leaf l => length l
  | Fail => 0
  | Ask _ _ y n => Nat.max (leaf_size y) (leaf_size n)
  | Pick l => list_max (map (fun b => match snd b with Some x => length x | None => 0 end) l)
  end.
Definition req_size (q : req) : nat :=
  leaf_size (body q) + match nocase q with Some l => length l | None => 0 end.
Definition rel_bound (u : unit_) : nat := length (text u) + list_sum (map req_size (reqs u)).
(* relations (those of fired requirements included), components and requirements of a unit *)
Definition size (u : unit_) : nat := rel_bound u + length (kids u) + length (reqs u).

Lemma eval_size u s t l : eval u s t = Some (Some l) -> length l <= leaf_size t.
Proof.
  induction t as [m| |lit c y IHy n IHn|bl]; simpl; intros H; [inversion H; auto | discriminate | |].
  2: { destruct (forallb (decided u s) bl); [|discriminate]. inversion H as [G]. clear H. unfold gives, one_of in G.
       assert (I : exists b, In b bl /\ snd b = Some l).
       { set (f := filter (agrees u s) bl) in *. assert (Sub : incl f bl) by (intros x X; apply filter_In in X; apply X).
         set (gg := filter (fun b => fst (fst b)) f) in *. assert (Sub2 : incl gg f) by (intros x X; apply filter_In in X; apply X).
         destruct gg as [|a [|a2 rest]] eqn:Eg.
         - destruct f as [|b [|b2 f']]; try discriminate. exists b. split; auto. apply Sub. left; auto.
         - exists a. split; auto. apply Sub, Sub2. left; auto.
         - discriminate. }
       destruct I as (b & I & E).
       assert (F : Forall (fun k => k <= list_max (map (fun b => match snd b with Some x => length x | None => 0 end) bl))
                     (map (fun b => match snd b with Some x => length x | None => 0 end) bl)) by (apply list_max_le; auto).
       rewrite Forall_forall in F. apply F. apply in_map_iff. exists b. rewrite E. auto. }
  destruct (conj3 _) as [[]|]; try discriminate; [specialize (IHy H) | specialize (IHn H)]; lia.
Qed.
Lemma rels_size u s : length (rels u s) <= rel_bound u.
Proof.
  unfold rels, rel_bound. rewrite length_app. apply Nat.add_le_mono_l.
  induction (reqs u) as [|q l IH]; simpl; auto. rewrite length_app. apply Nat.add_le_mono; auto.
  unfold added, req_size. rewrite length_app. apply Nat.add_le_mono.
  - destruct (yesb s (rid q)); [|simpl; lia]. destruct (eval u s (body q)) as [[m|]|] eqn:E; simpl; try lia.
    eapply eval_size; eauto.
  - destruct (nob s (rid q)); [|simpl; lia]. destruct (nocase q); simpl; lia.
Qed.

Lemma flat_le {A B} (f : A -> list B) l : (forall x, length (f x) <= 1) -> length (flat_map f l) <= length l.
Proof. intros H. induction l as [|x l IH]; simpl; auto. rewrite length_app. specialize (H x). lia. Qed.

Lemma rule_one u s r : length (rule u s r) <= 1.
Proof.
  destruct r; simpl; auto.
  - destruct (_ || _); simpl; auto. unfold refrule.
    repeat (match goal with |- context [match ?y with _ => _ end] => destruct y end); simpl; auto.
  - destruct (litn u s a); simpl; auto.
Qed.

(* one pass examines at most one conclusion per relation, component and requirement *)
Theorem pass_linear u s : length (enabled u s) <= size u.
Proof.
  unfold enabled, size. rewrite !length_app.
  assert (A : length (flat_map (rule u s) (rels u s)) <= rel_bound u).
  { etransitivity; [apply flat_le; intro; apply rule_one | apply rels_size]. }
  assert (B : length (cong u s) <= length (kids u)).
  { unfold cong. apply flat_le. intros e. destruct (ckid _ _ _ _); simpl; auto. }
  assert (C : length (flat_map (fire u s) (reqs u)) <= length (reqs u)).
  { apply flat_le. intros q. unfold fire. destruct (eval _ _ _) as [[?|]|]; simpl; auto. }
  lia.
Qed.

(* M.3 closure and determination: at most (2 nodes + 2 requirements) changing steps, each pass linear:
   a product of two numbers linear in the unit *)
Theorem work_quadratic u s n r (visit : list state) : wf u s -> rising u s n r -> length visit <= n ->
  list_sum (map (fun x => length (enabled u x)) visit) <= (2 * nn u + 2 * nq u) * size u.
Proof.
  intros W R L. pose proof (steps_linear u s n r W R) as H.
  assert (S : list_sum (map (fun x => length (enabled u x)) visit) <= length visit * size u).
  { clear. induction visit as [|x l IH]; simpl; auto. pose proof (pass_linear u x). unfold list_sum in *. simpl. lia. }
  etransitivity; [exact S|]. apply Nat.mul_le_mono_r. lia.
Qed.
