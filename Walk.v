(* All sites of a unit: the closure of [children] from the roots. *)
From M3 Require Export Sites.

Definition size (c : site) : nat :=
  match c with XE _ _ x _ => esize x | XP _ _ q _ => psize q | XS _ _ s => ssize s end.

Section Walk.
Variable P : program.
Fixpoint walk (n : nat) (c : site) : list site :=
  c :: match n with 0 => [] | S m => flat_map (walk m) (children P c) end.
(* the sites of the unit whose outermost sites are [roots] *)
Definition sites (roots : list site) : list site := flat_map (fun c => walk (size c) c) roots.

(* a construct of the text: a root, or a child of one *)
Inductive occurs (roots : list site) : site -> Prop :=
| occurs_root c : In c roots -> occurs roots c
| occurs_child d c : occurs roots d -> In c (children P d) -> occurs roots c.

(* ---- every child is smaller *)
Lemma sum_in {A} (f : A -> nat) (x : A) l : In x l -> f x <= list_sum (map f l).
Proof.
  induction l as [|a l IH]; [intros []|]. intros [->|I]; unfold list_sum in *; simpl; [lia|]. specialize (IH I). lia.
Qed.
Lemma each_in {A} (f : nat -> A -> list site) c : forall l i, In c (each f i l) -> exists j x, In x l /\ In c (f j x).
Proof.
  induction l as [|a l IH]; intros i H; [destruct H|]. simpl in H. apply in_app_or in H. destruct H as [H|H].
  - exists i, a. split; [left|]; auto.
  - destruct (IH _ H) as (j & x & I & Q). exists j, x. split; [right|]; auto.
Qed.
Lemma thread_in p c : forall l g i, In c (thread p g i l) -> exists j g' s, In s l /\ c = XS (j :: p) g' s.
Proof.
  induction l as [|a l IH]; intros g i H; [destruct H|]. destruct H as [<-|H].
  - exists i, g, a. split; [left|]; auto.
  - destruct (IH _ _ H) as (j & g' & s & I & Q). exists j, g', s. split; [right|]; auto.
Qed.

Lemma smaller c d : In d (children P c) -> size d < size c.
Proof.
  assert (PL : forall p g l, In d (plain p g l) -> size d < S (list_sum (map esize l))).
  { intros p g l H. apply each_in in H. destruct H as (j & x & I & [<-|[]]). simpl. pose proof (sum_in esize x l I). lia. }
  assert (FA : forall p g l, In d (free_args P p g l) -> size d < S (list_sum (map esize l))).
  { intros p g l H. apply each_in in H. destruct H as (j & x & I & [<-|[]]). simpl. pose proof (sum_in esize x l I). lia. }
  assert (CS : forall p g y bn, In d (fst (cond_sites p g y bn)) -> size d <= esize y).
  { intros p g y bn H. destruct y; simpl in H;
      repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H. }
  destruct c as [p g x o|p g q v|p g s]; cbn [children size].
  - destruct x; cbn [children esize]; intros H;
      try (repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H; fail).
    + (* assign *) destruct (match x1 with EName n => lookup g n | _ => None end);
        repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + (* call *) destruct (call_params P g p f targs) as [u|].
      * apply each_in in H. destruct H as (j & y & I & [<-|[]]). simpl. pose proof (sum_in esize y args I). lia.
      * apply PL in H. lia.
    + destruct H as [<-|H]; [simpl; lia|]. apply each_in in H. destruct H as (j & y & I & [<-|[]]). simpl.
      pose proof (sum_in esize y args I). lia.
    + destruct H as [<-|H]; [simpl; lia|]. apply FA in H. lia.
    + apply FA in H. lia.
    + destruct (construction P s None targs p (sself g)); [|destruct H].
      apply each_in in H. destruct H as (j & y & I & [<-|[]]). simpl.
      pose proof (sum_in (fun f => esize (snd f)) y fields I). lia.
    + destruct (construction P s (Some v) targs p (sself g)); [|destruct H].
      apply each_in in H. destruct H as (j & y & I & [<-|[]]). simpl.
      pose proof (sum_in (fun f => esize (snd f)) y fields I). lia.
    + apply PL in H. lia.
    + apply PL in H. lia.
    + apply FA in H. lia.
    + apply FA in H. lia.
    + apply in_app_or in H. destruct H as [H|H]; [apply CS in H; destruct els; lia|].
      destruct els as [[n b]|]; repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + destruct H as [<-|H]; [simpl; lia|]. apply each_in in H. destruct H as (j & arm & I & H).
      pose proof (sum_in (fun a => psize (fst a) + esize (snd a)) arm arms I) as Q. cbv beta in Q.
      destruct H as [<-|H]; [simpl; lia|]. destruct arm as [q b]. cbn [fst snd] in *.
      destruct b; cbn [esize] in Q; repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + apply thread_in in H. destruct H as (j & g' & s & I & ->). simpl. pose proof (sum_in ssize s l I). lia.
    + apply in_app_or in H. destruct H as [H|H].
      * destruct c as [c|]; [|destruct H]. apply CS in H. lia.
      * destruct H as [<-|H]; [simpl; lia|]. destruct els as [[n y]|]; repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + destruct e as [y|]; repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + destruct e as [y|]; [|destruct H]. destruct (find_target _ _);
        repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + destruct (find_target _ _); repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
  - destruct q; cbn [children psize]; intros H;
      try (repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H; fail).
    + destruct (construction P s None None p (sself g)); [|destruct H].
      apply each_in in H. destruct H as (j & f & I & H). destruct (assoc (fst f) (c_fields b)); [|destruct H].
      destruct H as [<-|[]]. simpl. pose proof (sum_in (fun f => psize (snd f)) f fields I). lia.
    + destruct (construction P s (Some v0) None p (sself g)); [|destruct H].
      apply each_in in H. destruct H as (j & f & I & H). destruct (assoc (fst f) (c_fields b)); [|destruct H].
      destruct H as [<-|[]]. simpl. pose proof (sum_in (fun f => psize (snd f)) f fields I). lia.
    + apply each_in in H. destruct H as (j & y & I & [<-|[]]). simpl. pose proof (sum_in psize y l I). lia.
    + apply each_in in H. destruct H as (j & y & I & [<-|[]]). simpl. pose proof (sum_in psize y l I). lia.
  - destruct s; cbn [children ssize]; intros H.
    + destruct e; repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
    + repeat (destruct H as [<-|H]; [simpl; lia|]); destruct H.
Qed.

(* ---- the computed sites are the constructs of the text *)
Lemma walk_occurs roots : forall n c, occurs roots c -> forall d, In d (walk n c) -> occurs roots d.
Proof.
  induction n as [|n IH]; intros c O d H; simpl in H; (destruct H as [<-|H]; [auto|]); [destruct H|].
  apply in_flat_map in H. destruct H as (e & I & H). apply (IH e); auto. eapply occurs_child; eauto.
Qed.
Lemma walk_child : forall n c d e, size c <= n -> In d (walk n c) -> In e (children P d) -> In e (walk n c).
Proof.
  induction n as [|n IH]; intros c d e S H C; simpl in H.
  - destruct H as [<-|[]]. apply smaller in C. lia.
  - simpl. destruct H as [<-|H].
    + right. apply in_flat_map. exists e. split; auto. destruct n; left; auto.
    + right. apply in_flat_map in H. destruct H as (x & I & H). apply in_flat_map. exists x. split; auto.
      apply (IH x d e); auto. apply smaller in I. lia.
Qed.
Theorem sites_occur roots c : In c (sites roots) <-> occurs roots c.
Proof.
  unfold sites. split.
  - intros H. apply in_flat_map in H. destruct H as (r & I & H). eapply walk_occurs; [constructor; exact I|exact H].
  - intros O. induction O as [c I|d c O IH C].
    + apply in_flat_map. exists c. split; auto. destruct (size c); left; auto.
    + apply in_flat_map in IH. destruct IH as (r & I & H). apply in_flat_map. exists r. split; auto.
      eapply walk_child; eauto.
Qed.
End Walk.
