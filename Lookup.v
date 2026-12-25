(* 09.md §9.2.1, §5.12 ("A method invocation waits also until ..."): a method invocation fires only when every block that offers the name is
   decided, so the block it chooses is the one chosen on the type as it ends up. *)
From M3 Require Import Theorems.

(* whatever the choice gives, every block is decided, and it is what the chosen one (an inherent one
   preferred, exactly one) gives *)
Theorem choice_spec u s l x : eval u s (Pick l) = Some x ->
  Forall (fun b => says u s b <> None) l /\ x = gives (filter (agrees u s) l).
Proof.
  simpl. destruct (forallb (decided u s) l) eqn:D; [|discriminate]. intros H. inversion H; subst. split; auto.
  apply Forall_forall. intros b I. rewrite forallb_forall in D. specialize (D b I). unfold decided in D.
  destruct (says u s b); congruence.
Qed.

(* it gives the same in every later state, from the same block: the one that the forms of the later state
   choose *)
Theorem chosen_on_the_final_type u s t l x : le_st s t -> settled u t -> eval u s (Pick l) = Some x ->
  eval u t (Pick l) = Some x /\ filter (agrees u t) l = filter (agrees u s) l /\ x = gives (filter (agrees u t) l).
Proof.
  intros L C H. pose proof (eval_mono u s t _ _ L C H) as H'. split; auto.
  destruct (choice_spec u t l x H') as [_ Q]. split; auto.
  simpl in H. destruct (forallb (decided u s) l) eqn:D; [|discriminate]. apply (blocks_mono u s t l L C D).
Qed.
