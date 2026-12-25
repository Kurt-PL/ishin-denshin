(* §5.12 and the translator, on the whole text: what the text states is what [translate] collects. *)
From M3 Require Import Assemble Annex Equal Complete Reqeq Reqsnd Marks2 Marks3 Walk.
From Stdlib Require Import List Bool.
Import ListNotations.
Strategy opaque [jumps jumps_ targets flow_ inst signature construction matchc local sites roots].

Section Whole.
Variable P : program.

Lemma constructs c : construct_of P c <-> In c (all_sites P).
Proof. unfold construct_of, all_sites. symmetry. apply sites_occur. Qed.

Lemma in_outs {A} (proj : out -> list A) x :
  In x (flat_map proj (outs P)) <-> exists c, construct_of P c /\ In x (proj (local P c)).
Proof.
  unfold outs. rewrite in_flat_map. split.
  - intros (o & Ho & Hx). apply in_map_iff in Ho. destruct Ho as (c & <- & Hc). exists c. split; [apply constructs|]; assumption.
  - intros (c & Hc & Hx). exists (local P c). split; [apply in_map, constructs|]; assumption.
Qed.

(* the four outputs *)
Lemma marked_iff h : In h (flat_map omarks (outs P)) <-> reached P h.
Proof.
  rewrite in_outs. unfold reached. split; intros (c & C & H); exists c; split; try assumption;
    [apply sound_marks|apply complete_marks]; assumption.
Qed.
Lemma pmem_iff p l : pmem p l = true <-> In p l.
Proof.
  unfold pmem. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply path_eqb_eq in E. subst. assumption.
  - intros H. exists p. split; [assumption|]. apply path_eqb_eq. reflexivity.
Qed.
Lemma pmem_false p l : pmem p l = false <-> ~ In p l.
Proof. rewrite <- pmem_iff. destruct (pmem p l); split; congruence. Qed.

Lemma falls_iff p : In p (falls_of (outs P) (flat_map omarks (outs P))) <-> Annex.falls P p.
Proof.
  unfold falls_of, Annex.falls. rewrite in_outs.
  split; intros (c & C & H); exists c; split; try assumption;
    [apply (sound_fall P)|apply complete_fall]; assumption.
Qed.

Definition received : list path :=
  flat_map omarks (outs P) ++ falls_of (outs P) (flat_map omarks (outs P)).
Lemma received_iff h : In h received <-> receives P h.
Proof. unfold received, receives. rewrite in_app_iff, marked_iff, falls_iff. reflexivity. Qed.

(* the relations *)
(* what §5.12 states of the text, with what clause 6 constrains, is what the translator collects *)
Theorem states_is_the_translation r : states P r \/ states_clause6 P r <-> In r (text_rels P).
Proof.
  unfold text_rels, rels_of. cbv zeta. fold received. rewrite !in_app_iff, in_outs.
  unfold none_constructs, none_bindings, states_clause6. rewrite !in_flat_map. split.
  - intros [H|(c & C & H)]; [|left; exists c; split; [assumption|apply complete_clause6; assumption]].
    destruct H as [c r C H|p r F H|c p C H N|c d C H N].
    + left. exists c. split; [assumption|apply complete_rels; assumption].
    + right; left. exists p. split; [apply falls_iff; assumption|exact H].
    + right; right; left. exists p. split.
      * apply in_outs. exists c. split; [assumption|apply complete_cons; assumption].
      * assert (E : pmem p received = false) by (apply pmem_false; rewrite received_iff; assumption).
        rewrite E. left. reflexivity.
    + right; right; right. exists d. split.
      * apply in_outs. exists c. split; [assumption|apply complete_open; assumption].
      * assert (E : pmem (bkey d) received = false) by (apply pmem_false; rewrite received_iff; assumption).
        rewrite E. left. reflexivity.
  - intros [(c & C & H)|[(p & F & H)|[(p & F & H)|(d & F & H)]]].
    + apply sound_rels in H. destruct H as [H|H]; [left; apply S_at with c; assumption|right; exists c; split; assumption].
    + left. apply (S_falls P) with p; [apply falls_iff; assumption|exact H].
    + destruct (pmem p received) eqn:E; [destruct H|]. destruct H as [<-|[]].
      apply in_outs in F. destruct F as (c & C & F).
      left. apply S_none_value with c; [assumption|apply (sound_cons P); assumption|].
      rewrite <- received_iff, <- pmem_false. assumption.
    + destruct (pmem (bkey d) received) eqn:E; [destruct H|]. destruct H as [<-|[]].
      apply in_outs in F. destruct F as (c & C & F).
      left. apply S_none_binding with c; [assumption|apply (sound_open P); assumption|].
      rewrite <- received_iff, <- pmem_false. assumption.
Qed.

(* the requirements *)
Theorem states_req_is_the_translation q : states_req P q <-> In q (text_reqs P).
Proof.
  unfold states_req, text_reqs. rewrite in_outs.
  split; intros (c & C & H); exists c; split; try assumption; [apply complete_reqs|apply sound_reqs]; assumption.
Qed.
End Whole.
