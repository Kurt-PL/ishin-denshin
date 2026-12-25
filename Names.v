(* M.3.1.1: nodes named by the position of their construct in the text; relations and requirements
   over such names. *)
From Stdlib Require Ascii.
From M3 Require Export Lang Solve.

Definition path := list nat.          (* reversed: the child i of p is i :: p *)
Inductive nm :=
| At (p : path) (r : list nat)        (* a node of the construct at p; [At p []] is ty(e) *)
| Sub (n : nm) (i : nat).             (* n.i *)

(* equality of names, computed without building proofs *)
Fixpoint path_eqb (p q : list nat) : bool :=
  match p, q with
  | [], [] => true
  | x :: p', y :: q' => (x =? y) && path_eqb p' q'
  | _, _ => false
  end.
Fixpoint nm_eqb (a b : nm) : bool :=
  match a, b with
  | At p r, At p' r' => path_eqb p p' && path_eqb r r'
  | Sub m i, Sub m' j => (i =? j) && nm_eqb m m'
  | _, _ => false
  end.
Lemma path_eqb_eq p q : path_eqb p q = true <-> p = q.
Proof.
  revert q; induction p as [|x p IH]; intros [|y q]; simpl; try (split; congruence).
  rewrite andb_true_iff, Nat.eqb_eq, IH. split; [intros [-> ->]; auto | intros H; inversion H; auto].
Qed.
Lemma nm_eqb_eq a b : nm_eqb a b = true <-> a = b.
Proof.
  revert b; induction a as [p r|m IH i]; intros [p' r'|m' j]; simpl; try (split; congruence).
  - rewrite andb_true_iff, !path_eqb_eq. split; [intros [-> ->]; auto | intros H; inversion H; auto].
  - rewrite andb_true_iff, Nat.eqb_eq, IH. split; [intros [-> ->]; auto | intros H; inversion H; auto].
Qed.
Definition nm_dec (a b : nm) : {a = b} + {a <> b}.
Proof.
  destruct (nm_eqb a b) eqn:E; [left; apply nm_eqb_eq; exact E | right; intros H; apply nm_eqb_eq in H; congruence].
Defined.

(* M.3.2.1: the relations, under the names of the annex.  [Num] (an arithmetic operand) and [Node] (a node
   of the text, M.3.6.2) are what the constraints look at. *)
Inductive srel :=
| Eq (a b : nm) | Has (a : nm) (f : form) | Fl (a b : nm) | Lit (a : nm) (flt : bool)
| Def (a : nm) (t : option base)   (* None: the default type of an integer literal *)
| NoVal (a : nm) | Cast (a : nm) | Num (a : nm) | Node (a : nm)
| Wr (a : nm) | Br (a : nm) | Chk (a : nm) (c : chk).

Definition sblock := (bool * list (nm * pat) * option (list srel))%type.
Inductive stree :=
| Gives (l : list srel)
| Refuses
| Wait (lit : bool) (conj : list (nm * pat)) (yes no : stree)
| Choose (l : list sblock).
Record sreq := Sq { qname : nm; qsubj : nm; qbody : stree; qno : option (list srel) }.
