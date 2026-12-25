(* The one lemma on instances: the relations of [inst] are those that §5.12 states of a written type. *)
From M3 Require Import Annex Assemble.

Fixpoint wsize (t : wty) : nat :=
  match t with
  | TRef _ _ x | TSlice _ _ x => S (wsize x)
  | TArr x l => S (wsize x + wsize l)
  | TAnon l | TDyn _ l | TApp _ l => S (list_sum (map wsize l))
  | TFnP _ l r => S (list_sum (map wsize l) + wsize r)
  | _ => 1
  end.
Lemma parts_smaller t x : In x (wparts t) -> wsize x < wsize t.
Proof.
  assert (S : forall l, In x l -> wsize x <= list_sum (map wsize l)).
  { induction l as [|a l IH]; [intros []|]. intros [->|I]; unfold list_sum in *; simpl; [lia|]. specialize (IH I). lia. }
  destruct t; simpl; try contradiction.
  - intros [<-|[]]; lia.
  - intros [<-|[]]; lia.
  - intros [<-|[<-|[]]]; lia.
  - intros I. apply S in I. lia.
  - intros I. apply S in I. lia.
  - intros I. apply in_app_or in I. destruct I as [I|[<-|[]]]; [apply S in I|]; lia.
  - intros I. apply S in I. lia.
Qed.

Lemma numbered_app {A B} (f : nat -> A -> B) : forall l i x, numbered f i (l ++ [x]) = numbered f i l ++ [f (i + length l) x].
Proof.
  induction l as [|a l IH]; intros i x; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.
Lemma nth_numbered {A B} (f : nat -> A -> B) : forall l i j,
  nth_error (numbered f i l) j = option_map (f (i + j)) (nth_error l j).
Proof.
  induction l as [|a l IH]; intros i j; destruct j; simpl; auto.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.

Lemma inst_eq self m p t r :
  inst t p r self m =
  match outer self m t with
  | None => (wr_node self m t p r, [])
  | Some None => (At p r, [Node (At p r)])
  | Some (Some f) =>
      let ys := numbered (fun i x => inst x p (r ++ [i]) self m) 0 (wparts t) in
      (At p r, wshaped (At p r) f (map fst ys) ++ flat_map snd ys)
  end.
Proof.
  assert (G : forall l i,
    (fix go (i : nat) (l : list wty) : list nm * list srel :=
       match l with
       | [] => ([], [])
       | x :: l' => let y := inst x p (r ++ [i]) self m in
                    let z := go (S i) l' in (fst y :: fst z, snd y ++ snd z)
       end) i l
    = (map fst (numbered (fun i x => inst x p (r ++ [i]) self m) i l),
       flat_map snd (numbered (fun i x => inst x p (r ++ [i]) self m) i l))).
  { induction l as [|x l IH]; intros i; simpl; auto. rewrite IH. reflexivity. }
  destruct t; cbn [inst outer wparts]; try (cbn [wr_node]; destruct (assoc _ m); cbn [numbered map flat_map app]; rewrite ?app_nil_r; reflexivity);
    try (cbn [wr_node]; destruct self; cbn [numbered map flat_map app]; rewrite ?app_nil_r; reflexivity);
    try reflexivity; rewrite ?G, ?numbered_app, ?map_app, ?flat_map_app;
    cbn [numbered map flat_map fst snd Nat.add app]; rewrite ?app_nil_r, <- ?app_assoc; try reflexivity.
Qed.
Lemma inst_node self m t p r : fst (inst t p r self m) = wr_node self m t p r.
Proof.
  rewrite inst_eq. destruct t; cbn [outer wr_node]; try destruct (assoc _ m); try destruct self; reflexivity.
Qed.

Lemma in_parts a ks x : In x (parts a ks) <-> exists i k, nth_error ks i = Some k /\ x = Eq (Sub a i) k.
Proof.
  unfold parts. rewrite in_map_iff.
  assert (C : forall (l : list nm) s i k, In (i, k) (combine (seq s (length l)) l) <-> exists j, i = s + j /\ nth_error l j = Some k).
  { induction l as [|y l IH]; intros s i k; simpl.
    - split; [intros []|]. intros ([|j] & _ & N); discriminate N.
    - rewrite IH. split.
      + intros [E|(j & -> & N)]; [inversion E; exists 0; rewrite Nat.add_0_r; auto | exists (S j); rewrite Nat.add_succ_r; auto].
      + intros ([|j] & -> & N); simpl in N; [inversion N; rewrite Nat.add_0_r; auto|].
        right. exists j. rewrite Nat.add_succ_r. auto. }
  split.
  - intros ([i k] & <- & I). apply C in I. destruct I as (j & -> & N). exists j, k. auto.
  - intros (i & k & N & ->). exists (i, k). split; auto. apply C. exists i. auto.
Qed.

Theorem inst_written self m p x : forall t r, In x (snd (inst t p r self m)) <-> written self m t p r x.
Proof.
  intros t. remember (wsize t) as n eqn:E. revert t E.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0). intros t E r.
  assert (IHx : forall y r', In y (wparts t) -> (In x (snd (inst y p r' self m)) <-> written self m y p r' x)).
  { intros y r' I. apply (IH (wsize y)); auto. subst n. apply parts_smaller, I. }
  rewrite inst_eq. destruct (outer self m t) as [[f|]|] eqn:O.
  - cbn [snd]. rewrite in_app_iff. unfold wshaped, shaped. cbn [In]. rewrite in_parts, in_flat_map. split.
    + intros [[<-|[<-|[<-|(i & k & N & ->)]]]|(y & Iy & Ix)].
      * eapply wt_mark; eauto.
      * eapply wt_node; eauto.
      * eapply wt_has; eauto.
      * rewrite nth_error_map, nth_numbered in N. destruct (nth_error (wparts t) i) as [z|] eqn:Z; [|discriminate].
        inversion N; subst. cbn [Nat.add]. rewrite inst_node. eapply wt_part; eauto.
      * apply In_nth_error in Iy. destruct Iy as (i & N). rewrite nth_numbered in N.
        destruct (nth_error (wparts t) i) as [z|] eqn:Z; [|discriminate]. inversion N; subst. cbn [Nat.add] in Ix.
        eapply wt_within; eauto. apply IHx; auto. eapply nth_error_In; eauto.
    + intros W. inversion W; subst.
      * left. auto.
      * match goal with H : outer self m t = Some (Some ?f') |- _ => assert (f' = f) by congruence end. subst. left. auto.
      * left. auto.
      * match goal with H : outer self m t = Some (Some ?f') |- _ => assert (f' = f) by congruence end. subst.
        left. right. right. right. eexists _, _. split; [|reflexivity].
        rewrite nth_error_map, nth_numbered.
        match goal with H : nth_error (wparts t) _ = Some ?z |- _ => rewrite H end. cbn [option_map Nat.add].
        rewrite inst_node. reflexivity.
      * right. match goal with H : nth_error (wparts t) ?i = Some ?y |- _ =>
          exists (inst y p (r ++ [i]) self m); split;
          [apply nth_error_In with i; rewrite nth_numbered, H; reflexivity |
           apply IHx; [eapply nth_error_In; eauto | assumption]] end.
  - cbn [snd In]. split.
    + intros [<-|[]]. eapply wt_node; eauto.
    + intros W. inversion W; subst; try (left; reflexivity); exfalso; congruence.
  - cbn [snd]. split; [intros []|]. intros W. inversion W; subst; congruence.
Qed.
