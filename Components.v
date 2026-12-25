(* The order in which the components n.i of a unit are listed does not matter. *)
From M3 Require Export Determinacy Renaming.

(* n.i is one node *)
Definition fkids (l : list (nat * nat * nat)) : Prop :=
  forall n i y y2, In (n, i, y) l -> In (n, i, y2) l -> y = y2.
Definition with_kids (u : unit_) (k : list (nat * nat * nat)) : unit_ :=
  Unit (nn u) k (text u) (reqs u) (impls u) (items u) (binds u) (ubad u).

Section Kids.
Variables (u : unit_) (k : list (nat * nat * nat)).
Hypothesis Fn : fkids (kids u).
Hypothesis Se : seteq (kids u) k.
Let v := with_kids u k.

Lemma kid_same a i : kid v a i = kid u a i.
Proof.
  assert (F : forall (l : list (nat * nat * nat)) y, List.find (fun e => (fst (fst e) =? a) && (snd (fst e) =? i)) l = Some y ->
              In y l /\ exists z, y = (a, i, z)).
  { intros l y H. apply find_some in H. destruct H as [I P]. split; auto. destruct y as [[x j] z].
    cbn [fst snd] in P. apply andb_true_iff in P. destruct P as [P1 P2]. apply Nat.eqb_eq in P1, P2. subst. eauto. }
  assert (N : forall (l : list (nat * nat * nat)) z, In (a, i, z) l -> List.find (fun e => (fst (fst e) =? a) && (snd (fst e) =? i)) l <> None).
  { intros l z I H. apply (find_none _ _ H) in I. cbn [fst snd] in I. rewrite !Nat.eqb_refl in I. discriminate. }
  unfold kid. cbn [kids v with_kids].
  destruct (List.find _ k) as [y|] eqn:A; destruct (List.find _ (kids u)) as [y2|] eqn:B; auto.
  - apply F in A, B. destruct A as [I [z ->]], B as [I2 [z2 ->]]. cbn [snd]. f_equal.
    apply (Fn a i); auto. apply Se; auto.
  - apply F in A. destruct A as [I [z ->]]. apply Se in I. destruct (N _ _ I B).
  - apply F in B. destruct B as [I [z ->]]. apply Se in I. destruct (N _ _ I A).
Qed.

(* two nodes of one class, or both absent *)
Definition alike (s : state) (x y : option nat) : Prop :=
  match x, y with Some a, Some b => rep s a = rep s b | None, None => True | _, _ => False end.

Lemma ckid_alike s a i : closed u s -> alike s (ckid u s a i) (ckid v s a i).
Proof.
  intros C. unfold ckid. cbn [kids v with_kids].
  set (p := fun e : nat * nat * nat => (rep s (fst (fst e)) =? rep s a) && (snd (fst e) =? i)).
  assert (F : forall l y, List.find p l = Some y ->
              In y l /\ exists x z, y = (x, i, z) /\ rep s x = rep s a).
  { intros l y H. apply find_some in H. destruct H as [I P]. split; auto. destruct y as [[x j] z].
    unfold p in P. cbn [fst snd] in P. apply andb_true_iff in P. destruct P as [P1 P2]. apply Nat.eqb_eq in P1, P2.
    subst. eauto. }
  assert (N : forall l x z, In (x, i, z) l -> rep s x = rep s a -> List.find p l <> None).
  { intros l x z I E H. apply (find_none _ _ H) in I. unfold p in I. cbn [fst snd] in I.
    rewrite E, !Nat.eqb_refl in I. discriminate. }
  destruct (List.find p (kids u)) as [y|] eqn:A; destruct (List.find p k) as [y2|] eqn:B; simpl; auto.
  - apply F in A, B. destruct A as [I (x & z & -> & E)], B as [I2 (x2 & z2 & -> & E2)]. cbn [snd].
    apply Se in I2. destruct (congruent u s x x2 i z z2 C I I2) as (_ & _ & Q); [congruence|auto].
  - apply F in A. destruct A as [I (x & z & -> & E)]. apply Se in I. destruct (N _ _ _ I E B).
  - apply F in B. destruct B as [I (x & z & -> & E)]. apply Se in I. destruct (N _ _ _ I E A).
Qed.

(* what does not read the components is the same *)
Lemma kids_children s a i y : In y (children v s (id a) i) <-> In y (map id (children u s a i)).
Proof.
  unfold id at 1. rewrite map_id. unfold children. cbn [kids v with_kids]. rewrite !in_map_iff.
  split; intros (e & A & I); exists e; split; auto; apply filter_In in I; apply filter_In;
    destruct I as [I P]; split; auto; apply Se, I.
Qed.
Lemma atom_k s lit c : atom v s lit c = atom u s lit c.
Proof.
  destruct c as [a p]. unfold atom. change (litn v s a) with (litn u s a). destruct p; try reflexivity.
  change (nn v) with (nn u).
  assert (O : forall n g, is_on n v s a g = is_on n u s a g).
  { intros n g. apply (is_on_tr u v s s id); auto using kids_children; intros; (reflexivity || tauto). }
  assert (P : forall n g, off n v s a g = off n u s a g).
  { intros n g. apply (off_tr u v s s id); auto using kids_children; intros; (reflexivity || tauto). }
  rewrite O, P. reflexivity.
Qed.
Lemma says_k s b : says v s b = says u s b.
Proof. unfold says. f_equal. apply map_ext. intros c. apply atom_k. Qed.
Lemma eval_k s t : eval v s t = eval u s t.
Proof.
  induction t as [l| |lit c y IHy n IHn|bl]; try reflexivity; cbn [eval].
  - rewrite (map_ext (atom v s lit) (atom u s lit) (atom_k s lit)), IHy, IHn. reflexivity.
  - assert (D : forall b, decided v s b = decided u s b) by (intros; unfold decided; rewrite says_k; reflexivity).
    assert (A : forall b, agrees v s b = agrees u s b) by (intros; unfold agrees; rewrite says_k; reflexivity).
    rewrite (forallb_ext _ _ _ D), (filter_ext _ _ A). reflexivity.
Qed.
Lemma rels_k s : rels v s = rels u s.
Proof.
  unfold rels. change (text v) with (text u). change (reqs v) with (reqs u). f_equal.
  apply flat_map_ext. intros q. unfold added. rewrite eval_k. reflexivity.
Qed.
Lemma fire_k s q : fire v s q = fire u s q.
Proof. unfold fire. rewrite eval_k. reflexivity. Qed.

(* ---- the closed states are the same *)
Lemma rule_same s r : rule v s r = rule u s r.
Proof.
  destruct r; try reflexivity. cbn [rule]. change (litn v s) with (litn u s).
  assert (E : refrule v s a b = refrule u s a b).
  { unfold refrule. rewrite !kid_same. destruct (kid u a 0) as [a0|]; [|reflexivity]. rewrite (kid_same a0). reflexivity. }
  rewrite E. reflexivity.
Qed.
Lemma closed_same s : wf u s -> closed u s -> closed v s.
Proof.
  intros W C. pose proof C as [K F]. split; [exact K|]. rewrite Forall_forall in F.
  apply Forall_forall. intros x I. unfold enabled in I. rewrite !in_app_iff in I. destruct I as [I|[I|I]].
  - apply F. unfold enabled. apply in_or_app. left. apply in_flat_map in I. destruct I as (r & Ir & I).
    apply in_flat_map. exists r. split; [rewrite <- (rels_k s); exact Ir|]. rewrite <- rule_same. exact I.
  - unfold cong in I. apply in_flat_map in I. destruct I as (e & Ie & I). cbn [kids v with_kids] in Ie.
    destruct (ckid v s (fst (fst e)) (snd (fst e))) as [y|] eqn:Q; [|destruct I]. destruct I as [<-|[]].
    destruct e as [[a i] z]. cbn [fst snd] in *. unfold ckid in Q. cbn [kids v with_kids] in Q.
    destruct (List.find _ k) as [[[x j] w]|] eqn:A; [|discriminate]. inversion Q; subst w.
    apply find_some in A. destruct A as [Ix P]. cbn [fst snd] in P. apply andb_true_iff in P.
    destruct P as [P1 P2]. apply Nat.eqb_eq in P1, P2. subst j. apply Se in Ix, Ie.
    destruct (congruent u s x a i y z C Ix Ie P1) as (B1 & B2 & E). simpl. auto.
  - apply F. unfold enabled. apply in_or_app. right. apply in_or_app. right.
    change (reqs v) with (reqs u) in I. rewrite (flat_map_ext _ _ (fire_k s)) in I. exact I.
Qed.
End Kids.

Lemma with_kids_back u k : with_kids (with_kids u k) (kids u) = u.
Proof. destruct u; reflexivity. Qed.

Section Run.
Variables (u : unit_) (k : list (nat * nat * nat)).
Hypothesis Fn : fkids (kids u).
Hypothesis Se : seteq (kids u) k.
Let v := with_kids u k.

Lemma wf_v s : wf u s -> wf v s.
Proof. intros []. split; assumption. Qed.
Lemma wf_u s : wf v s -> wf u s.
Proof. intros []. split; assumption. Qed.
Lemma Fn' : fkids (kids v).
Proof. intros n i y y2 A B. apply (Fn n i); apply Se; auto. Qed.
Lemma closed_iff s : wf u s -> (closed u s <-> closed v s).
Proof.
  intros W. split; [apply closed_same; auto|]. intros C.
  rewrite <- (with_kids_back u k). apply (closed_same v (kids u) Fn' (seteq_sym _ _ Se) s); [apply wf_v, W | exact C].
Qed.

Lemma posfix_kids s : wf u s -> posfix v s = posfix u s.
Proof.
  intros W. pose proof (wf_v s W) as Wv.
  destruct (good_posfix u s W) as [Fu _]. destruct (good_posfix v s Wv) as [Fv _].
  destruct (posfix u s) as [c| |] eqn:A; [| |congruence].
  - destruct (posfix_closed u s c W A) as (Wc & L & C).
    destruct (posfix_least v s c Wv (wf_v c Wc) L (proj1 (closed_iff c Wc) C)) as (c2 & B & W2 & L2 & Lc).
    rewrite B. f_equal. destruct (posfix_closed v s c2 Wv B) as (_ & _ & C2).
    destruct (posfix_least u s c2 W (wf_u c2 W2) L2 (proj2 (closed_iff c2 (wf_u c2 W2)) C2)) as (c3 & A2 & _ & _ & L3).
    assert (c3 = c) by congruence. subst. apply (antisym u); auto using wf_u.
  - destruct (posfix v s) as [c| |] eqn:B; [| reflexivity | congruence].
    destruct (posfix_closed v s c Wv B) as (Wc & L & C).
    destruct (posfix_least u s c W (wf_u c Wc) L (proj2 (closed_iff c (wf_u c Wc)) C)) as (c2 & A2 & _). congruence.
Qed.
Lemma bare_kids s : bare v s = bare u s.
Proof.
  unfold bare. assert (bare_upds v s = bare_upds u s) as ->; [|reflexivity].
  assert (R : rels v s = rels u s) by (apply rels_k; exact Se).
  unfold bare_upds, is_br, in_written. rewrite R. apply flat_map_ext. intros []; try reflexivity.
  unfold v. rewrite !(kid_same u k Fn Se). reflexivity.
Qed.
Lemma cl_kids s : wf u s -> cl v s = cl u s.
Proof.
  intros W. unfold cl. change (fuel v) with (fuel u). apply (iter_ext v); auto using good_clstep.
  intros x Wx. rewrite (posfix_kids x (wf_u x Wx)). destruct (posfix u x) as [y| |]; auto. simpl. apply bare_kids.
  apply wf_v, W.
Qed.

(* conclusions that say the same in every state above s *)
Definition alike_u (s : state) (x y : upd) : Prop :=
  x = y \/ exists a b p, x = UForm a p /\ y = UForm b p /\ a < nn u /\ b < nn u /\ rep s a = rep s b.
Lemma apply_alike us vs s : wf u s -> Forall2 (alike_u s) us vs -> Forall (fits u) us -> Forall (fits u) vs ->
  apply_all us s = apply_all vs s.
Proof.
  intros W A Fu Fv.
  assert (H : forall t, wf u t -> le_st s t -> (Forall (holds t) us <-> Forall (holds t) vs)).
  { intros t Wt L. clear Fu Fv. induction A as [|x y l m Q A IH]; [split; constructor|].
    assert (E : holds t x <-> holds t y).
    { destruct Q as [->|(a & b & p & -> & -> & Ha & Hb & E)]; [tauto|]. simpl. rewrite (wf_cls _ _ Wt).
      unfold formT. rewrite (le_same _ _ L a b E). tauto. }
    split; intros F; inversion F; subst; constructor; [apply E|apply IH|apply E|apply IH]; auto. }
  destruct (apply_all us s) as [t|] eqn:E.
  - destruct (apply_all_ok _ _ _ _ W E) as (Wt & L & Ht). apply (H t Wt L) in Ht.
    destruct (apply_all_min u vs s t W Wt L Ht Fv) as (t' & E' & L'). rewrite E'.
    destruct (apply_all_ok _ _ _ _ W E') as (Wt' & L2 & Ht'). apply (H t' Wt' L2) in Ht'.
    destruct (apply_all_min u us s t' W Wt' L2 Ht' Fu) as (t'' & E'' & L''). assert (t'' = t) by congruence.
    subst t''. f_equal. apply (antisym u); auto.
  - destruct (apply_all vs s) as [t|] eqn:E'; auto.
    destruct (apply_all_ok _ _ _ _ W E') as (Wt & L & Ht). apply (H t Wt L) in Ht.
    destruct (apply_all_min u us s t W Wt L Ht Fu) as (t' & E2 & _). congruence.
Qed.

(* ---- what is read through components *)
Section At.
Variable s : state.
Hypothesis W : wf u s.
Hypothesis C : closed u s.

Lemma ck a i : alike s (ckid u s a i) (ckid v s a i).
Proof. apply (ckid_alike u k Se s a i C). Qed.
Lemma ckid_class (w : unit_) a b i : rep s a = rep s b -> ckid w s a i = ckid w s b i.
Proof. intros E. unfold ckid. rewrite E. reflexivity. Qed.
Lemma formT_class a b : rep s a = rep s b -> formT s a = formT s b.
Proof. unfold formT. intros ->. reflexivity. Qed.

Lemma status_kids x y : alike s x y -> status v s y = status u s x.
Proof.
  destruct x as [a|], y as [b|]; simpl; try contradiction; auto. intros E.
  rewrite <- (formT_class _ _ E). destruct (formT s a) as [[]|]; auto. change (nn v) with (nn u).
  rewrite <- (ckid_class v a b 1 E). pose proof (ck a 1) as Q.
  destruct (ckid u s a 1) as [l|], (ckid v s a 1) as [l2|]; simpl in Q; try contradiction; auto.
  rewrite <- (formT_class _ _ Q), <- Q. reflexivity.
Qed.
Lemma descof_kids b : descof v s b = descof u s b.
Proof.
  unfold descof. destruct (formT s b) as [[]|]; auto. rewrite (status_kids _ _ (ck b 0)). reflexivity.
Qed.
Lemma members_kids F x a : members v s F x a = members u s F x a.
Proof. unfold members. apply flat_map_ext. intros b. rewrite descof_kids. reflexivity. Qed.
Lemma sol_kids : sol v s = sol u s.
Proof.
  unfold sol. assert (Fl : flows v s = flows u s) by (unfold flows, v; rewrite (rels_k u k Se); reflexivity).
  rewrite Fl. change (taken v s) with (taken u s).
  set (F := flows u s). set (c := taken u s F).
  assert (SS : forall x, sol_step v s F x c = sol_step u s F x c).
  { intros x. induction c as [|a l IH]; simpl; auto. rewrite IH, members_kids. reflexivity. }
  generalize (bot c). induction (8 * length c + 2) as [|n IH]; intros x; simpl; auto.
  rewrite SS. destruct (sol_step u s F x c); auto. destruct (sigma_eqb x s0); auto.
Qed.
Lemma kid_bound a i y : ckid u s a i = Some y -> y < nn u.
Proof.
  unfold ckid. destruct (List.find _ (kids u)) as [[[x j] w]|] eqn:A; [|discriminate]. intros H. inversion H; subst.
  apply find_some in A. destruct A as [I _].
  destruct (congruent u s x x j y y C I I eq_refl) as (B & _ & _). rewrite (wf_cls _ _ W) in B. exact B.
Qed.
Lemma sol_upds_kids x : Forall2 (alike_u s) (sol_upds u s x) (sol_upds v s x).
Proof.
  unfold sol_upds. induction x as [|[a [d|]] x IH]; simpl; auto. constructor; [left; reflexivity|].
  apply Forall2_app; auto. destruct (dr d) as [| |q n|]; auto. unfold v. rewrite (kid_same u k Fn Se). fold v.
  destruct (kid u a 0); [repeat constructor|]. pose proof (ck a 0) as Q.
  destruct (ckid u s a 0) as [y|] eqn:A, (ckid v s a 0) as [y2|] eqn:B; simpl in Q; try contradiction.
  - constructor; auto. right. exists y, y2, (FDyn q n). repeat split; auto.
    + eapply kid_bound; eauto.
    + unfold ckid in B. cbn [kids v with_kids] in B.
      destruct (List.find _ k) as [[[x0 j] w]|] eqn:Z; [|discriminate]. inversion B; subst.
      apply find_some in Z. destruct Z as [I _]. apply Se in I.
      destruct (congruent u s x0 x0 j y2 y2 C I I eq_refl) as (Bd & _ & _). rewrite (wf_cls _ _ W) in Bd. exact Bd.
  - repeat constructor.
Qed.
Lemma then_kids us vs : apply_all vs s = apply_all us s -> then_cl v vs s = then_cl u us s.
Proof.
  intros E. unfold then_cl, step_with. rewrite E. change (consistent v) with (consistent u).
  destruct (apply_all us s) as [t|] eqn:A; auto. destruct (consistent u t); auto. simpl. apply cl_kids.
  apply (apply_all_ok _ _ _ _ W A).
Qed.
Lemma inside_kids : inside v s = inside u s.
Proof.
  assert (ST : forall w, in_step v s w = in_step u s w).
  { intros w. unfold in_step. change (reps v s) with (reps u s). apply filter_ext. intros b.
    cbn [kids v with_kids]. symmetry. apply seteq_existsb, Se. }
  assert (SP : forall n w, spread n v s w = spread n u s w).
  { induction n as [|n IH]; intros [|a w]; simpl; auto. rewrite ST, IH. reflexivity. }
  assert (CT : contested v s = contested u s).
  { unfold contested. change (reqs v) with (reqs u). apply flat_map_ext. intros q.
    apply (contested_reads u v s (atom_k u k Se s) (fun a g => eq_refl)). }
  unfold inside. rewrite CT. change (reps v s) with (reps u s). change (items v) with (items u). apply SP.
Qed.
Lemma next_kids : next v s = next u s.
Proof.
  assert (E2 : I2 v s = I2 u s).
  { unfold I2. rewrite sol_kids. destruct (sol u s) as [x| |]; auto. simpl. apply then_kids. symmetry.
    apply apply_alike; auto using sol_upds_kids, sol_upds_fits.
    apply Forall_forall. intros y I. pose proof (sol_upds_fits v s x) as F. rewrite Forall_forall in F.
    apply F in I. exact I. }
  assert (R : rels v s = rels u s) by (apply rels_k; exact Se).
  assert (E3 : I3 v s = I3 u s).
  { apply then_kids. unfold I3_upds. unfold v at 1. rewrite (rels_k u k Se). reflexivity. }
  assert (E4 : I4 v s = I4 u s) by (apply then_kids; reflexivity).
  assert (EW : IW v s = IW u s).
  { apply then_kids. unfold IW_upds. change (reqs v) with (reqs u). f_equal. apply flat_map_ext. intros q.
    apply (IW_of_reads u v s (atom_k u k Se s) (fun a g => eq_refl)). }
  assert (E5 : I5 v s = I5 u s).
  { apply then_kids.
    assert (D : forall a, defaults v s a = defaults u s a) by (intros a; unfold defaults; rewrite (rels_k u k Se); reflexivity).
    assert (G : forall a, given v s a = given u s a) by (intros a; unfold given; rewrite D; reflexivity).
    unfold I5_upds. cbv zeta. rewrite inside_kids. change (reps v s) with (reps u s). change (reqs v) with (reqs u).
    rewrite (filter_ext (fun a => negb (det s a) && nonempty (defaults v s a) && negb (mem a (inside u s))) (fun a => negb (det s a) && nonempty (defaults u s a) && negb (mem a (inside u s))))
      by (intro; rewrite D; reflexivity).
    rewrite (filter_ext (fun a => nonempty (strong (defaults v s a))) (fun a => nonempty (strong (defaults u s a))))
      by (intro; rewrite D; reflexivity).
    f_equal. apply flat_map_ext. intros a. rewrite G. reflexivity. }
  assert (E6 : I6 v s = I6 u s).
  { apply then_kids. unfold I6_upds. unfold v at 1. rewrite (rels_k u k Se). reflexivity. }
  unfold next, orelse. rewrite E2, E3, E4, EW, E5, E6. reflexivity.
Qed.

(* ---- constraints and types *)
Lemma ground_class (w : unit_) d a b : rep s a = rep s b -> ground d w s a = ground d w s b.
Proof.
  destruct d; simpl; auto. intros E. rewrite (formT_class _ _ E). destruct (formT s b) as [f|]; auto.
  induction (seq 0 (arity f)) as [|i l IH]; simpl; auto. rewrite (ckid_class w a b i E), IH. reflexivity.
Qed.
Lemma ground_kids : forall d a, ground d v s a = ground d u s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. destruct (formT s a) as [f|]; auto.
  induction (seq 0 (arity f)) as [|i l IHl]; simpl; auto. rewrite IHl. f_equal. pose proof (ck a i) as Q.
  destruct (ckid u s a i) as [y|], (ckid v s a i) as [y2|]; simpl in Q; try contradiction; auto.
  rewrite IH. symmetry. apply ground_class, Q.
Qed.
Lemma same_ty_class (w : unit_) d a a2 b b2 : rep s a = rep s a2 -> rep s b = rep s b2 ->
  same_ty d w s a b = same_ty d w s a2 b2.
Proof.
  intros A B. destruct d; simpl; unfold same; rewrite A, B; auto. f_equal.
  rewrite (formT_class _ _ A), (formT_class _ _ B). destruct (formT s a2) as [f|]; auto.
  destruct (formT s b2) as [g|]; auto. f_equal. induction (seq 0 (arity f)) as [|i l IH]; simpl; auto.
  rewrite (ckid_class w a a2 i A), (ckid_class w b b2 i B), IH. reflexivity.
Qed.
Lemma same_ty_kids : forall d a b, same_ty d v s a b = same_ty d u s a b.
Proof.
  induction d as [|d IH]; intros a b; auto. simpl. f_equal. destruct (formT s a) as [f|]; auto.
  destruct (formT s b) as [g|]; auto. f_equal. induction (seq 0 (arity f)) as [|i l IHl]; simpl; auto.
  rewrite IHl. f_equal. pose proof (ck a i) as P. pose proof (ck b i) as Q.
  destruct (ckid u s a i) as [x|], (ckid v s a i) as [x2|]; simpl in P; try contradiction; auto.
  destruct (ckid u s b i) as [y|], (ckid v s b i) as [y2|]; simpl in Q; try contradiction; auto.
  rewrite IH. symmetry. apply same_ty_class; auto.
Qed.
Lemma implements_kids a b p : rep s a = rep s b -> implements v s a p = implements u s b p.
Proof.
  intros Q. transitivity (implements u s a p).
  - apply (implements_tr u v s s id).
    all: first [ reflexivity | intros a0 i y; apply (kids_children u k Se) | intros i; split; auto ].
  - unfold implements. apply existsb_iff; [tauto|]. intros i. rewrite (is_on_class u s _ a b _ Q). reflexivity.
Qed.
Lemma assignable_kids a b : assignable v s a b = assignable u s a b.
Proof.
  unfold assignable. destruct (same s a b); auto. cbn [orb]. change (nn v) with (nn u).
  destruct (formT s a) as [[]|]; auto. destruct (formT s b) as [[]|]; auto.
  pose proof (ck a 0) as P. pose proof (ck b 0) as Q.
  destruct (ckid u s a 0) as [a0|], (ckid v s a 0) as [a1|]; simpl in P; try contradiction; auto.
  destruct (ckid u s b 0) as [b0|], (ckid v s b 0) as [b1|]; simpl in Q; try contradiction; auto. f_equal.
  rewrite <- (formT_class _ _ P), <- (formT_class _ _ Q).
  destruct k1, k0; auto.
  - rewrite same_ty_kids, (same_ty_class u _ a1 a0 b1 b0) by auto. f_equal.
    destruct (formT s a0); auto. destruct (formT s b0) as [[]|]; auto. f_equal.
    apply implements_kids. symmetry. exact P.
  - destruct (formT s a0) as [[]|]; auto. rewrite <- (ckid_class v a0 a1 0 P). pose proof (ck a0 0) as Z.
    destruct (ckid u s a0 0) as [e|], (ckid v s a0 0) as [e2|]; simpl in Z; try contradiction; auto.
    rewrite same_ty_kids. apply same_ty_class; auto.
  - rewrite same_ty_kids. apply same_ty_class; auto.
Qed.
Lemma noparam_class (w : unit_) d a b : rep s a = rep s b -> noparam d w s a = noparam d w s b.
Proof.
  destruct d; simpl; auto. intros E. rewrite (formT_class _ _ E). destruct (formT s b) as [f|]; auto.
  destruct f; auto; induction (seq 0 _) as [|i l IH]; simpl; auto; rewrite (ckid_class w a b i E), IH; reflexivity.
Qed.
Lemma noparam_kids : forall d a, noparam d v s a = noparam d u s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. destruct (formT s a) as [f|]; auto.
  assert (L : forall l, forallb (fun i => match ckid v s a i with Some b => noparam d v s b | None => true end) l
                      = forallb (fun i => match ckid u s a i with Some b => noparam d u s b | None => true end) l).
  { induction l as [|i l IHl]; simpl; auto. rewrite IHl. f_equal. pose proof (ck a i) as Q.
    destruct (ckid u s a i) as [y|], (ckid v s a i) as [y2|]; simpl in Q; try contradiction; auto.
    rewrite IH. symmetry. apply noparam_class, Q. }
  destruct f; auto.
Qed.
Lemma sized_kids a : sized v s a = sized u s a.
Proof.
  unfold sized. destruct (formT s a) as [[]|]; auto. pose proof (ck a 1) as Q.
  destruct (ckid u s a 1) as [x|], (ckid v s a 1) as [y|]; simpl in Q; try contradiction; auto.
  rewrite (formT_class _ _ Q). reflexivity.
Qed.
Lemma check_kids : check v s = check u s.
Proof.
  unfold check. change (reqs v) with (reqs u). unfold v at 2. rewrite (rels_k u k Se). fold v. change (items v) with (items u).
  change (nn v) with (nn u). f_equal; [f_equal|].
  - induction (rels u s) as [|r l IH]; simpl; auto. rewrite IH. f_equal. destruct r; try reflexivity; cbn [check_rel].
    + apply assignable_kids.
    + change (nn v) with (nn u). apply ground_kids.
    + destruct c; try reflexivity.
      * destruct (formT s a) as [f|]; auto. destruct f; auto; apply implements_kids; reflexivity.
      * apply implements_kids; reflexivity.
      * apply sized_kids.
  - apply eq_true_iff_eq. rewrite !forallb_forall.
    split; intros F a I; specialize (F a I); rewrite noparam_kids in *; assumption.
Qed.
Lemma typ_class (w : unit_) d a b : rep s a = rep s b -> typ d w s a = typ d w s b.
Proof.
  destruct d; simpl; auto. intros E. rewrite (formT_class _ _ E). destruct (formT s b) as [f|]; auto.
  f_equal. apply map_ext. intros i. rewrite (ckid_class w a b i E). reflexivity.
Qed.
Lemma typ_kids : forall d a, typ d v s a = typ d u s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. destruct (formT s a) as [f|]; auto. f_equal.
  apply map_ext. intros i. pose proof (ck a i) as Q.
  destruct (ckid u s a i) as [y|], (ckid v s a i) as [y2|]; simpl in Q; try contradiction; auto.
  rewrite IH. symmetry. apply typ_class, Q.
Qed.
End At.

Lemma solve_kids : solve v = solve u.
Proof.
  unfold solve. change (ubad v) with (ubad u). destruct (ubad u); auto. change (start v) with (start u).
  rewrite (cl_kids _ (wf_start u)). destruct (cl u (start u)) as [s| |] eqn:C0; auto. cbn [bind].
  change (fuel v) with (fuel u). destruct (good_cl u _ (wf_start u)) as [_ Gc]. destruct (Gc s C0) as [W _].
  destruct (cl_closed u _ _ (wf_start u) C0) as (_ & _ & C & _).
  assert (H : forall n x, wf u x -> closed u x -> iter n (next v) x = iter n (next u) x).
  { induction n as [|n IH]; intros x Wx Cx; auto. simpl. rewrite (next_kids x Wx Cx).
    destruct (good_next u x Wx) as [_ Gx]. destruct (next u x) as [y| |] eqn:N; auto. cbn [bind].
    destruct (state_eqb x y); auto. apply IH; [apply (Gx y eq_refl) | exact (next_closed u x y Wx Cx N)]. }
  apply H; auto.
Qed.

Theorem components_order : infer v = infer u /\ types v = types u.
Proof.
  assert (I : infer v = infer u).
  { unfold infer. rewrite solve_kids. destruct (solve u) as [s| |] eqn:E; auto. cbn [bind].
    destruct (solve_done u s E) as (W & _ & C & _). rewrite (check_kids s C). reflexivity. }
  split; auto. unfold types. rewrite I. destruct (infer u) as [s| |] eqn:E; auto. cbn [bind].
  destruct (infer_accepted u s E) as [So _]. destruct (solve_done u s So) as (W & _ & C & _).
  change (binds v) with (binds u). change (nn v) with (nn u). f_equal. apply map_ext. intros p.
  f_equal. apply typ_kids; auto.
Qed.
End Run.

(* two units that are renamings of one another, everything listed in any order *)
Theorem same_up_to_names u r k w : renames u r -> fkids (kids (rename r u)) -> seteq (kids (rename r u)) k ->
  equiv (with_kids (rename r u) k) w -> types w = types u.
Proof.
  intros G F S E. destruct (determinacy _ _ E) as [_ <-].
  rewrite (proj2 (components_order (rename r u) k F S)). apply (renaming_invariance u r G).
Qed.
