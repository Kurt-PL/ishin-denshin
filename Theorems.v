(* M.3.5 and M.3.6 as a whole: termination, forms kept, what an accepted unit satisfies. *)
From M3 Require Export Sol.

(* ------------------------------------------------------------------ every item is good *)
Lemma good_then_cl u (us : state -> list upd) : good u (fun s => then_cl u (us s) s).
Proof. unfold then_cl. apply (good_bind u (fun s => step_with u (us s) s) (cl u)); [apply good_step_with | apply good_cl]. Qed.
Lemma good_I2 u : good u (I2 u).
Proof.
  intros s W. unfold I2. pose proof (sol_terminates u s) as T. destruct (sol u s) as [x| |]; simpl;
    try (split; congruence).
  exact (good_then_cl u (fun s => sol_upds u s x) s W).
Qed.
Lemma good_I3 u : good u (I3 u). Proof. apply (good_then_cl u (I3_upds u)). Qed.
Lemma good_I4 u : good u (I4 u). Proof. apply (good_then_cl u (I4_upds u)). Qed.
Lemma good_IW u : good u (IW u). Proof. apply (good_then_cl u (IW_upds u)). Qed.
Lemma good_I5 u : good u (I5 u). Proof. apply (good_then_cl u (I5_upds u)). Qed.
Lemma good_I6 u : good u (I6 u). Proof. apply (good_then_cl u (I6_upds u)). Qed.

Lemma orelse_cases u s r k t : orelse u s r k = Done t ->
  (r = Done s /\ k = Done t) \/ (r = Done t /\ s <> t).
Proof.
  unfold orelse. destruct r as [x| |]; simpl; try discriminate. destruct (state_eqb s x) eqn:E.
  - apply state_eqb_eq in E; subst. auto.
  - intros H; inversion H; subst. right. split; auto. intros Q. apply state_eqb_eq in Q. congruence.
Qed.
Lemma orelse_fuel u s r k : r <> NoFuel -> k <> NoFuel -> orelse u s r k <> NoFuel.
Proof. intros A B. unfold orelse. destruct r as [x| |]; simpl; try congruence. destruct (state_eqb s x); congruence. Qed.

Lemma next_cases u s t : next u s = Done t ->
  (I2 u s = Done s /\ I3 u s = Done s /\ I4 u s = Done s /\ IW u s = Done s /\ I5 u s = Done s /\ I6 u s = Done t) \/
  (s <> t /\ (I2 u s = Done t \/ I3 u s = Done t \/ I4 u s = Done t \/ IW u s = Done t \/ I5 u s = Done t)).
Proof.
  unfold next. intros H.
  apply orelse_cases in H. destruct H as [[A H]|[A N]]; [|right; auto].
  apply orelse_cases in H. destruct H as [[B H]|[B N]]; [|right; auto].
  apply orelse_cases in H. destruct H as [[C H]|[C N]]; [|right; auto].
  apply orelse_cases in H. destruct H as [[D H]|[D N]]; [|right; auto 6].
  apply orelse_cases in H. destruct H as [[F H]|[F N]]; [|right; auto 7].
  left; auto 7.
Qed.

Lemma good_next u : good u (next u).
Proof.
  intros s W.
  destruct (good_I2 u s W) as [F2 G2], (good_I3 u s W) as [F3 G3], (good_I4 u s W) as [F4 G4],
    (good_I5 u s W) as [F5 G5], (good_I6 u s W) as [F6 G6], (good_IW u s W) as [FW GW].
  split.
  - unfold next. repeat apply orelse_fuel; auto.
  - intros t H. apply next_cases in H. destruct H as [(_ & _ & _ & _ & _ & H)|(_ & [H|[H|[H|[H|H]]]])]; auto.
Qed.

(* ------------------------------------------------------------------ M.3.7.7 termination *)
Theorem solve_terminates u : solve u <> NoFuel.
Proof.
  unfold solve. destruct (ubad u); [congruence|].
  destruct (good_cl u (start u) (wf_start u)) as [F G].
  destruct (cl u (start u)) as [s| |]; simpl; try congruence.
  destruct (G s eq_refl) as [W _]. apply (iter_fuel_good u _ (good_next u) s W).
Qed.
Theorem infer_terminates u : infer u <> NoFuel.
Proof.
  unfold infer. pose proof (solve_terminates u). destruct (solve u); simpl; try congruence.
  destruct (check u x); congruence.
Qed.

Lemma iter_pres (P : state -> Prop) f : (forall s t, P s -> f s = Done t -> P t) ->
  forall n s t, P s -> iter n f s = Done t -> P t.
Proof.
  intros H n. induction n as [|n IH]; intros s t Ps E; [discriminate|]. simpl in E.
  destruct (f s) as [s'| |] eqn:F; try discriminate. simpl in E. destruct (state_eqb s s').
  - inversion E; subst; auto.
  - eapply IH; [|exact E]. eauto.
Qed.

Lemma then_cl_closed u us s t : wf u s -> then_cl u us s = Done t -> closed u t.
Proof.
  intros W H. unfold then_cl in H. destruct (good_step_with u (fun _ => us) s W) as [_ G].
  destruct (step_with u us s) as [x| |]; try discriminate. simpl in H.
  destruct (G x eq_refl) as [Wx _]. apply (cl_closed u x t Wx H).
Qed.
Lemma next_closed u s t : wf u s -> closed u s -> next u s = Done t -> closed u t.
Proof.
  intros W C H. apply next_cases in H. destruct H as [(_ & _ & _ & _ & _ & H)|(_ & [H|[H|[H|[H|H]]]])].
  - apply (then_cl_closed _ _ _ _ W H).
  - unfold I2 in H. destruct (sol u s); try discriminate. apply (then_cl_closed _ _ _ _ W H).
  - apply (then_cl_closed _ _ _ _ W H).
  - apply (then_cl_closed _ _ _ _ W H).
  - apply (then_cl_closed _ _ _ _ W H).
  - apply (then_cl_closed _ _ _ _ W H).
Qed.

(* M.3.5.9: the solution is closed, above the start, and no item determines anything further *)
Theorem solve_done u s : solve u = Done s ->
  wf u s /\ le_st (start u) s /\ closed u s /\
  I2 u s = Done s /\ I3 u s = Done s /\ I4 u s = Done s /\ IW u s = Done s /\ I5 u s = Done s /\
  I6 u s = Done s.
Proof.
  unfold solve. destruct (ubad u); [discriminate|]. intros H.
  destruct (good_cl u (start u) (wf_start u)) as [_ G].
  destruct (cl u (start u)) as [s0| |] eqn:C0; try discriminate. simpl in H.
  destruct (G s0 eq_refl) as [W0 L0]. destruct (cl_closed u _ _ (wf_start u) C0) as (_ & _ & Cl0 & _).
  destruct (iter_good u _ (good_next u) _ s0 W0 (mu_bound u s0)) as [_ B].
  destruct (B s H) as (W & L & F).
  assert (P : wf u s /\ closed u s).
  { apply (iter_pres (fun x => wf u x /\ closed u x) (next u)) with (n := fuel u) (s := s0).
    - intros x y [Wx Cx] E. destruct (good_next u x Wx) as [_ Gx]. destruct (Gx y E).
      split; [assumption | exact (next_closed u x y Wx Cx E)].
    - split; assumption.
    - exact H. }
  split; auto. split; [eapply le_trans; eauto|]. split; [apply P|].
  apply next_cases in F. destruct F as [F|[N _]]; [exact F|congruence].
Qed.

(* ------------------------------------------------------------------ M.3.7.13: forms once given stay *)
Theorem forms_stay u s t : wf u s -> (next u s = Done t \/ I2 u s = Done t \/ I3 u s = Done t \/
  I4 u s = Done t \/ IW u s = Done t \/ I5 u s = Done t \/ I6 u s = Done t \/ cl u s = Done t \/ posfix u s = Done t) ->
  forall a f, formT s a = Some f -> formT t a = Some f.
Proof.
  intros W H a f F. assert (L : le_st s t).
  { destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - apply (proj2 (good_next u s W) t H). - apply (proj2 (good_I2 u s W) t H).
    - apply (proj2 (good_I3 u s W) t H). - apply (proj2 (good_I4 u s W) t H).
    - apply (proj2 (good_IW u s W) t H). - apply (proj2 (good_I5 u s W) t H). - apply (proj2 (good_I6 u s W) t H).
    - apply (proj2 (good_cl u s W) t H). - apply (proj2 (good_posfix u s W) t H). }
  apply (le_form _ _ L); auto.
Qed.

Lemma closed_rule u s r x : closed u s -> In r (rels u s) -> In x (rule u s r) -> holds s x.
Proof.
  intros [_ F] I J0. rewrite Forall_forall in F. apply F. unfold enabled. apply in_or_app. left.
  apply in_flat_map. eauto.
Qed.
Lemma text_rels u s r : In r (text u) -> In r (rels u s).
Proof. intros. unfold rels. apply in_or_app; auto. Qed.

Theorem written_forms u s a f : solve u = Done s -> In (Rhas a f) (text u) -> formT s a = Some f.
Proof.
  intros H I. destruct (solve_done u s H) as (_ & _ & C & _).
  apply (closed_rule u s (Rhas a f) (UForm a f) C); [apply text_rels; auto | left; auto].
Qed.

(* ------------------------------------------------------------------ M.3.6: an accepted unit *)
(* the type at a is determined, and each type within it; a finite tree *)
Inductive grounded (u : unit_) (s : state) : nat -> Prop :=
| Grounded a f : formT s a = Some f ->
    (forall i, i < arity f -> exists b, ckid u s a i = Some b /\ grounded u s b) -> grounded u s a.
(* b is a component of the type at a *)
Definition component (u : unit_) (s : state) (b a : nat) : Prop :=
  exists f i, formT s a = Some f /\ i < arity f /\ ckid u s a i = Some b.
Inductive within (u : unit_) (s : state) : nat -> nat -> Prop :=
| within1 b a : component u s b a -> within u s b a
| withinS c b a : component u s c b -> within u s b a -> within u s c a.

Lemma ground_sound u s : forall d a, ground d u s a = true -> grounded u s a.
Proof.
  induction d as [|d IH]; intros a H; [discriminate|]. simpl in H.
  destruct (formT s a) as [f|] eqn:F; [|discriminate]. apply (Grounded u s a f F). intros i Hi.
  rewrite forallb_forall in H. specialize (H i). destruct (ckid u s a i) as [b|] eqn:K.
  - exists b. split; auto. apply IH, H, in_seq. lia.
  - discriminate H. apply in_seq. lia.
Qed.

Lemma same_class u s a b : rep s a = rep s b -> formT s a = formT s b /\ forall i, ckid u s a i = ckid u s b i.
Proof. intros E. split; [unfold formT; rewrite E; auto | intros i; unfold ckid; rewrite E; auto]. Qed.

Lemma component_class u s x y c : rep s x = rep s y -> component u s c x -> component u s c y.
Proof.
  intros E (g & i & Fg & Hi & K). destruct (same_class u s x y E) as [F K'].
  exists g, i. rewrite <- F, <- K'. auto.
Qed.
Lemma within_class u s c x : within u s c x -> forall y, rep s x = rep s y -> within u s c y.
Proof.
  intros W. induction W as [b a C|c b a C W IH]; intros y E.
  - apply within1. apply (component_class u s a y); auto.
  - apply (withinS u s c b y C). auto.
Qed.
Lemma within_snoc u s c x : within u s c x -> Acc (component u s) x -> Acc (within u s) x.
Proof.
  intros _ A. induction A as [x _ IH]. constructor. intros y W.
  induction W as [b0 a0 C0|c0 b0 a0 C0 W0 IHW].
  - apply IH; auto.
  - pose proof (IHW IH) as Ab. apply (Acc_inv Ab). apply within1; auto.
Qed.
Lemma acc_irrefl {A} (R : A -> A -> Prop) x : Acc R x -> ~ R x x.
Proof. intros H. induction H as [x _ IH]. intros Q. exact (IH x Q Q). Qed.

Fixpoint grounded_acc u s a (G : grounded u s a) {struct G} : Acc (component u s) a.
Proof.
  destruct G as [a f F H]. constructor. intros b (g & i & Fg & Hi & K).
  assert (g = f) by congruence. subst g.
  destruct (H i Hi) as (b' & K' & G'). assert (b' = b) by congruence. subst b'.
  exact (grounded_acc u s b G').
Qed.

(* no type contains itself *)
Theorem grounded_acyclic u s a : grounded u s a -> forall b, rep s b = rep s a -> ~ within u s b a.
Proof.
  intros G b E W.
  pose proof (grounded_acc u s a G) as A.
  assert (Ab : Acc (component u s) b).
  { constructor. intros c C. apply (Acc_inv A). apply (component_class u s b a); auto. }
  pose proof (within_class u s b a W b (eq_sym E)) as Wb.
  exact (acc_irrefl _ b (within_snoc u s b b Wb Ab) Wb).
Qed.

(* M.3.6.2, M.3.6.3 and the rest, for the solution of an accepted unit *)
Record accepted (u : unit_) (s : state) : Prop := {
  acc_equated : forall a b, In (Req a b) (rels u s) -> rep s a = rep s b;
  acc_forms : forall a f, In (Rhas a f) (rels u s) -> formT s a = Some f;
  acc_literal : forall a flt f, In (Rlit a flt) (text u) -> formT s a = Some f -> numok flt f = true;
  acc_assignable : forall a b, In (Rfl a b) (rels u s) -> assignable u s a b = true;
  acc_operand : forall a, In (Rnum a) (rels u s) ->
      exists f, formT s a = Some f /\ (numok false f = true \/ numok true f = true);
  acc_determined : forall a, In (Rnode a) (rels u s) -> grounded u s a;
  acc_acyclic : forall a, In (Rnode a) (rels u s) -> forall b, rep s b = rep s a -> ~ within u s b a;
  acc_requirements : forall q, In q (reqs u) -> yesb s (rid q) = true \/ nob s (rid q) = true;
  acc_items : forall a, In a (items u) -> noparam (S (nn u)) u s a = true
}.

Theorem infer_accepted u s : infer u = Done s -> solve u = Done s /\ accepted u s.
Proof.
  unfold infer. intros H. destruct (solve u) as [s0| |] eqn:E; try discriminate. simpl in H.
  destruct (check u s0) eqn:C; [|discriminate]. inversion H; subst s0. split; auto.
  destruct (solve_done u s E) as (_ & _ & Cl & _).
  unfold check in C. apply andb_true_iff in C. destruct C as [C C3]. apply andb_true_iff in C.
  destruct C as [C1 C2]. rewrite forallb_forall in C1, C2, C3.
  assert (G : forall a, In (Rnode a) (rels u s) -> grounded u s a).
  { intros a I. apply ground_sound with (d := S (nn u)). apply (C2 _ I). }
  split.
  - intros a b I. apply (closed_rule u s _ (UMerge a b) Cl I). left; auto.
  - intros a f I. apply (closed_rule u s _ (UForm a f) Cl I). left; auto.
  - intros a flt f I F. destruct Cl as [K _]. unfold consistent in K. rewrite forallb_forall in K.
    specialize (K _ I). cbv beta iota in K. rewrite F in K. exact K.
  - intros a b I. apply (C2 _ I).
  - intros a I. specialize (C2 _ I). simpl in C2. destruct (formT s a) as [f|]; [|discriminate].
    exists f. split; [reflexivity|]. destruct f; try discriminate C2; simpl; auto.
  - exact G.
  - intros a I. apply grounded_acyclic, G, I.
  - intros q I. apply orb_true_iff, (C1 _ I).
  - exact C3.
Qed.
