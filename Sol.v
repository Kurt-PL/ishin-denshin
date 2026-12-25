(* M.3.5.2: the iteration ends, and gives the least solution by decay. *)
From M3 Require Export Closure Join.

Lemma descof_OK u s b : Forall OK (descof u s b).
Proof.
  unfold descof. destruct (formT s b) as [f|]; [|constructor]. destruct f; try constructor; [|constructor].
  intros H. simpl in *. destruct k; [discriminate|]. destruct (is_proto _) eqn:P; auto.
Qed.

Definition OKs (x : sigma) : Prop := forall a, Forall OK (look x a).
Definition below (x y : sigma) : Prop :=
  forall a d, In d (look x a) -> exists d', In d' (look y a) /\ LE d d'.

Lemma members_OK u s F x a : OKs x -> Forall OK (members u s F x a).
Proof.
  intros H. apply Forall_forall. intros d I. unfold members in I. apply in_flat_map in I.
  destruct I as (b & _ & I). apply in_app_or in I. destruct I as [I|I].
  - pose proof (descof_OK u s b) as Q. rewrite Forall_forall in Q. auto.
  - pose proof (H b) as Q. rewrite Forall_forall in Q. auto.
Qed.

Lemma members_below u s F x y a d : below x y -> In d (members u s F x a) ->
  exists d', In d' (members u s F y a) /\ LE d d'.
Proof.
  intros B I. unfold members in *. apply in_flat_map in I. destruct I as (b & Ib & I).
  apply in_app_or in I. destruct I as [I|I].
  - exists d. split; [|apply LE_refl]. apply in_flat_map. exists b. split; auto. apply in_or_app; auto.
  - destruct (B _ _ I) as (d' & I' & L). exists d'. split; auto. apply in_flat_map. exists b.
    split; auto. apply in_or_app; auto.
Qed.

(* one step, as a function of each candidate *)
Definition val (u : unit_) (s : state) F x (a : nat) : option desc :=
  match J (members u s F x a) with JOk d => Some d | _ => None end.
Definition defined_at u s F x (a : nat) : Prop := J (members u s F x a) <> JUndef.

Lemma sol_step_spec u s F x c y : sol_step u s F x c = Some y ->
  y = map (fun a => (a, val u s F x a)) c /\ Forall (defined_at u s F x) c.
Proof.
  revert y. induction c as [|a r IH]; simpl; intros y H.
  - inversion H; auto.
  - destruct (sol_step u s F x r) as [z|] eqn:E; [|discriminate]. destruct (IH z eq_refl) as [-> D].
    unfold val, defined_at. destruct (J (members u s F x a)) eqn:Q; inversion H; subst;
      split; auto; constructor; auto; congruence.
Qed.
Lemma sol_step_total u s F x c : Forall (defined_at u s F x) c ->
  sol_step u s F x c = Some (map (fun a => (a, val u s F x a)) c).
Proof.
  induction c as [|a r IH]; intros H; simpl; auto. inversion H; subst. rewrite IH by auto.
  unfold val, defined_at in *. destruct (J (members u s F x a)); congruence.
Qed.

Lemma look_map (f : nat -> option desc) c a :
  look (map (fun a => (a, f a)) c) a = if mem a c then match f a with Some d => [d] | None => [] end else [].
Proof.
  unfold look, mem. induction c as [|b r IH]; simpl; auto.
  rewrite (Nat.eqb_sym a b). destruct (b =? a) eqn:E; simpl; auto.
  apply Nat.eqb_eq in E; subst. reflexivity.
Qed.
Lemma mem_In a l : mem a l = true <-> In a l.
Proof.
  unfold mem. rewrite existsb_exists. split.
  - intros (x & I & E). apply Nat.eqb_eq in E. subst; auto.
  - intros I. exists a. split; auto. apply Nat.eqb_refl.
Qed.
Lemma bot_look c a : look (bot c) a = [].
Proof. unfold bot. rewrite (look_map (fun _ => None)). destruct (mem a c); auto. Qed.

Lemma val_OK u s F x c : OKs x -> OKs (map (fun a => (a, val u s F x a)) c).
Proof.
  intros H a. rewrite look_map. destruct (mem a c); [|constructor]. unfold val.
  destruct (J (members u s F x a)) eqn:E; constructor; auto.
  destruct (J_lub _ _ (members_OK u s F x a H) E) as (_ & _ & O). exact O.
Qed.

(* the chain rises *)
Lemma val_below u s F x y c : OKs x -> OKs y -> below x y ->
  Forall (defined_at u s F x) c -> Forall (defined_at u s F y) c ->
  below (map (fun a => (a, val u s F x a)) c) (map (fun a => (a, val u s F y a)) c).
Proof.
  intros Ox Oy B Dx Dy a d I. rewrite look_map in *. destruct (mem a c) eqn:M; [|destruct I].
  apply mem_In in M. rewrite Forall_forall in Dx, Dy. specialize (Dx a M). specialize (Dy a M).
  unfold val in *. destruct (J (members u s F x a)) as [| |j] eqn:Ex; [destruct I | destruct I | destruct I as [<-|[]]].
  assert (N : members u s F x a <> []).
  { intros Q. rewrite Q in Ex. discriminate. }
  destruct (J (members u s F y a)) as [| |j'] eqn:Ey.
  - apply J_empty in Ey. destruct (members u s F x a) as [|m r] eqn:Q; [congruence|].
    destruct (members_below u s F x y a m B) as (m' & I' & _); [rewrite Q; left; auto|].
    rewrite Ey in I'. destruct I'.
  - exfalso. apply Dy. exact Ey.
  - exists j'. split; [left; auto|].
    destruct (J_mono (members u s F x a) (members u s F y a) j') as (j2 & E & L); auto using members_OK.
    { intros m Im. apply members_below with (x := x); auto. }
    congruence.
Qed.

(* ---- height: how often a descriptor can rise *)
Definition rank (d : desc) : nat :=
  (match dt d with Excl => 0 | Shared => 1 | Unm => 2 end) + (if m_mut (dm d) then 0 else 1)
  + (if m_atomic (dm d) then 1 else 0) + (if m_vol (dm d) then 1 else 0)
  + match dk d with Slc => 2 | One => match dr d with RUnk => 0 | _ => 1 end end.
Lemma rank_le7 d : rank d <= 7.
Proof. unfold rank. destruct (dt d), (m_mut (dm d)), (m_atomic (dm d)), (m_vol (dm d)), (dk d), (dr d); lia. Qed.
Lemma rank_mono d e : LE d e -> d = e \/ rank d < rank e.
Proof.
  intros H. destruct (desc_eqb d e) eqn:E; [left; apply desc_eqb_eq; auto|]. right.
  assert (N : d <> e) by (intros Q; apply desc_eqb_eq in Q; congruence). clear E.
  destruct H as [T A V M K].
  assert (TR : (match dt d with Excl => 0 | Shared => 1 | Unm => 2 end) <= (match dt e with Excl => 0 | Shared => 1 | Unm => 2 end)
               /\ (dt d <> dt e -> (match dt d with Excl => 0 | Shared => 1 | Unm => 2 end) < (match dt e with Excl => 0 | Shared => 1 | Unm => 2 end))).
  { destruct (dt d), (dt e); destruct T as [T|[T|T]]; try discriminate T; split; intros; try congruence; lia. }
  assert (MU : (if m_mut (dm d) then 0 else 1) <= (if m_mut (dm e) then 0 else 1) /\
               (m_mut (dm d) <> m_mut (dm e) -> (if m_mut (dm d) then 0 else 1) < (if m_mut (dm e) then 0 else 1))).
  { destruct (m_mut (dm d)), (m_mut (dm e)); split; intros; try congruence; try lia; discriminate (M eq_refl). }
  assert (UP : forall x y : bool, (x = true -> y = true) ->
             (if x then 1 else 0) <= (if y then 1 else 0) /\ (x <> y -> (if x then 1 else 0) < (if y then 1 else 0))).
  { intros [] [] Q; split; intros; try congruence; try lia; discriminate (Q eq_refl). }
  pose proof (UP _ _ A) as AT. pose proof (UP _ _ V) as VO.
  set (kr := fun (k0 : kind) (r0 : rho) => match k0 with Slc => 2 | One => match r0 with RUnk => 0 | _ => 1 end end).
  assert (KR : kr (dk d) (dr d) <= kr (dk e) (dr e) /\
               (dk d <> dk e \/ dr d <> dr e -> kr (dk d) (dr d) < kr (dk e) (dr e))).
  { unfold kr. destruct (dk d), (dk e); try contradiction.
    - destruct K as [->|[K1 K2]]; [split; [lia|intros [|]; congruence]|]. rewrite K1.
      destruct (dr e); split; intros; try lia; try (destruct H as [|]; congruence).
    - destruct K as [[K|Ar] ->]; [rewrite K; split; intros; lia|]. destruct (dr d); try discriminate; split; intros; lia.
    - rewrite K. split; [lia|intros [|]; congruence]. }
  assert (EQ : rank d = (match dt d with Excl => 0 | Shared => 1 | Unm => 2 end) + (if m_mut (dm d) then 0 else 1)
                        + (if m_atomic (dm d) then 1 else 0) + (if m_vol (dm d) then 1 else 0) + kr (dk d) (dr d))
    by reflexivity.
  assert (EQ2 : rank e = (match dt e with Excl => 0 | Shared => 1 | Unm => 2 end) + (if m_mut (dm e) then 0 else 1)
                        + (if m_atomic (dm e) then 1 else 0) + (if m_vol (dm e) then 1 else 0) + kr (dk e) (dr e))
    by reflexivity.
  assert (ONE : dt d <> dt e \/ m_mut (dm d) <> m_mut (dm e) \/ m_atomic (dm d) <> m_atomic (dm e) \/
                m_vol (dm d) <> m_vol (dm e) \/ (dk d <> dk e \/ dr d <> dr e)).
  { destruct (tribe_eqb (dt d) (dt e)) eqn:Q1; [|left; intros Q; apply tribe_eqb_eq in Q; congruence].
    destruct (Bool.eqb (m_mut (dm d)) (m_mut (dm e))) eqn:Q2; [|right; left; intros Q; rewrite Q, eqb_reflx in Q2; discriminate].
    destruct (Bool.eqb (m_atomic (dm d)) (m_atomic (dm e))) eqn:Q3;
      [|right; right; left; intros Q; rewrite Q, eqb_reflx in Q3; discriminate].
    destruct (Bool.eqb (m_vol (dm d)) (m_vol (dm e))) eqn:Q4;
      [|right; right; right; left; intros Q; rewrite Q, eqb_reflx in Q4; discriminate].
    destruct (kind_eqb (dk d) (dk e)) eqn:Q5;
      [|right; right; right; right; left; intros Q; apply kind_eqb_eq in Q; congruence].
    destruct (rho_eqb (dr d) (dr e)) eqn:Q6;
      [|right; right; right; right; right; intros Q; apply rho_eqb_eq in Q; congruence].
    exfalso. apply N. apply tribe_eqb_eq in Q1. apply eqb_prop in Q2, Q3, Q4. apply kind_eqb_eq in Q5.
    apply rho_eqb_eq in Q6. destruct d as [t [m1 m2 m3] k r], e as [t' [n1 n2 n3] k' r']. simpl in *. congruence. }
  rewrite EQ, EQ2. destruct TR as [T1 T2], MU as [M1 M2], AT as [A1 A2], VO as [V1 V2], KR as [K1 K2].
  destruct ONE as [X|[X|[X|[X|X]]]]; [specialize (T2 X) | specialize (M2 X) | specialize (A2 X) | specialize (V2 X)
                                    | specialize (K2 X)]; lia.
Qed.

Definition hgt (o : option desc) : nat := match o with Some d => S (rank d) | None => 0 end.
Lemma hgt_le8 o : hgt o <= 8.
Proof. destruct o; simpl; [pose proof (rank_le7 d); lia | lia]. Qed.
Fixpoint total (f : nat -> option desc) (c : list nat) : nat :=
  match c with [] => 0 | a :: r => hgt (f a) + total f r end.
Lemma total_bound f c : total f c <= 8 * length c.
Proof. induction c as [|a r IH]; simpl; [lia|]. pose proof (hgt_le8 (f a)). lia. Qed.

Lemma total_rise (f g : nat -> option desc) c :
  (forall a d, In a c -> f a = Some d -> exists e, g a = Some e /\ LE d e) ->
  map (fun a => (a, f a)) c = map (fun a => (a, g a)) c \/ total f c < total g c.
Proof.
  induction c as [|a r IH]; simpl; intros H; auto.
  assert (Ha : f a = g a \/ hgt (f a) < hgt (g a)).
  { destruct (f a) as [d|] eqn:E.
    - destruct (H a d (or_introl eq_refl) E) as (e & -> & L). destruct (rank_mono _ _ L) as [->|Q]; auto.
      right; simpl; lia.
    - destruct (g a); simpl; auto. right; lia. }
  assert (Le : hgt (f a) <= hgt (g a)) by (destruct Ha as [->|]; lia).
  destruct IH as [E|Q]; [intros b d I; apply H; auto| |].
  - destruct Ha as [->|Q]; [left; rewrite E; auto|]. right.
    assert (total f r = total g r).
    { clear -E. revert E. induction r as [|b r IH]; simpl; auto. intros E. inversion E. rewrite H0. auto. }
    lia.
  - right. lia.
Qed.

Lemma sigma_eqb_eq x y : sigma_eqb x y = true <-> x = y.
Proof.
  unfold sigma_eqb. revert y; induction x as [|[a o] x IH]; intros [|[b p] y]; simpl;
    try (split; congruence).
  rewrite !andb_true_iff, Nat.eqb_eq, IH. 
  assert (opt_eqb desc_eqb o p = true <-> o = p) as ->.
  { destruct o, p; simpl; try (split; congruence). rewrite desc_eqb_eq. split; congruence. }
  split; [intros [[] ]; congruence | intros H; inversion H; auto].
Qed.

(* the state of the iteration: x is bot or the step of a smaller z *)
Record chain u s F c (x : sigma) : Prop := {
  ch_ok : OKs x;
  ch_shape : exists f, x = map (fun a => (a, f a)) c;
  ch_rise : Forall (defined_at u s F x) c -> below x (map (fun a => (a, val u s F x a)) c)
}.

Lemma chain_bot u s F c : chain u s F c (bot c).
Proof.
  split.
  - intros a. rewrite bot_look. constructor.
  - exists (fun _ => None). reflexivity.
  - intros _ a d I. rewrite bot_look in I. destruct I.
Qed.
Lemma chain_step u s F c x y : chain u s F c x -> sol_step u s F x c = Some y -> chain u s F c y.
Proof.
  intros [O Sh R] H. apply sol_step_spec in H. destruct H as [-> D]. split.
  - apply val_OK; auto.
  - eauto.
  - intros D'. apply val_below; auto using val_OK.
Qed.

(* M.3.5.2: the iteration ends *)
Lemma sol_iter_fuel u s F c : forall n x f, chain u s F c x -> x = map (fun a => (a, f a)) c ->
  8 * length c - total f c + 1 < n -> sol_iter n u s F c x <> NoFuel.
Proof.
  induction n as [|n IH]; intros x f C E M; [lia|]. simpl.
  destruct (sol_step u s F x c) as [y|] eqn:S; [|congruence].
  destruct (sigma_eqb x y) eqn:Q; [congruence|].
  pose proof (chain_step _ _ _ _ _ _ C S) as C'.
  apply sol_step_spec in S. destruct S as [Y D].
  pose proof (ch_rise _ _ _ _ _ C D) as R.
  destruct (total_rise f (val u s F x) c) as [T|T].
  - intros a d Ia Fa. destruct (R a d) as (e & Ie & L).
    + rewrite E, look_map. apply mem_In in Ia. rewrite Ia, Fa. left; auto.
    + rewrite look_map in Ie. apply mem_In in Ia. rewrite Ia in Ie.
      destruct (val u s F x a) as [e'|]; [|destruct Ie]. destruct Ie as [<-|[]]. eauto.
  - assert (Q2 : sigma_eqb x y = true) by (apply sigma_eqb_eq; congruence). congruence.
  - apply (IH y (val u s F x)); auto. pose proof (total_bound (val u s F x) c). lia.
Qed.

Theorem sol_terminates u s : sol u s <> NoFuel.
Proof.
  unfold sol. apply (sol_iter_fuel u s _ _ _ _ (fun _ => None)).
  - apply chain_bot.
  - reflexivity.
  - set (c := taken u s (flows u s)). assert (total (fun _ => None) c = 0) as -> by (induction c; auto). lia.
Qed.

Lemma sol_iter_done u s F c : forall n x r, chain u s F c x -> sol_iter n u s F c x = Done r ->
  chain u s F c r /\ sol_step u s F r c = Some r.
Proof.
  induction n as [|n IH]; intros x r C H; [discriminate|]. simpl in H.
  destruct (sol_step u s F x c) as [y|] eqn:S; [|discriminate].
  destruct (sigma_eqb x y) eqn:Q.
  - inversion H; subst. apply sigma_eqb_eq in Q. subst y. auto.
  - apply (IH y); auto. eapply chain_step; eauto.
Qed.

(* M.3.5.2: sol is a solution: each candidate has the common type of what flows to it *)
Theorem sol_solves u s r : sol u s = Done r ->
  let F := flows u s in let c := taken u s F in
  r = map (fun a => (a, val u s F r a)) c /\ Forall (defined_at u s F r) c /\ OKs r.
Proof.
  intros H F c. unfold sol in H. apply sol_iter_done in H; [|apply chain_bot].
  destruct H as [C S]. apply sol_step_spec in S. destruct S as [E D].
  split; auto. split; auto. apply (ch_ok _ _ _ _ _ C).
Qed.

(* a solution up to decay: t is above all that flows to each candidate *)
Definition solution u s F c (t : sigma) : Prop :=
  forall a d, In a c -> In d (members u s F t a) -> exists e, In e (look t a) /\ LE d e.

Lemma look_one t a e e' : In e (look t a) -> In e' (look t a) -> e' = e.
Proof.
  unfold look. destruct (List.find (fun p => fst p =? a) t) as [p|]; [|contradiction].
  destruct p as [b o]. destruct o as [d|]; [|contradiction]. simpl. intuition congruence.
Qed.

Lemma sol_iter_least u s F c t : solution u s F c t ->
  forall n x, chain u s F c x -> below x t ->
  forall r, sol_iter n u s F c x = Done r -> below r t.
Proof.
  intros T n. induction n as [|n IH]; intros x C B r H; [discriminate|]. simpl in H.
  destruct (sol_step u s F x c) as [y|] eqn:S; [|discriminate].
  destruct (sigma_eqb x y) eqn:Q; [inversion H; subst; auto|].
  apply (IH y); auto. { eapply chain_step; eauto. }
  apply sol_step_spec in S. destruct S as [-> D]. intros a d I. rewrite look_map in I.
  destruct (mem a c) eqn:M; [|destruct I]. apply mem_In in M. unfold val in I.
  destruct (J (members u s F x a)) as [| |j] eqn:E; [destruct I | destruct I | destruct I as [<-|[]]].
  destruct (J_lub _ _ (members_OK u s F x a (ch_ok _ _ _ _ _ C)) E) as (_ & Least & _).
  destruct (members u s F x a) as [|m0 rest] eqn:Mx; [discriminate|].
  assert (U : forall m, In m (m0 :: rest) -> exists e, In e (look t a) /\ LE m e).
  { intros m Im. rewrite <- Mx in Im. destruct (members_below u s F x t a m B Im) as (m' & Im' & L).
    destruct (T a m' M Im') as (e & Ie & L'). exists e. split; auto. eapply LE_trans; eauto. }
  destruct (U m0 (or_introl eq_refl)) as (e & Ie & _).
  assert (One1 : forall e', In e' (look t a) -> e' = e).
  { intros e' Ie'. apply (look_one t a); auto. }
  exists e. split; auto. apply Least. intros m Im.
  destruct (U m Im) as (e' & Ie' & L). rewrite (One1 _ Ie') in L. exact L.
Qed.

Lemma sol_iter_no_rej u s F c t : solution u s F c t ->
  forall n x, chain u s F c x -> below x t -> sol_iter n u s F c x <> Rej.
Proof.
  intros T. induction n as [|n IH]; intros x C B; simpl; [congruence|].
  assert (U : forall a, In a c -> members u s F x a <> [] -> exists e, upper (members u s F x a) e).
  { intros a M N.
    assert (H : forall m, In m (members u s F x a) -> exists e, In e (look t a) /\ LE m e).
    { intros m Im. destruct (members_below u s F x t a m B Im) as (m' & Im' & L).
      destruct (T a m' M Im') as (e & Ie & L'). exists e. split; auto. eapply LE_trans; eauto. }
    destruct (members u s F x a) as [|m0 rest] eqn:Mx; [congruence|].
    destruct (H m0 (or_introl eq_refl)) as (e & Ie & _). exists e. intros m Im.
    destruct (H m Im) as (e' & Ie' & L). rewrite (look_one t a e e' Ie Ie') in L. exact L. }
  assert (D : Forall (defined_at u s F x) c).
  { apply Forall_forall. intros a M Q.
    destruct (members u s F x a) as [|m0 rest] eqn:Mx; [discriminate Q|].
    destruct (U a M) as (e & Ue); [congruence|]. rewrite Mx in *.
    destruct (J_defined (m0 :: rest) e) as (j & E); [congruence|auto|congruence]. }
  rewrite (sol_step_total _ _ _ _ _ D). destruct (sigma_eqb x _); [congruence|].
  apply IH. { eapply chain_step; eauto. apply sol_step_total; auto. }
  intros a d I. rewrite look_map in I. destruct (mem a c) eqn:M; [|destruct I]. apply mem_In in M.
  unfold val in I. destruct (J (members u s F x a)) as [| |j] eqn:E; [destruct I | destruct I | destruct I as [<-|[]]].
  destruct (J_lub _ _ (members_OK u s F x a (ch_ok _ _ _ _ _ C)) E) as (_ & Least & _).
  assert (N : members u s F x a <> []) by (intros Q; rewrite Q in E; discriminate).
  destruct (members u s F x a) as [|m0 rest] eqn:Mx; [congruence|].
  assert (H : forall m, In m (m0 :: rest) -> exists e, In e (look t a) /\ LE m e).
  { intros m Im. rewrite <- Mx in Im. destruct (members_below u s F x t a m B Im) as (m' & Im' & L).
    destruct (T a m' M Im') as (e & Ie & L'). exists e. split; auto. eapply LE_trans; eauto. }
  destruct (H m0 (or_introl eq_refl)) as (e & Ie & _). exists e. split; auto. apply Least.
  intros m Im. destruct (H m Im) as (e' & Ie' & L). rewrite (look_one t a e e' Ie Ie') in L. exact L.
Qed.

(* M.3.5.2: where there is a solution, sol exists and is the least by decay *)
Theorem sol_least u s t : solution u s (flows u s) (taken u s (flows u s)) t ->
  exists r, sol u s = Done r /\ below r t.
Proof.
  intros T. assert (B : below (bot (taken u s (flows u s))) t).
  { intros a d I. rewrite bot_look in I. destruct I. }
  destruct (sol u s) as [r| |] eqn:E.
  - exists r. split; auto. unfold sol in E.
    eapply sol_iter_least in E; eauto using chain_bot.
  - exfalso. unfold sol in E. eapply sol_iter_no_rej in E; eauto using chain_bot.
  - exfalso. eapply sol_terminates; eauto.
Qed.
