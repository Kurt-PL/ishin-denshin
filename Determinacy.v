(* M.3.7.11: the solution does not depend on the order (or repetition) of the relations, the
   requirements, the implantations or the items. *)
From M3 Require Export Theorems.

Definition seteq {A} (l m : list A) : Prop := forall x, In x l <-> In x m.
(* two units that list the same things, in any order *)
Record equiv (u v : unit_) : Prop := {
  eq_nn : nn u = nn v;
  eq_kids : kids u = kids v;
  eq_text : seteq (text u) (text v);
  eq_reqs : seteq (reqs u) (reqs v);
  eq_impls : seteq (impls u) (impls v);
  eq_items : seteq (items u) (items v);
  eq_binds : binds u = binds v;
  eq_bad : ubad u = ubad v
}.

Lemma seteq_sym {A} (l m : list A) : seteq l m -> seteq m l.
Proof. intros H x. symmetry. apply H. Qed.
Lemma equiv_sym u v : equiv u v -> equiv v u.
Proof. intros []. split; auto using seteq_sym. Qed.

Lemma seteq_existsb {A} (p : A -> bool) l m : seteq l m -> existsb p l = existsb p m.
Proof.
  intros H. apply eq_true_iff_eq. rewrite !existsb_exists. split; intros (x & I & P); exists x; split; auto; apply H; auto.
Qed.
Lemma seteq_forallb {A} (p : A -> bool) l m : seteq l m -> forallb p l = forallb p m.
Proof. intros H. apply eq_true_iff_eq. rewrite !forallb_forall. split; intros F x I; apply F, H, I. Qed.
Lemma seteq_map {A B} (f : A -> B) l m : seteq l m -> seteq (map f l) (map f m).
Proof. intros H y. rewrite !in_map_iff. split; intros (x & E & I); exists x; split; auto; apply H; auto. Qed.
Lemma seteq_filter {A} (p : A -> bool) l m : seteq l m -> seteq (filter p l) (filter p m).
Proof. intros H x. rewrite !filter_In, (H x). reflexivity. Qed.
Lemma seteq_flat_map {A B} (f g : A -> list B) l m : seteq l m -> (forall x, seteq (f x) (g x)) ->
  seteq (flat_map f l) (flat_map g m).
Proof.
  intros H F y. rewrite !in_flat_map. split; intros (x & I & Q); exists x; (split; [apply H; auto | apply F; auto]).
Qed.
Lemma seteq_app {A} (a b c d : list A) : seteq a c -> seteq b d -> seteq (a ++ b) (c ++ d).
Proof. intros H K x. rewrite !in_app_iff, (H x), (K x). reflexivity. Qed.
Lemma seteq_refl {A} (l : list A) : seteq l l.
Proof. intro; reflexivity. Qed.

(* apply_all depends only on which conclusions there are *)
Lemma apply_all_set u us vs s : wf u s -> seteq us vs -> Forall (fits u) us ->
  apply_all us s = apply_all vs s.
Proof.
  intros W E F.
  assert (Fv : Forall (fits u) vs).
  { rewrite Forall_forall in *. intros x I. apply F, E, I. }
  assert (G : forall a b t, seteq a b -> Forall (fits u) b -> apply_all a s = Some t ->
                            exists t', apply_all b s = Some t' /\ wf u t' /\ le_st t' t).
  { intros a b t Q Fb A. destruct (apply_all_ok _ _ _ _ W A) as (Wt & L & H).
    assert (Hb : Forall (holds t) b).
    { rewrite Forall_forall in *. intros x I. apply H, Q, I. }
    destruct (apply_all_min u b s t W Wt L Hb Fb) as (t' & B & L'). exists t'. split; auto. split; auto.
    apply (apply_all_ok _ _ _ _ W B). }
  destruct (apply_all us s) as [t|] eqn:A.
  - destruct (G us vs t E Fv A) as (t' & B & W' & L'). rewrite B.
    destruct (G vs us t' (seteq_sym _ _ E) F B) as (t'' & C & W'' & L'').
    assert (t'' = t) by congruence. subst t''. f_equal. apply (antisym u); auto.
  - destruct (apply_all vs s) as [t|] eqn:B; auto.
    destruct (G vs us t (seteq_sym _ _ E) F B) as (t' & C & _). congruence.
Qed.

Lemma iter_ext u f g : good u f -> (forall s, wf u s -> f s = g s) ->
  forall n s, wf u s -> iter n f s = iter n g s.
Proof.
  intros G E n. induction n as [|n IH]; intros s W; auto. simpl. rewrite <- (E s W).
  destruct (G s W) as [_ H]. destruct (f s) as [t| |]; auto. simpl.
  destruct (state_eqb s t); auto. apply IH. apply H; auto.
Qed.

Section Eq.
Variables u v : unit_.
Hypothesis E : equiv u v.

Lemma nq_eq : nq u = nq v.
Proof.
  assert (M : forall l m, seteq l m -> list_max l <= list_max m).
  { intros l m H. apply list_max_le, Forall_forall. intros x I.
    assert (F : Forall (fun k => k <= list_max m) m) by (apply list_max_le; auto).
    rewrite Forall_forall in F. apply F, H, I. }
  unfold nq. f_equal. pose proof (seteq_map rid _ _ (eq_reqs _ _ E)) as Q.
  pose proof (M _ _ Q). pose proof (M _ _ (seteq_sym _ _ Q)). lia.
Qed.
Lemma fuel_eq : fuel u = fuel v.
Proof. unfold fuel. rewrite (eq_nn _ _ E), nq_eq. auto. Qed.
Lemma wf_eq s : wf u s -> wf v s.
Proof. intros []. split; rewrite <- ?(eq_nn _ _ E), <- ?nq_eq; auto. Qed.
Lemma litn_eq s a : litn u s a = litn v s a.
Proof. apply seteq_existsb, E. Qed.
Lemma consistent_eq s : consistent u s = consistent v s.
Proof. apply seteq_forallb, E. Qed.
Lemma children_eq s a i : children u s a i = children v s a i.
Proof. unfold children. rewrite (eq_kids _ _ E). reflexivity. Qed.
Lemma tr_c s a i y : In y (children v s (id a) i) <-> In y (map id (children u s a i)).
Proof. unfold id at 1. rewrite map_id, children_eq. tauto. Qed.
Lemma is_on_eq s n a h : is_on n v s a h = is_on n u s a h.
Proof.
  apply (is_on_tr u v s s id); auto using tr_c.
  - symmetry. apply (eq_nn _ _ E).
  - intros i. symmetry. apply (eq_impls _ _ E).
Qed.
Lemma off_eq s n a h : off n v s a h = off n u s a h.
Proof.
  apply (off_tr u v s s id); auto using tr_c.
  - symmetry. apply (eq_nn _ _ E).
  - intros i. symmetry. apply (eq_impls _ _ E).
Qed.
Lemma forallb_ext {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intros F. induction l as [|x r IH]; simpl; auto. rewrite F, IH. reflexivity. Qed.
Lemma atom_eq s lit c : atom u s lit c = atom v s lit c.
Proof.
  destruct c as [a p]. unfold atom. rewrite litn_eq. destruct p; try reflexivity.
  rewrite <- (eq_nn _ _ E), is_on_eq, off_eq. reflexivity.
Qed.
Lemma says_eq s b : says u s b = says v s b.
Proof. unfold says. f_equal. apply map_ext. intros c. apply atom_eq. Qed.
Lemma eval_eq s t : eval u s t = eval v s t.
Proof.
  induction t as [l| |lit c y IHy n IHn|bl]; try reflexivity; cbn [eval].
  - rewrite (map_ext (atom u s lit) (atom v s lit) (atom_eq s lit)), IHy, IHn. reflexivity.
  - assert (D : forall b, decided u s b = decided v s b) by (intros; unfold decided; rewrite says_eq; reflexivity).
    assert (A : forall b, agrees u s b = agrees v s b) by (intros; unfold agrees; rewrite says_eq; reflexivity).
    rewrite (forallb_ext _ _ _ D), (filter_ext _ _ A). reflexivity.
Qed.
Lemma added_eq s q : added u s q = added v s q.
Proof. unfold added. rewrite eval_eq. reflexivity. Qed.
Lemma rels_eq s : seteq (rels u s) (rels v s).
Proof.
  apply seteq_app; [apply E|]. apply seteq_flat_map; [apply E|]. intros q. rewrite added_eq. apply seteq_refl.
Qed.
Lemma kid_eq a i : kid u a i = kid v a i.
Proof. unfold kid. rewrite (eq_kids _ _ E). reflexivity. Qed.
Lemma ckid_eq s a i : ckid u s a i = ckid v s a i.
Proof. unfold ckid. rewrite (eq_kids _ _ E). reflexivity. Qed.
Lemma rule_eq s r : rule u s r = rule v s r.
Proof.
  destruct r; simpl; auto.
  - rewrite !litn_eq. unfold refrule. rewrite !kid_eq. destruct (kid v a 0) as [a0|]; [|reflexivity].
    rewrite (kid_eq a0). reflexivity.
  - rewrite litn_eq. reflexivity.
Qed.
Lemma enabled_eq s : seteq (enabled u s) (enabled v s).
Proof.
  unfold enabled. apply seteq_app; [|apply seteq_app].
  - apply seteq_flat_map; [apply rels_eq|]. intros r. rewrite rule_eq. apply seteq_refl.
  - unfold cong. rewrite (eq_kids _ _ E). apply seteq_flat_map; [apply seteq_refl|]. intros x.
    rewrite ckid_eq. apply seteq_refl.
  - apply seteq_flat_map; [apply E|]. intros q. unfold fire. rewrite eval_eq. apply seteq_refl.
Qed.
Lemma bare_eq s : seteq (bare_upds u s) (bare_upds v s).
Proof.
  unfold bare_upds. apply seteq_flat_map; [apply rels_eq|]. intros r. destruct r; try apply seteq_refl.
  assert (B : is_br u s a = is_br v s a) by apply seteq_existsb, rels_eq.
  assert (W : in_written u s b = in_written v s b) by apply seteq_existsb, rels_eq.
  rewrite !kid_eq, B, W. apply seteq_refl.
Qed.
Lemma step_with_eq us vs s : wf u s -> seteq us vs -> Forall (fits u) us -> step_with u us s = step_with v vs s.
Proof.
  intros W S F. unfold step_with. rewrite (apply_all_set u us vs s W S F).
  destruct (apply_all vs s); auto. rewrite consistent_eq. reflexivity.
Qed.
Lemma pos_eq s : wf u s -> pos u s = pos v s.
Proof. intros W. apply step_with_eq; auto using enabled_eq, enabled_fits. Qed.
Lemma bare_step_eq s : wf u s -> bare u s = bare v s.
Proof. intros W. apply step_with_eq; auto using bare_eq, bare_fits. Qed.
Lemma posfix_eq s : wf u s -> posfix u s = posfix v s.
Proof.
  intros W. unfold posfix. rewrite <- fuel_eq. apply (iter_ext u); auto using good_pos. apply pos_eq.
Qed.
Lemma cl_eq s : wf u s -> cl u s = cl v s.
Proof.
  intros W. unfold cl. rewrite <- fuel_eq. apply (iter_ext u); auto using good_clstep.
  intros x Wx. rewrite (posfix_eq x Wx). destruct (posfix v x) as [y| |] eqn:P; auto. simpl.
  apply bare_step_eq. destruct (good_posfix u x Wx) as [_ G]. apply G. rewrite (posfix_eq x Wx). exact P.
Qed.
Lemma then_cl_eq us vs s : wf u s -> seteq us vs -> Forall (fits u) us -> then_cl u us s = then_cl v vs s.
Proof.
  intros W S F. unfold then_cl. rewrite <- (step_with_eq us vs s W S F).
  destruct (step_with u us s) as [x| |] eqn:Q; auto. simpl. apply cl_eq.
  destruct (good_step_with u (fun _ => us) s W) as [_ G]. apply G, Q.
Qed.

(* ---- item 2 *)
Lemma flows_eq s : seteq (flows u s) (flows v s).
Proof. unfold flows. apply seteq_flat_map; [apply rels_eq|]. intros r. apply seteq_refl. Qed.
Lemma sources_eq F G a : seteq F G -> seteq (sources F a) (sources G a).
Proof. intros H. unfold sources. apply seteq_map, seteq_filter, H. Qed.
Lemma reps_eq s : reps u s = reps v s.
Proof. unfold reps, nodes. rewrite (eq_nn _ _ E). reflexivity. Qed.
Lemma cnd_eq s F G : seteq F G -> cnd u s F = cnd v s G.
Proof.
  intros H. unfold cnd. rewrite reps_eq.
  assert (ST : forall c, cnd_step u s F c = cnd_step v s G c).
  { intros c. unfold cnd_step. rewrite reps_eq. apply filter_ext. intros a. rewrite litn_eq.
    rewrite (seteq_existsb _ _ _ (sources_eq F G a H)). reflexivity. }
  induction (S (length (reps v s))); simpl; auto. rewrite IHn. apply ST.
Qed.
Lemma waited_eq s : seteq (waited u s) (waited v s).
Proof. unfold waited. apply seteq_map, seteq_filter, E. Qed.
Lemma wt_eq s F G c : seteq F G -> wt u s F c = wt v s G c.
Proof.
  intros H. unfold wt. rewrite reps_eq.
  assert (ST : forall w, wt_step u s F c w = wt_step v s G c w).
  { intros w. unfold wt_step. apply filter_ext. intros b.
    assert (M : mem b (waited u s) = mem b (waited v s))
      by (apply eq_true_iff_eq; rewrite !mem_In; apply waited_eq).
    rewrite M, (seteq_existsb _ _ _ H). reflexivity. }
  induction (S (length (reps v s))); simpl; auto. rewrite IHn. apply ST.
Qed.
Lemma taken_eq s F G : seteq F G -> taken u s F = taken v s G.
Proof.
  intros H. unfold taken. rewrite (cnd_eq s F G H), (wt_eq s F G (cnd v s G) H).
  assert (Q : filter (fun a => forallb (det s) (sources F a)) (cnd v s G) =
              filter (fun a => forallb (det s) (sources G a)) (cnd v s G)).
  { apply filter_ext. intros a. apply seteq_forallb, sources_eq, H. }
  rewrite Q. reflexivity.
Qed.
Lemma status_eq s o : status u s o = status v s o.
Proof.
  unfold status. destruct o as [r|]; auto. destruct (formT s r) as [[]|]; auto.
  rewrite ckid_eq, (eq_nn _ _ E). reflexivity.
Qed.
Lemma descof_eq s b : descof u s b = descof v s b.
Proof. unfold descof. rewrite ckid_eq, status_eq. reflexivity. Qed.
Lemma members_eq s F G x a : seteq F G -> seteq (members u s F x a) (members v s G x a).
Proof.
  intros H. unfold members. apply seteq_flat_map; [apply sources_eq, H|]. intros b. rewrite descof_eq.
  apply seteq_refl.
Qed.
Lemma sol_step_eq s F G x c : seteq F G -> OKs x -> sol_step u s F x c = sol_step v s G x c.
Proof.
  intros H O. induction c as [|a r IH]; simpl; auto. rewrite IH.
  rewrite (J_set (members u s F x a) (members v s G x a)); [reflexivity | apply members_OK; exact O | apply members_eq; exact H].
Qed.
Lemma sol_iter_eq s F G c : seteq F G -> forall n x, chain u s F c x ->
  sol_iter n u s F c x = sol_iter n v s G c x.
Proof.
  intros H n. induction n as [|n IH]; intros x C; auto. simpl.
  rewrite <- (sol_step_eq s F G x c H (ch_ok _ _ _ _ _ C)).
  destruct (sol_step u s F x c) as [y|] eqn:S; auto. destruct (sigma_eqb x y); auto.
  apply IH. eapply chain_step; eauto.
Qed.
Lemma sol_eq s : sol u s = sol v s.
Proof.
  unfold sol. rewrite <- (taken_eq s _ _ (flows_eq s)). apply sol_iter_eq; [apply flows_eq | apply chain_bot].
Qed.
Lemma sol_upds_eq s x : sol_upds u s x = sol_upds v s x.
Proof.
  unfold sol_upds. apply flat_map_ext. intros [a [d|]]; auto. simpl. destruct (dr d); auto.
  rewrite kid_eq, ckid_eq. reflexivity.
Qed.
Lemma sol_upds_fits s x : Forall (fits u) (sol_upds u s x).
Proof.
  apply Forall_forall. intros y I. unfold sol_upds in I. apply in_flat_map in I. destruct I as ([a [d|]] & _ & I);
    [|destruct I]. simpl in I. destruct I as [<-|I]; [exact Logic.I|].
  destruct (dr d); try destruct I. destruct (kid u a 0); [destruct I as [<-|[]]; exact Logic.I|].
  destruct (ckid u s a 0); destruct I as [<-|[]]; exact Logic.I.
Qed.
Lemma I2_eq s : wf u s -> I2 u s = I2 v s.
Proof.
  intros W. unfold I2. rewrite <- sol_eq. destruct (sol u s) as [x| |]; auto. simpl.
  apply then_cl_eq; auto using sol_upds_fits. rewrite sol_upds_eq. apply seteq_refl.
Qed.

(* ---- items 3 to 6 *)
Lemma I3_eq s : wf u s -> I3 u s = I3 v s.
Proof.
  intros W. apply then_cl_eq; auto.
  - unfold I3_upds. apply seteq_flat_map; [apply rels_eq|]. intros r. apply seteq_refl.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (r & _ & I).
    destruct r; try destruct I. destruct (_ || _); [destruct I as [<-|[]]; exact Logic.I | destruct I].
Qed.
Lemma I4_eq s : wf u s -> I4 u s = I4 v s.
Proof.
  intros W. apply then_cl_eq; auto.
  - unfold I4_upds. apply seteq_flat_map; [apply E|]. intros q. apply seteq_refl.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (q & Q & I).
    destruct (nocase q); [|destruct I]. destruct (_ && _); [destruct I as [<-|[]] | destruct I].
    simpl. unfold nq. apply le_n_S.
    assert (F : Forall (fun k => k <= list_max (map rid (reqs u))) (map rid (reqs u))) by (apply list_max_le; auto).
    rewrite Forall_forall in F. apply F, in_map, Q.
Qed.
Lemma defaults_eq s a : seteq (defaults u s a) (defaults v s a).
Proof. unfold defaults. apply seteq_flat_map; [apply rels_eq|]. intros r. apply seteq_refl. Qed.
Lemma nonempty_eq {A} (l m : list A) : seteq l m -> nonempty l = nonempty m.
Proof.
  intros H. destruct l as [|x l], m as [|y m]; auto.
  - destruct (proj2 (H y) (or_introl eq_refl)).
  - destruct (proj1 (H x) (or_introl eq_refl)).
Qed.
Lemma mem_set a l m : seteq l m -> mem a l = mem a m.
Proof. apply seteq_existsb. Qed.
(* the form that the defaults of a class give, or a rejection where two compete *)
Definition pick (a : nat) (d : list base) : list upd :=
  match d with t :: r => if forallb (base_eqb t) r then [UForm a (FB t)] else [UBad] | [] => [] end.
Lemma pick_eq a d e : seteq d e -> pick a d = pick a e.
Proof.
  intros H.
  assert (S : forall t r, forallb (base_eqb t) r = true <-> (forall x, In x (t :: r) -> x = t)).
  { intros t r. rewrite forallb_forall. split.
    - intros F x [->|I]; auto. symmetry. apply base_eqb_eq, F, I.
    - intros F x I. apply base_eqb_eq. symmetry. apply F. right; auto. }
  destruct d as [|t r], e as [|t' r']; auto.
  - destruct (proj2 (H t') (or_introl eq_refl)).
  - destruct (proj1 (H t) (or_introl eq_refl)).
  - unfold pick. destruct (forallb (base_eqb t) r) eqn:A.
    + pose proof (proj1 (S t r) A) as A1. assert (t' = t) by (apply A1, H; left; auto). subst t'.
      assert (B : forallb (base_eqb t) r' = true). { apply S. intros x I. apply A1, H, I. }
      rewrite B. reflexivity.
    + destruct (forallb (base_eqb t') r') eqn:B; auto. pose proof (proj1 (S t' r') B) as B1.
      assert (t = t') by (apply B1, H; left; auto). subst t'.
      assert (forallb (base_eqb t) r = true). { apply S. intros x I. apply B1, H, I. }
      congruence.
Qed.
Lemma litbad_eq s a g : litbad v s a g = litbad u s a g.
Proof. symmetry. apply seteq_existsb, E. Qed.
Lemma IW_eq s : wf u s -> IW u s = IW v s.
Proof.
  intros W. apply then_cl_eq; auto.
  - unfold IW_upds. apply seteq_flat_map; [apply E|]. intros q.
    rewrite (IW_of_reads u v s (fun lit c => eq_sym (atom_eq s lit c)) (litbad_eq s)). apply seteq_refl.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (q & _ & I). unfold IW_of in I.
    destruct (unfired s q); [|destruct I]. destruct (offering u s q) as [|b r]; [destruct I|].
    destruct (forallb _ r); [|destruct I]. unfold make_one in I. apply in_app_or in I.
    destruct I as [I|I]; apply in_map_iff in I; destruct I as (y & <- & _); exact Logic.I.
Qed.
Lemma contested_eq s : seteq (contested u s) (contested v s).
Proof.
  unfold contested. apply seteq_flat_map; [apply E|]. intros q.
  rewrite (contested_reads u v s (fun lit c => eq_sym (atom_eq s lit c)) (litbad_eq s)). apply seteq_refl.
Qed.
Lemma inside_eq s : inside u s = inside v s.
Proof.
  unfold inside. rewrite <- reps_eq.
  assert (ST : forall w, in_step u s w = in_step v s w).
  { intros w. unfold in_step. rewrite <- reps_eq, <- (eq_kids _ _ E). reflexivity. }
  assert (SP : forall n w, spread n u s w = spread n v s w).
  { induction n as [|n IH]; intros [|a w]; simpl; auto. rewrite ST, IH. reflexivity. }
  rewrite SP. f_equal. apply filter_ext. intros x. f_equal.
  - apply eq_true_iff_eq; rewrite !mem_In; apply seteq_map, E.
  - apply eq_true_iff_eq; rewrite !mem_In; apply seteq_map, contested_eq.
Qed.
Lemma I5_eq s : wf u s -> I5 u s = I5 v s.
Proof.
  intros W. apply then_cl_eq; auto.
  - unfold I5_upds. rewrite <- reps_eq.
    assert (ND : forall a, nonempty (defaults u s a) = nonempty (defaults v s a)).
    { intros a. apply nonempty_eq, defaults_eq. }
    assert (OD : forall a, seteq (strong (defaults u s a)) (strong (defaults v s a))).
    { intros a. apply seteq_flat_map; [apply defaults_eq|]. intros x. apply seteq_refl. }
    assert (GD : forall a, seteq (given u s a) (given v s a)).
    { intros a. unfold given. pose proof (OD a) as O. pose proof (nonempty_eq _ _ O) as N.
      destruct (strong (defaults u s a)) as [|x l], (strong (defaults v s a)) as [|y m]; try discriminate; auto.
      rewrite (ND a). apply seteq_refl. }
    rewrite <- (inside_eq s).
    rewrite <- (filter_ext (fun a => negb (det s a) && nonempty (defaults u s a) && negb (mem a (inside u s)))
                          (fun a => negb (det s a) && nonempty (defaults v s a) && negb (mem a (inside u s))))
      by (intro; rewrite ND; auto).
    set (H := filter _ (reps u s)).
    set (wu := map _ (filter (unfired s) (reqs u))). set (wv := map _ (filter (unfired s) (reqs v))).
    assert (WE : seteq wu wv) by (apply seteq_map, seteq_filter, E).
    rewrite <- (filter_ext (fun a => mem a wu) (fun a => mem a wv)) by (intro; apply mem_set; auto).
    set (P := filter _ H).
    set (P' := if nonempty P then P else H).
    rewrite <- (filter_ext (fun a => nonempty (strong (defaults u s a)))
                          (fun a => nonempty (strong (defaults v s a))))
      by (intro; apply nonempty_eq, OD).
    apply seteq_flat_map; [apply seteq_refl|]. intros a.
    change (seteq (pick a (given u s a)) (pick a (given v s a))).
    rewrite (pick_eq a _ (given v s a)); [apply seteq_refl|apply GD].
  - apply Forall_forall. intros x I. unfold I5_upds in I. apply in_flat_map in I. destruct I as (a & _ & I).
    destruct (given u s a) as [|t r]; [destruct I|].
    destruct (forallb _ r); destruct I as [<-|[]]; exact Logic.I.
Qed.
Lemma I6_eq s : wf u s -> I6 u s = I6 v s.
Proof.
  intros W. apply then_cl_eq; auto.
  - unfold I6_upds. apply seteq_flat_map; [apply rels_eq|]. intros r. apply seteq_refl.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (r & _ & I).
    destruct r; try destruct I. destruct (det s a); [destruct I | destruct I as [<-|[]]; exact Logic.I].
Qed.
Lemma next_eq s : wf u s -> next u s = next v s.
Proof. intros W. unfold next, orelse. rewrite I2_eq, I3_eq, I4_eq, IW_eq, I5_eq, I6_eq by auto. reflexivity. Qed.

Lemma solve_eq : solve u = solve v.
Proof.
  unfold solve. rewrite <- (eq_bad _ _ E). destruct (ubad u); auto.
  assert (S : start v = start u) by (unfold start; rewrite <- (eq_nn _ _ E), <- nq_eq; auto).
  rewrite S, <- (cl_eq (start u) (wf_start u)).
  destruct (cl u (start u)) as [s| |] eqn:C; auto. simpl. rewrite <- fuel_eq.
  apply (iter_ext u); auto using good_next. apply next_eq.
  destruct (good_cl u _ (wf_start u)) as [_ G]. apply G, C.
Qed.

(* ---- the constraints and the types read off *)
Lemma ground_eq s : forall d a, ground d u s a = ground d v s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. destruct (formT s a) as [f|]; auto.
  induction (seq 0 (arity f)) as [|i l IHl]; simpl; auto. rewrite IHl, ckid_eq. destruct (ckid v s a i); auto.
  rewrite IH. reflexivity.
Qed.
Lemma same_ty_eq s : forall d a b, same_ty d u s a b = same_ty d v s a b.
Proof.
  induction d as [|d IH]; intros a b; auto. simpl. f_equal. destruct (formT s a) as [f|]; auto.
  destruct (formT s b) as [g|]; auto. f_equal.
  induction (seq 0 (arity f)) as [|i l IHl]; simpl; auto. rewrite IHl, !ckid_eq.
  destruct (ckid v s a i), (ckid v s b i); auto. rewrite IH. reflexivity.
Qed.
Lemma implements_eq s a p : implements u s a p = implements v s a p.
Proof. symmetry. apply (implements_tr u v s s id); auto using tr_c; try (symmetry; apply E). Qed.
Lemma assignable_eq s a b : assignable u s a b = assignable v s a b.
Proof.
  unfold assignable. rewrite !ckid_eq, !(eq_nn _ _ E). destruct (same s a b); auto. cbn [orb].
  destruct (formT s a) as [[]|]; auto. destruct (formT s b) as [[]|]; auto.
  destruct (ckid v s a 0) as [a0|]; auto. destruct (ckid v s b 0) as [b0|]; auto. f_equal.
  rewrite !same_ty_eq, ckid_eq. destruct k0, k; auto.
  - destruct (formT s a0); auto. destruct (formT s b0) as [[]|]; auto. rewrite implements_eq. reflexivity.
  - destruct (formT s a0) as [[]|]; auto. destruct (ckid v s a0 0); auto. apply same_ty_eq.
Qed.
Lemma noparam_eq s : forall d a, noparam d u s a = noparam d v s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. destruct (formT s a) as [f|]; auto. destruct f; auto;
    induction (seq 0 _) as [|i l IHl]; simpl; auto; rewrite IHl, ckid_eq; destruct (ckid v s a i); auto;
    rewrite IH; reflexivity.
Qed.
Lemma sized_eq s a : sized u s a = sized v s a.
Proof. unfold sized. destruct (formT s a) as [[]|]; auto. rewrite ckid_eq. reflexivity. Qed.
Lemma check_eq s : check u s = check v s.
Proof.
  unfold check. f_equal; [f_equal|].
  - apply seteq_forallb, E.
  - rewrite (seteq_forallb (check_rel u s) _ _ (rels_eq s)). apply eq_true_iff_eq. rewrite !forallb_forall.
    assert (R : forall r, check_rel u s r = check_rel v s r).
    { intros r. destruct r; try reflexivity; unfold check_rel.
      - apply assignable_eq.
      - rewrite (eq_nn _ _ E); apply ground_eq.
      - destruct c; try reflexivity.
        + destruct (formT s a) as [f|]; auto. destruct f; auto; apply implements_eq.
        + apply implements_eq.
        + apply sized_eq. }
    split; intros F r Q; specialize (F r Q); rewrite ?R in *; auto.
  - rewrite (seteq_forallb _ _ _ (eq_items _ _ E)), (eq_nn _ _ E).
    apply eq_true_iff_eq. rewrite !forallb_forall.
    split; intros F a Q; specialize (F a Q); rewrite noparam_eq in *; assumption.
Qed.
Lemma typ_eq s : forall d a, typ d u s a = typ d v s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. destruct (formT s a) as [f|]; auto. f_equal.
  apply map_ext. intros i. rewrite ckid_eq. destruct (ckid v s a i); auto.
Qed.
End Eq.

Theorem determinacy u v : equiv u v -> infer u = infer v /\ types u = types v.
Proof.
  intros E. assert (I : infer u = infer v).
  { unfold infer. rewrite (solve_eq u v E). destruct (solve v) as [s| |]; auto. simpl.
    rewrite (check_eq u v E). reflexivity. }
  split; auto. unfold types. rewrite I. destruct (infer v) as [s| |]; auto. simpl. f_equal.
  rewrite (eq_binds _ _ E). apply map_ext. intros p. rewrite (eq_nn _ _ E). apply f_equal. exact (typ_eq u v E s (S (nn v)) (snd p)).
Qed.

(* M.3.7, uniqueness for a reader: a binding has at most one type, whatever order the text is read in *)
Corollary uniqueness u v l m x a b : equiv u v -> types u = Done l -> types v = Done m ->
  NoDup (map fst l) -> In (x, a) l -> In (x, b) m -> a = b.
Proof.
  intros E A B N I J0. destruct (determinacy u v E) as [_ T]. rewrite A, B in T. inversion T; subst m.
  clear A B T. induction l as [|[y c] l IH]; [destruct I|]. simpl in N. inversion N; subst.
  destruct I as [I|I], J0 as [J0|J0]; try (inversion I; subst); try (inversion J0; subst); auto.
  - exfalso. apply H1. change x with (fst (x, b)). apply in_map; auto.
  - exfalso. apply H1. change x with (fst (x, a)). apply in_map; auto.
Qed.
