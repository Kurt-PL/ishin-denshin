(* Closure (M.3.4) and termination. *)
From Stdlib Require Import Relations.Relation_Operators.
From M3 Require Export Order.

(* ------------------------------------------------------------------ premises only grow *)
Lemma same_mono s t a b : le_st s t -> same s a b = true -> same t a b = true.
Proof. intros L H. unfold same in *. apply Nat.eqb_eq in H. apply Nat.eqb_eq. apply (le_same _ _ L); auto. Qed.

Lemma litn_mono u s t a : le_st s t -> litn u s a = true -> litn u t a = true.
Proof.
  intros L H. unfold litn in *. apply existsb_exists in H. destruct H as (r & I & H).
  apply existsb_exists. exists r. split; auto. destruct r; auto. eapply same_mono; eauto.
Qed.

Lemma consistent_down u s t : le_st s t -> consistent u t = true -> consistent u s = true.
Proof.
  intros L H. unfold consistent in *. rewrite forallb_forall in *. intros r I.
  specialize (H r I). destruct r; auto. destruct (formT s a) eqn:F; auto.
  rewrite (le_form _ _ L _ _ F) in H. exact H.
Qed.

Lemma lit_form u s a f : consistent u s = true -> litn u s a = true -> formT s a = Some f ->
  numok false f = true \/ numok true f = true.
Proof.
  intros C L F. unfold litn in L. apply existsb_exists in L. destruct L as (r & I & H).
  destruct r; try discriminate. unfold consistent in C. rewrite forallb_forall in C.
  specialize (C _ I). cbv beta iota in C. unfold same in H. apply Nat.eqb_eq in H.
  unfold formT in *. rewrite <- H, F in C. destruct flt; auto.
Qed.

(* the components of one class are one class: what a closed state is of *)
Definition congruent (u : unit_) (t : state) : Prop :=
  forall e e', In e (kids u) -> In e' (kids u) -> rep t (fst (fst e)) = rep t (fst (fst e')) ->
    snd (fst e) = snd (fst e') -> rep t (snd e) = rep t (snd e').
Definition settled (u : unit_) (t : state) : Prop := consistent u t = true /\ congruent u t.

Lemma children_cong u t a a2 i x y : congruent u t -> rep t a = rep t a2 ->
  In x (children u t a i) -> In y (children u t a2 i) -> rep t x = rep t y.
Proof.
  intros C E Ix Iy. unfold children in *. apply in_map_iff in Ix, Iy.
  destruct Ix as (e & <- & Ie), Iy as (e2 & <- & Ie2). apply filter_In in Ie, Ie2.
  destruct Ie as [I P], Ie2 as [I2 P2]. apply andb_true_iff in P, P2. destruct P as [P Q], P2 as [P2 Q2].
  apply Nat.eqb_eq in P, Q, P2, Q2. apply C; auto; congruence.
Qed.
Lemma nodes_cong u t : congruent u t -> forall l a a2 x y, rep t a = rep t a2 ->
  In x (nodes_at u t a l) -> In y (nodes_at u t a2 l) -> rep t x = rep t y.
Proof.
  intros C. induction l as [|i r IH]; intros a a2 x y E Ix Iy.
  - simpl in Ix, Iy. destruct Ix as [<-|[]], Iy as [<-|[]]. exact E.
  - cbn [nodes_at] in Ix, Iy. apply in_flat_map in Ix, Iy.
    destruct Ix as (c & Ic & Ix), Iy as (c2 & Ic2 & Iy). apply (IH c c2); auto.
    eapply children_cong; eauto.
Qed.
(* in such a state one type is not two *)
Lemma eqv_not_apart u t : congruent u t -> forall m n a b a2 b2, eqv n u t a b = true ->
  rep t a = rep t a2 -> rep t b = rep t b2 -> apart m u t a2 b2 = false.
Proof.
  intros C. induction m as [|m IH]; intros n a b a2 b2 H A B; auto. cbn [apart].
  destruct (formT t a2) as [g|] eqn:G; auto. destruct (formT t b2) as [h|] eqn:K; auto.
  rewrite <- (formT_rep _ _ _ A) in G. rewrite <- (formT_rep _ _ _ B) in K.
  assert (X : forall i x y, In x (children u t a2 i) -> In y (children u t b2 i) -> rep t x = rep t y ->
                apart m u t x y = false).
  { intros i x y Ix Iy Q. apply (IH 0 x x); auto. cbn [eqv]. unfold same. rewrite Nat.eqb_refl. reflexivity. }
  assert (Y : g = h /\ forall i, i < arity g -> forall x y, In x (children u t a2 i) -> In y (children u t b2 i) ->
                apart m u t x y = false).
  { assert (Sm : rep t a = rep t b -> g = h /\ forall i, i < arity g -> forall x y,
                   In x (children u t a2 i) -> In y (children u t b2 i) -> apart m u t x y = false).
    { intros Q. split; [rewrite (formT_rep _ _ _ Q) in G; congruence|]. intros i _ x y Ix Iy.
      apply (X i); auto. apply (children_cong u t a2 b2 i); auto. congruence. }
    destruct n as [|n]; cbn [eqv] in H.
    - rewrite orb_false_r in H. apply Sm. apply Nat.eqb_eq, H.
    - apply orb_true_iff in H. destruct H as [H|H]; [apply Sm, Nat.eqb_eq, H|].
      rewrite G, K in H. apply andb_true_iff in H. destruct H as [F H].
      apply form_eqb_eq in F. split; auto. intros i Li x y Ix Iy.
      rewrite forallb_forall in H. specialize (H i). rewrite in_seq in H.
      specialize (H (conj (Nat.le_0_l _) Li)). apply existsb_exists in H. destruct H as (x0 & I0 & H).
      apply existsb_exists in H. destruct H as (y0 & J0 & H).
      apply (IH n x0 y0); auto; [apply (children_cong u t a a2 i); auto|apply (children_cong u t b b2 i); auto]. }
  destruct Y as [F Y]. subst h. rewrite (proj2 (form_eqb_eq g g) eq_refl). cbn [negb orb].
  apply not_true_iff_false. rewrite existsb_exists. intros (i & Li & Z). apply in_seq in Li.
  apply existsb_exists in Z. destruct Z as (x & Ix & Z). apply existsb_exists in Z. destruct Z as (y & Iy & Z).
  rewrite (Y i (proj2 Li) x y Ix Iy) in Z. discriminate.
Qed.
Lemma is_on_not_off u t : congruent u t -> forall m n a a2 h, is_on n u t a h = true -> rep t a = rep t a2 ->
  off m u t a2 h = false.
Proof.
  intros C. induction m as [|m IH]; intros n a a2 h H E; auto. destruct n as [|n]; [discriminate|].
  cbn [is_on] in H. apply andb_true_iff in H. destruct H as [H Bd]. apply andb_true_iff in H.
  destruct H as [Sh Sm]. rewrite forallb_forall in Sh, Sm, Bd.
  cbn [off]. apply not_true_iff_false. rewrite !orb_true_iff, !existsb_exists. intros [[Q|Q]|Q].
  - destruct Q as (c & Ic & Q). specialize (Sh c Ic). unfold has_at, other_at in *.
    apply existsb_exists in Sh, Q. destruct Sh as (x & Ix & Sh), Q as (y & Iy & Q).
    rewrite <- (formT_rep _ _ _ (nodes_cong u t C _ a a2 x y E Ix Iy)) in Q.
    destruct (formT t x) as [g|]; try discriminate. rewrite Sh in Q. discriminate.
  - destruct Q as (c & Ic & Q). specialize (Sm c Ic).
    apply existsb_exists in Sm. destruct Sm as (x & Ix & Sm). apply existsb_exists in Sm.
    destruct Sm as (y & Iy & Sm). apply existsb_exists in Q. destruct Q as (x2 & Ix2 & Q).
    apply existsb_exists in Q. destruct Q as (y2 & Iy2 & Q).
    rewrite (eqv_not_apart u t C _ _ x y x2 y2 Sm) in Q; [discriminate| |];
      eapply nodes_cong; eauto.
  - destruct Q as (c & Ic & Q). specialize (Bd c Ic).
    apply existsb_exists in Bd. destruct Bd as (x & Ix & Bd). apply existsb_exists in Bd.
    destruct Bd as (i & Ii & Bd). apply andb_true_iff in Bd. destruct Bd as [N On].
    apply existsb_exists in Q. destruct Q as (x2 & Ix2 & Q). rewrite forallb_forall in Q.
    specialize (Q i Ii). rewrite N in Q. cbn [negb orb] in Q.
    rewrite (IH n x x2 (fst i) On) in Q; [discriminate|]. eapply nodes_cong; eauto.
Qed.

(* what a state shows of a type, every later state shows *)
Lemma same_le s t a b : le_st s t -> same s a b = true -> same t a b = true.
Proof. intros L H. unfold same in *. apply Nat.eqb_eq in H. apply Nat.eqb_eq, (le_same _ _ L), H. Qed.
Lemma children_le u s t a i x : le_st s t -> In x (children u s a i) -> In x (children u t a i).
Proof.
  intros L. unfold children. rewrite !in_map_iff. intros (e & <- & H). exists e. split; auto.
  apply filter_In in H. destruct H as [I P]. apply filter_In. split; auto.
  apply andb_true_iff in P. destruct P as [P Q]. apply Nat.eqb_eq in P.
  rewrite (proj2 (Nat.eqb_eq _ _) (le_same _ _ L _ _ P)). exact Q.
Qed.
Lemma nodes_le u s t : le_st s t -> forall l a x, In x (nodes_at u s a l) -> In x (nodes_at u t a l).
Proof.
  intros L. induction l as [|i r IH]; intros a x H; auto. cbn [nodes_at] in *. apply in_flat_map in H.
  destruct H as (c & Ic & H). apply in_flat_map. exists c. split; [eapply children_le; eauto|auto].
Qed.
Lemma eqv_le u s t : le_st s t -> forall n a b, eqv n u s a b = true -> eqv n u t a b = true.
Proof.
  intros L. induction n as [|n IH]; intros a b; cbn [eqv]; rewrite !orb_true_iff.
  - intros [H|H]; [left; eapply same_le; eauto|discriminate].
  - intros [H|H]; [left; eapply same_le; eauto|right].
    destruct (formT s a) as [f|] eqn:F; [|discriminate]. destruct (formT s b) as [g|] eqn:G; [|discriminate].
    rewrite (le_form _ _ L _ _ F), (le_form _ _ L _ _ G). apply andb_true_iff in H. destruct H as [E H].
    rewrite E. cbn [andb]. revert H. apply forallb_imp. intros i. apply existsb_in.
    + intros x. apply children_le, L.
    + intros x. apply existsb_in; [intros y; apply children_le, L|]. intros y. apply IH.
Qed.
Lemma apart_le u s t : le_st s t -> forall n a b, apart n u s a b = true -> apart n u t a b = true.
Proof.
  intros L. induction n as [|n IH]; intros a b; cbn [apart]; auto.
  destruct (formT s a) as [f|] eqn:F; [|discriminate]. destruct (formT s b) as [g|] eqn:G; [|discriminate].
  rewrite (le_form _ _ L _ _ F), (le_form _ _ L _ _ G). rewrite !orb_true_iff. intros [H|H]; [auto|right].
  revert H. apply existsb_in; auto. intros i. apply existsb_in.
  - intros x. apply children_le, L.
  - intros x. apply existsb_in; [intros y; apply children_le, L|]. intros y. apply IH.
Qed.
Lemma is_on_le u s t : le_st s t -> forall n a h, is_on n u s a h = true -> is_on n u t a h = true.
Proof.
  intros L. induction n as [|n IH]; intros a h; cbn [is_on]; auto. rewrite !andb_true_iff.
  intros [[Sh Sm] Bd]. split; [split|].
  - revert Sh. apply forallb_imp. intros c. unfold has_at. apply existsb_in; [intros x; apply nodes_le, L|].
    intros x. destruct (formT s x) as [g|] eqn:G; [|discriminate]. rewrite (le_form _ _ L _ _ G). auto.
  - revert Sm. apply forallb_imp. intros c. apply existsb_in; [intros x; apply nodes_le, L|].
    intros x. apply existsb_in; [intros y; apply nodes_le, L|]. intros y. apply eqv_le, L.
  - revert Bd. apply forallb_imp. intros c. apply existsb_in; [intros x; apply nodes_le, L|].
    intros x. apply existsb_in; auto. intros i. rewrite !andb_true_iff. intros [N O]. auto.
Qed.
Lemma off_le u s t : le_st s t -> forall n a h, off n u s a h = true -> off n u t a h = true.
Proof.
  intros L. induction n as [|n IH]; intros a h; cbn [off]; auto. rewrite !orb_true_iff. intros [[Q|Q]|Q].
  - left; left. revert Q. apply existsb_in; auto. intros c. unfold other_at.
    apply existsb_in; [intros x; apply nodes_le, L|]. intros x.
    destruct (formT s x) as [g|] eqn:G; [|discriminate]. rewrite (le_form _ _ L _ _ G). auto.
  - left; right. revert Q. apply existsb_in; auto. intros c. apply existsb_in; [intros x; apply nodes_le, L|].
    intros x. apply existsb_in; [intros y; apply nodes_le, L|]. intros y. apply apart_le, L.
  - right. revert Q. apply existsb_in; auto. intros c. apply existsb_in; [intros x; apply nodes_le, L|].
    intros x. apply forallb_imp. intros i. rewrite !orb_true_iff. intros [N|O]; auto.
Qed.

Lemma atom_forms_mono u s t lit a p v : le_st s t -> consistent u t = true ->
  match formT s a with
  | Some f => Some (pmatch p f)
  | None => if lit && litsafe p && litn u s a then Some false else None
  end = Some v ->
  match formT t a with
  | Some f => Some (pmatch p f)
  | None => if lit && litsafe p && litn u t a then Some false else None
  end = Some v.
Proof.
  intros L C H. destruct (formT s a) as [f|] eqn:F.
  - rewrite (le_form _ _ L _ _ F). exact H.
  - destruct (lit && litsafe p && litn u s a) eqn:Q; [|discriminate].
    apply andb_true_iff in Q. destruct Q as [Q1 Q2]. pose proof (litn_mono _ _ _ _ L Q2) as Q3.
    destruct (formT t a) as [f|] eqn:G.
    + apply andb_true_iff in Q1. destruct Q1 as [_ Safe].
      assert (pmatch p f = false).
      { pose proof (lit_form _ _ _ _ C Q3 G) as Num.
        destruct p; simpl in Safe; try discriminate;
          try (destruct f as [[]| | |? ? []| | | | |]; simpl in Num; destruct Num; try discriminate; reflexivity).
        apply negb_true_iff, orb_false_iff in Safe. destruct Safe as [A B].
        simpl. destruct (form_eqb f0 f) eqn:E; auto. apply form_eqb_eq in E; subst.
        destruct Num; congruence. }
      congruence.
    + rewrite Q1, Q3. exact H.
Qed.
Lemma atom_mono u s t lit c v : le_st s t -> settled u t ->
  atom u s lit c = Some v -> atom u t lit c = Some v.
Proof.
  intros L [C K] H. destruct c as [a p]. unfold atom in *.
  assert (Hd : forall h,
    (if is_on (S (nn u)) u s a h then Some true else if off (S (nn u)) u s a h then Some false else None) = Some v ->
    (if is_on (S (nn u)) u t a h then Some true else if off (S (nn u)) u t a h then Some false else None) = Some v).
  { intros h Q. destruct (is_on (S (nn u)) u s a h) eqn:On.
    - rewrite (is_on_le u s t L _ _ _ On). exact Q.
    - destruct (off (S (nn u)) u s a h) eqn:Of; [|discriminate].
      pose proof (off_le u s t L _ _ _ Of) as Of2. destruct (is_on (S (nn u)) u t a h) eqn:On2.
      + rewrite (is_on_not_off u t K _ _ a a h On2 eq_refl) in Of2. discriminate.
      + rewrite Of2. exact Q. }
  destruct p; try (apply Hd; exact H); try exact H; apply (atom_forms_mono u s t _ _ _ _ L C); exact H.
Qed.

Lemma conj3_mono (l m : list (option bool)) v :
  Forall2 (fun x y => forall w, x = Some w -> y = Some w) l m -> conj3 l = Some v -> conj3 m = Some v.
Proof.
  intros F. unfold conj3.
  set (nf := fun x : option bool => match x with Some false => true | _ => false end).
  set (nt := fun x : option bool => match x with Some true => true | _ => false end).
  assert (E : existsb nf l = true -> existsb nf m = true).
  { induction F as [|x y l m H F IH]; simpl; auto. rewrite !orb_true_iff. intros [Q|Q]; auto.
    left. destruct x as [[]|]; try discriminate. rewrite (H false); auto. }
  assert (A : forallb nt l = true -> forallb nt m = true /\ existsb nf m = false).
  { clear E. induction F as [|x y l m H F IH]; simpl; auto. rewrite andb_true_iff. intros [Q R].
    destruct x as [[]|]; try discriminate. rewrite (H true) by auto. simpl. auto. }
  destruct (existsb nf l) eqn:E1; [intros H; rewrite E by auto; exact H|].
  destruct (forallb nt l) eqn:E2; [|discriminate].
  intros H. destruct (A eq_refl) as [A1 A2]. rewrite A2, A1. exact H.
Qed.

Lemma says_mono u s t b v : le_st s t -> settled u t -> says u s b = Some v -> says u t b = Some v.
Proof.
  intros L C. unfold says. apply conj3_mono. induction (snd (fst b)) as [|a l IH]; simpl; constructor; auto.
  intros w. apply atom_mono; auto.
Qed.
Lemma blocks_mono u s t l : le_st s t -> settled u t -> forallb (decided u s) l = true ->
  forallb (decided u t) l = true /\ filter (agrees u t) l = filter (agrees u s) l.
Proof.
  intros L C D. rewrite forallb_forall in D.
  assert (E : forall b, In b l -> says u t b = says u s b).
  { intros b I. specialize (D b I). unfold decided in D. destruct (says u s b) as [v|] eqn:V; [|discriminate].
    apply (says_mono u s t b v L C V). }
  split.
  - apply forallb_forall. intros b I. unfold decided. rewrite (E b I). apply (D b I).
  - apply filter_ext_in. intros b I. unfold agrees. rewrite (E b I). reflexivity.
Qed.

Lemma eval_mono u s t r tr : le_st s t -> settled u t -> eval u s tr = Some r -> eval u t tr = Some r.
Proof.
  intros L C. revert r. induction tr as [l| |lit c y IHy n IHn|bl]; simpl; auto.
  2: { intros r H. destruct (forallb (decided u s) bl) eqn:D; [|discriminate].
       destruct (blocks_mono u s t bl L C D) as [D' F]. rewrite D', F. exact H. }
  intros r H.
  destruct (conj3 (map (atom u s lit) c)) as [v|] eqn:E; [|discriminate].
  assert (E' : conj3 (map (atom u t lit) c) = Some v).
  { eapply conj3_mono; [|exact E]. clear E H. induction c as [|x c IH]; simpl; constructor; auto.
    intros w. apply atom_mono; auto. }
  rewrite E'. destruct v; auto.
Qed.

Lemma added_mono u s t q : le_st s t -> settled u t -> incl (added u s q) (added u t q).
Proof.
  intros L C. unfold added. apply incl_app.
  - apply incl_appl. destruct (yesb s (rid q)) eqn:Y; [|apply incl_nil_l].
    rewrite (le_yes _ _ L _ Y). destruct (eval u s (body q)) as [r|] eqn:E; [|apply incl_nil_l].
    rewrite (eval_mono _ _ _ _ _ L C E). apply incl_refl.
  - apply incl_appr. destruct (nob s (rid q)) eqn:Y; [|apply incl_nil_l].
    rewrite (le_no _ _ L _ Y). apply incl_refl.
Qed.

Lemma rels_mono u s t : le_st s t -> settled u t -> incl (rels u s) (rels u t).
Proof.
  intros L C r H. unfold rels in *. apply in_app_or in H. apply in_or_app. destruct H as [H|H]; auto.
  right. apply in_flat_map in H. destruct H as (q & I & H). apply in_flat_map. exists q. split; auto.
  eapply added_mono; eauto.
Qed.

(* ------------------------------------------------------------------ closed states *)
Definition closed (u : unit_) (s : state) : Prop :=
  consistent u s = true /\ Forall (holds s) (enabled u s).

Lemma closed_settled u t : closed u t -> settled u t.
Proof.
  intros [C F]. split; auto. intros e e' I I' A B. rewrite Forall_forall in F.
  assert (Q : forall e0, In e0 (kids u) -> rep t (fst (fst e0)) = rep t (fst (fst e)) -> snd (fst e0) = snd (fst e) ->
                exists w, ckid u t (fst (fst e)) (snd (fst e)) = Some w /\ rep t w = rep t (snd e0)).
  { intros e0 I0 A0 B0. destruct (ckid u t (fst (fst e)) (snd (fst e))) as [w|] eqn:W.
    - exists w. split; auto. assert (H : In (UMerge w (snd e0)) (enabled u t)).
      { unfold enabled. apply in_or_app. right. apply in_or_app. left. unfold cong. apply in_flat_map.
        exists e0. split; auto.
        assert (ckid u t (fst (fst e0)) (snd (fst e0)) = Some w) as ->.
        { rewrite <- W. unfold ckid. rewrite A0, B0. reflexivity. }
        left; reflexivity. }
      apply F in H. simpl in H. destruct H as (a1 & a2 & a3). exact a3.
    - unfold ckid in W. destruct (List.find _ (kids u)) eqn:Z; [discriminate|].
      apply (find_none _ _ Z) in I. rewrite !Nat.eqb_refl in I. discriminate. }
  destruct (Q e I eq_refl eq_refl) as (w & W & E1).
  destruct (Q e' I' (eq_sym A) (eq_sym B)) as (w' & W' & E2). congruence.
Qed.

Lemma enabled_fits u s : Forall (fits u) (enabled u s).
Proof.
  apply Forall_forall. intros x H. unfold enabled in H. rewrite !in_app_iff in H.
  destruct H as [H|[H|H]].
  - apply in_flat_map in H. destruct H as (r & _ & H). destruct r; simpl in H; try contradiction.
    + destruct H as [<-|[]]; exact I.
    + destruct H as [<-|[]]; exact I.
    + destruct (_ || _); [destruct H as [<-|[]]; exact I|]. unfold refrule in H.
      repeat (match type of H with context [match ?y with _ => _ end] => destruct y end;
              try contradiction); destruct H as [<-|[]]; exact I.
    + destruct (litn u s a); [destruct H as [<-|[]]; exact I|contradiction].
  - unfold cong in H. apply in_flat_map in H. destruct H as (e & _ & H).
    destruct (ckid _ _ _ _); [destruct H as [<-|[]]; exact I|contradiction].
  - apply in_flat_map in H. destruct H as (q & Q & H). unfold fire in H.
    destruct (eval u s (body q)) as [[?|]|]; try contradiction;
      destruct H as [<-|[]]; simpl; auto.
    unfold nq. apply le_n_S.
    assert (F : Forall (fun k => k <= list_max (map rid (reqs u))) (map rid (reqs u))) by (apply list_max_le; auto).
    rewrite Forall_forall in F. apply F, in_map, Q.
Qed.

(* the clauses are positive: what they conclude in a smaller state holds in a closed larger one *)
Lemma refrule_mono u s t a b x : le_st s t -> In x (refrule u s a b) ->
  refk s a <> None -> refk s b <> None -> In x (refrule u t a b).
Proof.
  intros L H _ _. unfold refrule in *.
  assert (R : forall n k, refk s n = Some k -> refk t n = Some k).
  { intros n k. unfold refk. destruct (formT s n) as [f|] eqn:F; [|discriminate].
    rewrite (le_form _ _ L _ _ F). auto. }
  destruct (refk s a) as [ka|] eqn:Ea; [|contradiction].
  destruct (refk s b) as [kb|] eqn:Eb; [|contradiction].
  rewrite (R _ _ Ea), (R _ _ Eb).
  destruct (kid u a 0) as [a0|]; auto. destruct (kid u b 0) as [b0|]; auto.
  destruct ka, kb; auto.
  - destruct (formT s b0) as [g|] eqn:G; [|contradiction]. rewrite (le_form _ _ L _ _ G).
    destruct (negb (is_dyn (Some g)) || is_dyn (formT s a0)) eqn:Q; [|contradiction].
    assert (Q' : negb (is_dyn (Some g)) || is_dyn (formT t a0) = true).
    { apply orb_true_iff in Q. apply orb_true_iff. destruct Q as [Q|Q]; auto. right.
      destruct (formT s a0) as [h|] eqn:F; [|discriminate]. rewrite (le_form _ _ L _ _ F). exact Q. }
    rewrite Q'. exact H.
  - destruct (formT s a0) as [f|] eqn:F; [|contradiction]. rewrite (le_form _ _ L _ _ F). exact H.
Qed.

Lemma nonref_mono s t a : le_st s t -> nonref s a = true -> nonref t a = true.
Proof.
  intros L. unfold nonref. destruct (formT s a) as [f|] eqn:F; [|discriminate].
  rewrite (le_form _ _ L _ _ F). auto.
Qed.

Lemma rule_mono u s t r x : le_st s t -> settled u t -> In x (rule u s r) -> In x (rule u t r).
Proof.
  intros L C H. destruct r; simpl in *; auto.
  - destruct (litn u s a || litn u s b || nonref s a || nonref s b) eqn:Q.
    + assert (Q' : litn u t a || litn u t b || nonref t a || nonref t b = true).
      { rewrite !orb_true_iff in *. destruct Q as [[[Q|Q]|Q]|Q];
          eauto 6 using litn_mono, nonref_mono. }
      rewrite Q'. exact H.
    + assert (K : refk s a <> None /\ refk s b <> None).
      { unfold refrule in H. destruct (refk s a), (refk s b); try contradiction. split; congruence. }
      destruct K as [Ka Kb].
      assert (NL : forall n, refk s n <> None -> litn u t n = false /\ nonref t n = false).
      { intros n K. unfold refk in K. destruct (formT s n) as [f|] eqn:F; [|congruence].
        destruct f; try congruence. pose proof (le_form _ _ L _ _ F) as G. split.
        - destruct (litn u t n) eqn:E; auto. destruct (lit_form _ _ _ _ (proj1 C) E G); discriminate.
        - unfold nonref. rewrite G. reflexivity. }
      destruct (NL a Ka) as [A1 A2], (NL b Kb) as [B1 B2]. rewrite A1, A2, B1, B2. simpl.
      eapply refrule_mono; eauto.
  - destruct (litn u s a) eqn:Q; [|contradiction]. rewrite (litn_mono _ _ _ _ L Q). exact H.
Qed.

Lemma enabled_mono u s t : le_st s t -> closed u t -> Forall (holds t) (enabled u s).
Proof.
  intros L Cl. pose proof (closed_settled _ _ Cl) as Se. destruct Cl as [C F]. rewrite Forall_forall in F. apply Forall_forall. intros x H.
  unfold enabled in H. rewrite !in_app_iff in H. destruct H as [H|[H|H]].
  - apply F. unfold enabled. apply in_or_app. left. apply in_flat_map in H. destruct H as (r & I & H).
    apply in_flat_map. exists r. split; [eapply rels_mono; eauto | eapply rule_mono; eauto].
  - unfold cong in H. apply in_flat_map in H. destruct H as (e & I & H).
    destruct (ckid u s (fst (fst e)) (snd (fst e))) as [y|] eqn:K; [|contradiction].
    destruct H as [<-|[]]. unfold ckid in K.
    destruct (List.find _ (kids u)) as [e0|] eqn:K0; [|discriminate]. inversion K; subst y.
    apply find_some in K0. destruct K0 as [I0 P0]. apply andb_true_iff in P0. destruct P0 as [P1 P2].
    apply Nat.eqb_eq in P1, P2. pose proof (le_same _ _ L _ _ P1) as P3.
    (* the component that t takes for this class *)
    assert (H : forall e', In e' (kids u) -> rep t (fst (fst e')) = rep t (fst (fst e)) ->
                snd (fst e') = snd (fst e) ->
                exists w, In (UMerge w (snd e')) (enabled u t) /\ ckid u t (fst (fst e)) (snd (fst e)) = Some w).
    { intros e' I' A B. destruct (ckid u t (fst (fst e)) (snd (fst e))) as [w|] eqn:W.
      - exists w. split; auto. unfold enabled. apply in_or_app. right. apply in_or_app. left.
        unfold cong. apply in_flat_map. exists e'. split; auto.
        assert (ckid u t (fst (fst e')) (snd (fst e')) = Some w) as ->.
        { rewrite <- W. unfold ckid. rewrite A, B. reflexivity. }
        left; reflexivity.
      - unfold ckid in W. destruct (List.find _ (kids u)) eqn:Z; [discriminate|].
        apply (find_none _ _ Z) in I. rewrite !Nat.eqb_refl in I. discriminate. }
    destruct (H e I eq_refl eq_refl) as (w & A & B).
    destruct (H e0 I0 P3 P2) as (w' & A' & B'). assert (w' = w) by congruence. subst w'.
    apply F in A, A'. simpl in *. destruct A as (a1 & a2 & a3), A' as (b1 & b2 & b3).
    repeat split; auto. congruence.
  - apply in_flat_map in H. destruct H as (q & I & H). unfold fire in H.
    destruct (eval u s (body q)) as [r|] eqn:E; [|contradiction].
    apply F. unfold enabled. apply in_or_app. right. apply in_or_app. right. apply in_flat_map.
    exists q. split; auto. unfold fire. rewrite (eval_mono _ _ _ _ _ L Se E). exact H.
Qed.

(* ------------------------------------------------------------------ measure and fuel *)
Lemma state_eqb_eq s t : state_eqb s t = true <-> s = t.
Proof.
  assert (L : forall A (e : A -> A -> bool), (forall x y, e x y = true <-> x = y) ->
              forall l m, list_eqb e l m = true <-> l = m).
  { intros A e E. induction l as [|x l IH]; intros [|y m]; simpl; try (split; congruence).
    rewrite andb_true_iff, E, IH. split; [intros [-> ->]; auto | intros H; inversion H; auto]. }
  assert (O : forall x y, opt_eqb form_eqb x y = true <-> x = y).
  { intros [x|] [y|]; simpl; try (split; congruence). rewrite form_eqb_eq. split; congruence. }
  destruct s as [a b c d], t as [a' b' c' d']. unfold state_eqb; simpl.
  rewrite !andb_true_iff, (L _ _ Nat.eqb_eq), (L _ _ O), !(L _ _ eqb_true_iff).
  split; [intros [[[] ] ]; congruence | intros H; inversion H; auto].
Qed.

Definition count (p : nat -> bool) (n : nat) : nat := length (filter p (seq 0 n)).
Lemma filter_le {A} (p q : A -> bool) l : (forall x, In x l -> p x = true -> q x = true) ->
  length (filter p l) <= length (filter q l) /\
  (length (filter q l) <= length (filter p l) -> forall x, In x l -> q x = true -> p x = true).
Proof.
  induction l as [|a l IH]; intros H; simpl.
  - split; [auto | intros _ x []].
  - destruct IH as [I1 I2]. { intros x X. apply H. right; auto. }
    pose proof (H a (or_introl eq_refl)) as Ha.
    destruct (p a) eqn:P, (q a) eqn:Q; simpl.
    + split; [lia|]. intros Le x [<-|X] Qx; auto. apply I2; auto. lia.
    + discriminate (Ha eq_refl).
    + split; [lia|]. intros Le. lia.
    + split; [auto|]. intros Le x [<-|X] Qx; [congruence|]. apply I2; auto.
Qed.
Lemma count_le p q n : (forall x, x < n -> p x = true -> q x = true) ->
  count p n <= count q n /\ (count q n <= count p n -> forall x, x < n -> q x = true -> p x = true).
Proof.
  intros H. destruct (filter_le p q (seq 0 n)) as [A B].
  { intros x X. apply in_seq in X. apply H. lia. }
  split; auto. intros Le x X. apply B; auto. apply in_seq. lia.
Qed.
Lemma count_bound p n : count p n <= n.
Proof. unfold count. rewrite filter_length_le, length_seq. auto. Qed.

Definition p_rep (s : state) a := rep s a =? a.
Definition p_free (s : state) a := (rep s a =? a) && negb (det s a).
Definition p_yes (s : state) q := negb (yesb s q).
Definition p_no (s : state) q := negb (nob s q).
(* classes, classes without a form, pairs not yet in F *)
Definition mu (u : unit_) (s : state) : nat :=
  count (p_rep s) (nn u) + count (p_free s) (nn u) + count (p_yes s) (nq u) + count (p_no s) (nq u).

Lemma mu_bound u s : mu u s < fuel u.
Proof.
  unfold mu, fuel. pose proof (count_bound (p_rep s) (nn u)). pose proof (count_bound (p_free s) (nn u)).
  pose proof (count_bound (p_yes s) (nq u)). pose proof (count_bound (p_no s) (nq u)). lia.
Qed.

Lemma progress u s t : wf u s -> wf u t -> le_st s t -> s = t \/ mu u t < mu u s.
Proof.
  intros Ws Wt L.
  assert (R : forall a, p_rep t a = true -> p_rep s a = true).
  { intros a H. unfold p_rep in *. apply Nat.eqb_eq in H. apply Nat.eqb_eq.
    pose proof (le_same _ _ L (rep s a) a (wf_idem _ _ Ws a)) as E.
    pose proof (wf_le _ _ Wt (rep s a)). pose proof (wf_le _ _ Ws a). lia. }
  assert (FR : forall a, p_free t a = true -> p_free s a = true).
  { intros a H. unfold p_free in *. apply andb_true_iff in H. destruct H as [H1 H2].
    apply andb_true_iff. split; [apply (R a H1)|]. unfold det in *.
    destruct (formT s a) eqn:F; auto. rewrite (le_form _ _ L _ _ F) in H2. exact H2. }
  assert (Y : forall q, p_yes t q = true -> p_yes s q = true).
  { intros q. unfold p_yes. destruct (yesb s q) eqn:E; auto. rewrite (le_yes _ _ L _ E). auto. }
  assert (NO : forall q, p_no t q = true -> p_no s q = true).
  { intros q. unfold p_no. destruct (nob s q) eqn:E; auto. rewrite (le_no _ _ L _ E). auto. }
  destruct (count_le (p_rep t) (p_rep s) (nn u)) as [A1 A2]; auto.
  destruct (count_le (p_free t) (p_free s) (nn u)) as [B1 B2]; auto.
  destruct (count_le (p_yes t) (p_yes s) (nq u)) as [C1 C2]; auto.
  destruct (count_le (p_no t) (p_no s) (nq u)) as [D1 D2]; auto.
  destruct (lt_dec (mu u t) (mu u s)) as [|G]; auto. left. unfold mu in G.
  assert (A : forall a, a < nn u -> p_rep s a = true -> p_rep t a = true) by (apply A2; lia).
  assert (B : forall a, a < nn u -> p_free s a = true -> p_free t a = true) by (apply B2; lia).
  assert (C : forall q, q < nq u -> p_yes s q = true -> p_yes t q = true) by (apply C2; lia).
  assert (D : forall q, q < nq u -> p_no s q = true -> p_no t q = true) by (apply D2; lia).
  assert (E : forall a, rep s a = rep t a).
  { intros a. destruct (lt_dec a (nn u)) as [Ha|Ha].
    - assert (H : p_rep t (rep s a) = true).
      { apply A; [eapply rep_lt; eauto|]. unfold p_rep. apply Nat.eqb_eq, (wf_idem _ _ Ws). }
      unfold p_rep in H. apply Nat.eqb_eq in H. rewrite <- H.
      apply (le_same _ _ L), (wf_idem _ _ Ws).
    - rewrite (rep_out u s), (rep_out u t) by (auto; lia). reflexivity. }
  assert (F : forall a, nth a (frm s) None = nth a (frm t) None).
  { intros a. destruct (lt_dec a (nn u)) as [Ha|Ha].
    2: { rewrite !nth_overflow; auto; rewrite ?(wf_frm _ _ Wt), ?(wf_frm _ _ Ws); lia. }
    destruct (Nat.eq_dec (rep s a) a) as [Q|Q].
    - assert (Qt : rep t a = a) by (rewrite <- E; auto).
      destruct (nth a (frm s) None) as [f|] eqn:Fa.
      + symmetry. assert (G' : formT s a = Some f) by (unfold formT; rewrite Q; auto).
        apply (le_form _ _ L) in G'. unfold formT in G'. rewrite Qt in G'. exact G'.
      + assert (H : p_free t a = true).
        { apply B; auto. unfold p_free, det, formT. rewrite Q, Nat.eqb_refl, Fa. reflexivity. }
        unfold p_free, det, formT in H. rewrite Qt, Nat.eqb_refl in H.
        destruct (nth a (frm t) None); auto; discriminate.
    - rewrite (wf_canon _ _ Ws), (wf_canon _ _ Wt); auto. rewrite <- E; auto. }
  assert (BE : forall l m : list bool, length l = nq u -> length m = nq u ->
             (forall q, q < nq u -> nth q l false = nth q m false) -> l = m).
  { intros l m Hl Hm H. apply (nth_ext _ _ false false); [congruence|]. intros n Hn. apply H. congruence. }
  destruct s as [c f y n], t as [c' f' y' n']. f_equal.
  - apply (nth_ext _ _ 0 0); [apply (le_len _ _ L)|]. intros i Hi.
    specialize (E i). unfold rep in E; simpl in E, Hi. pose proof (wf_cls _ _ Wt) as Q; simpl in Q.
    pose proof (le_len _ _ L) as Q'; simpl in Q'.
    rewrite (nth_indep c 0 i), (nth_indep c' 0 i) by lia. exact E.
  - apply (nth_ext _ _ None None).
    + pose proof (wf_frm _ _ Ws); pose proof (wf_frm _ _ Wt); simpl in *; congruence.
    + intros i _. apply F.
  - apply BE; [apply (wf_yes _ _ Ws) | apply (wf_yes _ _ Wt)|]. intros q Hq.
    pose proof (C q Hq) as H1. pose proof (le_yes _ _ L q) as H2. unfold p_yes, yesb in *; simpl in *.
    destruct (nth q y false), (nth q y' false); try reflexivity;
      [specialize (H2 eq_refl); congruence | specialize (H1 eq_refl); discriminate H1].
  - apply BE; [apply (wf_no _ _ Ws) | apply (wf_no _ _ Wt)|]. intros q Hq.
    pose proof (D q Hq) as H1. pose proof (le_no _ _ L q) as H2. unfold p_no, nob in *; simpl in *.
    destruct (nth q n false), (nth q n' false); try reflexivity;
      [specialize (H2 eq_refl); congruence | specialize (H1 eq_refl); discriminate H1].
Qed.

Lemma antisym u s t : wf u s -> wf u t -> le_st s t -> le_st t s -> s = t.
Proof.
  intros Ws Wt A B. destruct (progress u s t Ws Wt A) as [|P]; auto.
  destruct (progress u t s Wt Ws B) as [|Q]; auto. lia.
Qed.

(* a function on states that neither runs out nor goes down *)
Definition good (u : unit_) (f : state -> res state) : Prop :=
  forall s, wf u s -> f s <> NoFuel /\ (forall t, f s = Done t -> wf u t /\ le_st s t).

Lemma good_bind u f g : good u f -> good u g -> good u (fun s => bind (f s) g).
Proof.
  intros F G s W. destruct (F s W) as [F1 F2]. destruct (f s) as [t| |]; simpl; try (split; congruence).
  destruct (F2 t eq_refl) as [Wt L]. destruct (G t Wt) as [G1 G2]. split; auto.
  intros r H. destruct (G2 r H). split; auto. eapply le_trans; eauto.
Qed.

Lemma iter_good u f : good u f -> forall n s, wf u s -> mu u s < n ->
  iter n f s <> NoFuel /\ (forall t, iter n f s = Done t -> wf u t /\ le_st s t /\ f t = Done t).
Proof.
  intros G. induction n as [|n IH]; intros s W M; [lia|]. simpl.
  destruct (G s W) as [G1 G2]. destruct (f s) as [s'| |] eqn:E; simpl; try (split; congruence).
  destruct (G2 s' eq_refl) as [W' L]. destruct (state_eqb s s') eqn:Q.
  - apply state_eqb_eq in Q; subst s'. split; [congruence|]. intros t H; inversion H; subst; auto using le_refl.
  - destruct (progress u s s' W W' L) as [H|H].
    + apply state_eqb_eq in H. congruence.
    + destruct (IH s' W') as [A B]; [lia|]. split; auto. intros t Ht.
      destruct (B t Ht) as (C & D & F). split; auto. split; auto. eapply le_trans; eauto.
Qed.
Lemma iter_fuel_good u f : good u f -> good u (iter (fuel u) f).
Proof.
  intros G s W. destruct (iter_good u f G _ s W (mu_bound u s)) as [A B]. split; auto.
  intros t H. destruct (B t H) as (C & D & _). auto.
Qed.

(* an invariant under which f always succeeds *)
Lemma iter_inv u f (P : state -> Prop) : good u f -> (forall s, P s -> wf u s) ->
  (forall s, P s -> exists t, f s = Done t /\ P t) ->
  forall s, P s -> exists t, iter (fuel u) f s = Done t /\ P t.
Proof.
  intros G Pw Step.
  assert (H : forall n s, P s -> mu u s < n -> exists t, iter n f s = Done t /\ P t).
  { induction n as [|n IH]; intros s Ps M; [lia|]. simpl. destruct (Step s Ps) as (s' & E & Ps').
    rewrite E. simpl. destruct (state_eqb s s') eqn:Q; eauto.
    destruct (G s (Pw _ Ps)) as [_ G2]. destruct (G2 _ E) as [W' L].
    destruct (progress u s s' (Pw _ Ps) W' L) as [X|X]; [apply state_eqb_eq in X; congruence|].
    apply IH; auto. lia. }
  intros s Ps. apply (H (fuel u) s Ps (mu_bound u s)).
Qed.

Lemma good_step_with u (us : state -> list upd) : good u (fun s => step_with u (us s) s).
Proof.
  intros s W. unfold step_with. destruct (apply_all (us s) s) as [t|] eqn:E; [|split; congruence].
  destruct (apply_all_ok _ _ _ _ W E) as (Wt & L & _). destruct (consistent u t); split; try congruence.
  intros r H; inversion H; subst; auto.
Qed.
Lemma good_pos u : good u (pos u).
Proof. apply (good_step_with u (enabled u)). Qed.
Lemma good_bare u : good u (bare u).
Proof. apply (good_step_with u (bare_upds u)). Qed.
Lemma good_posfix u : good u (posfix u).
Proof. apply iter_fuel_good, good_pos. Qed.
Lemma good_clstep u : good u (fun s => bind (posfix u s) (bare u)).
Proof. apply good_bind; [apply good_posfix | apply good_bare]. Qed.
Lemma good_cl u : good u (cl u).
Proof. apply iter_fuel_good, good_clstep. Qed.

(* ------------------------------------------------------------------ closure theorems *)
Lemma pos_fixed u s : wf u s -> pos u s = Done s -> closed u s.
Proof.
  intros W H. unfold pos, step_with in H. destruct (apply_all (enabled u s) s) as [t|] eqn:E; [|discriminate].
  destruct (consistent u t) eqn:C; [|discriminate]. inversion H; subst t.
  destruct (apply_all_ok _ _ _ _ W E) as (_ & _ & F). split; auto.
Qed.

Theorem posfix_closed u s t : wf u s -> posfix u s = Done t -> wf u t /\ le_st s t /\ closed u t.
Proof.
  intros W H. destruct (iter_good u (pos u) (good_pos u) _ s W (mu_bound u s)) as [_ B].
  destruct (B t H) as (Wt & L & F). auto using pos_fixed.
Qed.

Lemma step_below u s t us : wf u s -> wf u t -> le_st s t -> consistent u t = true ->
  Forall (holds t) us -> Forall (fits u) us ->
  exists s', step_with u us s = Done s' /\ wf u s' /\ le_st s s' /\ le_st s' t.
Proof.
  intros W Wt L C H Fi. destruct (apply_all_min u us s t W Wt L H Fi) as (s' & E & L').
  unfold step_with. rewrite E, (consistent_down _ _ _ L' C). exists s'. split; auto.
  destruct (apply_all_ok _ _ _ _ W E) as (W' & Ls & _). auto.
Qed.

(* posfix reaches the least closed state above s, and rejects only where there is none *)
Theorem posfix_least u s t : wf u s -> wf u t -> le_st s t -> closed u t ->
  exists c, posfix u s = Done c /\ wf u c /\ le_st s c /\ le_st c t.
Proof.
  intros W Wt L Cl.
  destruct (iter_inv u (pos u) (fun x => wf u x /\ le_st s x /\ le_st x t)) with (s := s)
    as (c & E & Wc & A & B).
  - apply good_pos.
  - intros x H. apply H.
  - intros x (Wx & A & B).
    destruct (step_below u x t (enabled u x)) as (x' & E & Wx' & Lx & Lx'); auto; try apply Cl.
    { apply enabled_mono; auto. } { apply enabled_fits. }
    exists x'. split; [exact E|]. split; [exact Wx'|]. split; [eapply le_trans; eauto|]. exact Lx'.
  - auto using le_refl.
  - exists c. auto.
Qed.

(* one conclusion at a time, in any order *)
Definition step1 (u : unit_) (s t : state) : Prop :=
  exists x, In x (enabled u s) /\ apply s x = Some t /\ consistent u t = true.
Definition steps (u : unit_) := clos_refl_trans_n1 state (step1 u).

Lemma steps_above u s0 s : wf u s0 -> steps u s0 s -> wf u s /\ le_st s0 s.
Proof.
  intros W H. induction H as [|s t (x & I & A & _) H IH].
  - split; auto using le_refl.
  - destruct IH as (Ws & L). destruct (apply_ok _ _ _ _ Ws A) as (Wt & L' & _).
    split; auto. eapply le_trans; eauto.
Qed.

Lemma steps_below u s0 s t : wf u s0 -> wf u t -> le_st s0 t -> closed u t -> steps u s0 s -> le_st s t.
Proof.
  intros W Wt L Cl H. induction H as [|s r (x & I & A & _) H IH]; auto.
  destruct (steps_above u s0 s W H) as (Ws & L0).
  pose proof (enabled_mono u s t IH Cl) as E. rewrite Forall_forall in E.
  pose proof (enabled_fits u s) as F. rewrite Forall_forall in F.
  destruct (apply_min u s t x Ws Wt IH (E _ I) (F _ I)) as (r' & A' & L'). congruence.
Qed.

(* M.3.7.3: a run that applies one conclusion at a time and can apply no further one that changes
   anything is at the state that pos, applied to everything at once, reaches *)
Theorem any_order u s0 c s : wf u s0 -> posfix u s0 = Done c -> steps u s0 s -> closed u s -> s = c.
Proof.
  intros W P R Cl. destruct (posfix_closed u s0 c W P) as (Wc & Lc & Cc).
  destruct (steps_above u s0 s W R) as (Ws & Ls).
  destruct (posfix_least u s0 s W Ws Ls Cl) as (c' & P' & _ & _ & B).
  assert (c' = c) by congruence. subst c'.
  apply (antisym u); auto. apply (steps_below u s0); auto.
Qed.
(* ... and where pos rejects, no order reaches such a state *)
Theorem any_order_rejects u s0 s : wf u s0 -> posfix u s0 = Rej -> steps u s0 s -> ~ closed u s.
Proof.
  intros W P R Cl. destruct (steps_above u s0 s W R) as (Ws & Ls).
  destruct (posfix_least u s0 s W Ws Ls Cl) as (c' & P' & _). congruence.
Qed.
(* where pos succeeds, no order gets stuck: every conclusion applies *)
Theorem any_order_goes_on u s0 c s x : wf u s0 -> posfix u s0 = Done c -> steps u s0 s ->
  In x (enabled u s) -> exists t, step1 u s t /\ le_st t c.
Proof.
  intros W P R I. destruct (posfix_closed u s0 c W P) as (Wc & Lc & Cc).
  destruct (steps_above u s0 s W R) as (Ws & Ls).
  assert (L : le_st s c) by (apply (steps_below u s0); auto).
  pose proof (enabled_mono u s c L Cc) as E. rewrite Forall_forall in E.
  pose proof (enabled_fits u s) as F. rewrite Forall_forall in F.
  destruct (apply_min u s c x Ws Wc L (E _ I) (F _ I)) as (t & A & L').
  exists t. split; auto. exists x. split; auto. split; auto.
  eapply consistent_down; eauto. apply Cc.
Qed.
(* every run that changes something is finite: each such step lowers the measure *)
Theorem step_lowers u s t : wf u s -> step1 u s t -> s = t \/ mu u t < mu u s.
Proof.
  intros W (x & _ & A & _). destruct (apply_ok _ _ _ _ W A) as (Wt & L & _). apply progress; auto.
Qed.

(* ------------------------------------------------------------------ bare *)
(* what bare adds with its premises on det left out: the referents of every flow of kind one equated,
   whatever their forms, and every flow of a construct into a class with a written type *)
Definition bare_all (u : unit_) (s : state) : list upd :=
  flat_map (fun r => match r with
     | Rfl a b => match refk s a, refk s b, kid u a 0, kid u b 0 with
                  | Some One, Some One, Some a0, Some b0 => [UMerge a0 b0]
                  | _, _, _, _ => []
                  end ++
                  (if is_br u s a && in_written u s b then [UMerge a b] else [])
     | _ => [] end) (rels u s).

Lemma in_written_mono u s t b : le_st s t -> settled u t -> in_written u s b = true -> in_written u t b = true.
Proof.
  intros L C. unfold in_written. rewrite !existsb_exists. intros (r & I & H). exists r.
  split; [eapply rels_mono; eauto|]. destruct r; auto. unfold same in *. apply Nat.eqb_eq in H. apply Nat.eqb_eq.
  apply (le_same _ _ L), H.
Qed.
Lemma is_br_mono u s t a : le_st s t -> settled u t -> is_br u s a = true -> is_br u t a = true.
Proof.
  intros L C. unfold is_br. rewrite !existsb_exists. intros (r & I & H). exists r. split; [eapply rels_mono; eauto|exact H].
Qed.
Lemma bare_below u s t : le_st s t -> settled u t -> Forall (holds t) (bare_all u t) ->
  Forall (holds t) (bare_upds u s).
Proof.
  intros L C F. rewrite Forall_forall in F. apply Forall_forall. intros x H. apply F.
  unfold bare_upds in H. apply in_flat_map in H. destruct H as (r & I & H).
  unfold bare_all. apply in_flat_map. exists r. split; [eapply rels_mono; eauto|].
  destruct r; auto.
  assert (R : forall n k, refk s n = Some k -> refk t n = Some k).
  { intros n k. unfold refk. destruct (formT s n) as [f|] eqn:G; [|discriminate].
    rewrite (le_form _ _ L _ _ G). auto. }
  apply in_app_iff in H. apply in_app_iff. destruct H as [H|H].
  - left. destruct (refk s a) as [[]|] eqn:Ea; try contradiction; destruct (refk s b) as [[]|] eqn:Eb; try contradiction.
    rewrite (R _ _ Ea), (R _ _ Eb). destruct (kid u a 0) as [a0|], (kid u b 0) as [b0|]; try contradiction.
    destruct (det s b0); [contradiction|exact H].
  - right. destruct (negb (det s a) && is_br u s a && in_written u s b)%bool eqn:Q; [|contradiction].
    apply andb_true_iff in Q. destruct Q as [Q W]. apply andb_true_iff in Q. destruct Q as [_ B].
    rewrite (is_br_mono _ _ _ _ L C B), (in_written_mono _ _ _ _ L C W). exact H.
Qed.
Lemma bare_fits u s : Forall (fits u) (bare_upds u s).
Proof.
  apply Forall_forall. intros x H. unfold bare_upds in H. apply in_flat_map in H. destruct H as (r & _ & H).
  destruct r; try contradiction. apply in_app_iff in H. destruct H as [H|H];
  repeat (match type of H with context [match ?y with _ => _ end] => destruct y end; try contradiction);
    destruct H as [<-|[]]; exact I.
Qed.

(* cl ends in a closed state that bare leaves as it is *)
Theorem cl_closed u s t : wf u s -> cl u s = Done t ->
  wf u t /\ le_st s t /\ closed u t /\ bare u t = Done t.
Proof.
  intros W H. destruct (iter_good u _ (good_clstep u) _ s W (mu_bound u s)) as [_ B].
  destruct (B t H) as (Wt & L & F). split; auto. split; auto.
  destruct (posfix u t) as [t1| |] eqn:P; try discriminate. simpl in F.
  destruct (posfix_closed u t t1 Wt P) as (W1 & L1 & _).
  destruct (good_bare u t1 W1) as [_ G]. destruct (G _ F) as [_ L2].
  assert (t1 = t) by (apply (antisym u); auto). subst t1.
  destruct (posfix_closed u t t Wt P) as (_ & _ & Cl). auto.
Qed.

(* cl is below every closed state that also holds [bare_all] of it, and it rejects only where there is no such
   state *)
Theorem cl_least u s t : wf u s -> wf u t -> le_st s t -> closed u t -> Forall (holds t) (bare_all u t) ->
  exists c, cl u s = Done c /\ le_st c t.
Proof.
  intros W Wt L Cl BA.
  destruct (iter_inv u _ (fun x => wf u x /\ le_st s x /\ le_st x t) (good_clstep u))
    with (s := s) as (c & E & _ & _ & B).
  - intros x H. apply H.
  - intros x (Wx & A & B).
    destruct (posfix_least u x t Wx Wt B Cl) as (y & P & Wy & Lxy & Lyt).
    rewrite P. simpl.
    destruct (step_below u y t (bare_upds u y)) as (z & Z & Wz & Lyz & Lzt); auto; try apply Cl.
    { apply bare_below; auto. apply closed_settled, Cl. } { apply bare_fits. }
    exists z. split; auto. split; auto. split; [eapply le_trans; [exact A|eapply le_trans; eauto]|]. exact Lzt.
  - auto using le_refl.
  - exists c. auto.
Qed.

(* M.3.7.5: what bare adds in computing cl(s), round by round *)
Fixpoint bare_rounds (n : nat) (u : unit_) (s : state) : list upd :=
  match n with
  | 0 => []
  | S m => match posfix u s with
           | Done y => bare_upds u y ++ match bare u y with
                                        | Done z => if state_eqb s z then [] else bare_rounds m u z
                                        | _ => []
                                        end
           | _ => []
           end
  end.
Definition bare_added (u : unit_) (s : state) : list upd := bare_rounds (fuel u) u s.

(* cl is below every closed state that also holds what bare adds in computing it *)
Theorem cl_least_added u s t : wf u s -> wf u t -> le_st s t -> closed u t -> Forall (holds t) (bare_added u s) ->
  exists c, cl u s = Done c /\ le_st c t.
Proof.
  intros W Wt L Cl BA. unfold cl, bare_added in *.
  assert (H : forall n x, wf u x -> le_st x t -> mu u x < n -> Forall (holds t) (bare_rounds n u x) ->
            exists c, iter n (fun s => bind (posfix u s) (bare u)) x = Done c /\ le_st c t).
  { induction n as [|n IH]; intros x Wx Lx M H; [lia|]. cbn [bare_rounds] in H.
    destruct (posfix_least u x t Wx Wt Lx Cl) as (y & P & Wy & Lxy & Lyt). rewrite P in H.
    apply Forall_app in H. destruct H as [H1 H2].
    destruct (step_below u y t (bare_upds u y)) as (z & Z & Wz & Lyz & Lzt); auto; try apply Cl.
    { apply bare_fits. }
    unfold bare in H2. rewrite Z in H2. cbn [iter]. rewrite P. cbn [bind]. unfold bare. rewrite Z. cbn [bind].
    destruct (state_eqb x z) eqn:Q.
    - exists x. auto.
    - apply IH; auto.
      assert (Lxz : le_st x z) by (eapply le_trans; eauto).
      destruct (progress u x z Wx Wz Lxz) as [X|X]; [apply state_eqb_eq in X; congruence|lia]. }
  apply H; auto. apply mu_bound.
Qed.
