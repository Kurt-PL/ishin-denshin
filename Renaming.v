(* The numbers of nodes and of requirements are names: renaming them renames the run and changes no type. *)
From M3 Require Export Determinacy.

Record renaming := {
  rf : nat -> nat; rg : nat -> nat;          (* nodes, and back *)
  rh : nat -> nat; rk : nat -> nat           (* requirement numbers, and back *)
}.
Record renames (u : unit_) (r : renaming) : Prop := {
  r_gf : forall a, rg r (rf r a) = a;
  r_fg : forall a, rf r (rg r a) = a;
  r_kh : forall q, rk r (rh r q) = q;
  r_hk : forall q, rh r (rk r q) = q;
  r_out : forall a, nn u <= a -> rf r a = a;
  r_qlt : forall q, rh r q < nq u <-> q < nq u;
  r_max : list_max (map (rh r) (map rid (reqs u))) = list_max (map rid (reqs u))
}.
Definition inv (r : renaming) : renaming := {| rf := rg r; rg := rf r; rh := rk r; rk := rh r |}.

Definition rrel (f : nat -> nat) (x : rel) : rel :=
  match x with
  | Req a b => Req (f a) (f b) | Rhas a p => Rhas (f a) p | Rfl a b => Rfl (f a) (f b)
  | Rlit a l => Rlit (f a) l | Rdef a t => Rdef (f a) t | Rnone a => Rnone (f a)
  | Rcast a => Rcast (f a) | Rnum a => Rnum (f a) | Rnode a => Rnode (f a)
  | Rwr a => Rwr (f a) | Rbr a => Rbr (f a) | Rchk a c => Rchk (f a) c
  end.
Definition rblock (f : nat -> nat) (b : block_) : block_ :=
  (fst (fst b), map (fun p => (f (fst p), snd p)) (snd (fst b)), option_map (map (rrel f)) (snd b)).
Fixpoint rtree (f : nat -> nat) (t : tree) : tree :=
  match t with
  | Leaf l => Leaf (map (rrel f) l)
  | Fail => Fail
  | Ask lit c y n => Ask lit (map (fun p => (f (fst p), snd p)) c) (rtree f y) (rtree f n)
  | Pick l => Pick (map (rblock f) l)
  end.
Definition rreq (r : renaming) (q : req) : req :=
  Rq (rh r (rid q)) (rf r (subj q)) (rtree (rf r) (body q)) (option_map (map (rrel (rf r))) (nocase q)).
Definition rkid (f : nat -> nat) (e : nat * nat * nat) : nat * nat * nat := (f (fst (fst e)), snd (fst e), f (snd e)).
Definition rename (r : renaming) (u : unit_) : unit_ :=
  Unit (nn u) (map (rkid (rf r)) (kids u)) (map (rrel (rf r)) (text u)) (map (rreq r) (reqs u))
       (impls u) (map (rf r) (items u)) (map (fun p => (fst p, rf r (snd p))) (binds u)) (ubad u).
Definition rupd (r : renaming) (x : upd) : upd :=
  match x with
  | UMerge a b => UMerge (rf r a) (rf r b) | UForm a p => UForm (rf r a) p
  | UYes q => UYes (rh r q) | UNo q => UNo (rh r q) | UBad => UBad
  end.

(* the state s seen through the renaming *)
Definition newrep (N : nat) (r : renaming) (s : state) (b : nat) : nat :=
  match List.find (fun c => rep s (rg r c) =? rep s (rg r b)) (seq 0 N) with Some c => c | None => b end.
Definition tr (N Q : nat) (r : renaming) (s : state) : state :=
  St (map (newrep N r s) (seq 0 N))
     (map (fun c => if newrep N r s c =? c then formT s (rg r c) else None) (seq 0 N))
     (map (fun q => yesb s (rk r q)) (seq 0 Q))
     (map (fun q => nob s (rk r q)) (seq 0 Q)).
Definition res_map {A B} (f : A -> B) (x : res A) : res B :=
  match x with Done a => Done (f a) | Rej => Rej | NoFuel => NoFuel end.

(* s' is s with the names changed *)
Record rel_ (u u' : unit_) (r : renaming) (s s' : state) : Prop := {
  R_wf : wf u s;
  R_wf' : wf u' s';
  R_same : forall a b, rep s' (rf r a) = rep s' (rf r b) <-> rep s a = rep s b;
  R_form : forall a, formT s' (rf r a) = formT s a;
  R_yes : forall q, yesb s' (rh r q) = yesb s q;
  R_no : forall q, nob s' (rh r q) = nob s q
}.

Lemma find_seq_first (p : nat -> bool) n b : b < n -> p b = true ->
  exists c, List.find p (seq 0 n) = Some c /\ c <= b /\ p c = true.
Proof.
  intros H P.
  assert (G : forall n st, st <= b < st + n -> exists c, List.find p (seq st n) = Some c /\ c <= b /\ p c = true).
  { induction n0 as [|m IH]; intros st R; [lia|]. simpl. destruct (p st) eqn:E.
    - exists st. split; auto. split; [lia|auto].
    - destruct (Nat.eq_dec st b) as [->|]; [congruence|]. apply IH. lia. }
  apply G. lia.
Qed.

Section Ren.
Variables (u u' : unit_) (r : renaming).
Hypothesis Hn : nn u' = nn u.
Hypothesis Hq : nq u' = nq u.
Hypothesis G : renames u r.

Lemma g_out a : nn u <= a -> rg r a = a.
Proof. intros H. rewrite <- (r_out u r G a H) at 1. apply (r_gf u r G). Qed.
Lemma f_lt a : rf r a < nn u <-> a < nn u.
Proof.
  destruct (lt_dec a (nn u)) as [H|H].
  - split; auto. intros _. destruct (lt_dec (rf r a) (nn u)); auto.
    assert (Q : rg r (rf r a) = rf r a) by (apply g_out; lia). rewrite (r_gf u r G) in Q. lia.
  - rewrite (r_out u r G) by lia. tauto.
Qed.
Lemma g_lt a : rg r a < nn u <-> a < nn u.
Proof. rewrite <- (f_lt (rg r a)). rewrite (r_fg u r G). tauto. Qed.
Lemma k_lt q : rk r q < nq u <-> q < nq u.
Proof. rewrite <- (r_qlt u r G (rk r q)), (r_hk u r G). tauto. Qed.

Lemma newrep_spec s b : b < nn u ->
  newrep (nn u) r s b <= b /\ rep s (rg r (newrep (nn u) r s b)) = rep s (rg r b).
Proof.
  intros H. unfold newrep.
  destruct (find_seq_first (fun c => rep s (rg r c) =? rep s (rg r b)) (nn u) b H (Nat.eqb_refl _)) as (c & -> & L & P).
  apply Nat.eqb_eq in P. auto.
Qed.
Lemma newrep_same s a b : a < nn u -> b < nn u ->
  (newrep (nn u) r s a = newrep (nn u) r s b <-> rep s (rg r a) = rep s (rg r b)).
Proof.
  intros A B. split; intros H.
  - destruct (newrep_spec s a A) as [_ X], (newrep_spec s b B) as [_ Y]. congruence.
  - unfold newrep.
    destruct (find_seq_first (fun c => rep s (rg r c) =? rep s (rg r a)) (nn u) a A (Nat.eqb_refl _)) as (c & E & _).
    rewrite E. rewrite <- H, E. reflexivity.
Qed.

Lemma rep_tr s b : rep (tr (nn u) (nq u) r s) b = if b <? nn u then newrep (nn u) r s b else b.
Proof.
  unfold rep at 1, tr; cbn [cls]. destruct (b <? nn u) eqn:E.
  - apply Nat.ltb_lt in E. rewrite (nth_indep _ b (newrep (nn u) r s 0)) by (rewrite length_map, length_seq; auto).
    rewrite map_nth, seq_nth; auto.
  - apply Nat.ltb_ge in E. apply nth_overflow. rewrite length_map, length_seq; auto.
Qed.
Lemma nth_map_seq {A} (f : nat -> A) n i d : nth i (map f (seq 0 n)) d = if i <? n then f i else d.
Proof.
  destruct (i <? n) eqn:E.
  - apply Nat.ltb_lt in E. rewrite (nth_indep _ d (f 0)) by (rewrite length_map, length_seq; auto).
    rewrite map_nth, seq_nth; auto.
  - apply Nat.ltb_ge in E. apply nth_overflow. rewrite length_map, length_seq; auto.
Qed.

Lemma R_tr s : wf u s -> rel_ u u' r s (tr (nn u) (nq u) r s).
Proof.
  intros W. set (t := tr (nn u) (nq u) r s).
  assert (RT : forall b, rep t b = if b <? nn u then newrep (nn u) r s b else b) by apply rep_tr.
  assert (FT : forall b, formT t b = formT s (rg r b)).
  { intros b. unfold formT at 1. rewrite RT. unfold t, tr; cbn [frm]. rewrite nth_map_seq.
    destruct (b <? nn u) eqn:E.
    - apply Nat.ltb_lt in E. destruct (newrep_spec s b E) as [L P].
      assert (newrep (nn u) r s b <? nn u = true) as -> by (apply Nat.ltb_lt; lia).
      assert (I : newrep (nn u) r s (newrep (nn u) r s b) = newrep (nn u) r s b).
      { apply newrep_same; auto; lia. }
      rewrite I, Nat.eqb_refl. unfold formT. rewrite P. reflexivity.
    - rewrite E. apply Nat.ltb_ge in E. rewrite (g_out _ E). unfold formT. rewrite (rep_out u s b W E).
      symmetry. apply nth_overflow. rewrite (wf_frm _ _ W). exact E. }
  split; auto.
  - split.
    + simpl. rewrite length_map, length_seq; auto.
    + simpl. rewrite length_map, length_seq; auto.
    + simpl. rewrite length_map, length_seq; auto.
    + simpl. rewrite length_map, length_seq; auto.
    + intros a. rewrite RT. destruct (a <? nn u) eqn:E; auto. apply Nat.ltb_lt in E. apply newrep_spec; auto.
    + intros a. rewrite (RT (rep t a)), (RT a). destruct (a <? nn u) eqn:E.
      * pose proof E as E'. apply Nat.ltb_lt in E'. destruct (newrep_spec s a E') as [L P].
        assert (newrep (nn u) r s a <? nn u = true) as -> by (apply Nat.ltb_lt; lia).
        apply newrep_same; auto; lia.
      * rewrite E. reflexivity.
    + intros a N. unfold t, tr; cbn [frm]. rewrite nth_map_seq. destruct (a <? nn u) eqn:E; auto.
      rewrite RT, E in N. destruct (newrep (nn u) r s a =? a) eqn:Q; auto. apply Nat.eqb_eq in Q. contradiction.
  - intros a b. rewrite !RT. destruct (a <? nn u) eqn:A, (b <? nn u) eqn:B.
    + apply Nat.ltb_lt in A, B. apply (f_lt a) in A. apply (f_lt b) in B.
      pose proof A as A'. pose proof B as B'. apply Nat.ltb_lt in A', B'. rewrite A', B'.
      rewrite newrep_same, !(r_gf u r G) by auto. tauto.
    + apply Nat.ltb_lt in A. apply Nat.ltb_ge in B.
      pose proof (proj2 (f_lt a) A) as A'. pose proof A' as A''. apply Nat.ltb_lt in A''.
      rewrite A'', (r_out u r G b B). assert (b <? nn u = false) as -> by (apply Nat.ltb_ge; auto).
      destruct (newrep_spec s _ A') as [L _]. rewrite (rep_out u s b W B). pose proof (rep_lt u s a W A). lia.
    + apply Nat.ltb_ge in A. apply Nat.ltb_lt in B.
      pose proof (proj2 (f_lt b) B) as B'. pose proof B' as B''. apply Nat.ltb_lt in B''.
      rewrite B'', (r_out u r G a A). assert (a <? nn u = false) as -> by (apply Nat.ltb_ge; auto).
      destruct (newrep_spec s _ B') as [L _]. rewrite (rep_out u s a W A). pose proof (rep_lt u s b W B). lia.
    + apply Nat.ltb_ge in A, B. rewrite (r_out u r G a A), (r_out u r G b B).
      assert (a <? nn u = false) as -> by (apply Nat.ltb_ge; auto).
      assert (b <? nn u = false) as -> by (apply Nat.ltb_ge; auto).
      rewrite (rep_out u s a W A), (rep_out u s b W B). tauto.
  - intros a. rewrite FT, (r_gf u r G). reflexivity.
  - intros q. unfold yesb at 1, t, tr; cbn [yes]. rewrite nth_map_seq. destruct (rh r q <? nq u) eqn:E.
    + rewrite (r_kh u r G). reflexivity.
    + apply Nat.ltb_ge in E. assert (nq u <= q).
      { destruct (lt_dec q (nq u)) as [H|]; [|lia]. apply (r_qlt u r G) in H. lia. }
      unfold yesb. symmetry. apply nth_overflow. rewrite (wf_yes _ _ W). auto.
  - intros q. unfold nob at 1, t, tr; cbn [no]. rewrite nth_map_seq. destruct (rh r q <? nq u) eqn:E.
    + rewrite (r_kh u r G). reflexivity.
    + apply Nat.ltb_ge in E. assert (nq u <= q).
      { destruct (lt_dec q (nq u)) as [H|]; [|lia]. apply (r_qlt u r G) in H. lia. }
      unfold nob. symmetry. apply nth_overflow. rewrite (wf_no _ _ W). auto.
Qed.

Lemma le_rel s s' t t' : rel_ u u' r s s' -> rel_ u u' r t t' -> le_st s t -> le_st s' t'.
Proof.
  intros A B L. split.
  - rewrite (wf_cls _ _ (R_wf' _ _ _ _ _ A)), (wf_cls _ _ (R_wf' _ _ _ _ _ B)). reflexivity.
  - intros a b H. rewrite <- (r_fg u r G a), <- (r_fg u r G b) in *.
    apply (R_same _ _ _ _ _ B), (le_same _ _ L), (R_same _ _ _ _ _ A), H.
  - intros a f H. rewrite <- (r_fg u r G a) in *. rewrite (R_form _ _ _ _ _ A) in H.
    rewrite (R_form _ _ _ _ _ B). apply (le_form _ _ L), H.
  - intros q H. rewrite <- (r_hk u r G q) in *. rewrite (R_yes _ _ _ _ _ A) in H.
    rewrite (R_yes _ _ _ _ _ B). apply (le_yes _ _ L), H.
  - intros q H. rewrite <- (r_hk u r G q) in *. rewrite (R_no _ _ _ _ _ A) in H.
    rewrite (R_no _ _ _ _ _ B). apply (le_no _ _ L), H.
Qed.
Lemma holds_rel s s' x : rel_ u u' r s s' -> (holds s x <-> holds s' (rupd r x)).
Proof.
  intros R. assert (Lc : length (cls s) = nn u) by apply (wf_cls _ _ (R_wf _ _ _ _ _ R)).
  assert (Lc' : length (cls s') = nn u) by (rewrite (wf_cls _ _ (R_wf' _ _ _ _ _ R)); auto).
  destruct x; simpl; rewrite ?Lc, ?Lc', ?f_lt, ?(R_same _ _ _ _ _ R), ?(R_form _ _ _ _ _ R),
    ?(R_yes _ _ _ _ _ R), ?(R_no _ _ _ _ _ R); tauto.
Qed.
Lemma fits_rel x : fits u x -> fits u' (rupd r x).
Proof. destruct x; simpl; auto; intros H; rewrite Hq; apply (r_qlt u r G); auto. Qed.

(* ---- premises and conclusions commute with the renaming *)
Variable s s' : state.
Hypothesis R : rel_ u u' r s s'.
Hypothesis Eu : u' = rename r u.

Lemma eqb_iff a b c d : (a = b <-> c = d) -> (a =? b) = (c =? d).
Proof. intros H. apply eq_true_iff_eq. rewrite !Nat.eqb_eq. exact H. Qed.
Lemma finj a b : (rf r a =? rf r b) = (a =? b).
Proof.
  apply eqb_iff. split; [|congruence]. intros H. rewrite <- (r_gf u r G a), H. apply (r_gf u r G).
Qed.
Lemma same_rn a b : same s' (rf r a) (rf r b) = same s a b.
Proof. apply eqb_iff, (R_same _ _ _ _ _ R). Qed.
Lemma formT_rn a : formT s' (rf r a) = formT s a.
Proof. apply (R_form _ _ _ _ _ R). Qed.
Lemma det_rn a : det s' (rf r a) = det s a.
Proof. unfold det. rewrite formT_rn. reflexivity. Qed.
Lemma litn_rn a : litn u' s' (rf r a) = litn u s a.
Proof.
  unfold litn. rewrite Eu. simpl. induction (text u) as [|x l IH]; simpl; auto. rewrite IH.
  destruct x; simpl; auto. rewrite same_rn. reflexivity.
Qed.
Lemma children_rn a i y : In y (children u' s' (rf r a) i) <-> In y (map (rf r) (children u s a i)).
Proof.
  assert (X : children u' s' (rf r a) i = map (rf r) (children u s a i)).
  { unfold children. rewrite Eu. simpl. induction (kids u) as [|[[x j] z] l IH]; simpl; auto.
    fold (same s' (rf r x) (rf r a)). fold (same s x a). rewrite same_rn.
    destruct (same s x a && (j =? i))%bool; simpl; rewrite IH; reflexivity. }
  rewrite X. tauto.
Qed.
Lemma atom_rn lit p a : atom u' s' lit (rf r a, p) = atom u s lit (a, p).
Proof.
  unfold atom. rewrite formT_rn, litn_rn. destruct p; try reflexivity.
  assert (N : nn u' = nn u) by (rewrite Eu; reflexivity).
  assert (I : forall i, In i (impls u') <-> In i (impls u)) by (rewrite Eu; intros; simpl; tauto).
  rewrite N, (is_on_tr u u' s s' (rf r) N children_rn formT_rn same_rn I),
    (off_tr u u' s s' (rf r) N children_rn formT_rn I). reflexivity.
Qed.
Lemma eval_rn t : eval u' s' (rtree (rf r) t) = option_map (option_map (map (rrel (rf r)))) (eval u s t).
Proof.
  induction t as [l| |lit c y IHy n IHn|bl]; simpl; auto.
  2: { assert (S : forall b, says u' s' (rblock (rf r) b) = says u s b).
       { intros b. unfold says, rblock. cbn [fst snd]. f_equal. rewrite map_map. apply map_ext. intros [a p].
         apply atom_rn. }
       assert (forallb (decided u' s') (map (rblock (rf r)) bl) = forallb (decided u s) bl) as ->.
       { induction bl as [|b l IH]; cbn [map forallb]; auto. unfold decided at 1 3. rewrite S, IH. reflexivity. }
       destruct (forallb (decided u s) bl); cbn [option_map]; auto. f_equal.
       assert (M : forall l, filter (agrees u' s') (map (rblock (rf r)) l) = map (rblock (rf r)) (filter (agrees u s) l)).
       { intros l. induction l as [|b l IHl]; [reflexivity|]. cbn [map filter].
         assert (A : agrees u' s' (rblock (rf r) b) = agrees u s b) by (unfold agrees; rewrite S; reflexivity).
         rewrite A. destruct (agrees u s b); cbn [map]; rewrite IHl; reflexivity. }
       pose proof (M bl) as F.
       rewrite F. set (m := filter (agrees u s) bl).
       assert (O : one_of (map (rblock (rf r)) m) = option_map (rblock (rf r)) (one_of m)).
       { unfold one_of. cbv zeta.
         assert (Fi : filter (fun b => fst (fst b)) (map (rblock (rf r)) m)
                      = map (rblock (rf r)) (filter (fun b => fst (fst b)) m)).
         { induction m as [|b l IH]; auto. cbn [map filter]. unfold rblock at 1. cbn [fst].
           destruct (fst (fst b)); cbn [map]; rewrite IH; reflexivity. }
         rewrite Fi. destruct (filter (fun b => fst (fst b)) m) as [|a [|a2 g]]; cbn [map]; try reflexivity; destruct m as [|b [|b2 l]]; reflexivity. }
       unfold gives. rewrite O. destruct (one_of m) as [b|]; [|reflexivity]; unfold rblock; cbn [option_map snd]; try (destruct (snd b); reflexivity). }
  assert (map (atom u' s' lit) (map (fun p => (rf r (fst p), snd p)) c) = map (atom u s lit) c) as ->.
  { rewrite map_map. apply map_ext. intros [a p]. cbn [fst snd]. apply atom_rn. }
  rewrite IHy, IHn. destruct (conj3 _) as [[]|]; auto.
Qed.
Lemma added_rn q : added u' s' (rreq r q) = map (rrel (rf r)) (added u s q).
Proof.
  unfold added, rreq; simpl. rewrite (R_yes _ _ _ _ _ R), (R_no _ _ _ _ _ R), eval_rn, map_app. f_equal.
  - destruct (yesb s (rid q)); auto. destruct (eval u s (body q)) as [[l|]|]; auto.
  - destruct (nob s (rid q)); auto. destruct (nocase q); auto.
Qed.
Lemma rels_rn : rels u' s' = map (rrel (rf r)) (rels u s).
Proof.
  unfold rels. rewrite map_app.
  assert (text u' = map (rrel (rf r)) (text u)) as -> by (rewrite Eu; reflexivity).
  assert (reqs u' = map (rreq r) (reqs u)) as -> by (rewrite Eu; reflexivity).
  f_equal. induction (reqs u) as [|q l IH]; [reflexivity|]. cbn [flat_map map].
  rewrite map_app, IH, added_rn. reflexivity.
Qed.
Lemma find_rkid (p p' : nat * nat * nat -> bool) l : (forall e, p' (rkid (rf r) e) = p e) ->
  List.find p' (map (rkid (rf r)) l) = option_map (rkid (rf r)) (List.find p l).
Proof. intros H. induction l as [|e l IH]; simpl; auto. rewrite H. destruct (p e); auto. Qed.
Lemma kid_rn a i : kid u' (rf r a) i = option_map (rf r) (kid u a i).
Proof.
  unfold kid. rewrite Eu. simpl.
  rewrite (find_rkid (fun e => (fst (fst e) =? a) && (snd (fst e) =? i))).
  - destruct (List.find _ (kids u)); reflexivity.
  - intros [[x j] y]; simpl. rewrite finj. reflexivity.
Qed.
Lemma ckid_rn a i : ckid u' s' (rf r a) i = option_map (rf r) (ckid u s a i).
Proof.
  unfold ckid. rewrite Eu. simpl.
  rewrite (find_rkid (fun e => (rep s (fst (fst e)) =? rep s a) && (snd (fst e) =? i))).
  - destruct (List.find _ (kids u)); reflexivity.
  - intros [[x j] y]; simpl. f_equal. apply eqb_iff, (R_same _ _ _ _ _ R).
Qed.
Lemma refk_rn a : refk s' (rf r a) = refk s a.
Proof. unfold refk. rewrite formT_rn. reflexivity. Qed.
Lemma nonref_rn a : nonref s' (rf r a) = nonref s a.
Proof. unfold nonref. rewrite formT_rn. reflexivity. Qed.
Lemma refrule_rn a b : refrule u' s' (rf r a) (rf r b) = map (rupd r) (refrule u s a b).
Proof.
  unfold refrule. rewrite !refk_rn. destruct (refk s a) as [ka|]; auto. destruct (refk s b) as [kb|]; auto.
  rewrite !kid_rn. destruct (kid u a 0) as [a0|], (kid u b 0) as [b0|]; simpl; auto.
  destruct ka, kb; rewrite ?formT_rn; auto.
  - destruct (formT s b0); auto. destruct (_ || _); auto.
  - destruct (formT s a0) as [[]|]; auto. rewrite kid_rn. destruct (kid u a0 0); auto.
Qed.
Lemma rule_rn x : rule u' s' (rrel (rf r) x) = map (rupd r) (rule u s x).
Proof.
  destruct x; simpl; auto.
  - rewrite !litn_rn, !nonref_rn. destruct (_ || _); auto using refrule_rn.
  - rewrite litn_rn. destruct (litn u s a); auto.
Qed.
Lemma map_flat_map {A B C} (f : B -> C) (g : A -> list B) l : map f (flat_map g l) = flat_map (fun x => map f (g x)) l.
Proof. induction l as [|a l IH]; simpl; auto. rewrite map_app, IH. reflexivity. Qed.
Lemma flat_map_map {A B C} (f : A -> B) (g : B -> list C) l : flat_map g (map f l) = flat_map (fun x => g (f x)) l.
Proof. induction l as [|a l IH]; simpl; auto. rewrite IH. reflexivity. Qed.
Lemma enabled_rn : enabled u' s' = map (rupd r) (enabled u s).
Proof.
  unfold enabled. rewrite !map_app. f_equal; [|f_equal].
  - rewrite rels_rn, flat_map_map, map_flat_map. apply flat_map_ext. apply rule_rn.
  - unfold cong. assert (kids u' = map (rkid (rf r)) (kids u)) as -> by (rewrite Eu; reflexivity).
    rewrite flat_map_map, map_flat_map. apply flat_map_ext. intros [[x i] y]; simpl. rewrite ckid_rn.
    destruct (ckid u s x i); auto.
  - assert (reqs u' = map (rreq r) (reqs u)) as -> by (rewrite Eu; reflexivity).
    rewrite flat_map_map, map_flat_map. apply flat_map_ext. intros q. unfold fire. simpl. rewrite eval_rn.
    destruct (eval u s (body q)) as [[l|]|]; auto.
Qed.
Lemma is_br_rn a : is_br u' s' (rf r a) = is_br u s a.
Proof.
  unfold is_br. rewrite rels_rn. induction (rels u s) as [|x l IH]; simpl; auto. rewrite IH. f_equal.
  destruct x; simpl; auto. apply eq_true_iff_eq. rewrite !Nat.eqb_eq. split; [|congruence].
  intros H. apply (f_equal (rg r)) in H. rewrite !(r_gf _ _ G) in H. exact H.
Qed.
Lemma in_written_rn b : in_written u' s' (rf r b) = in_written u s b.
Proof.
  unfold in_written. rewrite rels_rn. induction (rels u s) as [|x l IH]; simpl; auto. rewrite IH. f_equal.
  destruct x; simpl; auto. apply same_rn.
Qed.
Lemma bare_rn : bare_upds u' s' = map (rupd r) (bare_upds u s).
Proof.
  unfold bare_upds. rewrite rels_rn, flat_map_map, map_flat_map. apply flat_map_ext. intros []; auto. cbn [rrel].
  rewrite map_app, det_rn, is_br_rn, in_written_rn. f_equal.
  - rewrite !refk_rn, !kid_rn. destruct (refk s a) as [[]|]; auto. destruct (refk s b) as [[]|]; auto.
    destruct (kid u a 0) as [a0|], (kid u b 0) as [b0|]; auto. cbn [option_map]. rewrite det_rn.
    destruct (det s b0); auto.
  - destruct (negb (det s a) && is_br u s a && in_written u s b)%bool; reflexivity.
Qed.
Lemma consistent_rn : consistent u' s' = consistent u s.
Proof.
  unfold consistent. assert (text u' = map (rrel (rf r)) (text u)) as -> by (rewrite Eu; reflexivity).
  induction (text u) as [|x l IH]; simpl; auto. rewrite IH. destruct x; simpl; auto. rewrite formT_rn. reflexivity.
Qed.
Lemma invoked_rn b : invoked (rblock (rf r) b) = invoked b.
Proof.
  unfold invoked, rblock. cbn [fst snd]. induction (snd (fst b)) as [|[a p] l IH]; cbn [map existsb fst snd]; auto.
  rewrite IH. reflexivity.
Qed.
Lemma root_rn b : root_of (rblock (rf r) b) = option_map (rf r) (root_of b).
Proof. unfold root_of, rblock. cbn [fst snd]. destruct (snd (fst b)); reflexivity. Qed.
Lemma pending_rn t : pending u' s' (rtree (rf r) t) = map (rblock (rf r)) (pending u s t).
Proof.
  induction t as [l| |lit c y IHy n IHn|bl]; try reflexivity. cbn [pending rtree].
  assert (map (atom u' s' lit) (map (fun p => (rf r (fst p), snd p)) c) = map (atom u s lit) c) as ->.
  { rewrite map_map. apply map_ext. intros [a p]. cbn [fst snd]. apply atom_rn. }
  destruct (conj3 _) as [[]|]; auto. destruct c as [|[a p] c]; [reflexivity|]. cbn [map fst snd].
  rewrite det_rn. destruct (det s a); auto.
Qed.
Lemma litbad_rn a g : litbad u' s' (rf r a) g = litbad u s a g.
Proof.
  unfold litbad. rewrite Eu. cbn [text rename]. induction (text u) as [|x l IH]; [reflexivity|].
  cbn [map existsb]. rewrite IH. destruct x; cbn [rrel]; try reflexivity. rewrite same_rn. reflexivity.
Qed.
Lemma refuted_rn b : refuted u' s' (rblock (rf r) b) = refuted u s b.
Proof.
  unfold refuted, rblock. cbn [fst snd]. induction (snd (fst b)) as [|[a p] l IH]; cbn [map existsb fst snd]; auto.
  rewrite atom_rn, IH, det_rn. destruct (atom u s true (a, p)) as [[]|]; auto; destruct p; auto;
    rewrite litbad_rn; reflexivity.
Qed.
Lemma left_rn q : left_ u' s' (rreq r q) = map (rblock (rf r)) (left_ u s q).
Proof.
  unfold left_. cbn [body rreq]. rewrite pending_rn. induction (pending u s (body q)) as [|b l IH]; [reflexivity|].
  cbn [map filter]. rewrite invoked_rn, root_rn, refuted_rn, IH.
  destruct (invoked b); [cbn [andb]|reflexivity]. destruct (root_of b) as [a|]; cbn [option_map]; auto.
  assert (searched s' (rf r a) = searched s a) as -> by (unfold searched; rewrite formT_rn; reflexivity).
  destruct (_ && _); reflexivity.
Qed.
Definition rpr (x : nat * form) := (rf r (fst x), snd x).
Definition rpn (x : nat * nat) := (rf r (fst x), rf r (snd x)).
Lemma forms_rn b : head_forms (rblock (rf r) b) = map rpr (head_forms b).
Proof.
  unfold head_forms, rblock, rpr. cbn [fst snd]. induction (snd (fst b)) as [|[a p] l IH]; [reflexivity|].
  cbn [map flat_map fst snd]. rewrite IH, map_app. destruct p; reflexivity.
Qed.
Definition rsl (x : nat * nat) := (fst x, rf r (snd x)).
Lemma slots_rn b : slots (rblock (rf r) b) = map rsl (slots b).
Proof.
  unfold slots, rblock, rsl. cbn [fst snd]. induction (snd (fst b)) as [|[a p] l IH]; [reflexivity|].
  cbn [map flat_map fst snd]. rewrite IH, map_app. destruct p; reflexivity.
Qed.
Lemma paired_rn : forall l seen, paired (map rsl seen) (map rsl l) = map rpn (paired seen l).
Proof.
  induction l as [|x l IH]; intros seen; [reflexivity|]. cbn [map paired].
  assert (F : List.find (fun y => fst y =? fst (rsl x)) (map rsl seen)
              = option_map rsl (List.find (fun y => fst y =? fst x) seen)).
  { induction seen as [|y m IHm]; [reflexivity|]. cbn [map List.find]. unfold rsl at 1 2. cbn [fst].
    destruct (fst y =? fst x); [reflexivity|]. exact IHm. }
  rewrite F. destruct (List.find _ seen); cbn [option_map].
  - cbn [map]. rewrite IH. reflexivity.
  - apply (IH (x :: seen)).
Qed.
Lemma sames_rn b : head_sames (rblock (rf r) b) = map rpn (head_sames b).
Proof. unfold head_sames. rewrite slots_rn. apply (paired_rn (slots b) []). Qed.
Lemma bounded_rn b : bounded (rblock (rf r) b) = bounded b.
Proof.
  unfold bounded, rblock. cbn [fst snd]. induction (snd (fst b)) as [|[a p] l IH]; cbn [map existsb fst snd]; auto.
  rewrite IH. reflexivity.
Qed.
Lemma nf_rn x y : nf_eqb (rpr x) (rpr y) = nf_eqb x y.
Proof. unfold nf_eqb, rpr. cbn [fst snd]. rewrite finj. reflexivity. Qed.
Lemma nn_rn x y : nn_eqb (rpn x) (rpn y) = nn_eqb x y.
Proof. unfold nn_eqb, rpn. cbn [fst snd]. rewrite !finj. reflexivity. Qed.
Lemma incl_rn {A} (g : A -> A) (e : A -> A -> bool) (H : forall x y, e (g x) (g y) = e x y) l m :
  forallb (fun x => existsb (e x) (map g m)) (map g l) = forallb (fun x => existsb (e x) m) l.
Proof.
  assert (X : forall x, existsb (e (g x)) (map g m) = existsb (e x) m).
  { intros x. induction m as [|y r0 IHm]; cbn [map existsb]; auto. rewrite H, IHm. reflexivity. }
  induction l as [|x l IH]; cbn [map forallb]; auto. rewrite IH, X. reflexivity.
Qed.
Lemma includes_rn i c : includes (rblock (rf r) i) (rblock (rf r) c) = includes i c.
Proof.
  unfold includes. rewrite bounded_rn, !forms_rn, !sames_rn, (incl_rn rpr nf_eqb nf_rn),
    (incl_rn rpn nn_eqb nn_rn). reflexivity.
Qed.
Lemma offering_rn q : offering u' s' (rreq r q) = map (rblock (rf r)) (offering u s q).
Proof.
  unfold offering. rewrite left_rn. set (m := left_ u s q).
  assert (X : forall c, existsb (fun i => fst (fst i) && includes i (rblock (rf r) c)) (map (rblock (rf r)) m)
                      = existsb (fun i => fst (fst i) && includes i c) m).
  { intros c. induction m as [|i l IH]; cbn [map existsb]; auto. rewrite includes_rn, IH. reflexivity. }
  assert (F : forall l, filter (fun c => fst (fst c)
                   || negb (existsb (fun i => fst (fst i) && includes i c) (map (rblock (rf r)) m)))
                 (map (rblock (rf r)) l)
              = map (rblock (rf r)) (filter (fun c => fst (fst c)
                   || negb (existsb (fun i => fst (fst i) && includes i c) m)) l)).
  { induction l as [|c l IH]; [reflexivity|]. cbn [map filter]. rewrite X, IH.
    change (fst (fst (rblock (rf r) c))) with (fst (fst c)). destruct (_ || _); reflexivity. }
  apply F.
Qed.
Lemma list_rn {A} (g : A -> A) (e : A -> A -> bool) (H : forall x y, e (g x) (g y) = e x y) :
  forall l m, list_eqb e (map g l) (map g m) = list_eqb e l m.
Proof. induction l as [|x l IH]; intros [|y m]; cbn [map list_eqb]; auto. rewrite H, IH. reflexivity. Qed.
Lemma one_type_rn b c : one_type (rblock (rf r) b) (rblock (rf r) c) = one_type b c.
Proof. unfold one_type. rewrite !forms_rn, !sames_rn, (list_rn rpr nf_eqb nf_rn), (list_rn rpn nn_eqb nn_rn). reflexivity. Qed.
Lemma all_one_rn b l : forallb (one_type (rblock (rf r) b)) (map (rblock (rf r)) l) = forallb (one_type b) l.
Proof. induction l as [|c l IH]; cbn [map forallb]; auto. rewrite one_type_rn, IH. reflexivity. Qed.
Lemma unfired_rn q : unfired s' (rreq r q) = unfired s q.
Proof. unfold unfired. cbn [rid rreq]. rewrite (R_yes _ _ _ _ _ R), (R_no _ _ _ _ _ R). reflexivity. Qed.
Lemma IW_of_rn q : IW_of u' s' (rreq r q) = map (rupd r) (IW_of u s q).
Proof.
  unfold IW_of. rewrite unfired_rn, offering_rn. destruct (unfired s q); auto.
  destruct (offering u s q) as [|b l]; [reflexivity|]. cbn [map]. rewrite all_one_rn.
  destruct (forallb _ l); [|reflexivity]. unfold make_one. rewrite forms_rn, sames_rn, map_app, !map_map.
  reflexivity.
Qed.
Lemma contested_rn q : contested_of u' s' (rreq r q) = map (rf r) (contested_of u s q).
Proof.
  unfold contested_of. rewrite unfired_rn, offering_rn. destruct (unfired s q); auto.
  destruct (offering u s q) as [|b l]; [reflexivity|]. cbn [map]. rewrite all_one_rn.
  destruct (forallb _ l); [reflexivity|]. rewrite root_rn. destruct (root_of b); reflexivity.
Qed.
End Ren.

(* ------------------------------------------------------------------ the renamed unit, and back *)
Lemma renames_inv u r : renames u r -> renames (rename r u) (inv r).
Proof.
  intros G. split; simpl.
  - apply (r_fg u r G).
  - apply (r_gf u r G).
  - apply (r_hk u r G).
  - apply (r_kh u r G).
  - intros a H. apply (g_out u r G a H).
  - intros q. assert (E : nq (rename r u) = nq u).
    { unfold nq. f_equal. simpl. rewrite map_map. simpl. rewrite <- map_map. apply (r_max u r G). }
    rewrite E. apply (k_lt u r G).
  - rewrite !map_map. simpl.
    transitivity (list_max (map rid (reqs u))).
    + f_equal. apply map_ext. intros q. apply (r_kh u r G).
    + symmetry. rewrite <- (r_max u r G), map_map. reflexivity.
Qed.
Lemma nq_rename u r : renames u r -> nq (rename r u) = nq u.
Proof.
  intros G. unfold nq. f_equal. simpl. rewrite map_map. simpl. rewrite <- map_map. apply (r_max u r G).
Qed.

(* a descriptor whose length number is that of a class *)
Definition canon (s : state) (d : desc) : Prop := match dr d with RArr (Lclass n) => rep s n = n | _ => True end.
Lemma J_from K j : J K = JOk j -> dr j = RUnk \/ dr j = ROther \/ exists d, In d K /\ dr d = dr j.
Proof.
  destruct K as [|d K0]; [discriminate|]. rewrite J_unfold.
  repeat (match goal with |- context [if ?b then JUndef else _] => destruct b; [discriminate|] end).
  destruct (List.find _ (d :: K0)) as [p|] eqn:F.
  - destruct (forallb _ _); [|discriminate]. intros H. inversion H; subst; simpl.
    apply find_some in F. right. right. exists p. split; [apply F|auto].
  - intros H. inversion H; subst; simpl. unfold jrho. destruct (jkind _); auto.
    destruct (lens (d :: K0)) as [|l m] eqn:L.
    + destruct (existsb _ _); auto.
    + right. right. assert (I : In l (lens (d :: K0))) by (rewrite L; left; auto).
      apply in_lens in I. destruct I as (x & I & _ & E). exists x. split; auto.
Qed.
Lemma J_canon s K d : (forall x, In x K -> canon s x) -> J K = JOk d -> canon s d.
Proof.
  intros H E. unfold canon. destruct (J_from K d E) as [->|[->|(x & I & Q)]]; auto. rewrite <- Q. apply H; auto.
Qed.
Lemma descof_canon u s b d : wf u s -> In d (descof u s b) -> canon s d.
Proof.
  intros W. unfold descof. destruct (formT s b) as [[]|]; try contradiction. intros [<-|[]]. unfold canon. cbn [dr].
  assert (Q : match status u s (ckid u s b 0) with RArr (Lclass n) => rep s n = n | _ => True end).
  { unfold status. destruct (ckid u s b 0) as [y|]; auto. destruct (formT s y) as [[]|]; auto.
    destruct (ckid u s y 1) as [l|].
    - destruct (formT s l) as [[]|]; auto; apply (wf_idem _ _ W).
    - apply (rep_out u s _ W). auto. }
  destruct k; auto. destruct (status u s (ckid u s b 0)); simpl; auto.
Qed.
(* what holds of the determined sources and passes through J holds of sol *)
Lemma sol_keeps (P : desc -> Prop) u s F c :
  (forall b d, In d (descof u s b) -> P d) -> (forall K j, (forall x, In x K -> P x) -> J K = JOk j -> P j) ->
  forall n x r, (forall a d, In d (look x a) -> P d) -> sol_iter n u s F c x = Done r ->
  forall a d, In d (look r a) -> P d.
Proof.
  intros D Jp n. induction n as [|n IH]; intros x r Hx E; [discriminate|]. simpl in E.
  destruct (sol_step u s F x c) as [y|] eqn:S; [|discriminate]. destruct (sigma_eqb x y).
  - inversion E; subst; auto.
  - apply (IH y r); auto. apply sol_step_spec in S. destruct S as [-> _]. intros a d I.
    rewrite look_map in I. destruct (mem a c); [|destruct I]. unfold val in I.
    destruct (J (members u s F x a)) as [| |j] eqn:Jx; [destruct I | destruct I | destruct I as [<-|[]]].
    apply (Jp (members u s F x a)); [|exact Jx]. intros m Im. unfold members in Im. apply in_flat_map in Im.
    destruct Im as (b & _ & Im). apply in_app_or in Im. destruct Im as [Im|Im]; eauto.
Qed.
Lemma sol_canon u s r : wf u s -> sol u s = Done r -> forall a d, In d (look r a) -> canon s d.
Proof.
  intros W E. unfold sol in E. eapply (sol_keeps (canon s)); [| |  |exact E].
  - intros b d. apply descof_canon; auto.
  - apply J_canon.
  - intros a d I. rewrite bot_look in I. destruct I.
Qed.

Section Run.
Variables (u : unit_) (r : renaming).
Hypothesis G : renames u r.
Let u' := rename r u.
Let T := tr (nn u) (nq u) r.
Let B := tr (nn u) (nq u) (inv r).
Let Hn : nn u' = nn u := eq_refl.
Let Hq : nq u' = nq u := nq_rename u r G.

Lemma R_T s : wf u s -> rel_ u u' r s (T s).
Proof. apply (R_tr u u' r Hn Hq G). Qed.
(* a relation read the other way *)
Lemma R_swap s s' : rel_ u u' r s s' -> rel_ u' u (inv r) s' s.
Proof.
  intros [W W' S F Y N]. split; auto; simpl.
  - intros a b. specialize (S (rg r a) (rg r b)). rewrite !(r_fg u r G) in S. tauto.
  - intros a. specialize (F (rg r a)). rewrite (r_fg u r G) in F. auto.
  - intros q. specialize (Y (rk r q)). rewrite (r_hk u r G) in Y. auto.
  - intros q. specialize (N (rk r q)). rewrite (r_hk u r G) in N. auto.
Qed.
Lemma R_B t : wf u' t -> rel_ u u' r (B t) t.
Proof.
  intros W.
  assert (H : rel_ u' u (inv r) t (B t)).
  { pose proof (R_tr u' u (inv r) (eq_sym Hn) (eq_sym Hq) (renames_inv u r G) t W) as Q.
    rewrite Hq in Q. exact Q. }
  destruct H as [W1 W2 S F Y N]. split; auto; simpl in *.
  - intros a b. specialize (S (rf r a) (rf r b)). rewrite !(r_gf u r G) in S. tauto.
  - intros a. specialize (F (rf r a)). rewrite (r_gf u r G) in F. auto.
  - intros q. specialize (Y (rh r q)). rewrite (r_kh u r G) in Y. auto.
  - intros q. specialize (N (rh r q)). rewrite (r_kh u r G) in N. auto.
Qed.
Lemma R_unique s t : rel_ u u' r s t -> t = T s.
Proof.
  intros A. pose proof (R_T s (R_wf _ _ _ _ _ A)) as C.
  apply (antisym u'); [apply (R_wf' _ _ _ _ _ A) | apply (R_wf' _ _ _ _ _ C) | |];
    eapply (le_rel u u' r G); eauto using le_refl.
Qed.
Lemma T_inj s t : wf u s -> wf u t -> T s = T t -> s = t.
Proof.
  intros Ws Wt E. pose proof (R_T s Ws) as A. pose proof (R_T t Wt) as C. rewrite E in A.
  apply (antisym u); auto;
    eapply (le_rel u' u (inv r) (renames_inv u r G)); eauto using R_swap, le_refl.
Qed.
Lemma T_eqb s t : wf u s -> wf u t -> state_eqb (T s) (T t) = state_eqb s t.
Proof.
  intros Ws Wt. apply eq_true_iff_eq. rewrite !state_eqb_eq. split; [apply T_inj; auto | congruence].
Qed.

Lemma apply_all_rn us s : wf u s -> Forall (fits u) us ->
  apply_all (map (rupd r) us) (T s) = option_map T (apply_all us s).
Proof.
  intros W F. pose proof (R_T s W) as R0. pose proof (R_wf' _ _ _ _ _ R0) as W'.
  assert (F' : Forall (fits u') (map (rupd r) us)).
  { apply Forall_forall. intros x I. apply in_map_iff in I. destruct I as (y & <- & I).
    rewrite Forall_forall in F. apply (fits_rel u u' r Hq G), F, I. }
  assert (Up : forall s1 s1' us1, rel_ u u' r s1 s1' -> Forall (holds s1) us1 -> Forall (holds s1') (map (rupd r) us1)).
  { intros s1 s1' us1 A H. apply Forall_forall. intros x I. apply in_map_iff in I. destruct I as (y & <- & I).
    rewrite Forall_forall in H.
    assert (Q : holds s1 y <-> holds s1' (rupd r y)) by (eapply holds_rel; eassumption). apply Q, H, I. }
  assert (Down : forall s1 s1' us1, rel_ u u' r s1 s1' -> Forall (holds s1') (map (rupd r) us1) -> Forall (holds s1) us1).
  { intros s1 s1' us1 A H. apply Forall_forall. intros x I. rewrite Forall_forall in H.
    assert (Q : holds s1 x <-> holds s1' (rupd r x)) by (eapply holds_rel; eassumption). apply Q, H, in_map, I. }
  assert (Back : forall v, apply_all (map (rupd r) us) (T s) = Some v ->
                 exists w, apply_all us s = Some w /\ le_st w (B v) /\ rel_ u u' r (B v) v).
  { intros v A. destruct (apply_all_ok _ _ _ _ W' A) as (Wv & L & H). pose proof (R_B v Wv) as RB.
    destruct (apply_all_min u us s (B v) W (R_wf _ _ _ _ _ RB)) as (w & E & Lw); auto.
    - eapply (le_rel u' u (inv r) (renames_inv u r G)); [apply R_swap, R0 | apply R_swap, RB | exact L].
    - eapply Down; eauto.
    - eauto. }
  destruct (apply_all us s) as [t|] eqn:A; simpl.
  - destruct (apply_all_ok _ _ _ _ W A) as (Wt & L & H). pose proof (R_T t Wt) as RT.
    destruct (apply_all_min u' (map (rupd r) us) (T s) (T t) W' (R_wf' _ _ _ _ _ RT)) as (v & E & Lv); auto.
    { eapply (le_rel u u' r G); eauto. } { eapply Up; eauto. }
    rewrite E. f_equal. destruct (Back v E) as (w & Ew & Lw & RB). assert (w = t) by congruence. subst w.
    destruct (apply_all_ok _ _ _ _ W' E) as (Wv & _ & _).
    apply (antisym u'); auto. { apply (R_wf' _ _ _ _ _ RT). }
    eapply (le_rel u u' r G); eauto.
  - destruct (apply_all (map (rupd r) us) (T s)) as [v|] eqn:E; auto.
    destruct (Back v eq_refl) as (w & Ew & _). congruence.
Qed.

Lemma step_with_rn us s : wf u s -> Forall (fits u) us ->
  step_with u' (map (rupd r) us) (T s) = res_map T (step_with u us s).
Proof.
  intros W F. unfold step_with. rewrite apply_all_rn by auto.
  destruct (apply_all us s) as [t|] eqn:A; simpl; auto.
  destruct (apply_all_ok _ _ _ _ W A) as (Wt & _ & _).
  rewrite (consistent_rn u u' r t (T t) (R_T t Wt) eq_refl). destruct (consistent u t); auto.
Qed.
Lemma pos_rn s : wf u s -> pos u' (T s) = res_map T (pos u s).
Proof.
  intros W. unfold pos. rewrite (enabled_rn u u' r G s (T s) (R_T s W) eq_refl).
  apply step_with_rn; auto using enabled_fits.
Qed.
Lemma bare_step_rn s : wf u s -> bare u' (T s) = res_map T (bare u s).
Proof.
  intros W. unfold bare. rewrite (bare_rn u u' r G s (T s) (R_T s W) eq_refl).
  apply step_with_rn; auto using bare_fits.
Qed.
Lemma fuel_rn : fuel u' = fuel u.
Proof. unfold fuel. rewrite Hq. reflexivity. Qed.

Lemma iter_rn (f g : state -> res state) : good u f -> (forall s, wf u s -> g (T s) = res_map T (f s)) ->
  forall n s, wf u s -> iter n g (T s) = res_map T (iter n f s).
Proof.
  intros Gf E n. induction n as [|n IH]; intros s W; auto. simpl. rewrite (E s W).
  destruct (Gf s W) as [_ H]. destruct (f s) as [t| |] eqn:F; auto. simpl.
  destruct (H t eq_refl) as [Wt _]. rewrite (T_eqb s t W Wt). destruct (state_eqb s t); auto.
Qed.
Lemma posfix_rn s : wf u s -> posfix u' (T s) = res_map T (posfix u s).
Proof. intros W. unfold posfix. rewrite fuel_rn. apply iter_rn; auto using good_pos, pos_rn. Qed.
Lemma cl_rn s : wf u s -> cl u' (T s) = res_map T (cl u s).
Proof.
  intros W. unfold cl. rewrite fuel_rn. apply iter_rn; auto using good_clstep.
  intros x Wx. rewrite (posfix_rn x Wx). destruct (good_posfix u x Wx) as [_ H].
  destruct (posfix u x) as [y| |] eqn:P; auto. simpl. apply bare_step_rn. apply H; auto.
Qed.
Lemma then_cl_rn us s : wf u s -> Forall (fits u) us ->
  then_cl u' (map (rupd r) us) (T s) = res_map T (then_cl u us s).
Proof.
  intros W F. unfold then_cl. rewrite step_with_rn by auto.
  destruct (good_step_with u (fun _ => us) s W) as [_ H].
  destruct (step_with u us s) as [x| |] eqn:Q; auto. simpl. apply cl_rn. apply H; auto.
Qed.

(* ---- conclusions that say the same in every state above s *)
Definition up (s : state) (x y : upd) : Prop :=
  x = y \/ exists a b p, x = UForm a p /\ y = UForm b p /\ a < nn u /\ b < nn u /\ rep s a = rep s b.
Lemma up_holds s t x y : wf u' s -> wf u' t -> le_st s t -> up s x y -> (holds t x <-> holds t y).
Proof.
  intros Ws Wt L [->|(a & b & p & -> & -> & Ha & Hb & E)]; [tauto|]. simpl.
  rewrite (wf_cls _ _ Wt), Hn. unfold formT. rewrite (le_same _ _ L a b E). tauto.
Qed.
Lemma apply_all_up us vs s : wf u' s ->
  (forall x, In x us -> exists y, In y vs /\ up s x y) -> (forall y, In y vs -> exists x, In x us /\ up s x y) ->
  Forall (fits u') us -> Forall (fits u') vs -> apply_all us s = apply_all vs s.
Proof.
  intros W A C Fu Fv.
  assert (H : forall t, wf u' t -> le_st s t -> (Forall (holds t) us <-> Forall (holds t) vs)).
  { intros t Wt L. rewrite !Forall_forall. split; intros H x I.
    - destruct (C x I) as (y & Iy & U). apply (up_holds s t y x W Wt L U). auto.
    - destruct (A x I) as (y & Iy & U). apply (up_holds s t x y W Wt L U). auto. }
  destruct (apply_all us s) as [t|] eqn:E.
  - destruct (apply_all_ok _ _ _ _ W E) as (Wt & L & Ht). apply (H t Wt L) in Ht.
    destruct (apply_all_min u' vs s t W Wt L Ht Fv) as (t' & E' & L'). rewrite E'.
    destruct (apply_all_ok _ _ _ _ W E') as (Wt' & L2 & Ht'). apply (H t' Wt' L2) in Ht'.
    destruct (apply_all_min u' us s t' W Wt' L2 Ht' Fu) as (t'' & E'' & L''). assert (t'' = t) by congruence.
    subst t''. f_equal. apply (antisym u'); auto.
  - destruct (apply_all vs s) as [t|] eqn:E'; auto.
    destruct (apply_all_ok _ _ _ _ W E') as (Wt & L & Ht). apply (H t Wt L) in Ht.
    destruct (apply_all_min u' us s t W Wt L Ht Fu) as (t' & E2 & _). congruence.
Qed.
Lemma then_cl_up us vs s : wf u' s ->
  (forall x, In x us -> exists y, In y vs /\ up s x y) -> (forall y, In y vs -> exists x, In x us /\ up s x y) ->
  Forall (fits u') us -> Forall (fits u') vs -> then_cl u' us s = then_cl u' vs s.
Proof.
  intros W A C Fu Fv. unfold then_cl, step_with. rewrite (apply_all_up us vs s W A C Fu Fv). reflexivity.
Qed.
Lemma fits_map us : Forall (fits u) us -> Forall (fits u') (map (rupd r) us).
Proof.
  intros F. apply Forall_forall. intros x I. apply in_map_iff in I. destruct I as (y & <- & I).
  rewrite Forall_forall in F. apply (fits_rel u u' r Hq G), F, I.
Qed.

(* ------------------------------------------------------------------ item 2 *)
Section Items.
Variable s : state.
Hypothesis W : wf u s.
Let s' := T s.
Let R : rel_ u u' r s s' := R_T s W.
Let W' : wf u' s' := R_wf' _ _ _ _ _ R.
(* the least node of the renamed class *)
Definition phi (n : nat) : nat := rep s' (rf r n).
Definition isR (a : nat) : Prop := a < nn u /\ rep s a = a.

Lemma phi_eq a b : phi a = phi b <-> rep s a = rep s b.
Proof. apply (R_same _ _ _ _ _ R). Qed.
Lemma phi_rep a : phi (rep s a) = phi a.
Proof. apply phi_eq. apply (wf_idem _ _ W). Qed.
Lemma phi_inj a b : isR a -> isR b -> phi a = phi b -> a = b.
Proof. intros [_ A] [_ C] H. apply phi_eq in H. congruence. Qed.
Lemma phi_lt a : a < nn u -> phi a < nn u.
Proof. intros H. apply (rep_lt u' s' _ W'). apply (proj2 (f_lt u u' r Hn Hq G a)), H. Qed.
Lemma formT_phi a : formT s' (phi a) = formT s a.
Proof.
  unfold phi. transitivity (formT s' (rf r a)).
  - unfold formT. rewrite (wf_idem _ _ W'). reflexivity.
  - apply (formT_rn u u' r s s' R).
Qed.
Lemma det_phi a : det s' (phi a) = det s a.
Proof. unfold det. rewrite formT_phi. reflexivity. Qed.
Lemma ckid_phi a i : ckid u' s' (phi a) i = option_map (rf r) (ckid u s a i).
Proof.
  transitivity (ckid u' s' (rf r a) i).
  - unfold ckid, phi. rewrite (wf_idem _ _ W'). reflexivity.
  - apply (ckid_rn u u' r s s' R eq_refl).
Qed.
Lemma reps_isR a : In a (reps u s) <-> isR a.
Proof.
  unfold reps, nodes, isR, isrep. rewrite filter_In, in_seq, Nat.eqb_eq. intuition lia.
Qed.
Lemma reps_phi b : In b (reps u' s') <-> exists a, isR a /\ b = phi a.
Proof.
  assert (E : In b (reps u' s') <-> b < nn u /\ rep s' b = b).
  { unfold reps, nodes, isrep. rewrite filter_In, in_seq, Nat.eqb_eq, Hn. intuition lia. }
  rewrite E. split.
  - intros [L Q]. exists (rep s (rg r b)).
    assert (Lg : rg r b < nn u) by (apply (proj2 (g_lt u u' r Hn Hq G b)), L).
    split; [split; [apply (rep_lt u s _ W Lg) | apply (wf_idem _ _ W)]|].
    rewrite phi_rep. unfold phi. rewrite (r_fg u r G). auto.
  - intros (a & [L _] & ->). split; [apply phi_lt; auto | apply (wf_idem _ _ W')].
Qed.

Definition rlen (l : len) : len := match l with Lclass n => Lclass (phi n) | v => v end.
Definition rho_ (x : rho) : rho := match x with RArr l => RArr (rlen l) | v => v end.
Definition rd (d : desc) : desc := Desc (dt d) (dm d) (dk d) (rho_ (dr d)).
Lemma rd_LE d e : LE d e -> LE (rd d) (rd e).
Proof.
  intros [A C D E K]. constructor; simpl; auto. destruct (dk d), (dk e); auto.
  - destruct K as [K|[K P]]; [left; congruence|]. right. rewrite K. split; auto. destruct (dr e); auto.
  - destruct K as [[K|K] L]; rewrite L; split; auto; [left; rewrite K; auto|]. right. destruct (dr d); auto.
  - congruence.
Qed.
Lemma status_phi a0 : status u' s' (option_map (rf r) a0) = rho_ (status u s a0).
Proof.
  unfold status. destruct a0 as [x|]; cbn [option_map]; auto. rewrite (formT_rn u u' r s s' R).
  destruct (formT s x) as [[]|]; auto. rewrite (ckid_rn u u' r s s' R eq_refl).
  cbn [rho_]. f_equal. destruct (ckid u s x 1) as [l|]; cbn [option_map rlen].
  - rewrite (formT_rn u u' r s s' R). destruct (formT s l) as [[]|]; cbn [rlen]; try reflexivity;
      f_equal; symmetry; apply phi_rep.
  - f_equal. unfold phi. rewrite Hn, (r_out u r G (nn u)) by auto.
    symmetry. apply (rep_out u' s'); auto.
Qed.
Lemma descof_phi b : descof u' s' (phi b) = map rd (descof u s b).
Proof.
  unfold descof. rewrite formT_phi. destruct (formT s b) as [[]|]; auto. rewrite ckid_phi, status_phi.
  cbn [map]. unfold rd. cbn [dt dm dk dr]. destruct k; auto. destruct (status u s (ckid u s b 0)); auto.
Qed.

(* the flows between classes *)
Lemma flows_phi : flows u' s' = map (fun p => (phi (fst p), phi (snd p))) (flows u s).
Proof.
  unfold flows. rewrite (rels_rn u u' r s s' R eq_refl), flat_map_map, map_flat_map. apply flat_map_ext.
  intros []; auto. cbn [rrel]. rewrite (same_rn u u' r s s' R). destruct (same s a b); auto. cbn [map fst snd].
  rewrite !phi_rep. reflexivity.
Qed.
Lemma flows_isR a b : In (a, b) (flows u s) -> rep s a = a /\ rep s b = b.
Proof.
  unfold flows. rewrite in_flat_map. intros ([] & _ & I); try contradiction.
  destruct (same s a0 b0); [contradiction|]. destruct I as [I|[]]. inversion I; split; apply (wf_idem _ _ W).
Qed.
Lemma sources_phi a : rep s a = a -> sources (flows u' s') (phi a) = map phi (sources (flows u s) a).
Proof.
  intros A. rewrite flows_phi. unfold sources.
  assert (H : forall p, In p (flows u s) -> rep s (snd p) = snd p).
  { intros [x y] I. apply (flows_isR x y I). }
  induction (flows u s) as [|[x y] l IH]; auto. cbn [map filter fst snd].
  assert (Q : (phi y =? phi a) = (y =? a)).
  { apply eq_true_iff_eq. rewrite !Nat.eqb_eq, phi_eq, A.
    pose proof (H (x, y) (or_introl eq_refl)) as Y. cbn [snd] in Y. rewrite Y. reflexivity. }
  rewrite Q. destruct (y =? a); cbn [map fst]; rewrite IH by (intros p I; apply H; right; auto); reflexivity.
Qed.
Lemma sources_reps a b : In b (sources (flows u s) a) -> rep s b = b.
Proof.
  unfold sources. rewrite in_map_iff. intros ([x y] & <- & I). apply filter_In in I. destruct I as [I _].
  apply (flows_isR x y I).
Qed.

(* ---- candidates: the same classes *)
Definition corr (c c' : list nat) : Prop :=
  (forall a, In a c -> isR a) /\ (forall b, In b c' <-> exists a, In a c /\ b = phi a).
Lemma corr_mem c c' a : corr c c' -> rep s a = a -> mem (phi a) c' = mem a c.
Proof.
  intros [A C] Ra. apply eq_true_iff_eq. rewrite !mem_In, C. split.
  - intros (x & I & E). apply phi_eq in E. destruct (A x I) as [_ Rx]. assert (a = x) by congruence.
    subst; auto.
  - intros I. eauto.
Qed.
Lemma corr_filter c c' (p p' : nat -> bool) : corr c c' -> (forall a, isR a -> p' (phi a) = p a) ->
  corr (filter p c) (filter p' c').
Proof.
  intros [A C] E. split.
  - intros a I. apply filter_In in I. apply A, I.
  - intros b. rewrite filter_In, C. split.
    + intros [(a & I & ->) P]. exists a. split; auto. apply filter_In. split; auto. rewrite <- E; auto.
    + intros (a & I & ->). apply filter_In in I. destruct I as [I P]. split; [exists a; split; auto|]. rewrite E; auto.
Qed.
Lemma corr_reps : corr (reps u s) (reps u' s').
Proof.
  split; [intros a; apply reps_isR|]. intros b. rewrite reps_phi. split; intros (a & I & E); exists a;
    split; auto; apply reps_isR; auto.
Qed.
Lemma cnd_step_corr c c' : corr c c' ->
  corr (cnd_step u s (flows u s) c) (cnd_step u' s' (flows u' s') c').
Proof.
  intros C. unfold cnd_step. apply corr_filter; [apply corr_reps|]. intros a [L Ra].
  rewrite (sources_phi a Ra). f_equal; [f_equal; f_equal|].
  - apply det_phi.
  - transitivity (litn u' s' (rf r a)).
    + unfold litn, same, phi. rewrite (wf_idem _ _ W'). reflexivity.
    + apply (litn_rn u u' r s s' R eq_refl).
  - pose proof (sources_reps a) as SR. induction (sources (flows u s) a) as [|x l IH]; auto.
    cbn [map existsb]. rewrite IH by (intros b I; apply SR; right; auto). f_equal. rewrite det_phi.
    f_equal. apply corr_mem; auto. apply SR. left; auto.
Qed.
Lemma reps_length : length (reps u' s') = length (reps u s).
Proof.
  assert (ND : forall v t, NoDup (reps v t)) by (intros; apply NoDup_filter, seq_NoDup).
  assert (Q : forall b, In b (map phi (reps u s)) <-> In b (reps u' s')).
  { intros b. rewrite in_map_iff, reps_phi. split.
    - intros (a & E & I). exists a. split; auto. apply reps_isR; auto.
    - intros (a & I & E). exists a. split; auto. apply reps_isR; auto. }
  assert (N : NoDup (map phi (reps u s))).
  { assert (M : forall l, NoDup l -> (forall a, In a l -> isR a) -> NoDup (map phi l)).
    { intros l D. induction D as [|a l NI D IH]; intros H; simpl; constructor.
      - rewrite in_map_iff. intros (b & E & I). apply NI. assert (b = a); [|subst; auto].
        apply phi_inj; auto; apply H; [right|left]; auto.
      - apply IH. intros b I. apply H. right; auto. }
    apply M; auto. intros a; apply reps_isR. }
  rewrite <- (length_map phi (reps u s)). apply Nat.le_antisymm; apply NoDup_incl_length; auto.
  - intros b I. apply Q; auto.
  - intros b I. apply Q; auto.
Qed.
Lemma cnd_corr : corr (cnd u s (flows u s)) (cnd u' s' (flows u' s')).
Proof.
  unfold cnd. rewrite reps_length. induction (S (length (reps u s))) as [|n IH]; simpl.
  - split; [intros a []|]. intros b. split; [intros []|intros (a & [] & _)].
  - apply cnd_step_corr, IH.
Qed.
Lemma waited_phi a : isR a -> mem (phi a) (waited u' s') = mem a (waited u s).
Proof.
  intros [La Ra].
  assert (UF : forall q, unfired s' (rreq r q) = unfired s q).
  { intros q. unfold unfired. cbn [rid rreq]. rewrite (R_yes _ _ _ _ _ R), (R_no _ _ _ _ _ R). reflexivity. }
  apply eq_true_iff_eq. rewrite !mem_In. unfold waited. rewrite !in_map_iff. split.
  - intros (q' & Q & I). apply filter_In in I. destruct I as [I P]. cbn [reqs rename u'] in I.
    apply in_map_iff in I. destruct I as (q & <- & I). exists q. split; [|apply filter_In; split; auto; rewrite <- UF; auto].
    cbn [subj rreq] in Q. apply (R_same _ _ _ _ _ R) in Q. congruence.
  - intros (q & Q & I). apply filter_In in I. destruct I as [I P]. exists (rreq r q). split.
    + cbn [subj rreq]. apply (R_same _ _ _ _ _ R). congruence.
    + apply filter_In. split; [cbn [reqs rename u']; apply in_map; auto|rewrite UF; auto].
Qed.
Lemma wt_step_corr c c' w w' : corr c c' -> corr w w' ->
  corr (wt_step u s (flows u s) c w) (wt_step u' s' (flows u' s') c' w').
Proof.
  intros C W0. unfold wt_step. apply corr_filter; [exact C|]. intros a [L Ra].
  rewrite (waited_phi a (conj L Ra)). f_equal. rewrite flows_phi.
  assert (H : forall p, In p (flows u s) -> rep s (fst p) = fst p /\ rep s (snd p) = snd p).
  { intros [x y] I. apply (flows_isR x y I). }
  induction (flows u s) as [|[x y] l IH]; auto. cbn [map existsb fst snd].
  rewrite IH by (intros p I; apply H; right; auto). f_equal.
  destruct (H (x, y) (or_introl eq_refl)) as [X Y]. cbn [fst snd] in X, Y. f_equal.
  - apply eq_true_iff_eq. rewrite !Nat.eqb_eq, phi_eq, X, Ra. reflexivity.
  - apply corr_mem; auto.
Qed.
Lemma wt_corr c c' : corr c c' -> corr (wt u s (flows u s) c) (wt u' s' (flows u' s') c').
Proof.
  intros C. unfold wt. rewrite reps_length. induction (S (length (reps u s))) as [|n IH]; simpl.
  - split; [intros a []|]. intros b. split; [intros []|intros (a & [] & _)].
  - apply wt_step_corr; assumption.
Qed.
Lemma corr_or c c' d d' : corr c c' -> corr d d' ->
  corr (match c with [] => d | n :: l => n :: l end) (match c' with [] => d' | n :: l => n :: l end).
Proof.
  intros C D. destruct c as [|a l], c' as [|b m]; auto.
  - destruct (proj1 (proj2 C b) (or_introl eq_refl)) as (x & [] & _).
  - assert (H : In (phi a) []) by (apply (proj2 C); exists a; split; [left|]; auto). destruct H.
Qed.
Lemma taken_corr : corr (taken u s (flows u s)) (taken u' s' (flows u' s')).
Proof.
  assert (Fi : corr (filter (fun a => forallb (det s) (sources (flows u s) a)) (cnd u s (flows u s)))
                    (filter (fun a => forallb (det s') (sources (flows u' s') a)) (cnd u' s' (flows u' s')))).
  { apply corr_filter; [apply cnd_corr|]. intros a [_ Ra]. rewrite (sources_phi a Ra).
    induction (sources (flows u s) a) as [|x l IH]; auto. cbn [map forallb]. rewrite IH, det_phi. reflexivity. }
  exact (corr_or _ _ _ _ Fi (corr_or _ _ _ _ (wt_corr _ _ cnd_corr) cnd_corr)).
Qed.

(* ---- solutions correspond *)
Definition F := flows u s.
Definition F' := flows u' s'.
Definition C := taken u s F.
Definition C' := taken u' s' F'.
Lemma TC : corr C C'.
Proof. apply taken_corr. Qed.

(* the length numbers back: rg picks a member of the class *)
Definition psi (n : nat) : nat := rep s (rg r n).
Lemma psi_phi n : psi (phi n) = rep s n.
Proof.
  unfold psi. apply phi_eq. unfold phi at 1. rewrite (r_fg u r G). unfold phi. apply (wf_idem _ _ W').
Qed.
Lemma phi_psi n : phi (psi n) = rep s' n.
Proof. unfold psi. rewrite phi_rep. unfold phi. rewrite (r_fg u r G). reflexivity. Qed.
Definition rd' (d : desc) : desc :=
  Desc (dt d) (dm d) (dk d) (match dr d with RArr (Lclass n) => RArr (Lclass (psi n)) | v => v end).
Lemma rd'_LE d e : LE d e -> LE (rd' d) (rd' e).
Proof.
  intros [A Cv D E K]. constructor; simpl; auto. destruct (dk d), (dk e); auto.
  - destruct K as [K|[K P]]; [left; rewrite K; auto|]. right. rewrite K. split; auto.
    destruct (dr e) as [|[]| |]; auto.
  - destruct K as [[K|K] L]; rewrite L; split; auto; [left; rewrite K; auto|]. right.
    destruct (dr d) as [|[]| |]; auto.
  - rewrite K. reflexivity.
Qed.
Lemma rd_rd' d : canon s' d -> rd (rd' d) = d.
Proof.
  unfold canon, rd, rd'. destruct d as [t m k x]. simpl. destruct x as [|[]| |]; simpl; auto.
  intros H. rewrite phi_psi, H. reflexivity.
Qed.
Lemma rd'_rd d : canon s d -> rd' (rd d) = d.
Proof.
  unfold canon, rd, rd'. destruct d as [t m k x]. simpl. destruct x as [|[]| |]; simpl; auto.
  intros H. rewrite psi_phi, H. reflexivity.
Qed.

Lemma members_fwd x x' a : rep s a = a ->
  (forall b, rep s b = b -> look x' (phi b) = map rd (look x b)) ->
  members u' s' F' x' (phi a) = map rd (members u s F x a).
Proof.
  intros A H. unfold members, F', F. rewrite (sources_phi a A), flat_map_map, map_flat_map.
  pose proof (sources_reps a) as SR. induction (sources (flows u s) a) as [|b l IH]; auto.
  cbn [flat_map]. rewrite IH by (intros c I; apply SR; right; auto).
  rewrite map_app, descof_phi, H by (apply SR; left; auto). reflexivity.
Qed.

Lemma look_short (x : sigma) a d e : In d (look x a) -> In e (look x a) -> e = d.
Proof. apply look_one. Qed.

Lemma sol_fwd x : sol u s = Done x ->
  exists x', sol u' s' = Done x' /\ forall a, rep s a = a -> look x' (phi a) = map rd (look x a).
Proof.
  intros E. destruct (sol_solves u s x E) as (Ex & D & Ox). fold F C in Ex, D.
  set (tau := map (fun c => (c, hd_error (map rd (look x (psi c))))) C').
  assert (LT : forall b, rep s b = b -> look tau (phi b) = map rd (look x b)).
  { intros b Rb. unfold tau. rewrite look_map. rewrite (corr_mem C C' b TC Rb).
    rewrite psi_phi, Rb. rewrite Ex at 1 2. rewrite !look_map. destruct (mem b C); auto.
    destruct (val u s F x b); reflexivity. }
  assert (Sol : solution u' s' (flows u' s') (taken u' s' (flows u' s')) tau).
  { intros a' d I J0. fold F' C' in *. apply (proj2 TC) in I. destruct I as (a & Ia & ->).
    destruct ((proj1 TC) a Ia) as [La Ra].
    rewrite (members_fwd x tau a Ra LT) in J0. apply in_map_iff in J0. destruct J0 as (d0 & <- & J0).
    rewrite Forall_forall in D. specialize (D a Ia). unfold defined_at in D.
    destruct (J (members u s F x a)) as [| |j] eqn:Jx.
    - apply J_empty in Jx. rewrite Jx in J0. destruct J0.
    - contradiction.
    - destruct (J_lub _ _ (members_OK u s F x a Ox) Jx) as (U & _ & _). exists (rd j). split.
      + rewrite (LT a Ra), Ex, look_map. apply mem_In in Ia. rewrite Ia. unfold val. rewrite Jx. left; auto.
      + apply rd_LE, U, J0. }
  destruct (sol_least u' s' tau Sol) as (x' & E' & Le'). exists x'. split; auto.
  destruct (sol_solves u' s' x' E') as (Ex' & D' & Ox'). fold F' C' in Ex', D'.
  pose proof (sol_canon u' s' x' W' E') as Cx'.
  (* and back: x' read in s is a solution there, so x is below it *)
  set (sig := map (fun c => (c, hd_error (map rd' (look x' (phi c))))) C).
  assert (LS : forall b, rep s b = b -> look sig b = map rd' (look x' (phi b))).
  { intros b Rb. unfold sig. rewrite look_map. rewrite <- (corr_mem C C' b TC Rb).
    rewrite Ex' at 1 2. rewrite !look_map. destruct (mem (phi b) C') eqn:M; auto.
    destruct (val u' s' F' x' (phi b)); reflexivity. }
  assert (LB : forall b, rep s b = b -> look x' (phi b) = map rd (look sig b)).
  { intros b Rb. rewrite (LS b Rb), map_map. rewrite <- (map_id (look x' (phi b))) at 1.
    apply map_ext_in. intros d I. symmetry. apply rd_rd'. eapply Cx'; eauto. }
  assert (Cs : forall a d, In d (members u s F sig a) -> canon s d).
  { intros a d I. unfold members in I. apply in_flat_map in I. destruct I as (b & Ib & I).
    apply in_app_or in I. destruct I as [I|I]; [eapply descof_canon; eauto|].
    rewrite (LS b (sources_reps a b Ib)) in I. apply in_map_iff in I. destruct I as (e & <- & _).
    unfold canon, rd'. simpl. destruct (dr e) as [|[]| |]; auto. apply (wf_idem _ _ W). }
  assert (Sig : solution u s F C sig).
  { intros a d Ia J0. destruct ((proj1 TC) a Ia) as [La Ra].
    assert (I' : In (rd d) (members u' s' F' x' (phi a))).
    { rewrite (members_fwd sig x' a Ra LB). apply in_map, J0. }
    assert (Ia' : In (phi a) C') by (apply (proj2 TC); eauto).
    rewrite Forall_forall in D'. specialize (D' _ Ia'). unfold defined_at in D'.
    destruct (J (members u' s' F' x' (phi a))) as [| |j] eqn:Jx.
    - apply J_empty in Jx. rewrite Jx in I'. destruct I'.
    - contradiction.
    - destruct (J_lub _ _ (members_OK u' s' F' x' (phi a) Ox') Jx) as (U & _ & _).
      exists (rd' j). split.
      + rewrite (LS a Ra), Ex', look_map. apply mem_In in Ia'. rewrite Ia'. unfold val. rewrite Jx. left; auto.
      + rewrite <- (rd'_rd d) by (eapply Cs; eauto). apply rd'_LE, U, I'. }
  destruct (sol_least u s sig Sig) as (y & Ey & Ley). assert (y = x) by congruence. subst y.
  intros a Ra. destruct (look x a) as [|d l] eqn:Lx.
  - destruct (look x' (phi a)) as [|e m] eqn:Lx'; auto. exfalso.
    destruct (Le' (phi a) e) as (e2 & I2 & _); [rewrite Lx'; left; auto|].
    rewrite (LT a Ra), Lx in I2. destruct I2.
  - assert (l = []).
    { unfold look in Lx. destruct (List.find _ x) as [[? [o|]]|]; inversion Lx; auto. }
    subst l. destruct (Ley a d) as (e1 & I1 & L1); [rewrite Lx; left; auto|].
    rewrite (LS a Ra) in I1. apply in_map_iff in I1. destruct I1 as (e & <- & Ie).
    apply rd_LE in L1. rewrite (rd_rd' e) in L1 by (eapply Cx'; eauto).
    destruct (Le' (phi a) e Ie) as (e2 & I2 & L2). rewrite (LT a Ra), Lx in I2. destruct I2 as [<-|[]].
    assert (e = rd d) by (apply LE_antisym; auto). subst e.
    destruct (look x' (phi a)) as [|f m] eqn:Lx'; [destruct Ie|].
    assert (m = []).
    { unfold look in Lx'. destruct (List.find _ x') as [[? [o|]]|]; inversion Lx'; auto. }
    subst m. destruct Ie as [->|[]]. reflexivity.
Qed.

(* rejection too: a solution in the renamed state gives one here *)
Lemma sol_rn_rej : sol u s = Rej -> sol u' s' = Rej.
Proof.
  intros E. destruct (sol u' s') as [x'| |] eqn:E'; auto; [|destruct (sol_terminates u' s' E')]. exfalso.
  destruct (sol_solves u' s' x' E') as (Ex' & D' & Ox'). fold F' C' in Ex', D'.
  pose proof (sol_canon u' s' x' W' E') as Cx'.
  set (sig := map (fun c => (c, hd_error (map rd' (look x' (phi c))))) C).
  assert (LS : forall b, rep s b = b -> look sig b = map rd' (look x' (phi b))).
  { intros b Rb. unfold sig. rewrite look_map. rewrite <- (corr_mem C C' b TC Rb).
    rewrite Ex' at 1 2. rewrite !look_map. destruct (mem (phi b) C') eqn:M; auto.
    destruct (val u' s' F' x' (phi b)); reflexivity. }
  assert (LB : forall b, rep s b = b -> look x' (phi b) = map rd (look sig b)).
  { intros b Rb. rewrite (LS b Rb), map_map. rewrite <- (map_id (look x' (phi b))) at 1.
    apply map_ext_in. intros d I. symmetry. apply rd_rd'. eapply Cx'; eauto. }
  assert (Cs : forall a d, In d (members u s F sig a) -> canon s d).
  { intros a d I. unfold members in I. apply in_flat_map in I. destruct I as (b & Ib & I).
    apply in_app_or in I. destruct I as [I|I]; [eapply descof_canon; eauto|].
    rewrite (LS b (sources_reps a b Ib)) in I. apply in_map_iff in I. destruct I as (e & <- & _).
    unfold canon, rd'. simpl. destruct (dr e) as [|[]| |]; auto. apply (wf_idem _ _ W). }
  assert (Sig : solution u s F C sig).
  { intros a d Ia J0. destruct ((proj1 TC) a Ia) as [La Ra].
    assert (I' : In (rd d) (members u' s' F' x' (phi a))).
    { rewrite (members_fwd sig x' a Ra LB). apply in_map, J0. }
    assert (Ia' : In (phi a) C') by (apply (proj2 TC); eauto).
    rewrite Forall_forall in D'. specialize (D' _ Ia'). unfold defined_at in D'.
    destruct (J (members u' s' F' x' (phi a))) as [| |j] eqn:Jx.
    - apply J_empty in Jx. rewrite Jx in I'. destruct I'.
    - contradiction.
    - destruct (J_lub _ _ (members_OK u' s' F' x' (phi a) Ox') Jx) as (U & _ & _).
      exists (rd' j). split.
      + rewrite (LS a Ra), Ex', look_map. apply mem_In in Ia'. rewrite Ia'. unfold val. rewrite Jx. left; auto.
      + rewrite <- (rd'_rd d) by (eapply Cs; eauto). apply rd'_LE, U, I'. }
  destruct (sol_least u s sig Sig) as (y & Ey & _). congruence.
Qed.

End Items.

(* ------------------------------------------------------------------ closed states stay closed *)
Lemma closed_T s : wf u s -> closed u s -> closed u' (T s).
Proof.
  intros W [K F]. pose proof (R_T s W) as R. split.
  - rewrite (consistent_rn u u' r s (T s) R eq_refl). exact K.
  - rewrite (enabled_rn u u' r G s (T s) R eq_refl). apply Forall_forall. intros x I.
    apply in_map_iff in I. destruct I as (y & <- & I). rewrite Forall_forall in F.
    assert (Q : holds s y <-> holds (T s) (rupd r y)) by (eapply holds_rel; eassumption). apply Q, F, I.
Qed.
(* a ≈ b => a.i ≈ b.i in a closed state *)
Lemma congruent v t x x2 i y y2 : closed v t -> In (x, i, y) (kids v) -> In (x2, i, y2) (kids v) ->
  rep t x = rep t x2 -> y < length (cls t) /\ y2 < length (cls t) /\ rep t y = rep t y2.
Proof.
  intros [_ F] I I2 E. rewrite Forall_forall in F.
  assert (C : forall a b, In (a, i, b) (kids v) -> exists w, ckid v t a i = Some w /\ In (UMerge w b) (enabled v t)).
  { intros a b Ib. destruct (ckid v t a i) as [w|] eqn:Q.
    - exists w. split; auto. unfold enabled. apply in_or_app. right. apply in_or_app. left. unfold cong.
      apply in_flat_map. exists (a, i, b). split; auto. cbn [fst snd]. rewrite Q. left; auto.
    - unfold ckid in Q. destruct (List.find _ (kids v)) eqn:Z; [discriminate|].
      apply (find_none _ _ Z) in Ib. cbn [fst snd] in Ib. rewrite !Nat.eqb_refl in Ib. discriminate. }
  destruct (C _ _ I) as (w & A & Iw), (C _ _ I2) as (w2 & A2 & Iw2).
  assert (w = w2). { unfold ckid in A, A2. rewrite E in A. congruence. }
  subst w2. apply F in Iw, Iw2. simpl in Iw, Iw2. destruct Iw as (_ & P & Q), Iw2 as (_ & P2 & Q2).
  repeat split; auto. congruence.
Qed.

(* ------------------------------------------------------------------ the items *)
Definition child0 (v : unit_) (t : state) (a y : nat) : Prop := exists x, rep t x = rep t a /\ In (x, 0, y) (kids v).
Definition pk (v : unit_) (t : state) (a : nat) : option nat :=
  match kid v a 0 with Some y => Some y | None => ckid v t a 0 end.
Lemma kid_child v t a y : kid v a 0 = Some y -> child0 v t a y.
Proof.
  unfold kid. destruct (List.find _ (kids v)) as [[[x i] w]|] eqn:Q; [|discriminate]. intros H. inversion H; subst.
  apply find_some in Q. destruct Q as [I P]. cbn [fst snd] in P. apply andb_true_iff in P. destruct P as [P1 P2].
  apply Nat.eqb_eq in P1, P2. subst. exists a. auto.
Qed.
Lemma ckid_child v t a y : ckid v t a 0 = Some y -> child0 v t a y.
Proof.
  unfold ckid. destruct (List.find _ (kids v)) as [[[x i] w]|] eqn:Q; [|discriminate]. intros H. inversion H; subst.
  apply find_some in Q. destruct Q as [I P]. cbn [fst snd] in P. apply andb_true_iff in P. destruct P as [P1 P2].
  apply Nat.eqb_eq in P1, P2. subst. exists x. auto.
Qed.
Lemma pk_child v t a y : pk v t a = Some y -> child0 v t a y.
Proof. unfold pk. destruct (kid v a 0) eqn:Q; [|apply ckid_child]. intros H. inversion H; subst. apply kid_child; auto. Qed.
Lemma pk_none v t a : pk v t a = None -> forall y, ~ child0 v t a y.
Proof.
  unfold pk. destruct (kid v a 0); [discriminate|]. intros H y (x & E & I). unfold ckid in H.
  destruct (List.find _ (kids v)) eqn:Q; [discriminate|]. apply (find_none _ _ Q) in I. cbn [fst snd] in I.
  rewrite E, !Nat.eqb_refl in I. discriminate.
Qed.

Definition upds_of (v : unit_) (t : state) (a : nat) (d : desc) : list upd :=
  UForm a (FRef (dt d) (dm d) (dk d)) ::
  match dr d with
  | RProto q n => match pk v t a with Some y => [UForm y (FDyn q n)] | None => [UBad] end
  | _ => []
  end.
Lemma sol_upds_in v t x c (f : nat -> option desc) y : x = map (fun a => (a, f a)) c ->
  (In y (sol_upds v t x) <-> exists a d, In a c /\ f a = Some d /\ In y (upds_of v t a d)).
Proof.
  intros ->. unfold sol_upds. rewrite in_flat_map. split.
  - intros ((a & o) & I & H). apply in_map_iff in I. destruct I as (a0 & E & I). inversion E; subst. cbn [fst snd] in H.
    destruct (f a) as [d|] eqn:Fa; [|destruct H]. exists a, d. split; auto. split; auto.
    unfold upds_of, pk. destruct H as [<-|H]; [left; auto|right]. destruct (dr d); auto.
    destruct (kid v a 0); [|destruct (ckid v t a 0)]; auto.
  - intros (a & d & I & Fa & H). exists (a, f a). split; [apply in_map_iff; eauto|]. cbn [fst snd]. rewrite Fa.
    unfold upds_of, pk in H. destruct H as [<-|H]; [left; auto|right]. destruct (dr d); auto.
    destruct (kid v a 0); [|destruct (ckid v t a 0)]; auto.
Qed.

Section At.
Variable s : state.
Hypothesis W : wf u s.
Hypothesis Cl : closed u s.
Let s' := T s.
Let R : rel_ u u' r s s' := R_T s W.
Let W' : wf u' s' := R_wf' _ _ _ _ _ R.
Let Cl' : closed u' s' := closed_T s W Cl.
Let ph := phi s.

Lemma up_form a b p : a < nn u -> b < nn u -> rep s' a = rep s' b -> up s' (UForm a p) (UForm b p).
Proof. intros A0 B0 E. right. exists a, b, p. auto. Qed.
Lemma up_refl x : up s' x x.
Proof. left; auto. Qed.

Lemma upds_match a d : a < nn u -> rep s a = a ->
  (forall x, In x (upds_of u' s' (ph a) (rd s d)) -> exists y, In y (map (rupd r) (upds_of u s a d)) /\ up s' x y) /\
  (forall y, In y (map (rupd r) (upds_of u s a d)) -> exists x, In x (upds_of u' s' (ph a) (rd s d)) /\ up s' x y).
Proof.
  intros La Ra.
  assert (Lf : rf r a < nn u) by (apply (proj2 (f_lt u u' r Hn Hq G a)), La).
  assert (Lp : ph a < nn u) by (unfold ph; apply phi_lt; auto).
  assert (Ep : rep s' (ph a) = rep s' (rf r a)) by (apply (wf_idem _ _ W')).
  assert (H1 : up s' (UForm (ph a) (FRef (dt d) (dm d) (dk d))) (UForm (rf r a) (FRef (dt d) (dm d) (dk d))))
    by (apply up_form; auto).
  assert (H2 : forall q n, dr d = RProto q n ->
    (exists y y', pk u s a = Some y /\ pk u' s' (ph a) = Some y' /\ up s' (UForm y' (FDyn q n)) (UForm (rf r y) (FDyn q n)))
    \/ (pk u s a = None /\ pk u' s' (ph a) = None)).
  { intros q n _.
    assert (Trans : forall y, child0 u s a y -> child0 u' s' (ph a) (rf r y)).
    { intros y (x & E & I). exists (rf r x). split.
      - rewrite Ep. apply (R_same _ _ _ _ _ R). exact E.
      - cbn [kids rename u']. apply in_map_iff. exists (x, 0, y). split; auto. }
    assert (Back : forall y', child0 u' s' (ph a) y' -> exists y, child0 u s a y /\ y' = rf r y).
    { intros y' (x' & E & I). cbn [kids rename u'] in I. apply in_map_iff in I. destruct I as (((x & i) & y) & Q & I).
      unfold rkid in Q. cbn [fst snd] in Q. inversion Q; subst. exists y. split; auto. exists x. split; auto.
      apply (R_same _ _ _ _ _ R). rewrite <- Ep. exact E. }
    destruct (pk u s a) as [y|] eqn:P.
    - left. destruct (pk u' s' (ph a)) as [y'|] eqn:P'.
      + exists y, y'. split; auto. split; auto. apply pk_child in P, P'.
        pose proof (Trans y P) as T1. destruct T1 as (x1 & E1 & I1), P' as (x2 & E2 & I2).
        destruct (congruent u' s' x2 x1 0 y' (rf r y) Cl' I2 I1) as (B1 & B2 & E); [congruence|].
        rewrite (wf_cls _ _ W'), Hn in B1, B2. apply up_form; auto.
      + apply pk_child, Trans in P. destruct (pk_none _ _ _ P' _ P).
    - right. split; auto. destruct (pk u' s' (ph a)) as [y'|] eqn:P'; auto. apply pk_child in P'.
      destruct (Back y' P') as (y & C0 & _). destruct (pk_none _ _ _ P _ C0). }
  unfold upds_of, rd. cbn [dt dm dk dr]. split.
  - intros x [<-|I]; [exists (UForm (rf r a) (FRef (dt d) (dm d) (dk d))); split; [left; auto|auto]|].
    destruct (dr d) as [| [] |q n|] eqn:D; cbn [rho_] in I; try destruct I.
    destruct (H2 q n eq_refl) as [(y & y' & P & P' & U)|(P & P')].
    + rewrite P' in I. destruct I as [<-|[]]. exists (UForm (rf r y) (FDyn q n)). rewrite P. split; auto.
      right; left; auto.
    + rewrite P' in I. destruct I as [<-|[]]. exists UBad. rewrite P. split; [right; left; auto|apply up_refl].
  - intros y [<-|I]; [exists (UForm (ph a) (FRef (dt d) (dm d) (dk d))); split; [left; auto|auto]|].
    destruct (dr d) as [| [] |q n|] eqn:D; cbn [rho_ map] in *; try destruct I.
    destruct (H2 q n eq_refl) as [(z & y' & P & P' & U)|(P & P')].
    + rewrite P in I. destruct I as [<-|[]]. exists (UForm y' (FDyn q n)). rewrite P'. split; auto. right; left; auto.
    + rewrite P in I. destruct I as [<-|[]]. exists UBad. rewrite P'. split; [right; left; auto|apply up_refl].
Qed.

Lemma I2_rn : I2 u' s' = res_map T (I2 u s).
Proof.
  unfold I2. pose proof (sol_terminates u s) as Tm. destruct (sol u s) as [x| |] eqn:E; [| |congruence].
  2: { unfold s'. rewrite (sol_rn_rej s W E). reflexivity. }
  destruct (sol_fwd s W x E) as (x' & E' & L). change (sol u' s' = Done x') in E'. rewrite E'. cbn [bind res_map].
  destruct (sol_solves u s x E) as (Ex & _ & _).
  destruct (sol_solves u' s' x' E') as (Ex' & _ & _).
  set (c := taken u s (flows u s)) in *. set (c' := taken u' s' (flows u' s')) in *.
  assert (TCs : corr s c c') by (apply (TC s W)).
  assert (V : forall a, In a c -> val u' s' (flows u' s') x' (ph a) = option_map (rd s) (val u s (flows u s) x a)).
  { intros a Ia. destruct ((proj1 TCs) a Ia) as [La Ra].
    assert (Ia' : In (ph a) c') by (apply (proj2 TCs); eauto).
    pose proof (L a Ra) as Q. change (phi s a) with (ph a) in Q. rewrite Ex' in Q at 1. rewrite Ex in Q at 1.
    rewrite !look_map in Q. apply mem_In in Ia, Ia'. rewrite Ia, Ia' in Q.
    destruct (val u s (flows u s) x a), (val u' s' (flows u' s') x' (ph a)); cbn [map option_map] in *;
      inversion Q; reflexivity. }
  assert (Fi : Forall (fits u) (sol_upds u s x)) by apply sol_upds_fits.
  assert (Fi' : Forall (fits u') (sol_upds u' s' x')) by apply sol_upds_fits.
  assert (A : forall y, In y (sol_upds u' s' x') -> exists z, In z (map (rupd r) (sol_upds u s x)) /\ up s' y z).
  { intros y I. apply (sol_upds_in u' s' x' c' _ y Ex') in I. destruct I as (a' & d' & Ia' & Va & I).
    apply (proj2 TCs) in Ia'. destruct Ia' as (a & Ia & ->). destruct ((proj1 TCs) a Ia) as [La Ra].
    change (phi s a) with (ph a) in *. rewrite (V a Ia) in Va.
    destruct (val u s (flows u s) x a) as [d|] eqn:Vd; [|discriminate]. cbn [option_map] in Va.
    inversion Va; subst d'. destruct (upds_match a d La Ra) as [M _]. destruct (M y I) as (z & Iz & U).
    exists z. split; auto. apply in_map_iff in Iz. destruct Iz as (w & <- & Iw). apply in_map.
    apply (sol_upds_in u s x c _ w Ex). eauto. }
  assert (Bk : forall z, In z (map (rupd r) (sol_upds u s x)) -> exists y, In y (sol_upds u' s' x') /\ up s' y z).
  { intros z I. apply in_map_iff in I. destruct I as (w & <- & I).
    apply (sol_upds_in u s x c _ w Ex) in I. destruct I as (a & d & Ia & Vd & I).
    destruct ((proj1 TCs) a Ia) as [La Ra]. destruct (upds_match a d La Ra) as [_ M].
    destruct (M (rupd r w) (in_map _ _ _ I)) as (y & Iy & U). exists y. split; auto.
    apply (sol_upds_in u' s' x' c' _ y Ex'). exists (ph a), (rd s d). split; [apply (proj2 TCs); eauto|].
    split; auto. rewrite (V a Ia), Vd. reflexivity. }
  rewrite (then_cl_up (sol_upds u' s' x') (map (rupd r) (sol_upds u s x)) s' W' A Bk Fi'
             (fits_map _ Fi)).
  apply (then_cl_rn (sol_upds u s x) s W Fi).
Qed.

(* ---- what lies within the types of the items *)
Lemma corr_app a a' b b' : corr s a a' -> corr s b b' -> corr s (a ++ b) (a' ++ b').
Proof.
  intros [A1 A2] [B1 B2]. split.
  - intros x I. apply in_app_iff in I. destruct I; auto.
  - intros y. rewrite in_app_iff, A2, B2. split.
    + intros [(x & I & Q)|(x & I & Q)]; exists x; split; auto; apply in_app_iff; auto.
    + intros (x & I & Q). apply in_app_iff in I. destruct I; [left|right]; eauto.
Qed.
Lemma rep_phi x : rep s' (rf r x) = phi s (rep s x).
Proof.
  apply Nat.eqb_eq. unfold phi. fold (T s). fold s'.
  pose proof (same_rn u u' r s s' R x (rep s x)) as Sm. unfold same in Sm. rewrite Sm.
  apply Nat.eqb_eq. symmetry. apply (wf_idem _ _ W).
Qed.
Lemma eqb_phi x b : rep s b = b -> (rep s' (rf r x) =? phi s b) = (rep s x =? b).
Proof.
  intros Rb. rewrite rep_phi. apply eq_true_iff_eq. rewrite !Nat.eqb_eq, (phi_eq s).
  pose proof (wf_idem _ _ W x) as I. split; intros H; congruence. all: exact W.
Qed.
Lemma in_step_corr c c' : corr s c c' -> corr s (in_step u s c) (in_step u' s' c').
Proof.
  intros C. unfold in_step. apply (corr_filter s); [apply (corr_reps s W)|]. intros b [L Rb].
  cbn [kids rename u']. induction (kids u) as [|e l IH]; auto. cbn [map existsb]. rewrite IH. f_equal.
  unfold rkid. cbn [fst snd]. rewrite (eqb_phi (snd e) b Rb). f_equal.
  rewrite rep_phi. apply (corr_mem s W c c' _ C), (wf_idem _ _ W).
Qed.
Lemma inside_corr : corr s (inside u s) (inside u' s').
Proof.
  assert (SP : forall n c c', corr s c c' -> corr s (spread n u s c) (spread n u' s' c')).
  { assert (N : corr s [] []).
    { split; [intros a []|]. intros b. split; [intros []|intros (a & [] & _)]. }
    induction n as [|n IH]; intros c c' C; simpl; auto.
    destruct c as [|a c], c' as [|a' c']; auto.
    - destruct (proj1 (proj2 C a') (or_introl eq_refl)) as (z & [] & _).
    - assert (I : In (phi s a) []) by (apply (proj2 C); exists a; split; [left|]; auto). destruct I.
    - apply (corr_app (a :: c) (a' :: c')); auto. apply IH, in_step_corr, C. }
  unfold inside. assert (RL : length (reps u' s') = length (reps u s)) by exact (reps_length s W). rewrite RL. apply SP. apply (corr_filter s); [apply (corr_reps s W)|].
  intros b [L Rb].
  assert (M : forall l, mem (phi s b) (map (rep s') (map (rf r) l)) = mem b (map (rep s) l)).
  { intros l. apply eq_true_iff_eq. rewrite !mem_In, !map_map, !in_map_iff. split.
    - intros (x & E0 & I). exists x. split; auto. apply Nat.eqb_eq. rewrite <- (eqb_phi x b Rb). apply Nat.eqb_eq.
      exact E0.
    - intros (x & E0 & I). exists x. split; auto. apply Nat.eqb_eq. rewrite (eqb_phi x b Rb). apply Nat.eqb_eq.
      exact E0. }
  assert (C : contested u' s' = map (rf r) (contested u s)).
  { unfold contested. change (reqs u') with (map (rreq r) (reqs u)).
    induction (reqs u) as [|q l IH]; [reflexivity|]. cbn [map flat_map].
    rewrite IH, map_app. f_equal. eapply contested_rn; eauto; exact eq_refl. }
  rewrite C. change (items u') with (map (rf r) (items u)). rewrite !M. reflexivity.
Qed.

(* ---- item 5 *)
Lemma I5_rn : I5 u' s' = res_map T (I5 u s).
Proof.
  unfold I5.
  assert (TCs : corr s (reps u s) (reps u' s')) by (apply (corr_reps s W)).
  assert (DF : forall a, defaults u' s' (ph a) = defaults u s a).
  { intros a.
    assert (Q : forall b, same s' (ph a) (rf r b) = same s a b).
    { intros b. rewrite <- (same_rn u u' r s s' R). unfold same, ph, phi. fold (T s). fold s'.
      rewrite (wf_idem _ _ W'). reflexivity. }
    unfold defaults. rewrite (rels_rn u u' r s s' R eq_refl), flat_map_map. apply flat_map_ext.
    intros x. destruct x; try reflexivity. cbn [rrel]. rewrite Q. reflexivity. }
  assert (DT : forall a, det s' (ph a) = det s a) by (intros a; apply (det_phi s W)).
  assert (UF : forall a, unfired s' (rreq r a) = unfired s a).
  { intros q. unfold unfired. cbn [rid rreq]. rewrite (R_yes _ _ _ _ _ R), (R_no _ _ _ _ _ R). reflexivity. }
  set (H := filter (fun a => negb (det s a) && nonempty (defaults u s a) && negb (mem a (inside u s))) (reps u s)).
  set (H' := filter (fun a => negb (det s' a) && nonempty (defaults u' s' a) && negb (mem a (inside u' s'))) (reps u' s')).
  assert (CH : corr s H H').
  { apply (corr_filter s); auto. intros a [La Ra]. change (phi s a) with (ph a). rewrite DF, DT.
    assert (M : mem (ph a) (inside u' s') = mem a (inside u s)) by exact (corr_mem s W _ _ a inside_corr Ra). rewrite M. reflexivity. }
  set (wu := map (fun q => rep s (subj q)) (filter (unfired s) (reqs u))).
  set (wv := map (fun q => rep s' (subj q)) (filter (unfired s') (reqs u'))).
  assert (WV : forall a, isR s a -> mem (ph a) wv = mem a wu).
  { intros a [La Ra]. apply eq_true_iff_eq. rewrite !mem_In. unfold wu, wv. rewrite !in_map_iff. split.
    - intros (q' & Q & I). apply filter_In in I. destruct I as [I P]. cbn [reqs rename u'] in I.
      apply in_map_iff in I. destruct I as (q & <- & I). exists q. split; [|apply filter_In; split; auto; rewrite <- UF; auto].
      cbn [subj rreq] in Q. apply (R_same _ _ _ _ _ R) in Q. congruence.
    - intros (q & Q & I). apply filter_In in I. destruct I as [I P]. exists (rreq r q). split.
      + cbn [subj rreq]. apply (R_same _ _ _ _ _ R). congruence.
      + apply filter_In. split; [cbn [reqs rename u']; apply in_map; auto|rewrite UF; auto]. }
  set (P := filter (fun a => mem a wu) H). set (P' := filter (fun a => mem a wv) H').
  assert (CP : corr s P P') by (apply (corr_filter s); auto).
  set (Q := if nonempty P then P else H). set (Q' := if nonempty P' then P' else H').
  assert (NE : forall c c', corr s c c' -> nonempty c' = nonempty c).
  { intros c0 c1 [_ Bc]. destruct c0 as [|a c0], c1 as [|b c1]; auto.
    - destruct (proj1 (Bc b) (or_introl eq_refl)) as (z & [] & _).
    - assert (I : In (phi s a) []) by (apply Bc; exists a; split; [left|]; auto). destruct I. }
  assert (CQ : corr s Q Q') by (unfold Q, Q'; rewrite (NE P P' CP); destruct (nonempty P); auto).
  set (U := filter (fun a => nonempty (strong (defaults u s a))) Q).
  set (U' := filter (fun a => nonempty (strong (defaults u' s' a))) Q').
  assert (CU : corr s U U').
  { apply (corr_filter s); auto. intros a _. change (phi s a) with (ph a). rewrite DF. reflexivity. }
  set (V := if nonempty U then U else Q). set (V' := if nonempty U' then U' else Q').
  assert (CV : corr s V V') by (unfold V, V'; rewrite (NE U U' CU); destruct (nonempty U); auto).
  set (df := fun v t a => given v t a).
  assert (E1 : I5_upds u s = flat_map (fun a => pick a (df u s a)) V) by reflexivity.
  assert (E2 : I5_upds u' s' = flat_map (fun a => pick a (df u' s' a)) V') by reflexivity.
  assert (DF2 : forall a, df u' s' (ph a) = df u s a).
  { intros a. change (given u' s' (ph a) = given u s a). unfold given. rewrite (DF a). reflexivity. }
  assert (PK : forall a d x, In x (pick (ph a) d) -> a < nn u ->
               exists y, In y (map (rupd r) (pick a d)) /\ up s' x y /\ up s' y x).
  { intros a d x I La. destruct d as [|t l]; [destruct I|]. unfold pick in *.
    destruct (forallb (base_eqb t) l); destruct I as [<-|[]].
    - exists (UForm (rf r a) (FB t)). split; [left; auto|].
      assert (B1 : ph a < nn u) by (apply (phi_lt s W); auto).
      assert (B2 : rf r a < nn u) by (apply (proj2 (f_lt u u' r Hn Hq G a)), La).
      assert (E : rep s' (ph a) = rep s' (rf r a)) by apply (wf_idem _ _ W').
      split; apply up_form; auto.
    - exists UBad. split; [left; auto|split; apply up_refl]. }
  assert (PK2 : forall a d y, In y (map (rupd r) (pick a d)) -> a < nn u ->
               exists x, In x (pick (ph a) d) /\ up s' x y).
  { intros a d y I La. destruct d as [|t l]; [destruct I|]. unfold pick in *.
    destruct (forallb (base_eqb t) l); destruct I as [<-|[]].
    - exists (UForm (ph a) (FB t)). split; [left; auto|].
      apply up_form; [apply (phi_lt s W); auto | apply (proj2 (f_lt u u' r Hn Hq G a)), La | apply (wf_idem _ _ W')].
    - exists UBad. split; [left; auto|apply up_refl]. }
  assert (FP : forall v (c : list nat) (g : nat -> list base), Forall (fits v) (flat_map (fun a => pick a (g a)) c)).
  { intros v c g. apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (a & _ & I).
    destruct (g a) as [|t l]; [destruct I|]. unfold pick in I. destruct (forallb _ l); destruct I as [<-|[]]; exact Logic.I. }
  assert (A : forall x, In x (I5_upds u' s') -> exists y, In y (map (rupd r) (I5_upds u s)) /\ up s' x y).
  { intros x I. rewrite E2 in I. apply in_flat_map in I. destruct I as (b & Ib & I).
    apply (proj2 CV) in Ib. destruct Ib as (a & Ia & ->). destruct ((proj1 CV) a Ia) as [La _].
    change (phi s a) with (ph a) in *. rewrite DF2 in I. destruct (PK a _ x I La) as (y & Iy & U1 & _).
    exists y. split; auto. rewrite E1. apply in_map_iff in Iy. destruct Iy as (w & <- & Iw). apply in_map.
    apply in_flat_map. eauto. }
  assert (Bk : forall y, In y (map (rupd r) (I5_upds u s)) -> exists x, In x (I5_upds u' s') /\ up s' x y).
  { intros y I. apply in_map_iff in I. destruct I as (w & <- & I). rewrite E1 in I. apply in_flat_map in I.
    destruct I as (a & Ia & I). destruct ((proj1 CV) a Ia) as [La _].
    destruct (PK2 a _ (rupd r w) (in_map _ _ _ I) La) as (x & Ix & U1). exists x. split; auto.
    rewrite E2. apply in_flat_map. exists (ph a). split; [apply (proj2 CV); eauto|]. rewrite DF2. exact Ix. }
  assert (Fi : Forall (fits u) (I5_upds u s)) by (rewrite E1; apply FP).
  assert (Fi' : Forall (fits u') (I5_upds u' s')) by (rewrite E2; apply FP).
  rewrite (then_cl_up _ _ s' W' A Bk Fi' (fits_map _ Fi)).
  apply (then_cl_rn _ s W Fi).
Qed.

(* ---- items 3, 4, 6, and next *)
Lemma exact_rn us vs : vs = map (rupd r) us -> Forall (fits u) us -> then_cl u' vs s' = res_map T (then_cl u us s).
Proof. intros -> F. apply (then_cl_rn us s W F). Qed.
Lemma I3_rn : I3 u' s' = res_map T (I3 u s).
Proof.
  apply exact_rn.
  - unfold I3_upds. rewrite (rels_rn u u' r s s' R eq_refl), flat_map_map, map_flat_map. apply flat_map_ext.
    intros []; auto. cbn [rrel]. rewrite !(det_rn u u' r s s' R). destruct (_ || _); auto.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (y & _ & I).
    destruct y; try destruct I. destruct (_ || _); [destruct I as [<-|[]]; exact Logic.I | destruct I].
Qed.
Lemma I4_rn : I4 u' s' = res_map T (I4 u s).
Proof.
  apply exact_rn.
  - unfold I4_upds. cbn [reqs rename u']. rewrite flat_map_map, map_flat_map. apply flat_map_ext. intros q.
    cbn [nocase rreq subj rid]. destruct (nocase q); cbn [option_map]; auto. unfold unfired. cbn [rid rreq].
    rewrite (R_yes _ _ _ _ _ R), (R_no _ _ _ _ _ R), (det_rn u u' r s s' R). destruct (_ && _); auto.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (q & Q & I).
    destruct (nocase q); [|destruct I]. destruct (_ && _); [destruct I as [<-|[]] | destruct I].
    simpl. unfold nq. apply le_n_S.
    assert (F : Forall (fun k => k <= list_max (map rid (reqs u))) (map rid (reqs u))) by (apply list_max_le; auto).
    rewrite Forall_forall in F. apply F, in_map, Q.
Qed.
(* ---- the method invocation that waits *)
Lemma IW_rn : IW u' s' = res_map T (IW u s).
Proof.
  apply exact_rn.
  - unfold IW_upds. change (reqs u') with (map (rreq r) (reqs u)).
    induction (reqs u) as [|q l IH]; [reflexivity|]. cbn [map flat_map].
    rewrite IH, map_app. f_equal. eapply IW_of_rn; eauto; exact eq_refl.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (q & _ & I). unfold IW_of in I.
    destruct (unfired s q); [|destruct I]. destruct (offering u s q) as [|b l]; [destruct I|].
    destruct (forallb _ l); [|destruct I]. unfold make_one in I. apply in_app_or in I.
    destruct I as [I|I]; apply in_map_iff in I; destruct I as (y & <- & _); exact Logic.I.
Qed.

Lemma I6_rn : I6 u' s' = res_map T (I6 u s).
Proof.
  apply exact_rn.
  - unfold I6_upds. rewrite (rels_rn u u' r s s' R eq_refl), flat_map_map, map_flat_map. apply flat_map_ext.
    intros []; auto. cbn [rrel]. rewrite (det_rn u u' r s s' R). destruct (det s a); auto.
  - apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as (y & _ & I).
    destruct y; try destruct I. destruct (det s a); [destruct I | destruct I as [<-|[]]; exact Logic.I].
Qed.
Lemma orelse_rn a b c d : (forall t, a = Done t -> wf u t) -> b = res_map T a -> d = res_map T c ->
  orelse u' s' b d = res_map T (orelse u s a c).
Proof.
  intros Ga -> ->. unfold orelse. destruct a as [x| |]; auto. cbn [bind res_map].
  pose proof (Ga x eq_refl) as Wx.
  change (state_eqb s' (T x)) with (state_eqb (T s) (T x)). rewrite (T_eqb s x W Wx). destruct (state_eqb s x); auto.
Qed.
Lemma next_rn : next u' s' = res_map T (next u s).
Proof.
  unfold next.
  assert (K : forall f, good u f -> forall t, f s = Done t -> wf u t).
  { intros f Gf t E. apply (proj2 (Gf s W) t E). }
  repeat apply orelse_rn;
    auto using I2_rn, I3_rn, I4_rn, IW_rn, I5_rn, I6_rn, (K _ (good_I2 u)), (K _ (good_I3 u)), (K _ (good_I4 u)),
      (K _ (good_IW u)), (K _ (good_I5 u)).
  all: apply K; auto using good_I2, good_I3, good_I4, good_IW, good_I5.
Qed.
End At.

(* ------------------------------------------------------------------ the whole run *)
Lemma start_rn : start u' = T (start u).
Proof.
  apply R_unique. split.
  - apply wf_start.
  - apply wf_start.
  - intros a b. unfold start. rewrite !rep_init. split; [|congruence].
    intros H. rewrite <- (r_gf u r G a), H. apply (r_gf u r G).
  - intros a. unfold formT, start, init; cbn [frm cls]. rewrite !nth_repeat_none. reflexivity.
  - intros q. unfold yesb, start, init; cbn [yes]. rewrite !nth_repeat_false. reflexivity.
  - intros q. unfold nob, start, init; cbn [no]. rewrite !nth_repeat_false. reflexivity.
Qed.
Theorem solve_rn : solve u' = res_map T (solve u).
Proof.
  unfold solve. change (ubad u') with (ubad u). destruct (ubad u); auto.
  rewrite start_rn, (cl_rn (start u) (wf_start u)).
  destruct (good_cl u (start u) (wf_start u)) as [_ Gc].
  destruct (cl u (start u)) as [s| |] eqn:C0; auto. cbn [bind res_map]. rewrite fuel_rn.
  destruct (Gc s eq_refl) as [W _]. destruct (cl_closed u _ _ (wf_start u) C0) as (_ & _ & Cl & _).
  assert (H : forall n x, wf u x -> closed u x -> iter n (next u') (T x) = res_map T (iter n (next u) x)).
  { induction n as [|n IH]; intros x Wx Cx; auto. simpl. rewrite (next_rn x Wx Cx).
    destruct (good_next u x Wx) as [_ Gx]. destruct (next u x) as [y| |] eqn:N; auto. cbn [bind res_map].
    destruct (Gx y eq_refl) as [Wy _]. rewrite (T_eqb x y Wx Wy). destruct (state_eqb x y); auto.
    apply IH; [exact Wy | exact (next_closed u x y Wx Cx N)]. }
  apply H; auto.
Qed.

(* ---- constraints and types *)
Section Final.
Variable s : state.
Hypothesis W : wf u s.
Let R : rel_ u u' r s (T s) := R_T s W.

Lemma ground_rn : forall d a, ground d u' (T s) (rf r a) = ground d u s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. rewrite (formT_rn u u' r s (T s) R).
  destruct (formT s a) as [f|]; auto. induction (seq 0 (arity f)) as [|i l IHl]; simpl; auto.
  rewrite IHl, (ckid_rn u u' r s (T s) R eq_refl). destruct (ckid u s a i); simpl; auto. rewrite IH. reflexivity.
Qed.
Lemma same_ty_rn : forall d a b, same_ty d u' (T s) (rf r a) (rf r b) = same_ty d u s a b.
Proof.
  induction d as [|d IH]; intros a b; simpl; rewrite (same_rn u u' r s (T s) R); auto. f_equal.
  rewrite !(formT_rn u u' r s (T s) R). destruct (formT s a) as [f|]; auto. destruct (formT s b) as [g|]; auto.
  f_equal. induction (seq 0 (arity f)) as [|i l IHl]; simpl; auto.
  rewrite IHl, !(ckid_rn u u' r s (T s) R eq_refl). destruct (ckid u s a i), (ckid u s b i); simpl; auto.
  rewrite IH. reflexivity.
Qed.
Lemma implements_rn a p : implements u' (T s) (rf r a) p = implements u s a p.
Proof.
  apply (implements_tr u u' s (T s) (rf r)); auto.
  - apply (children_rn u u' r s (T s) R eq_refl).
  - intros x. apply (formT_rn u u' r s (T s) R).
  - intros x y. apply (same_rn u u' r s (T s) R).
  - intros i. simpl. tauto.
Qed.
Lemma assignable_rn a b : assignable u' (T s) (rf r a) (rf r b) = assignable u s a b.
Proof.
  unfold assignable. rewrite (same_rn u u' r s (T s) R), !(formT_rn u u' r s (T s) R),
    !(ckid_rn u u' r s (T s) R eq_refl). destruct (same s a b); auto. cbn [orb].
  destruct (formT s a) as [[]|]; auto. destruct (formT s b) as [[]|]; auto.
  destruct (ckid u s a 0) as [a0|]; auto. destruct (ckid u s b 0) as [b0|]; cbn [option_map]; auto. f_equal.
  change (nn u') with (nn u).
  destruct k0, k; auto; rewrite ?implements_rn, ?same_ty_rn, ?(formT_rn u u' r s (T s) R), ?(ckid_rn u u' r s (T s) R eq_refl);
    auto; destruct (formT s a0) as [[]|]; auto; try (destruct (formT s b0) as [[]|]; auto; rewrite ?implements_rn; auto; fail);
    destruct (ckid u s a0 0); cbn [option_map]; auto; apply same_ty_rn.
Qed.
Lemma noparam_rn : forall d a, noparam d u' (T s) (rf r a) = noparam d u s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. rewrite (formT_rn u u' r s (T s) R).
  destruct (formT s a) as [f|]; auto. destruct f; auto;
    induction (seq 0 _) as [|i l IHl]; simpl; auto; rewrite IHl, (ckid_rn u u' r s (T s) R eq_refl);
    destruct (ckid u s a i); simpl; auto; rewrite IH; reflexivity.
Qed.
Lemma sized_rn a : sized u' (T s) (rf r a) = sized u s a.
Proof.
  unfold sized. rewrite (formT_rn u u' r s (T s) R). destruct (formT s a) as [[]|]; auto.
  rewrite (ckid_rn u u' r s (T s) R eq_refl). destruct (ckid u s a 1); cbn [option_map]; auto.
  rewrite (formT_rn u u' r s (T s) R). reflexivity.
Qed.
Lemma check_rn : check u' (T s) = check u s.
Proof.
  unfold check. rewrite (rels_rn u u' r s (T s) R eq_refl). change (nn u') with (nn u). f_equal; [f_equal|].
  - cbn [reqs rename u']. induction (reqs u) as [|q l IH]; simpl; auto.
    rewrite (R_yes _ _ _ _ _ R), (R_no _ _ _ _ _ R), IH. reflexivity.
  - induction (rels u s) as [|x l IH]; auto. cbn [map forallb]. rewrite IH. f_equal.
    destruct x; try reflexivity; cbn [rrel check_rel].
    + apply assignable_rn.
    + rewrite (formT_rn u u' r s (T s) R). reflexivity.
    + change (nn u') with (nn u). apply ground_rn.
    + destruct c; try reflexivity; try rewrite (formT_rn u u' r s (T s) R); try reflexivity.
      * destruct (formT s a) as [f|]; auto. destruct f; auto; apply implements_rn.
      * apply implements_rn.
      * apply sized_rn.
  - cbn [items rename u']. apply eq_true_iff_eq. rewrite !forallb_forall. split.
    + intros F0 a I0. rewrite <- noparam_rn. apply F0, in_map, I0.
    + intros F0 b I0. apply in_map_iff in I0. destruct I0 as (a & <- & I0). rewrite noparam_rn. apply F0, I0.
Qed.
Lemma typ_rn : forall d a, typ d u' (T s) (rf r a) = typ d u s a.
Proof.
  induction d as [|d IH]; intros a; auto. simpl. rewrite (formT_rn u u' r s (T s) R).
  destruct (formT s a) as [f|]; auto. f_equal. apply map_ext. intros i.
  rewrite (ckid_rn u u' r s (T s) R eq_refl). destruct (ckid u s a i); cbn [option_map]; auto.
Qed.
End Final.

(* M.3.7: renaming the nodes and the requirements renames the run and changes no type *)
Theorem renaming_invariance : infer u' = res_map T (infer u) /\ types u' = types u.
Proof.
  assert (I : infer u' = res_map T (infer u)).
  { unfold infer. rewrite solve_rn. pose proof (solve_done u) as SD.
    destruct (solve u) as [s| |]; auto. cbn [bind res_map]. destruct (SD s eq_refl) as (W & _).
    rewrite (check_rn s W). destruct (check u s); auto. }
  split; auto. unfold types. rewrite I. pose proof (infer_accepted u) as IA.
  destruct (infer u) as [s| |]; auto. cbn [bind res_map]. destruct (IA s eq_refl) as [So _].
  destruct (solve_done u s So) as (W & _). f_equal. cbn [binds rename u']. change (nn u') with (nn u).
  rewrite map_map. apply map_ext. intros p. cbn [fst snd]. f_equal. apply (typ_rn s W).
Qed.
End Run.

(* ... and with any listing order of what the renamed unit states *)
Corollary reordered u r v : renames u r -> equiv (rename r u) v -> types v = types u.
Proof.
  intros G E. destruct (determinacy _ _ E) as [_ <-]. apply (renaming_invariance u r G).
Qed.
