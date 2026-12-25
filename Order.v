(* The order of M.3.1.4 on states, and what applying conclusions does: the least state above s in which
   they hold. *)
From M3 Require Export Solve.

Definition N (u : unit_) := nn u.

Record wf (u : unit_) (s : state) : Prop := Wf {
  wf_cls : length (cls s) = nn u;
  wf_frm : length (frm s) = nn u;
  wf_yes : length (yes s) = nq u;
  wf_no : length (no s) = nq u;
  wf_le : forall a, rep s a <= a;
  wf_idem : forall a, rep s (rep s a) = rep s a;
  wf_canon : forall a, rep s a <> a -> nth a (frm s) None = None
}.

Record le_st (s t : state) : Prop := Le {
  le_len : length (cls s) = length (cls t);
  le_same : forall a b, rep s a = rep s b -> rep t a = rep t b;
  le_form : forall a f, formT s a = Some f -> formT t a = Some f;
  le_yes : forall q, yesb s q = true -> yesb t q = true;
  le_no : forall q, nob s q = true -> nob t q = true
}.

Definition holds (s : state) (x : upd) : Prop :=
  match x with
  | UMerge a b => a < length (cls s) /\ b < length (cls s) /\ rep s a = rep s b
  | UForm a f => a < length (cls s) /\ formT s a = Some f
  | UYes q => yesb s q = true
  | UNo q => nob s q = true
  | UBad => False
  end.

Lemma le_refl s : le_st s s.
Proof. split; auto. Qed.
Lemma le_trans s t r : le_st s t -> le_st t r -> le_st s r.
Proof. intros [] []; split; auto. congruence. Qed.

Lemma holds_mono s t x : le_st s t -> holds s x -> holds t x.
Proof.
  intros H. destruct x; simpl; rewrite <- ?(le_len _ _ H).
  - intros (A & B & C). repeat split; auto. apply (le_same _ _ H); exact C.
  - intros (A & B). split; auto. apply (le_form _ _ H); exact B.
  - apply (le_yes _ _ H).
  - apply (le_no _ _ H).
  - auto.
Qed.

Lemma rep_out u s a : wf u s -> nn u <= a -> rep s a = a.
Proof. intros W H. unfold rep. apply nth_overflow. rewrite (wf_cls _ _ W). exact H. Qed.
Lemma rep_lt u s a : wf u s -> a < nn u -> rep s a < nn u.
Proof. intros W H. pose proof (wf_le _ _ W a). lia. Qed.

Lemma nth_upd {A} (l : list A) n m x d :
  nth m (upd_nth n x l) d = if (m =? n) && (n <? length l) then x else nth m l d.
Proof.
  revert n m; induction l as [|y l IH]; intros n m.
  - destruct n; simpl; rewrite andb_false_r; reflexivity.
  - destruct n as [|n], m as [|m]; try reflexivity. simpl upd_nth. simpl nth. apply IH.
Qed.
Lemma len_upd {A} (l : list A) n x : length (upd_nth n x l) = length l.
Proof.
  revert n; induction l as [|y l IH]; intros n; [destruct n; reflexivity|].
  destruct n; simpl; auto.
Qed.

Lemma nth_relabel hi lo l a d :
  nth a (relabel hi lo l) d = if a <? length l then (if nth a l d =? hi then lo else nth a l d) else d.
Proof.
  unfold relabel. revert a; induction l as [|y l IH]; intros a.
  - destruct a; reflexivity.
  - destruct a as [|a]; [reflexivity|]. simpl map. simpl nth. apply IH.
Qed.

Lemma nth_repeat_none {A} n a : nth a (repeat (@None A) n) None = None.
Proof. revert a; induction n; intros [|a]; simpl; auto. Qed.
Lemma nth_repeat_false n a : nth a (repeat false n) false = false.
Proof. revert a; induction n; intros [|a]; simpl; auto. Qed.

Lemma rep_init n q a : rep (init n q) a = a.
Proof.
  unfold rep, init; simpl. destruct (le_lt_dec n a).
  - apply nth_overflow. rewrite length_seq; auto.
  - rewrite seq_nth; auto.
Qed.
Lemma wf_start u : wf u (start u).
Proof.
  unfold start. split; try (intros; rewrite ?rep_init; auto; fail).
  - apply length_seq. - apply repeat_length. - apply repeat_length. - apply repeat_length.
  - intros a H; rewrite rep_init in H; congruence.
Qed.

(* ------------------------------------------------------------------ one conclusion *)
Section Merge.
Variables (u : unit_) (s : state) (x y : nat).
Hypothesis W : wf u s.
Hypothesis Hx : x < nn u. Hypothesis Hy : y < nn u.
Hypothesis Rx : rep s x = x. Hypothesis Ry : rep s y = y.
Hypothesis D : x <> y.
Variable g : option form.
Hypothesis Gx : forall f, nth x (frm s) None = Some f -> g = Some f.
Hypothesis Gy : forall f, nth y (frm s) None = Some f -> g = Some f.
Hypothesis Gs : forall f, g = Some f -> nth x (frm s) None = Some f \/ nth y (frm s) None = Some f.
Let lo := Nat.min x y.
Let hi := Nat.max x y.
Let s' := St (relabel hi lo (cls s)) (upd_nth lo g (upd_nth hi None (frm s))) (yes s) (no s).

Lemma lohi : lo <> hi /\ lo <= hi /\ lo < nn u /\ hi < nn u /\ rep s lo = lo /\ rep s hi = hi /\
  (lo = x /\ hi = y \/ lo = y /\ hi = x).
Proof.
  unfold lo, hi. destruct (le_lt_dec x y).
  - rewrite Nat.min_l, Nat.max_r by lia. repeat split; auto; lia.
  - rewrite Nat.min_r, Nat.max_l by lia. repeat split; auto; lia.
Qed.

Lemma rep_m a : rep s' a = if rep s a =? hi then lo else rep s a.
Proof.
  destruct lohi as (_ & _ & _ & Hh & _). unfold rep at 1, s'; simpl. rewrite nth_relabel.
  destruct (a <? length (cls s)) eqn:E; [reflexivity|].
  apply Nat.ltb_ge in E. rewrite (wf_cls _ _ W) in E.
  rewrite (rep_out u s a W E). destruct (a =? hi) eqn:F; auto. apply Nat.eqb_eq in F; lia.
Qed.

Lemma form_m a : formT s' a = if rep s' a =? lo then g else formT s a.
Proof.
  destruct lohi as (Dl & _ & Hl & Hh & _). unfold formT at 1. unfold s' at 2; simpl.
  rewrite nth_upd, len_upd, (wf_frm _ _ W).
  assert (lo <? nn u = true) as -> by (apply Nat.ltb_lt; auto). rewrite andb_true_r.
  destruct (rep s' a =? lo) eqn:E; auto.
  rewrite nth_upd, (wf_frm _ _ W).
  assert (hi <? nn u = true) as -> by (apply Nat.ltb_lt; auto). rewrite andb_true_r.
  apply Nat.eqb_neq in E. rewrite rep_m in *. unfold formT.
  destruct (rep s a =? hi) eqn:F; [congruence|]. rewrite F. reflexivity.
Qed.

Lemma merge_wf : wf u s'.
Proof.
  destruct lohi as (Dl & Ll & Hl & Hh & Rl & Rh & _).
  split.
  - simpl. unfold relabel. rewrite length_map. apply (wf_cls _ _ W).
  - simpl. rewrite !len_upd. apply (wf_frm _ _ W).
  - apply (wf_yes _ _ W).
  - apply (wf_no _ _ W).
  - intros a. rewrite rep_m. pose proof (wf_le _ _ W a). destruct (rep s a =? hi) eqn:E; auto.
    apply Nat.eqb_eq in E. lia.
  - intros a. rewrite (rep_m (rep s' a)). rewrite (rep_m a).
    destruct (rep s a =? hi) eqn:E.
    + rewrite Rl. destruct (lo =? hi) eqn:F; auto.
    + rewrite (wf_idem _ _ W), E. reflexivity.
  - intros a H. simpl. rewrite nth_upd, len_upd, (wf_frm _ _ W).
    destruct (a =? lo) eqn:E.
    + apply Nat.eqb_eq in E; subst a. exfalso. apply H. rewrite rep_m, Rl.
      destruct (lo =? hi) eqn:F; auto.
    + simpl. rewrite nth_upd, (wf_frm _ _ W).
      assert (hi <? nn u = true) as -> by (apply Nat.ltb_lt; auto). rewrite andb_true_r.
      destruct (a =? hi) eqn:F; auto.
      apply (wf_canon _ _ W). intro Q. apply H. rewrite rep_m, Q, F. reflexivity.
Qed.

Lemma cls_xy a : rep s a = x \/ rep s a = y -> rep s' a = lo.
Proof.
  destruct lohi as (Dl & _ & _ & _ & _ & _ & [[E F]|[E F]]); intros [H|H]; rewrite rep_m, H;
    destruct (_ =? hi) eqn:Q; auto; apply Nat.eqb_neq in Q; congruence.
Qed.
Lemma cls_lo a : rep s' a = lo -> rep s a = x \/ rep s a = y.
Proof.
  destruct lohi as (_ & _ & _ & _ & _ & _ & C). rewrite rep_m.
  destruct (rep s a =? hi) eqn:E; intros H.
  - apply Nat.eqb_eq in E. destruct C as [[_ F]|[_ F]]; rewrite E, F; auto.
  - destruct C as [[F _]|[F _]]; rewrite F in H; auto.
Qed.

Lemma merge_le : le_st s s'.
Proof.
  split.
  - simpl. unfold relabel. rewrite length_map; auto.
  - intros a b H. rewrite !rep_m, H. reflexivity.
  - intros a f H. rewrite form_m. destruct (rep s' a =? lo) eqn:E; auto.
    apply Nat.eqb_eq in E. destruct (cls_lo _ E) as [Q|Q]; unfold formT in H; rewrite Q in H; auto.
  - auto.
  - auto.
Qed.

Lemma merge_lub t : wf u t -> le_st s t -> rep t x = rep t y -> le_st s' t.
Proof.
  intros Wt L E.
  assert (Cx : forall a, rep s a = x \/ rep s a = y -> rep t a = rep t x).
  { intros a [H|H].
    - apply (le_same _ _ L). congruence.
    - rewrite E. apply (le_same _ _ L). congruence. }
  split.
  - simpl. unfold relabel. rewrite length_map. apply (le_len _ _ L).
  - intros a b H. destruct (Nat.eq_dec (rep s' a) lo) as [Q|Q].
    + assert (Q' : rep s' b = lo) by congruence.
      rewrite (Cx a (cls_lo _ Q)), (Cx b (cls_lo _ Q')). reflexivity.
    + apply (le_same _ _ L). assert (Q' : rep s' b <> lo) by congruence.
      rewrite !rep_m in *. destruct (rep s a =? hi), (rep s b =? hi); congruence.
  - intros a f H. rewrite form_m in H. destruct (rep s' a =? lo) eqn:Q.
    + apply Nat.eqb_eq in Q. apply cls_lo in Q. unfold formT at 1. rewrite (Cx a Q).
      destruct (Gs _ H) as [F|F].
      * apply (le_form _ _ L x). unfold formT. rewrite Rx. exact F.
      * rewrite E. apply (le_form _ _ L y). unfold formT. rewrite Ry. exact F.
    + apply (le_form _ _ L). exact H.
  - apply (le_yes _ _ L).
  - apply (le_no _ _ L).
Qed.
End Merge.

Lemma merge_cases u s a b s' : wf u s -> merge s a b = Some s' ->
  a < nn u /\ b < nn u /\
  ((rep s a = rep s b /\ s' = s) \/
   (rep s a <> rep s b /\ exists g,
      (forall f, nth (rep s a) (frm s) None = Some f -> g = Some f) /\
      (forall f, nth (rep s b) (frm s) None = Some f -> g = Some f) /\
      (forall f, g = Some f -> nth (rep s a) (frm s) None = Some f \/ nth (rep s b) (frm s) None = Some f) /\
      s' = St (relabel (Nat.max (rep s a) (rep s b)) (Nat.min (rep s a) (rep s b)) (cls s))
              (upd_nth (Nat.min (rep s a) (rep s b)) g
                 (upd_nth (Nat.max (rep s a) (rep s b)) None (frm s))) (yes s) (no s))).
Proof.
  intros W H. unfold merge, inr_ in H. rewrite (wf_cls _ _ W) in H.
  destruct (a <? nn u) eqn:Ha; [|discriminate]. destruct (b <? nn u) eqn:Hb; [|discriminate].
  apply Nat.ltb_lt in Ha, Hb. simpl in H. split; auto. split; auto.
  destruct (rep s a =? rep s b) eqn:E.
  - left. apply Nat.eqb_eq in E. split; [exact E | congruence].
  - right. apply Nat.eqb_neq in E. split; auto.
    assert (P : forall g : option form,
      (forall f, nth (rep s a) (frm s) None = Some f -> g = Some f) ->
      (forall f, nth (rep s b) (frm s) None = Some f -> g = Some f) ->
      (forall f, g = Some f -> nth (rep s a) (frm s) None = Some f \/ nth (rep s b) (frm s) None = Some f) ->
      s' = St (relabel (Nat.max (rep s a) (rep s b)) (Nat.min (rep s a) (rep s b)) (cls s))
              (upd_nth (Nat.min (rep s a) (rep s b)) g
                 (upd_nth (Nat.max (rep s a) (rep s b)) None (frm s))) (yes s) (no s) ->
      exists g,
      (forall f, nth (rep s a) (frm s) None = Some f -> g = Some f) /\
      (forall f, nth (rep s b) (frm s) None = Some f -> g = Some f) /\
      (forall f, g = Some f -> nth (rep s a) (frm s) None = Some f \/ nth (rep s b) (frm s) None = Some f) /\
      s' = St (relabel (Nat.max (rep s a) (rep s b)) (Nat.min (rep s a) (rep s b)) (cls s))
              (upd_nth (Nat.min (rep s a) (rep s b)) g
                 (upd_nth (Nat.max (rep s a) (rep s b)) None (frm s))) (yes s) (no s)).
    { intros g A B C D. exists g. auto. }
    destruct (nth (rep s a) (frm s) None) as [f|] eqn:Fa;
      destruct (nth (rep s b) (frm s) None) as [h|] eqn:Fb.
    + destruct (form_eqb f h) eqn:Q; [|discriminate]. apply form_eqb_eq in Q; subst h.
      apply (P (Some f)); [intros; congruence | intros; congruence | intros g G; left; congruence | inversion H; reflexivity].
    + apply (P (Some f)); [intros; congruence | intros; congruence | intros g G; left; congruence | inversion H; reflexivity].
    + apply (P (Some h)); [intros; congruence | intros; congruence | intros g G; right; congruence | inversion H; reflexivity].
    + apply (P None); [intros; congruence | intros; congruence | intros; congruence | inversion H; reflexivity].
Qed.

Lemma merge_ok u s a b s' : wf u s -> merge s a b = Some s' -> wf u s' /\ le_st s s' /\ holds s' (UMerge a b).
Proof.
  intros W H. destruct (merge_cases _ _ _ _ _ W H) as (Ha & Hb & [[E ->]|(E & g & Gx & Gy & Gs & ->)]).
  - split; auto. split; [apply le_refl|]. simpl. rewrite (wf_cls _ _ W). auto.
  - pose proof (rep_lt _ _ _ W Ha). pose proof (rep_lt _ _ _ W Hb).
    split; [apply merge_wf; auto; apply (wf_idem _ _ W)|].
    split; [eapply merge_le; eauto; apply (wf_idem _ _ W)|].
    simpl. unfold relabel. rewrite length_map, (wf_cls _ _ W). split; auto. split; auto.
    change (map _ (cls s)) with (relabel (Nat.max (rep s a) (rep s b)) (Nat.min (rep s a) (rep s b)) (cls s)).
    transitivity (Nat.min (rep s a) (rep s b)); [|symmetry];
      eapply (cls_xy u s (rep s a) (rep s b)); eauto; apply (wf_idem _ _ W).
Qed.

Lemma merge_min u s t a b : wf u s -> wf u t -> le_st s t -> holds t (UMerge a b) ->
  exists s', merge s a b = Some s' /\ le_st s' t.
Proof.
  intros W Wt L (Ha & Hb & E). rewrite (wf_cls _ _ Wt) in Ha, Hb.
  assert (Ex : rep t (rep s a) = rep t (rep s b)).
  { rewrite (le_same _ _ L (rep s a) a) by apply (wf_idem _ _ W).
    rewrite (le_same _ _ L (rep s b) b) by apply (wf_idem _ _ W). exact E. }
  assert (Fm : forall f g, nth (rep s a) (frm s) None = Some f -> nth (rep s b) (frm s) None = Some g -> f = g).
  { intros f g F G. apply (le_form _ _ L) in F. apply (le_form _ _ L) in G.
    unfold formT in F, G. rewrite E in F. congruence. }
  destruct (merge s a b) as [s'|] eqn:M.
  - exists s'. split; auto.
    destruct (merge_cases _ _ _ _ _ W M) as (_ & _ & [[_ ->]|(D & g & Gx & Gy & Gs & ->)]); auto.
    eapply merge_lub; eauto using rep_lt; apply (wf_idem _ _ W).
  - exfalso. unfold merge, inr_ in M. rewrite (wf_cls _ _ W) in M.
    apply Nat.ltb_lt in Ha, Hb. rewrite Ha, Hb in M. simpl in M.
    destruct (rep s a =? rep s b); [discriminate|].
    destruct (nth (rep s a) (frm s) None) as [f|] eqn:F;
      destruct (nth (rep s b) (frm s) None) as [g|] eqn:G; try discriminate.
    rewrite (Fm f g eq_refl eq_refl) in M.
    assert (Q : form_eqb g g = true) by (apply form_eqb_eq; auto). rewrite Q in M. discriminate.
Qed.

Lemma setform_ok u s a f s' : wf u s -> setform s a f = Some s' -> wf u s' /\ le_st s s' /\ holds s' (UForm a f).
Proof.
  intros W H. unfold setform, inr_ in H. rewrite (wf_cls _ _ W) in H.
  destruct (a <? nn u) eqn:Ha; [|discriminate]. apply Nat.ltb_lt in Ha.
  destruct (formT s a) as [g|] eqn:F.
  - destruct (form_eqb g f) eqn:Q; [|discriminate]. apply form_eqb_eq in Q; subst. inversion H; subst.
    split; auto. split; [apply le_refl|]. simpl. rewrite (wf_cls _ _ W). auto.
  - inversion H; subst; clear H. pose proof (rep_lt _ _ _ W Ha) as Hr.
    set (s' := St _ _ _ _).
    assert (FT : forall b, formT s' b = if rep s b =? rep s a then Some f else formT s b).
    { intros b. unfold formT, s', rep; simpl. fold (rep s b). fold (rep s a).
      rewrite nth_upd, (wf_frm _ _ W).
      assert (rep s a <? nn u = true) as -> by (apply Nat.ltb_lt; auto). rewrite andb_true_r. reflexivity. }
    split; [|split].
    + split; try apply W.
      * simpl. rewrite len_upd. apply W.
      * intros b N0. simpl. rewrite nth_upd. change (rep s' b) with (rep s b) in N0.
        destruct (b =? rep s a) eqn:Q.
        -- apply Nat.eqb_eq in Q; subst. rewrite (wf_idem _ _ W) in N0; congruence.
        -- simpl. apply (wf_canon _ _ W); auto.
    + split; auto.
      intros b g G. rewrite FT. destruct (rep s b =? rep s a) eqn:Q; auto.
      apply Nat.eqb_eq in Q. unfold formT in G, F. rewrite Q in G. congruence.
    + simpl. rewrite (wf_cls _ _ W). split; auto. rewrite FT, Nat.eqb_refl. reflexivity.
Qed.

Lemma setform_min u s t a f : wf u s -> wf u t -> le_st s t -> holds t (UForm a f) ->
  exists s', setform s a f = Some s' /\ le_st s' t.
Proof.
  intros W Wt L (Ha & F). rewrite (wf_cls _ _ Wt) in Ha.
  unfold setform, inr_. rewrite (wf_cls _ _ W). assert (a <? nn u = true) as -> by (apply Nat.ltb_lt; auto).
  destruct (formT s a) as [g|] eqn:G.
  - pose proof (le_form _ _ L _ _ G). assert (g = f) by congruence. subst.
    assert (Q : form_eqb f f = true) by (apply form_eqb_eq; auto). rewrite Q. eauto.
  - eexists. split; [reflexivity|]. split.
    + simpl. apply (le_len _ _ L).
    + intros b c H. apply (le_same _ _ L). exact H.
    + intros b g H. unfold formT at 1 in H. unfold rep in H; simpl in H. fold (rep s b) (rep s a) in H.
      rewrite nth_upd, (wf_frm _ _ W) in H.
      assert (rep s a <? nn u = true) as Q by (apply Nat.ltb_lt; eapply rep_lt; eauto).
      rewrite Q, andb_true_r in H. destruct (rep s b =? rep s a) eqn:E.
      * apply Nat.eqb_eq in E. inversion H; subst g. unfold formT. rewrite (le_same _ _ L _ _ E). exact F.
      * apply (le_form _ _ L). exact H.
    + apply (le_yes _ _ L).
    + apply (le_no _ _ L).
Qed.

Lemma bit_ok q (l : list bool) : q < length l -> forall p,
  nth p (upd_nth q true l) false = if p =? q then true else nth p l false.
Proof. intros H p. rewrite nth_upd. apply Nat.ltb_lt in H. rewrite H, andb_true_r. reflexivity. Qed.

Lemma apply_ok u s x s' : wf u s -> apply s x = Some s' -> wf u s' /\ le_st s s' /\ holds s' x.
Proof.
  intros W H. destruct x as [a b|a f|q|q|]; simpl in H.
  - eapply merge_ok; eauto.
  - eapply setform_ok; eauto.
  - destruct (q <? length (yes s)) eqn:Q; [|discriminate]. apply Nat.ltb_lt in Q. inversion H; subst; clear H.
    split; [|split].
    + split; try apply W. simpl. rewrite len_upd. apply W.
    + split; auto. intros p. unfold yesb; simpl. rewrite (bit_ok q) by auto. destruct (p =? q); auto.
    + simpl. unfold yesb; simpl. rewrite (bit_ok q), Nat.eqb_refl by auto. reflexivity.
  - destruct (q <? length (no s)) eqn:Q; [|discriminate]. apply Nat.ltb_lt in Q. inversion H; subst; clear H.
    split; [|split].
    + split; try apply W. simpl. rewrite len_upd. apply W.
    + split; auto. intros p. unfold nob; simpl. rewrite (bit_ok q) by auto. destruct (p =? q); auto.
    + simpl. unfold nob; simpl. rewrite (bit_ok q), Nat.eqb_refl by auto. reflexivity.
  - discriminate.
Qed.

(* the range of requirement numbers is that of the state *)
Definition fits (u : unit_) (x : upd) : Prop :=
  match x with UYes q | UNo q => q < nq u | _ => True end.

Lemma apply_min u s t x : wf u s -> wf u t -> le_st s t -> holds t x -> fits u x ->
  exists s', apply s x = Some s' /\ le_st s' t.
Proof.
  intros W Wt L H Fi. destruct x as [a b|a f|q|q|]; simpl in *.
  - eapply merge_min; eauto.
  - eapply setform_min; eauto.
  - rewrite (wf_yes _ _ W). apply Nat.ltb_lt in Fi. rewrite Fi. apply Nat.ltb_lt in Fi.
    eexists; split; [reflexivity|]. split; try apply L.
    intros p. unfold yesb; simpl. rewrite (bit_ok q) by (rewrite (wf_yes _ _ W); auto).
    destruct (p =? q) eqn:E; [apply Nat.eqb_eq in E; subst; auto | apply (le_yes _ _ L)].
  - rewrite (wf_no _ _ W). apply Nat.ltb_lt in Fi. rewrite Fi. apply Nat.ltb_lt in Fi.
    eexists; split; [reflexivity|]. split; try apply L.
    intros p. unfold nob; simpl. rewrite (bit_ok q) by (rewrite (wf_no _ _ W); auto).
    destruct (p =? q) eqn:E; [apply Nat.eqb_eq in E; subst; auto | apply (le_no _ _ L)].
  - destruct H.
Qed.

Lemma apply_all_ok u us : forall s s', wf u s -> apply_all us s = Some s' ->
  wf u s' /\ le_st s s' /\ Forall (holds s') us.
Proof.
  induction us as [|x r IH]; intros s s' W H; simpl in H.
  - inversion H; subst. auto using le_refl.
  - destruct (apply s x) as [s1|] eqn:A; [|discriminate].
    destruct (apply_ok _ _ _ _ W A) as (W1 & L1 & H1).
    destruct (IH _ _ W1 H) as (W2 & L2 & F). split; auto. split; [eapply le_trans; eauto|].
    constructor; auto. eapply holds_mono; eauto.
Qed.

Lemma apply_all_min u us : forall s t, wf u s -> wf u t -> le_st s t -> Forall (holds t) us ->
  Forall (fits u) us -> exists s', apply_all us s = Some s' /\ le_st s' t.
Proof.
  induction us as [|x r IH]; intros s t W Wt L H Fi; simpl; eauto.
  inversion H; subst. inversion Fi; subst.
  destruct (apply_min u s t x) as (s1 & A & L1); auto. rewrite A.
  destruct (apply_ok _ _ _ _ W A) as (W1 & _ & _). eauto.
Qed.
