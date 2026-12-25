From M3 Require Export Marks.
Strategy opaque [jumps jumps_ targets flow_ inst signature construction matchc].
Section Six.
Variable P : program.
Ltac split_ k := repeat (first [ progress k | match goal with
  | H : In _ [] |- _ => destruct H
  | H : In _ (ocons (item6 _ _ _)) |- _ => unfold item6 in H
  | H : In _ (ofall (falls _)) |- _ => cbn [ofall falls] in H
  | H : In _ (oopen (bind_ _ _ _ _ _ _)) |- _ => unfold bind_, flow in H
  | H : In _ (oopen (_ +++ _)) |- _ => rewrite o_app in H
  | H : In _ (ocons (construct _)) |- _ => cbn [ocons construct] in H
  | H : In _ (oopen (opened _)) |- _ => cbn [oopen opened] in H
  | H : In _ (omarks (mark _)) |- _ => cbn [omarks mark] in H
  | H : In _ (omarks (bind_ _ _ _ _ _ _)) |- _ => unfold bind_, flow in H
  | H : In _ (omarks (_ +++ _)) |- _ => rewrite m_app in H
  | H : In _ (omarks (value_to _ _ _ _)) |- _ => unfold value_to in H
  | H : In _ (omarks (void_to _ _)) |- _ => unfold void_to in H
  | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H|H]
  | H : In _ (omarks (mapi _ _ _)) |- _ => apply mapi_marks in H; destruct H as (? & ? & ? & H)
  | H : In _ (ocons (mapi _ _ _)) |- _ => apply mapi_cons in H; destruct H as (? & ? & ? & H)
  | H : In _ (ofall (mapi _ _ _)) |- _ => apply mapi_fall in H; destruct H as (? & ? & ? & H)
  | H : In _ (oopen (mapi _ _ _)) |- _ => apply mapi_open in H; destruct H as (? & ? & ? & H)
  | H : In ?x (_ :: _) |- _ => destruct H as [H|H]; [subst x || (inversion H; subst; clear H)|]
  | H : context [match ?x with _ => _ end] |- _ => destruct x eqn:?
  | H : None = Some _ |- _ => discriminate H
  end ]).
Ltac start := unfold local, local_e, local_p, local_s.
Ltac close_fall := try solve [constructor]; try match goal with H : In _ (ofall (falls _)) |- _ => cbn in H end.
Ltac close_cons := try solve [econstructor; (reflexivity || assumption)].
Ltac close_open := try solve [constructor; unfold is_open; match goal with H : written_ann _ = None |- _ => rewrite H; reflexivity end].
Ltac bools := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  end.
Ltac notj := first [ eassumption
  | match goal with E : snd ?a = _ |- _ => rewrite E; assumption end ].
Ltac close_marks := bools; try subst; try first
  [ solve [eapply g_void; constructor; (eassumption || reflexivity || (match goal with H : block_expresses _ _ = _ |- _ => rewrite H; assumption end))]
  | solve [eapply g_break; eassumption]
  | solve [eapply g_value; [econstructor; eassumption | notj]]
  | solve [match goal with H : nth_error _ _ = Some ?arm |- _ =>
             eapply g_value; [eapply y_arm; exact H | notj] end]
  | solve [match goal with |- gives_at _ (XE _ _ (EAssign (EName _) ?r) _) (bkey ?d) =>
             eapply g_stored; [apply s_assign; eassumption | notj] end]
  | solve [match goal with |- gives_at _ (XS ?q ?g (SLet ?x ?a (Some ?y))) ?q =>
             change (gives_at P (XS q g (SLet x a (Some y))) (bkey (Bd (tyof q) true q x))) end;
           eapply g_stored; [apply s_init, s_let; assumption | notj]]
  | solve [match goal with |- gives_at _ (XS ?q ?g (SStatic ?x ?a ?y)) ?q =>
             change (gives_at P (XS q g (SStatic x a y)) (bkey (Bd (tyof q) true q x))) end;
           eapply g_stored; [apply s_init, s_static; assumption | notj]]
  ].
Lemma sound_fall c h : In h (ofall (local P c)) -> may_fall c h.
Proof.
  destruct c as [q g x o|q g pt v|q g s]; start.
  - destruct x; cbv beta iota; fg; intros H; split_ fh; try subst; close_fall.
  - destruct pt; cbv beta iota; fg; intros H; split_ fh; try subst; close_fall.
  - destruct s; cbv beta iota; fg; intros H; split_ fh; try subst; close_fall.
Qed.
Lemma sound_cons c h : In h (ocons (local P c)) -> is_value_construct P c h.
Proof.
  destruct c as [q g x o|q g pt v|q g s]; start.
  - destruct x; cbv beta iota; cg; intros H; split_ ch; try subst; close_cons.
  - destruct pt; cbv beta iota; cg; intros H; split_ ch; try subst; close_cons.
  - destruct s; cbv beta iota; cg; intros H; split_ ch; try subst; close_cons.
Qed.
Lemma sound_open c h : In h (oopen (local P c)) -> introduces c h.
Proof.
  destruct c as [q g x o|q g pt v|q g s]; start.
  - destruct x; cbv beta iota; og; intros H; split_ oh; try subst; close_open.
  - destruct pt; cbv beta iota; og; intros H; split_ oh; try subst; close_open.
  - destruct s; cbv beta iota; og; intros H; split_ oh; try subst; close_open.
Qed.
Lemma sound_marks c h : In h (omarks (local P c)) -> gives_at P c h.
Proof.
  destruct c as [q g x o|q g pt v|q g s]; start.
  - destruct x; cbv beta iota; mg; intros H; try match goal with els : option (option string * expr) |- _ => destruct els as [[? ?]|] end; split_ mh; try subst; close_marks.
  - destruct pt; cbv beta iota; mg; intros H; split_ mh; try subst; close_marks.
  - destruct s; cbv beta iota; mg; intros H; split_ mh; try subst; close_marks.
Qed.
End Six.
