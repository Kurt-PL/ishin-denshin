(* The other outputs: what receives a value, what is a construct, what may fall through, what is introduced. *)
From M3 Require Export Reqsnd.
Strategy opaque [jumps jumps_ targets flow_ inst signature construction matchc].

Section Five.
Variable P : program.
Lemma m_app a b : omarks (a +++ b) = omarks a ++ omarks b. Proof. reflexivity. Qed.
Lemma m_R l : omarks (R l) = []. Proof. reflexivity. Qed.
Lemma m_Q l : omarks (Q l) = []. Proof. reflexivity. Qed.
Lemma m_form a f ks : omarks (form_ a f ks) = []. Proof. reflexivity. Qed.
Lemma m_eq a b : omarks (eq_ a b) = []. Proof. reflexivity. Qed.
Lemma m_lit p f d : omarks (lit_ p f d) = []. Proof. reflexivity. Qed.
Lemma m_verdict p : omarks (verdict_ p) = []. Proof. reflexivity. Qed.
Lemma m_jump p : omarks (jump_ p) = []. Proof. reflexivity. Qed.
Lemma m_inst t p r s : omarks (instance_ t p r s) = []. Proof. reflexivity. Qed.
Lemma m_len g p t : omarks (lengths_ g p t) = []. Proof. reflexivity. Qed.
Lemma m_named x n : omarks (named_ x n) = []. Proof. reflexivity. Qed.
Lemma m_o0  : omarks (o0) = []. Proof. reflexivity. Qed.
Lemma m_bad  : omarks (bad) = []. Proof. reflexivity. Qed.
Lemma m_construct p : omarks (construct p) = []. Proof. reflexivity. Qed.
Lemma m_falls p : omarks (falls p) = []. Proof. reflexivity. Qed.
Lemma m_opened d : omarks (opened d) = []. Proof. reflexivity. Qed.
Lemma m_flow y v a : omarks (flow P y v a) = []. Proof. unfold flow. destruct (jumps P y); reflexivity. Qed.
Lemma m_matched p a y s : omarks (matched_ P p a y s) = [].
Proof. unfold matched_. destruct a; unfold oapp, flow, eq_, instance_, R; destruct (jumps P y); reflexivity. Qed.
Lemma m_item6 p x : omarks (item6 P p x) = [].
Proof. unfold item6. destruct x; try destruct (jumps P _); reflexivity. Qed.
Lemma m_payload p a s f : omarks (payload_ P p a s f) = []. Proof. unfold payload_, R, Q. reflexivity. Qed.
Lemma m_condition p c bn e : omarks (condition_ P p c bn e) = [].
Proof. unfold condition_. destruct c; destruct bn; destruct e; reflexivity. Qed.
Lemma m_mapflow (args : list expr) (v : nat -> expr -> nm) (w : nat -> nm) i : omarks (mapi (fun i a => flow P a (v i a) (w i)) i args) = [].
Proof. revert i. induction args as [|x r IH]; intros i; [reflexivity|]. cbn [mapi]. rewrite m_app, m_flow, IH. reflexivity. Qed.
Lemma m_pointer p d i args : omarks (pointer_ P p d i args) = [].
Proof. unfold pointer_. rewrite !m_app, m_R, m_Q, m_mapflow. reflexivity. Qed.
Lemma m_through p r1 r2 a : omarks (fst (through p r1 r2 a)) = []. Proof. reflexivity. Qed.
Lemma m_idx n t l : omarks (idx_ n t l) = []. Proof. reflexivity. Qed.
Lemma c_app a b : ocons (a +++ b) = ocons a ++ ocons b. Proof. reflexivity. Qed.
Lemma c_R l : ocons (R l) = []. Proof. reflexivity. Qed.
Lemma c_Q l : ocons (Q l) = []. Proof. reflexivity. Qed.
Lemma c_form a f ks : ocons (form_ a f ks) = []. Proof. reflexivity. Qed.
Lemma c_eq a b : ocons (eq_ a b) = []. Proof. reflexivity. Qed.
Lemma c_lit p f d : ocons (lit_ p f d) = []. Proof. reflexivity. Qed.
Lemma c_verdict p : ocons (verdict_ p) = []. Proof. reflexivity. Qed.
Lemma c_jump p : ocons (jump_ p) = []. Proof. reflexivity. Qed.
Lemma c_inst t p r s : ocons (instance_ t p r s) = []. Proof. reflexivity. Qed.
Lemma c_len g p t : ocons (lengths_ g p t) = []. Proof. reflexivity. Qed.
Lemma c_named x n : ocons (named_ x n) = []. Proof. reflexivity. Qed.
Lemma c_o0  : ocons (o0) = []. Proof. reflexivity. Qed.
Lemma c_bad  : ocons (bad) = []. Proof. reflexivity. Qed.
Lemma c_falls p : ocons (falls p) = []. Proof. reflexivity. Qed.
Lemma c_mark p : ocons (mark p) = []. Proof. reflexivity. Qed.
Lemma c_opened d : ocons (opened d) = []. Proof. reflexivity. Qed.
Lemma c_flow y v a : ocons (flow P y v a) = []. Proof. unfold flow. destruct (jumps P y); reflexivity. Qed.
Lemma c_matched p a y s : ocons (matched_ P p a y s) = [].
Proof. unfold matched_. destruct a; unfold oapp, flow, eq_, instance_, R; destruct (jumps P y); reflexivity. Qed.
Lemma c_vto y v h : ocons (value_to P y v h) = []. Proof. unfold value_to. destruct (jumps P y); reflexivity. Qed.
Lemma c_void n h : ocons (void_to n h) = []. Proof. reflexivity. Qed.
Lemma c_bind p x a y s : ocons (bind_ P p x a y s) = [].
Proof.
  unfold bind_. destruct (written_ann a); destruct y as [y|]; try destruct (is_open a && negb (jumps P y))%bool eqn:?;
    unfold flow; try destruct (jumps P y); reflexivity.
Qed.
Lemma c_payload p a s f : ocons (payload_ P p a s f) = []. Proof. unfold payload_, R, Q. reflexivity. Qed.
Lemma c_condition p c bn e : ocons (condition_ P p c bn e) = [].
Proof. unfold condition_. destruct c; destruct bn; destruct e; reflexivity. Qed.
Lemma c_mapflow (args : list expr) (v : nat -> expr -> nm) (w : nat -> nm) i : ocons (mapi (fun i a => flow P a (v i a) (w i)) i args) = [].
Proof. revert i. induction args as [|x r IH]; intros i; [reflexivity|]. cbn [mapi]. rewrite c_app, c_flow, IH. reflexivity. Qed.
Lemma c_pointer p d i args : ocons (pointer_ P p d i args) = [].
Proof. unfold pointer_. rewrite !c_app, c_R, c_Q, c_mapflow. reflexivity. Qed.
Lemma c_through p r1 r2 a : ocons (fst (through p r1 r2 a)) = []. Proof. reflexivity. Qed.
Lemma c_idx n t l : ocons (idx_ n t l) = []. Proof. reflexivity. Qed.
Lemma f_app a b : ofall (a +++ b) = ofall a ++ ofall b. Proof. reflexivity. Qed.
Lemma f_R l : ofall (R l) = []. Proof. reflexivity. Qed.
Lemma f_Q l : ofall (Q l) = []. Proof. reflexivity. Qed.
Lemma f_form a f ks : ofall (form_ a f ks) = []. Proof. reflexivity. Qed.
Lemma f_eq a b : ofall (eq_ a b) = []. Proof. reflexivity. Qed.
Lemma f_lit p f d : ofall (lit_ p f d) = []. Proof. reflexivity. Qed.
Lemma f_verdict p : ofall (verdict_ p) = []. Proof. reflexivity. Qed.
Lemma f_jump p : ofall (jump_ p) = []. Proof. reflexivity. Qed.
Lemma f_inst t p r s : ofall (instance_ t p r s) = []. Proof. reflexivity. Qed.
Lemma f_len g p t : ofall (lengths_ g p t) = []. Proof. reflexivity. Qed.
Lemma f_named x n : ofall (named_ x n) = []. Proof. reflexivity. Qed.
Lemma f_o0  : ofall (o0) = []. Proof. reflexivity. Qed.
Lemma f_bad  : ofall (bad) = []. Proof. reflexivity. Qed.
Lemma f_construct p : ofall (construct p) = []. Proof. reflexivity. Qed.
Lemma f_mark p : ofall (mark p) = []. Proof. reflexivity. Qed.
Lemma f_opened d : ofall (opened d) = []. Proof. reflexivity. Qed.
Lemma f_flow y v a : ofall (flow P y v a) = []. Proof. unfold flow. destruct (jumps P y); reflexivity. Qed.
Lemma f_matched p a y s : ofall (matched_ P p a y s) = [].
Proof. unfold matched_. destruct a; unfold oapp, flow, eq_, instance_, R; destruct (jumps P y); reflexivity. Qed.
Lemma f_vto y v h : ofall (value_to P y v h) = []. Proof. unfold value_to. destruct (jumps P y); reflexivity. Qed.
Lemma f_void n h : ofall (void_to n h) = []. Proof. reflexivity. Qed.
Lemma f_item6 p x : ofall (item6 P p x) = [].
Proof. unfold item6. destruct x; try destruct (jumps P _); reflexivity. Qed.
Lemma f_bind p x a y s : ofall (bind_ P p x a y s) = [].
Proof.
  unfold bind_. destruct (written_ann a); destruct y as [y|]; try destruct (is_open a && negb (jumps P y))%bool eqn:?;
    unfold flow; try destruct (jumps P y); reflexivity.
Qed.
Lemma f_payload p a s f : ofall (payload_ P p a s f) = []. Proof. unfold payload_, R, Q. reflexivity. Qed.
Lemma f_condition p c bn e : ofall (condition_ P p c bn e) = [].
Proof. unfold condition_. destruct c; destruct bn; destruct e; reflexivity. Qed.
Lemma f_mapflow (args : list expr) (v : nat -> expr -> nm) (w : nat -> nm) i : ofall (mapi (fun i a => flow P a (v i a) (w i)) i args) = [].
Proof. revert i. induction args as [|x r IH]; intros i; [reflexivity|]. cbn [mapi]. rewrite f_app, f_flow, IH. reflexivity. Qed.
Lemma f_pointer p d i args : ofall (pointer_ P p d i args) = [].
Proof. unfold pointer_. rewrite !f_app, f_R, f_Q, f_mapflow. reflexivity. Qed.
Lemma f_through p r1 r2 a : ofall (fst (through p r1 r2 a)) = []. Proof. reflexivity. Qed.
Lemma f_idx n t l : ofall (idx_ n t l) = []. Proof. reflexivity. Qed.
Lemma o_app a b : oopen (a +++ b) = oopen a ++ oopen b. Proof. reflexivity. Qed.
Lemma o_R l : oopen (R l) = []. Proof. reflexivity. Qed.
Lemma o_Q l : oopen (Q l) = []. Proof. reflexivity. Qed.
Lemma o_form a f ks : oopen (form_ a f ks) = []. Proof. reflexivity. Qed.
Lemma o_eq a b : oopen (eq_ a b) = []. Proof. reflexivity. Qed.
Lemma o_lit p f d : oopen (lit_ p f d) = []. Proof. reflexivity. Qed.
Lemma o_verdict p : oopen (verdict_ p) = []. Proof. reflexivity. Qed.
Lemma o_jump p : oopen (jump_ p) = []. Proof. reflexivity. Qed.
Lemma o_inst t p r s : oopen (instance_ t p r s) = []. Proof. reflexivity. Qed.
Lemma o_len g p t : oopen (lengths_ g p t) = []. Proof. reflexivity. Qed.
Lemma o_named x n : oopen (named_ x n) = []. Proof. reflexivity. Qed.
Lemma o_o0  : oopen (o0) = []. Proof. reflexivity. Qed.
Lemma o_bad  : oopen (bad) = []. Proof. reflexivity. Qed.
Lemma o_construct p : oopen (construct p) = []. Proof. reflexivity. Qed.
Lemma o_falls p : oopen (falls p) = []. Proof. reflexivity. Qed.
Lemma o_mark p : oopen (mark p) = []. Proof. reflexivity. Qed.
Lemma o_flow y v a : oopen (flow P y v a) = []. Proof. unfold flow. destruct (jumps P y); reflexivity. Qed.
Lemma o_matched p a y s : oopen (matched_ P p a y s) = [].
Proof. unfold matched_. destruct a; unfold oapp, flow, eq_, instance_, R; destruct (jumps P y); reflexivity. Qed.
Lemma o_vto y v h : oopen (value_to P y v h) = []. Proof. unfold value_to. destruct (jumps P y); reflexivity. Qed.
Lemma o_void n h : oopen (void_to n h) = []. Proof. reflexivity. Qed.
Lemma o_item6 p x : oopen (item6 P p x) = [].
Proof. unfold item6. destruct x; try destruct (jumps P _); reflexivity. Qed.
Lemma o_payload p a s f : oopen (payload_ P p a s f) = []. Proof. unfold payload_, R, Q. reflexivity. Qed.
Lemma o_condition p c bn e : oopen (condition_ P p c bn e) = [].
Proof. unfold condition_. destruct c; destruct bn; destruct e; reflexivity. Qed.
Lemma o_mapflow (args : list expr) (v : nat -> expr -> nm) (w : nat -> nm) i : oopen (mapi (fun i a => flow P a (v i a) (w i)) i args) = [].
Proof. revert i. induction args as [|x r IH]; intros i; [reflexivity|]. cbn [mapi]. rewrite o_app, o_flow, IH. reflexivity. Qed.
Lemma o_pointer p d i args : oopen (pointer_ P p d i args) = [].
Proof. unfold pointer_. rewrite !o_app, o_R, o_Q, o_mapflow. reflexivity. Qed.
Lemma o_through p r1 r2 a : oopen (fst (through p r1 r2 a)) = []. Proof. reflexivity. Qed.
Lemma o_idx n t l : oopen (idx_ n t l) = []. Proof. reflexivity. Qed.
End Five.
Ltac mg := rewrite ?m_app, ?m_R, ?m_Q, ?m_form, ?m_eq, ?m_lit, ?m_verdict, ?m_jump, ?m_inst, ?m_len, ?m_named, ?m_o0, ?m_bad, ?m_construct, ?m_falls, ?m_opened, ?m_flow, ?m_matched, ?m_item6, ?m_payload, ?m_condition, ?m_pointer, ?m_through, ?m_idx, ?app_nil_l, ?app_nil_r.
Ltac mh := repeat (progress (rewrite m_app in * )); repeat (progress (rewrite m_R in * )); repeat (progress (rewrite m_Q in * )); repeat (progress (rewrite m_form in * )); repeat (progress (rewrite m_eq in * )); repeat (progress (rewrite m_lit in * )); repeat (progress (rewrite m_verdict in * )); repeat (progress (rewrite m_jump in * )); repeat (progress (rewrite m_inst in * )); repeat (progress (rewrite m_len in * )); repeat (progress (rewrite m_named in * )); repeat (progress (rewrite m_o0 in * )); repeat (progress (rewrite m_bad in * )); repeat (progress (rewrite m_construct in * )); repeat (progress (rewrite m_falls in * )); repeat (progress (rewrite m_opened in * )); repeat (progress (rewrite m_flow in * )); repeat (progress (rewrite m_matched in * )); repeat (progress (rewrite m_item6 in * )); repeat (progress (rewrite m_payload in * )); repeat (progress (rewrite m_condition in * )); repeat (progress (rewrite m_pointer in * )); repeat (progress (rewrite m_through in * )); repeat (progress (rewrite m_idx in * )); repeat (progress (rewrite app_nil_l in * )); repeat (progress (rewrite app_nil_r in * )); idtac.
Ltac cg := rewrite ?c_app, ?c_R, ?c_Q, ?c_form, ?c_eq, ?c_lit, ?c_verdict, ?c_jump, ?c_inst, ?c_len, ?c_named, ?c_o0, ?c_bad, ?c_falls, ?c_mark, ?c_opened, ?c_flow, ?c_matched, ?c_vto, ?c_void, ?c_bind, ?c_payload, ?c_condition, ?c_pointer, ?c_through, ?c_idx, ?app_nil_l, ?app_nil_r.
Ltac ch := repeat (progress (rewrite c_app in * )); repeat (progress (rewrite c_R in * )); repeat (progress (rewrite c_Q in * )); repeat (progress (rewrite c_form in * )); repeat (progress (rewrite c_eq in * )); repeat (progress (rewrite c_lit in * )); repeat (progress (rewrite c_verdict in * )); repeat (progress (rewrite c_jump in * )); repeat (progress (rewrite c_inst in * )); repeat (progress (rewrite c_len in * )); repeat (progress (rewrite c_named in * )); repeat (progress (rewrite c_o0 in * )); repeat (progress (rewrite c_bad in * )); repeat (progress (rewrite c_falls in * )); repeat (progress (rewrite c_mark in * )); repeat (progress (rewrite c_opened in * )); repeat (progress (rewrite c_flow in * )); repeat (progress (rewrite c_matched in * )); repeat (progress (rewrite c_vto in * )); repeat (progress (rewrite c_void in * )); repeat (progress (rewrite c_bind in * )); repeat (progress (rewrite c_payload in * )); repeat (progress (rewrite c_condition in * )); repeat (progress (rewrite c_pointer in * )); repeat (progress (rewrite c_through in * )); repeat (progress (rewrite c_idx in * )); repeat (progress (rewrite app_nil_l in * )); repeat (progress (rewrite app_nil_r in * )); idtac.
Ltac fg := rewrite ?f_app, ?f_R, ?f_Q, ?f_form, ?f_eq, ?f_lit, ?f_verdict, ?f_jump, ?f_inst, ?f_len, ?f_named, ?f_o0, ?f_bad, ?f_construct, ?f_mark, ?f_opened, ?f_flow, ?f_matched, ?f_vto, ?f_void, ?f_item6, ?f_bind, ?f_payload, ?f_condition, ?f_pointer, ?f_through, ?f_idx, ?app_nil_l, ?app_nil_r.
Ltac fh := repeat (progress (rewrite f_app in * )); repeat (progress (rewrite f_R in * )); repeat (progress (rewrite f_Q in * )); repeat (progress (rewrite f_form in * )); repeat (progress (rewrite f_eq in * )); repeat (progress (rewrite f_lit in * )); repeat (progress (rewrite f_verdict in * )); repeat (progress (rewrite f_jump in * )); repeat (progress (rewrite f_inst in * )); repeat (progress (rewrite f_len in * )); repeat (progress (rewrite f_named in * )); repeat (progress (rewrite f_o0 in * )); repeat (progress (rewrite f_bad in * )); repeat (progress (rewrite f_construct in * )); repeat (progress (rewrite f_mark in * )); repeat (progress (rewrite f_opened in * )); repeat (progress (rewrite f_flow in * )); repeat (progress (rewrite f_matched in * )); repeat (progress (rewrite f_vto in * )); repeat (progress (rewrite f_void in * )); repeat (progress (rewrite f_item6 in * )); repeat (progress (rewrite f_bind in * )); repeat (progress (rewrite f_payload in * )); repeat (progress (rewrite f_condition in * )); repeat (progress (rewrite f_pointer in * )); repeat (progress (rewrite f_through in * )); repeat (progress (rewrite f_idx in * )); repeat (progress (rewrite app_nil_l in * )); repeat (progress (rewrite app_nil_r in * )); idtac.
Ltac og := rewrite ?o_app, ?o_R, ?o_Q, ?o_form, ?o_eq, ?o_lit, ?o_verdict, ?o_jump, ?o_inst, ?o_len, ?o_named, ?o_o0, ?o_bad, ?o_construct, ?o_falls, ?o_mark, ?o_flow, ?o_matched, ?o_vto, ?o_void, ?o_item6, ?o_payload, ?o_condition, ?o_pointer, ?o_through, ?o_idx, ?app_nil_l, ?app_nil_r.
Ltac oh := repeat (progress (rewrite o_app in * )); repeat (progress (rewrite o_R in * )); repeat (progress (rewrite o_Q in * )); repeat (progress (rewrite o_form in * )); repeat (progress (rewrite o_eq in * )); repeat (progress (rewrite o_lit in * )); repeat (progress (rewrite o_verdict in * )); repeat (progress (rewrite o_jump in * )); repeat (progress (rewrite o_inst in * )); repeat (progress (rewrite o_len in * )); repeat (progress (rewrite o_named in * )); repeat (progress (rewrite o_o0 in * )); repeat (progress (rewrite o_bad in * )); repeat (progress (rewrite o_construct in * )); repeat (progress (rewrite o_falls in * )); repeat (progress (rewrite o_mark in * )); repeat (progress (rewrite o_flow in * )); repeat (progress (rewrite o_matched in * )); repeat (progress (rewrite o_vto in * )); repeat (progress (rewrite o_void in * )); repeat (progress (rewrite o_item6 in * )); repeat (progress (rewrite o_payload in * )); repeat (progress (rewrite o_condition in * )); repeat (progress (rewrite o_pointer in * )); repeat (progress (rewrite o_through in * )); repeat (progress (rewrite o_idx in * )); repeat (progress (rewrite app_nil_l in * )); repeat (progress (rewrite app_nil_r in * )); idtac.
