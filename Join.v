(* M.3.3: J is the least descriptor above all members under decay, and is undefined exactly where the
   members have none. *)
From M3 Require Export Common.

Lemma len_eqb_eq a b : len_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; rewrite ?Nat.eqb_eq, ?lenv_eqb_eq; split; congruence. Qed.
Lemma rho_eqb_eq a b : rho_eqb a b = true <-> a = b.
Proof.
  destruct a, b; simpl; rewrite ?andb_true_iff, ?len_eqb_eq, ?Nat.eqb_eq, ?String.eqb_eq;
    try (split; congruence). split; [intros []; congruence | intros H; inversion H; auto].
Qed.
Lemma desc_eqb_eq a b : desc_eqb a b = true <-> a = b.
Proof.
  destruct a, b; unfold desc_eqb; simpl. rewrite !andb_true_iff, tribe_eqb_eq, mods_eqb_eq, kind_eqb_eq, rho_eqb_eq.
  split; [intros [[[] ] ]; congruence | intros H; inversion H; auto].
Qed.

Record LE (d e : desc) : Prop := Mk_LE {
  LE_tribe : dt d = dt e \/ dt d = Excl \/ dt e = Unm;
  LE_atomic : m_atomic (dm d) = true -> m_atomic (dm e) = true;
  LE_vol : m_vol (dm d) = true -> m_vol (dm e) = true;
  LE_mut : m_mut (dm e) = true -> m_mut (dm d) = true;
  LE_kind : match dk d, dk e with
            | One, One => dr d = dr e \/ (dr d = RUnk /\ is_proto (dr e) = false)
            | One, Slc => (dr d = RUnk \/ is_arr (dr d) = true) /\ dr e = RUnk
            | Slc, Slc => dr d = dr e
            | Slc, One => False
            end
}.
Lemma le_LE d e : le d e = true <-> LE d e.
Proof.
  unfold le, tribe_le. rewrite !andb_true_iff, !orb_true_iff, tribe_eqb_eq.
  assert (K : (match dk d, dk e with
             | One, One => rho_eqb (dr d) (dr e) || rho_eqb (dr d) RUnk && negb (is_proto (dr e))
             | One, Slc => (rho_eqb (dr d) RUnk || is_arr (dr d)) && rho_eqb (dr e) RUnk
             | Slc, Slc => rho_eqb (dr d) (dr e)
             | Slc, One => false
             end = true) <->
            (match dk d, dk e with
            | One, One => dr d = dr e \/ (dr d = RUnk /\ is_proto (dr e) = false)
            | One, Slc => (dr d = RUnk \/ is_arr (dr d) = true) /\ dr e = RUnk
            | Slc, Slc => dr d = dr e
            | Slc, One => False
            end)).
  { destruct (dk d), (dk e); rewrite ?orb_true_iff, ?andb_true_iff, ?orb_true_iff, ?negb_true_iff, ?rho_eqb_eq;
      intuition discriminate. }
  assert (IB : forall x y : bool, implb x y = true <-> (x = true -> y = true)).
  { intros [] []; simpl; intuition discriminate. }
  assert (T : ((dt d = dt e \/ match dt d with Excl => true | _ => false end = true) \/ is_unm (dt e) = true)
              <-> (dt d = dt e \/ dt d = Excl \/ dt e = Unm)).
  { destruct (dt d), (dt e); simpl; intuition discriminate. }
  rewrite K, !IB, T. split.
  - intros [[[[? ?] ?] ?] ?]. constructor; auto.
  - intros [? ? ? ? ?]. auto.
Qed.

Lemma LE_refl d : LE d d.
Proof.
  constructor; auto. destruct (dk d); auto.
Qed.
Lemma LE_trans a b c : LE a b -> LE b c -> LE a c.
Proof.
  intros [T1 A1 V1 M1 K1] [T2 A2 V2 M2 K2]. constructor; auto.
  - destruct T1 as [?|[?|?]], T2 as [?|[?|?]]; try (left; congruence); auto; try congruence;
      try (right; left; congruence); right; right; congruence.
  - destruct (dk a), (dk b), (dk c); try contradiction.
    + destruct K1 as [E|[E P]], K2 as [F|[F Q]].
      * left; congruence.
      * right; split; congruence.
      * right; split; congruence.
      * right; split; auto.
    + destruct K2 as [K2 F]. split; auto. destruct K1 as [E|[E P]]; [rewrite E|]; auto.
    + destruct K1 as [K1 F]. split; auto. congruence.
    + congruence.
Qed.
Lemma LE_antisym a b : LE a b -> LE b a -> a = b.
Proof.
  intros [T1 A1 V1 M1 K1] [T2 A2 V2 M2 K2].
  destruct a as [ta m1 ka ra], b as [tb m2 kb rb]. simpl in *.
  assert (ta = tb) by (destruct T1 as [?|[?|?]], T2 as [?|[?|?]]; congruence).
  assert (m1 = m2).
  { destruct m1 as [x y z], m2 as [x' y' z']. simpl in *.
    assert (IFF : forall a b : bool, (a = true -> b = true) -> (b = true -> a = true) -> a = b).
    { intros [] [] H1 H2; try reflexivity; [specialize (H1 eq_refl) | specialize (H2 eq_refl)]; congruence. }
    rewrite (IFF x x'), (IFF y y'), (IFF z z'); auto. }
  assert (ka = kb) by (destruct ka, kb; auto; contradiction). subst.
  assert (ra = rb).
  { destruct kb; auto. destruct K1 as [|[E _]]; auto. destruct K2 as [|[F _]]; congruence. }
  congruence.
Qed.

(* descriptors that desc and J produce *)
Definition OK (d : desc) : Prop := dk d = Slc -> dr d = RUnk \/ is_proto (dr d) = true.
Lemma dok_OK d : dok d = true <-> OK d.
Proof.
  unfold dok, OK. destruct (dk d); [split; [congruence|auto]|].
  rewrite orb_true_iff, rho_eqb_eq. split; auto.
Qed.

Definition upper (K : list desc) (e : desc) : Prop := forall d, In d K -> LE d e.

(* the parts of J *)
Definition jtwo K := match lens K with l :: r => existsb (fun x => negb (len_eqb l x)) r | [] => false end.
Definition jkind K := if existsb (fun x => is_slc (dk x)) K || jtwo K then Slc else One.
Definition jmods K := Mods (forallb (fun x => m_mut (dm x)) K) (existsb (fun x => m_atomic (dm x)) K)
                          (existsb (fun x => m_vol (dm x)) K).

Definition jrho K : rho :=
  match jkind K with
  | Slc => RUnk
  | One => match lens K with
           | l :: _ => RArr l
           | [] => if existsb (fun x => is_other (dr x)) K then ROther else RUnk
           end
  end.
Arguments jrho : simpl never.
Arguments lens : simpl never.

Lemma J_unfold d K0 : let K := d :: K0 in
  J K =
  if is_slc (jkind K) && existsb (fun x => is_one (dk x) && (is_proto (dr x) || is_other (dr x))) K then JUndef else
  if existsb (fun x => is_one (dk x) && is_other (dr x)) K
     && existsb (fun x => is_one (dk x) && is_arr (dr x)) K then JUndef else
  match List.find (fun x => is_proto (dr x)) K with
  | Some p => if forallb (fun x => rho_eqb (dr x) (dr p)) K then JOk (Desc (jtribe d K) (jmods K) (jkind K) (dr p))
              else JUndef
  | None => JOk (Desc (jtribe d K) (jmods K) (jkind K) (jrho K))
  end.
Proof. reflexivity. Qed.

Lemma in_lens K l : In l (lens K) <-> exists d, In d K /\ dk d = One /\ dr d = RArr l.
Proof.
  unfold lens. rewrite in_flat_map. split.
  - intros (x & I & H). exists x. destruct (dk x) eqn:A; [|contradiction].
    destruct (dr x) eqn:B; try contradiction. destruct H as [<-|[]]. auto.
  - intros (d & I & A & B). exists d. split; auto. rewrite A, B. left; auto.
Qed.
Lemma jtwo_true K : jtwo K = true -> exists a b, In a (lens K) /\ In b (lens K) /\ a <> b.
Proof.
  unfold jtwo. destruct (lens K) as [|l r]; [discriminate|]. rewrite existsb_exists. intros (x & I & H).
  exists l, x. split; [left; auto|]. split; [right; auto|]. intros ->.
  apply negb_true_iff in H. assert (len_eqb x x = true) by (apply len_eqb_eq; auto). congruence.
Qed.
Lemma jtwo_false K : jtwo K = false -> forall a b, In a (lens K) -> In b (lens K) -> a = b.
Proof.
  unfold jtwo. destruct (lens K) as [|l r]; [intros _ a b []|]. intros H.
  assert (E : forall x, In x (l :: r) -> x = l).
  { intros x [->|I]; auto. destruct (len_eqb l x) eqn:Q; [apply len_eqb_eq in Q; auto|].
    assert (existsb (fun x => negb (len_eqb l x)) r = true).
    { apply existsb_exists. exists x. split; auto. rewrite Q; auto. }
    congruence. }
  intros a b A B. rewrite (E a A), (E b B). reflexivity.
Qed.

(* a slice among the upper bounds is forced *)
Lemma bound_slc K e : upper K e -> jkind K = Slc -> dk e = Slc.
Proof.
  intros U. unfold jkind. destruct (existsb (fun x => is_slc (dk x)) K) eqn:S; simpl.
  - intros _. apply existsb_exists in S. destruct S as (x & I & S). destruct (U x I) as [_ _ _ _ H].
    destruct (dk x); [discriminate|]. destruct (dk e); [contradiction|auto].
  - destruct (jtwo K) eqn:T; [|discriminate]. intros _. destruct (dk e) eqn:E; auto.
    apply jtwo_true in T. destruct T as (a & b & A & B & N). exfalso. apply N.
    apply in_lens in A, B. destruct A as (x & I & X1 & X2), B as (y & J0 & Y1 & Y2).
    destruct (U x I) as [_ _ _ _ Hx]. destruct (U y J0) as [_ _ _ _ Hy].
    rewrite X1, E, X2 in Hx. rewrite Y1, E, Y2 in Hy.
    destruct Hx as [Hx|[Hx _]]; [|discriminate]. destruct Hy as [Hy|[Hy _]]; [|discriminate]. congruence.
Qed.
Lemma one_one K : jkind K = One -> forall x, In x K -> dk x = One.
Proof.
  unfold jkind. destruct (existsb (fun x => is_slc (dk x)) K) eqn:S; simpl; [discriminate|].
  intros _ x I. destruct (dk x) eqn:E; auto.
  assert (existsb (fun x => is_slc (dk x)) K = true).
  { apply existsb_exists. exists x. rewrite E; auto. }
  congruence.
Qed.

Lemma jtribe_above d K x : In d K -> In x K ->
  dt x = jtribe d K \/ dt x = Excl \/ jtribe d K = Unm.
Proof.
  intros Id Ix. unfold jtribe. destruct (forallb _ K) eqn:F.
  - rewrite forallb_forall in F. apply F in Ix. apply tribe_eqb_eq in Ix. auto.
  - destruct (existsb _ K) eqn:E; auto.
    destruct (dt x) eqn:T; auto.
    assert (existsb (fun x => is_unm (dt x)) K = true).
    { apply existsb_exists. exists x. rewrite T; auto. }
    congruence.
Qed.
Lemma jtribe_least d K e : In d K -> upper K e -> jtribe d K = dt e \/ jtribe d K = Excl \/ dt e = Unm.
Proof.
  intros Id U. unfold jtribe. destruct (forallb _ K) eqn:F.
  - destruct (U d Id) as [H _ _ _ _]. auto.
  - destruct (existsb _ K) eqn:E.
    + apply existsb_exists in E. destruct E as (x & I & E). destruct (U x I) as [H _ _ _ _].
      destruct (dt x); try discriminate. destruct H as [H|[H|H]]; try discriminate; auto.
    + (* two tribes, neither %: one is $ and one & *)
      assert (NU : forall x, In x K -> dt x <> Unm).
      { intros x I H. assert (existsb (fun x => is_unm (dt x)) K = true).
        { apply existsb_exists. exists x. rewrite H; auto. }
        congruence. }
      assert (S : exists x, In x K /\ dt x = Shared).
      { destruct (existsb (fun x => tribe_eqb (dt x) Shared) K) eqn:S.
        - apply existsb_exists in S. destruct S as (x & I & S). apply tribe_eqb_eq in S. eauto.
        - exfalso. assert (X : forall x, In x K -> dt x = Excl).
          { intros x I. specialize (NU x I). destruct (dt x) eqn:T; auto; [|congruence].
            assert (existsb (fun x => tribe_eqb (dt x) Shared) K = true).
            { apply existsb_exists. exists x. rewrite T; auto. }
            congruence. }
          assert (forallb (fun x => tribe_eqb (dt x) (dt d)) K = true).
          { apply forallb_forall. intros x I. rewrite (X x I), (X d Id). reflexivity. }
          congruence. }
      destruct S as (x & I & S). destruct (U x I) as [H _ _ _ _]. rewrite S in H.
      destruct H as [H|[H|H]]; try discriminate; auto.
Qed.

(* J is above its members and below every descriptor above them *)
Theorem J_lub K j : Forall OK K -> J K = JOk j ->
  upper K j /\ (forall e, upper K e -> LE j e) /\ OK j.
Proof.
  intros OKs. destruct K as [|d K0]; [discriminate|]. rewrite J_unfold. set (K := d :: K0) in *.
  assert (Id : In d K) by (left; auto). rewrite Forall_forall in OKs.
  destruct (is_slc (jkind K) && existsb _ K) eqn:C1; [discriminate|].
  destruct (existsb (fun x => is_one (dk x) && is_other (dr x)) K &&
            existsb (fun x => is_one (dk x) && is_arr (dr x)) K) eqn:C2; [discriminate|].
  assert (MODS : forall x, In x K -> (m_atomic (dm x) = true -> m_atomic (jmods K) = true) /\
                                     (m_vol (dm x) = true -> m_vol (jmods K) = true)).
  { intros x I. split; intros H; [change (existsb (fun y => m_atomic (dm y)) K = true) | change (existsb (fun y => m_vol (dm y)) K = true)]; apply existsb_exists; exists x; auto. }
  assert (MUT : forall x, In x K -> m_mut (jmods K) = true -> m_mut (dm x) = true).
  { intros x I H. change (forallb (fun x => m_mut (dm x)) K = true) in H.
    rewrite forallb_forall in H. auto. }
  assert (NOPO : jkind K = Slc -> forall x, In x K -> dk x = One -> is_proto (dr x) = false /\ is_other (dr x) = false).
  { intros S x I O. rewrite S in C1. change (is_slc Slc) with true in C1. rewrite andb_true_l in C1.
    destruct (is_proto (dr x) || is_other (dr x)) eqn:Q.
    - assert (H : existsb (fun x => is_one (dk x) && (is_proto (dr x) || is_other (dr x))) K = true).
      { apply existsb_exists. exists x. rewrite O, Q; auto. }
      rewrite H in C1. discriminate.
    - apply orb_false_iff in Q. auto. }
  assert (LEAST_MODS : forall e, upper K e ->
            (m_atomic (jmods K) = true -> m_atomic (dm e) = true) /\ (m_vol (jmods K) = true -> m_vol (dm e) = true) /\
            (m_mut (dm e) = true -> m_mut (jmods K) = true)).
  { intros e U. split; [|split].
    - intros H. change (existsb (fun x => m_atomic (dm x)) K = true) in H.
      apply existsb_exists in H. destruct H as (x & I & H). destruct (U x I) as [_ A _ _ _]. auto.
    - intros H. change (existsb (fun x => m_vol (dm x)) K = true) in H.
      apply existsb_exists in H. destruct H as (x & I & H). destruct (U x I) as [_ _ V _ _]. auto.
    - intros H. change (forallb (fun x => m_mut (dm x)) K = true). apply forallb_forall. intros x I.
      destruct (U x I) as [_ _ _ M _]. auto. }
  destruct (List.find (fun x => is_proto (dr x)) K) as [p|] eqn:FP.
  - (* a protocol *)
    destruct (forallb (fun x => rho_eqb (dr x) (dr p)) K) eqn:ALL; [|discriminate].
    intros H; injection H as <-. apply find_some in FP. destruct FP as [Ip Pp].
    rewrite forallb_forall in ALL.
    assert (R : forall x, In x K -> dr x = dr p) by (intros x I; apply rho_eqb_eq; auto).
    assert (SL : jkind K = Slc -> forall x, In x K -> dk x = Slc).
    { intros S x I. destruct (dk x) eqn:E; auto. destruct (NOPO S x I E) as [Q _]. rewrite (R x I) in Q. congruence. }
    split; [|split].
    + intros x I. destruct (MODS x I) as [MA MV]. constructor; cbn [dt dm dk dr]; auto.
      * apply jtribe_above; auto.
      * destruct (jkind K) eqn:KD.
        -- rewrite (one_one K KD x I). left; auto.
        -- rewrite (SL eq_refl x I). auto.
    + intros e U. destruct (LEAST_MODS e U) as (A & V & M). constructor; cbn [dt dm dk dr]; auto.
      * apply jtribe_least; auto.
      * destruct (U p Ip) as [_ _ _ _ Hp].
        destruct (jkind K) eqn:KD.
        -- rewrite (one_one K KD p Ip) in Hp. destruct (dk e) eqn:E.
           ++ destruct Hp as [Hp|[Hp _]]; auto. rewrite Hp in Pp. discriminate.
           ++ destruct Hp as [[Hp|Hp] _]; [rewrite Hp in Pp; discriminate|].
              destruct (dr p); discriminate.
        -- rewrite (bound_slc K e U KD). rewrite (SL eq_refl p Ip), (bound_slc K e U KD) in Hp. exact Hp.
    + intros _. simpl. auto.
  - (* no protocol *)
    intros H; injection H as <-.
    assert (NP : forall x, In x K -> is_proto (dr x) = false) by (intros x I; apply (find_none _ _ FP); auto).
    assert (RHO : (jkind K = Slc /\ jrho K = RUnk) \/
                  (jkind K = One /\
                   ((exists l, In l (lens K) /\ jrho K = RArr l) \/
                    (lens K = [] /\ (exists x, In x K /\ is_other (dr x) = true) /\ jrho K = ROther) \/
                    (lens K = [] /\ (forall x, In x K -> is_other (dr x) = false) /\ jrho K = RUnk)))).
    { unfold jrho. destruct (jkind K); [right; split; auto | left; auto].
      destruct (lens K) as [|l r] eqn:LN; [|left; exists l; split; [left; auto | auto]].
      right. destruct (existsb (fun x => is_other (dr x)) K) eqn:OT.
      - left. split; auto. split; auto. apply existsb_exists in OT. exact OT.
      - right. split; auto. split; auto. intros x I. destruct (is_other (dr x)) eqn:O; auto.
        assert (Q : existsb (fun x => is_other (dr x)) K = true) by (apply existsb_exists; eauto).
        congruence. }
    assert (MIX : forall x y, In x K -> In y K -> dk x = One -> dk y = One -> is_other (dr x) = true ->
                              is_arr (dr y) = true -> False).
    { intros x y I J0 Ox Oy A B.
      assert (E1 : existsb (fun x => is_one (dk x) && is_other (dr x)) K = true).
      { apply existsb_exists. exists x. rewrite Ox, A; auto. }
      assert (E2 : existsb (fun x => is_one (dk x) && is_arr (dr x)) K = true).
      { apply existsb_exists. exists y. rewrite Oy, B; auto. }
      rewrite E1, E2 in C2. discriminate. }
    assert (LEN1 : jkind K = One -> forall a b, In a (lens K) -> In b (lens K) -> a = b).
    { intros KD. apply jtwo_false. unfold jkind in KD. destruct (existsb _ K || jtwo K) eqn:Q; [discriminate|].
      apply orb_false_iff in Q. apply Q. }
    split; [|split].
    + intros x I. destruct (MODS x I) as [MA MV]. constructor; cbn [dt dm dk dr]; auto.
      * apply jtribe_above; auto.
      * destruct RHO as [(KD & R)|(KD & R)]; rewrite KD.
        -- rewrite R. destruct (dk x) eqn:Ox.
           ++ destruct (NOPO KD x I Ox) as [Q1 Q2]. split; auto. destruct (dr x); auto; discriminate.
           ++ destruct (OKs x I Ox) as [Q|Q]; auto. rewrite (NP x I) in Q. discriminate.
        -- pose proof (one_one K KD x I) as Ox. rewrite Ox. destruct (dr x) as [|l|q n|] eqn:RX.
           ++ right. split; [reflexivity|].
              destruct R as [(l & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]; reflexivity.
           ++ assert (IL : In l (lens K)) by (apply in_lens; eauto). left.
              destruct R as [(l' & IL' & ->)|[(E & _)|(E & _)]]; try (rewrite E in IL; destruct IL).
              f_equal. apply (LEN1 KD); auto.
           ++ specialize (NP x I). rewrite RX in NP. discriminate.
           ++ left. destruct R as [(l & IL & _)|[(_ & _ & ->)|(_ & N & _)]]; auto.
              ** apply in_lens in IL. destruct IL as (y & Iy & Oy & Ry).
                 exfalso. apply (MIX x y); auto; rewrite ?RX, ?Ry; auto.
              ** specialize (N x I). rewrite RX in N. discriminate.
    + intros e U. destruct (LEAST_MODS e U) as (A & V & M).
      constructor; cbn [dt dm dk dr]; auto.
      * apply jtribe_least; auto.
      * destruct RHO as [(KD & R)|(KD & R)]; rewrite KD.
        -- pose proof (bound_slc K e U KD) as E. rewrite E, R.
           destruct (U d Id) as [_ _ _ _ Hd]. rewrite E in Hd. destruct (dk d) eqn:Od.
           ++ symmetry. apply Hd.
           ++ destruct (OKs d Id Od) as [Q|Q]; [congruence|]. rewrite (NP d Id) in Q. discriminate.
        -- destruct (dk e) eqn:E.
           ++ destruct R as [(l & IL & ->)|[(_ & (x & I & O) & ->)|(EL & NO & ->)]].
              ** apply in_lens in IL. destruct IL as (x & I & Ox & Rx). left.
                 destruct (U x I) as [_ _ _ _ Hx]. rewrite Ox, E, Rx in Hx.
                 destruct Hx as [Hx|[Hx _]]; [exact Hx | discriminate].
              ** destruct (U x I) as [_ _ _ _ Hx]. rewrite (one_one K KD x I), E in Hx. left.
                 destruct (dr x); try discriminate. destruct Hx as [Hx|[Hx _]]; [exact Hx | discriminate].
              ** destruct (U d Id) as [_ _ _ _ Hd]. rewrite (one_one K KD d Id), E in Hd.
                 assert (RD : dr d = RUnk).
                 { destruct (dr d) eqn:Q; auto.
                   - assert (H : In l (lens K)) by (apply in_lens; exists d; split; [exact Id | split; [exact (one_one K KD d Id) | exact Q]]).
                     rewrite EL in H. destruct H.
                   - specialize (NP d Id). rewrite Q in NP. discriminate.
                   - specialize (NO d Id). rewrite Q in NO. discriminate. }
                 destruct Hd as [Hd|[_ Hd]]; [left; congruence | right; auto].
           ++ assert (RE : dr e = RUnk).
              { destruct (U d Id) as [_ _ _ _ Hd]. rewrite (one_one K KD d Id), E in Hd. apply Hd. }
              split; auto.
              destruct R as [(l & _ & ->)|[(_ & (x & I & O) & ->)|(_ & _ & ->)]]; auto.
              destruct (U x I) as [_ _ _ _ Hx]. rewrite (one_one K KD x I), E in Hx.
              destruct Hx as [[Hx|Hx] _]; destruct (dr x); discriminate.
    + intros S. cbn [dk dr] in *. left. unfold jrho. rewrite S. reflexivity.
Qed.

(* J is defined wherever the members have an upper bound *)
Theorem J_defined K e : K <> [] -> upper K e -> exists j, J K = JOk j.
Proof.
  destruct K as [|d K0]; [congruence|]. intros _ U. rewrite J_unfold. set (K := d :: K0) in *.
  assert (Id : In d K) by (left; auto).
  assert (C1 : is_slc (jkind K) && existsb (fun x => is_one (dk x) && (is_proto (dr x) || is_other (dr x))) K = false).
  { destruct (jkind K) eqn:KD; auto. simpl. pose proof (bound_slc K e U KD) as E.
    destruct (existsb (fun x => is_one (dk x) && (is_proto (dr x) || is_other (dr x))) K) eqn:X; auto. apply existsb_exists in X. destruct X as (x & I & H).
    apply andb_true_iff in H. destruct H as [O H]. destruct (dk x) eqn:Ox; [|discriminate].
    destruct (U x I) as [_ _ _ _ Hx]. rewrite Ox, E in Hx. destruct Hx as [[Q|Q] _].
    - rewrite Q in H. discriminate.
    - destruct (dr x); discriminate. }
  rewrite C1.
  assert (C2 : existsb (fun x => is_one (dk x) && is_other (dr x)) K &&
               existsb (fun x => is_one (dk x) && is_arr (dr x)) K = false).
  { destruct (existsb (fun x => is_one (dk x) && is_other (dr x)) K) eqn:X; auto.
    destruct (existsb (fun x => is_one (dk x) && is_arr (dr x)) K) eqn:Y; auto. exfalso.
    apply existsb_exists in X, Y. destruct X as (x & I & H), Y as (y & J0 & G).
    apply andb_true_iff in H, G. destruct H as [Ox H], G as [Oy G].
    destruct (dk x) eqn:Kx; [|discriminate]. destruct (dk y) eqn:Ky; [|discriminate].
    destruct (U x I) as [_ _ _ _ Hx]. destruct (U y J0) as [_ _ _ _ Hy]. rewrite Kx in Hx. rewrite Ky in Hy.
    destruct (dr x) eqn:Rx; try discriminate. destruct (dr y) eqn:Ry; try discriminate.
    destruct (dk e).
    - destruct Hx as [Hx|[Hx _]]; [|discriminate]. destruct Hy as [Hy|[Hy _]]; [congruence|discriminate].
    - destruct Hx as [[Hx|Hx] _]; discriminate. }
  rewrite C2.
  destruct (List.find (fun x => is_proto (dr x)) K) as [p|] eqn:FP; [|eauto].
  apply find_some in FP. destruct FP as [Ip Pp].
  assert (ALL : forallb (fun x => rho_eqb (dr x) (dr p)) K = true); [|rewrite ALL; eauto].
  apply forallb_forall. intros x I. apply rho_eqb_eq.
  destruct (U p Ip) as [_ _ _ _ Hp]. destruct (U x I) as [_ _ _ _ Hx].
  assert (RE : dr e = dr p).
  { destruct (dk p), (dk e); try contradiction.
    - destruct Hp as [Hp|[Hp _]]; auto. rewrite Hp in Pp; discriminate.
    - destruct Hp as [[Hp|Hp] _]; [rewrite Hp in Pp; discriminate | destruct (dr p); discriminate].
    - auto. }
  destruct (dk x), (dk e) eqn:E; try contradiction.
  - destruct Hx as [Hx|[_ Hx]]; [congruence|]. rewrite RE in Hx. congruence.
  - destruct Hx as [_ Hx]. rewrite RE in Hx. rewrite Hx in Pp. discriminate.
  - congruence.
Qed.

Lemma J_empty K : J K = JEmpty <-> K = [].
Proof.
  split; [|intros ->; reflexivity]. destruct K as [|d K0]; auto. rewrite J_unfold.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; try discriminate);
    destruct (List.find _ _); repeat (match goal with |- context [if ?b then _ else _] => destruct b end);
    discriminate.
Qed.
(* undefined exactly where no upper bound exists *)
Corollary J_undef K : Forall OK K -> K <> [] -> (J K = JUndef <-> ~ exists e, upper K e).
Proof.
  intros O N. split.
  - intros H (e & U). destruct (J_defined K e N U) as (j & E). congruence.
  - intros H. destruct (J K) eqn:E; auto.
    + apply J_empty in E. contradiction.
    + exfalso. apply H. destruct (J_lub K d O E) as (U & _). eauto.
Qed.
(* monotone: larger members, larger common type, and definedness passes down *)
Corollary J_mono K K' j' : K <> [] -> Forall OK K -> Forall OK K' ->
  (forall d, In d K -> exists d', In d' K' /\ LE d d') -> J K' = JOk j' ->
  exists j, J K = JOk j /\ LE j j'.
Proof.
  intros N O O' M E. destruct (J_lub K' j' O' E) as (U & _ & _).
  assert (U' : upper K j').
  { intros d I. destruct (M d I) as (d' & I' & L). eapply LE_trans; eauto. }
  destruct (J_defined K j' N U') as (j & H). exists j. split; auto.
  destruct (J_lub K j O H) as (_ & Least & _). auto.
Qed.
(* the result depends only on which descriptors are members *)
Corollary J_set K K' : Forall OK K -> (forall d, In d K <-> In d K') -> J K = J K'.
Proof.
  intros O S.
  assert (O' : Forall OK K').
  { rewrite Forall_forall in *. intros d I. apply O, S, I. }
  assert (U : forall e, upper K e <-> upper K' e) by (intros e; split; intros H d I; apply H, S, I).
  destruct K as [|d K0].
  { destruct K' as [|d' K0']; auto. exfalso. apply (S d'). left; auto. }
  destruct K' as [|d' K0']. { exfalso. apply (S d). left; auto. }
  destruct (J (d :: K0)) eqn:E.
  - apply J_empty in E. discriminate.
  - destruct (J (d' :: K0')) eqn:E'; auto.
    + apply J_empty in E'. discriminate.
    + destruct (J_lub _ _ O' E') as (A & _). apply U in A.
      destruct (J_defined (d :: K0) d0) as (j & H); auto; [discriminate | congruence].
  - destruct (J_lub _ _ O E) as (A & B & _).
    destruct (J_defined (d' :: K0') d0) as (j & H); [discriminate | apply U; auto |].
    destruct (J_lub _ _ O' H) as (A' & B' & _). rewrite H. f_equal. apply LE_antisym.
    + apply B, U, A'.
    + apply B', U, A.
Qed.
