(* M.3.1.5: the translation unit is solved one unit at a time.  A unit is a subroutine body, a static, an
   implanted constant, or the outermost statements.  A declaration that a unit names stands there with its type:
   the written one where it is written in full, else the one that the solution of its own unit gives it. *)
From M3 Require Import Assemble Theorems Determinacy.
From Stdlib Require Import List Bool Arith Permutation Lia.
Import ListNotations.

(* ---------------------------------------------------------------- the units and declarations of a programme *)
Record punit := PU {
  u_key : path;                      (* names the unit *)
  u_sites : list site;               (* its outermost constructs *)
  u_open : list path }.              (* its own declaration, where that is not written in full *)
Record decl := DC { d_key : path; d_full : option wty; d_gen : list string }.

Section Program.
Variable P : program.

Definition omits (s : string) : bool :=
  match find_struct P s, find_enum P s with
  | Some d, _ => negb (Nat.eqb (length (s_gen d)) 0)
  | None, Some d => negb (Nat.eqb (length (e_gen d)) 0)
  | None, None => false
  end.
(* 5.12: "not written in full": no type, an inferred type within it, or arguments omitted *)
Fixpoint partly (t : wty) : bool :=
  match t with
  | TQ => true
  | TRef _ _ x | TSlice _ _ x => partly x
  | TArr x l => partly x || partly l
  | TAnon l | TDyn _ l => existsb partly l
  | TFnP _ l r => existsb partly l || partly r
  | TApp s l => match l with [] => omits s | _ => existsb partly l end
  | _ => false
  end.
Fixpoint inferred (t : wty) : bool :=
  match t with
  | TQ => true
  | TRef _ _ x | TSlice _ _ x => inferred x
  | TArr x l => inferred x || inferred l
  | TAnon l | TDyn _ l | TApp _ l => existsb inferred l
  | TFnP _ l r => existsb inferred l || inferred r
  | _ => false
  end.
Definition fn_written (f : fdecl) : bool :=
  negb (existsb (fun q => partly (snd q)) (f_params f ++ f_deps f)) && match f_ret f with Some t => negb (partly t) | None => true end
  && forallb (fun w => negb (partly (fst w)) && match fst w with TVar _ => false | _ => true end) (f_with f).
Definition signatures_written : bool :=
  forallb fn_written (p_fns P)
  && forallb (fun d => negb (existsb (fun q => partly (snd q)) (s_fields d))) (p_structs P)
  && forallb (fun d => forallb (fun v => negb (existsb (fun q => partly (snd q)) (snd v))) (e_variants d)) (p_enums P)
  && forallb (fun i => negb (partly (i_self i)) && forallb (fun m => fn_written (m_fn m)) (i_methods i)) (p_impls P)
  && forallb (fun d => forallb (fun m => fn_written (m_fn m)) (pr_methods d)
                       && negb (existsb (fun q => partly (snd q)) (pr_consts d))) (p_protos P).
Definition in_full (a : option wty) : option wty :=
  match a with Some t => if partly t then None else Some t | None => None end.
Definition own_open (p : path) (a : option wty) : list path := match in_full a with Some _ => [] | None => [p] end.

(* a name of another declaration: a node of its own, never the declaration's, and closed *)
Definition ref_ (d : path) : nm := At d [777].
Definition closed_globals : list (string * bnd) :=
  map (fun e => (fst e, Bd (ref_ (bkey (snd e))) false (bkey (snd e)) (bname (snd e)))) (globals P).

Definition static_unit (s : stmt) : list (punit * decl) :=
  match s with
  | SStatic x a _ =>
      let p := root 0 x in
      [(PU p [XS p (scope0 closed_globals) s] (own_open p a), DC p (in_full a) [])]
  | _ => []
  end.
Definition const_units (im : idecl) : list (punit * decl) :=
  map (fun c => let '(name, a, y) := c in
                let p := const_path im name in
                (PU p [XS p (Sc [] closed_globals (i_gen im) [] None [] [] None) (SStatic name a y)] (own_open p a),
                 DC p (in_full a) (i_gen im)))
      (i_consts im).
Definition decl_units : list (punit * decl) := flat_map static_unit (statics P) ++ flat_map const_units (p_impls P).
Definition decls : list decl := map snd decl_units.

Definition body_unit (p : path) (l : list site) : punit := PU p l [].
Definition body_units : list punit :=
  map (fun f => let p := root 1 (f_name f) in body_unit p (body_sites_g closed_globals f [] [] None false p)) (p_fns P)
  ++ flat_map (fun im => map (fun md => let p := root 3 (i_key im ++ "." ++ f_name (m_fn md))%string in
                                        body_unit p (body_sites_g closed_globals (m_fn md) (i_gen im) (i_bounds im)
                                                       (Some (i_self im, m_self md)) (m_bracket md) p)) (i_methods im)) (p_impls P).
Definition top_unit : punit := body_unit [1004] (thread [1004] (scope0 closed_globals) 0 (tops P)).
(* each outermost expression by itself *)
Definition outer_unit (e : string * option wty * expr) : punit :=
  let '(n, a, y) := e in
  body_unit (root 4 n) [XS (root 4 n) (scope0 closed_globals)
                           (match a with Some t => SLet ""%string (Some t) (Some y) | None => SExpr y end)].
Definition outer_units : list punit := map outer_unit (p_outer P).

Definition site_path (c : site) : path := match c with XE p _ _ _ => p | XP p _ _ _ => p | XS p _ _ => p end.
(* a static inside a body (or inside another initializer) is a unit of its own *)
Definition plain_units : list punit := map fst decl_units ++ body_units ++ outer_units ++ [top_unit].
Definition is_item (key : path) (c : site) : bool :=
  match c with XS p _ (SStatic _ _ _) => negb (path_eqb p key) | _ => false end.
Definition item_sites : list site :=
  flat_map (fun k => filter (is_item (u_key k)) (sites P (u_sites k))) plain_units.
Definition items_ : list path := map site_path item_sites.
(* such a unit needs nothing of the body but the names of other items (04.md: a local item names no mortal
   binding) *)
Definition only_items (g : scope) : scope :=
  Scp (filter (fun e => existsb (path_eqb (bkey (snd e))) items_) (svars g)) (sglobs g) (stps g) (sbounds g)
      None [] [] (sself g) (swith g).
Definition item_unit (c : site) : list (punit * decl) :=
  match c with
  | XS p g (SStatic x a y) =>
      [(PU p [XS p (only_items g) (SStatic x a y)] (own_open p a), DC p (in_full a) (stps g))]
  | _ => []
  end.
Definition local_units : list (punit * decl) := flat_map item_unit item_sites.
Definition all_decls : list decl := decls ++ map snd local_units.
Definition units : list punit := plain_units ++ map fst local_units.

(* ---------------------------------------------------------------- what a unit states *)
(* paths grow at the front: q lies within p where p is a tail of q *)
Definition within (p q : path) : bool :=
  Nat.leb (length p) (length q) && path_eqb p (skipn (length q - length p) q).
(* what lies in an item within the unit belongs to that item's unit *)
Definition in_inner_item (key : path) (c : site) : bool :=
  existsb (fun p => within p (site_path c) && negb (within p key)) items_.
(* a name of an item is closed here as any other declaration's *)
Definition close_binding (e : string * bnd) : string * bnd :=
  if existsb (path_eqb (bkey (snd e))) items_
  then (fst e, Bd (ref_ (bkey (snd e))) false (bkey (snd e)) (bname (snd e))) else e.
Definition close_scope (g : scope) : scope :=
  Scp (map close_binding (svars g)) (sglobs g) (stps g) (sbounds g) (sret g) (slabels g) (sloops g) (sself g) (swith g).
Definition close_site (c : site) : site :=
  match c with
  | XE p g x o => XE p (close_scope g) x o
  | XP p g q v => XP p (close_scope g) q v
  | XS p g s => XS p (close_scope g) s
  end.
Definition own_outs (k : punit) : list out :=
  map (fun c => local P (close_site c))
      (filter (fun c => negb (in_inner_item (u_key k) c)) (sites P (u_sites k))).
Fixpoint mentions (d : path) (n : nm) : bool :=
  match n with At p r => path_eqb p d && path_eqb r [777] | Sub m _ => mentions d m end.
Definition nodes_of (os : list out) : list nm :=
  flat_map rel_nodes (rels_of os) ++ flat_map req_nodes (flat_map oreqs os).
(* the declarations it names *)
Definition named (k : punit) : list decl :=
  let ns := nodes_of (own_outs k) in filter (fun d => existsb (mentions (d_key d)) ns) all_decls.
(* ... and among them those whose unit is solved first *)
Definition deps (k : punit) : list path :=
  flat_map (fun d => match d_full d with None => [d_key d] | Some _ => [] end) (named k).

(* a type, stated of a node *)
Fixpoint ty_rels (n : nm) (t : ty) : list srel :=
  match t with
  | TU => [Node n]
  | Ty f l =>
      Wr n :: Node n :: Has n f ::
      (fix go (i : nat) (l : list ty) : list srel :=
         match l with [] => [] | x :: r => ty_rels (Sub n i) x ++ go (S i) r end) 0 l
  end.
(* a written type: as the annotation of a declaration without initializer, which the name then equals *)
Definition written_outs (d : decl) (t : wty) : list out :=
  let p := 7 :: 7 :: d_key d in
  map (local P) (sites P [XS p (Sc [] closed_globals (d_gen d) [] None [] [] None) (SLet ""%string (Some t) None)]).
Definition written_rels (d : decl) (t : wty) : list srel :=
  flat_map orels (written_outs d t) ++ [Node (ref_ (d_key d)); Eq (ref_ (d_key d)) (tyof (7 :: 7 :: d_key d))].

(* what is known of the units already solved: their names and types, and the type of their declaration *)
Definition result := (list (string * ty) * ty)%type.
Definition env := list (path * result).
Fixpoint look (e : env) (p : path) : option result :=
  match e with [] => None | (q, r) :: e' => if path_eqb q p then Some r else look e' p end.

Definition given (e : env) (d : decl) : option (list srel) :=
  match d_full d with
  | Some t => Some (written_rels d t)
  | None => match look e (d_key d) with Some r => Some (ty_rels (ref_ (d_key d)) (snd r)) | None => None end
  end.
Fixpoint givens (e : env) (l : list decl) : option (list srel) :=
  match l with
  | [] => Some []
  | d :: l' => match given e d, givens e l' with Some a, Some b => Some (a ++ b) | _, _ => None end
  end.

Definition site_bounds (c : site) : list (string * string) :=
  match c with XE _ g _ _ | XP _ g _ _ | XS _ g _ => sbounds g end.
Definition site_withs (c : site) : list (wty * string) :=
  match c with XE _ g _ _ | XP _ g _ _ | XS _ g _ => swith g end.
(* the unit, numbered; [None] where a declaration it names has not been solved *)
Definition unit_for (e : env) (k : punit) : option (unit_ * list nm) :=
  match givens e (named k) with
  | None => None
  | Some extra =>
      let os := own_outs k in
      let rs := rels_of os ++ extra in let qs := flat_map oreqs os in let bs := flat_map obinds os in
      let its := map tyof (u_open k) in
      let L := names_of rs qs (its ++ map snd bs ++ [tyof (u_key k)]) in
      Some (assemble L rs qs its bs (implant_table P ++ param_table P (flat_map site_bounds (u_sites k))
                      ++ with_table P (flat_map site_withs (u_sites k)))
                     (existsb obad os), L)
  end.
Definition read (k : punit) (U : unit_) (L : list nm) (s : state) : result :=
  (map (fun b => (fst b, typ (S (nn U)) U s (snd b))) (binds U), typ (S (nn U)) U s (Assemble.index L (tyof (u_key k)))).
Definition solve_unit (e : env) (k : punit) : res result :=
  match unit_for e k with
  | Some (U, L) => bind (infer U) (fun s => Done (read k U L s))
  | None => Rej
  end.

(* the units in a given order *)
Fixpoint walk (o : list punit) (e : env) : res env :=
  match o with
  | [] => Done []
  | k :: r => bind (solve_unit e k) (fun a => bind (walk r ((u_key k, a) :: e)) (fun l => Done ((u_key k, a) :: l)))
  end.

(* an order is allowed if it lists every unit once, each after those that declare what it names *)
Fixpoint after_deps (done : list path) (o : list punit) : Prop :=
  match o with
  | [] => True
  | k :: r => incl (deps k) done /\ after_deps (u_key k :: done) r
  end.
Definition allowed (o : list punit) : Prop := Permutation o units /\ after_deps [] o.

(* ---------------------------------------------------------------- the order is found, or there is a circle *)
Definition inb (p : path) (l : list path) : bool := existsb (path_eqb p) l.
Lemma inb_In p l : inb p l = true <-> In p l.
Proof.
  unfold inb. rewrite existsb_exists. split.
  - intros (x & I & E). apply path_eqb_eq in E. subst; auto.
  - intros I. exists p. split; auto. apply path_eqb_eq. reflexivity.
Qed.
Definition ready (done : list path) (k : punit) : bool := forallb (fun d => inb d done) (deps k).
Lemma ready_incl done k : ready done k = true <-> incl (deps k) done.
Proof.
  unfold ready, incl. rewrite forallb_forall. split; intros H d I.
  - apply inb_In, H, I.
  - apply inb_In, H, I.
Qed.
Definition drop (k : punit) (l : list punit) : list punit :=
  filter (fun j => negb (path_eqb (u_key j) (u_key k))) l.
Fixpoint topo (n : nat) (pending : list punit) (done : list path) : option (list punit) :=
  match pending with
  | [] => Some []
  | _ => match n with
         | 0 => None
         | S m => match find (ready done) pending with
                  | None => None
                  | Some k => option_map (cons k) (topo m (drop k pending) (u_key k :: done))
                  end
         end
  end.
Definition order : option (list punit) := topo (length units) units [].
(* the verdict: a circle is refused *)
Definition check_programme : res env := match order with Some o => walk o [] | None => Rej end.

(* ---------------------------------------------------------------- what depends on what *)
Lemma given_agrees e e' d : (d_full d = None -> look e (d_key d) = look e' (d_key d)) -> given e d = given e' d.
Proof. unfold given. destruct (d_full d); auto. intros H. rewrite H; auto. Qed.

(* the result of a unit depends on the other units only through the types of the declarations it names *)
Theorem solve_unit_depends e e' k :
  (forall d, In d (deps k) -> look e d = look e' d) -> solve_unit e k = solve_unit e' k.
Proof.
  intros H. unfold solve_unit, unit_for.
  assert (G : givens e (named k) = givens e' (named k)).
  { assert (A : forall d, In d (named k) -> given e d = given e' d).
    { intros d I. apply given_agrees. intros F. apply H. unfold deps. apply in_flat_map.
      exists d. split; auto. rewrite F. left; auto. }
    induction (named k) as [|d l IH]; simpl; auto. rewrite (A d (or_introl eq_refl)), IH; auto.
    intros x I. apply A. right; auto. }
  rewrite G. reflexivity.
Qed.

(* a unit alone is [infer] of its relations *)
Theorem solve_unit_is_infer e k U L : unit_for e k = Some (U, L) ->
  solve_unit e k = bind (infer U) (fun s => Done (read k U L s)).
Proof. unfold solve_unit. intros ->. reflexivity. Qed.

Lemma solve_unit_fuel e k : solve_unit e k <> NoFuel.
Proof.
  unfold solve_unit. destruct (unit_for e k) as [[U L]|]; [|discriminate].
  pose proof (infer_terminates U) as T. destruct (infer U); simpl; congruence.
Qed.
Lemma walk_fuel o : forall e, walk o e <> NoFuel.
Proof.
  induction o as [|k r IH]; intros e; simpl; [discriminate|].
  pose proof (solve_unit_fuel e k) as F. destruct (solve_unit e k) as [a| |]; simpl; try congruence.
  specialize (IH ((u_key k, a) :: e)). destruct (walk r ((u_key k, a) :: e)); simpl; congruence.
Qed.

(* ---------------------------------------------------------------- the order does not matter *)
Lemma look_In e p r : look e p = Some r -> In (p, r) e.
Proof.
  induction e as [|[q x] e IH]; simpl; [discriminate|]. destruct (path_eqb q p) eqn:E.
  - intros H. inversion H; subst. apply path_eqb_eq in E. subst. left; auto.
  - intros H. right. auto.
Qed.
Lemma look_NoDup e p r : NoDup (map fst e) -> In (p, r) e -> look e p = Some r.
Proof.
  induction e as [|[q x] e IH]; simpl; [contradiction|]. intros N [H|H].
  - inversion H; subst. rewrite (proj2 (path_eqb_eq p p) eq_refl). reflexivity.
  - inversion N; subst. destruct (path_eqb q p) eqn:E; auto. apply path_eqb_eq in E. subst.
    destruct H2. apply (in_map fst) in H. exact H.
Qed.
Lemma look_dom e p : In p (map fst e) -> exists r, look e p = Some r.
Proof.
  induction e as [|[q x] e IH]; simpl; [contradiction|]. intros H. destruct (path_eqb q p) eqn:E; eauto.
  destruct H as [H|H]; auto. subst. rewrite (proj2 (path_eqb_eq p p) eq_refl) in E. discriminate.
Qed.

(* l solves every unit of o: each unit, given l, yields what l records of it *)
Definition solves (l : env) (o : list punit) : Prop :=
  forall k, In k o -> exists a, In (u_key k, a) l /\ solve_unit l k = Done a.

Lemma walk_keys o : forall e l, walk o e = Done l -> map fst l = map u_key o.
Proof.
  induction o as [|k r IH]; simpl; intros e l H.
  - inversion H. reflexivity.
  - destruct (solve_unit e k) as [a| |]; try discriminate. simpl in H.
    destruct (walk r ((u_key k, a) :: e)) eqn:W; try discriminate. inversion H; subst. simpl.
    f_equal. eauto.
Qed.

Lemma walk_solves o : forall e l,
  walk o e = Done l -> after_deps (map fst e) o -> NoDup (map u_key o ++ map fst e) ->
  forall full, NoDup (map fst full) -> incl e full -> incl l full -> solves full o.
Proof.
  induction o as [|k r IH]; intros e l W A N full Nf Ie Il j I; [destruct I|].
  simpl in W. destruct (solve_unit e k) as [a| |] eqn:S; try discriminate. simpl in W.
  destruct (walk r ((u_key k, a) :: e)) as [l'| |] eqn:W'; try discriminate. inversion W; subst l.
  destruct A as [Ad Ar]. destruct I as [<-|I].
  - exists a. split; [apply Il; left; auto|]. rewrite <- S. apply solve_unit_depends. intros d Id.
    destruct (look_dom e d (Ad d Id)) as [x X]. rewrite X. apply look_NoDup; auto. apply Ie, look_In, X.
  - eapply IH; eauto.
    + simpl in N. apply Permutation_NoDup with (l := u_key k :: map u_key r ++ map fst e); auto.
      apply Permutation_middle.
    + intros x [<-|Ix]; auto. apply Il. left; auto.
    + intros x Ix. apply Il. right; auto.
Qed.

(* given that [full] solves them, every allowed order gives [full]'s results *)
Lemma walk_of_solution full : NoDup (map fst full) -> forall o e,
  solves full o -> after_deps (map fst e) o -> incl e full ->
  exists l, walk o e = Done l /\ map fst l = map u_key o /\ incl l full.
Proof.
  intros Nf. induction o as [|k r IH]; intros e S A Ie.
  - exists []. repeat split; auto. intros x [].
  - destruct A as [Ad Ar]. destruct (S k (or_introl eq_refl)) as (a & Ia & Sa).
    assert (Q : solve_unit e k = Done a).
    { rewrite <- Sa. apply solve_unit_depends. intros d Id.
      destruct (look_dom e d (Ad d Id)) as [x X]. rewrite X. symmetry. apply look_NoDup; auto.
      apply Ie, look_In, X. }
    destruct (IH ((u_key k, a) :: e)) as (l & W & K & Il).
    + intros j I. apply S. right; auto.
    + exact Ar.
    + intros x [<-|Ix]; auto.
    + exists ((u_key k, a) :: l). simpl. rewrite Q. simpl. rewrite W. simpl. repeat split; auto.
      * f_equal; auto.
      * intros x [<-|Ix]; auto.
Qed.

Lemma same_entries (l l' : env) : NoDup (map fst l) -> NoDup (map fst l') -> incl l l' ->
  Permutation (map fst l) (map fst l') -> Permutation l l'.
Proof.
  intros N N' I K. apply NoDup_Permutation_bis; auto.
  - apply (NoDup_map_inv _ _ N).
  - apply Permutation_length in K. rewrite !length_map in K. lia.
Qed.

(* M.3.1.5: any allowed order gives the same verdict, and the same types for every unit *)
Theorem any_allowed_order o o' l :
  NoDup (map u_key units) -> allowed o -> allowed o' -> walk o [] = Done l ->
  exists l', walk o' [] = Done l' /\ Permutation l l' /\ (forall p, look l p = look l' p).
Proof.
  intros N [Po A] [Po' A'] W.
  assert (Nk : forall q, Permutation q units -> NoDup (map u_key q)).
  { intros q Q. eapply Permutation_NoDup; [apply Permutation_sym, Permutation_map, Q|exact N]. }
  pose proof (walk_keys _ _ _ W) as K.
  assert (Nl : NoDup (map fst l)) by (rewrite K; apply Nk; auto).
  assert (S : solves l o).
  { apply (walk_solves o [] l W A); auto.
    - simpl. rewrite app_nil_r. apply Nk; auto.
    - intros x [].
    - apply incl_refl. }
  assert (S' : solves l o').
  { intros k I. apply S. apply (Permutation_in k (Permutation_trans Po' (Permutation_sym Po))), I. }
  destruct (walk_of_solution l Nl o' [] S' A') as (l' & W' & K' & Il); [intros x []|].
  exists l'. split; auto.
  assert (Nl' : NoDup (map fst l')) by (rewrite K'; apply Nk; auto).
  assert (Pm : Permutation l' l).
  { apply same_entries; auto. rewrite K, K'. apply Permutation_map.
    apply (Permutation_trans Po'), Permutation_sym, Po. }
  split; [apply Permutation_sym; auto|]. intros p.
  destruct (look l' p) as [r|] eqn:E.
  - apply look_NoDup; auto. apply Il, look_In, E.
  - destruct (look l p) as [r|] eqn:E2; auto. apply look_In in E2.
    apply (Permutation_in _ (Permutation_sym Pm)) in E2. apply (look_NoDup _ _ _ Nl') in E2. congruence.
Qed.
Corollary refused_in_every_order o o' :
  NoDup (map u_key units) -> allowed o -> allowed o' -> walk o [] = Rej -> walk o' [] = Rej.
Proof.
  intros N A A' R. destruct (walk o' []) as [l| |] eqn:W; auto.
  - destruct (any_allowed_order o' o l N A' A W) as (l' & W' & _). congruence.
  - destruct (walk_fuel o' [] W).
Qed.

(* ---------------------------------------------------------------- the order that [check_programme] takes *)
Lemma drop_perm k l : NoDup (map u_key l) -> In k l -> Permutation l (k :: drop k l).
Proof.
  unfold drop. induction l as [|a l IH]; [contradiction|]. simpl. intros N I. inversion N; subst.
  destruct (path_eqb (u_key a) (u_key k)) eqn:E; simpl.
  - apply path_eqb_eq in E.
    assert (a = k).
    { destruct I as [I|I]; auto. destruct H1. rewrite E. apply in_map, I. }
    subst a. constructor. rewrite forallb_filter_id; [apply Permutation_refl|]. apply forallb_forall. intros x Ix.
    apply negb_true_iff. destruct (path_eqb (u_key x) (u_key k)) eqn:F; auto.
    apply path_eqb_eq in F. destruct H1. rewrite <- F. apply in_map, Ix.
  - destruct I as [->|I]; [rewrite (proj2 (path_eqb_eq _ _) eq_refl) in E; discriminate|].
    eapply Permutation_trans; [apply perm_skip, IH; auto|apply perm_swap].
Qed.
Lemma topo_sound n : forall pending done o, NoDup (map u_key pending) -> topo n pending done = Some o ->
  Permutation o pending /\ after_deps done o.
Proof.
  induction n as [|n IH]; intros [|a p] done o N H; simpl in H.
  - inversion H. split; simpl; auto.
  - discriminate.
  - inversion H. split; simpl; auto.
  - set (pd := a :: p) in *.
    change (match find (ready done) pd with
            | Some k => option_map (cons k) (topo n (drop k pd) (u_key k :: done))
            | None => None end = Some o) in H.
    destruct (find (ready done) pd) as [k|] eqn:F; [|discriminate].
    destruct (topo n (drop k pd) (u_key k :: done)) as [q|] eqn:T; [|discriminate]. inversion H; subst o.
    apply find_some in F. destruct F as [I R]. pose proof (drop_perm k pd N I) as Pm.
    assert (Nd : NoDup (map u_key (drop k pd))).
    { apply (Permutation_map u_key) in Pm. apply (Permutation_NoDup Pm) in N. inversion N; auto. }
    destruct (IH _ _ _ Nd T) as [Pq Aq]. split.
    + eapply Permutation_trans; [apply perm_skip, Pq|apply Permutation_sym, Pm].
    + split; auto. apply ready_incl, R.
Qed.
(* if some order is allowed, the search does not get stuck: the first of that order that is still pending is
   ready *)
Lemma same_key (l : list punit) a b : NoDup (map u_key l) -> In a l -> In b l -> u_key a = u_key b -> a = b.
Proof.
  induction l as [|x l IH]; [contradiction|]. simpl. intros N Ia Ib E. inversion N; subst.
  destruct Ia as [->|Ia], Ib as [->|Ib]; auto.
  - destruct H1. rewrite E. apply in_map, Ib.
  - destruct H1. rewrite <- E. apply in_map, Ia.
Qed.
Lemma first_pending all o : NoDup (map u_key all) -> incl o all -> forall seen done pending,
  after_deps seen o -> incl seen done -> incl pending o -> (forall k, In k o -> In (u_key k) done \/ In k pending) ->
  pending <> [] -> exists k, In k pending /\ ready done k = true.
Proof.
  intros N. induction o as [|a o IH]; intros Io seen done pending A Sd Po Cov Ne.
  - destruct pending as [|x p]; [congruence|]. destruct (Po x (or_introl eq_refl)).
  - destruct A as [Ad Ar]. destruct (in_dec (list_eq_dec Nat.eq_dec) (u_key a) (map u_key pending)) as [Ia|Na].
    + apply in_map_iff in Ia. destruct Ia as (k & E & Ik).
      assert (k = a).
      { apply (same_key all); auto; apply Io; first [apply Po, Ik | left; auto]. }
      subst k. exists a. split; auto. apply ready_incl. intros d Id. apply Sd, Ad, Id.
    + assert (Da : In (u_key a) done).
      { destruct (Cov a (or_introl eq_refl)) as [|I]; auto. destruct Na. apply in_map, I. }
      apply (IH (fun x I => Io x (or_intror I)) (u_key a :: seen) done pending); auto.
      * intros p [<-|I]; auto.
      * intros k Ik. destruct (Po k Ik) as [<-|]; auto. destruct Na. apply in_map, Ik.
      * intros k I. apply Cov. right; auto.
Qed.
Lemma topo_complete o0 : NoDup (map u_key units) -> allowed o0 -> forall n pending done,
  length pending <= n -> incl pending units -> NoDup (map u_key pending) ->
  (forall k, In k units -> In (u_key k) done \/ In k pending) -> topo n pending done <> None.
Proof.
  intros N [Po A]. induction n as [|n IH]; intros pending done L I Np Cov.
  - destruct pending; simpl in L; [simpl; discriminate|lia].
  - destruct pending as [|x p]; [simpl; discriminate|]. set (pd := x :: p) in *.
    change (match find (ready done) pd with
            | Some k => option_map (cons k) (topo n (drop k pd) (u_key k :: done))
            | None => None end <> None).
    destruct (find (ready done) pd) as [k|] eqn:F.
    + apply find_some in F. destruct F as [Ik R]. pose proof (drop_perm k pd Np Ik) as Pm.
      assert (T : topo n (drop k pd) (u_key k :: done) <> None).
      { apply IH.
        - apply Permutation_length in Pm. assert (E1 : length pd = S (length p)) by reflexivity. change (length pd <= S n) in L. change (length (k :: drop k pd)) with (S (length (drop k pd))) in Pm. lia.
        - intros y Iy. apply I. apply filter_In in Iy. apply Iy.
        - apply (Permutation_map u_key) in Pm. apply (Permutation_NoDup Pm) in Np. inversion Np; auto.
        - intros y Iy. destruct (Cov y Iy) as [D|Iq]; [left; right; auto|].
          apply (Permutation_in _ Pm) in Iq. destruct Iq as [<-|]; [left; left; auto|auto]. }
      destruct (topo n (drop k pd) (u_key k :: done)); simpl; congruence.
    + assert (E : exists k, In k pd /\ ready done k = true).
      { apply (first_pending units o0 N) with (seen := []); auto.
        - intros y Iy. apply (Permutation_in _ Po), Iy.
        - intros y [].
        - intros y Iy. apply (Permutation_in _ (Permutation_sym Po)), I, Iy.
        - intros y Iy. apply Cov, (Permutation_in _ Po), Iy.
        - discriminate. }
      destruct E as (k & Ik & R). pose proof (find_none _ _ F k Ik) as Q. congruence.
Qed.
Theorem order_is_allowed o : NoDup (map u_key units) -> order = Some o -> allowed o.
Proof. intros N H. apply topo_sound in H; auto. Qed.
(* where [order] finds none, no order is allowed: the units name one another in a circle *)
Theorem circle_refused : NoDup (map u_key units) -> order = None -> forall o, ~ allowed o.
Proof.
  intros N H o A. apply (topo_complete o N A (length units) units []); auto. apply incl_refl.
Qed.
(* the verdict of [check_programme] is that of every allowed order *)
Theorem check_is_any_order o l : NoDup (map u_key units) -> allowed o -> walk o [] = Done l ->
  exists l', check_programme = Done l' /\ (forall p, look l p = look l' p).
Proof.
  intros N A W. unfold check_programme. destruct order as [q|] eqn:E.
  - destruct (any_allowed_order o q l N A (order_is_allowed q N E) W) as (l' & W' & _ & L). eauto.
  - destruct (circle_refused N E o A).
Qed.

(* ---------------------------------------------------------------- the theorems on one unit carry over *)
Theorem accepted_units l k : NoDup (map u_key units) -> check_programme = Done l -> In k units ->
  exists U L s, unit_for l k = Some (U, L) /\ infer U = Done s /\ accepted U s /\ look l (u_key k) = Some (read k U L s).
Proof.
  intros N C I. unfold check_programme in C. destruct order as [o|] eqn:E; [|discriminate].
  destruct (order_is_allowed o N E) as [Po A].
  assert (Nk : NoDup (map u_key o)).
  { eapply Permutation_NoDup; [apply Permutation_sym, Permutation_map, Po|exact N]. }
  pose proof (walk_keys _ _ _ C) as K. assert (Nl : NoDup (map fst l)) by (rewrite K; auto).
  assert (S : solves l o).
  { apply (walk_solves o [] l C A); auto.
    - simpl. rewrite app_nil_r. auto.
    - intros x [].
    - apply incl_refl. }
  destruct (S k) as (a & Ia & Sa). { apply (Permutation_in _ (Permutation_sym Po)), I. }
  unfold solve_unit in Sa. destruct (unit_for l k) as [[U L]|] eqn:Q; [|discriminate].
  destruct (infer U) as [s| |] eqn:F; try discriminate. simpl in Sa. inversion Sa; subst a.
  exists U, L, s. split; [reflexivity|]. split; [exact F|]. split; [apply (proj2 (infer_accepted U s F))|].
  apply look_NoDup; auto.
Qed.
End Program.
