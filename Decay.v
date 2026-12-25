(* 08.md §8.2: a reference decays to each other reference type of the same referent to which a cast is
   permitted and requires no airside.  One rule per row of the four conversion tables that requires no
   airside, and one for agreement. *)
From M3 Require Import Solve.

Inductive tribe_conv : tribe -> tribe -> Prop :=          (* source, target *)
| tribe_same t : tribe_conv t t
| excl_to_shared : tribe_conv Excl Shared                  (* $ -> &: Landside *)
| shared_to_unmanaged : tribe_conv Shared Unm              (* & -> %: Landside *)
| excl_to_unmanaged : tribe_conv Excl Unm.                 (* $ -> %: Landside *)
(* & -> $ is a translation failure; % -> & and % -> $ require airside *)
Inductive volatile_conv : bool -> bool -> Prop :=
| volatile_same b : volatile_conv b b
| volatile_added : volatile_conv false true.               (* (none) -> volatile: Landside *)
(* volatile -> (none): translation failure, or airside from %  *)
Inductive store_conv : bool -> bool -> Prop :=
| store_same b : store_conv b b
| mut_dropped : store_conv true false.                     (* mut -> (none): Landside *)
(* (none) -> mut: translation failure, or airside from %  *)
Inductive atomic_conv : bool -> bool -> Prop :=
| atomic_same b : atomic_conv b b
| atomic_added : atomic_conv false true.                   (* (none) -> atomic: Landside *)
(* atomic -> (none): Airside *)

Inductive decay : tribe * mods -> tribe * mods -> Prop :=
| Decay t m t2 m2 : tribe_conv t t2 -> volatile_conv (m_vol m) (m_vol m2) -> store_conv (m_mut m) (m_mut m2) ->
    atomic_conv (m_atomic m) (m_atomic m2) -> decay (t, m) (t2, m2).

Theorem decay_is_the_function t m t2 m2 : decay (t, m) (t2, m2) <-> tribe_decays t t2 && mods_decay m m2 = true.
Proof.
  assert (A : tribe_conv t t2 <-> tribe_decays t t2 = true).
  { split; [intros H; inversion H; subst; try reflexivity; destruct t2; reflexivity|].
    destruct t, t2; simpl; intros H; try discriminate; constructor. }
  destruct m as [mu at_ vo], m2 as [mu2 at2 vo2].
  assert (B : volatile_conv vo vo2 /\ store_conv mu mu2 /\ atomic_conv at_ at2 <->
              mods_decay (Mods mu at_ vo) (Mods mu2 at2 vo2) = true).
  { unfold mods_decay; simpl. split.
    - intros (V & S & At). inversion V; inversion S; inversion At; subst;
        repeat match goal with b : bool |- _ => destruct b end; reflexivity.
    - intros H. destruct vo, vo2, mu, mu2, at_, at2; simpl in H; try discriminate; repeat split; constructor. }
  rewrite andb_true_iff, <- A, <- B. split.
  - intros H. inversion H; subst. simpl in *. auto.
  - intros (T & V & S & At). constructor; auto.
Qed.

(* the 24 forms of reference, and how many of the 576 ordered pairs are a decay *)
Definition all_mods : list mods :=
  flat_map (fun a => flat_map (fun b => map (fun c => Mods a b c) [false; true]) [false; true]) [false; true].
Definition forms : list (tribe * mods) := flat_map (fun t => map (fun m => (t, m)) all_mods) [Shared; Excl; Unm].
Example twenty_four : length forms = 24.
Proof. reflexivity. Qed.
(* tribe: 6 pairs of 9; volatile and atomic: 3 of 4 each; mut: 3 of 4: 6 * 3 * 3 * 3 = 162 *)
Example decays_among_them :
  length (filter (fun p => tribe_decays (fst (fst p)) (fst (snd p)) && mods_decay (snd (fst p)) (snd (snd p)))
                 (list_prod forms forms)) = 162.
Proof. reflexivity. Qed.
