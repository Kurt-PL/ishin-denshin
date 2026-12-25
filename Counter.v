(* Two states of affairs that the annex states, shown on a state each. *)
From M3 Require Import Solve Closure Join.
Open Scope string_scope.

(* J is undefined for an array referent and another type with kind one (M.3.3.3). *)
Definition d_ (r : rho) := Desc Shared (Mods false false false) One r.
Example array_and_other : J [d_ (RArr (Lval (LNum 2))); d_ ROther] = JUndef.
Proof. reflexivity. Qed.

(* M.3.7.5: cl need not be the least closed state above its argument.  Two shared
   references a (node 0) and b (node 1), a flows to b, a.0 is si4, b.0 is not determined. *)
Definition m_ := Mods false false false.
Definition u4 : unit_ :=
  Unit 4 [(0, 0, 2); (1, 0, 3)]
       [Rhas 0 (FRef Shared m_ One); Rhas 1 (FRef Shared m_ One); Rhas 2 (FB (BInt 2)); Rfl 0 1]
       [] [] [] [] false.
(* b.0 given a protocol type: every clause of pos holds *)
Definition other : state :=
  match apply_all [UForm 0 (FRef Shared m_ One); UForm 1 (FRef Shared m_ One); UForm 2 (FB (BInt 2));
                   UForm 3 (FDyn "p" 0)] (start u4) with Some s => s | None => start u4 end.
Theorem cl_not_least :
  exists c, cl u4 (start u4) = Done c /\ wf u4 other /\ le_st (start u4) other /\ closed u4 other /\ ~ le_st c other.
Proof.
  destruct (cl u4 (start u4)) as [c| |] eqn:C; [|vm_compute in C; discriminate..].
  exists c. split; auto.
  assert (A : apply_all [UForm 0 (FRef Shared m_ One); UForm 1 (FRef Shared m_ One); UForm 2 (FB (BInt 2));
                        UForm 3 (FDyn "p" 0)] (start u4) = Some other) by (vm_compute; reflexivity).
  destruct (apply_all_ok u4 _ _ _ (wf_start u4) A) as (W & L & _).
  split; [|split; [|split]].
  - exact W.
  - exact L.
  - split; [vm_compute; reflexivity|].
    assert (E : enabled u4 other = [UForm 0 (FRef Shared m_ One); UForm 1 (FRef Shared m_ One);
                                    UForm 2 (FB (BInt 2)); UMerge 0 0; UMerge 1 1; UMerge 2 2; UMerge 3 3]
                \/ Forall (holds other) (enabled u4 other)).
    { right. vm_compute enabled. repeat constructor. }
    destruct E as [E|E]; auto. rewrite E. repeat constructor.
  - intros H. vm_compute in C. inversion C; subst c.
    assert (Q : rep other 2 = rep other 3) by (apply (le_same _ _ H); reflexivity).
    vm_compute in Q. discriminate.
Qed.
