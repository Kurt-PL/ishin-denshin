# Type inference of the Kurt programming language

A Rocq model of §5.12 (type inference) of the Kurt specification, as Annex M.3 states it, with proofs.
Types are found by unification with flows, one unit at a time, without generalisation.

No axioms, no classical logic, nothing admitted.  Rocq 9.3.0.

## Build and check

    ./build            # every module (two compile processes)
    ./check pa         # each theorem listed in Assumptions.v is closed under the global context
    ./check text       # no Admitted, admit, Axiom, Parameter or classical library in any source
    ./check chk        # rocqchk on every module

## The model

A programme is a list of declarations (`Lang.v`).  A unit is a subroutine body, a `const` or `static` wherever it
stands, an implanted constant, or an outermost expression that lies in none of these (`Units.v`).  The
translator reads off each unit its nodes, the relations of M.3.2 between them, and its requirements
(`Translate.v`); a node is named by the position of its construct.  The numbered result is solved by the steps of
M.3.3 to M.3.5 (`Solve.v`) and checked against the constraints of M.3.6.

A requirement is a finite tree over forms: it waits until the forms that it asks for are determined, and then
gives relations or rejects.  The nodes of every case of every requirement are made beforehand, so that a use
costs the sum over the declarations that could answer it.  A bound in the size of a numbered unit is therefore
not a bound in the size of its text.

## Theorems, by the annex

Unless a premise is named, a theorem holds for every numbered unit and every well formed state.

| Annex | What it says | Theorems |
|---|---|---|
| M.3.1.4 | applying conclusions gives the least state above in which they hold | `Order.v` |
| M.3.1.5 | one unit at a time: every allowed order gives the same verdict and types; a circle is refused; a unit depends on others only through the types of the declarations it names | `any_allowed_order`, `refused_in_every_order`, `order_is_allowed`, `circle_refused`, `check_is_any_order`, `solve_unit_depends`, `solve_unit_is_infer` |
| M.3.2 | the relations of the text, as an inductive relation, are those the translator collects | `states_is_the_translation`, `states_req_is_the_translation`, `sites_occur`, `inst_written` |
| M.3.7.1 | a ready requirement stays ready and adds the same, in every later state that is closed in the components (see "Heads and bounds") | `eval_mono` |
| M.3.7.3 | closure reaches the least closed state, in any order, and rejects only where there is none | `posfix_closed`, `posfix_least`, `any_order`, `any_order_rejects`, `any_order_goes_on`, `step_lowers` |
| M.3.7.5 | cl is closed, and below every closed state that also holds what bare adds in computing it; without that it is not the least | `cl_closed`, `cl_least_added` (and `cl_least`, with a stronger premise), `cl_not_least` |
| M.3.7.7 | termination | `steps_linear`, `solve_terminates`, `infer_terminates`, `sol_terminates` |
| M.3.7.9 | J is the common type by decay; sol is the least solution | `J_lub`, `J_undef`, `J_mono`, `J_set`, `sol_solves`, `sol_least` |
| M.3.7.11 | determinacy | `determinacy`, `uniqueness`, `components_order` |
| M.3.7.13 | no step changes a given form | `forms_stay`, `written_forms` |
| M.3.7.15 | an accepted unit satisfies every constraint, in every unit of an accepted programme | `infer_accepted`, `grounded_acyclic`, `accepted_units` |
| M.3.7.17 | node and requirement numbers are names | `renaming_invariance`, `reordered`, `same_up_to_names` |
| §8.2 | decay, as a relation over the conversions that need no `airside`, is the function used | `decay_is_the_function` |
| §9.2.1 | a method is chosen on the type as it ends up | `choice_spec`, `chosen_on_the_final_type` |
| declarations | their order changes no verdict and no type | `order_of_declarations` |
| cost | one pass is linear in the size of a numbered unit, and the passes are linear in number | `pass_linear`, `work_quadratic` |

The premises of the unit theorems: no two units have one key.  Of `order_of_declarations`: no two declarations
of a kind have one name; the two listings differ in the order of declarations, of the members of an `impl`
block, and of `static`s among other statements; each `impl` block keeps the key by which the model names it.
Determinacy is of units with the same nodes; renaming carries it to any numbering.

"Decay" in `J_lub` and `sol_least` is decay as far as descriptors tell; that two referents are one type is
checked at the end (M.3.6.3).

## §5.12 as a relation

`states P r` (`Annex.v`) is "the text of P states r": one constructor for each relation that §5.12 and the clauses
it cites state.  M.3.2 itself only defines the relations and what a requirement is.
That the operands of the arithmetic, bitwise and ordering operators are numeric is no sentence of M.3.2 but a
constraint of clause 6 (§6.5 to §6.7); it stands apart as `states_clause6`.  `Text.v` proves
`states P r \/ states_clause6 P r <-> In r (text_rels P)`.

| Constructors | What states it (§5.12 and the clauses) |
|---|---|
| `wt_node`, `wt_has`, `wt_mark`, `wt_part`, `wt_within`, `st_length` | written types; lengths |
| `e_name`, `e_annot`, `e_bound_const` | names have the type of what they name |
| `has_form` through `st_form`; `e_cast`, `e_typed`, `e_operand`, `e_cmp`, `e_arith`, `e_neg`, `e_compound`, `e_cas`, `e_carry`, `e_len_*` | the clause of each construct |
| `st_signature`, `st_result`, `st_composite`; `e_composite`, `e_cpattern`, `e_bind`, `e_at`, `e_tuple`, `e_lit`, `e_range*`, `e_spat`, `e_letelse`, `e_else_let`, `e_else_iflet`, `e_else_whilelet`, `e_or`, `e_or_binds`, `e_try` | signatures, fields, patterns |
| `required` through `st_assignable` | what must be assignable |
| `yields`, `yields_void` through `st_value`, `st_void`; `branching` through `st_construct`; `st_return_void`; `st_jump`, `S_none_value`, `S_falls` | values that flow to a construct |
| `element`, `operand`, `e_object` | elements and referents |
| `initializes` through `st_initializer`; `S_none_binding` | initializers without written type; a binding with no value |
| `st_lit`, `st_default`, `st_cast`, `st_diverges` | literals, defaults, casts |
| `rq_*` | requirements |
| `st_node` | (M.3.6.2) a node of the text |

`bare` (M.3.4.3, `Rules.v`) reads two marks of the relations: `Wr`, the node of a written type, and `Br`, the node
of a construct that values flow to (§5.12).  Such a construct, while undetermined, is equated with a class of a written type that it
flows into; nothing is equated eagerly at a flow.

"Receives no value" speaks negatively of the whole text, so `states` states it after, and
from, the other sentences.  What M.3.2.1 says of the pairs in F, `ready` of M.3.2.2, and which blocks are on a type (§9.2.1) speak of a
state; they are in the requirements and the solver.

## Examples

`Examples.v` and `Clauses*.v` run programmes of §5.12 and of the clauses, and give the verdict and the types of
their bindings; `Points.v` does so for `else.x`, express blocks, the logical operators, patterns, lengths and
constructs at written types, `Lengths.v` for lengths by value, `Heads.v` for heads and bounds, `Rows.v` for a method invocation that waits, `Subjects.v` for subject bounds, `Defaults.v` for defaults, `Standing.v` for further sentences, and `Forms.v` for the remaining forms and the constraints of clauses 6 and 7.  `Faults.v` and `Counter.v` hold programmes and states that show what is not true:

* writing on one binding the type that it is given can change the verdict (`rejected_with_one_name_written`);
* a field or method requirement waits on the referent of its receiver too (`thr_of_the_receiver_is_waited_upon`);
* cl is not the least closed state (`cl_not_least`).

## The grammar of clauses 4, 6 and 7

Every expression, pattern and statement form, and where it is in the model.  "Yes" means a constructor of
`Lang.v`.  "Expanded" means a definition of `Surface.v` that writes it by other constructors, as its clause
defines it.  "Carried" means that a programme writes it by another form that gives the same types.

| Form | In the model |
|---|---|
| literals, `cellbits`, names, parentheses | yes (parentheses carried: they are not in the syntax tree) |
| composite, array, repeat, anonymous struct construction; `unwritten` | yes |
| wild construction `E::wild` | carried: an expression of the stated type `E` (`ETyped`) |
| invocations: subroutine, method, qualified, implanted item, `T::f` of a bounded parameter | yes |
| `f[T]` where a subroutine is named and not invoked | yes (`EInst`) |
| field, anonymous field, `?`, `contract ... else` | yes |
| `-`, `!`, `*`, `&`, `$`, `%` | yes |
| identity `+e` | yes (`EOperand ONum`) |
| arithmetic, saturating, widening, bitwise, shift, comparison, logical, assignment, compound assignment | yes; an operand whose operator asks an integer or a contract is marked by `EOperand` |
| compare-and-swap | yes |
| cast, reinterpretation | carried by one cast: `as` and `as!` type alike |
| `e as ?` (discriminant) | carried: `EMcall e "?"`, a requirement on the variant type of `e`; its default is the discriminant type that the declaration states (`e_discrim`) |
| `airside` block, `const` block | carried: a block |
| `xlat?`, `arbit?` conditional | carried: an `if` |
| `T'size`, `T'align`, `T'offset(f)` | expanded: `type_layout`, an expression of type `uaddr` |
| `T'bound(X)` | expanded: `type_bound`, an expression of type `verdict[%void, void]` |
| `if`, `if let`, `match` with its filter clause, `while`, `while let`, `loop`, `return`, `break`, `continue`, `express`, `trap` | yes |
| `while ... and then` continuation, `then` forms | carried: a block, the same conditional |
| labelled block, labelled loop | yes |
| labelled `if` or `match` | expanded: `labelled` |
| block, expression statement, `let`, `let ... else`, `const`, `static` | yes (a `let` of one identifier is `SLet`; its `else` block, never run, is not typed) |
| `let` of a pattern without initializer | carried: an `unwritten` initializer |
| literal, identifier, `?`, composite, anonymous struct, slice, string, range, binding pattern, or-pattern | yes (`...` carried by `?`) |
| `wild`, `wild(x)` | `wild` carried by `?`; `wild(x)` yes (`PWildV`) |
| type alias, generic ones included | expanded: `with_aliases` |
| subroutine, type or contract declared inside a block | carried: declared with the programme's declarations under a name of its own (what a name denotes is settled before typing) |

## Constraints of clauses 6 and 7 on types

They are no sentences of M.3.2 and stand apart from them (`states_clause6`), looked at when a unit is solved:
numeric operands (06.md §6.5 to §6.7), integer operands of the bitwise, shift, saturating and widening operators,
contract operands of `and`, `or`, `xor` (07.md §7.2.2), and, where the receiver of a method invocation is itself
a reference, that the reference the method takes can be made of it (06.md §6.3.6).  `e?` asks that the failure
payload of `e` be that of the enclosing result (06.md §6.3.4), and `return;` returns a `void` value.

The reference that a method takes of a receiver that is a place is not checked: whether the place may be
borrowed that way (its binding being `mut`) is no question of its type.

`wild(x)` takes `volatile` and `atomic` from the matched type where that is a reference; a reference further out,
around an enclosing pattern, is not followed.

## What the theorems assume

* Theorems about units (`any_allowed_order`, `circle_refused`, `check_is_any_order`, `accepted_units`): no two
  units have one key.
* `order_of_declarations`: no two declarations of one kind have one name, outermost expressions included; the two
  listings differ in the order of declarations, of the members of an `impl` block, and of `static`s among other
  statements; each block keeps the key by which the model names it.
* `components_order`: a node has one component at each position.  Theorems about states: the state is well
  formed, as every state reached from the start is.  `renaming_invariance`: the renaming is one to one, and keeps
  the nodes outside the unit and the largest requirement number.
* `states_is_the_translation` assumes nothing.
* No walk of the syntax, of the protocols or of aliases is cut short: `jumps_fuel`, `targets_fuel`,
  `pmethod_enough`, `powner_enough`, `expansion_is_complete` (`Fuel.v`) show that each bound in the definitions is
  enough.

## What is modelled beside M.3

* Whether the point after a construct is reachable is read from the syntax as 02.md and 07.md §7.11 define
  reachability: nothing follows a jump or a diverging expression, both branches of a choice can be taken, and a
  `break` whose operand does not finish supplies nothing.
* Method resolution is that of 09.md §9.2.1, bracketed methods and paths `T::item` included.

## Lengths

Two lengths that are compared have the same value or name the same dependence parameter (M.3.6.4).  A length that
is no dependence parameter, a constant's name or a closed expression, stands in a programme as `TConst uses v`:
the names it uses and the value `v` that semantic analysis gives it at that place (§10.2); `[e; n]` carries it the
same way.  Its form is `FLen (LNum v)`, the form of the literal `v`, so every comparison of forms is by value: in
equating, in the join of descriptors, in assignability, and in matching `impl` blocks, for a dyn decay as well.  A
dependence parameter is `FLen (LName n)` and equals only itself.  Nothing is assumed of `v`: the theorems hold for
whatever number a programme states, and stating the value of §10.2 is the work of whatever writes the programme
down.  `Lengths.v`
holds programmes accepted and rejected.

A dependence argument in which a generic parameter occurs free is the name of a dependence parameter (§4.10).
Any other, such as `n + 1`, is `TLen LOpen`, and a programme that holds it is rejected.  In the join of descriptors
two lengths are one length where they are the same in this sense; two that differ make a slice.

## Heads and bounds

A block is on a type only where one parameter of the block stands for one type and each bound is satisfied
(09.md §9.1).  `On.v` reads this off the forms, with three answers: on (`is_on`), not on (`off`), or not yet
shown.  Two types are one where every position of both, down to the leaves, is determined and alike, and two where
at some position both are determined and differ.  A block with a repeated or bounded parameter asks this as part
of what it asks of a receiver (`PHead`), so a method invocation waits until it is shown (05.md §5.12) and a block
that is not on the type is no candidate.  Both answers persist in every later closed state (`is_on_le`, `off_le`,
`is_on_not_off`); `eval_mono` asks of the later state that it be closed in the components (`settled`).  The
premise is what M.3.1.3 asks of every state (`State.v` does not ask it), and it is needed: where `p(x)` and `p(y)` with `x` an `si4` and `y` a `ui1` are two, a later state that makes the
two one class and has not yet joined `x` and `y` calls them one (no closed state lies above it).  The same
function answers for a dyn decay and for the bounds of a generic subroutine at each use (`Rchk a (CBound p)`,
§4.10).  `Heads.v` holds programmes accepted and rejected.

## Subroutine pointer forms and names

A subroutine pointer form is fixed by its arity and by each item that §5.10 compares, the types apart (M.3.1.2):
`FFn n items`, `items` being one datum that the programme states, in `TFnP` for a written type and among the bounds
of a subroutine under the name `"#sig"` (`sig_items`).  The model compares it for equality and assumes nothing of
it; calling a value asks only the arity (`PFn`).  An identifier that names no binding, `const`, dependence
parameter or subroutine is refused (§6.2); a path that denotes a type is a composite construction (§6.2).
`Heads.v` holds programmes of both.

## Generic parameters and slice referents

No generic parameter that a source unit declares resolves to a protocol type or to the referent type of a slice
reference (09.md): each use of a generic declaration asks it of the arguments (`Rchk a CSized`, `sized`).  The
referent type of a slice reference is an array whose length is the carried length (M.3.1.2, `carried`), one for all,
which equals no written length.  `Standing.v` holds programmes of these, of item 1 of §5.12 on flows to one
undetermined referent type, of a common type of arrays of an undetermined length, and of `return` in a branch.

## Defaults

A default is strong unless an integer literal gives it (`def(a, t)` with `t` absent is that of an integer literal,
`saddr`).  Among the types that item 6 of §5.12 defaults together, those with a strong default go first; a class
takes its strong default, or `saddr` where it has none; two strong defaults that differ reject the unit
(M.3.5.7).  So the `saddr` that `v as ?` gives for `discrim(saddr)` is strong.  `Defaults.v` holds programmes of
these.

## A method invocation that waits

Item 5 of §5.12 (M.3.5.6) is `IW` (`Solve.v`), between items 4 and the defaults, and `next` runs over items 2 to 7.
The blocks that offer a method are the cases of its requirement, so the item adds no data to a unit: a case whose
condition on the receiver is not refuted (the three-valued match, and a floating or integer literal against a form
it cannot have) is on a type the receiver can be made one with; an inherent case hides a protocol case on the types
it includes; where all cases left state the same forms and the same repeated parameters, those are given to the
receiver.  Where they differ, no component of the receiver takes a default.  The theorems that quantify over the
items (termination and its bound, determinacy, renaming, forms stay, the solution) hold with it.  `Rows.v` holds
programmes on which it and the reference checker agree.

## Subject bounds

A declaration holds its subject bounds (`f_with`; `Fn_` is a declaration without any).  Within it they witness an
implementation for their subjects (09.md §9.4.2): for dyn decay and bounds through the units' table (`with_table`),
and in method resolution by `by_bounds`: a receiver that is on the subject of a bound whose protocol has the method
is searched by inherent blocks first, then by the protocol instantiations reached, each once (§9.2.1 step 2).  At
each use of the declaration the bound is asked of the types its parameters resolve to.  Of the constraints upon a
subject bound, only that its subject is no type parameter is checked.  `Subjects.v` holds programmes of these, and of
what §5.12 and annex M.3 say of written types and forms.

## Cost

`solve_terminates` and the bound on the number of steps (M.3.7.7) hold with every item.  The bound is on steps, not
on time: the solver is the items as written, and a step computes them from the state, with no index from a node to
what waits upon it.  A method invocation that waits is therefore looked at again at each step, each block of its name
with it, whether or not its receiver changed.  A unit in which N invocations wait, run under `vm_compute`, took 0.5 s
at N = 4 and 2.1 s at N = 8.

## Where the model is known to differ from the text

Accepts what the text rejects:

* A protocol type written elsewhere than as the referent type of a reference type (09.md), as in `let x: dyn p`:
  where a written type stands is not looked at.

* A constraint of clause 4 (§4.10, "shall satisfy the bound") is not checked for the bounds of struct and enum
  declarations, so neither for the bounds that these give the parameters of an `impl` block, nor for built-in
  bounds such as `copyable` and `atomic`.  Neither §5.12 nor annex M.3 states it.

Refuses what the text accepts:

* None known.

## What is outside

* Inline and global `instruct`: their operands are text for an assembler; an operand expression is listed in the
  programme (`p_outer`) with the type expected of it.
* `trap` handlers, destructors: declarations whose bodies are run by the machine, typed as any body is; a
  programme lists one as a subroutine.
* Modules, `use`, `extern` declarations: they decide what a name denotes and where a declaration is run, not
  what type it has.
* Machines (`const::xlat`, `::arbit` and the placement of §6.11): which machine a construct is on changes layouts,
  not types.
* `with` and `routes` clauses: they state what a reference may reach, which the chain rules of clause 8 use.
* Variadic parameters.
* There is no parser: programmes are Rocq terms.
* Lengths are not read from the declarations that hold them; each is listed in `p_outer`.  A
  length inside a type is given with its value (see "Lengths"); a length expression other than a literal or a name is also listed as an expression of type `uaddr`, in the body
  before the statement that writes it or in `p_outer`, and is inferred there.
* Statements at top level other than `static`s are not Kurt.  The model reads them as the body of one
  subroutine, for the examples.
* The classes are not kept by union-find and relations are not watched: the step count is proved, a running
  time of c n^2 is not.
* Nothing is proved about the soundness of the types for execution; this is the inference alone.
