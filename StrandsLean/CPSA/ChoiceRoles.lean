/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/ChoiceRoles.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.RoleSyntax

@[expose] public section

/-!
# CPSA choice expansion for shared-prefix roles

A role with `choice` is described by a tree of trace segments: every branch of a choice
extends the common prefix. It desugars into a flat list of roles, one per maximal path in
the tree, whose names join the names of the segments with `-`.

```
open StrandsLean CPSA DirectSyntax

def clientRoles : List Role :=
  CHOICE "client" VARS [[ca, cs] IS .name, [cn] IS .text, [cpw] IS .skey]
    NONORIG [] UNIQORIG vars{cn}
    TRACES [
      TRACE [send cat{ca, cn}, recv enc{cn}_(ltk ca cs)]
      THEN [
        TRACE "pw" [send enc{cn}_cpw],
        TRACE "pub" [send enc{cn}_(pubk ca)]]]
-- = roles "client-pw" and "client-pub", by `rfl`
```

## Main definitions

* `TraceTree`: trees of trace segments, with constructors `leaf` and `choice`
  (Rocq `trace_tree`, `TLeaf`, `TChoice`).
* `traceRoleName`, `traceNode`, `namedTraceNode`, `traceChoice`, `namedTraceChoice`.
* `traceTreeRoles`, `tracesRoles`, `choiceRoles`: the desugaring into lists of roles
  (Rocq `trace_tree_roles`, `traces_roles`, `choice_roles`).

## Notation (scoped in `StrandsLean.CPSA`)

`DEFROLE name VARS vars TRACE tr NONORIG no UNIQORIG uo` (`defrole`), `TRACE tr`,
`TRACE "name" tr`, `TRACE tr THEN bs`, `TRACE "name" tr THEN bs` (the four tree
constructors), and `CHOICE base VARS vars NONORIG no UNIQORIG uo TRACES bs`
(`choiceRoles` with an empty prefix), as in Rocq. Every argument is a term at maximal
precedence (a list, a string literal, an identifier or a parenthesized term); lists are
written with `,` instead of `;`. The segment names of `TRACE` must be string literals.

## Implementation notes

* `TraceTree.choice` nests `List TraceTree`, so `traceTreeRoles` is defined by mutual
  structural recursion with `traceTreesRoles` on lists of trees, which is
  `(bs.map (traceTreeRoles …)).flatten` (`traceTreesRoles_eq`), Rocq's
  `List.concat (map …)`. Structural recursion keeps the desugaring computable by `rfl`.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 4.2 and Figure 4.
* Rocq: `CPSA/ChoiceRoles.v`.
-/

namespace StrandsLean.CPSA

/-- Trees of trace segments: a leaf ends a role, a choice continues with each of its
branches (Rocq `trace_tree`). -/
inductive TraceTree where
  /-- A final named segment (Rocq `TLeaf`). -/
  | leaf : String → List Event → TraceTree
  /-- A named segment followed by a choice among branches (Rocq `TChoice`). -/
  | choice : String → List Event → List TraceTree → TraceTree
  deriving Repr

/-- The name of a role extended by a segment named `name`: `base-name`, or `base` when the
segment is anonymous (Rocq `trace_role_name`). -/
def traceRoleName (base name : String) : String :=
  if name = "" then base else base ++ "-" ++ name

/-- An anonymous final segment, written `TRACE tr` (Rocq `trace_node`). -/
def traceNode (tr : List Event) : TraceTree := .leaf "" tr

/-- A named final segment, written `TRACE name tr` (Rocq `named_trace_node`). -/
def namedTraceNode (name : String) (tr : List Event) : TraceTree := .leaf name tr

/-- An anonymous segment followed by a choice, written `TRACE tr THEN bs`
(Rocq `trace_choice`). -/
def traceChoice (tr : List Event) (branches : List TraceTree) : TraceTree :=
  .choice "" tr branches

/-- A named segment followed by a choice, written `TRACE name tr THEN bs`
(Rocq `named_trace_choice`). -/
def namedTraceChoice (name : String) (tr : List Event) (branches : List TraceTree) :
    TraceTree :=
  .choice name tr branches

mutual

/-- The roles described by a trace tree, below the role name `base` and the trace
`prefix`: one role per path, a choice without branches ending a role
(Rocq `trace_tree_roles`). -/
def traceTreeRoles (base : String) (vars : List VarDecl) (pre : List Event)
    (non : List Msg) (uniq : List PackedTVar) : TraceTree → List Role
  | .leaf name tr => [defrole (traceRoleName base name) vars (pre ++ tr) non uniq]
  | .choice name tr branches =>
    match branches with
    | [] => [defrole (traceRoleName base name) vars (pre ++ tr) non uniq]
    | b :: bs => traceTreesRoles (traceRoleName base name) vars (pre ++ tr) non uniq (b :: bs)

/-- `traceTreeRoles` on a list of trees, concatenated (auxiliary function of the mutual
recursion; see `traceTreesRoles_eq`). -/
def traceTreesRoles (base : String) (vars : List VarDecl) (pre : List Event)
    (non : List Msg) (uniq : List PackedTVar) : List TraceTree → List Role
  | [] => []
  | t :: ts => traceTreeRoles base vars pre non uniq t ++ traceTreesRoles base vars pre non uniq ts

end

/-- `traceTreesRoles` is the concatenation of the `traceTreeRoles`. -/
@[simp] theorem traceTreesRoles_eq (base : String) (vars : List VarDecl) (pre : List Event)
    (non : List Msg) (uniq : List PackedTVar) (ts : List TraceTree) :
    traceTreesRoles base vars pre non uniq ts =
      (ts.map (traceTreeRoles base vars pre non uniq)).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [traceTreesRoles, ih]

/-- The roles described by a list of trace trees (Rocq `traces_roles`). -/
def tracesRoles (base : String) (vars : List VarDecl) (pre : List Event) (non : List Msg)
    (uniq : List PackedTVar) (traces : List TraceTree) : List Role :=
  traceTreesRoles base vars pre non uniq traces

/-- The roles of a role with choice, named `base` (Rocq `choice_roles`; JLAMP Figure 4). -/
def choiceRoles (base : String) (vars : List VarDecl) (pre : List Event) (non : List Msg)
    (uniq : List PackedTVar) (traces : List TraceTree) : List Role :=
  tracesRoles base vars pre non uniq traces

/-- `DEFROLE name VARS vars TRACE tr NONORIG no UNIQORIG uo` is `defrole name vars tr no uo`
(Rocq notation of the same shape). -/
scoped syntax:max "DEFROLE " term:max " VARS " term:max " TRACE " term:max " NONORIG "
  term:max " UNIQORIG " term:max : term

/-- `TRACE tr` and `TRACE "name" tr` are final trace segments; `TRACE tr THEN bs` and
`TRACE "name" tr THEN bs` are segments followed by a choice among the branches `bs`
(Rocq notations of the same shape). -/
scoped syntax:max "TRACE " (str)? term:max (" THEN " term:max)? : term

/-- `CHOICE base VARS vars NONORIG no UNIQORIG uo TRACES bs` is the list of roles of the role
`base` with choice (Rocq notation of the same shape). -/
scoped syntax:max "CHOICE " term:max " VARS " term:max " NONORIG " term:max " UNIQORIG "
  term:max " TRACES " term:max : term

macro_rules
  | `(DEFROLE $name VARS $vars TRACE $tr NONORIG $no UNIQORIG $uo) =>
    `(defrole $name $vars $tr $no $uo)
  | `(TRACE $tr:term) => `(traceNode $tr)
  | `(TRACE $name:str $tr:term) => `(namedTraceNode $name $tr)
  | `(TRACE $tr:term THEN $bs) => `(traceChoice $tr $bs)
  | `(TRACE $name:str $tr:term THEN $bs) => `(namedTraceChoice $name $tr $bs)
  | `(CHOICE $base VARS $vars NONORIG $no UNIQORIG $uo TRACES $bs) =>
    `(choiceRoles $base $vars [] $no $uo $bs)

end StrandsLean.CPSA

/-! ### Sanity checks of the notation -/

section Examples

open StrandsLean CPSA DirectSyntax

private def ca : TVar .name := ⟨"ca"⟩
private def cs : TVar .name := ⟨"cs"⟩
private def cn : TVar .text := ⟨"cn"⟩
private def cpw : TVar .skey := ⟨"cpw"⟩

private def nestedChoiceRoles : List Role :=
  CHOICE "nested-client"
  VARS [[ca, cs] IS .name, [cn] IS .text, [cpw] IS .skey]
  NONORIG []
  UNIQORIG vars{cn}
  TRACES [
    TRACE "authenticated" [
      send cat{ca, cn},
      recv enc{cn}_(ltk ca cs)]
    THEN [
      TRACE "pw" [send enc{cn}_cpw],
      TRACE "pub" [send enc{cn}_(pubk ca)]]]

example : nestedChoiceRoles.map Role.name =
    ["nested-client-authenticated-pw", "nested-client-authenticated-pub"] := rfl

example : (nestedChoiceRoles.map fun r ↦ r.trace.length) = [3, 3] := rfl

example : nestedChoiceRoles.head? = some
    (DEFROLE "nested-client-authenticated-pw"
      VARS [[ca, cs] IS .name, [cn] IS .text, [cpw] IS .skey]
      TRACE [send cat{ca, cn}, recv enc{cn}_(ltk ca cs), send enc{cn}_cpw]
      NONORIG [] UNIQORIG vars{cn}) := rfl

end Examples
