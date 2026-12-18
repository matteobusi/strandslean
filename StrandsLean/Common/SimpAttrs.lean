/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Part of the port of `Common/StrandsTacticsFunctor.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

@[expose] public section

/-!
# Simp sets used by the strand tactics

## Main definitions

* `strands_simp`: computation rules for nodes on concrete traces (`Node.term`,
  `Node.unsTerm`, `List.getD` on list literals, `tr` of embedded-trace strands, …).
  Used by `simplify_term`.
* `term_simps`: computation rules of a concrete term algebra (e.g. the equations of the
  subterm relation on constructor-headed terms). This is the Lean counterpart of Rocq's
  `simpl` on terms; term instances (such as `Original/Instances/UTerms.lean`) tag their
  lemmas with it. Used by `simplify_term` and `simplify_prop`.

* `simplify_prop_simps`: the logical and arithmetic simplifications of `simplify_prop`
  (Rocq's rewrites with `or_False_l`, `and_True_r`, …, and `simpl` on index comparisons).

## Implementation notes

A simp attribute cannot be used in the file that declares it, hence this tiny file.

## References

* Rocq: `Common/StrandsTacticsFunctor.v`.
-/

/-- Computation rules for terms of nodes on concrete traces, used by `simplify_term`. -/
register_simp_attr strands_simp

/-- Computation rules of a concrete term algebra (Rocq `simpl` on terms), used by
`simplify_term` and `simplify_prop`. Term instances extend it. -/
register_simp_attr term_simps

/-- Logical and arithmetic simplifications used by `simplify_prop`. -/
register_simp_attr simplify_prop_simps
