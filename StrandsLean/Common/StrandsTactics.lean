/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/StrandsTacticsFunctor.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Strands
public import StrandsLean.Common.SimpAttrs
public import StrandsLean.Common.LogicalFacts
public meta import Lean

@[expose] public section

/-!
# Strand tactics

Proof automation used throughout the case studies: simplification of the terms of nodes
on concrete traces, and simplification/case splitting of the (often large) propositions
produced by the MPT library.

## Main tactics

* `simplify_term`, `simplify_term_in h` (also `simplify_term at h`): compute the
  (unsigned) terms of nodes on concrete traces, rewriting with the hypotheses
  `l = tr s` (right to left), `tr s = l` and `n.index = i` found in the context, then try
  to close the goal.
* `simplify_prop in h`: simplify the hypothesis `h` (trivial equalities, constructor
  (in)equalities via `term_tactic_in`, `True`/`False` connectives, double negations,
  term computations of `term_simps`), recursively destruct conjunctions (new hypotheses
  `Hand`, `Hand0`, …) and disjunctions (one goal per disjunct, hypothesis `Hor`), then
  substitute variable equations and try to close every resulting goal.
  Variants: `simplify_prop in h using decidability` (first push negations inwards and
  turn implications into disjunctions), `simplify_prop in * |-` (all hypotheses),
  `simplify_prop in |- *` (the goal), `simplify_prop in * |- *`, and the Lean-style
  `simplify_prop at h₁ h₂ ⊢` / `simplify_prop at *` / `simplify_prop`.
* `st_implication h`: `simplify_prop in h`, then, as long as `h : P → Q`, try to prove
  `P` automatically (`st_discharge`) and specialize `h` to `Q`.
* `term_tactic_in h`, `term_tactic`: the term-dependent part of `simplify_prop`
  (injectivity and disjointness of term constructors); see below.
* `st_easy`, `st_discharge`: the closing/discharging tactics used by the above.

## Main statements

* `or_False_l`, `or_False_r`, `or_True_l`, `or_True_r`, `and_True_l`, `and_True_r`,
  `and_False_l`, `and_False_r`, `false_implication`, `notTrue`, `notFalse`: the Rocq
  rewriting lemmas of `simplify_prop`.

## Typical use

```
-- `hmin`: `m` is minimal in the set of nodes containing `c`; `htr : α = tr m.strand`
have hmpt := minimal_N_then_mpt hB htr hin hmin
simp only [Mpt, Mpti, strands_simp] at hmpt
simplify_prop in hmpt        -- one goal per remaining case, hypotheses `Hand`, `Hor`, …
st_implication hcases        -- discharge the premises of `hcases` automatically
```

## Extending the tactics to a new term algebra

The Rocq functor parameter `TermTacticsSig` (`term_tactic`, `term_tactic_in`) becomes:

* the extensible tactics `term_tactic_in h` (on hypothesis `h`) and `term_tactic` (on the
  goal), declared here with a default that does nothing; a term instance adds rules with
  `macro_rules | `(tactic| term_tactic_in $h) => `(tactic| simp only [...] at $h)`
  (the most recent rule is tried first, falling back to earlier ones on failure);
* the simp set `term_simps` for computation rules of the term algebra (Rocq `simpl`).

See `Original/Instances/UTermsTactics.lean` for the instance on `UTerms.𝔸`.

## Implementation notes

* The Rocq `Ltac` matches on the shape of the hypothesis and rewrites with one lemma at a
  time; here each simplification phase is a single `simp only` call with the Rocq lemmas
  (`or_False_l`, `and_True_r`, `notTrue`, … — kept below under their Rocq names, they are
  `Iff` versions of core simp lemmas), followed by a structural pass written in
  `TacticM` (`elab`).
* Rocq names the hypotheses it creates `Hand`, `Hand0`, `Hor`, …; we generate the same,
  accessible, names so that proof scripts can refer to them.
* Rocq handles `~~P` by applying the double negation when the goal is `False`; Lean is
  classical, so `simplify_prop` simply rewrites with `not_not`. For the same reason
  `using decidability` needs no hint database. `simplify_prop` also rewrites
  `¬ (P ∨ Q)` into `¬ P ∧ ¬ Q` (intuitionistically valid), which Rocq only does with
  `using decidability`.
* Rocq's `simplify_prop` starts with `simpl in H`, which may unfold any fixpoint; here only
  the lemmas of `term_simps` are used, so recursive predicates such as `Mpt` must be
  unfolded explicitly beforehand (`simp only [Mpt, Mpti, strands_simp] at h`), as Rocq
  scripts already do with `autounfold`/`simpl`. The `if`s on index comparisons that
  this produces are evaluated by `simplify_prop` (simp set `simplify_prop_simps`).
* Rocq's closing `try easy; try auto` becomes `try st_easy`.

## References

* Rocq: `Common/StrandsTacticsFunctor.v`.
-/

namespace StrandsLean

/-! ### Logical lemmas (Rocq names) -/

section LogicLemmas

variable (P : Prop)

/-- Rocq `or_False_l`. -/
theorem or_False_l : False ∨ P ↔ P := by simp
/-- Rocq `or_False_r`. -/
theorem or_False_r : P ∨ False ↔ P := by simp
/-- Rocq `or_True_l`. -/
theorem or_True_l : True ∨ P ↔ True := iff_true_intro (.inl trivial)
/-- Rocq `or_True_r`. -/
theorem or_True_r : P ∨ True ↔ True := iff_true_intro (.inr trivial)
/-- Rocq `and_True_l`. -/
theorem and_True_l : True ∧ P ↔ P := by simp
/-- Rocq `and_True_r`. -/
theorem and_True_r : P ∧ True ↔ P := by simp
/-- Rocq `and_False_l`. -/
theorem and_False_l : False ∧ P ↔ False := by simp
/-- Rocq `and_False_r`. -/
theorem and_False_r : P ∧ False ↔ False := by simp
/-- An implication with a true premise and a false conclusion is false
(Rocq `false_implication`). -/
theorem false_implication : (True → False) ↔ False := ⟨fun h ↦ h trivial, False.elim⟩
/-- Rocq `notTrue`. -/
theorem notTrue : ¬ True ↔ False := not_true
/-- Rocq `notFalse`. -/
theorem notFalse : ¬ False ↔ True := iff_true_intro not_false

end LogicLemmas

/-! ### Simp sets -/

attribute [simplify_prop_simps] eq_self ne_eq or_False_l or_False_r or_True_l
  or_True_r and_True_l and_True_r and_False_l and_False_r explosion false_implication notTrue
  notFalse true_implies not_not SignedTerm.uns_plus SignedTerm.uns_minus SignedTerm.IsPositive
  ite_true ite_false Nat.zero_add Nat.lt_irrefl

attribute [strands_simp] Node.term Node.unsTerm SignedTerm.uns_plus SignedTerm.uns_minus
  Node.IsPositive Node.IsNegative List.getD_cons_zero List.getD_cons_succ List.getD_nil
  List.length_cons List.length_nil

/-! ### Term-dependent hooks (Rocq `TermTacticsSig`) -/

/-- `term_tactic_in h` decomposes the equations between terms in hypothesis `h`
(injectivity of constructors, disjointness, …). It is the term-dependent part of
`simplify_prop`; term instances extend it with `macro_rules` (Rocq `term_tactic_in`,
a parameter of the `TermTacticsSig` module type). By default it does nothing. -/
syntax (name := termTacticIn) "term_tactic_in " ident : tactic

/-- `term_tactic` decomposes the equations between terms in the goal; the goal version of
`term_tactic_in` (Rocq `term_tactic`). By default it does nothing. -/
syntax (name := termTactic) "term_tactic" : tactic

macro_rules | `(tactic| term_tactic_in $_) => `(tactic| skip)
macro_rules | `(tactic| term_tactic) => `(tactic| skip)

/-! ### Closing tactics -/

/-- `st_easy` closes easy goals: `True`, hypotheses, `rfl`, contradictory hypotheses
(including constructor mismatches); the Lean counterpart of Rocq `try easy; try auto`. -/
syntax (name := stEasy) "st_easy" : tactic

macro_rules
  | `(tactic| st_easy) =>
    `(tactic| first | done | trivial | contradiction | assumption | rfl
                    | (intro; first | contradiction | assumption))

/-! ### `simplify_term` -/

section Implementation

open Lean Elab Tactic Meta

/-- The hypotheses `l = tr s`, `tr s = l` and `n.index = i` of the main goal, as simp
arguments (`← h`, `h`, `h`), used by `simplify_term` to compute traces and indices. -/
meta def traceRewrites : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  withMainContext do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let some (_, lhs, rhs) := ty.consumeMData.eq? | continue
      let h ← Term.exprToSyntax (mkFVar d.fvarId)
      if rhs.isAppOf ``StrandSig.tr && !lhs.isAppOf ``StrandSig.tr then
        out := out.push (← `(Lean.Parser.Tactic.simpLemma| ← $h:term))
      else if lhs.isAppOf ``StrandSig.tr || lhs.isAppOf ``Node.index then
        out := out.push (← `(Lean.Parser.Tactic.simpLemma| $h:term))
    return out

/-- Run `simplify_term` at the given simp location syntax (the goal if `none`). -/
meta def simplifyTermAt (loc : Option (TSyntax ``Lean.Parser.Tactic.location)) : TacticM Unit := do
  let rws ← traceRewrites
  let simpTac ← match loc with
    | none => `(tactic| simp -failIfUnchanged only [strands_simp, term_simps, eq_self,
        true_and, and_true, true_or, or_true, false_or, or_false, not_true_eq_false,
        not_false_eq_true, $rws,*])
    | some l => `(tactic| simp -failIfUnchanged only [strands_simp, term_simps, eq_self,
        true_and, and_true, true_or, or_true, false_or, or_false, not_true_eq_false,
        not_false_eq_true, $rws,*] $l:location)
  evalTactic simpTac
  if !(← getGoals).isEmpty then
    evalTactic (← `(tactic| try st_easy))

end Implementation

/-- `simplify_term` computes the terms of nodes on concrete traces in the goal: it unfolds
`Node.unsTerm`, `Node.term`, `SignedTerm.uns`, evaluates `List.getD` on list literals and
the term computations of `term_simps` (e.g. the subterm relation), rewriting with the
hypotheses `l = tr s` (right to left), `tr s = l` and `n.index = i` of the context, then
tries to close the goal with `st_easy` (Rocq `simplify_term`). -/
elab (name := simplifyTerm) "simplify_term" : tactic => simplifyTermAt none

/-- `simplify_term_in h` is `simplify_term` at hypothesis `h` (Rocq `simplify_term_in`). -/
elab (name := simplifyTermIn) "simplify_term_in " h:ident : tactic => do
  simplifyTermAt (some (← `(Lean.Parser.Tactic.location| at $h:ident)))

/-- `simplify_term at h₁ … ⊢` is `simplify_term` at the given locations. -/
elab (name := simplifyTermAtStx) "simplify_term" l:Lean.Parser.Tactic.location : tactic =>
  simplifyTermAt (some l)

/-! ### `simplify_prop` -/

section Implementation

open Lean Elab Tactic Meta

/-- A Rocq-style fresh name: `base` if unused, else `base0`, `base1`, … -/
meta def rocqFreshName (base : Name) (avoid : List Name := []) : TacticM Name :=
  withMainContext do
    let lctx ← getLCtx
    let used (n : Name) := (lctx.findFromUserName? n).isSome || avoid.contains n
    if !used base then return base
    let mut i := 0
    while used (base.appendAfter (toString i)) do i := i + 1
    return base.appendAfter (toString i)

/-- Run `x` on every goal, collecting the resulting goals. -/
meta def forEachGoal (x : TacticM Unit) : TacticM Unit := do
  let mut acc := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    x
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList

/-- One simplification phase of `simplify_prop` on hypothesis `h`. -/
meta def simplifyPropStep (h : Ident) (dec : Bool) : TacticM Unit := do
  if dec then
    evalTactic (← `(tactic| try push +distrib Not at $h:ident))
    evalTactic (← `(tactic| try simp only [imp_iff_not_or] at $h:ident))
  evalTactic (← `(tactic| try simp only [simplify_prop_simps, term_simps, not_or,
    reduceCtorEq, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLeDiff] at $h:ident))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| term_tactic_in $h:ident))

/-- The recursive core of `simplify_prop in h` (Rocq `simplify_prop_inner`): simplify `h`,
then destruct it if it is a conjunction or a disjunction, and recurse on the parts.
Works on the main goal only and leaves all the resulting goals. -/
meta partial def simplifyPropInner (h : Name) (dec : Bool) : TacticM Unit := focus do
  let hId := mkIdent h
  simplifyPropStep hId dec
  if (← getGoals).isEmpty then return
  -- `h` may have been cleared (it became `True`)
  let some d := (← withMainContext do return (← getLCtx).findFromUserName? h) | return
  let ty ← withMainContext do whnfR (← instantiateMVars d.type)
  if ty.isAppOfArity ``And 2 then
    let h₁ ← rocqFreshName `Hand
    let h₂ ← rocqFreshName `Hand [h₁]
    evalTactic (← `(tactic| obtain ⟨$(mkIdent h₁):ident, $(mkIdent h₂):ident⟩ := $hId:ident))
    simplifyPropInner h₁ dec
    forEachGoal do
      if (← withMainContext do return (← getLCtx).findFromUserName? h₂).isSome then
        simplifyPropInner h₂ dec
  else if ty.isAppOfArity ``Or 2 then
    let h₁ ← rocqFreshName `Hor
    evalTactic (← `(tactic| rcases $hId:ident with $(mkIdent h₁):ident | $(mkIdent h₁):ident))
    forEachGoal (simplifyPropInner h₁ dec)

/-- Substitute all variable equations `x = e`/`e = x` of the main goal, like `subst_vars`
(Rocq `subst`), but when both sides are variables, eliminate an inaccessible one (e.g.
introduced by `cases`) rather than a named one, so that user-chosen names survive. -/
meta partial def substVarsPreferNamed (tried : Std.HashSet FVarId := {}) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let cand ← withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail || tried.contains d.fvarId then continue
      let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? | continue
      let ok (x other : Expr) : MetaM Bool := do
        let .fvar x := x | return false
        if ← x.isLetVar then return false
        return !(other.containsFVar x)
      let inacc (x : Expr) : MetaM Bool := return (← x.fvarId!.getUserName).hasMacroScopes
      let lOk ← ok lhs rhs
      let rOk ← ok rhs lhs
      if lOk && rOk then
        return some (d.fvarId, if (← inacc lhs) && !(← inacc rhs) then lhs else rhs)
      if rOk then return some (d.fvarId, rhs)
      if lOk then return some (d.fvarId, lhs)
    return none
  let some (h, x) := cand | return
  let xStx ← withMainContext <| Term.exprToSyntax x
  let ok ← tryTactic (evalTactic (← `(tactic| subst $xStx:term)))
  substVarsPreferNamed (if ok then tried else tried.insert h)

/-- `simplify_prop in h` (Rocq `simplify_prop in H [using decidability]`): the recursive
simplification followed by `substVarsPreferNamed` and `st_easy` on every resulting goal. -/
meta def simplifyPropHyp (h : Name) (dec : Bool) : TacticM Unit := focus do
  simplifyPropInner h dec
  forEachGoal do
    substVarsPreferNamed
    evalTactic (← `(tactic| try st_easy))

/-- `simplify_prop in |- *` (Rocq): simplify the goal; if it is a negation `¬ P`
(`P → False`), introduce `P` as `Hcontra` and simplify it. -/
meta def simplifyPropGoal : TacticM Unit := focus do
  evalTactic (← `(tactic| try simp only [simplify_prop_simps, term_simps,
    reduceCtorEq, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLeDiff]))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| term_tactic))
  if (← getGoals).isEmpty then return
  let tgt ← withMainContext do whnfR (← instantiateMVars (← getMainTarget))
  let isNeg := tgt.isAppOfArity ``Not 1 ||
    (tgt.isForall && tgt.bindingBody!.isConstOf ``False && !tgt.bindingBody!.hasLooseBVars)
  if isNeg then
    let hc ← rocqFreshName `Hcontra
    evalTactic (← `(tactic| intro $(mkIdent hc):ident))
    simplifyPropHyp hc false

/-- The accessible propositional hypotheses of the main goal. -/
meta def propHypNames : TacticM (Array Name) := withMainContext do
  (← getLCtx).foldlM (init := #[]) fun acc d ↦ do
    if d.isImplementationDetail || d.userName.hasMacroScopes then return acc
    if ← isProp d.type then return acc.push d.userName else return acc

/-- `simplify_prop in * |-`: `simplify_prop in h` on every (accessible) propositional
hypothesis `h`, in every resulting goal. -/
meta def simplifyPropAllHyps : TacticM Unit := do
  for h in ← propHypNames do
    forEachGoal do
      if (← withMainContext do return (← getLCtx).findFromUserName? h).isSome then
        simplifyPropHyp h false

end Implementation

/-- `simplify_prop in h` simplifies hypothesis `h` (Rocq `simplify_prop in H`):

* trivial equalities `x = x` become `True`, and equations between terms are decomposed
  by `term_tactic_in` (constructor injectivity, disjointness);
* `True`/`False` are simplified away in connectives, `¬¬P` becomes `P`,
  `¬ (P ∨ Q)` becomes `¬ P ∧ ¬ Q`; if `h` becomes `False` the goal is closed, if it
  becomes `True` it is cleared;
* conjunctions are destructed into `Hand`, `Hand0`, … and disjunctions are split into
  one goal per disjunct (hypothesis `Hor`), recursively;
* finally variable equations are substituted (Rocq `subst`, keeping user-chosen names
  when possible) and `st_easy` runs on every resulting goal.

With `using decidability`, negations are first pushed inwards (`¬ (P ∧ Q)` becomes
`¬ P ∨ ¬ Q`) and implications `P → Q` become `¬ P ∨ Q`. -/
syntax (name := simplifyPropIn) "simplify_prop" " in " ident (" using " &"decidability")? :
  tactic

/-- `simplify_prop in * |-` is `simplify_prop in h` on every hypothesis
(Rocq `simplify_prop in * |-`). -/
syntax (name := simplifyPropHyps) "simplify_prop" " in " "*" rocqTurnstile : tactic

/-- `simplify_prop in |- *` simplifies the goal; if it is a negation `¬ P`, `P` is
introduced as `Hcontra` and simplified (Rocq `simplify_prop in |- *`). -/
syntax (name := simplifyPropGoalStx) "simplify_prop" " in " rocqTurnstile "*" : tactic

/-- `simplify_prop in * |- *` is `simplify_prop in * |-` then `simplify_prop in |- *`
(Rocq `simplify_prop in * |- *`). -/
syntax (name := simplifyPropEverywhere) "simplify_prop" " in " "*" rocqTurnstile "*" : tactic

/-- Lean-style locations for `simplify_prop`: `simplify_prop at h₁ h₂ ⊢`,
`simplify_prop at *`; plain `simplify_prop` works on the goal. -/
syntax (name := simplifyPropLoc) "simplify_prop" (ppSpace Lean.Parser.Tactic.location)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| simplify_prop in $h:ident $[using decidability%$dec]?) =>
    simplifyPropHyp h.getId dec.isSome
  | `(tactic| simplify_prop in * $_:rocqTurnstile) => simplifyPropAllHyps
  | `(tactic| simplify_prop in $_:rocqTurnstile *) => simplifyPropGoal
  | `(tactic| simplify_prop in * $_:rocqTurnstile *) => do
    simplifyPropAllHyps
    forEachGoal simplifyPropGoal
  | `(tactic| simplify_prop $[$loc]?) => do
    match loc with
    | none => simplifyPropGoal
    | some loc =>
      match expandLocation loc with
      | .wildcard => simplifyPropAllHyps; forEachGoal simplifyPropGoal
      | .targets hs goal =>
        for h in hs do
          forEachGoal do
            if (← withMainContext do return (← getLCtx).findFromUserName? h.getId).isSome then
              simplifyPropHyp h.getId false
        if goal then forEachGoal simplifyPropGoal

/-! ### `st_implication` -/

/-- `st_discharge` tries to prove a premise for `st_implication`: `st_easy`, `omega`,
`simplify_term` (possibly followed by `omega`), or `tauto` (Rocq
`solve [easy | lia | (simplify_term; try easy; try lia) | intuition]`). -/
syntax (name := stDischarge) "st_discharge" : tactic

macro_rules
  | `(tactic| st_discharge) =>
    `(tactic| first | (st_easy; done) | omega | (simplify_term; done)
                    | (simplify_term; omega) | tauto)

section Implementation

open Lean Elab Tactic Meta

/-- The recursive core of `st_implication`. -/
meta partial def stImplicationCore (h : Name) : TacticM Unit := focus do
  simplifyPropHyp h false
  forEachGoal do
    let some d := (← withMainContext do return (← getLCtx).findFromUserName? h) | return
    let ty ← withMainContext do whnfR (← instantiateMVars d.type)
    -- a non-dependent implication `P → Q` with `P : Prop`
    let .forallE _ dom body _ := ty | return
    if body.hasLooseBVars then return
    unless ← withMainContext (isProp dom) do return
    let hId := mkIdent h
    let ok ← tryTactic (evalTactic (← `(tactic| specialize $hId:ident (by st_discharge))))
    if ok then stImplicationCore h

end Implementation

/-- `st_implication h` (Rocq `st_implication H`) runs `simplify_prop in h` and then, as long
as `h : P → Q` and `P` can be proved by `st_discharge` (`st_easy`, `omega`,
`simplify_term`, `tauto`), specializes `h` to `Q` and starts over. -/
elab (name := stImplication) "st_implication " h:ident : tactic =>
  stImplicationCore h.getId

end StrandsLean
