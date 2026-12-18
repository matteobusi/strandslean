/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/SanityTactics.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.BundleInductive
public import StrandsLean.Common.MinimalMPT
public import StrandsLean.Common.StrandsTactics
public meta import Lean

@[expose] public section

/-!
# Sanity tactics

Tactics for sanity checks: building a concrete bundle and discharging, on it, the
hypotheses of a protocol guarantee. A sanity check exhibits a concrete execution
satisfying all the hypotheses of a guarantee at once, so that the guarantee is not
vacuous.

`ind_bundle` is useful beyond sanity checks: it proves `IndBundle`, or `IsBundle` via
`IndBundle_sound`, for any concrete bundle whose three lists are in derivation order.

## Main tactics

* `ind_bundle`: prove `IsBundle C` (or `IndBundle C`) for a concrete `C` whose lists are
  in reverse derivation order (each `IndBundle` constructor conses onto their heads).
  Its side conditions are closed by `indb_in`, `indb_nin`, `indb_edge`, `indb_pos`.
* `solve_role`: prove that a concrete strand belongs to a role (any inductive predicate),
  by constructor search; the premises of the role are closed by `decide`.
* `sanity_search`: the search engine behind `solve_role` and `solve_bundle_in_SS`
  (Rocq `eauto with sanity`).
* `solve_is_strand_of`: `IsStrandOf s C`, by `decide`.
* `solve_bundle_in_SS`: `BundleInSS C SSp`, one `sanity_search` per node.
* `solve_strandspace_bundle`: `StrandspaceBundle C SSp`, i.e. both of the above.
* `strand_node0_cases`, `solve_unique_strand`, `solve_no_strand`: uniqueness and absence
  of the strands of a role in `C`.
* `solve_originates`, `refute_at_most_once_in n₁ n₂`, `origin_to_mpt h`,
  `solve_at_most_once_in`: origination facts on concrete nodes and bundles.
* `bundle_lit` (also `bundle_lit at h`): evaluate the concrete bundles of the goal (or of
  `h`) into `Bundle.mk` of three list literals.

## Typical use

```
def C : Bundle Strand where
  nodes := [⟨s_ini, 0⟩, ⟨s_res, 0⟩].reverse
  intra := []
  inter := [(⟨s_ini, 0⟩, ⟨s_res, 0⟩)]

theorem s_ini_role : MyInitiator A B s_ini := by solve_role
theorem C_is_bundle : IsBundle C := by ind_bundle
theorem C_in_SS : BundleInSS C MySpace := by solve_bundle_in_SS using [s_ini_role]
theorem C_Na_once : OriginatesAtMostOnceIn C (Na : 𝔸) := by solve_at_most_once_in
```

## Main statements

* `isStrandOf_iff`, `originates_iff_forall_lt`, `originatesAtMostOnceIn_iff`: decidable
  forms of `IsStrandOf`, `Originates`, `OriginatesAtMostOnceIn`, with the corresponding
  `Decidable` instances (new, no Rocq counterpart: they let `decide` replace the Rocq
  case splits).
* `BundleInSS.nil`, `BundleInSS.cons`: `BundleInSS` on a bundle given node by node.

## Implementation notes

* Rocq's `MakeSanityTactics` functor re-instantiates `MPT` and `MakeStrandsTactics`; here
  the tactics are generic over `[TermSig A] [StrandSig S A]` and only need the imports.
* Where the kernel can just compute, the Rocq case splits are replaced by `decide`:
  memberships and non-memberships (`indb_in`, `indb_nin`), edges (`indb_edge`), signs
  (`indb_pos`), `IsStrandOf` (`solve_is_strand_of`) and `OriginatesAtMostOnceIn`
  (`solve_at_most_once_in`, which decides origination at every pair of nodes instead of
  inverting the membership hypotheses; it needs a closed term and bundle, as in all the
  Rocq uses). These tactics use `decide +kernel`: the kernel evaluates the `Decidable`
  instance once, without a second evaluation by the elaborator. No axiom is involved
  (unlike `native_decide`).
* Rocq's `eauto with sanity` uses a hint database that each example fills with
  `Hint Constructors` (the strand space and the penetrator) and `Hint Resolve` (the
  strands it exhibits). `sanity_search` instead tries the constructors of the head
  inductive of any goal automatically, so `Hint Constructors` is implicit; the
  `Hint Resolve` lemmas are passed as `using [l₁, …]` (optional: the role constructors
  usually find the strands too). The search is a depth-first backtracking search, like
  `eauto`: at each goal it tries `assumption`, `decide` (closed goals only), the lemmas,
  and then the constructors of the head inductive (depth 6 by default, as `eauto`'s 5).
  So `solve_role` works for any role defined as an inductive predicate, as in Rocq.
* `ind_bundle` first evaluates the bundle into three list literals (`bundle_lit`), so the
  lists may be written in derivation order with `.reverse`, as in Rocq.
* `strand_node0_cases` adds the hypothesis `Hn` (Rocq `Hn`), and `origin_to_mpt h` the
  hypothesis `Hm` (Rocq `Hm`, or a name given with `as`), accessible to later tactics.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 3 (the rules of `IndBundle`).
* Rocq file `Common/SanityTactics.v`.
-/

namespace StrandsLean

set_option linter.unusedSectionVars false

open Node Bundle

variable {A : Type} [TermSig A] {S : Type} [StrandSig S A]

/-! ### Decidable forms of the sanity predicates -/

section Decidability

/-- `s` is a strand of `B` iff its nodes below the length of its trace are in `B`.
New helper, used to decide `IsStrandOf`. -/
theorem isStrandOf_iff {s : S} {B : Bundle S} :
    IsStrandOf s B ↔ ∀ i < (tr s).length, (⟨s, i⟩ : Node S) ∈ B := by
  constructor
  · exact fun h i hi ↦ h ⟨s, i⟩ rfl hi
  · rintro h ⟨s', i⟩ rfl hi
    exact h i hi

/-- `IsStrandOf s B` is decidable, by `isStrandOf_iff`. -/
instance (s : S) (B : Bundle S) : Decidable (IsStrandOf s B) :=
  decidable_of_iff _ isStrandOf_iff.symm

/-- `t` originates at `n` iff `n` is positive, `t` occurs at `n`, and `t` does not occur at
the earlier nodes of the strand of `n`. New helper, used to decide `Originates`. -/
theorem originates_iff_forall_lt {t : A} {n : Node S} :
    Originates t n ↔
      IsPositive n ∧ Occurs t n ∧ ∀ i < n.index, ¬ Occurs t (⟨n.strand, i⟩ : Node S) := by
  unfold Originates
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i hi ↦ ?_, fun h n' hn' ↦ ?_⟩
  · exact h _ (lt_intrastrand_index hi rfl)
  · -- an intrastrand predecessor lies earlier on the same strand
    obtain ⟨hs, hlt⟩ := intrastrand_trans_iff.mp hn'
    obtain ⟨s', i⟩ := n'
    simp only at hs hlt
    subst hs
    exact h i hlt

/-- `Originates t n` is decidable, by `originates_iff_forall_lt`. -/
instance (t : A) (n : Node S) : Decidable (Originates t n) :=
  decidable_of_iff _ originates_iff_forall_lt.symm

/-- `OriginatesAtMostOnceIn C t`, with the quantifiers bounded by the nodes of `C`.
New helper, used to decide `OriginatesAtMostOnceIn`. -/
theorem originatesAtMostOnceIn_iff {C : Bundle S} {t : A} :
    OriginatesAtMostOnceIn C t ↔
      ∀ n ∈ C.nodes, Originates t n → ∀ n' ∈ C.nodes, Originates t n' → n = n' :=
  ⟨fun h n hn ho n' hn' ho' ↦ h n n' hn hn' ho ho',
    fun h n n' hn hn' ho ho' ↦ h n hn ho n' hn' ho'⟩

/-- `OriginatesAtMostOnceIn C t` is decidable, by `originatesAtMostOnceIn_iff`. -/
instance (C : Bundle S) (t : A) : Decidable (OriginatesAtMostOnceIn C t) :=
  decidable_of_iff _ originatesAtMostOnceIn_iff.symm

end Decidability

/-! ### `BundleInSS` node by node -/

section BundleInSSLemmas

variable {SSp : S → Prop}

/-- A bundle without nodes is in every strand space. -/
theorem BundleInSS.nil {L C : EdgeSet S} : BundleInSS ⟨[], L, C⟩ SSp :=
  fun _ h ↦ absurd h List.not_mem_nil

/-- Adding a node whose strand is in `SSp` keeps a bundle in `SSp`. -/
theorem BundleInSS.cons {n : Node S} {N : List (Node S)} {L C : EdgeSet S}
    (hn : SSp n.strand) (h : BundleInSS ⟨N, L, C⟩ SSp) : BundleInSS ⟨n :: N, L, C⟩ SSp := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hn
  · exact h m hm

end BundleInSSLemmas

/-! ### Evaluating concrete bundles -/

section Implementation

open Lean Meta Elab Tactic

/-- Evaluate a list expression to the list of its elements, by repeated weak-head
normalization (unfolding definitions such as `List.reverse`); `none` if it is not a
closed list. -/
meta partial def evalListLit? (e : Expr) : MetaM (Option (List Expr)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    let some t ← evalListLit? e.appArg! | return none
    return some (e.appFn!.appArg! :: t)
  return none

/-- Evaluate a concrete bundle into `Bundle.mk` of three list literals; `none` if it is
not concrete. -/
meta def bundleLit? (e : Expr) : MetaM (Option Expr) := do
  let e ← whnf e
  unless e.isAppOfArity ``Bundle.mk 4 do return none
  let args := e.getAppArgs
  let S := args[0]!
  let some ns ← evalListLit? args[1]! | return none
  let some ls ← evalListLit? args[2]! | return none
  let some cs ← evalListLit? args[3]! | return none
  let nodeTy := mkApp (mkConst ``Node) S
  let edgeTy ← mkAppM ``Prod #[nodeTy, nodeTy]
  return mkApp4 (mkConst ``Bundle.mk) S (← mkListLit nodeTy ns) (← mkListLit edgeTy ls)
    (← mkListLit edgeTy cs)

/-- Replace every concrete bundle (a constant or an application of a constant, of type
`Bundle _`, other than a `Bundle.mk` literal) of `e` by its evaluation `bundleLit?`. -/
meta def bundleLitIn (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x ↦ do
    let f := x.getAppFn
    unless f.isConst && !x.isAppOf ``Bundle.mk && !x.hasLooseBVars do return .continue
    let ty ← whnfR (← inferType x)
    unless ty.isAppOfArity ``Bundle 1 do return .continue
    match ← bundleLit? x with
    | some x' => return .done x'
    | none => return .continue)

end Implementation

open Lean Elab Tactic in
/-- `bundle_lit` evaluates the concrete bundles of the goal (definitions, possibly with
lists written with `.reverse`, …) into `Bundle.mk` applied to three list literals. The
result is definitionally equal. -/
elab (name := bundleLit) "bundle_lit" : tactic =>
  liftMetaTactic1 fun g ↦ do
    g.replaceTargetDefEq (← bundleLitIn (← instantiateMVars (← g.getType)))

open Lean Elab Tactic in
/-- `bundle_lit at h` is `bundle_lit` in hypothesis `h`. -/
elab (name := bundleLitAt) "bundle_lit" " at " h:ident : tactic => withMainContext do
  let fvar ← getFVarId h
  liftMetaTactic1 fun g ↦ do
    g.replaceLocalDeclDefEq fvar (← bundleLitIn (← instantiateMVars (← fvar.getType)))

/-! ### Building the bundle -/

/-- Side condition of the `IndBundle` constructors: membership of a node in a concrete
list or bundle, by computation (Rocq `indb_in`). Also usable on its own, e.g. on
`n ∈ C` for a concrete bundle `C`. -/
macro "indb_in" : tactic => `(tactic| decide +kernel)

/-- Side condition of the `IndBundle` constructors: freshness of a node, by computation
(Rocq `indb_nin`). -/
macro "indb_nin" : tactic => `(tactic| decide +kernel)

/-- Side condition of the `IndBundle` constructors: a `⟹` or `⟶` edge between concrete
nodes, by computation (Rocq `indb_edge`). -/
macro "indb_edge" : tactic => `(tactic| decide +kernel)

/-- Side condition of the `IndBundle` constructors: a concrete node is positive, by
computation (Rocq `indb_pos`). -/
macro "indb_pos" : tactic => `(tactic| decide +kernel)

/-- One step of `ind_bundle`: apply the `IndBundle` constructor matching the heads of the
three lists, and close its side conditions. -/
syntax (name := indBundleStep) "ind_bundle_step" : tactic

macro_rules
  | `(tactic| ind_bundle_step) => `(tactic| first
    | exact IndBundle.empty
    | refine IndBundle.send0 ?_ (by indb_nin) (by indb_pos) (by decide +kernel)
    | refine IndBundle.send ?_ (by indb_in) (by indb_nin) (by indb_pos) (by indb_edge)
    | refine IndBundle.recv0 ?_ (by indb_in) (by indb_nin) (by indb_edge) (by decide +kernel)
    | refine IndBundle.recv ?_ (by indb_in) (by indb_in) (by indb_nin) (by indb_edge)
        (by indb_edge))

/-- `ind_bundle` proves `IndBundle C`, or `IsBundle C` through `IndBundle_sound`, for a
concrete bundle `C` (Rocq `ind_bundle`). Each `IndBundle` constructor conses onto the
head of `nodes`, and `send`/`recv` also onto `intra`/`inter`, so the heads of the three
lists determine which one applies: no search is needed, only case recognition. The lists
must therefore be in reverse derivation order (write them in derivation order followed by
`.reverse`, as Rocq does with `rev`). If a step fails, the remaining `IndBundle` goal shows
the first node that cannot be added. -/
macro "ind_bundle" : tactic =>
  `(tactic| ((try apply IndBundle_sound); bundle_lit; repeat ind_bundle_step))

/-! ### Search for strands of a strand space -/

section Implementation

open Lean Meta Elab Tactic

/-- The constructors of the inductive type at the head of `ty`, if any. -/
meta def headConstructors (ty : Expr) : MetaM (List Name) := do
  let ty ← whnfR ty
  let .const n _ := ty.getAppFn | return []
  let some (.inductInfo info) := (← getEnv).find? n | return []
  return info.ctors

/-- Depth-first backtracking search closing all `goals` (each with its remaining
constructor depth), with `assumption`, `decide`, the given lemmas and the constructors of
the head inductive; see `sanity_search`. -/
meta partial def sanitySearchGoals (lemmas : Array Expr) : List (MVarId × Nat) → TacticM Bool
  | [] => return true
  | (g, d) :: gs => do
    if ← g.isAssigned then return ← sanitySearchGoals lemmas gs
    let ty ← g.withContext do instantiateMVars (← g.getType)
    unless ← g.withContext (isProp ty) do return false
    let s ← saveState
    -- try one alternative: on success, continue with the new goals and the rest
    let attempt (alt : TacticM (List MVarId)) (d' : Nat) : TacticM Bool := do
      try
        let new ← alt
        if ← sanitySearchGoals lemmas (new.map (·, d') ++ gs) then return true
        s.restore; return false
      catch _ =>
        s.restore; return false
    if ← attempt (g.withContext do g.assumption; return []) d then return true
    if !ty.hasMVar && !ty.hasFVar then
      let dec : TacticM (List MVarId) := do
        setGoals [g]; evalTactic (← `(tactic| decide +kernel)); getGoals
      if ← attempt dec d then return true
    for l in lemmas do
      if ← attempt (g.withContext do g.apply l) d then return true
    if d == 0 then return false
    for c in ← g.withContext (headConstructors ty) do
      let alt : TacticM (List MVarId) := g.withContext do
        g.apply (← mkConstWithFreshMVarLevels c)
      if ← attempt alt (d - 1) then return true
    return false

/-- Run `sanitySearchGoals` on the main goal, with the lemmas `ls` and the depth `d`. -/
meta def sanitySearch (ls : Array Term) (d : Nat) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let lemmas ← ls.mapM fun l ↦ Term.elabTerm l none
  unless ← sanitySearchGoals lemmas [(g, d)] do
    throwError "sanity_search: failed to prove{indentExpr (← g.getType)}"
  setGoals []

end Implementation

/-- `sanity_search` proves the main goal by a depth-first backtracking search (Rocq
`eauto with sanity`): at each goal it tries `assumption`, `decide` (on closed goals), the
lemmas `l₁, …` given with `using [l₁, …]` (Rocq `Hint Resolve`), and the constructors of
the inductive predicate at the head of the goal (Rocq `Hint Constructors`, here automatic
for every inductive). `sanity_search (depth := d)` bounds the number of nested
constructor applications (default `6`). -/
syntax (name := sanitySearchStx) "sanity_search" (" (" &"depth" " := " num ")")?
  (" using " "[" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| sanity_search $[(depth := $d)]? $[using [$ls,*]]?) =>
    sanitySearch (ls.map (·.getElems) |>.getD #[]) (d.map (·.getNat) |>.getD 6)

/-! ### Discharging the guarantee's hypotheses -/

/-- `solve_role` proves that a concrete strand belongs to a role, i.e. a goal
`Role p₁ … pₖ s` for an inductive predicate `Role` (Rocq `solve_role`). The role
constructor fixes the strand by unification; what is left is its premise, if it has one,
which for a typing discipline is a conjunction of memberships and non-memberships, closed
by `decide`. This is `sanity_search` and works for any inductive predicate. -/
macro "solve_role" : tactic => `(tactic| sanity_search)

/-- `solve_is_strand_of` proves `IsStrandOf s C` for a concrete strand and bundle, by
computation: every index below the length of the trace of `s` gives a node of `C`
(Rocq `solve_is_strand_of`). -/
macro "solve_is_strand_of" : tactic => `(tactic| decide +kernel)

/-- `solve_bundle_in_SS` proves `BundleInSS C SSp` for a concrete bundle `C`, one
`sanity_search` per node (Rocq `solve_bundle_in_SS`). The strand space `SSp` is usually an
inductive predicate whose constructors embed the penetrator and the roles, so the search
finds every strand by itself; the strands proved to be in a role beforehand can be given
with `using [l₁, …]` (Rocq `Hint Resolve … : sanity`), and side conditions such as
`KP k` are closed from the hypotheses. -/
syntax (name := solveBundleInSS) "solve_bundle_in_SS" (" using " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| solve_bundle_in_SS $[using [$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| focus
        bundle_lit
        repeat' (first | exact BundleInSS.nil | refine BundleInSS.cons ?_ ?_)
        all_goals sanity_search using [$ls,*])

/-- `solve_strandspace_bundle` proves `StrandspaceBundle C SSp`, i.e. both `IsBundle C`
(by `ind_bundle`) and `BundleInSS C SSp` (by `solve_bundle_in_SS`, with the optional
lemmas) (Rocq `solve_strandspace_bundle`). -/
syntax (name := solveStrandspaceBundle) "solve_strandspace_bundle"
  (" using " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| solve_strandspace_bundle $[using [$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| exact ⟨by ind_bundle, by solve_bundle_in_SS using [$ls,*]⟩)

section Implementation

open Lean Meta Elab Tactic

/-- The last hypothesis of the main goal of the form `IsStrandOf t C`. -/
meta def findIsStrandOf : TacticM FVarId := withMainContext do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOf ``IsStrandOf then return d.fvarId
  throwError "strand_node0_cases: no hypothesis `IsStrandOf s C`"

end Implementation

open Lean Elab Tactic in
/-- `strand_node0_cases` uses a hypothesis `h : IsStrandOf t C`, where `t` has a concrete
trace (typically after inverting a role) and `C` is a concrete bundle: node `0` of `t` is a
node of `C`, added as `Hn`, and the membership is split, every disjunct whose strand
differs from `t` being closed by computation. When no strand of `C` matches, the goal is
closed; otherwise `Hn` is left with the remaining equations (e.g. `i = 0` on the strand
identifier) (Rocq `strand_node0_cases`, internal to `solve_unique_strand` and
`solve_no_strand`). -/
elab (name := strandNode0Cases) "strand_node0_cases" : tactic => do
  let h ← findIsStrandOf
  let hId ← withMainContext do
    Term.exprToSyntax (Lean.mkFVar h)
  let hn := mkIdent `Hn
  evalTactic (← `(tactic|
    (have $hn:ident := $hId ⟨_, 0⟩ rfl (by first | simp | decide)
     bundle_lit at $hn:ident
     simp +decide [Bundle.mem_def] at $hn:ident)))

/-- `solve_unique_strand` proves `∀ s, IsStrandOf s C → Role … s → s = s₀`: inverting the
role makes the trace concrete, so node `0` of `s` is a node of `C`, and the membership has
exactly one disjunct whose trace matches, that of `s₀` (Rocq `solve_unique_strand`). -/
macro "solve_unique_strand" : tactic =>
  `(tactic| (intro _ hs hr; cases hr; strand_node0_cases; all_goals (subst_vars; rfl)))

/-- `solve_no_strand` proves `¬ ∃ s, Role … s ∧ IsStrandOf s C`: as for
`solve_unique_strand`, but no disjunct of the membership has a matching trace (Rocq
`solve_no_strand`). -/
macro "solve_no_strand" : tactic =>
  `(tactic| (rintro ⟨_, hr, hs⟩; cases hr; strand_node0_cases))

/-- `solve_originates` proves `Originates t n` for a concrete node at index `0`:
`index_0_positive_originates` reduces it to the subterm and positivity side conditions,
both computed (Rocq `solve_originates`). -/
macro "solve_originates" : tactic =>
  `(tactic| (refine index_0_positive_originates ?_ ?_ ?_ <;> decide +kernel))

/-- `refute_at_most_once_in n₁ n₂` proves `¬ OriginatesAtMostOnceIn C t` by naming two
distinct nodes of `C` that both originate `t`, at index `0`. They are given rather than
searched for: which two origination points collide is the content of the counterexample
(Rocq `refute_at_most_once_in`). -/
macro "refute_at_most_once_in " n₁:term:max n₂:term:max : tactic =>
  `(tactic| (intro hamo
             exact absurd (hamo $n₁ $n₂ (by indb_in) (by indb_in) (by solve_originates)
               (by solve_originates)) (by decide +kernel)))

/-- `origin_to_mpt h` turns `h : Originates t n`, for a node `n` on a concrete trace, into
the minimal-positive-in-trace fact it implies (`originates_then_mpt`), named `Hm` (or the
name given with `as`), and reduces it with `simplify_prop`: every case where the trace
position cannot originate `t` is closed (Rocq `origin_to_mpt`). -/
syntax (name := originToMpt) "origin_to_mpt " ident (" as " ident)? : tactic

macro_rules
  | `(tactic| origin_to_mpt $h $[as $hm]?) => do
    let hm := hm.getD (Lean.mkIdent `Hm)
    `(tactic| (have $hm:ident := originates_then_mpt rfl $h
               simp -failIfUnchanged only [Mpt, Mpti, strands_simp] at $hm:ident <;>
                 simplify_prop in $hm:ident))

/-- `solve_at_most_once_in` proves `OriginatesAtMostOnceIn C t` for a concrete bundle `C`
and a closed term `t`, by computation: for every pair of nodes of `C` both originating
`t`, the two nodes coincide (Rocq `solve_at_most_once_in`, which instead splits the two
memberships and refutes every mixed case with `origin_to_mpt`). -/
macro "solve_at_most_once_in" : tactic => `(tactic| decide +kernel)

end StrandsLean
