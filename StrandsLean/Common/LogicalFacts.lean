/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/LogicalFacts.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import Mathlib.Basic.Logic.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Logical facts

Rocq's `LogicalFacts.v` is a subset of the `FSetLogicalFacts` module of `FSetDecide.v`:
`Ltac` procedures `push not` / `pull not` that move negations through connectives,
using a hint database to prove the decidability of the atoms they need.

## Main statements

* `explosion`: `(False → P) ↔ True`.
* `test_push`, `test_pull`: the Rocq sanity tests of the tactics below.

## Main tactics

The Rocq tactic notations are kept, as thin wrappers around Mathlib's `push`/`pull`:

| Rocq | Lean |
|---|---|
| `push not in H using db` | `push not in H using db` (≡ `push +distrib Not at H`) |
| `push not in * using db` | `push not in * using db` (≡ `push +distrib Not at *`) |
| `push not in * \|- using db` | `push not in * \|- using db` (hypotheses only) |
| `pull not …` | `pull not …` (≡ `pull Not at …`) |
| `remove implications in H using db` | same (≡ `simp only [imp_iff_not_or] at H`) |

The `using db` clause is accepted and ignored, and may be omitted. For the goal alone,
use Mathlib's `push +distrib Not` / `pull Not` directly (a bare `push not` would be
ambiguous with Mathlib's `push` syntax).

## Implementation notes

* Lean's logic is classical (`Classical.propDecidable`), so the decidability side
  conditions of the Rocq rewrites, and the `Terms_decidability` hint database
  that discharged them, disappear: every atom is decidable.
* `push not` uses Mathlib's `push Not` with the `distrib` option, which turns
  `¬ (P ∧ Q)` into `¬ P ∨ ¬ Q` like Rocq's `not_and_iff`.
* `fold any not` is not needed: `¬ P` is a definition in Lean and simp lemmas match it
  directly. The `or_not_l_iff`-style helper `Ltac`s are subsumed by `push`/`simp`.

## References

* Rocq: `Common/LogicalFacts.v`; Rocq stdlib `FSetDecide.v` (`FSetLogicalFacts`).
-/

namespace StrandsLean

/-- `False` implies anything, so `False → P` is trivially true (Rocq `explosion`). -/
@[simp] theorem explosion (P : Prop) : (False → P) ↔ True :=
  ⟨fun _ ↦ trivial, fun _ h ↦ h.elim⟩

/-! ### Tactics -/

/-- The Rocq turnstile `|-` (or `⊢`) of `in * |-`-style locations. -/
syntax rocqTurnstile := patternIgnore("⊢" <|> atomic("|" noWs "-"))

/-- Optional (ignored) `using db` clause of the Rocq `LogicalFacts` tactics: in Lean every
proposition is decidable, so no decidability hint database is needed. -/
syntax rocqUsingDb := " using " ident

/-- `push not in H using db` pushes negations inwards in `H` (Rocq `push not`):
`¬ (P ∧ Q)` becomes `¬ P ∨ ¬ Q`, `¬ ¬ P` becomes `P`, `¬ (P → Q)` becomes `P ∧ ¬ Q`, …
It is `push +distrib Not at H`; the `using db` clause is ignored. -/
syntax (name := pushNotIn) "push " &"not" " in " ident (rocqUsingDb)? : tactic

/-- `push not in * using db` pushes negations inwards everywhere (Rocq `push not in *`). -/
syntax (name := pushNotAll) "push " &"not" " in " "*" (rocqUsingDb)? : tactic

/-- `push not in * |- using db` pushes negations inwards in all hypotheses
(Rocq `push not in * |-`). -/
syntax (name := pushNotHyps) "push " &"not" " in " "*" rocqTurnstile (rocqUsingDb)? : tactic

/-- `pull not in H using db` pulls negations outwards in `H` (Rocq `pull not`):
it is `pull Not at H`. -/
syntax (name := pullNotIn) "pull " &"not" " in " ident (rocqUsingDb)? : tactic

/-- `pull not in * using db` pulls negations outwards everywhere (Rocq `pull not in *`). -/
syntax (name := pullNotAll) "pull " &"not" " in " "*" (rocqUsingDb)? : tactic

/-- `remove implications in H using db` rewrites every implication `P → Q` of `H` into
`¬ P ∨ Q` (Rocq `remove implications`). -/
syntax (name := removeImplications) "remove " &"implications" " in " ident (rocqUsingDb)? :
  tactic

macro_rules
  | `(tactic| push not in $h:ident $[$_]?) => `(tactic| push +distrib Not at $h:ident)
  | `(tactic| push not in * $[$_]?) => `(tactic| push +distrib Not at *)
  | `(tactic| pull not in $h:ident $[$_]?) => `(tactic| pull Not at $h:ident)
  | `(tactic| pull not in * $[$_]?) => `(tactic| pull Not at *)
  | `(tactic| remove implications in $h:ident $[$_]?) =>
    `(tactic| simp only [imp_iff_not_or] at $h:ident)

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| push not in * $_:rocqTurnstile $[$_]?) => do
    -- collect the propositional hypotheses first, then push in each of them
    let fvars ← withMainContext do
      (← getLCtx).foldlM (init := #[]) fun acc d ↦ do
        if d.isImplementationDetail then return acc
        if ← Meta.isProp d.type then return acc.push d.fvarId else return acc
    for fvarId in fvars do
      withMainContext do
        -- earlier rewrites replace hypotheses: skip the ones that are gone
        unless (← getLCtx).contains fvarId do return
        let h ← Term.exprToSyntax (mkFVar fvarId)
        try evalTactic (← `(tactic| push +distrib Not at $h:term)) catch _ => pure ()

/-! ### Tests -/

/-- A simple test case to see how `push not` works (Rocq `test_push`). Note that
`¬ (R → P)` is pushed as well: in Lean every proposition is decidable. -/
theorem test_push (P Q R : Prop) (_ : Decidable P) (_ : Decidable Q) (_ : ¬ True) (_ : ¬ False)
    (_ : ¬ ¬ P) (_ : ¬ (P ∧ Q) → ¬ R) (_ : (P ∧ Q) ∨ ¬ R) (_ : ¬ (P ∧ Q) ∨ R)
    (_ : R ∨ ¬ (P ∧ Q)) (_ : ¬ R ∨ (P ∧ Q)) (_ : ¬ P → R) (_ : ¬ ((R → P) ∨ (Q → R)))
    (_ : ¬ (P ∧ R)) (_ : ¬ (P → R)) : True := by
  push not in * |-
  tauto

/-- A simple test case to see how `pull not` works (Rocq `test_pull`). -/
theorem test_pull (P Q R : Prop) (_ : Decidable P) (_ : Decidable Q) (_ : ¬ True) (_ : ¬ False)
    (_ : ¬ ¬ P) (_ : ¬ (P ∧ Q) → ¬ R) (_ : (P ∧ Q) ∨ ¬ R) (_ : ¬ (P ∧ Q) ∨ R)
    (_ : R ∨ ¬ (P ∧ Q)) (_ : ¬ R ∨ (P ∧ Q)) (_ : ¬ P → R) (_ : ¬ (R → P) ∧ ¬ (Q → R))
    (_ : ¬ P ∨ ¬ R) (_ : P ∧ ¬ R) (_ : ¬ R ∧ P) : True := by
  pull not in *
  push not in *
  tauto

example (P Q : Prop) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q := by
  push not in h using Terms_decidability
  exact h

example (P Q : Prop) (h : P → Q) : ¬ P ∨ Q := by
  remove implications in h using Terms_decidability
  exact h

end StrandsLean
