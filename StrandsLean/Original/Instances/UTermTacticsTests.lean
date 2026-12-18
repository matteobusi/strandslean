/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Instances/UTermTacticsTests.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances

@[expose] public section

/-!
# Tests of the term tactics

## Main statements

* `test`: the Rocq test of `simplify_prop` on equations between texts, keys and terms.

## References

* Rocq: `Original/Instances/UTermTacticsTests.v`.
-/

namespace StrandsLean.Original

-- the hypotheses are only used by the automation, not by name
set_option linter.unusedVariables false in
/-- `simplify_prop` on the goal and on a hypothesis (Rocq `test`). The goal
`#k ≠ $t ∧ #k = #k' ∧ #k = $t ∧ #k = #k` simplifies to `k = k' ∧ False`, and
hypothesis `H16 : a ⋅ a' = b ⋅ b'` is decomposed into `a = b` and `a' = b'`, which are
substituted. The contradictory hypothesis `H10 : #k = $t` closes the goal. -/
theorem test (t t' : T) (k k' : K) (a a' b b' : 𝔸)
    (H : t = t) (H0 : k = k) (H1 : a = a) (H2 : (t : 𝔸) = t ∧ t = t) (H3 : t = t ∨ t = t)
    (H4 : False → t = t) (H5 : t = t') (H6 : (t : 𝔸) = t) (H7 : (t : 𝔸) = t' ∧ t = t)
    (H8 : (k : 𝔸) = k) (H9 : (k : 𝔸) = k') (H10 : (k : 𝔸) = t) (H11 : (k : 𝔸) ≠ t)
    (H12 : PK t = PK t) (H13 : PK t = PK t') (H14 : a ⋅ a' = t) (H15 : a ⋅ a' = b ⋅ b')
    (H16 : ¬¬ (k : 𝔸) = t) :
    (k : 𝔸) ≠ t ∧ (k : 𝔸) = k' ∧ (k : 𝔸) = t ∧ (k : 𝔸) = k := by
  simplify_prop in |- *
  simplify_prop in H15

/-! ### Further tests -/

example (A B Na : T) (h : ⟪Na ⋅ A⟫_(SK A B) = ⟪Na ⋅ B⟫_(SK B A) ∨ (Na : 𝔸) = SK A B) :
    A = B := by
  simplify_prop in h

example (A B : T) (u : ℕ) (h : (PK A : 𝔸) = (.symK u : K) ∨ (SK A B : 𝔸) = PK B) : False := by
  simplify_prop in h

example (P Q : Prop) (h : (P ∧ True) ∧ (Q ∨ False)) : Q := by
  simplify_prop in h

example (s : Strand) (A B Na : T) (hs : [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)] = tr s) :
    (⟪Na ⋅ A⟫_(SK A B) : 𝔸) ⊏ Node.unsTerm ⟨s, 1⟩ := by
  simplify_term

example (A B Na : T) (i : ℕ) :
    (⟪Na ⋅ A⟫_(SK A B) : 𝔸) ⊏
      Node.unsTerm (⟨(i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)]), 1⟩ : Node Strand) := by
  simplify_term

example (s : Strand) (A : T) (hs : [⊕ (A : 𝔸), ⊖ (A : 𝔸)] = tr s) (n : Node Strand)
    (hn : n.strand = s) (hi : n.index = 0)
    (Q : Prop) (h : Node.IsPositive (⟨s, 0⟩ : Node Strand) → n.index = 0 → (A : 𝔸) ⊏ A → Q) :
    Q := by
  st_implication h

end StrandsLean.Original
