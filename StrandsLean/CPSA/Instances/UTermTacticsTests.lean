/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/Instances/UTermTacticsTests.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.Instances.DefaultInstances

@[expose] public section

/-!
# Tests of the CPSA term tactics

## Main statements

* `test`: the Rocq test of `simplify_prop` on equations between texts, keys and messages.

## Implementation notes

The Rocq test lives at top level; here it is `StrandsLean.CPSA.test`, so that it does not
clash with `StrandsLean.Original.test`.

## References

* Rocq: `CPSA/Instances/UTermTacticsTests.v`.
-/

namespace StrandsLean.CPSA

-- the hypotheses are only used by the automation, not by name
set_option linter.unusedVariables false in
/-- `simplify_prop` on all hypotheses (Rocq `test`): hypothesis `H11 : ↑k = ↑t` (a
symmetric key equal to a text) is contradictory, which closes the goal. -/
theorem test (t t' : Text) (n n' : Name) (k k' : Skey) (a a' b b' : Mesg)
    (H : t = t) (H0 : k = k) (H1 : a = a) (H2 : (t : Mesg) = t ∧ t = t) (H3 : t = t ∨ t = t)
    (H4 : False → t = t) (H5 : t = t') (H6 : (t : Mesg) = t) (H7 : (t : Mesg) = t' ∧ t = t)
    (H8 : (k : Mesg) = k) (H9 : (k : Mesg) = k') (H10 : (k : Mesg) = t)
    (H11 : (k : Mesg) ≠ t) (H12 : K n = K n) (H13 : K n = K n') (H14 : a ⋅ a' = t)
    (H15 : a ⋅ a' = b ⋅ b') (H16 : ¬¬ (k : Mesg) = t) (H17 : ♯a = ♯a') :
    (k : Mesg) ≠ t ∧ (k : Mesg) = k' ∧ (k : Mesg) = t ∧ (k : Mesg) = k := by
  simplify_prop in * |-

/-! ### Further tests -/

-- the ascription `: Mesg` fixes the universe `U` (see the module docstring of `UTerms.lean`)
example (A B : Name) (t : Text)
    (h : (⟪t ⋅ A⟫_(K A) : Mesg) = ⟪t ⋅ B⟫_(K B) ∨ (t : Mesg) = K A) : A = B := by
  simplify_prop in h

example (A B : Name) (u : ℕ) (h : (Bltk A B : Mesg) = skey u ∨ (K A : Mesg) = privk B) :
    False := by
  simplify_prop in h

example (A B C D : Name) (h : Bltk A B = Bltk C D) (hAC : A ≠ C) : A = D := by
  simplify_prop in h

example (A B : Name) (h : (K A : Mesg)⁻¹ = (K B)⁻¹) : A = B := by
  simplify_prop in h

example (a b : Mesg) (h : ♯a = a ⋅ b ∨ ⟪a⟫_b = ♯b) : False := by
  simplify_prop in h

example (A : Name) (T : Tag) (h : (Ks T A : Mesg) = ♯A ∨ (mkTag 0 : Tag) = mkTag 1) :
    False := by
  simplify_prop in h

example (a : Mesg) (A B : Name) : ¬ (a ⋅ A = ♯(B : Mesg)) := by
  simplify_prop in |- *

example (s : Strand) (A B : Name) (t : Text) (hs : [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)] = tr s) :
    (⟪A ⋅ t⟫_(K B) : Mesg) ⊏ Node.unsTerm ⟨s, 1⟩ := by
  simplify_term

example (A B : Name) (t : Text) (i : ℕ) :
    (t : Mesg) ⊏
      Node.unsTerm (⟨(i, [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)]), 1⟩ : Node Strand) := by
  simplify_term

end StrandsLean.CPSA
